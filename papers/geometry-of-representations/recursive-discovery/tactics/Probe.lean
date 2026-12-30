import Lean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/- Independent attempts on the unmodified initial goal, before executing
   the source proof. A success requires a kernel-checked term of that type.
   The proof under test is never used as input to the trial tactics. -/
open Lean Meta Elab Tactic
namespace HHLab

def one (g : MVarId) (ty : Expr) (t : Syntax) : TacticM String := do
  let initial ← saveState
  let hb ← IO.getNumHeartbeats
  let result ← tryCatchRuntimeEx (do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := 22000000, initHeartbeats := hb }) do
      withoutRecover do
        setGoals [g]
        evalTactic t
        if !(← getUnsolvedGoals).isEmpty || !(← g.isAssigned) then return "open"
        let e ← instantiateMVars (mkMVar g)
        if e.hasMVar || e.hasSorry then return "rejected"
        let env ← getEnv
        let lctx ← instantiateLCtxMVars (← getLCtx)
        match Lean.Kernel.check env lctx e with
        | .error _ => return "kernel_reject"
        | .ok inferred =>
          match Lean.Kernel.isDefEq env lctx inferred ty with
          | .ok true => return "checked"
          | _ => return "type_reject"
    ) (fun _ => do
      if (← IO.getNumHeartbeats) - hb >= 22000000 then return "budget"
      return "miss")
  initial.restore (restoreInfo := true)
  return result

elab "hhprobe " idx:num : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasMVar then return
  let target := (← ppExpr ty).pretty
  let ctx := (← ppGoal g).pretty
  let trials : Array (String × Syntax) := #[
    ("assumption", ← `(tactic| assumption)),
    ("rfl", ← `(tactic| rfl)),
    ("decide", ← `(tactic| decide)),
    ("simp", ← `(tactic| simp)),
    ("simp_all", ← `(tactic| simp_all)),
    ("positivity", ← `(tactic| positivity)),
    ("omega", ← `(tactic| omega)),
    ("linarith", ← `(tactic| linarith)),
    ("nlinarith", ← `(tactic| nlinarith)),
    ("norm_num", ← `(tactic| norm_num)),
    ("ring", ← `(tactic| ring)),
    ("grind", ← `(tactic| grind)),
    ("intro_omega", ← `(tactic| (intros; omega))),
    ("constructor_simp", ← `(tactic| (constructor <;> simp_all)))]
  let mut records := #[]
  for (name,t) in trials do
    let outcome ← one g ty t
    records := records.push (name, toJson outcome)
  let data := Json.mkObj [("line",toJson idx.getNat),("target",toJson target),
    ("context",toJson ctx), ("trials",Json.mkObj records.toList)]
  logInfo ("HHRECORD " ++ data.compress)
end HHLab
