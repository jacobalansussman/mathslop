import Lean
import Lean.Replay
open Lean

/-! Re-import only the external dependencies, then ask Lean's built-in
kernel replay utility to check the Book declarations in that environment.
No code from Book is imported into this driver at elaboration time. -/

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{module := `Book}] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut external : Array Import := #[]
  let mut modules := 0
  let mut skipped := 0
  for name in original.header.moduleNames, md in original.header.moduleData do
    if (`Book).isPrefixOf name then
      modules := modules + 1
      for im in md.imports do
        if !(`Book).isPrefixOf im.module && !external.any (fun i => i.module == im.module) then
          external := external.push im
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped + 1
        else
          if let .axiomInfo _ := ci then
            throw (IO.userError s!"Unexpected project axiom {ci.name}")
          project := project.insert ci.name ci
  let base ← importModules external {} 0
  for n in base.header.moduleNames do
    if (`Book).isPrefixOf n then throw (IO.userError s!"Project dependency in base {n}")
  let targets := #[`Book.proper_book, `Book.book_formula, `Book.book_shape, `Book.book_sizes,
    `Book.book_nested, `Book.book_no_box, `Book.Iso.ordinary, `Book.Iso.frame, `Book.Iso.strict]
  for name in targets do
    unless project.contains name && (base.find? name).isNone do
      throw (IO.userError s!"Target missing or already present {name}")
  IO.println s!"External imports {external.size}. Project modules {modules}."
  IO.println s!"Safe total constants {project.size}. Unsafe or partial implementation details excluded {skipped}."
  let checked ← Environment.replay project base
  for (name, ci) in project do
    let some c := checked.find? name | throw (IO.userError s!"Replay omitted {name}")
    unless c.type == ci.type do throw (IO.userError s!"Type changed during replay {name}")
  for name in targets do
    let some (.thmInfo _) := checked.find? name | throw (IO.userError s!"Not a theorem {name}")
    IO.println s!"PASS  {name}"
  IO.println "PASS  kernel replay"
