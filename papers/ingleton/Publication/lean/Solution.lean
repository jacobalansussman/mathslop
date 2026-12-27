module
public import Std
@[expose] public section
namespace Ingleton

/-- Strict rational comparison with the December 2026 four-block bound. -/
theorem comparison :
    (34 : Nat) * 30692449667663623017577378043 <
      5 * 209086518172743861009326103218 := by decide

end Ingleton
