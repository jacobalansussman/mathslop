import FiniteTable
import FiniteSound

open OPNTable

theorem finite_table_values :
    table 3 least = (656380640781061143,646919903560800228,646383016588481852) ∧
    table 5 least = (703670490423684284,694146873334593568,396375012821872981) := by
  native_decide

#print axioms finite_table_values

theorem factor_table_computation : factorTableOK least = true := by
  native_decide
#print axioms factor_table_computation
