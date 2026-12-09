import Five

namespace CloitreReturns

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each row fixes the first two signed scales of a five-return word. -/
theorem finite_table (s : Bool) : (choices ⟨2,s⟩).all (rows ⟨2,s⟩) = true := by
  cases s <;>
    simp only [choices,scales,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      beq_self_eq_true,if_true,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] <;>
    repeat' apply And.intro
  all_goals decide +kernel

end CloitreReturns
