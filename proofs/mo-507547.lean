import OMAStatements.S_mo_507547

-- The ten pairwise sums are 190², 395², 430², 878², 421², 454², 890², 571², 955², 970².
-- Two distinct negative elements would have a negative sum, which is not a square.

namespace OMA.P_mo_507547

theorem sqs (a b : ℤ) (h : a + b = 36100 ∨ a + b = 156025 ∨ a + b = 184900 ∨ a + b = 770884 ∨
    a + b = 177241 ∨ a + b = 206116 ∨ a + b = 792100 ∨ a + b = 326041 ∨ a + b = 912025 ∨
    a + b = 940900) : IsSquare (a + b) := by
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ⟨190, by norm_num⟩
  · exact ⟨395, by norm_num⟩
  · exact ⟨430, by norm_num⟩
  · exact ⟨878, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨454, by norm_num⟩
  · exact ⟨890, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨955, by norm_num⟩
  · exact ⟨970, by norm_num⟩

end OMA.P_mo_507547

open OMA.P_mo_507547 in
theorem OMA.solution : type_of% @OMA.S_mo_507547.main := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    apply sqs
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | norm_num
  · intro A hA
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    obtain ⟨r, hr⟩ := hA a ha.1 b hb.1 hab
    nlinarith [mul_self_nonneg r]
