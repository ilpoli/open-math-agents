import OMAStatements.S_mo_99685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    have hv : ∀ x, e x = 0 ∨ e x = 1 := by
      intro x
      have := congrArg (fun f : C(X, ℝ) => f x) he
      simp only [ContinuousMap.mul_apply] at this
      have h2 : e x * (e x - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · left; exact h3
      · right; linarith
    have hs : IsClopen {x | e x = 1} := by
      refine ⟨isClosed_eq e.continuous continuous_const, ?_⟩
      have : {x | e x = 1} = e ⁻¹' Set.Ioi (1 / 2) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
        rcases hv x with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      rw [this]
      exact isOpen_Ioi.preimage e.continuous
    rcases h _ hs with h0 | h1
    · left
      ext x
      rcases hv x with h2 | h2
      · simpa using h2
      · exact absurd (show x ∈ ({x | e x = 1} : Set X) from h2) (by rw [h0]; simp)
    · right
      ext x
      have : x ∈ ({x | e x = 1} : Set X) := by rw [h1]; trivial
      simpa using this
  · intro h s hs
    classical
    have hc : Continuous fun x : X => if x ∈ s then (1 : ℝ) else 0 := by
      refine Continuous.if ?_ continuous_const continuous_const
      intro a ha
      rw [show {x | x ∈ s} = s from rfl, hs.frontier_eq] at ha
      exact absurd ha (Set.notMem_empty a)
    let e : C(X, ℝ) := ⟨fun x => if x ∈ s then 1 else 0, hc⟩
    have he : e * e = e := by
      ext x; simp only [ContinuousMap.mul_apply, e, ContinuousMap.coe_mk]; split_ifs <;> norm_num
    rcases h e he with h0 | h1
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := congrArg (fun f : C(X, ℝ) => f x) h0
      simp [e, hx] at this
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have := congrArg (fun f : C(X, ℝ) => f x) h1
      simp [e, hx] at this
