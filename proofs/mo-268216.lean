import OMAStatements.S_mo_268216

-- Problem: Lovász theta of complete multipartite graphs
-- Upstream: formal-conjectures statements/mo-268216.lean:0 (declaration OMA.S_mo_268216.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let label : Fin s × Fin r ≃ Fin (r * s) :=
    { toFun := fun p => ⟨p.2.val * s + p.1.val, by
        have h1 : p.1.val < s := p.1.isLt
        have h2 : p.2.val + 1 ≤ r := p.2.isLt
        have h3 : (p.2.val + 1) * s ≤ r * s := Nat.mul_le_mul_right s h2
        linarith⟩
      invFun := fun k =>
        (⟨k.val % s, Nat.mod_lt _ hs⟩,
         ⟨k.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm r s))⟩)
      left_inv := fun p => by
        ext
        · dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · dsimp
          rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt p.1.isLt, add_zero]
      right_inv := fun k => by
        ext
        dsimp
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k.val s }
  refine ⟨G, label, ?_, ?_, ?_⟩
  · intro u v
    have hmod : ∀ w : Fin s × Fin r, (label w).val % s = w.1.val := fun w => by
      dsimp [label]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.1.isLt]
    rw [hmod u, hmod v]
    exact Fin.val_ne_iff.symm
  · refine ⟨fun u v => if u.1 = v.1 then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro u v
      by_cases h : u.1 = v.1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro u v hna
      have heq : u.1 = v.1 := by
        by_contra hne
        exact hna hne
      simp [heq]
    · intro x
      have hlhs :
          (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r,
            (if u.1 = v.1 then (1 : ℝ) else 0) * x v) =
          ∑ i : Fin s, (∑ j : Fin r, x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'
          have hne : i ≠ i' := hi'.symm
          simp [hne]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have hrhs :
          (r : ℝ) * ∑ u : Fin s × Fin r, (x u) ^ 2 =
          ∑ i : Fin s, (r : ℝ) * ∑ j : Fin r, (x (i, j)) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [hlhs, hrhs]
      apply Finset.sum_le_sum
      intro i _
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => x (i, j))
  · intro t ht
    rcases ht with ⟨M, _, hnonadj, hquad⟩
    let i₀ : Fin s := ⟨0, hs⟩
    let x : Fin s × Fin r → ℝ := fun u => if u.1 = i₀ then 1 else 0
    have hq := hquad x
    have hlhs :
        (∑ u : Fin s × Fin r, x u * ∑ v : Fin s × Fin r, M u v * x v) = (r : ℝ) * (r : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
      · have hinner : ∀ j₁ : Fin r,
            (∑ v : Fin s × Fin r, M (i₀, j₁) v * x v) = (r : ℝ) := by
          intro j₁
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
          · have h1 : ∀ j₂ : Fin r, M (i₀, j₁) (i₀, j₂) * x (i₀, j₂) = 1 := by
              intro j₂
              have hna : ¬ G.Adj (i₀, j₁) (i₀, j₂) := fun h => h rfl
              simp [x, hnonadj _ _ hna]
            simp [h1]
          · intro i' _ hi'
            simp [x, hi']
          · intro h
            exact (h (Finset.mem_univ i₀)).elim
        simp only [hinner]
        simp [x]
      · intro i' _ hi'
        simp [x, hi']
      · intro h
        exact (h (Finset.mem_univ i₀)).elim
    have hrhs : ∑ u : Fin s × Fin r, (x u) ^ 2 = (r : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
      · simp [x]
      · intro i' _ hi'
        simp [x, hi']
      · intro h
        exact (h (Finset.mem_univ i₀)).elim
    rw [hlhs, hrhs] at hq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    nlinarith
