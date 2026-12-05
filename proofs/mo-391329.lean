import OMAStatements.S_mo_391329

/-!
Proof. Every term has modulus `‖f j‖`, so all series converge absolutely. The even/odd split comes
from the bijection `ℤ ⊕ ℤ ≃ ℤ`, `inl j ↦ 2j`, `inr j ↦ 2j + 1`. The periods follow from
`e^{2πi n} = 1` and `e^{πi} = −1`. For the inversion, the sum and the integral commute
(`tsum_intervalIntegral_eq_of_summable_norm`), and `∫₀^{4π} e^{i(m−j)θ/2} dθ` is `4π` for `j = m`
and `0` otherwise.
-/

namespace OMA.P_mo_391329

open OMA.S_mo_391329

lemma phase_add (a b : ℝ) : phase a * phase b = phase (a + b) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I x

lemma phase_int (n : ℤ) : phase ((n : ℝ) * (2 * Real.pi)) = 1 := by
  unfold phase
  have : (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma phase_pi : phase Real.pi = -1 := by
  unfold phase
  exact Complex.exp_pi_mul_I

lemma norm_term (f : ℤ → ℂ) (j : ℤ) (θ : ℝ) : ‖term f j θ‖ = ‖f j‖ := by
  unfold term
  rw [norm_mul, norm_phase, one_mul]

lemma summable_term (f : ℤ → ℂ) (hf : Summable (fun j => ‖f j‖)) (θ : ℝ) :
    Summable (fun j => term f j θ) := by
  refine Summable.of_norm ?_
  simp only [norm_term]
  exact hf

/-- `ℤ ⊕ ℤ ≃ ℤ`: evens and odds. -/
def evenOdd : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun j => 2 * j) (fun j => 2 * j + 1)
  invFun := fun j => if j % 2 = 0 then Sum.inl (j / 2) else Sum.inr (j / 2)
  left_inv := by
    intro x
    rcases x with j | j
    · show (if 2 * j % 2 = 0 then Sum.inl (2 * j / 2) else Sum.inr (2 * j / 2)) = Sum.inl j
      rw [if_pos (by omega)]
      congr 1; omega
    · show (if (2 * j + 1) % 2 = 0 then Sum.inl ((2 * j + 1) / 2) else Sum.inr ((2 * j + 1) / 2))
        = Sum.inr j
      rw [if_neg (by omega)]
      congr 1; omega
  right_inv := by
    intro j
    show Sum.elim (fun j => 2 * j) (fun j => 2 * j + 1)
      (if j % 2 = 0 then Sum.inl (j / 2) else Sum.inr (j / 2)) = j
    split_ifs with h
    · simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr]; omega

lemma split (f : ℤ → ℂ) (hf : Summable (fun j => ‖f j‖)) (θ : ℝ) :
    transform f θ = evenPart f θ + oddPart f θ := by
  have hs := summable_term f hf θ
  have he : HasSum ((fun j => term f j θ) ∘ evenOdd ∘ Sum.inl) (evenPart f θ) :=
    (hs.comp_injective (show Function.Injective (fun j : ℤ => 2 * j) by
      intro a b h; simp only at h; omega)).hasSum
  have ho : HasSum ((fun j => term f j θ) ∘ evenOdd ∘ Sum.inr) (oddPart f θ) :=
    (hs.comp_injective (show Function.Injective (fun j : ℤ => 2 * j + 1) by
      intro a b h; simp only at h; omega)).hasSum
  have h := HasSum.sum (f := (fun j => term f j θ) ∘ evenOdd) he ho
  rw [evenOdd.hasSum_iff] at h
  exact h.tsum_eq

lemma term_shift (f : ℤ → ℂ) (j : ℤ) (θ : ℝ) (n : ℤ) (c : ℝ)
    (h : -(j : ℝ) / 2 * (θ + c) = -(j : ℝ) / 2 * θ + (n : ℝ) * (2 * Real.pi)) :
    term f j (θ + c) = term f j θ := by
  unfold term
  rw [h, ← phase_add, phase_int, mul_one]

lemma integral_term (f : ℤ → ℂ) (m j : ℤ) :
    ∫ θ in (0 : ℝ)..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * term f j θ =
      if j = m then ((4 * Real.pi : ℝ) : ℂ) * f m else 0 := by
  have hfun : (fun θ : ℝ => phase ((m : ℝ) / 2 * θ) * term f j θ) =
      fun θ : ℝ => Complex.exp ((((m : ℂ) - j) / 2 * Complex.I) * θ) * f j := by
    funext θ
    unfold term
    rw [← mul_assoc, phase_add]
    unfold phase
    congr 2
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_mul_const]
  split_ifs with hjm
  · subst hjm
    simp only [sub_self, zero_div, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
  · have hc : ((m : ℂ) - j) / 2 * Complex.I ≠ 0 := by
      have : (m : ℂ) - j ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (Ne.symm hjm)
      simp [this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((m : ℂ) - j) / 2 * Complex.I * ((4 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : ((m : ℂ) - j) / 2 * Complex.I * ((4 * Real.pi : ℝ) : ℂ) =
          ((m - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1]
    simp

end OMA.P_mo_391329

open OMA.S_mo_391329 OMA.P_mo_391329 in
theorem OMA.solution : type_of% @OMA.S_mo_391329.main := by
  intro f hf
  refine ⟨split f hf, ?_, ?_, ?_, ?_⟩
  · intro θ
    unfold transform
    congr 1
    funext j
    exact term_shift f j θ (-j) _ (by push_cast; ring)
  · intro θ
    unfold evenPart
    congr 1
    funext j
    exact term_shift f (2 * j) θ (-j) _ (by push_cast; ring)
  · intro θ
    unfold oddPart
    rw [← tsum_neg]
    congr 1
    funext j
    unfold term
    have h : -(((2 * j + 1 : ℤ) : ℝ)) / 2 * (θ + 2 * Real.pi) =
        (-(((2 * j + 1 : ℤ) : ℝ)) / 2 * θ + ((-j - 1 : ℤ) : ℝ) * (2 * Real.pi)) + Real.pi := by
      push_cast; ring
    rw [h, ← phase_add, ← phase_add, phase_int, phase_pi]
    ring
  · intro m
    -- move the phase inside the sum
    have hin : ∀ θ : ℝ, phase ((m : ℝ) / 2 * θ) * transform f θ =
        ∑' j, phase ((m : ℝ) / 2 * θ) * term f j θ := by
      intro θ
      unfold transform
      rw [tsum_mul_left]
    simp_rw [hin]
    have hcont : ∀ j : ℤ, Continuous (fun θ : ℝ => phase ((m : ℝ) / 2 * θ) * term f j θ) := by
      intro j
      simp only [phase, term]
      fun_prop
    let F : ℤ → C(ℝ, ℂ) := fun j => ⟨fun θ => phase ((m : ℝ) / 2 * θ) * term f j θ, hcont j⟩
    have hsum : Summable fun j : ℤ =>
        ‖(F j).restrict (⟨Set.uIcc 0 (4 * Real.pi), isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hf
      refine ContinuousMap.norm_le _ (norm_nonneg _) |>.2 fun x => ?_
      simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk]
      rw [norm_mul, norm_phase, norm_term, one_mul]
    have := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum
    simp only [F, ContinuousMap.coe_mk] at this
    rw [← this]
    simp_rw [integral_term]
    rw [tsum_ite_eq]
    have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 4 * Real.pi := by positivity
      exact_mod_cast this.ne'
    field_simp
