import OMAStatements.S_mo_432849
import Mathlib
open OMA.S_mo_432849

theorem OMA.solution : type_of% @OMA.S_mo_432849.main := by
  intro R _ _ π hp G _ n hn ρ h
  let t : Resid R π := Ideal.Quotient.mk _ π
  have ht : t ≠ 0 := by
    intro he
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
    have hh : π * 1 = π * (π*c) := by simpa [pow_two, mul_assoc] using hc
    have hu := mul_left_cancel₀ hp.ne_zero hh
    exact hp.not_unit (isUnit_iff_exists_inv.mpr ⟨c, by simpa [mul_comm] using hu.symm⟩)
  have ht2 : t*t = 0 := by
    change Ideal.Quotient.mk _ π * Ideal.Quotient.mk _ π = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.subset_span (Set.mem_singleton _)
  let f := (LinearMap.lsmul (Resid R π) (Fin n → Resid R π)) t
  have hstable : Stable ρ f.ker := by
    intro g x hx
    change t • x = 0 at hx
    change t • (ρ g x) = 0
    rw [← map_smul, hx, map_zero]
  obtain ⟨Q, _, hQ⟩ := h f.ker hstable
  let v : Fin n → Resid R π := fun _ => 1
  have hv : v ∈ f.ker ⊔ Q := by rw [hQ.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
  change t • a = 0 at ha
  have hb' : t • b ∈ f.ker := by
    change t • t • b = 0
    rw [smul_smul, ht2, zero_smul]
  have hb0 := (Submodule.disjoint_def.mp hQ.disjoint) (t • b) hb' (Q.smul_mem t hb)
  have hz : t • v = 0 := by rw [← hab, smul_add, ha, hb0, add_zero]
  apply ht
  simpa [v] using congrFun hz (⟨0, hn⟩ : Fin n)
