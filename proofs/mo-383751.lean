import OMAStatements.S_mo_383751
import Mathlib
open OMA.S_mo_383751
 theorem OMA.solution : type_of% @OMA.S_mo_383751.main := by
  classical
  constructor
  · intro F K _ _ _ _
    let e := Module.Free.chooseBasis F K
    let i := Classical.arbitrary (Module.Free.ChooseBasisIndex F K)
    let l := e.coord i
    let T := (LinearMap.llcomp F K K F l).comp (Algebra.lmul F K).toLinearMap
    have hi : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro x hx
      change x = 0
      by_contra hn
      have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (x⁻¹ * e i)
      change l (x * (x⁻¹ * e i)) = 0 at he
      simpa [← mul_assoc, hn, l, Module.Basis.coord_apply] using he
    refine ⟨l, hi, ?_⟩
    change Function.Surjective T
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi
  · intro R B _ _ _ _ _
    constructor
    · rintro ⟨l, hl, hi, hs⟩
      have hone : l 1 = 1 := by simp [hl]
      have halg (r : R) : l (algebraMap R B r) = r := by
        simpa [Algebra.smul_def, hone] using l.map_smul r (1 : B)
      refine ⟨fun a b h => by simpa only [halg] using congrArg l h, fun b => ⟨l b, ?_⟩⟩
      apply hi
      apply LinearMap.ext
      intro x
      change l (algebraMap R B (l b) * x) = l (b*x)
      simp only [hl, map_mul] at *
      rw [halg]
    · intro h
      let e := AlgEquiv.ofBijective (Algebra.ofId R B) h
      let l := e.symm.toLinearMap
      have hn (x : B) : l x = Algebra.norm R x := by
        rw [← Algebra.norm_eq_of_algEquiv e.symm]
        simp [l]
      refine ⟨l, hn, ?_, ?_⟩
      · intro a b hab
        apply e.symm.injective
        simpa [l] using LinearMap.congr_fun hab 1
      · intro f
        refine ⟨e (f 1), ?_⟩
        apply LinearMap.ext
        intro x
        change e.symm (e (f 1) * x) = f x
        rw [map_mul, e.symm_apply_apply]
        have hx : x = (e.symm x) • (1 : B) := by simp [Algebra.smul_def, ← e.commutes]
        conv_rhs => rw [hx, map_smul]
        simp [mul_comm]
