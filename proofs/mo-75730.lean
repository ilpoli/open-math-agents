import OMAStatements.S_mo_75730
import Mathlib

-- Disproof: with W = V = 0 both ellipsoids are the whole plane, so the intersection is
-- unbounded and no positive definite ellipsoid contains it.
open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro h
  have hP : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.zero
  have hcd : (0 : Fin 2 → ℝ) ≠ (fun _ => 1) := by
    intro e
    have := congrFun e 0
    simp at this
  have huniv : ∀ c : Fin 2 → ℝ, OMA.S_mo_75730.ellipsoid 0 c = Set.univ := by
    intro c
    ext x
    simp [OMA.S_mo_75730.ellipsoid, OMA.S_mo_75730.quadratic]
  obtain ⟨A, z, hA, hsub, -⟩ := h 0 0 0 (fun _ => 1) hP hP hcd
    (by rw [huniv]; simp) (by rw [huniv]; simp) (by rw [huniv, huniv]; simp)
  rw [huniv, huniv, Set.inter_self] at hsub
  set e : Fin 2 → ℝ := Pi.single 0 1 with he
  have hne : e ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [he] at this
  have hq : 0 < star e ⬝ᵥ (A *ᵥ e) := hA.dotProduct_mulVec_pos hne
  have hq' : 0 < e ⬝ᵥ (A *ᵥ e) := by simpa using hq
  set q := e ⬝ᵥ (A *ᵥ e) with hqdef
  set t : ℝ := 1 + 1 / q with ht
  have hx := hsub (Set.mem_univ (z + t • e))
  simp only [OMA.S_mo_75730.ellipsoid, OMA.S_mo_75730.quadratic, Set.mem_setOf_eq,
    add_sub_cancel_left, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hx
  rw [← hqdef] at hx
  have h1 : t * (t * q) = q + 2 + 1 / q := by
    rw [ht]; field_simp; ring
  have h2 : 0 < 1 / q := by positivity
  linarith
