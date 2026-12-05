import OMAStatements.S_mo_332341
import Mathlib
open OMA.S_mo_332341 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_332341.main := by
  intro R hR
  let a := R + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith
  refine ⟨fun _ => a, -(3*a^2+1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fun_prop
  · fun_prop
  · intro x
    norm_num
  · intro j
    rw [abs_of_nonneg (by linarith : 0 ≤ a)]
    dsimp [a]; linarith
  · rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3*a^2+1)]
    dsimp [a]; nlinarith [sq_nonneg R]
  · rintro ⟨e,f,he,_,hn,h⟩
    apply hn
    filter_upwards [h] with x hx
    have hb : symbol (fun _ => a) (-(3*a^2+1)) x ≤ 0 := by
      unfold symbol
      rw [Fin.sum_univ_three]
      nlinarith [sq_nonneg (2*x 0+a), sq_nonneg (2*x 1+a), sq_nonneg (2*x 2+a), sq_nonneg a]
    change f x = 0
    by_contra hf
    have hh := mul_right_cancel₀ hf hx
    have hr := Complex.ofReal_injective hh
    linarith
