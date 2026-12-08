import OMAStatements.S_oeis_a271082

namespace CollatzRowPolynomial
open Polynomial Finset OMA.S_oeis_a271082

noncomputable def act (s : Polynomial ℤ × ℤ) (d : ℕ) : Polynomial ℤ × ℤ :=
  (X*s.1+C s.2,s.2*2^d)
noncomputable def run (x : ℕ) (ds : List ℕ) := ds.foldl act (C (x:ℤ),1)

theorem formula (x : ℕ) (ds : List ℕ) :
    (run x ds).1 = C (x:ℤ)*X^ds.length +
      ∑ j ∈ range ds.length, C ((2:ℤ)^(ds.take j).sum)*X^(ds.length-1-j) ∧
    (run x ds).2 = (2:ℤ)^ds.sum := by
  induction ds using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton ds d ih =>
    have hv : run x (ds++[d]) = act (run x ds) d := by simp [run,List.foldl_append]
    rw [hv]
    simp only [act,ih.1,ih.2,List.length_append,List.length_singleton,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,pow_add]
    refine ⟨?_,True.intro⟩
    rw [sum_range_succ,mul_add,mul_sum]
    have hs : ∑ j ∈ range ds.length, X*(C ((2:ℤ)^(ds.take j).sum)*X^(ds.length-1-j)) =
        ∑ j ∈ range ds.length, C ((2:ℤ)^((ds++[d]).take j).sum)*X^(ds.length+1-1-j) := by
      apply sum_congr rfl
      intro j hj
      have hh := mem_range.mp hj
      rw [List.take_append_of_le_length hh.le,show ds.length+1-1-j=(ds.length-1-j)+1 by omega,pow_succ]
      ring
    rw [hs,List.take_append_of_le_length (le_refl ds.length)]
    simp
    ring

theorem eval_run {x : ℕ} {ds : List ℕ} (ha : Arrives x ds) (P : Polynomial ℤ) (b : ℤ)
    (hp : P.eval 3=b*x) : ((ds.foldl act (P,b)).1).eval 3=(ds.foldl act (P,b)).2 := by
  induction ds generalizing x P b with
  | nil =>
    change x=1 at ha
    simpa [ha] using hp
  | cons d ds ih =>
    obtain ⟨_,_,_,hd,_,har⟩ := ha
    apply ih har (X*P+C b) (b*2^d)
    have h : ((3*x+1)/2^d:ℕ)*2^d=3*x+1 := Nat.div_mul_cancel hd
    have hz : (↑((3*x+1)/2^d):ℤ)*2^d=3*x+1 := by exact_mod_cast h
    simp only [eval_add,eval_mul,eval_X,eval_C,hp]
    linear_combination -b*hz

theorem degree_run (x : ℕ) (hx : x≠0) (ds : List ℕ) :
    (run x ds).1.natDegree=ds.length ∧ (run x ds).1.leadingCoeff=(x:ℤ) := by
  induction ds using List.reverseRecOn with
  | nil => simp only [run,List.foldl_nil,natDegree_C,List.length_nil,leadingCoeff_C,and_self]
  | append_singleton ds d ih =>
    have hv : run x (ds++[d]) = act (run x ds) d := by simp [run,List.foldl_append]
    rw [hv]
    have hn : (run x ds).1≠0 := by
      intro h; have hz := ih.2; rw [h,leadingCoeff_zero] at hz; exact hx (by exact_mod_cast hz.symm)
    have hd : (X*(run x ds).1).natDegree=ds.length+1 := by
      rw [natDegree_mul X_ne_zero hn,natDegree_X,ih.1,Nat.add_comm]
    have hlt : (C (run x ds).2).natDegree < (X*(run x ds).1).natDegree := by simp [hd]
    simp only [act,natDegree_add_eq_left_of_natDegree_lt hlt,hd,List.length_append,List.length_singleton,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),leadingCoeff_mul,leadingCoeff_X,one_mul,ih.2,and_self]

end CollatzRowPolynomial

open CollatzRowPolynomial Polynomial OMA.S_oeis_a271082 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271082.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x ds
    change (run x ds).1-C (run x ds).2=_
    rw [(formula x ds).1,(formula x ds).2]
  · intro x ds hne ha
    have hx : x≠0 := by cases ds with
      | nil => contradiction
      | cons d ds => have h := ha.1; omega
    obtain ⟨hd,hc⟩ := degree_run x hx ds
    have hlt : (C (run x ds).2).natDegree < (run x ds).1.natDegree := by
      simp [hd,List.length_pos_iff.mpr hne]
    change ((run x ds).1-C (run x ds).2).eval 3=0 ∧ _ ∧ _
    refine ⟨?_,(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd,
      (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).trans hc⟩
    rw [eval_sub,eval_C,show (run x ds).1.eval 3=(run x ds).2 from eval_run ha _ _ (by simp),sub_self]
  · norm_num [rowPolynomial]; ring
  · norm_num [rowPolynomial]; ring
