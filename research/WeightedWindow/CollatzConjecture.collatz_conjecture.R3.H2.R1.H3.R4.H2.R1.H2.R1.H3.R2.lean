import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1

/-! From homogeneous inverse-word counts and a finite-path distortion bound to fixed-width
weighted predecessor counts. The count specializes the fixed-total word estimate in
Wren, paper 10/v3, Lemma 3.1 and Remark 3.3'. The distortion follows from
Nikzad, Frinkle and Bagherzadeh, finite nonrepeating path residue bound, Hexagon 2611.00033v1. -/

-- Credit: @ilpoli
namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R2
open Finset

/-- Fixed-total counting in one virtual octave. The bound is uniform in the target M. -/
def H1 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ M : ℕ, 1 < M → M%2=1 → M%3=1 →
    ∃ k : ℕ, ∀ j ≥ k, ∃ F : Finset (List ℕ),
      2^j ≤ c*M*F.card ∧ ∀ w ∈ F, (∀ e ∈ w, 1 ≤ e) ∧
        3^w.length*2^(j-1) ≤ 2^w.sum*M ∧ 2^w.sum*M ≤ 3^w.length*2^j ∧
        ∃ x : ℕ, 0 < x ∧ x%2=1 ∧ 3^w.length*x+(w.foldr (fun e (p : ℕ × ℕ) => (3*p.1,p.1+2^e*p.2)) (1,0)).2=2^w.sum*M

/-- A factor of two suffices for the source-size distortion on a nonperiodic path. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 < M → M%2=1 →
    (∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
      3^u.length*M+(u.foldr (fun e (p : ℕ × ℕ) => (3*p.1,p.1+2^e*p.2)) (1,0)).2 ≠ 2^u.sum*M) →
    ∀ w : List ℕ, (∀ e ∈ w, 1 ≤ e) → ∀ x : ℕ, 0 < x → x%2=1 →
      3^w.length*x+(w.foldr (fun e (p : ℕ × ℕ) => (3*p.1,p.1+2^e*p.2)) (1,0)).2=2^w.sum*M → 2^w.sum*M ≤ 2*(3^w.length*x)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1.H3 := by
  intro count dist
  obtain ⟨c,hc,counts⟩ := count
  refine ⟨1,1,1,3,c,by decide,hc,?_⟩
  intro M hM odd tern acyclic
  obtain ⟨k,hk⟩ := counts M hM odd (by simpa using tern)
  refine ⟨max 3 (k+1),le_max_left _ _,?_⟩
  intro j hj
  have j3 : 3 ≤ j := le_trans (le_max_left _ _) hj
  have klt : k+1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨F,mass,words⟩ := hk (j-1) (by omega)
  have f1 : ∀ w ∈ F, ((M : ℚ) / 2^(j-1)) ≤
      ((3^w.length : ℕ) : ℚ) / ((2^w.sum : ℕ) : ℚ) := by
    intro w hw
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast (show M*2^w.sum ≤ 3^w.length*2^(j-1) by simpa [Nat.mul_comm] using (words w hw).2.2.1)
  refine ⟨F,?_,?_⟩
  · intro w hw
    obtain ⟨letters,lo,hi,x,hx,oddx,eq⟩ := words w hw
    have d := dist M hM odd acyclic w letters x hx oddx eq
    have doubled : 2^((j-1)-1)=2*2^(j-3) := by
      rw [show j-1-1=j-3+1 by omega,pow_succ,Nat.mul_comm]
    have strict : 2^(j-1) < (2:ℕ)^j := Nat.pow_lt_pow_right (by decide) (by omega)
    have order : 3^w.length*2^(j-1) < 3^w.length*2^j := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    rw [doubled] at lo
    have xl : 3^w.length*2^(j-3) ≤ 3^w.length*x := by nlinarith only [lo,d]
    refine ⟨letters,?_,?_,?_⟩
    · omega
    · omega
    · rw [←eq,Nat.add_sub_cancel]
      exact dvd_mul_right _ _
  · have total := Finset.sum_le_sum f1
    rw [Finset.sum_const, nsmul_eq_mul] at total
    have massQ : (2:ℚ)^(j-1) ≤ (c:ℚ)*M*F.card := by exact_mod_cast mass
    have norm : (1:ℚ) ≤ (c:ℚ)*(F.card * ((M:ℚ)/2^(j-1))) := by
      field_simp
      nlinarith only [massQ]
    exact norm.trans (mul_le_mul_of_nonneg_left total (by positivity))

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R2
