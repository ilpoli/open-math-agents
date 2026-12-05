import OMAStatements.S_mo_403543

open OMA.S_mo_403543

namespace OMA.P_mo_403543

/-! ### Part 0: Base-`p` truncation bound -/

lemma padicTrunc_lt (p : ℕ) :
    ∀ (N : ℕ) (x : Fin (N + 1) → ℕ), (∀ j, x j < p) → padicTrunc p N x < p ^ (N + 1)
  | 0, x, hx => by
    simpa [padicTrunc] using hx 0
  | N + 1, x, hx => by
    unfold padicTrunc
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin (N + 1), x i.castSucc * p ^ (i : ℕ) < p ^ (N + 1) :=
      padicTrunc_lt p N (fun i => x i.castSucc) (fun i => hx i.castSucc)
    have hlast : x (Fin.last (N + 1)) + 1 ≤ p := hx (Fin.last (N + 1))
    have hpow : (x (Fin.last (N + 1)) + 1) * p ^ (N + 1) ≤ p * p ^ (N + 1) :=
      Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    calc
      ∑ i : Fin (N + 1), x i.castSucc * p ^ (i : ℕ) + x (Fin.last (N + 1)) * p ^ (N + 1)
          < p ^ (N + 1) + x (Fin.last (N + 1)) * p ^ (N + 1) := by omega
      _ = (x (Fin.last (N + 1)) + 1) * p ^ (N + 1) := by ring
      _ ≤ p * p ^ (N + 1) := hpow
      _ = p ^ (N + 1 + 1) := (pow_succ' p (N + 1)).symm

/-! ### Part 1: Extended Euclidean Algorithm invariants and logarithmic termination -/

private def EEAInv (M u : ℕ) (s : EEAState) : Prop :=
  s.rCurr < s.rPrev ∧
  s.tPrev * s.tCurr ≤ 0 ∧
  1 ≤ s.tCurr.natAbs ∧
  s.tPrev.natAbs ≤ s.tCurr.natAbs ∧
  (s.rPrev : ℤ) ≡ s.tPrev * (u : ℤ) [ZMOD (M : ℤ)] ∧
  (s.rCurr : ℤ) ≡ s.tCurr * (u : ℤ) [ZMOD (M : ℤ)]

private lemma natAbs_le_sub_mul {t0 t1 : ℤ} {q : ℕ}
    (hsign : t0 * t1 ≤ 0) (hq : 1 ≤ q) :
    t1.natAbs ≤ (t0 - (q : ℤ) * t1).natAbs := by
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  rcases le_or_gt 0 t1 with h1 | h1
  · rcases eq_or_lt_of_le h1 with rfl | h1pos
    · simp
    · have h0 : t0 ≤ 0 := by nlinarith
      have hle : t0 - (q : ℤ) * t1 ≤ -t1 := by nlinarith
      zify
      rw [abs_of_pos h1pos, abs_of_nonpos (by linarith)]
      linarith
  · have h0 : 0 ≤ t0 := by nlinarith
    have hge : -t1 ≤ t0 - (q : ℤ) * t1 := by nlinarith
    zify
    rw [abs_of_neg h1, abs_of_nonneg (by linarith)]
    linarith

private lemma eeaStep_inv {M u : ℕ} {s : EEAState} (hs : EEAInv M u s) :
    EEAInv M u (eeaStep s) := by
  unfold eeaStep
  split_ifs with h0
  · exact hs
  · rcases hs with ⟨hlt, hsign, hpos, hmono, hmodP, hmodC⟩
    dsimp only [EEAInv]
    have hrpos : 0 < s.rCurr := Nat.pos_of_ne_zero h0
    have hq : 1 ≤ s.rPrev / s.rCurr := Nat.div_pos (le_of_lt hlt) hrpos
    have hqZ : (0 : ℤ) ≤ (s.rPrev / s.rCurr : ℕ) := Nat.cast_nonneg _
    have hnat : s.tCurr.natAbs ≤ (s.tPrev - (s.rPrev / s.rCurr : ℕ) * s.tCurr).natAbs :=
      natAbs_le_sub_mul hsign hq
    refine ⟨Nat.mod_lt _ hrpos, ?_, le_trans hpos hnat, hnat, hmodC, ?_⟩
    · have hsq : 0 ≤ s.tCurr * s.tCurr := mul_self_nonneg s.tCurr
      nlinarith
    · have hdiv : ((s.rPrev % s.rCurr : ℕ) : ℤ) =
          (s.rPrev : ℤ) - ((s.rPrev / s.rCurr : ℕ) : ℤ) * (s.rCurr : ℤ) := by
        have h : ((s.rPrev % s.rCurr : ℕ) : ℤ) + (s.rCurr : ℤ) * ((s.rPrev / s.rCurr : ℕ) : ℤ) =
            (s.rPrev : ℤ) := by
          exact_mod_cast Nat.mod_add_div s.rPrev s.rCurr
        linarith
      rw [hdiv]
      have hmul : ((s.rPrev / s.rCurr : ℕ) : ℤ) * (s.rCurr : ℤ) ≡
          ((s.rPrev / s.rCurr : ℕ) : ℤ) * (s.tCurr * (u : ℤ)) [ZMOD (M : ℤ)] :=
        hmodC.mul_left _
      have hsub := hmodP.sub hmul
      simpa [sub_mul, mul_assoc] using hsub

private lemma eeaIter_inv {M u : ℕ} (hu : u < M) : ∀ k : ℕ, EEAInv M u (eeaIter M u k)
  | 0 => by
    simp only [EEAInv, eeaIter]
    refine ⟨hu, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp [Int.ModEq]
    · simp [Int.ModEq]
  | k + 1 => eeaStep_inv (eeaIter_inv hu k)

private lemma eeaIter_rPrev_eq {M u : ℕ} :
    ∀ k : ℕ, (eeaIter M u k).rCurr ≠ 0 →
      (eeaIter M u (k + 1)).rPrev = eeaR M u (k + 1) := by
  intro k hne
  simp [eeaIter, eeaStep, hne, eeaR]

private lemma eeaR_modEq {M u : ℕ} (hu : u < M) :
    ∀ k : ℕ, (eeaR M u k : ℤ) ≡ eeaT M u k * (u : ℤ) [ZMOD (M : ℤ)]
  | 0 => by simp [eeaR, eeaT, Int.ModEq]
  | k + 1 => (eeaIter_inv hu k).2.2.2.2.2

private lemma eeaT_natAbs_pos {M u : ℕ} (hu : u < M) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ (eeaT M u k).natAbs
  | 0, hk => by omega
  | k + 1, _ => (eeaIter_inv hu k).2.2.1

private lemma eeaT_natAbs_step {M u : ℕ} (hu : u < M) (k : ℕ) :
    (eeaT M u (k + 1)).natAbs ≤ (eeaT M u (k + 2)).natAbs := by
  simp only [eeaT, eeaIter, eeaStep]
  split_ifs with h0
  · exact le_rfl
  · have inv := eeaIter_inv hu k
    have hrpos : 0 < (eeaIter M u k).rCurr := Nat.pos_of_ne_zero h0
    have hq : 1 ≤ (eeaIter M u k).rPrev / (eeaIter M u k).rCurr :=
      Nat.div_pos (le_of_lt inv.1) hrpos
    exact natAbs_le_sub_mul inv.2.1 hq

private lemma eeaT_natAbs_mono {M u : ℕ} (hu : u < M) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (eeaT M u j).natAbs ≤ (eeaT M u k).natAbs := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hjm ih =>
    have hm : 1 ≤ m := le_trans hj hjm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact le_trans ih (eeaT_natAbs_step hu m')

private lemma eeaR_step_le {M u : ℕ} (hu : u < M) :
    ∀ k : ℕ, eeaR M u (k + 1) ≤ eeaR M u k
  | 0 => le_of_lt hu
  | k + 1 => by
    simp only [eeaR, eeaIter, eeaStep]
    split_ifs with h0
    · exact le_rfl
    · exact le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero h0))

private lemma eeaR_antitone {M u : ℕ} (hu : u < M) {j k : ℕ} (hjk : j ≤ k) :
    eeaR M u k ≤ eeaR M u j := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (eeaR_step_le hu _) ih

private lemma eeaR_step_lt_of_pos {M u : ℕ} (hu : u < M) :
    ∀ k : ℕ, 0 < eeaR M u (k + 1) → eeaR M u (k + 1) < eeaR M u k
  | 0, _ => hu
  | k + 1, hpos => by
    simp only [eeaR, eeaIter, eeaStep] at hpos ⊢
    split_ifs with h0
    · simp [h0] at hpos
    · exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)

private lemma eeaR_strict_anti_of_pos {M u : ℕ} (hu : u < M) {j k : ℕ}
    (hjk : j < k) (hpos : 0 < eeaR M u k) :
    eeaR M u k < eeaR M u j := by
  have hle : j + 1 ≤ k := hjk
  calc
    eeaR M u k ≤ eeaR M u (j + 1) := eeaR_antitone hu hle
    _ < eeaR M u j := eeaR_step_lt_of_pos hu j (lt_of_lt_of_le hpos (eeaR_antitone hu hle))

private lemma mod_two_mul_lt {a b : ℕ} (hb0 : 0 < b) (hba : b < a) :
    2 * (a % b) < a := by
  by_cases h : 2 * b ≤ a
  · have hlt : a % b < b := Nat.mod_lt a hb0
    omega
  · have hq : a / b = 1 := by
      have h1 : 1 ≤ a / b := Nat.div_pos (le_of_lt hba) hb0
      have h2 : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdiv := Nat.mod_add_div a b
    rw [hq, mul_one] at hdiv
    omega

private lemma eeaR_halving {M u : ℕ} (hu : u < M) (k : ℕ) :
    2 * eeaR M u (k + 2) ≤ eeaR M u k := by
  cases k with
  | zero =>
    by_cases h0 : u = 0
    · simp [eeaR, eeaIter, eeaStep, h0]
    · simp only [eeaR, eeaIter, eeaStep, h0, ite_false]
      exact le_of_lt (mod_two_mul_lt (Nat.pos_of_ne_zero h0) hu)
  | succ k =>
    change 2 * (eeaStep (eeaStep (eeaIter M u k))).rCurr ≤ (eeaIter M u k).rCurr
    set s := eeaIter M u k
    by_cases h1 : s.rCurr = 0
    · simp [eeaStep, h1]
    · by_cases h2 : s.rPrev % s.rCurr = 0
      · simp [eeaStep, h1, h2]
      · simp only [eeaStep, h1, h2, ite_false]
        exact le_of_lt (mod_two_mul_lt (Nat.pos_of_ne_zero h2) (Nat.mod_lt _ (Nat.pos_of_ne_zero h1)))

private lemma eeaR_two_mul_bound {M u : ℕ} (hu : u < M) :
    ∀ m : ℕ, 2 ^ m * eeaR M u (2 * m) ≤ M
  | 0 => by simp [eeaR]
  | m + 1 => by
    have ih := eeaR_two_mul_bound hu m
    have hhalf : 2 * eeaR M u (2 * m + 2) ≤ eeaR M u (2 * m) := eeaR_halving hu (2 * m)
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    calc
      2 ^ (m + 1) * eeaR M u (2 * m + 2)
          = 2 ^ m * (2 * eeaR M u (2 * m + 2)) := by ring
      _ ≤ 2 ^ m * eeaR M u (2 * m) := Nat.mul_le_mul_left _ hhalf
      _ ≤ M := ih

lemma eeaR_eq_zero_at_bound {M u : ℕ} (hu : u < M) :
    eeaR M u (2 * Nat.log 2 M + 2) = 0 := by
  have h1 : 2 ^ (Nat.log 2 M + 1) * eeaR M u (2 * (Nat.log 2 M + 1)) ≤ M :=
    eeaR_two_mul_bound hu (Nat.log 2 M + 1)
  have h2 : M < 2 ^ (Nat.log 2 M + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) M
  have heq : 2 * (Nat.log 2 M + 1) = 2 * Nat.log 2 M + 2 := by ring
  rw [heq] at h1
  by_contra hne
  have hpos : 1 ≤ eeaR M u (2 * Nat.log 2 M + 2) := Nat.pos_of_ne_zero hne
  have h3 : 2 ^ (Nat.log 2 M + 1) * 1 ≤ 2 ^ (Nat.log 2 M + 1) * eeaR M u (2 * Nat.log 2 M + 2) :=
    Nat.mul_le_mul_left _ hpos
  omega

private lemma eeaIter_eq_iterate (M u : ℕ) :
    ∀ k : ℕ, eeaIter M u k = eeaStep^[k] ⟨M, u, 0, 1⟩
  | 0 => rfl
  | k + 1 => by
    rw [eeaIter, eeaIter_eq_iterate M u k, Function.iterate_succ_apply']

/-! ### Part 2: Elementary 2×2 matrix proof of Legendre / EEA rational recovery -/

private structure Mat2 where
  a11 : ℕ
  a12 : ℕ
  a21 : ℕ
  a22 : ℕ

private def prodElem : List ℕ → Mat2
  | [] => ⟨1, 0, 0, 1⟩
  | q :: qs =>
    let P := prodElem qs
    ⟨q * P.a11 + P.a21, q * P.a12 + P.a22, P.a11, P.a12⟩

private lemma prodElem_det :
    ∀ qs : List ℕ,
      ((prodElem qs).a11 : ℤ) * ((prodElem qs).a22 : ℤ) -
      ((prodElem qs).a12 : ℤ) * ((prodElem qs).a21 : ℤ) = (-1 : ℤ) ^ qs.length
  | [] => by simp [prodElem]
  | q :: qs => by
    have ih := prodElem_det qs
    simp only [prodElem, List.length_cons, Nat.cast_add, Nat.cast_mul, pow_succ]
    linarith

private lemma prodElem_le :
    ∀ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) →
      (prodElem qs).a12 ≤ (prodElem qs).a11 ∧ (prodElem qs).a22 ≤ (prodElem qs).a21 + 1 ∧
      (qs ≠ [] → (prodElem qs).a22 ≤ (prodElem qs).a21)
  | [], _ => by simp [prodElem]
  | q :: qs, hqs => by
    have hq : 1 ≤ q := hqs q (List.mem_cons_self ..)
    have htail : ∀ r ∈ qs, 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    rcases prodElem_le qs htail with ⟨h1, h2, h3⟩
    cases qs with
    | nil =>
      simp only [prodElem]
      refine ⟨by omega, by omega, fun _ => by omega⟩
    | cons q' rest =>
      have h3' := h3 (List.cons_ne_nil _ _)
      set Q := prodElem (q' :: rest)
      change q * Q.a12 + Q.a22 ≤ q * Q.a11 + Q.a21 ∧ Q.a12 ≤ Q.a11 + 1 ∧
        (q :: q' :: rest ≠ [] → Q.a12 ≤ Q.a11)
      refine ⟨?_, by omega, fun _ => h1⟩
      exact add_le_add (Nat.mul_le_mul_left q h1) h3'

private lemma prodElem_a12_lt_a11 {qs : List ℕ} (hqs : ∀ q ∈ qs, 1 ≤ q)
    (hb : 2 ≤ (prodElem qs).a11) :
    (prodElem qs).a12 < (prodElem qs).a11 := by
  have hle : (prodElem qs).a12 ≤ (prodElem qs).a11 := (prodElem_le qs hqs).1
  cases qs with
  | nil => simp [prodElem] at hb
  | cons q rest =>
    cases rest with
    | nil =>
      simp only [prodElem] at hb ⊢
      omega
    | cons q' rest' =>
      have hq : 1 ≤ q := hqs q (List.mem_cons_self ..)
      have htail : ∀ r ∈ q' :: rest', 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
      have hle_tail := prodElem_le (q' :: rest') htail
      set Q := prodElem (q' :: rest')
      have h1 : Q.a12 ≤ Q.a11 := hle_tail.1
      have h2 : Q.a22 ≤ Q.a21 := hle_tail.2.2 (List.cons_ne_nil _ _)
      have hdet := prodElem_det (q' :: rest')
      change (Q.a11 : ℤ) * (Q.a22 : ℤ) - (Q.a12 : ℤ) * (Q.a21 : ℤ) =
        (-1 : ℤ) ^ (q' :: rest').length at hdet
      by_contra hge
      have heq : q * Q.a12 + Q.a22 = q * Q.a11 + Q.a21 := by
        change (prodElem (q :: q' :: rest')).a12 = (prodElem (q :: q' :: rest')).a11
        omega
      have hmul : q * Q.a12 ≤ q * Q.a11 := Nat.mul_le_mul_left q h1
      have heq1 : Q.a12 = Q.a11 := by nlinarith
      have heq2 : Q.a22 = Q.a21 := by omega
      rw [heq1, heq2] at hdet
      have hzero : (Q.a11 : ℤ) * (Q.a21 : ℤ) - (Q.a11 : ℤ) * (Q.a21 : ℤ) = 0 := by ring
      rw [hzero] at hdet
      have hne : ((-1 : ℤ) ^ (q' :: rest').length) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact hne hdet.symm

private lemma exists_prodElem_of_coprime :
    ∀ (c b : ℕ), 0 < c → c < b → Nat.Coprime b c → ∀ (wantEven : Bool),
      ∃ qs : List ℕ, (∀ q ∈ qs, 1 ≤ q) ∧
        (prodElem qs).a11 = b ∧ (prodElem qs).a21 = c ∧
        (decide (qs.length % 2 = 0)) = wantEven := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro b hc hcb hcop wantEven
    by_cases hc1 : c = 1
    · subst hc1
      cases wantEven
      · refine ⟨[b], ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_singleton] at hq
          omega
        · simp [prodElem]
        · simp [prodElem]
        · simp
      · refine ⟨[b - 1, 1], ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          omega
        · simp only [prodElem]
          omega
        · simp [prodElem]
        · simp
    · have hc2 : 2 ≤ c := by omega
      set q := b / c
      set r := b % c
      have hq : 1 ≤ q := Nat.div_pos (le_of_lt hcb) hc
      have hrc : r < c := Nat.mod_lt b hc
      have hr0 : 0 < r := by
        by_contra hr
        have hreq : r = 0 := by omega
        have hdvd : c ∣ b := Nat.dvd_of_mod_eq_zero hreq
        have hg : Nat.gcd b c = c := Nat.gcd_eq_right hdvd
        rw [hcop.gcd_eq_one] at hg
        omega
      have hcop_cr : Nat.Coprime c r := by
        rw [Nat.Coprime]
        have hstep : Nat.gcd c (b % c) = Nat.gcd b c := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [hstep, hcop.gcd_eq_one]
      obtain ⟨qs', hqs', ha11, ha21, hpar⟩ := ih r hrc c hr0 hrc hcop_cr (!wantEven)
      refine ⟨q :: qs', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hq
        · exact hqs' x hx'
      · simp only [prodElem, ha11, ha21]
        rw [mul_comm]
        exact Nat.div_add_mod b c
      · simp only [prodElem, ha11]
      · simp only [List.length_cons]
        by_cases hev : qs'.length % 2 = 0
        · have h1 : decide (qs'.length % 2 = 0) = true := decide_eq_true hev
          rw [h1] at hpar
          have h2 : decide ((qs'.length + 1) % 2 = 0) = false := decide_eq_false (by omega)
          rw [h2]
          cases wantEven <;> simp at hpar ⊢
        · have h1 : decide (qs'.length % 2 = 0) = false := decide_eq_false hev
          rw [h1] at hpar
          have h2 : decide ((qs'.length + 1) % 2 = 0) = true := decide_eq_true (by omega)
          rw [h2]
          cases wantEven <;> simp at hpar ⊢

private lemma prodElem_apply_lt :
    ∀ (qs : List ℕ) (x y : ℕ), (∀ q ∈ qs, 1 ≤ q) → 0 < y → y < x →
      0 < (prodElem qs).a21 * x + (prodElem qs).a22 * y ∧
      (prodElem qs).a21 * x + (prodElem qs).a22 * y <
        (prodElem qs).a11 * x + (prodElem qs).a12 * y
  | [], x, y, _, hy, hyx => by
    simp only [prodElem]
    omega
  | q :: qs, x, y, hqs, hy, hyx => by
    have hq : 1 ≤ q := hqs q (List.mem_cons_self ..)
    have htail : ∀ r ∈ qs, 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    rcases prodElem_apply_lt qs x y htail hy hyx with ⟨hpos, hlt⟩
    simp only [prodElem]
    constructor
    · linarith
    · nlinarith

private lemma eeaStep_iterate_prodElem :
    ∀ (qs : List ℕ) (x y : ℕ) (t0 t1 : ℤ),
      (∀ q ∈ qs, 1 ≤ q) → 0 < y → y < x →
      let P := prodElem qs
      eeaStep^[qs.length] ⟨P.a11 * x + P.a12 * y, P.a21 * x + P.a22 * y, t0, t1⟩ =
        ⟨x, y,
          (-1 : ℤ) ^ qs.length * ((P.a22 : ℤ) * t0 - (P.a12 : ℤ) * t1),
          (-1 : ℤ) ^ qs.length * ((P.a11 : ℤ) * t1 - (P.a21 : ℤ) * t0)⟩
  | [], x, y, t0, t1, _, _, _ => by
    simp [prodElem]
  | q :: qs, x, y, t0, t1, hqs, hy, hyx => by
    have hq : 1 ≤ q := hqs q (List.mem_cons_self ..)
    have htail : ∀ r ∈ qs, 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    set Q := prodElem qs
    set r0' := Q.a11 * x + Q.a12 * y
    set r1' := Q.a21 * x + Q.a22 * y
    rcases prodElem_apply_lt qs x y htail hy hyx with ⟨hr1'pos, hr1'lt⟩
    have hr0'pos : 0 < r0' := lt_trans hr1'pos hr1'lt
    have hr0'ne : r0' ≠ 0 := Nat.ne_of_gt hr0'pos
    have hP0 : (prodElem (q :: qs)).a11 * x + (prodElem (q :: qs)).a12 * y = q * r0' + r1' := by
      simp only [prodElem, Q, r0', r1']
      ring
    have hP1 : (prodElem (q :: qs)).a21 * x + (prodElem (q :: qs)).a22 * y = r0' := by
      simp only [prodElem, Q, r0']
    have hdiv : (q * r0' + r1') / r0' = q := by
      rw [mul_comm, Nat.mul_add_div hr0'pos, Nat.div_eq_of_lt hr1'lt, add_zero]
    have hmod : (q * r0' + r1') % r0' = r1' := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1'lt]
    dsimp only
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [hP0, hP1, eeaStep, hr0'ne, ite_false, hdiv, hmod]
    have ih := eeaStep_iterate_prodElem qs x y t1 (t0 - (q : ℤ) * t1) htail hy hyx
    simp only [Q, r0', r1'] at ih ⊢
    rw [ih]
    simp only [prodElem, Nat.cast_add, Nat.cast_mul, pow_succ]
    congr 1 <;> ring

lemma eea_recovers_general (M u : ℕ) (a : ℤ) (b : ℕ)
    (hu : u < M) (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b)
    (hmod : (b : ℤ) * (u : ℤ) ≡ a [ZMOD (M : ℤ)])
    (hbound : 2 * a.natAbs * b < M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Nat.log 2 M + 2 ∧
      eeaR M u k = a.natAbs ∧
      (eeaT M u k).natAbs = b ∧
      eeaT M u k ≠ 0 ∧
      a * eeaT M u k = (b : ℤ) * (eeaR M u k : ℤ) := by
  have hdvd : (M : ℤ) ∣ (b : ℤ) * (u : ℤ) - a := by
    exact (Int.modEq_iff_dvd.mp hmod.symm)
  obtain ⟨c, hc⟩ := hdvd
  -- hc : (b : ℤ) * (u : ℤ) - a = (M : ℤ) * c
  have heq_a : (b : ℤ) * (u : ℤ) - c * (M : ℤ) = a := by linarith
  -- Case 0: a = 0
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hcop
    subst hb1
    simp only [Nat.cast_one, one_mul, sub_zero] at hc heq_a
    have hu0 : u = 0 := by
      have hM : (M : ℤ) ∣ (u : ℤ) := ⟨c, hc⟩
      have hM' : M ∣ u := Int.ofNat_dvd.mp hM
      exact Nat.eq_zero_of_dvd_of_lt hM' hu
    subst hu0
    refine ⟨1, le_rfl, by omega, ?_, ?_, ?_, ?_⟩ <;> simp [eeaR, eeaT, eeaIter]
  -- Now a ≠ 0, so a.natAbs ≥ 1 and M ≥ 3
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
  -- Case 1: b = 1
  by_cases hb1 : b = 1
  · subst hb1
    simp only [Nat.cast_one, one_mul] at hc heq_a
    have h2a : 2 * a.natAbs < M := by omega
    have huZ : (u : ℤ) < (M : ℤ) := by exact_mod_cast hu
    have h2aZ : 2 * (a.natAbs : ℤ) < (M : ℤ) := by exact_mod_cast h2a
    have ha_posZ : (1 : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast ha_pos
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · -- a < 0: u = M - a.natAbs, k = 2
      have ha_eq : a = -(a.natAbs : ℤ) := by omega
      have hu_eq : u = M - a.natAbs := by
        have hsum : (u : ℤ) + (a.natAbs : ℤ) = c * (M : ℤ) := by linarith
        have hc1 : c = 1 := by nlinarith
        rw [hc1, one_mul] at hsum
        omega
      have hu_pos : 0 < u := by omega
      have hu_ne : u ≠ 0 := Nat.ne_of_gt hu_pos
      have hdiv : M / u = 1 := by
        have h1 : 1 ≤ M / u := Nat.div_pos (le_of_lt hu) hu_pos
        have h2 : M / u < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hmodM : M % u = a.natAbs := by
        have h := Nat.mod_add_div M u
        rw [hdiv, mul_one] at h
        omega
      refine ⟨2, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simp [eeaR, eeaIter, eeaStep, hu_ne, hmodM]
      · simp [eeaT, eeaIter, eeaStep, hu_ne, hdiv]
      · simp [eeaT, eeaIter, eeaStep, hu_ne, hdiv]
      · simp only [eeaR, eeaT, eeaIter, eeaStep, hu_ne, ite_false, hmodM, hdiv]
        conv_lhs => rw [ha_eq]
        ring
    · -- a > 0: u = a.natAbs, k = 1
      have ha_eq : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hapos)).symm
      have hu_eq : u = a.natAbs := by
        have hdiff : (u : ℤ) - (a.natAbs : ℤ) = c * (M : ℤ) := by linarith
        have hc0 : c = 0 := by nlinarith
        rw [hc0, zero_mul] at hdiff
        omega
      refine ⟨1, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simp [eeaR, eeaIter, hu_eq]
      · simp [eeaT, eeaIter]
      · simp [eeaT, eeaIter]
      · simp only [eeaR, eeaT, eeaIter, hu_eq]
        conv_lhs => rw [ha_eq]
        ring
  -- Case 2: b ≥ 2 and a ≠ 0
  have hb2 : 2 ≤ b := by omega
  have ha_abs_lt : (a.natAbs : ℤ) < (M : ℤ) := by
    have : a.natAbs < M := by nlinarith
    exact_mod_cast this
  have ha_lo : -(M : ℤ) < a := by
    have h := neg_abs_le a
    have habs : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    linarith
  have ha_hi : a < (M : ℤ) := by
    have h := le_abs_self a
    have habs : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    linarith
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · have ha_bu : a = (b : ℤ) * (u : ℤ) := by linarith
      have hdvd_b : b ∣ a.natAbs := by
        have h1 : (b : ℤ) ∣ a := ⟨u, ha_bu⟩
        exact Int.ofNat_dvd_left.mp h1
      have hg : Nat.gcd a.natAbs b = b := Nat.gcd_eq_right hdvd_b
      rw [hcop.gcd_eq_one] at hg
      omega
    · have : c ≤ -1 := by omega
      have : (M : ℤ) ≤ a := by nlinarith
      linarith
  have hc_lt_b : c < (b : ℤ) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have ha_eq : -a = (b : ℤ) * ((M : ℤ) - (u : ℤ)) := by linarith
      have hdvd_b : b ∣ a.natAbs := by
        have h1 : (b : ℤ) ∣ a := ⟨-((M : ℤ) - (u : ℤ)), by linarith⟩
        exact Int.ofNat_dvd_left.mp h1
      have hg : Nat.gcd a.natAbs b = b := Nat.gcd_eq_right hdvd_b
      rw [hcop.gcd_eq_one] at hg
      omega
    · have : (b : ℤ) + 1 ≤ c := by omega
      have : (M : ℤ) ≤ -a := by nlinarith
      linarith
  set cNat : ℕ := c.toNat
  have hcNat_cast : (cNat : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hc_pos)
  have hcNat_pos : 0 < cNat := by omega
  have hcNat_lt : cNat < b := by omega
  have hcop_bc : Nat.Coprime b cNat := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd b cNat ∣ b := Nat.gcd_dvd_left b cNat
    have hd2 : Nat.gcd b cNat ∣ cNat := Nat.gcd_dvd_right b cNat
    have hda : Nat.gcd b cNat ∣ a.natAbs := by
      have hd1Z : ((Nat.gcd b cNat : ℕ) : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hd1
      have hd2Z : ((Nat.gcd b cNat : ℕ) : ℤ) ∣ (cNat : ℤ) := Int.ofNat_dvd.mpr hd2
      have hdaZ : ((Nat.gcd b cNat : ℕ) : ℤ) ∣ a := by
        rw [← heq_a, ← hcNat_cast]
        exact dvd_sub (dvd_mul_of_dvd_left hd1Z _) (dvd_mul_of_dvd_left hd2Z _)
      exact Int.ofNat_dvd_left.mp hdaZ
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hd1)
  obtain ⟨qs, hqs, ha11, ha21, hpar⟩ :=
    exists_prodElem_of_coprime cNat b hcNat_pos hcNat_lt hcop_bc (decide (0 < a))
  set P := prodElem qs
  set m := qs.length
  have hdet := prodElem_det qs
  change (P.a11 : ℤ) * (P.a22 : ℤ) - (P.a12 : ℤ) * (P.a21 : ℤ) = (-1 : ℤ) ^ m at hdet
  have hsign_a : (-1 : ℤ) ^ m * a = (a.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · have hfalse : decide (0 < a) = false := decide_eq_false (not_lt_of_ge (le_of_lt haneg))
      rw [hfalse] at hpar
      have hodd : m % 2 = 1 := by
        have : ¬ (m % 2 = 0) := of_decide_eq_false hpar
        omega
      have hpow : (-1 : ℤ) ^ m = -1 := by
        rw [← Nat.div_add_mod m 2, hodd, pow_add, pow_mul]
        norm_num
      rw [hpow]
      omega
    · have htrue : decide (0 < a) = true := decide_eq_true hapos
      rw [htrue] at hpar
      have heven : m % 2 = 0 := of_decide_eq_true hpar
      have hpow : (-1 : ℤ) ^ m = 1 := by
        rw [← Nat.div_add_mod m 2, heven, pow_add, pow_mul]
        norm_num
      rw [hpow, Int.natAbs_of_nonneg (le_of_lt hapos)]
      ring
  have hsign_a' : a = (-1 : ℤ) ^ m * (a.natAbs : ℤ) := by
    have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      a = 1 * a := (one_mul a).symm
      _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * a := by rw [hsq]
      _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * a) := by ring
      _ = (-1 : ℤ) ^ m * (a.natAbs : ℤ) := by rw [hsign_a]
  -- Solve P * (x, y) = (M, u) with y = a.natAbs
  set y : ℕ := a.natAbs
  set xZ : ℤ := (-1 : ℤ) ^ m * ((P.a22 : ℤ) * (M : ℤ) - (P.a12 : ℤ) * (u : ℤ))
  have hM_eq : (P.a11 : ℤ) * xZ + (P.a12 : ℤ) * (y : ℤ) = (M : ℤ) := by
    have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
      rw [← mul_pow]
      norm_num
    have hlin : (P.a11 : ℤ) * ((P.a22 : ℤ) * (M : ℤ) - (P.a12 : ℤ) * (u : ℤ)) +
        (P.a12 : ℤ) * a =
        ((P.a11 : ℤ) * (P.a22 : ℤ) - (P.a12 : ℤ) * (P.a21 : ℤ)) * (M : ℤ) := by
      rw [← heq_a, ← hcNat_cast, ← ha11, ← ha21]
      ring
    calc
      (P.a11 : ℤ) * xZ + (P.a12 : ℤ) * (y : ℤ)
          = (-1 : ℤ) ^ m * ((P.a11 : ℤ) * ((P.a22 : ℤ) * (M : ℤ) - (P.a12 : ℤ) * (u : ℤ)) +
              (P.a12 : ℤ) * a) := by
            simp only [xZ, y, ← hsign_a]
            ring
      _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * (M : ℤ)) := by rw [hlin, hdet]
      _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (M : ℤ) := by ring
      _ = (M : ℤ) := by rw [hsq, one_mul]
  have hu_eq : (P.a21 : ℤ) * xZ + (P.a22 : ℤ) * (y : ℤ) = (u : ℤ) := by
    have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
      rw [← mul_pow]
      norm_num
    have hlin : (P.a21 : ℤ) * ((P.a22 : ℤ) * (M : ℤ) - (P.a12 : ℤ) * (u : ℤ)) +
        (P.a22 : ℤ) * a =
        ((P.a11 : ℤ) * (P.a22 : ℤ) - (P.a12 : ℤ) * (P.a21 : ℤ)) * (u : ℤ) := by
      rw [← heq_a, ← hcNat_cast, ← ha11, ← ha21]
      ring
    calc
      (P.a21 : ℤ) * xZ + (P.a22 : ℤ) * (y : ℤ)
          = (-1 : ℤ) ^ m * ((P.a21 : ℤ) * ((P.a22 : ℤ) * (M : ℤ) - (P.a12 : ℤ) * (u : ℤ)) +
              (P.a22 : ℤ) * a) := by
            simp only [xZ, y, ← hsign_a]
            ring
      _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * (u : ℤ)) := by rw [hlin, hdet]
      _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * (u : ℤ) := by ring
      _ = (u : ℤ) := by rw [hsq, one_mul]
  have ha12_lt : P.a12 < P.a11 := prodElem_a12_lt_a11 hqs (by rw [ha11]; exact hb2)
  have hxZ_gt_y : (y : ℤ) < xZ := by
    have h1 : (P.a11 : ℤ) * (y : ℤ) < (P.a11 : ℤ) * xZ := by
      have hM_gt : 2 * (y : ℤ) * (P.a11 : ℤ) < (M : ℤ) := by
        rw [ha11]
        exact_mod_cast hbound
      have ha12_le : (P.a12 : ℤ) < (P.a11 : ℤ) := by exact_mod_cast ha12_lt
      nlinarith
    have hbZ : (0 : ℤ) < (P.a11 : ℤ) := by
      rw [ha11]
      exact_mod_cast hb
    nlinarith
  set x : ℕ := xZ.toNat
  have hx_cast : (x : ℤ) = xZ := Int.toNat_of_nonneg (by omega)
  have hy_pos : 0 < y := ha_pos
  have hy_lt_x : y < x := by omega
  have hM_nat : P.a11 * x + P.a12 * y = M := by
    zify
    rw [hx_cast]
    exact hM_eq
  have hu_nat : P.a21 * x + P.a22 * y = u := by
    zify
    rw [hx_cast]
    exact hu_eq
  have hiter : eeaIter M u m =
      ⟨x, y, (-1 : ℤ) ^ m * (-(P.a12 : ℤ)), (-1 : ℤ) ^ m * (P.a11 : ℤ)⟩ := by
    rw [eeaIter_eq_iterate, ← hM_nat, ← hu_nat]
    have h := eeaStep_iterate_prodElem qs x y 0 1 hqs hy_pos hy_lt_x
    simpa [P, m] using h
  have hR : eeaR M u (m + 1) = a.natAbs := by
    simp [eeaR, hiter, y]
  have hT : eeaT M u (m + 1) = (-1 : ℤ) ^ m * (b : ℤ) := by
    simp [eeaT, hiter, ha11]
  have hk_bound : m + 1 ≤ 2 * Nat.log 2 M + 2 := by
    by_contra hgt
    have hle : 2 * Nat.log 2 M + 2 ≤ m + 1 := by omega
    have h0 : eeaR M u (m + 1) ≤ eeaR M u (2 * Nat.log 2 M + 2) := eeaR_antitone hu hle
    rw [eeaR_eq_zero_at_bound hu, hR] at h0
    omega
  refine ⟨m + 1, by omega, hk_bound, hR, ?_, ?_, ?_⟩
  · rw [hT, Int.natAbs_mul, Int.natAbs_pow]
    simp
  · rw [hT]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb))
  · rw [hR, hT]
    have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      a * ((-1 : ℤ) ^ m * (b : ℤ))
          = ((-1 : ℤ) ^ m * (a.natAbs : ℤ)) * ((-1 : ℤ) ^ m * (b : ℤ)) := by rw [← hsign_a']
      _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * ((b : ℤ) * (a.natAbs : ℤ)) := by ring
      _ = (b : ℤ) * (a.natAbs : ℤ) := by rw [hsq, one_mul]

/-! ### Part 3: Wang's algorithm specification and uniqueness -/

private lemma eeaFirstLeAux_spec (M u A : ℕ) :
    ∀ (fuel k : ℕ), eeaR M u (k + fuel) ≤ A →
      let m := eeaFirstLeAux M u A k fuel
      k ≤ m ∧ m ≤ k + fuel ∧ eeaR M u m ≤ A ∧ ∀ j, k ≤ j → j < m → A < eeaR M u j
  | 0, k, hle => by
    simp only [eeaFirstLeAux, add_zero] at hle ⊢
    exact ⟨le_rfl, le_rfl, hle, fun j hj1 hj2 => by omega⟩
  | fuel + 1, k, hle => by
    simp only [eeaFirstLeAux]
    split_ifs with hk
    · exact ⟨le_rfl, by omega, hk, fun j hj1 hj2 => by omega⟩
    · have hle' : eeaR M u ((k + 1) + fuel) ≤ A := by
        simpa [add_assoc, add_comm, add_left_comm] using hle
      obtain ⟨h1, h2, h3, h4⟩ := eeaFirstLeAux_spec M u A fuel (k + 1) hle'
      refine ⟨by omega, by omega, h3, ?_⟩
      intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        omega
      · exact h4 j (by omega) hj2

private lemma wangIndex_spec {M u A : ℕ} (hu : u < M) :
    let k := wangIndex M u A
    1 ≤ k ∧ k ≤ 2 * Nat.log 2 M + 2 ∧ eeaR M u k ≤ A ∧
      ∀ j, 1 ≤ j → j < k → A < eeaR M u j := by
  have h0 : eeaR M u (1 + (2 * Nat.log 2 M + 1)) ≤ A := by
    have heq : 1 + (2 * Nat.log 2 M + 1) = 2 * Nat.log 2 M + 2 := by ring
    rw [heq, eeaR_eq_zero_at_bound hu]
    exact Nat.zero_le A
  dsimp only [wangIndex]
  obtain ⟨h1, h2, h3, h4⟩ := eeaFirstLeAux_spec M u A (2 * Nat.log 2 M + 1) 1 h0
  exact ⟨h1, by omega, h3, h4⟩

private lemma rat_eq_of_cross_mul {a a' : ℤ} {b b' : ℕ}
    (hb : 0 < b) (hb' : 0 < b') (hcross : a' * (b : ℤ) = a * (b' : ℤ)) :
    (a' : ℚ) / (b' : ℚ) = (a : ℚ) / (b : ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hb'Q : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb')
  rw [div_eq_div_iff hb'Q hbQ]
  exact_mod_cast hcross

lemma rat_eq_of_eea_cross {a t : ℤ} {r b : ℕ}
    (hb : 0 < b) (ht : t ≠ 0) (hcross : a * t = (b : ℤ) * (r : ℤ)) :
    (r : ℚ) / (t : ℚ) = (a : ℚ) / (b : ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have htQ : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  rw [div_eq_div_iff htQ hbQ]
  have hcast : (r : ℚ) * (b : ℚ) = (a : ℚ) * (t : ℚ) := by
    exact_mod_cast (by linarith : (r : ℤ) * (b : ℤ) = a * t)
  exact hcast

lemma wang_uniqueness_general {M u A B : ℕ}
    (hAB : 2 * A * B < M) {a a' : ℤ} {b b' : ℕ}
    (hb : 0 < b) (hb' : 0 < b')
    (haA : a.natAbs ≤ A) (hbB : b ≤ B) (ha'A : a'.natAbs ≤ A) (hb'B : b' ≤ B)
    (hmod : (b : ℤ) * (u : ℤ) ≡ a [ZMOD (M : ℤ)])
    (hmod' : (b' : ℤ) * (u : ℤ) ≡ a' [ZMOD (M : ℤ)]) :
    a' * (b : ℤ) = a * (b' : ℤ) ∧ (a' : ℚ) / (b' : ℚ) = (a : ℚ) / (b : ℚ) := by
  have hdiff_mod : a' * (b : ℤ) ≡ a * (b' : ℤ) [ZMOD (M : ℤ)] := by
    have h1 : (b' : ℤ) * (u : ℤ) * (b : ℤ) ≡ a' * (b : ℤ) [ZMOD (M : ℤ)] := hmod'.mul_right _
    have h2 : (b : ℤ) * (u : ℤ) * (b' : ℤ) ≡ a * (b' : ℤ) [ZMOD (M : ℤ)] := hmod.mul_right _
    have heq : (b' : ℤ) * (u : ℤ) * (b : ℤ) = (b : ℤ) * (u : ℤ) * (b' : ℤ) := by ring
    rw [heq] at h1
    exact h1.symm.trans h2
  have hdvd : (M : ℤ) ∣ a' * (b : ℤ) - a * (b' : ℤ) :=
    Int.modEq_iff_dvd.mp hdiff_mod.symm
  have hnat_lt : (a' * (b : ℤ) - a * (b' : ℤ)).natAbs < M := by
    calc
      (a' * (b : ℤ) - a * (b' : ℤ)).natAbs
          ≤ (a' * (b : ℤ)).natAbs + (a * (b' : ℤ)).natAbs := Int.natAbs_sub_le _ _
      _ = a'.natAbs * b + a.natAbs * b' := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      _ ≤ A * B + A * B := add_le_add (Nat.mul_le_mul ha'A hbB) (Nat.mul_le_mul haA hb'B)
      _ = 2 * A * B := by ring
      _ < M := hAB
  have hzero : (a' * (b : ℤ) - a * (b' : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hdvd) hnat_lt
  have hcross : a' * (b : ℤ) = a * (b' : ℤ) := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)
  exact ⟨hcross, rat_eq_of_cross_mul hb hb' hcross⟩

lemma wang_reconstruct_general {M u A B : ℕ}
    (hu : u < M) (hAB : 2 * A * B < M) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b)
    (haA : a.natAbs ≤ A) (hbB : b ≤ B)
    (hmod : (b : ℤ) * (u : ℤ) ≡ a [ZMOD (M : ℤ)]) :
    let k := wangIndex M u A
    1 ≤ k ∧ k ≤ 2 * Nat.log 2 M + 2 ∧
    eeaR M u k = a.natAbs ∧
    (eeaT M u k).natAbs = b ∧
    eeaT M u k ≠ 0 ∧
    a * eeaT M u k = (b : ℤ) * (eeaR M u k : ℤ) ∧
    wangReconstruct M u A = (a : ℚ) / (b : ℚ) := by
  set k := wangIndex M u A
  obtain ⟨hk1, hk_le, hk_Rle, hk_min⟩ := wangIndex_spec (A := A) hu
  -- Handle a = 0 separately: u = 0, b = 1, k = 1
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hcop
    subst hb1
    have hu0 : u = 0 := by
      have hdvd : (M : ℤ) ∣ (u : ℤ) := by
        have := Int.modEq_iff_dvd.mp hmod.symm
        simpa using this
      exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hdvd) hu
    have hk_eq1 : k = 1 := by
      by_contra hne
      have h1lt : 1 < k := by omega
      have hA_lt := hk_min 1 le_rfl h1lt
      simp [eeaR, eeaIter, hu0] at hA_lt
    have hR1 : eeaR M u k = 0 := by simp [hk_eq1, eeaR, eeaIter, hu0]
    have hT1 : eeaT M u k = 1 := by simp [hk_eq1, eeaT, eeaIter, hu0]
    refine ⟨hk1, hk_le, by simpa using hR1, by simp [hT1], by simp [hT1], by simp [hR1, hT1], ?_⟩
    unfold wangReconstruct
    change (eeaR M u k : ℚ) / (eeaT M u k : ℚ) = ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ)
    simp [hR1, hT1]
  -- Now a ≠ 0
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  have hprod : 2 * a.natAbs * b < M :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 haA) hbB) hAB
  obtain ⟨kStar, hkStar1, hkStar_le, hRstar, hTstar_abs, hTstar_ne, hcross_star⟩ :=
    eea_recovers_general M u a b hu hb hcop hmod hprod
  have hk_le_star : k ≤ kStar := by
    by_contra hgt
    have hlt : kStar < k := by omega
    have hA_lt := hk_min kStar hkStar1 hlt
    omega
  have hk_eq : k = kStar := by
    by_contra hne
    have hlt : k < kStar := lt_of_le_of_ne hk_le_star hne
    have hR_gt : a.natAbs < eeaR M u k := by
      rw [← hRstar]
      exact eeaR_strict_anti_of_pos hu hlt (by rw [hRstar]; exact ha_pos)
    have hTk_pos : 0 < (eeaT M u k).natAbs := eeaT_natAbs_pos hu k hk1
    have hTk_le_b : (eeaT M u k).natAbs ≤ b := by
      rw [← hTstar_abs]
      exact eeaT_natAbs_mono hu hk1 hk_le_star
    have hTk_le_B : (eeaT M u k).natAbs ≤ B := le_trans hTk_le_b hbB
    have hmod_k : (eeaR M u k : ℤ) ≡ eeaT M u k * (u : ℤ) [ZMOD (M : ℤ)] := eeaR_modEq hu k
    set b' := (eeaT M u k).natAbs
    have hcross' : (eeaR M u k : ℕ) * b = a.natAbs * b' := by
      rcases lt_or_gt_of_ne (Int.natAbs_pos.mp hTk_pos) with hTneg | hTpos
      · set a' : ℤ := -(eeaR M u k : ℤ)
        have hTk_eq : eeaT M u k = -(b' : ℤ) := by omega
        have hmod' : (b' : ℤ) * (u : ℤ) ≡ a' [ZMOD (M : ℤ)] := by
          have h1 := hmod_k.symm.neg
          simpa [a', hTk_eq] using h1
        have ha'A : a'.natAbs ≤ A := by simpa [a'] using hk_Rle
        have huniq := (wang_uniqueness_general hAB hb hTk_pos haA hbB ha'A hTk_le_B hmod hmod').1
        have hnat := congrArg Int.natAbs huniq
        simpa [a', Int.natAbs_mul] using hnat
      · set a' : ℤ := (eeaR M u k : ℤ)
        have hTk_eq : eeaT M u k = (b' : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hTpos)).symm
        have hmod' : (b' : ℤ) * (u : ℤ) ≡ a' [ZMOD (M : ℤ)] := by
          simpa [a', hTk_eq] using hmod_k.symm
        have ha'A : a'.natAbs ≤ A := by simpa [a'] using hk_Rle
        have huniq := (wang_uniqueness_general hAB hb hTk_pos haA hbB ha'A hTk_le_B hmod hmod').1
        have hnat := congrArg Int.natAbs huniq
        simpa [a', Int.natAbs_mul] using hnat
    have hmul_gt : a.natAbs * b' < eeaR M u k * b := by
      calc
        a.natAbs * b' ≤ a.natAbs * b := Nat.mul_le_mul_left _ hTk_le_b
        _ < eeaR M u k * b := Nat.mul_lt_mul_of_pos_right hR_gt hb
    omega
  refine ⟨hk1, hk_le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk_eq]; exact hRstar
  · rw [hk_eq]; exact hTstar_abs
  · rw [hk_eq]; exact hTstar_ne
  · rw [hk_eq]; exact hcross_star
  · unfold wangReconstruct
    change (eeaR M u k : ℚ) / (eeaT M u k : ℚ) = (a : ℚ) / (b : ℚ)
    rw [hk_eq]
    exact rat_eq_of_eea_cross hb hTstar_ne hcross_star

/-! ### Part 4: Sharpness counterexample (non-uniqueness from the product bound alone) -/

private lemma geom_sum_digits (p : ℕ) (hp : 2 ≤ p) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (p - 1) * p ^ j = p ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, geom_sum_digits p hp m]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hmul : (p - 1) * p ^ m + p ^ m = p ^ (m + 1) := by
      rw [pow_succ']
      have : p - 1 + 1 = p := by omega
      calc
        (p - 1) * p ^ m + p ^ m = (p - 1 + 1) * p ^ m := by ring
        _ = p * p ^ m := by rw [this]
    omega

private lemma padicTrunc_counterexample (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    let N := 2 * m - 1
    let x : Fin (N + 1) → ℕ := fun j => if (j : ℕ) < m then p - 1 else 0
    padicTrunc p N x = p ^ m - 1 := by
  intro N x
  have hN : N + 1 = 2 * m := by omega
  unfold padicTrunc
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j < m then p - 1 else 0) * p ^ j)]
  rw [hN]
  have hsplit : ∑ j ∈ Finset.range (2 * m), (if j < m then p - 1 else 0) * p ^ j =
      ∑ j ∈ Finset.range m, (p - 1) * p ^ j := by
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.sum_range_add]
    have hleft : ∑ j ∈ Finset.range m, (if j < m then p - 1 else 0) * p ^ j =
        ∑ j ∈ Finset.range m, (p - 1) * p ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (Finset.mem_range.mp hj)]
    have hright : ∑ j ∈ Finset.range m, (if m + j < m then p - 1 else 0) * p ^ (m + j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (m + j < m) := by omega
      simp [this]
    rw [hleft, hright, add_zero]
  rw [hsplit, geom_sum_digits p hp m]

lemma product_bound_alone_not_unique (p : ℕ) (C : ℝ) (hp : 2 ≤ p) :
    ∃ (N : ℕ) (x : Fin (N + 1) → ℕ) (a₁ : ℤ) (b₁ : ℕ) (a₂ : ℤ) (b₂ : ℕ),
      (∀ j, x j < p) ∧
      0 < b₁ ∧ 0 < b₂ ∧
      Nat.Coprime b₁ p ∧ Nat.Coprime b₂ p ∧
      Nat.Coprime a₁.natAbs b₁ ∧ Nat.Coprime a₂.natAbs b₂ ∧
      (b₁ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₁ [ZMOD (p ^ (N + 1) : ℤ)] ∧
      (b₂ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₂ [ZMOD (p ^ (N + 1) : ℤ)] ∧
      C * (a₁.natAbs : ℝ) * (b₁ : ℝ) < (p ^ (N + 1) : ℝ) ∧
      C * (a₂.natAbs : ℝ) * (b₂ : ℝ) < (p ^ (N + 1) : ℝ) ∧
      (a₁ : ℚ) / (b₁ : ℚ) ≠ (a₂ : ℚ) / (b₂ : ℚ) := by
  let K : ℕ := Nat.floor (max C 0) + 1
  have hCK : C < (K : ℝ) := by
    have h1 : max C 0 < (Nat.floor (max C 0) : ℝ) + 1 := Nat.lt_floor_add_one (max C 0)
    have h2 : C ≤ max C 0 := le_max_left C 0
    have hKcast : (K : ℝ) = (Nat.floor (max C 0) : ℝ) + 1 := by
      simp [K]
    linarith
  let m : ℕ := K + 1
  have hm : 1 ≤ m := by omega
  have hpm_gt : K + 1 ≤ p ^ m := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp m
    omega
  let N : ℕ := 2 * m - 1
  have hN1 : N + 1 = 2 * m := by omega
  let x : Fin (N + 1) → ℕ := fun j => if (j : ℕ) < m then p - 1 else 0
  have hu : padicTrunc p N x = p ^ m - 1 := padicTrunc_counterexample p m hp hm
  let a₁ : ℤ := ((p ^ m - 1 : ℕ) : ℤ)
  let b₁ : ℕ := 1
  let a₂ : ℤ := -1
  let b₂ : ℕ := p ^ m + 1
  have hpm_ge2 : 2 ≤ p ^ m := by
    calc
      2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have hnat_bound : K * (p ^ m + 1) < p ^ (2 * m) := by
    have hpow2 : p ^ m * p ^ m = p ^ (2 * m) := by
      rw [← pow_add, ← two_mul]
    calc
      K * (p ^ m + 1) = K * p ^ m + K := by ring
      _ < K * p ^ m + p ^ m := by omega
      _ = (K + 1) * p ^ m := by ring
      _ ≤ p ^ m * p ^ m := Nat.mul_le_mul_right _ hpm_gt
      _ = p ^ (2 * m) := hpow2
  refine ⟨N, x, a₁, b₁, a₂, b₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [x]
    split_ifs <;> omega
  · omega
  · omega
  · simp [b₁]
  · -- Nat.Coprime (p^m + 1) p
    have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    obtain ⟨t, ht⟩ := hdvd
    change Nat.Coprime (p ^ m + 1) p
    rw [ht, Nat.coprime_comm, show p * t + 1 = 1 + p * t by ring]
    simp
  · simp [b₁]
  · simp [a₂]
  · -- b₁ * u ≡ a₁ [ZMOD p^(N+1)]
    rw [hu]
    simp [a₁, b₁, Int.ModEq]
  · -- b₂ * u ≡ a₂ [ZMOD p^(N+1)]
    rw [hu, hN1]
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h1 : ((p ^ m - 1 : ℕ) : ℤ) = (p : ℤ) ^ m - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ m)]
      push_cast
      rfl
    have h2 : (p : ℤ) ^ (2 * m) = (p : ℤ) ^ m * (p : ℤ) ^ m := by
      rw [two_mul, pow_add]
    simp only [a₂, b₂]
    rw [h1, h2]
    push_cast
    ring
  · -- C * |a₁| * b₁ < p^(N+1)
    have hnat : K * (p ^ m - 1) < p ^ (2 * m) := by
      have : K * (p ^ m - 1) ≤ K * (p ^ m + 1) := Nat.mul_le_mul_left K (by omega)
      omega
    have ha1_abs : a₁.natAbs = p ^ m - 1 := Int.natAbs_natCast _
    rw [ha1_abs, hN1]
    have hR : (K : ℝ) * ((p ^ m - 1 : ℕ) : ℝ) < ((p ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hnn : (0 : ℝ) ≤ ((p ^ m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hC1 : C * ((p ^ m - 1 : ℕ) : ℝ) ≤ (K : ℝ) * ((p ^ m - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hCK) hnn
    have hcast : ((p ^ (2 * m) : ℕ) : ℝ) = (p : ℝ) ^ (2 * m) := by push_cast; rfl
    rw [← hcast]
    simp only [b₁, Nat.cast_one, mul_one]
    linarith
  · -- C * |a₂| * b₂ < p^(N+1)
    have ha2_abs : a₂.natAbs = 1 := by simp [a₂]
    rw [ha2_abs, hN1]
    have hR : (K : ℝ) * ((p ^ m + 1 : ℕ) : ℝ) < ((p ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    have hnn : (0 : ℝ) ≤ ((p ^ m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hC2 : C * ((p ^ m + 1 : ℕ) : ℝ) ≤ (K : ℝ) * ((p ^ m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hCK) hnn
    have hcast : ((p ^ (2 * m) : ℕ) : ℝ) = (p : ℝ) ^ (2 * m) := by push_cast; rfl
    rw [← hcast]
    simp only [b₂, Nat.cast_one, mul_one]
    linarith
  · -- a₁ / b₁ ≠ a₂ / b₂
    have h1 : (0 : ℚ) < (a₁ : ℚ) / (b₁ : ℚ) := by
      simp only [a₁, b₁, Nat.cast_one, div_one]
      have : (0 : ℚ) < ((p ^ m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p ^ m - 1)
      exact_mod_cast this
    have h2 : (a₂ : ℚ) / (b₂ : ℚ) < 0 := by
      simp only [a₂, b₂, Int.cast_neg, Int.cast_one]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith

end OMA.P_mo_403543

theorem OMA.solution : type_of% @OMA.S_mo_403543.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p N x a b hp hx hb hcop hmod hbound
    have hu : padicTrunc p N x < p ^ (N + 1) := OMA.P_mo_403543.padicTrunc_lt p N x hx
    refine ⟨OMA.P_mo_403543.eeaR_eq_zero_at_bound hu, ?_⟩
    obtain ⟨k, hk1, hkle, hR, hT_abs, hT_ne, hcross⟩ :=
      OMA.P_mo_403543.eea_recovers_general (p ^ (N + 1)) (padicTrunc p N x) a b hu hb hcop hmod
        hbound
    exact ⟨k, hk1, hkle, hR, hT_abs, hT_ne, hcross,
      OMA.P_mo_403543.rat_eq_of_eea_cross hb hT_ne hcross⟩
  · intro p N A B x a b hp hx hAB hb hcop haA hbB hmod
    have hu : padicTrunc p N x < p ^ (N + 1) := OMA.P_mo_403543.padicTrunc_lt p N x hx
    refine ⟨?_, ?_⟩
    · intro a' b' hb' ha'A hb'B hmod'
      exact OMA.P_mo_403543.wang_uniqueness_general hAB hb hb' haA hbB ha'A hb'B hmod hmod'
    · exact OMA.P_mo_403543.wang_reconstruct_general hu hAB hb hcop haA hbB hmod
  · intro p C hp
    exact OMA.P_mo_403543.product_bound_alone_not_unique p C hp
