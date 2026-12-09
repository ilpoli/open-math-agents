import PriorLucas

open OMA.S_oeis_a399721 Function Real
open scoped goldenRatio
namespace LucasPeriods

private theorem multipliers (n : ℕ) {M lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (low : 6 ≤ ((-ψ) - lo) * M) (high : 6 ≤ (hi + ψ) * M)
    (hle : lo ≤ -ψ) (hge : -ψ ≤ hi) (above : ∀ i, M ≤ (step^[i] n : ℕ)) (t : ℕ) :
    ∃ d s : ℕ, d+s=t ∧
      2^d*lo^s*n ≤ (step^[t] n : ℕ) ∧ (step^[t] n : ℕ) ≤ 2^d*hi^s*n := by
  induction t with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨d,s,ht,hl,hr⟩ := ih
    let x := step^[t] n
    change 2^d*lo^s*n ≤ (x : ℝ) at hl
    change (x : ℝ) ≤ 2^d*hi^s*n at hr
    rw [iterate_succ_apply']
    rcases ParallelLucasCollatz.bounded_digit_shift_error x with h | h
    · change step x = 2*x at h
      rw [show (step^[t]) n = x from rfl, h]
      push_cast
      exact ⟨d+1,s,by omega,by rw [pow_succ]; linarith,by rw [pow_succ]; linarith⟩
    · have hM : M ≤ (x : ℝ) := above t
      have hb := abs_le.mp h
      have a : 6 ≤ ((-ψ) - lo) * x :=
        low.trans (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hle))
      have b : 6 ≤ (hi + ψ) * x :=
        high.trans (mul_le_mul_of_nonneg_left hM (by linarith))
      refine ⟨d,s+1,by omega,?_,?_⟩
      · change _ ≤ (step x : ℝ)
        have h1 := mul_le_mul_of_nonneg_right hl hlo
        rw [pow_succ]
        nlinarith only [h1,hb.1,a]
      · change (step x : ℝ) ≤ _
        have h1 := mul_le_mul_of_nonneg_right hr hhi
        rw [pow_succ]
        nlinarith only [h1,hb.2,b]

private theorem regroup (d s q : ℕ) (u : ℝ) :
    (2^d*u^s)^q = (2:ℝ)^(d*q)*(u^q)^s := by
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm s q]

private theorem below {p q d s : ℕ} {u : ℝ} (hu : 0 ≤ u) (hs : 0 < s)
    (h : (2:ℝ)^p*u^q < 1) (hprod : 1 ≤ (2:ℝ)^d*u^s) : p*s < q*d := by
  by_contra! hle
  have a : 1 ≤ ((2:ℝ)^d*u^s)^q := one_le_pow₀ hprod
  have b : ((2:ℝ)^p*u^q)^s < 1 :=
    pow_lt_one₀ (by positivity) h (by omega)
  rw [regroup] at a
  rw [mul_pow, ← pow_mul] at b
  have hc : (2:ℝ)^(d*q) ≤ 2^(p*s) := pow_le_pow_right₀ (by norm_num) (by simpa only [Nat.mul_comm d q] using hle)
  exact (not_lt_of_ge a) ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt b)

private theorem above_ratio {p q d s : ℕ} {u : ℝ} (hu : 0 ≤ u) (hs : 0 < s)
    (h : 1 < (2:ℝ)^p*u^q) (hprod : (2:ℝ)^d*u^s ≤ 1) : q*d < p*s := by
  by_contra! hle
  have a : ((2:ℝ)^d*u^s)^q ≤ 1 := pow_le_one₀ (by positivity) hprod
  have b : 1 < ((2:ℝ)^p*u^q)^s := one_lt_pow₀ h (by omega)
  rw [regroup] at a
  rw [mul_pow, ← pow_mul] at b
  have hc : (2:ℝ)^(p*s) ≤ 2^(d*q) := pow_le_pow_right₀ (by norm_num) (by simpa only [Nat.mul_comm d q] using hle)
  exact (not_lt_of_ge a) (b.trans_le (mul_le_mul_of_nonneg_right hc (by positivity)))

theorem cycle_ratio (n t : ℕ) (hn : 0 < n) (ht : 0 < t) (ret : step^[t] n = n)
    (M lo hi : ℝ) (above : ∀ i, M ≤ (step^[i] n : ℕ))
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hle : lo ≤ -ψ) (hge : -ψ ≤ hi)
    (low : 6 ≤ ((-ψ)-lo)*M) (high : 6 ≤ (hi+ψ)*M)
    (p q r v : ℕ) (lb : (2:ℝ)^p*hi^q < 1) (ub : 1 < (2:ℝ)^r*lo^v) :
    ∃ d s : ℕ, d+s=t ∧ p*s < q*d ∧ v*d < r*s := by
  obtain ⟨d,s,he,ha,hb⟩ := multipliers n hlo hhi low high hle hge above t
  rw [ret] at ha hb
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (2:ℝ)^d*lo^s ≤ 1 := by nlinarith only [ha,pos]
  have h2 : 1 ≤ (2:ℝ)^d*hi^s := by nlinarith only [hb,pos]
  have hs : 0 < s := by
    by_contra! z
    have eq : s=0 := by omega
    rw [eq,pow_zero,mul_one] at h1
    exact (not_lt_of_ge h1) (one_lt_pow₀ (by norm_num) (by omega))
  exact ⟨d,s,he,below hhi hs lb h2,above_ratio hlo hs ub h1⟩

private theorem conj_bounds : (6180339887:ℝ)/10000000000 ≤ -ψ ∧
    -ψ ≤ (6180339888:ℝ)/10000000000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg 5
  unfold Real.goldenConj
  constructor <;> nlinarith

theorem coordinates_20000 {n t : ℕ} (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 20000 ≤ step^[i] n) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ t = 39*a+22*b := by
  have start := above 0
  simp at start
  obtain ⟨d,s,he,hl,hu⟩ := cycle_ratio n t (by omega) ht ret 20000
    (61773/100000) (61834/100000) (fun i => by exact_mod_cast above i)
    (by norm_num) (by norm_num) (by linarith [conj_bounds.1]) (by linarith [conj_bounds.2])
    (by linarith [conj_bounds.1]) (by linarith [conj_bounds.2])
    9 13 16 23 (by norm_num) (by norm_num)
  exact ⟨13*d-9*s,16*s-23*d,by omega,by omega,by omega⟩

theorem at_least_61 {n t : ℕ} (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 20000 ≤ step^[i] n) : 61 ≤ t := by
  obtain ⟨a,b,ha,hb,he⟩ := coordinates_20000 ht ret above
  omega

set_option maxHeartbeats 1500000 in
/-- A periodic orbit staying at or above 400 million needs at least 6738 steps. -/
theorem at_least_6738 {n t : ℕ} (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 400000000 ≤ step^[i] n) : 6738 ≤ t := by
  have start := above 0
  simp at start
  let B : ℕ := 100000000000
  let l : ℕ := 61803397368
  let u : ℕ := 61803400381
  have lb : 2^856*u^1233 < B^1233 := by decide +kernel
  have ub : B^2744 < 2^1905*l^2744 := by decide +kernel
  have lbR : (2:ℝ)^856*((u:ℝ)/B)^1233 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast lb
  have ubR : 1 < (2:ℝ)^1905*((l:ℝ)/B)^2744 := by
    rw [div_pow, ← mul_div_assoc, one_lt_div (by positivity)]
    exact_mod_cast ub
  obtain ⟨d,s,he,hl,hu⟩ := cycle_ratio n t (by omega) ht ret 400000000
    ((l:ℝ)/B) ((u:ℝ)/B) (fun i => by exact_mod_cast above i)
    (by positivity) (by positivity)
    (by dsimp [l,B]; linarith [conj_bounds.1]) (by dsimp [u,B]; linarith [conj_bounds.2])
    (by dsimp [l,B]; linarith [conj_bounds.1]) (by dsimp [u,B]; linarith [conj_bounds.2])
    856 1233 1905 2744 lbR ubR
  omega

set_option maxHeartbeats 1500000 in
/-- A periodic orbit staying at or above one billion needs at least 18125 steps. -/
theorem coordinates_billion {n t : ℕ} (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 1000000000 ≤ step^[i] n) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ t = 11387*a+6738*b := by
  have start := above 0
  simp at start
  let B : ℕ := 100000000000
  let l : ℕ := 61803398269
  let u : ℕ := 61803399481
  have lb : 2^2761*u^3977 < B^3977 := by decide +kernel
  have ub : B^6721 < 2^4666*l^6721 := by decide +kernel
  have lbR : (2:ℝ)^2761*((u:ℝ)/B)^3977 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast lb
  have ubR : 1 < (2:ℝ)^4666*((l:ℝ)/B)^6721 := by
    rw [div_pow, ← mul_div_assoc, one_lt_div (by positivity)]
    exact_mod_cast ub
  obtain ⟨d,s,he,hl,hu⟩ := cycle_ratio n t (by omega) ht ret 1000000000
    ((l:ℝ)/B) ((u:ℝ)/B) (fun i => by exact_mod_cast above i)
    (by positivity) (by positivity)
    (by dsimp [l,B]; linarith [conj_bounds.1]) (by dsimp [u,B]; linarith [conj_bounds.2])
    (by dsimp [l,B]; linarith [conj_bounds.1]) (by dsimp [u,B]; linarith [conj_bounds.2])
    2761 3977 4666 6721 lbR ubR
  exact ⟨3977*d-2761*s,4666*s-6721*d,by omega,by omega,by omega⟩

theorem at_least_18125 {n t : ℕ} (ht : 0 < t) (ret : step^[t] n = n)
    (above : ∀ i : ℕ, 1000000000 ≤ step^[i] n) : 18125 ≤ t := by
  obtain ⟨a,b,ha,hb,he⟩ := coordinates_billion ht ret above
  omega

end LucasPeriods
#print axioms LucasPeriods.at_least_61
#print axioms LucasPeriods.at_least_6738
#print axioms LucasPeriods.at_least_18125
