import Cycle

/-! Exclude nontrivial ordinary cycles whose minimum is large relative to
the number of odd departures. Two shortcut climbs necessarily meet this
size condition. -/
namespace CycleLogBound
open CollatzConjecture Function

private theorem growth (b : ℕ) (hb : 10 ≤ b) : 240+51*(b+1)<2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    omega

private theorem short_count {m o : ℕ} (hm : 0 < m) (ho : 2 ≤ o)
    (bound : 3*m ≤ 2^79*o^17) (height : 2^o ≤ (m+1)^3) : o < 1024 := by
  by_contra! h
  let b := Nat.log 2 o
  have hb : 10≤b := Nat.le_log_of_pow_le (by decide) h
  have lower := Nat.pow_log_le_self 2 (by omega : o≠0)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) o
  change 2^b≤o at lower
  change o<2^(b+1) at upper
  have pos : 0 < 2^79*o^17 := by positivity
  have small : m+1 ≤ 2^80*o^17 := by rw [show (2:ℕ)^80=2*2^79 by norm_num,Nat.mul_assoc];omega
  have cap := height.trans (Nat.pow_le_pow_left small 3)
  have cap2 : 2^o ≤ 2^(240+51*(b+1)) := by
    calc
      _ ≤ (2^80*o^17)^3 := cap
      _ ≤ (2^80*(2^(b+1))^17)^3 := by gcongr
      _ = 2^(240+51*(b+1)) := by
        rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add]
        congr 1 <;> ring
  have big := growth b hb
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 240+51*(b+1)<o))) cap2

private def rounded (o : ℕ) := 2^(Nat.log 2 (3^o)+1)
private def cap (o : ℕ) := o*rounded o / (3*(rounded o-3^o))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
set_option exponentiation.threshold 2048 in
private theorem table : (List.range 1024).all (fun o => decide (cap o ≤ 149 ∨ (cap o+1)^3 < 2^o)) = true := by decide

private def drops (m : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < m)
  | j+1, x => decide (x < m) || drops m j (collatzStep x)

private theorem dropped {m j x : ℕ} (h : drops m j x = true) :
    ∃ i, collatzStep^[i] x < m := by
  induction j generalizing x with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ j ih =>
    simp only [drops,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with low | later
    · exact ⟨0,low⟩
    · obtain ⟨i,hi⟩ := ih later
      exact ⟨i+1,by simpa only [iterate_succ_apply] using hi⟩

set_option maxRecDepth 8192 in
private theorem floor_table : (List.range 150).all (fun n => decide (n≤1) || drops n 200 n) = true := by decide

private theorem upper_from_log {m o e : ℕ} (hm : 0 < m) (hc : 3^o < 2^e)
    (hi : (e:ℝ)*Real.log 2-o*Real.log 3 ≤ o/(3*(m:ℝ))) : m ≤ cap o := by
  let t := rounded o
  have lt : 3^o < t := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have ep : Nat.log 2 (3^o) < e := (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hc
  have le : t≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
  have tr : (0:ℝ) < (t:ℝ) := by dsimp [t,rounded];positivity
  have qr : (0:ℝ) < 3^o := by positivity
  have r : 1-((3:ℝ)^o)/(t:ℝ) ≤ o/(3*(m:ℝ)) := by
    have nl := Real.one_sub_inv_le_log_of_pos (div_pos tr qr)
    rw [inv_div,Real.log_div tr.ne' qr.ne',Real.log_pow] at nl
    have grow := Real.log_le_log tr (show (t:ℝ)≤(2:ℝ)^e by exact_mod_cast le)
    rw [Real.log_pow] at grow
    linarith
  have rm : (0:ℝ) < 3*(m:ℝ) := by positivity
  have rt : (t:ℝ) - 3^o ≤ ((o:ℝ)/(3*m))*t := by
    apply (div_le_iff₀ tr).mp
    rwa [sub_div,div_self tr.ne']
  have prod : ((t:ℝ)-3^o)*(3*m) ≤ o*t := by
    calc
      _ ≤ (((o:ℝ)/(3*m))*t)*(3*m) := mul_le_mul_of_nonneg_right rt rm.le
      _ = _ := by field_simp
  have nat : (t-3^o)*(3*m)≤o*t := by exact_mod_cast (by simpa [Nat.cast_sub lt.le] using prod : ((t-3^o:ℕ):ℝ)*(3*m)≤o*t)
  apply (Nat.le_div_iff_mul_le (by dsimp [t,rounded] at *;omega : 0 < 3*(rounded o-3^o))).mpr
  change m*(3*(t-3^o))≤o*t
  nlinarith only [nat]

theorem no_tall_cycle {m k : ℕ} (hm : 1 < m) (hk : 0 < k)
    (cyc : collatzStep^[k] m = m) (least : ∀ i, m ≤ collatzStep^[i] m)
    (tall : 2^(oddSteps m k) ≤ (m+1)^3) : False := by
  obtain ⟨ho,hc⟩ := cycle_counts hm hk cyc least
  have bound := cycle_minimum hm hk cyc least
  have small := short_count (by omega : 0 < m) ho bound tall
  have prod := upper_product m k (fun i _ => least i)
  rw [cyc] at prod
  have reduced := Nat.le_of_mul_le_mul_right prod (by omega : 0 < m)
  have mcap := upper_from_log (by omega : 0 < m) hc (log_upper (by omega : 0 < m) reduced)
  have tab := of_decide_eq_true (List.all_eq_true.mp table (oddSteps m k) (List.mem_range.mpr small))
  have floor : m ≤ 149 := by
    rcases tab with bound | short
    · omega
    · exact False.elim ((Nat.not_lt_of_ge (tall.trans (Nat.pow_le_pow_left (Nat.succ_le_succ mcap) 3))) short)
  have drop := List.all_eq_true.mp floor_table m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at drop
  rcases drop with bad | good
  · omega
  · obtain ⟨i,hi⟩ := dropped good
    exact (Nat.not_lt_of_ge (least i)) hi

#print axioms no_tall_cycle
end CycleLogBound
