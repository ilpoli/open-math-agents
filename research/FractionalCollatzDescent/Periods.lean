import Mathlib

namespace CollatzCycleWindow

/-- This covers any real shortcut trajectory with branches x/2 or (3x+1)/2,
irrespective of how the branch is selected. -/
theorem period_window {u : ℕ → ℝ} {M : ℝ} (hM : 1 ≤ M) {p : ℕ}
    (big : ∀ i ≤ p, M ≤ |u i|) (cycle : u p = u 0)
    (walk : ∀ i < p, 2*u (i+1) = u i ∨ 2*u (i+1) = 3*u i+1) :
    ∃ h ≤ p, ((3*M-1)/M)^h ≤ (2:ℝ)^p ∧ (2:ℝ)^p ≤ ((3*M+1)/M)^h := by
  let L := (3*M-1)/M
  let H := (3*M+1)/M
  have hpos : 0 < M := by linarith
  have lpos : 0 < L := div_pos (by linarith) hpos
  have hhigh : 0 < H := div_pos (by linarith) hpos
  have aux (k : ℕ) (hk : k≤p) : ∃ h≤k,
      L^h*|u 0| ≤ 2^k*|u k| ∧ 2^k*|u k| ≤ H^h*|u 0| := by
    induction k with
    | zero => exact ⟨0,by decide,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨h,hh,hl,hr⟩ := ih (by omega)
      rcases walk k (by omega) with hs|hs
      · have he := congrArg abs hs
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
        exact ⟨h,by omega,by simpa only [pow_succ,mul_assoc,he] using hl,
          by simpa only [pow_succ,mul_assoc,he] using hr⟩
      · have he := congrArg abs hs
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
        have h1 := abs_add_le (3*u k) 1
        have h2 := abs_add_le (3*u k+1) (-1)
        simp only [add_neg_cancel_right,abs_neg,abs_mul, abs_one,abs_of_pos (by norm_num : (0:ℝ)<3)] at h1 h2
        have hb := big k (by omega)
        have lower : L*|u k| ≤ 2*|u (k+1)| := by
          dsimp [L]; rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
          nlinarith [mul_nonneg hpos.le (show 0 ≤ |3*u k+1|+1-3*|u k| by linarith)]
        have upper : 2*|u (k+1)| ≤ H*|u k| := by
          dsimp [H]; rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
          nlinarith [mul_nonneg hpos.le (show 0 ≤ 3*|u k|+1-|3*u k+1| by linarith)]
        refine ⟨h+1,by omega,?_,?_⟩
        · calc
            L^(h+1)*|u 0| = L*(L^h*|u 0|) := by ring
            _ ≤ L*(2^k*|u k|) := mul_le_mul_of_nonneg_left hl lpos.le
            _ = 2^k*(L*|u k|) := by ring
            _ ≤ 2^k*(2*|u (k+1)|) := mul_le_mul_of_nonneg_left lower (by positivity)
            _ = 2^(k+1)*|u (k+1)| := by ring
        · calc
            2^(k+1)*|u (k+1)| = 2^k*(2*|u (k+1)|) := by ring
            _ ≤ 2^k*(H*|u k|) := mul_le_mul_of_nonneg_left upper (by positivity)
            _ = H*(2^k*|u k|) := by ring
            _ ≤ H*(H^h*|u 0|) := mul_le_mul_of_nonneg_left hr hhigh.le
            _ = H^(h+1)*|u 0| := by ring
  obtain ⟨h,hp,hl,hr⟩ := aux p (le_refl p)
  rw [cycle] at hl hr
  have u0 : 0 < |u 0| := lt_of_lt_of_le hpos (big 0 (Nat.zero_le _))
  exact ⟨h,hp,(le_of_mul_le_mul_right hl u0),(le_of_mul_le_mul_right hr u0)⟩

theorem period_ge_485 {u : ℕ → ℝ} {p : ℕ} (hp : 0<p)
    (big : ∀ i ≤ p, 40000 ≤ |u i|) (cycle : u p = u 0)
    (walk : ∀ i < p, 2*u (i+1) = u i ∨ 2*u (i+1) = 3*u i+1) : 485 ≤ p := by
  obtain ⟨h,_,hl,hr⟩ := period_window (by norm_num : (1:ℝ) ≤ 40000) big cycle walk
  have hh : h≠0 := by
    rintro rfl
    simp at hr
    have := one_lt_pow₀ (by norm_num : (1:ℝ)<2) hp.ne'
    linarith
  have l : (2:ℝ)^84 < ((3*40000-1)/40000)^53 := by
    rw [div_pow, lt_div_iff₀ (by positivity), show (3:ℝ)*40000-1=119999 by norm_num]
    exact_mod_cast (show (2:ℕ)^84*40000^53 < 119999^53 by decide +kernel)
  have r : (((3*40000+1)/40000):ℝ)^253 < 2^401 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (3:ℝ)*40000+1=120001 by norm_num]
    exact_mod_cast (show (120001:ℕ)^253 < 2^401*40000^253 by decide +kernel)
  have a : (2:ℝ)^(84*h) < 2^(p*53) := by
    rw [pow_mul,pow_mul]
    exact (pow_lt_pow_left₀ l (by positivity) hh).trans_le (by
      rw [← pow_mul,mul_comm 53 h,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hl _)
  have b : (2:ℝ)^(p*253) < 2^(401*h) := by
    rw [pow_mul,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hr 253).trans_lt
    rw [← pow_mul,mul_comm h 253,pow_mul]
    exact pow_lt_pow_left₀ r (by positivity) hh
  have ha := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 a
  have hb := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 b
  omega

theorem period_ge_1054 {u : ℕ → ℝ} {p : ℕ} (hp : 0<p)
    (big : ∀ i ≤ p, 113000 ≤ |u i|) (cycle : u p = u 0)
    (walk : ∀ i < p, 2*u (i+1) = u i ∨ 2*u (i+1) = 3*u i+1) : 1054 ≤ p := by
  obtain ⟨h,_,hl,hr⟩ := period_window (by norm_num : (1:ℝ) ≤ 113000) big cycle walk
  have hh : h≠0 := by
    rintro rfl
    simp at hr
    have := one_lt_pow₀ (by norm_num : (1:ℝ)<2) hp.ne'
    linarith
  have l : (2:ℝ)^569 < ((3*113000-1)/113000)^359 := by
    rw [div_pow, lt_div_iff₀ (by positivity), show (3:ℝ)*113000-1=338999 by norm_num]
    exact_mod_cast (show (2:ℕ)^569*113000^359 < 338999^359 by decide +kernel)
  have r : (((3*113000+1)/113000):ℝ)^306 < 2^485 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (3:ℝ)*113000+1=339001 by norm_num]
    exact_mod_cast (show (339001:ℕ)^306 < 2^485*113000^306 by decide +kernel)
  have a : (2:ℝ)^(569*h) < 2^(p*359) := by
    rw [pow_mul,pow_mul]
    exact (pow_lt_pow_left₀ l (by positivity) hh).trans_le (by
      rw [← pow_mul,mul_comm 359 h,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hl _)
  have b : (2:ℝ)^(p*306) < 2^(485*h) := by
    rw [pow_mul,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hr 306).trans_lt
    rw [← pow_mul,mul_comm h 306,pow_mul]
    exact pow_lt_pow_left₀ r (by positivity) hh
  have ha := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 a
  have hb := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 b
  omega

#print axioms period_ge_485
#print axioms period_ge_1054
end CollatzCycleWindow
