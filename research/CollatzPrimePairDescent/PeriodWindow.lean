import TailMinima
namespace A340420Search
open Function

def leftBase (M : ℚ) := 2*M/(M+1)
def rightBase (M : ℚ) := 2*M/(M-1)

theorem one_jump {M : ℚ} (hm : 1<M) (x : ℕ) (hx : M≤x) :
    let a : ℚ := if up x then 3 else 1
    leftBase M * jump x ≤ a*x ∧ a*x ≤ rightBase M * jump x := by
  dsimp only
  unfold leftBase rightBase
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<M+1),
      le_div_iff₀ (by linarith : 0<M-1)]
  by_cases h : up x
  · rw [if_pos h]
    have hn : 2*jump x=3*x+1 := by rw [jump,if_pos h]; have := h.1; omega
    have H : 2*(jump x:ℚ)=3*x+1 := by exact_mod_cast hn
    constructor <;> nlinarith [congrArg (·*M) H]
  · rw [if_neg h]
    have lo : 2*jump x≤x := by rw [jump,if_neg h]; omega
    have hi : x≤2*jump x+1 := by rw [jump,if_neg h]; omega
    have L : 2*(jump x:ℚ)≤x := by exact_mod_cast lo
    have H : (x:ℚ)≤2*jump x+1 := by exact_mod_cast hi
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right L (by linarith : 0≤M),
                                mul_le_mul_of_nonneg_right H (by linarith : 0≤M)]

theorem window {M : ℚ} (hm : 1<M) {n p : ℕ} (cyc : jump^[p] n=n)
    (minval : ∀ i≤p, M ≤ (jump^[i] n:ℚ)) :
    (leftBase M)^p ≤ (3:ℚ)^(growthCount n p) ∧ (3:ℚ)^(growthCount n p) ≤ (rightBase M)^p := by
  have lp : 0 ≤ leftBase M := by unfold leftBase; apply div_nonneg <;> linarith
  have rp : 0 ≤ rightBase M := by unfold rightBase; apply div_nonneg <;> linarith
  have P (k : ℕ) (hk : k≤p) :
      leftBase M^k*(jump^[k] n:ℚ) ≤ (3:ℚ)^(growthCount n k)*n ∧
        (3:ℚ)^(growthCount n k)*n ≤ rightBase M^k*(jump^[k] n:ℚ) := by
    induction k with
    | zero => simp [growthCount]
    | succ k ih =>
      have k_le : k≤p := by omega
      obtain ⟨hl,hr⟩ := ih k_le
      let x := jump^[k] n
      obtain ⟨l,r⟩ := one_jump hm x (minval k k_le)
      let a : ℚ := if up x then 3 else 1
      have ha : 0≤a := by dsimp [a]; split <;> norm_num
      have E : (3:ℚ)^(growthCount n (k+1))=a*3^(growthCount n k) := by
        dsimp [a,x]; rw [growthCount]; split <;> simp [pow_succ,mul_comm]
      rw [E,iterate_succ_apply']; change _*(jump x:ℚ) ≤ _ ∧ _ ≤ _*(jump x:ℚ)
      constructor
      · calc
          _ = leftBase M^k*(leftBase M*jump x) := by ring
          _ ≤ leftBase M^k*(a*x) := mul_le_mul_of_nonneg_left l (pow_nonneg lp _)
          _ = a*(leftBase M^k*x) := by ring
          _ ≤ a*((3:ℚ)^(growthCount n k)*n) := mul_le_mul_of_nonneg_left hl ha
          _ = _ := by ring
      · calc
          _ = a*((3:ℚ)^(growthCount n k)*n) := by ring
          _ ≤ a*(rightBase M^k*x) := mul_le_mul_of_nonneg_left hr ha
          _ = rightBase M^k*(a*x) := by ring
          _ ≤ rightBase M^k*(rightBase M*jump x) := mul_le_mul_of_nonneg_left r (pow_nonneg rp _)
          _ = _ := by ring
  obtain ⟨l,r⟩ := P p le_rfl
  rw [cyc] at l r
  have hn : (0:ℚ)<n := lt_of_lt_of_le (by linarith : 0<M) (minval 0 (by omega))
  exact ⟨le_of_mul_le_mul_right l hn,le_of_mul_le_mul_right r hn⟩

theorem narrow {L R : ℚ} {p h a b c d : ℕ} (hR : 1<R) (hL : 1<L) (hp : 0<p)
    (lo : L^p ≤ (3:ℚ)^h) (hi : (3:ℚ)^h ≤ R^p)
    (A : R^a < (3:ℚ)^b) (B : (3:ℚ)^d < L^c) : a*h < b*p ∧ d*p < c*h := by
  have hh : h≠0 := by
    rintro rfl; simp at lo
    exact (one_lt_pow₀ hL hp.ne').not_ge lo
  constructor
  · apply (pow_lt_pow_iff_right₀ hR).mp
    rw [pow_mul,mul_comm b p,pow_mul]
    exact (pow_lt_pow_left₀ A (by positivity) hh).trans_le (by
      rw [← pow_mul,mul_comm b h,pow_mul]; exact pow_le_pow_left₀ (by positivity) hi _)
  · apply (pow_lt_pow_iff_right₀ hL).mp
    rw [mul_comm d p,pow_mul,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) lo d).trans_lt
    rw [← pow_mul,mul_comm h d,pow_mul]
    exact pow_lt_pow_left₀ B (by positivity) hh

end A340420Search
