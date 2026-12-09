import LTSReverse.ShevelevCount

namespace Shevelev
open Function

def factor (y : ℕ) := if y%3=0 then 4 else if y%3=1 then 1 else 2

def below (r : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y<r)
  | f+1, y => decide (y<r) || below r f (R y)

/-- A node represents seeds r+m*q whose image is y+s*q. -/
def audit (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m, r, _, y => decide (B ≤ m) && (decide (r=0) || below r 100 y)
  | d+1, m, r, s, y =>
    decide (B ≤ r ∨ (s ≤ m ∧ y<r)) ||
      (audit B d (3*m) r (factor y*s) (R y) &&
       audit B d (3*m) (r+m) (factor (y+s)*s) (R (y+s)) &&
       audit B d (3*m) (r+2*m) (factor (y+2*s)*s) (R (y+2*s)))

theorem audit_branch {B d m r s y}
    (h0 : audit B d (3*m) r (factor y*s) (R y)=true)
    (h1 : audit B d (3*m) (r+m) (factor (y+s)*s) (R (y+s))=true)
    (h2 : audit B d (3*m) (r+2*m) (factor (y+2*s)*s) (R (y+2*s))=true) :
    audit B (d+1) m r s y=true := by simp [audit,h0,h1,h2]

theorem below_sound {r f y} (h : below r f y=true) : ∃ t, R^[t] y<r := by
  induction f generalizing y with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ f ih =>
    simp only [below,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain h|h := h
    · exact ⟨0,h⟩
    obtain ⟨t,ht⟩ := ih h
    exact ⟨t+1,by simpa only [iterate_succ_apply] using ht⟩

theorem affine_shift (z w : ℕ) : R (z+3*w)=R z+factor z*w := by
  have res : (z+3*w)%3=z%3 := by omega
  unfold R factor
  simp only [res]
  split_ifs <;> omega

theorem audit_sound {B d m r s y} (ok : audit B d m r s y=true) (q : ℕ)
    (hp : 0<r+m*q) (hb : r+m*q<B) : ∃ t, R^[t] (y+s*q)<r+m*q := by
  induction d generalizing m r s y q with
  | zero =>
    simp only [audit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have q0 : q=0 := by
      by_contra! h
      have := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h)
      omega
    subst q
    simp only [Nat.mul_zero,Nat.add_zero] at *
    rcases ok.2 with hz|hh
    · omega
    exact below_sound hh
  | succ d ih =>
    simp only [audit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with h|hh
    · obtain out|⟨hs,hy⟩ := h
      · omega
      exact ⟨0, Nat.add_lt_add_of_lt_of_le hy (Nat.mul_le_mul_right q hs)⟩
    have branch (i : ℕ) (hq : q=3*(q/3)+i)
        (cert : audit B d (3*m) (r+i*m) (factor (y+i*s)*s) (R (y+i*s))=true) :
        ∃ t, R^[t] (y+s*q)<r+m*q := by
      have src : r+m*q=r+i*m+(3*m)*(q/3) := by
        conv_lhs => rw [hq]
        ring
      have img : R (y+s*q)=R (y+i*s)+(factor (y+i*s)*s)*(q/3) := by
        have e : y+s*q=y+i*s+3*(s*(q/3)) := by
          conv_lhs => rw [hq]
          ring
        rw [e,affine_shift]; ring
      rw [src] at hp hb ⊢
      obtain ⟨t,ht⟩ := ih cert (q/3) hp hb
      exact ⟨t+1,by simpa only [iterate_succ_apply,img] using ht⟩
    have rem := Nat.mod_lt q (by decide : 0<3)
    interval_cases eq : q%3
    · exact branch 0 (by omega) (by simpa using hh.1.1)
    · exact branch 1 (by omega) (by simpa using hh.1.2)
    · exact branch 2 (by omega) hh.2

theorem converge_below {B d} (ok : audit B d 1 0 1 0=true) (v : ℕ) (hv : v<B) :
    Reaches R 0 v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hz : v=0
    · exact ⟨0,hz⟩
    obtain ⟨j,hj⟩ := audit_sound ok v (by simpa using (Nat.pos_of_ne_zero hz)) (by simpa using hv)
    simp only [zero_add,one_mul] at hj
    obtain ⟨t,ht⟩ := ih _ hj (hj.trans hv)
    exact ⟨t+j,by rwa [iterate_add_apply]⟩

end Shevelev
