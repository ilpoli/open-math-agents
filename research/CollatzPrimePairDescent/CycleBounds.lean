import PeriodWindow
namespace A340420Search
open Function

theorem farey {a b c d p h : ℕ} (unit : b*c=a*d+1)
    (lo : a*h<b*p) (hi : d*p<c*h) : a+c≤p ∧ b+d≤h := by
  obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lo)
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  have ep : p=c*(1+i)+a*(1+j) := by
    nlinarith only [congrArg (·*c) ei,congrArg (·*a) ej,congrArg (·*p) unit]
  have eh : h=d*(1+i)+b*(1+j) := by
    nlinarith only [congrArg (·*d) ei,congrArg (·*b) ej,congrArg (·*h) unit]
  constructor
  · rw [ep]; nlinarith [Nat.zero_le (c*i),Nat.zero_le (a*j)]
  · rw [eh]; nlinarith [Nat.zero_le (d*i),Nat.zero_le (b*j)]

set_option maxHeartbeats 0 in
theorem large_cycle {n p : ℕ} (hp : 0<p) (cyc : jump^[p] n=n)
    (big : ∀ i≤p, 100000000000 ≤ jump^[i] n) : 301994≤p ∧ 190537≤growthCount n p := by
  obtain ⟨lo,hi⟩ := window (M:=100000000000) (by decide) cyc (fun i h => by exact_mod_cast big i h)
  have A : (rightBase 100000000000)^176251 < (3:ℚ)^111202 := by decide +kernel
  have B : (3:ℚ)^79335 < (leftBase 100000000000)^125743 := by decide +kernel
  obtain ⟨l,r⟩ := narrow (by decide +kernel : 1 < rightBase 100000000000)
    (by decide +kernel : 1 < leftBase 100000000000) hp lo hi A B
  exact farey (by decide) l r

theorem small_cycle {n p : ℕ} (hp : 0<p) (cyc : jump^[p] n=n)
    (big : ∀ i≤p, 100000 ≤ jump^[i] n) : 401≤p ∧ 253≤growthCount n p := by
  obtain ⟨lo,hi⟩ := window (M:=100000) (by decide) cyc (fun i h => by exact_mod_cast big i h)
  have A : (rightBase 100000)^84 < (3:ℚ)^53 := by decide +kernel
  have B : (3:ℚ)^200 < (leftBase 100000)^317 := by decide +kernel
  obtain ⟨l,r⟩ := narrow (by decide +kernel : 1 < rightBase 100000)
    (by decide +kernel : 1 < leftBase 100000) hp lo hi A B
  exact farey (by decide) l r
end A340420Search
#print axioms A340420Search.large_cycle
