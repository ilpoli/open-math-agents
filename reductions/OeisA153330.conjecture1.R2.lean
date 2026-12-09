import FormalConjectures.OEIS.«153330»

/-!
# The strict majority threshold for Collatz step differences
Credit: @ilpoli
-/

namespace OMA.R_OeisA153330_conjecture1_R2
open OeisA153330 Filter Finset
open scoped Topology
open Classical

/-- The gap between these two observed proportions tends to zero. -/
def H1 : Prop := Tendsto (fun n => (((Icc 1 n).filter (fun i => ∃ k : ℕ, collatzStep^[k] i = 1)).card : ℝ) / n -
  (((Icc 1 n).filter (fun i => a i = some 0)).card : ℝ) / n) atTop (𝓝 0)

/-- More than half the positive integers reach 1, in lower natural density. -/
def H2 : Prop := 1 / 2 < atTop.liminf (fun n : ℕ => (((Icc 1 n).filter (fun i => ∃ k : ℕ, collatzStep^[k] i = 1)).card : ℝ) / n)

theorem prop_mem (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ((((Icc 1 n).filter p).card : ℝ) / n) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · positivity
  · by_cases hn : n=0
    · simp [hn]
    have h := card_le_card (filter_subset p (Icc 1 n))
    simp at h
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast h

private theorem compare {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, g n ≤ 1)
    (diff : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    atTop.liminf f ≤ atTop.liminf g := by
  by_contra! h
  obtain ⟨c,hc1,hc2⟩ := exists_between h
  obtain ⟨d,hd1,hd2⟩ := exists_between hc2
  have large := eventually_lt_of_lt_liminf hd2 (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall hf))
  have small := diff.eventually_lt_const (show 0 < d-c by linarith)
  have lower : c ≤ atTop.liminf g := le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (x := (1:ℝ)) hg) (by
      filter_upwards [large,small] with n hn hs
      linarith)
  linarith

theorem equal_liminf (h : H1) :
    atTop.liminf (fun n : ℕ => (((Icc 1 n).filter (fun i => ∃ k : ℕ, collatzStep^[k] i = 1)).card : ℝ) / n) =
    atTop.liminf (fun n : ℕ => (((Icc 1 n).filter (fun i => a i = some 0)).card : ℝ) / n) := by
  apply le_antisymm
  · exact compare (fun n => (prop_mem _ n).1) (fun n => (prop_mem _ n).2) h
  · apply compare (fun n => (prop_mem _ n).1) (fun n => (prop_mem _ n).2)
    unfold H1 at h
    simpa only [neg_sub,neg_zero] using h.neg

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture1 := by
  intro h hm
  unfold H2 at hm
  rw [equal_liminf h] at hm
  exact hm

theorem converse (h : H1) (lu : type_of% @OeisA153330.conjecture1) : H2 := by
  unfold H2
  rw [equal_liminf h]
  exact lu

end OMA.R_OeisA153330_conjecture1_R2
