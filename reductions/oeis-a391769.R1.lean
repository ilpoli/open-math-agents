import OMAStatements.S_oeis_a391769

/-!
# Gaps between runs in bounded-time Collatz predecessor sets
Credit: @ilpoli

Write B(n) for the positive starts reaching one within n ordinary steps.
H1 concerns the proportion of B(n) congruent to two modulo three. H2
concerns adjacent pairs in B(n) and leaves their limiting proportion
unspecified. Both can be studied by counting in the finite inverse tree.

Every even member of B(n+2) has a distinct half in B(n+1). The odd
members correspond to y in B(n) congruent to two modulo three, by
x = (2y-1)/3. This gives a two-term recurrence. Each adjacent pair
contains an odd endpoint, and the number of runs is at least |B(n)|/3
for n at least three. In particular no positivity assumption on the
limiting fraction of runs is needed.
-/

namespace OMA.R_oeis_a391769_R1

open OMA.S_oeis_a391769 Finset Function Classical Filter Topology

/-- The residue class that produces an odd predecessor two steps later. -/
def H1 : Prop :=
  let B := fun n : ℕ => (Icc 1 (2^n)).filter (reachesOne n)
  Tendsto (fun n => (((B n).filter (fun x => x%3=2)).card : ℝ) / (B n).card)
    atTop (nhds (1/3))

/-- Existence of the limiting fraction of adjacent pairs in the tree. -/
def H2 : Prop :=
  let B := fun n : ℕ => (Icc 1 (2^n)).filter (reachesOne n)
  ∃ a : ℝ, Tendsto (fun n => (((B n).filter (fun x => x+1 ∈ B n)).card : ℝ) / (B n).card)
    atTop (nhds a)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391769.main := by
  intro resid pairs
  have step_pos {x : ℕ} (h : 0 < x) : 0 < step x := by unfold step; split <;> omega
  have reach_one (n : ℕ) : reachesOne n 1 := ⟨by decide,0,Nat.zero_le _,rfl⟩
  have extend {n x : ℕ} (h : reachesOne n x) : reachesOne (n+1) x := by
    obtain ⟨p,j,hj,h⟩ := h
    exact ⟨p,j,by omega,h⟩
  have reach_succ (n x : ℕ) : reachesOne (n+1) x ↔
      x = 1 ∨ (0 < x ∧ reachesOne n (step x)) := by
    constructor
    · rintro ⟨p,(_|j),hj,hit⟩
      · exact Or.inl hit
      · exact Or.inr ⟨p,step_pos p,j,by omega,by simpa only [iterate_succ_apply] using hit⟩
    · rintro (rfl | ⟨p,_,j,hj,h⟩)
      · exact reach_one _
      · exact ⟨p,j+1,by omega,by simpa only [iterate_succ_apply] using h⟩

  have reach_bound {n x : ℕ} (h : reachesOne n x) : x ≤ 2^n := by
    induction n generalizing x with
    | zero =>
      obtain ⟨_,j,hj,hit⟩ := h
      obtain rfl : j = 0 := by omega
      simpa using hit.le
    | succ n ih =>
      rcases (reach_succ n x).mp h with rfl | ⟨_,h⟩
      · exact Nat.one_le_pow _ _ (by decide)
      · have hh : x ≤ 2 * step x := by unfold step; split <;> omega
        rw [pow_succ']
        exact hh.trans (Nat.mul_le_mul_left 2 (ih h))

  let ball (n : ℕ) := (Icc 1 (2^n)).filter (reachesOne n)

  have mem_ball {n x : ℕ} : x ∈ ball n ↔ reachesOne n x := by
    simp only [ball,mem_filter,mem_Icc,and_iff_right_iff_imp]
    intro h; exact ⟨h.1,reach_bound h⟩

  have reach_even (n x : ℕ) : reachesOne (n+1) (2*x) ↔ reachesOne n x := by
    rw [reach_succ]
    have s : step (2*x) = x := by simp [step]
    rw [s]
    constructor
    · rintro (h|h)
      · omega
      · exact h.2
    · exact fun h => Or.inr ⟨by have := h.1; omega,h⟩

  have two_hit {n : ℕ} (hn : 1 ≤ n) : reachesOne n 2 :=
    ⟨by decide,1,hn,by decide⟩

  have reach_odd {n : ℕ} (hn : 1 ≤ n) (x : ℕ) (odd : x%2=1) :
      reachesOne (n+2) x ↔ reachesOne n ((3*x+1)/2) := by
    rw [reach_succ]
    have s : step x = 2*((3*x+1)/2) := by simp [step,show x%2 ≠ 0 by omega]; omega
    rw [s,reach_even]
    constructor
    · rintro (rfl|⟨_,h⟩)
      · exact two_hit hn
      · exact h
    · exact fun h => Or.inr ⟨by omega,h⟩

  have even_count (n : ℕ) :
      ((ball (n+1)).filter (fun x => x%2=0)).card = (ball n).card := by
    apply card_nbij' (fun x => x/2) (fun y => 2*y)
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      apply mem_ball.mpr
      apply (reach_even n _).mp
      rwa [show 2*(x/2)=x by omega,← mem_ball]
    · intro y hy
      exact mem_filter.mpr ⟨mem_ball.mpr ((reach_even _ _).mpr (mem_ball.mp hy)),by change 2*y%2=0; omega⟩
    · intro x hx
      have := (mem_filter.mp hx).2
      change 2*(x/2)=x
      omega
    · intro y _
      change 2*y/2=y
      omega

  have odd_count {n : ℕ} (hn : 1 ≤ n) :
      ((ball (n+2)).filter (fun x => x%2≠0)).card =
      ((ball n).filter (fun y => y%3=2)).card := by
    apply card_nbij' (fun x => (3*x+1)/2) (fun y => (2*y-1)/3)
    · intro x hx
      obtain ⟨hx,ho⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_ball.mpr ((reach_odd hn _ (by omega)).mp (mem_ball.mp hx)),by change (3*x+1)/2%3=2; omega⟩
    · intro y hy
      obtain ⟨hy,hr⟩ := mem_filter.mp hy
      have odd : (2*y-1)/3%2=1 := by omega
      apply mem_filter.mpr
      refine ⟨mem_ball.mpr ((reach_odd hn _ odd).mpr ?_),by change (2*y-1)/3%2≠0; omega⟩
      rwa [show (3*((2*y-1)/3)+1)/2=y by omega,← mem_ball]
    · intro x hx
      have := (mem_filter.mp hx).2
      change (2*((3*x+1)/2)-1)/3=x
      omega
    · intro y hy
      have := (mem_filter.mp hy).2
      change (3*((2*y-1)/3)+1)/2=y
      omega

  have recurrence {n : ℕ} (hn : 1 ≤ n) :
      (ball (n+2)).card = (ball (n+1)).card + ((ball n).filter (fun y => y%3=2)).card := by
    rw [← even_count (n+1), ← odd_count hn]
    exact (card_filter_add_card_filter_not (s := ball (n+2)) (fun x => x%2=0)).symm

  have radius_mem (n : ℕ) : 2^n ∈ ball n := by
    apply mem_ball.mpr
    induction n with
    | zero => exact reach_one _
    | succ n ih => rw [pow_succ']; exact (reach_even _ _).mpr ih

  let adjacent (n : ℕ) := (ball n).filter (fun x => x+1 ∈ ball n)

  have gap_identity (n : ℕ) :
      gapCount n + 1 + (adjacent n).card = (ball n).card := by
    let ends := (ball n).filter (fun x => x+1 ∉ ball n)
    have last : 2^n ∈ ends := by
      refine mem_filter.mpr ⟨radius_mem n,fun hh => ?_⟩
      have := reach_bound (mem_ball.mp hh)
      omega
    have asSet : {x : ℕ | reachesOne n x ∧ ¬ reachesOne n (x+1) ∧
          ∃ y : ℕ, x < y ∧ reachesOne n y} = (↑(ends.erase (2^n)) : Set ℕ) := by
      ext x
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_erase,ends,mem_filter,mem_ball]
      constructor
      · rintro ⟨a,b,y,xy,c⟩
        have := reach_bound c
        exact ⟨by omega,a,b⟩
      · rintro ⟨ne,a,b⟩
        exact ⟨a,b,2^n,lt_of_le_of_ne (reach_bound a) ne,mem_ball.mp (radius_mem n)⟩
    have mass := card_filter_add_card_filter_not (s := ball n) (fun x => x+1 ∈ ball n)
    change (adjacent n).card + ends.card = _ at mass
    simp only [gapCount,asSet,Set.ncard_coe_finset,card_erase_of_mem last]
    have pos := card_pos.mpr ⟨_,last⟩
    omega

  have adjacency_bound (n : ℕ) :
      (adjacent n).card ≤ 2*((ball n).filter (fun x => x%2≠0)).card := by
    let odd := (ball n).filter (fun x => x%2≠0)
    have ev : ((adjacent n).filter (fun x => x%2=0)).card ≤ odd.card := by
      apply card_le_card_of_injOn (fun x => x+1)
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by change (x+1)%2≠0; omega⟩
      · intro x _ y _ eq
        exact Nat.succ.inj eq
    have od : ((adjacent n).filter (fun x => ¬ x%2=0)).card ≤ odd.card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,ho⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,ho⟩
    have both := card_filter_add_card_filter_not (s := adjacent n) (fun x => x%2=0)
    change _ ≤ 2*odd.card
    omega

  have residue_bound (n : ℕ) :
      2*((ball n).filter (fun x => x%3=2)).card ≤ (ball (n+1)).card := by
    let B := (ball n).filter (fun x => x%3=2)
    let C := B.image (fun x => 2*x)
    have inj : Function.Injective (fun x : ℕ => 2*x) := by intro x y h; change 2*x=2*y at h; omega
    have card : C.card = B.card := Finset.card_image_of_injective _ inj
    have dis : Disjoint B C := by
      apply disjoint_left.mpr
      intro x hx hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    have subset : B ∪ C ⊆ ball (n+1) := by
      intro x hx
      rcases mem_union.mp hx with hb|hc
      · exact mem_ball.mpr (extend (mem_ball.mp (mem_filter.mp hb).1))
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
        exact mem_ball.mpr ((reach_even _ _).mpr (mem_ball.mp (mem_filter.mp hy).1))
    have sz := card_le_card subset
    rw [card_union_of_disjoint dis,card] at sz
    change 2*B.card ≤ _
    omega

  have gap_comparison {n : ℕ} (hn : 1 ≤ n) :
      (ball (n+2)).card ≤ 3*(gapCount (n+2)+1) ∧ gapCount (n+2)+1 ≤ (ball (n+2)).card := by
    have adj := adjacency_bound (n+2)
    rw [odd_count hn] at adj
    have part := gap_identity (n+2)
    have recur := recurrence hn
    have res := residue_bound n
    omega



  let population (n : ℕ) : ℝ := (ball n).card
  let share (n : ℕ) : ℝ := (((ball n).filter (fun x => x%3=2)).card : ℝ) / population n
  let growth (n : ℕ) := population (n+1) / population n
  let rate : ℝ := (3+Real.sqrt 21)/6

  have population_pos (n : ℕ) : 0 < population n := by
    unfold population
    exact_mod_cast card_pos.mpr ⟨_,radius_mem n⟩

  have growth_ge_one (n : ℕ) : 1 ≤ growth n := by
    apply (one_le_div (population_pos n)).mpr
    change ((ball n).card : ℝ) ≤ (ball (n+1)).card
    exact_mod_cast card_le_card (show ball n ⊆ ball (n+1) from
      fun _ h => mem_ball.mpr (extend (mem_ball.mp h)))

  have growth_rule {n : ℕ} (hn : 1 ≤ n) : growth (n+1) = 1+share n/growth n := by
    have r : population (n+2) = population (n+1) +
        (((ball n).filter (fun x => x%3=2)).card : ℝ) := by unfold population; exact_mod_cast recurrence hn
    unfold growth share
    rw [r]
    field_simp [(population_pos n).ne',(population_pos (n+1)).ne']

  have rate_spec : 1 ≤ rate ∧ rate^2=rate+1/3 := by
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
    have nonneg := Real.sqrt_nonneg 21
    unfold rate
    constructor <;> nlinarith

  have error_step {n : ℕ} (hn : 1 ≤ n) :
      |growth (n+1)-rate| ≤ |share n-1/3| + |growth n-rate|/2 := by
    obtain ⟨hr,he⟩ := rate_spec
    have hg := growth_ge_one n
    have pg : 0 < growth n := by linarith
    have pr : 0 < rate := by linarith
    have root : 1 + (1/3 : ℝ)/rate = rate := by
      field_simp
      nlinarith
    have split : growth (n+1)-rate =
        (share n-1/3)/growth n + (rate-growth n)/(3*rate*growth n) := by
      rw [growth_rule hn]
      nth_rw 1 [← root]
      field_simp
      ring
    have den : 2 ≤ 3*rate*growth n := by
      have := mul_le_mul_of_nonneg_right hr pg.le
      nlinarith only [this,hg]
    rw [split]
    apply (abs_add_le _ _).trans
    rw [abs_div (share n-1/3) (growth n),abs_div (rate-growth n) (3*rate*growth n),abs_of_pos pg,abs_of_pos (by positivity : 0 < 3*rate*growth n),
      abs_sub_comm rate]
    apply add_le_add
    · exact div_le_self (abs_nonneg _) hg
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) den

  have growth_limit (hshare : Tendsto share atTop (nhds (1/3))) :
      Tendsto growth atTop (nhds rate) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hshare (ε/4) (by linarith)
    let M := N+1
    let C := |growth M-rate|
    have estimate (s : ℕ) : |growth (M+s)-rate| ≤ C*(1/2:ℝ)^s + ε/2 := by
      induction s with
      | zero => simpa [C] using (show |growth M-rate| ≤ |growth M-rate| + ε/2 by linarith)
      | succ s ih =>
        have localError := hN (M+s) (by dsimp [M]; omega)
        rw [Real.dist_eq] at localError
        have stepBound := error_step (n := M+s) (by dsimp [M]; omega)
        rw [Nat.add_succ,pow_succ]
        linarith only [localError,stepBound,ih]
    have dec := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)).const_mul C
    have zero : Tendsto (fun s : ℕ => C*(1/2:ℝ)^s) atTop (nhds 0) := by simpa using dec
    obtain ⟨K,hK⟩ := eventually_atTop.mp (zero.eventually_lt_const (show 0<ε/2 by linarith))
    refine ⟨M+K,fun n hn => ?_⟩
    have a := estimate (n-M)
    rw [show M+(n-M)=n by omega] at a
    have b := hK (n-M) (by omega)
    change C*(1/2:ℝ)^(n-M) < ε/2 at b
    rw [Real.dist_eq]
    linarith only [a,b]


  have population_increases : StrictMono (fun n => (ball n).card) := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply card_lt_card
    have subs : ball n ⊆ ball (n+1) := fun _ h => mem_ball.mpr (extend (mem_ball.mp h))
    apply lt_of_le_of_ne subs
    intro eq
    have h := radius_mem (n+1)
    rw [← eq] at h
    have bound := reach_bound (mem_ball.mp h)
    rw [pow_succ'] at bound
    have pos : 0 < 2^n := by positivity
    omega

  let adjacentShare (n : ℕ) : ℝ := (adjacent n).card / population n
  let gapShare (n : ℕ) : ℝ := gapCount n / population n

  have gap_limit (hs : Tendsto share atTop (nhds (1/3)))
      {a : ℝ} (ha : Tendsto adjacentShare atTop (nhds a)) :
      Tendsto (fun n : ℕ => (gapCount (n+1) : ℝ) / gapCount n) atTop (nhds rate) := by
    have popInv : Tendsto (fun n => 1/population n) atTop (nhds (0:ℝ)) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp population_increases.tendsto_atTop
    have complementary (n : ℕ) : gapShare n = 1-adjacentShare n-1/population n := by
      have e : (gapCount n : ℝ) + 1 + (adjacent n).card = population n := by
        unfold population
        exact_mod_cast gap_identity n
      unfold gapShare adjacentShare
      field_simp [(population_pos n).ne']
      linarith
    have limit : Tendsto gapShare atTop (nhds (1-a)) := by
      simp_rw [show gapShare = fun n => 1-adjacentShare n-1/population n by funext n; exact complementary n]
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ha).sub popInv
    have lower : (1/3 : ℝ) ≤ 1-a := by
      have lowerEvent : ∀ᶠ n : ℕ in atTop, (1/3 : ℝ) ≤ gapShare n + 1/population n := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
        have bound := (gap_comparison (n := k) (by omega)).1
        have b : population (k+2) ≤ 3*((gapCount (k+2):ℝ)+1) := by
          unfold population
          exact_mod_cast bound
        unfold gapShare
        rw [← add_div,le_div_iff₀ (population_pos _)]
        linarith only [b]
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using limit.add popInv) lowerEvent
    have nonzero : 1-a ≠ 0 := by linarith
    have shifted := limit.comp (tendsto_add_atTop_nat 1)
    have both := ((shifted.div limit nonzero).mul (growth_limit hs))
    have same (n : ℕ) : gapShare (n+1) / gapShare n * growth n =
        (gapCount (n+1) : ℝ) / gapCount n := by
      unfold gapShare growth
      by_cases hz : gapCount n = 0
      · simp [hz]
      · field_simp [(population_pos n).ne',(population_pos (n+1)).ne']
    simpa only [Function.comp_def,Pi.div_def,Pi.mul_def,div_self nonzero,one_mul,same] using both

  obtain ⟨a,ha⟩ := pairs
  exact gap_limit resid ha

end OMA.R_oeis_a391769_R1
