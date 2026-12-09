import OrbitBlocks

namespace OrbitBlocks
open Finset Function

/-- At fixed scale a set with distinct later states has few elements. -/
theorem sparse (k : ℕ) (s : Finset ℕ) (hs : s ⊆ range (32^k))
    (inj : Set.InjOn (T^[5*k]) (s : Set ℕ)) :
    8^k * s.card ≤ 2*216^k+243^k := by
  let g := s.filter (fun x => odds (5*k) x ≤ 3*k)
  let b := s.filter (fun x => ¬ odds (5*k) x ≤ 3*k)
  have size : g.card+b.card=s.card := card_filter_add_card_filter_not ..
  have p32 : 2^(5*k)=32^k := by rw [pow_mul]; norm_num
  have p27 : 3^(3*k)=27^k := by rw [pow_mul]; norm_num
  have p8 : 2^(3*k)=8^k := by rw [pow_mul]; norm_num
  have p243 : 3^(5*k)=243^k := by rw [pow_mul]; norm_num
  have gg : g.card ≤ 2*27^k := by
    have him : g.image (T^[5*k]) ⊆ range (2*27^k) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hxs,hc⟩ := mem_filter.mp hx
      have hn := mem_range.mp (hs hxs)
      have hi := iterate_bound (5*k) x
      rw [p32] at hi
      have hpow : 3^odds (5*k) x ≤ 27^k := p27 ▸ Nat.pow_le_pow_right (by decide : 0<3) hc
      have hh := Nat.mul_le_mul_right (x+32^k) hpow
      apply mem_range.mpr
      by_contra! h
      have hlow := Nat.mul_le_mul_left (32^k) h
      have hlast := Nat.mul_lt_mul_of_pos_left hn (by positivity : 0<27^k)
      nlinarith
    have hinj : Set.InjOn (T^[5*k]) (g : Set ℕ) :=
      inj.mono (by intro a ha; exact (mem_filter.mp ha).1)
    simpa [card_image_of_injOn hinj] using card_le_card him
  have bb : 8^k*b.card ≤ 243^k := by
    calc
      _ = ∑ _x ∈ b, 8^k := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ b, 2^odds (5*k) x := by
        apply sum_le_sum
        intro x hx
        rw [← p8]
        apply Nat.pow_le_pow_right (by decide)
        have := (mem_filter.mp hx).2
        omega
      _ ≤ ∑ x ∈ range (2^(5*k)), 2^odds (5*k) x := by
        apply sum_le_sum_of_subset_of_nonneg
        · rw [p32]; exact (filter_subset _ _).trans hs
        · intros; exact Nat.zero_le _
      _ = _ := (moment _).trans p243
  have gm := Nat.mul_le_mul_left (8^k) gg
  have e : 216^k = 8^k*27^k := by rw [← mul_pow]; rfl
  rw [← size,Nat.mul_add,e]
  nlinarith

/-- Allow the last 5k starting states of a finite path, whose images
might already be past the first repetition. -/
theorem path_sparse {a t : ℕ} (distinct : Set.InjOn (fun i => T^[i] a) (range t : Set ℕ))
    (k : ℕ) :
    8^k * ((range t).filter (fun i => T^[i] a < 32^k)).card ≤
      2*216^k+243^k+8^k*(5*k) := by
  let early := (range (t-5*k)).filter (fun i => T^[i] a < 32^k)
  let vertices := early.image (fun i => T^[i] a)
  have es : early ⊆ range t := (filter_subset ..).trans (range_mono (Nat.sub_le ..))
  have card : vertices.card = early.card :=
    card_image_of_injOn (distinct.mono (fun _ hi => es hi))
  have bound : vertices ⊆ range (32^k) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hi).2
  have inj : Set.InjOn (T^[5*k]) (vertices : Set ℕ) := by
    intro x hx y hy eqv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [← iterate_add_apply,← iterate_add_apply] at eqv
    have il := mem_range.mp (mem_filter.mp hi).1
    have jl := mem_range.mp (mem_filter.mp hj).1
    have := distinct (mem_range.mpr (by omega : 5*k+i < t))
      (mem_range.mpr (by omega : 5*k+j<t)) eqv
    congr 1; omega
  have h := sparse k vertices bound inj
  rw [card] at h
  have sub : (range t).filter (fun i => T^[i] a < 32^k) ⊆ early ∪ Ico (t-5*k) t := by
    intro i hi
    obtain ⟨hlt,hx⟩ := mem_filter.mp hi
    by_cases he : i<t-5*k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr he,hx⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hlt⟩)
  have hc := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ico] at hc
  have less : t-(t-5*k) ≤ 5*k := by omega
  have := Nat.mul_le_mul_left (8^k) (hc.trans (Nat.add_le_add_left less _))
  nlinarith

end OrbitBlocks
