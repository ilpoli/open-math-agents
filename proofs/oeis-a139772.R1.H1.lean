import OMAReductions.R_oeis_a139772_R1

-- Credit: @JohannesDav

section

namespace OMA.S_oeis_a139772

open Finset

private abbrev Cell := ℕ × ℕ
private abbrev Tile := ℕ × ℕ × Bool

private def weight (c : Cell) := c.1 + c.2

private noncomputable def firstCell (B : Finset Cell) : Cell :=
  if h : B.Nonempty then (B.exists_min_image weight h).choose else (0,0)

private theorem firstCell_spec {B : Finset Cell} (h : B.Nonempty) :
    firstCell B ∈ B ∧ ∀ d ∈ B, weight (firstCell B) ≤ weight d := by
  simpa [firstCell, h] using (B.exists_min_image weight h).choose_spec

private theorem corner_in (p : Tile) : (p.1, p.2.1) ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells]

private theorem tile_card (p : Tile) : (cells p).card = 3 := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells, Finset.card_insert_of_notMem]

private theorem at_corner {p : Tile} {c : Cell} (hc : c ∈ cells p)
    (h : weight c ≤ weight (p.1,p.2.1)) : (p.1,p.2.1) = c := by
  rcases p with ⟨i,j,b⟩
  rcases c with ⟨u,v⟩
  cases b <;> simp_all [weight, cells] <;> omega

private noncomputable def builds : ℕ → Finset Cell → Finset (Finset Tile)
  | 0, _ => {∅}
  | k+1, B =>
    let c := firstCell B
    let branch := fun b =>
      let p : Tile := (c.1,c.2,b)
      (builds k (B \ cells p)).image (insert p)
    branch false ∪ branch true

private theorem builds_bound (k : ℕ) (B : Finset Cell) : (builds k B).card ≤ 2^k := by
  induction k generalizing B with
  | zero => simp [builds]
  | succ k ih =>
    simp only [builds, pow_succ]
    refine (card_union_le _ _).trans ?_
    have hf := (card_image_le (f := insert ((firstCell B).1,(firstCell B).2,false))
      (s := builds k (B \ cells ((firstCell B).1,(firstCell B).2,false)))).trans (ih _)
    have ht := (card_image_le (f := insert ((firstCell B).1,(firstCell B).2,true))
      (s := builds k (B \ cells ((firstCell B).1,(firstCell B).2,true)))).trans (ih _)
    omega

private theorem covered_builds (k : ℕ) {S : Finset Tile} (hcard : S.card = k)
    (hd : (S : Set Tile).PairwiseDisjoint cells) :
    S ∈ builds k (S.biUnion cells) := by
  induction k generalizing S with
  | zero =>
    simp_all [builds]
  | succ k ih =>
    obtain ⟨u,hu⟩ := S.card_pos.mp (by omega)
    let B := S.biUnion cells
    have hB : B.Nonempty := ⟨_, mem_biUnion.mpr ⟨u,hu,corner_in u⟩⟩
    have hf := firstCell_spec hB
    obtain ⟨p,hp,hpc⟩ := mem_biUnion.mp hf.1
    have he := at_corner hpc (hf.2 _ (mem_biUnion.mpr ⟨p,hp,corner_in p⟩))
    have herase : (S.erase p).biUnion cells = B \ cells p := by
      ext c
      constructor
      · intro hc
        obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
        obtain ⟨hqp,hq⟩ := mem_erase.mp hq
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,hq,hqc⟩, disjoint_left.mp (hd hq hp hqp) hqc⟩
      · intro hc
        obtain ⟨hc,hcp⟩ := mem_sdiff.mp hc
        obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,hq⟩,hqc⟩
    have hm := ih (S := S.erase p) (by rw [card_erase_of_mem hp,hcard]; omega)
      (fun _ hq _ hr hne => hd (mem_of_mem_erase hq) (mem_of_mem_erase hr) hne)
    rw [herase] at hm
    have hi : S ∈ (builds k (B \ cells p)).image (insert p) :=
      mem_image.mpr ⟨S.erase p, hm, insert_erase hp⟩
    have hp' : p = ((firstCell B).1,(firstCell B).2,p.2.2) := by
      rw [← he]
    change S ∈ _ ∪ _
    cases hb : p.2.2
    · exact mem_union_left _ (by simpa only [hp'.trans (by rw [hb])] using hi)
    · exact mem_union_right _ (by simpa only [hp'.trans (by rw [hb])] using hi)

theorem tiling_upper_eight (n : ℕ) : a n ≤ 8 ^ (n^2) := by
  classical
  let B := range (3*n) ×ˢ range (3*n)
  have hall : (placements n).powerset.filter (fun S =>
      ∀ c ∈ B, (S.filter (fun p => c ∈ cells p)).card = 1) ⊆ builds (3*n^2) B := by
    intro S hS
    obtain ⟨hs,hcov⟩ := mem_filter.mp hS
    have hinside {p : Tile} (hp : p ∈ S) {c : Cell} (hc : c ∈ cells p) : c ∈ B := by
      have hm := (mem_filter.mp (mem_powerset.mp hs hp)).2 c hc
      simpa [B] using hm
    have hB : S.biUnion cells = B := by
      ext c
      constructor
      · intro hc
        obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
        exact hinside hp hc
      · intro hc
        obtain ⟨p,hp,-⟩ := card_eq_one_iff_existsUnique.mp (hcov c hc)
        exact mem_biUnion.mpr ⟨p,mem_filter.mp hp⟩
    have hd : (S : Set Tile).PairwiseDisjoint cells := by
      intro p hp q hq hne
      apply disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨r,_,hr⟩ := card_eq_one_iff_existsUnique.mp (hcov c (hinside hp hcp))
      exact hne ((hr p (mem_filter.mpr ⟨hp,hcp⟩)).trans (hr q (mem_filter.mpr ⟨hq,hcq⟩)).symm)
    have hcount := card_biUnion hd
    rw [hB] at hcount
    simp [B,tile_card] at hcount
    have hcard : S.card = 3*n^2 := by nlinarith
    rw [← hB]
    exact covered_builds _ hcard hd
  calc
    a n ≤ (builds (3*n^2) B).card := card_le_card hall
    _ ≤ 2^(3*n^2) := builds_bound _ _
    _ = 8^(n^2) := by rw [pow_mul]; norm_num

end OMA.S_oeis_a139772
end

section

namespace TrimerBlocks
open OMA.S_oeis_a139772
abbrev Place := ℕ × ℕ × Bool
abbrev Cell := ℕ × ℕ

private def origin (p : Place) : Cell := (p.1,p.2.1)
private theorem origin_mem (p : Place) : origin p ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [origin,cells]

private theorem in_placements (n : ℕ) (p : Place) :
    p ∈ placements n ↔ ∀ c ∈ cells p, c.1 < 3*n ∧ c.2 < 3*n := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨hi,hj⟩ := h _ (origin_mem p)
    exact Finset.mem_filter.mpr ⟨by simpa [origin] using And.intro hi hj,h⟩

private noncomputable def tilings (n : ℕ) :=
  (placements n).powerset.filter (fun S =>
    ∀ c ∈ Finset.range (3*n) ×ˢ Finset.range (3*n),
      (S.filter (fun p => c ∈ cells p)).card = 1)

private abbrev Tile (n : ℕ) := ↥(tilings n)

private theorem valid (n : ℕ) (S : Finset Place) :
    S ∈ tilings n ↔ S ⊆ placements n ∧ ∀ c : Cell, c.1 < 3*n → c.2 < 3*n →
      ∃! p, p ∈ S ∧ c ∈ cells p := by
  classical
  simp [tilings,Finset.card_eq_one_iff_existsUnique,and_imp]

private def offset (i j : ℕ) (c : Cell) : Cell := (i+c.1,j+c.2)
private def shift (i j : ℕ) (p : Place) : Place := (i+p.1,j+p.2.1,p.2.2)

private theorem shifted_cells (i j : ℕ) (p : Place) :
    cells (shift i j p) = (cells p).image (offset i j) := by
  rcases p with ⟨x,y,b⟩
  cases b <;> simp [cells,shift,offset,Nat.add_assoc]

private theorem shift_injective (i j : ℕ) : Function.Injective (shift i j) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [shift] using h

private theorem offset_injective (i j : ℕ) : Function.Injective (offset i j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [offset] using h

private def horizontal (c : Cell) : Place := (c.1,3*(c.2/3),true)

private theorem horizontal_mem (c : Cell) : c ∈ cells (horizontal c) := by
  rcases c with ⟨x,y⟩
  simp [horizontal,cells]
  omega

private theorem horizontal_decode {c d : Cell} (h : d ∈ cells (horizontal c)) :
    horizontal d = horizontal c := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp [horizontal,cells] at h ⊢
  omega

private theorem horizontal_inside {c d : Cell} {n : ℕ} (h : d ∈ cells (horizontal c)) :
    (c.1 < 3*n ∧ c.2 < 3*n) ↔ (d.1 < 3*n ∧ d.2 < 3*n) := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp [horizontal,cells] at h ⊢
  omega

private abbrev Grid (k : ℕ) := Fin k × Fin k
private def inside (m k : ℕ) (c : Cell) : Prop :=
  c.1 < (3*m)*k ∧ c.2 < (3*m)*k

private def step (m : ℕ) {k : ℕ} (b : Grid k) : Cell → Cell :=
  offset ((3*m)*b.1.val) ((3*m)*b.2.val)

private def embed (m : ℕ) {k : ℕ} (b : Grid k) : Place → Place :=
  shift ((3*m)*b.1.val) ((3*m)*b.2.val)

private theorem step_inside {m k : ℕ} (b : Grid k) {d : Cell}
    (hd : d.1 < 3*m ∧ d.2 < 3*m) : inside m k (step m b d) := by
  have aux (i : Fin k) (t : ℕ) (ht : t < 3*m) : (3*m)*i.val+t < (3*m)*k := by
    calc _ < (3*m)*(i.val+1) := by rw [Nat.mul_add]; omega
         _ ≤ (3*m)*k := Nat.mul_le_mul_left _ i.isLt
  exact ⟨aux _ _ hd.1,aux _ _ hd.2⟩

private theorem recover_index {m k : ℕ} {b e : Grid k} {c d : Cell} (hm : 0 < m)
    (hc : c.1 < 3*m ∧ c.2 < 3*m) (hd : d.1 < 3*m ∧ d.2 < 3*m)
    (h : step m b c = step m e d) : b = e := by
  have hw : 0 < 3*m := by omega
  have hx := congrArg (fun x : Cell => x.1/(3*m)) h
  have hy := congrArg (fun x : Cell => x.2/(3*m)) h
  apply Prod.ext <;> apply Fin.ext
  · simpa [step,offset,Nat.mul_add_div hw,Nat.div_eq_of_lt hc.1,Nat.div_eq_of_lt hd.1] using hx
  · simpa [step,offset,Nat.mul_add_div hw,Nat.div_eq_of_lt hc.2,Nat.div_eq_of_lt hd.2] using hy

private theorem locate {m k : ℕ} (hm : 0 < m) (c : Cell) (hc : inside m k c) :
    ∃ (b : Grid k) (d : Cell), (d.1 < 3*m ∧ d.2 < 3*m) ∧ c = step m b d := by
  have hw : 0 < 3*m := by omega
  let index (u : ℕ) (hu : u < (3*m)*k) : Fin k :=
    ⟨u/(3*m), (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hu)⟩
  refine ⟨(index _ hc.1,index _ hc.2),(c.1%(3*m),c.2%(3*m)),⟨Nat.mod_lt _ hw,Nat.mod_lt _ hw⟩,?_⟩
  exact Prod.ext (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm

private def core {m k : ℕ} (F : Grid k → Tile m) (q : Place) :=
  ∃ (b : Grid k) (p : Place), p ∈ (F b).val ∧ q = embed m b p

private theorem cell_preimage {m k : ℕ} {F : Grid k → Tile m} {b : Grid k} {p : Place}
    (hp : p ∈ (F b).val) {c : Cell} (hc : c ∈ cells (embed m b p)) :
    ∃ d ∈ cells p, (d.1 < 3*m ∧ d.2 < 3*m) ∧ step m b d = c := by
  rw [embed,shifted_cells] at hc
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hc
  have h := (valid m _).mp (F b).property
  exact ⟨d,hd,(in_placements m p).mp (h.1 hp) d hd,he⟩

private theorem core_inside {m k : ℕ} {F : Grid k → Tile m}
    {q : Place} (hq : core F q) {c : Cell} (hc : c ∈ cells q) : inside m k c := by
  obtain ⟨b,p,hp,rfl⟩ := hq
  obtain ⟨d,_,hd,rfl⟩ := cell_preimage hp hc
  exact step_inside _ hd

private theorem core_unique {m k : ℕ} (F : Grid k → Tile m) (hm : 0 < m)
    (c : Cell) (hc : inside m k c) : ∃! q, core F q ∧ c ∈ cells q := by
  obtain ⟨b,d,hd,rfl⟩ := locate hm c hc
  obtain ⟨p,⟨hp,hcell⟩,huniq⟩ := ((valid m _).mp (F b).property).2 d hd.1 hd.2
  refine ⟨embed m b p,⟨⟨b,p,hp,rfl⟩,?_⟩,?_⟩
  · rw [embed,shifted_cells]
    exact Finset.mem_image.mpr ⟨d,hcell,rfl⟩
  · rintro _ ⟨⟨e,t,ht,rfl⟩,h⟩
    obtain ⟨d',hd',hsmall,he⟩ := cell_preimage ht h
    have hb := recover_index hm hsmall hd he
    subst e
    have he' := offset_injective _ _ he
    subst d'
    rw [huniq t ⟨ht,hd'⟩]

private def extra (m k : ℕ) (q : Place) : Prop :=
  ∃ c : Cell, ¬ inside m k c ∧ q = horizontal c

private theorem horizontal_region {m k : ℕ} {c d : Cell} (h : d ∈ cells (horizontal c)) :
    inside m k c ↔ inside m k d := by
  simpa [inside,Nat.mul_assoc] using (horizontal_inside (n := m*k) h)

private theorem extra_outside {m k : ℕ} {q : Place} (hq : extra m k q)
    {c : Cell} (hc : c ∈ cells q) : ¬ inside m k c := by
  obtain ⟨d,hd,rfl⟩ := hq
  exact fun h => hd ((horizontal_region hc).mpr h)

private theorem core_allowed {m k n : ℕ} (hfit : m*k ≤ n) {F : Grid k → Tile m}
    {p : Place} (hp : core F p) : p ∈ placements n := by
  apply (in_placements n p).mpr
  intro c hc
  have hin := core_inside hp hc
  have hle : (3*m)*k ≤ 3*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 hfit
  exact ⟨lt_of_lt_of_le hin.1 hle,lt_of_lt_of_le hin.2 hle⟩

private noncomputable def combined {m k : ℕ} (n : ℕ) (F : Grid k → Tile m) : Finset Place := by
  classical
  exact (placements n).filter (fun q => core F q ∨ extra m k q)

private theorem combined_valid {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    (F : Grid k → Tile m) : combined n F ∈ tilings n := by
  classical
  apply (valid n _).mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro c hcx hcy
  by_cases hc : inside m k c
  · obtain ⟨q,⟨hq,hcell⟩,hu⟩ := core_unique F hm c hc
    refine ⟨q,⟨Finset.mem_filter.mpr ⟨core_allowed hfit hq,Or.inl hq⟩,hcell⟩,?_⟩
    rintro r ⟨hr,hcell'⟩
    rcases (Finset.mem_filter.mp hr).2 with hr | hr
    · exact hu _ ⟨hr,hcell'⟩
    · exact False.elim (extra_outside hr hcell' hc)
  · have hin : horizontal c ∈ placements n := by
      apply (in_placements n _).mpr
      intro d hd
      exact (horizontal_inside hd).mp ⟨hcx,hcy⟩
    refine ⟨horizontal c,⟨Finset.mem_filter.mpr ⟨hin,Or.inr ⟨c,hc,rfl⟩⟩,horizontal_mem c⟩,?_⟩
    rintro r ⟨hr,hcell⟩
    rcases (Finset.mem_filter.mp hr).2 with hr | ⟨d,_,rfl⟩
    · exact False.elim (hc (core_inside hr hcell))
    · exact (horizontal_decode hcell).symm

private noncomputable def assemble {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    (F : Grid k → Tile m) : Tile n :=
  ⟨combined n F, combined_valid hm hfit F⟩

private theorem recover_choice {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    {F G : Grid k → Tile m} (h : assemble hm hfit F = assemble hm hfit G)
    (b : Grid k) {p : Place} (hp : p ∈ (F b).val) : p ∈ (G b).val := by
  classical
  let q := embed m b p
  have hcore : core F q := ⟨b,p,hp,rfl⟩
  have hq : q ∈ combined n F := Finset.mem_filter.mpr ⟨core_allowed hfit hcore,Or.inl hcore⟩
  have heq : combined n F = combined n G := congrArg Subtype.val h
  rw [heq] at hq
  rcases (Finset.mem_filter.mp hq).2 with ⟨e,t,ht,he⟩ | he
  · have hp' := (in_placements m p).mp (((valid m _).mp (F b).property).1 hp) _ (origin_mem p)
    have ht' := (in_placements m t).mp (((valid m _).mp (G e).property).1 ht) _ (origin_mem t)
    have he' : step m b (origin p) = step m e (origin t) := congrArg origin he
    have hb := recover_index hm hp' ht' he'
    subst e
    have he'' := shift_injective _ _ he
    exact he'' ▸ ht
  · exact False.elim (extra_outside he (origin_mem q) (core_inside hcore (origin_mem q)))

theorem blocks {m N : ℕ} (hm : 0 < m) : a m ^ ((N/m)^2) ≤ a N := by
  classical
  have hf := Nat.mul_div_le N m
  have hi : Function.Injective (assemble hm hf) := by
    intro F G h
    funext b
    apply Subtype.ext
    ext p
    exact ⟨recover_choice hm hf h b,recover_choice hm hf h.symm b⟩
  have hcard := Fintype.card_le_of_injective _ hi
  have card_tile (u : ℕ) : Fintype.card (Tile u) = a u := Fintype.card_coe _
  have card_grid (k : ℕ) : Fintype.card (Grid k) = k^2 := by
    simp [Grid,pow_two]
  simpa only [Fintype.card_fun,card_tile,card_grid] using hcard

end TrimerBlocks
end

section

namespace SquareEntropy
open Filter Topology

noncomputable def density (a : ℕ → ℕ) (m : ℕ) : ℝ := Real.log (a m) / (m : ℝ)^2

noncomputable def entropy (a : ℕ → ℕ) : ℝ := sSup (density a '' Set.Ioi 0)

private theorem bounded {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2)) : BddAbove (density a '' Set.Ioi 0) := by
  use Real.log 8
  rintro _ ⟨m,hm,rfl⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
  have hpow : (a m : ℝ) ≤ (8 : ℝ)^(m^2) := by exact_mod_cast hbound m
  have H := Real.log_le_log (by exact_mod_cast hpos m) hpow
  rw [Real.log_pow] at H
  simpa [mul_comm] using H

theorem tendsto_density {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2))
    (hblock : ∀ m N, 0 < m → a m ^ ((N/m)^2) ≤ a N) :
    Tendsto (density a) atTop (𝓝 (entropy a)) := by
  have hB := bounded hpos hbound
  have hne : (density a '' Set.Ioi 0).Nonempty :=
    ⟨density a 1,1,by simp,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨m,hm,rfl⟩,hx⟩ := (lt_csSup_iff hB hne).mp hx
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hh := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_div_const hm')
    have hr : Tendsto (fun n : ℕ => ((n/m:ℕ):ℝ)/n) atTop (𝓝 (1/(m:ℝ))) := by
      apply (hh.div_const (m:ℝ)).congr'
      filter_upwards with n
      simp only [Function.comp_apply,Nat.floor_div_eq_div]
      field_simp
    have ht : Tendsto (fun n : ℕ => Real.log (a m) * (((n/m:ℕ):ℝ)/n)^2)
        atTop (𝓝 (density a m)) := by
      simpa [density,div_pow,div_eq_mul_inv] using (hr.pow 2).const_mul (Real.log (a m))
    filter_upwards [(tendsto_order.mp ht).1 _ hx] with n hn
    apply hn.trans_le
    rw [density, div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hb : (a m : ℝ)^((n/m)^2) ≤ a n := by exact_mod_cast hblock m n hm
    have H := Real.log_le_log (pow_pos (by exact_mod_cast hpos m) _) hb
    rw [Real.log_pow] at H
    simpa [mul_comm] using H
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (le_csSup hB ⟨n, hn, rfl⟩).trans_lt hx

theorem two_le_exp {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2)) (h1 : 2 ≤ a 1) : 2 ≤ Real.exp (entropy a) := by
  have H : density a 1 ≤ entropy a := le_csSup (bounded hpos hbound) ⟨1,by simp,rfl⟩
  have hlog : Real.log 2 ≤ Real.log (a 1) := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
  have := Real.exp_le_exp.mpr (hlog.trans (by simpa [density] using H))
  simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using this

end SquareEntropy
end

section

namespace TrimerExact
open OMA.S_oeis_a139772 Finset

private abbrev Cell := ℕ × ℕ
private abbrev Tile := ℕ × ℕ × Bool

private def Covers (B : Finset Cell) (S : Finset Tile) : Prop :=
  S.biUnion cells = B ∧ (S : Set Tile).PairwiseDisjoint cells

private noncomputable def family (n : ℕ) (B : Finset Cell) : Finset (Finset Tile) := by
  classical
  exact (placements n).powerset.filter (Covers B)

private theorem mem_family {n B S} :
    S ∈ family n B ↔ S ⊆ placements n ∧ Covers B S := by
  classical
  simp [family]

private theorem board_eq (n : ℕ) :
    a n = (family n (range (3*n) ×ˢ range (3*n))).card := by
  unfold a
  congr 1
  ext S
  rw [mem_family, mem_filter, mem_powerset]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h
    have hinside {p : Tile} (hp : p ∈ S) {c : Cell} (hc : c ∈ cells p) :
        c ∈ range (3*n) ×ˢ range (3*n) := by
      simpa using (mem_filter.mp (hs hp)).2 c hc
    constructor
    · ext c
      constructor
      · intro hc
        obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
        exact hinside hp hc
      · intro hc
        obtain ⟨p,hp,-⟩ := card_eq_one_iff_existsUnique.mp (h c hc)
        exact mem_biUnion.mpr ⟨p,mem_filter.mp hp⟩
    · intro p hp q hq hne
      apply disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨r,_,hr⟩ := card_eq_one_iff_existsUnique.mp (h c (hinside hp hcp))
      exact hne ((hr p (mem_filter.mpr ⟨hp,hcp⟩)).trans (hr q (mem_filter.mpr ⟨hq,hcq⟩)).symm)
  · rintro ⟨he,hd⟩ c hc
    rw [← he] at hc
    obtain ⟨p,hp,hcp⟩ := mem_biUnion.mp hc
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨p,mem_filter.mpr ⟨hp,hcp⟩,?_⟩
    intro q hq
    obtain ⟨hq,hcq⟩ := mem_filter.mp hq
    by_contra hne
    exact disjoint_left.mp (hd hq hp hne) hcq hcp

private def origin (p : Tile) : Cell := (p.1,p.2.1)
private theorem origin_mem (p : Tile) : origin p ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells,origin]

private theorem family_empty (n : ℕ) : (family n ∅).card = 1 := by
  have he : family n ∅ = {∅} := by
    ext S
    rw [mem_family,mem_singleton]
    constructor
    · rintro ⟨_,hu,_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hm : origin t ∈ S.biUnion cells := mem_biUnion.mpr ⟨t,ht,origin_mem t⟩
      simp [hu] at hm
    · rintro rfl
      simp [Covers]
  simp [he]

private theorem remove_tile {n B S p} (hS : S ∈ family n B) (hp : p ∈ S) :
    S.erase p ∈ family n (B \ cells p) := by
  obtain ⟨hsub,hu,hd⟩ := mem_family.mp hS
  refine mem_family.mpr ⟨(erase_subset _ _).trans hsub,?_,?_⟩
  · ext c
    constructor
    · intro hc
      obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
      obtain ⟨hqp,hq⟩ := mem_erase.mp hq
      exact mem_sdiff.mpr ⟨hu ▸ mem_biUnion.mpr ⟨q,hq,hqc⟩, disjoint_left.mp (hd hq hp hqp) hqc⟩
    · intro hc
      obtain ⟨hc,hcp⟩ := mem_sdiff.mp hc
      rw [← hu] at hc
      obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,hq⟩,hqc⟩
  · exact fun _ hq _ hr hne => hd (mem_of_mem_erase hq) (mem_of_mem_erase hr) hne

private theorem add_tile {n B S p} (hp : p ∈ placements n) (hc : cells p ⊆ B)
    (hS : S ∈ family n (B \ cells p)) : insert p S ∈ family n B := by
  obtain ⟨hsub,hu,hd⟩ := mem_family.mp hS
  refine mem_family.mpr ⟨insert_subset hp hsub,?_,?_⟩
  · rw [biUnion_insert,hu,union_sdiff_of_subset hc]
  · have disj q (hq : q ∈ S) : Disjoint (cells q) (cells p) := by
      apply disjoint_left.mpr
      intro c hc
      have hm : c ∈ S.biUnion cells := mem_biUnion.mpr ⟨q,hq,hc⟩
      exact (mem_sdiff.mp (hu ▸ hm)).2
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨hd,fun q hq _ => (disj q hq).symm⟩

private theorem count_branch {n B} (p : Tile) :
    ((family n B).filter (fun S => p ∈ S)).card =
      if p ∈ placements n ∧ cells p ⊆ B then (family n (B \ cells p)).card else 0 := by
  classical
  split_ifs with h
  · refine card_bij' (fun S _ => S.erase p) (fun T _ => insert p T) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS,hp⟩ := mem_filter.mp hS
      exact remove_tile hS hp
    · intro T hT
      exact mem_filter.mpr ⟨add_tile h.1 h.2 hT,mem_insert_self _ _⟩
    · intro S hS
      exact insert_erase (mem_filter.mp hS).2
    · intro T hT
      have hu := (mem_family.mp hT).2.1
      have hp : p ∉ T := by
        intro hm
        have H : origin p ∈ T.biUnion cells := mem_biUnion.mpr ⟨p,hm,origin_mem p⟩
        exact (mem_sdiff.mp (hu ▸ H)).2 (origin_mem p)
      simp [hp]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS,hp⟩ := mem_filter.mp hS
    obtain ⟨hsub,hu,_⟩ := mem_family.mp hS
    exact h ⟨hsub hp,fun c hc => hu ▸ mem_biUnion.mpr ⟨p,hp,hc⟩⟩

private theorem count_split {n B} (c : Cell) (hc : c ∈ B)
    (hfront : ∀ p : Tile, c ∈ cells p → origin p ∈ B → origin p = c) :
    (family n B).card =
      (if (c.1,c.2,false) ∈ placements n ∧ cells (c.1,c.2,false) ⊆ B then
        (family n (B \ cells (c.1,c.2,false))).card else 0) +
      (if (c.1,c.2,true) ∈ placements n ∧ cells (c.1,c.2,true) ⊆ B then
        (family n (B \ cells (c.1,c.2,true))).card else 0) := by
  let A (b : Bool) := (family n B).filter (fun S => (c.1,c.2,b) ∈ S)
  have hU : family n B = A false ∪ A true := by
    ext S
    constructor
    · intro hS
      have hu := (mem_family.mp hS).2.1
      obtain ⟨p,hp,hpc⟩ := mem_biUnion.mp (hu.symm ▸ hc)
      have hcorner := hfront p hpc (hu ▸ mem_biUnion.mpr ⟨p,hp,origin_mem p⟩)
      have he : p = (c.1,c.2,p.2.2) := by rw [← hcorner]; rfl
      cases hb : p.2.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hS,he.trans (by rw [hb]) ▸ hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hS,he.trans (by rw [hb]) ▸ hp⟩)
    · intro hS
      rcases mem_union.mp hS with h | h <;> exact (mem_filter.mp h).1
  have hD : Disjoint (A false) (A true) := by
    apply disjoint_left.mpr
    intro S hf ht
    obtain ⟨hS,hf⟩ := mem_filter.mp hf
    have h := (mem_family.mp hS).2.2 hf (mem_filter.mp ht).2 (by simp)
    exact disjoint_left.mp h (origin_mem _) (origin_mem _)
  calc
    _ = (A false ∪ A true).card := congrArg card hU
    _ = (A false).card + (A true).card := card_union_of_disjoint hD
    _ = _ := by simp only [A,count_branch]

private def square (w : ℕ) := range w ×ˢ range w
private def board (w m : ℕ) : Finset Cell :=
  (square w).filter (fun c => m.testBit (w*c.1+c.2))

private theorem mem_board {w m r c : ℕ} :
    (r,c) ∈ board w m ↔ r < w ∧ c < w ∧ m.testBit (w*r+c) := by
  simp [board,square,and_assoc]

private def lead (m : ℕ) := (m ^^^ (m-1)).log2
private def blocked (w m r c : ℕ) : Bool := !m.testBit (w*r+c)
private def pivotOK (w m r c : ℕ) : Bool :=
  r < w && c < w && m.testBit (w*r+c) &&
  (r < 1 || blocked w m (r-1) c) && (r < 2 || blocked w m (r-2) c) &&
  (c < 1 || blocked w m r (c-1)) && (c < 2 || blocked w m r (c-2))

private theorem pivot_spec {w m r c} (h : pivotOK w m r c) :
    (r,c) ∈ board w m ∧
      ∀ p : Tile, (r,c) ∈ cells p → origin p ∈ board w m → origin p = (r,c) := by
  simp only [pivotOK, blocked, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hr,hc⟩,hb⟩,hv1⟩,hv2⟩,hh1⟩,hh2⟩ := h
  refine ⟨mem_board.mpr ⟨hr,hc,hb⟩,?_⟩
  rintro ⟨x,y,b⟩ hxy hm
  obtain ⟨_,_,ht⟩ := mem_board.mp hm
  cases b <;> simp [cells,origin] at hxy ⊢ <;>
    rcases hxy with h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> simp_all

private def extent (w r c : ℕ) (b : Bool) : Bool :=
  if b then r < w && c+2 < w else r+2 < w && c < w
private def tileBits (w r c : ℕ) (b : Bool) : ℕ :=
  if b then 2^(w*r+c) ||| 2^(w*r+(c+1)) ||| 2^(w*r+(c+2))
  else 2^(w*r+c) ||| 2^(w*(r+1)+c) ||| 2^(w*(r+2)+c)

private def fits (w m r c : ℕ) (b : Bool) : Bool :=
  extent w r c b && m.testBit (w*r+c) &&
    (if b then m.testBit (w*r+(c+1)) && m.testBit (w*r+(c+2))
     else m.testBit (w*(r+1)+c) && m.testBit (w*(r+2)+c))

private theorem tile_bit_spec {w r c x y : ℕ} {b : Bool} (he : extent w r c b)
    (_hx : x < w) (hy : y < w) :
    (tileBits w r c b).testBit (w*x+y) ↔ (x,y) ∈ cells (r,c,b) := by
  have uniq {u v : ℕ} (hv : v < w) : w*x+y = w*u+v ↔ x=u ∧ y=v := by
    constructor
    · intro h
      have hmod := congrArg (· % w) h
      simp [Nat.add_mod,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hv] at hmod
      subst v
      exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) (Nat.add_right_cancel h),rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl
  have U {u v : ℕ} (hv : v < w) : w*u+v = w*x+y ↔ x=u ∧ y=v := eq_comm.trans (uniq hv)
  cases b <;> simp [extent] at he <;>
    simp only [tileBits,Bool.false_eq_true,if_false,if_true,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      cells,mem_insert,mem_singleton,Prod.mk.injEq] <;>
    simp only [U (show c<w by omega),or_assoc]
  simp only [U (show c+1<w by omega),U (show c+2<w by omega)]

private theorem extent_of_fits {w m r c b} (h : fits w m r c b) : extent w r c b := by
  simp [fits] at h
  exact h.1.1

private theorem fits_spec {n m r c b} :
    fits (3*n) m r c b ↔
      (r,c,b) ∈ placements n ∧ cells (r,c,b) ⊆ board (3*n) m := by
  have hp : (r,c,b) ∈ placements n ↔ extent (3*n) r c b := by
    have hmem (p : Tile) : p ∈ placements n ↔ ∀ d ∈ cells p, d.1 < 3*n ∧ d.2 < 3*n := by
      constructor
      · intro h; exact (mem_filter.mp h).2
      · intro h
        have hi := h _ (origin_mem p)
        exact mem_filter.mpr ⟨by simpa [origin] using hi,h⟩
    rw [hmem]
    cases b <;> simp [extent,cells] <;> omega
  rw [hp]
  cases b <;> simp [fits,extent,cells,insert_subset_iff,mem_board] <;> grind

private theorem erase_mask {w m r c b} (hf : fits w m r c b) (hs : cells (r,c,b) ⊆ board w m) :
    board w (m ^^^ tileBits w r c b) = board w m \ cells (r,c,b) := by
  ext ⟨x,y⟩
  simp only [mem_board,mem_sdiff,Nat.testBit_xor]
  by_cases hx : x < w <;> by_cases hy : y < w <;> simp_all only [false_and,true_and,and_false]
  have ht := tile_bit_spec (extent_of_fits hf) hx hy (x:=x) (y:=y)
  have hbit : (x,y) ∈ cells (r,c,b) → m.testBit (w*x+y) := fun h => (mem_board.mp (hs h)).2.2
  cases hm : m.testBit (w*x+y) <;> cases hb : (tileBits w r c b).testBit (w*x+y) <;> simp_all

private noncomputable def answer (n m : ℕ) := (family n (board (3*n) m)).card

private theorem answer_zero (n : ℕ) : answer n 0 = 1 := by
  have h : board (3*n) 0 = ∅ := by ext ⟨x,y⟩; simp [mem_board]
  simpa [answer,h] using family_empty n

private theorem answer_step {n m r c} (hp : pivotOK (3*n) m r c) :
    answer n m =
      (if fits (3*n) m r c false then answer n (m ^^^ tileBits (3*n) r c false) else 0) +
      (if fits (3*n) m r c true then answer n (m ^^^ tileBits (3*n) r c true) else 0) := by
  obtain ⟨hm,hf⟩ := pivot_spec hp
  rw [answer,count_split (r,c) hm hf]
  simp only [← fits_spec]
  congr 1 <;> split <;> rename_i h
  · rw [answer,erase_mask h (fits_spec.mp h).2]
  · rfl
  · rw [answer,erase_mask h (fits_spec.mp h).2]
  · rfl

private theorem full_board : board 9 (2^81-1) = square 9 := by
  have h : ∀ i j : Fin 9, (2^81-1 : ℕ).testBit (9*i.val+j.val) := by decide +kernel
  ext ⟨x,y⟩
  simp only [mem_board,square,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h' => ⟨h'.1,h'.2,h ⟨x,h'.1⟩ ⟨y,h'.2⟩⟩⟩

private theorem a_three_eq : a 3 = answer 3 (2^81-1) := by
  rw [board_eq,answer,show 3*3=9 by decide,full_board]
  rfl
private inductive Tab
  | e
  | N (m v : ℕ) (l r : Tab)

open Tab

private def lookup (m : ℕ) : Tab → Option ℕ
  | e => none
  | N k v l r => if m = k then some v else if m < k then lookup m l else lookup m r

private def nodeOK (w : ℕ) (all : Tab) (m v : ℕ) : Bool :=
  if m = 0 then v == 1 else
    let r := lead m / w
    let c := lead m % w
    let branch (b : Bool) :=
      if fits w m r c b then
        let k := m ^^^ tileBits w r c b
        if k < m then lookup k all else none
      else some 0
    pivotOK w m r c && (Option.map₂ (· + ·) (branch false) (branch true) == some v)

private def checks (w : ℕ) (all : Tab) : Tab → Bool
  | e => true
  | N m v l r => nodeOK w all m v && checks w all l && checks w all r

private theorem checked_lookup {w all t m v} (h : checks w all t) (hv : lookup m t = some v) :
    nodeOK w all m v := by
  induction t with
  | e => simp [lookup] at hv
  | N k z l r hl hr =>
    simp only [checks,Bool.and_eq_true] at h
    simp only [lookup] at hv
    split at hv
    · subst k; cases hv; exact h.1.1
    · split at hv
      · exact hl h.1.2 hv
      · exact hr h.2 hv

private theorem check_sound (n : ℕ) (t : Tab) (h : checks (3*n) t t) {m v}
    (hv : lookup m t = some v) : answer n m = v := by
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hh := checked_lookup h hv
    by_cases hm : m = 0
    · subst m; rw [answer_zero]; symm; simpa [nodeOK] using hh
    let w := 3*n
    let r := lead m / w
    let c := lead m % w
    let branch (b : Bool) : Option ℕ :=
      if fits w m r c b then
        let k := m ^^^ tileBits w r c b
        if k < m then lookup k t else none
      else some 0
    have hm' : pivotOK w m r c ∧ Option.map₂ (· + ·) (branch false) (branch true) = some v := by
      simpa only [nodeOK,if_neg hm,Bool.and_eq_true,beq_iff_eq,branch,r,c,w] using hh
    have hb (b : Bool) (z : ℕ) (hz : branch b = some z) :
        (if fits w m r c b then answer n (m ^^^ tileBits w r c b) else 0) = z := by
      by_cases hf : fits w m r c b
      · by_cases hlt : m ^^^ tileBits w r c b < m
        · simpa [hf] using ih _ hlt (by simpa [branch,hf,hlt] using hz)
        · simp [branch,hf,hlt] at hz
      · simpa [branch,hf] using hz
    obtain ⟨hp,hs⟩ := hm'
    rw [answer_step hp]
    cases h0 : branch false <;> cases h1 : branch true <;> simp [h0,h1,Option.map₂] at hs
    rw [hb _ _ h0,hb _ _ h1,hs]

/- The balanced tree records each reachable residual board and its claimed count.
The kernel checks both recursive branches at every entry. -/
private def nodes0 : Tab :=
  (N 0x31188000000000000000 0 (N 0x1c000000000000000000 1 (N 0x7038000000000000000 1 (N 0x7000000000000000000 1 (N 0 1 e e) e) (N 0xe070000000000000000 1 (N 0xe000000000000000000 1 e e) e)) (N 0x23118000000000000000 0 (N 0x23000000000000000000 0 (N 0x1c0e0000000000000000 1 e e) e) (N 0x31000000000000000000 0 e e))) (N 0x3f0e0000000000000000 1 (N 0x3f000000000000000000 1 (N 0x381c0000000000000000 1 (N 0x38000000000000000000 1 e e) e) (N 0x3f070000000000000000 1 (N 0x3f038000000000000000 1 e e) e)) (N 0x3f1c0000000000000000 1 (N 0x3f188000000000000000 0 (N 0x3f118000000000000000 0 e e) e) (N 0x3f1f8000000000000000 1 e e))))

private def nodes1 : Tab :=
  (N 0x7e070000000000000000 1 (N 0x77000000000000000000 1 (N 0x62310000000000000000 0 (N 0x62000000000000000000 0 (N 0x46230000000000000000 0 e e) e) (N 0x70380000000000000000 1 (N 0x70000000000000000000 1 e e) e)) (N 0x773b8000000000000000 1 (N 0x77380000000000000000 1 (N 0x77038000000000000000 1 e e) e) (N 0x7e000000000000000000 1 e e))) (N 0x7e3f0000000000000000 1 (N 0x7e230000000000000000 0 (N 0x7e1c0000000000000000 1 (N 0x7e0e0000000000000000 1 e e) e) (N 0x7e380000000000000000 1 (N 0x7e310000000000000000 0 e e) e)) (N 0xc4000000000000000000 0 (N 0x8c460000000000000000 0 (N 0x8c000000000000000000 0 e e) e) (N 0xc4620000000000000000 0 e e))))

private def nodes2 : Tab :=
  (N 0xfc0e0000000000000000 1 (N 0xee000000000000000000 1 (N 0xe7038000000000000000 1 (N 0xe7000000000000000000 1 (N 0xe0700000000000000000 1 e e) e) (N 0xe7738000000000000000 1 (N 0xe7700000000000000000 1 e e) e)) (N 0xee770000000000000000 1 (N 0xee700000000000000000 1 (N 0xee070000000000000000 1 e e) e) (N 0xfc000000000000000000 1 e e))) (N 0xfc7e0000000000000000 1 (N 0xfc460000000000000000 0 (N 0xfc380000000000000000 1 (N 0xfc1c0000000000000000 1 e e) e) (N 0xfc700000000000000000 1 (N 0xfc620000000000000000 0 e e) e)) (N 0x103818000000000000000 0 (N 0x103000000000000000000 0 (N 0x100804000000000000000 1 e e) e) (N 0x107804000000000000000 1 e e))))

private def nodes3 : Tab :=
  (N 0x11f070000000000000000 0 (N 0x1188c0000000000000000 0 (N 0x111000000000000000000 0 (N 0x10e874000000000000000 1 (N 0x10e804000000000000000 1 e e) e) (N 0x118000000000000000000 0 (N 0x111888000000000000000 0 e e) e)) (N 0x11f000000000000000000 0 (N 0x11c8e4000000000000000 1 (N 0x11c804000000000000000 1 e e) e) (N 0x11f038000000000000000 0 e e))) (N 0x123804000000000000000 0 (N 0x11f888000000000000000 0 (N 0x11f818000000000000000 0 (N 0x11f0e0000000000000000 0 e e) e) (N 0x11f8f8000000000000000 0 (N 0x11f8c0000000000000000 0 e e) e)) (N 0x13198c000000000000000 0 (N 0x131804000000000000000 0 (N 0x12391c000000000000000 0 e e) e) (N 0x138804000000000000000 1 e e))))

private def nodes4 : Tab :=
  (N 0x13f9c4000000000000000 1 (N 0x13f83c000000000000000 1 (N 0x13b818000000000000000 0 (N 0x13b1c0000000000000000 0 (N 0x13b000000000000000000 0 e e) e) (N 0x13f804000000000000000 1 (N 0x13b9d8000000000000000 0 e e) e)) (N 0x13f91c000000000000000 0 (N 0x13f8e4000000000000000 1 (N 0x13f874000000000000000 1 e e) e) (N 0x13f98c000000000000000 0 e e))) (N 0x170804000000000000000 1 (N 0x146a34000000000000000 0 (N 0x146804000000000000000 0 (N 0x13f9fc000000000000000 1 e e) e) (N 0x162b14000000000000000 0 (N 0x162804000000000000000 0 e e) e)) (N 0x173380000000000000000 0 (N 0x173000000000000000000 0 (N 0x170b84000000000000000 1 e e) e) (N 0x173818000000000000000 0 e e))))

private def nodes5 : Tab :=
  (N 0x17eb84000000000000000 1 (N 0x17e874000000000000000 1 (N 0x177b84000000000000000 1 (N 0x17783c000000000000000 1 (N 0x177804000000000000000 1 e e) e) (N 0x17e804000000000000000 1 (N 0x177bbc000000000000000 1 e e) e)) (N 0x17ea34000000000000000 0 (N 0x17e9c4000000000000000 1 (N 0x17e8e4000000000000000 1 e e) e) (N 0x17eb14000000000000000 0 e e))) (N 0x183c1a000000000000000 0 (N 0x181000000000000000000 0 (N 0x180c06000000000000000 1 (N 0x17ebf4000000000000000 1 e e) e) (N 0x183402000000000000000 0 (N 0x181c08000000000000000 0 e e) e)) (N 0x188000000000000000000 0 (N 0x187c3e000000000000000 1 (N 0x187c06000000000000000 1 e e) e) (N 0x188c40000000000000000 0 e e))))

private def nodes6 : Tab :=
  (N 0x18fc78000000000000000 0 (N 0x18f070000000000000000 0 (N 0x18ec76000000000000000 1 (N 0x18ec06000000000000000 1 (N 0x18cc64000000000000000 0 e e) e) (N 0x18f038000000000000000 0 (N 0x18f000000000000000000 0 e e) e)) (N 0x18fc08000000000000000 0 (N 0x18f818000000000000000 0 (N 0x18f460000000000000000 0 e e) e) (N 0x18fc40000000000000000 0 e e))) (N 0x19cce6000000000000000 1 (N 0x198402000000000000000 0 (N 0x191c8a000000000000000 0 (N 0x191402000000000000000 0 e e) e) (N 0x19cc06000000000000000 1 (N 0x198cc2000000000000000 0 e e) e)) (N 0x19dc08000000000000000 0 (N 0x19d0e0000000000000000 0 (N 0x19d000000000000000000 0 e e) e) (N 0x19dce8000000000000000 0 e e))))

private def nodes7 : Tab :=
  (N 0x1b1d8e000000000000000 0 (N 0x19fcc2000000000000000 0 (N 0x19f4e2000000000000000 0 (N 0x19f472000000000000000 0 (N 0x19f43a000000000000000 0 e e) e) (N 0x19fc8a000000000000000 0 (N 0x19fc1a000000000000000 0 e e) e)) (N 0x1a3d1e000000000000000 0 (N 0x1a3c06000000000000000 0 (N 0x19fcfa000000000000000 0 e e) e) (N 0x1b1c06000000000000000 0 e e))) (N 0x1b9c08000000000000000 0 (N 0x1b9000000000000000000 0 (N 0x1b8dc6000000000000000 1 (N 0x1b8c06000000000000000 1 e e) e) (N 0x1b91c0000000000000000 0 e e)) (N 0x1bb5c2000000000000000 0 (N 0x1bb402000000000000000 0 (N 0x1b9dc8000000000000000 0 e e) e) (N 0x1bbc1a000000000000000 0 e e))))

private def nodes8 : Tab :=
  (N 0x1c0e07000000000000000 2 (N 0x1bfd8e000000000000000 0 (N 0x1bfc76000000000000000 1 (N 0x1bfc3e000000000000000 1 (N 0x1bfc06000000000000000 1 e e) e) (N 0x1bfd1e000000000000000 0 (N 0x1bfce6000000000000000 1 e e) e)) (N 0x1c0000000000000000000 1 (N 0x1bfdfe000000000000000 1 (N 0x1bfdc6000000000000000 1 e e) e) (N 0x1c0e00000000000000000 1 e e))) (N 0x1c4e24000000000000000 0 (N 0x1c3603000000000000000 0 (N 0x1c1e09000000000000000 0 (N 0x1c1201000000000000000 0 e e) e) (N 0x1c4804000000000000000 0 (N 0x1c3e1b000000000000000 0 e e) e)) (N 0x1c7000000000000000000 1 (N 0x1c6e36000000000000000 0 (N 0x1c6c06000000000000000 0 e e) e) (N 0x1c7038000000000000000 1 e e))))

private def nodes9 : Tab :=
  (N 0x1cce65000000000000000 0 (N 0x1c7e38000000000000000 1 (N 0x1c7c08000000000000000 0 (N 0x1c7818000000000000000 0 (N 0x1c7620000000000000000 0 e e) e) (N 0x1c7e07000000000000000 2 (N 0x1c7e00000000000000000 1 e e) e)) (N 0x1c8e41000000000000000 0 (N 0x1c8201000000000000000 0 (N 0x1c7e3f000000000000000 2 e e) e) (N 0x1cca05000000000000000 0 e e))) (N 0x1cee77000000000000000 2 (N 0x1cee00000000000000000 1 (N 0x1ce070000000000000000 1 (N 0x1ce000000000000000000 1 e e) e) (N 0x1cee70000000000000000 1 (N 0x1cee07000000000000000 2 e e) e)) (N 0x1cf271000000000000000 0 (N 0x1cf239000000000000000 0 (N 0x1cf201000000000000000 0 e e) e) (N 0x1cf661000000000000000 0 e e))))

private def nodes10 : Tab :=
  (N 0x1dce07000000000000000 2 (N 0x1d8603000000000000000 0 (N 0x1cfe79000000000000000 0 (N 0x1cfe41000000000000000 0 (N 0x1cfe09000000000000000 0 e e) e) (N 0x1d1e8b000000000000000 0 (N 0x1d1603000000000000000 0 e e) e)) (N 0x1dc0e0000000000000000 1 (N 0x1dc000000000000000000 1 (N 0x1d8ec3000000000000000 0 e e) e) (N 0x1dce00000000000000000 1 e e))) (N 0x1ddee9000000000000000 0 (N 0x1dd201000000000000000 0 (N 0x1dcee7000000000000000 2 (N 0x1dcee0000000000000000 1 e e) e) (N 0x1dde09000000000000000 0 (N 0x1dd2e1000000000000000 0 e e) e)) (N 0x1df673000000000000000 0 (N 0x1df63b000000000000000 0 (N 0x1df603000000000000000 0 e e) e) (N 0x1df6e3000000000000000 0 e e))))

private def nodes11 : Tab :=
  (N 0x1e2c06000000000000000 0 (N 0x1e0f00800000000000000 1 (N 0x1dfefb000000000000000 0 (N 0x1dfec3000000000000000 0 (N 0x1dfe8b000000000000000 0 e e) e) (N 0x1e0804000000000000000 1 (N 0x1e0100800000000000000 1 e e) e)) (N 0x1e1301800000000000000 0 (N 0x1e0f07800000000000000 3 (N 0x1e0f04000000000000000 1 e e) e) (N 0x1e1f09800000000000000 0 e e))) (N 0x1e3703800000000000000 0 (N 0x1e3118000000000000000 0 (N 0x1e3000000000000000000 0 (N 0x1e2f16000000000000000 0 e e) e) (N 0x1e3700000000000000000 0 (N 0x1e3310000000000000000 0 e e) e)) (N 0x1e3e00000000000000000 0 (N 0x1e3c08000000000000000 0 (N 0x1e3818000000000000000 0 e e) e) (N 0x1e3e07000000000000000 0 e e))))

private def nodes12 : Tab :=
  (N 0x1e7804000000000000000 1 (N 0x1e6f36800000000000000 0 (N 0x1e4904800000000000000 0 (N 0x1e3f1f000000000000000 0 (N 0x1e3f1b800000000000000 0 e e) e) (N 0x1e6d06800000000000000 0 (N 0x1e4f24800000000000000 0 e e) e)) (N 0x1e7330800000000000000 0 (N 0x1e7138800000000000000 1 (N 0x1e7100800000000000000 1 e e) e) (N 0x1e7720800000000000000 0 e e))) (N 0x1e7f07800000000000000 3 (N 0x1e7d08800000000000000 0 (N 0x1e7918800000000000000 0 (N 0x1e783c000000000000000 1 e e) e) (N 0x1e7f04000000000000000 1 (N 0x1e7f00800000000000000 1 e e) e)) (N 0x1e7f3f800000000000000 3 (N 0x1e7f3c000000000000000 1 (N 0x1e7f38800000000000000 1 e e) e) (N 0x1e8301800000000000000 0 e e))))

private def nodes13 : Tab :=
  (N 0x1eef74000000000000000 1 (N 0x1ee874000000000000000 1 (N 0x1ee100800000000000000 1 (N 0x1ecf65800000000000000 0 (N 0x1ecb05800000000000000 0 e e) e) (N 0x1ee804000000000000000 1 (N 0x1ee170800000000000000 1 e e) e)) (N 0x1eef07800000000000000 3 (N 0x1eef04000000000000000 1 (N 0x1eef00800000000000000 1 e e) e) (N 0x1eef70800000000000000 1 e e))) (N 0x1efb19800000000000000 0 (N 0x1ef339800000000000000 0 (N 0x1ef301800000000000000 0 (N 0x1eef77800000000000000 3 e e) e) (N 0x1ef761800000000000000 0 (N 0x1ef371800000000000000 0 e e) e)) (N 0x1eff79800000000000000 0 (N 0x1eff41800000000000000 0 (N 0x1eff09800000000000000 0 e e) e) (N 0x1f0180c00000000000000 1 e e))))

private def nodes14 : Tab :=
  (N 0x1f1703800000000000000 0 (N 0x1f1000000000000000000 0 (N 0x1f0f84400000000000000 1 (N 0x1f0f80c00000000000000 1 (N 0x1f0c06000000000000000 1 e e) e) (N 0x1f0f87c00000000000000 4 (N 0x1f0f86000000000000000 1 e e) e)) (N 0x1f1381c00000000000000 0 (N 0x1f1380000000000000000 0 (N 0x1f1188000000000000000 0 e e) e) (N 0x1f1700000000000000000 0 e e))) (N 0x1f1f89c00000000000000 0 (N 0x1f1e00000000000000000 0 (N 0x1f1c08000000000000000 0 (N 0x1f1888000000000000000 0 e e) e) (N 0x1f1f88000000000000000 0 (N 0x1f1e07000000000000000 0 e e) e)) (N 0x1f2c86400000000000000 0 (N 0x1f1f8f000000000000000 0 (N 0x1f1f8b800000000000000 0 e e) e) (N 0x1f2f96400000000000000 0 e e))))

private def nodes15 : Tab :=
  (N 0x1f3e87400000000000000 0 (N 0x1f3783c00000000000000 0 (N 0x1f3402000000000000000 0 (N 0x1f3390400000000000000 0 (N 0x1f3198400000000000000 0 e e) e) (N 0x1f3782000000000000000 0 (N 0x1f3780400000000000000 0 e e) e)) (N 0x1f3c88400000000000000 0 (N 0x1f3c1a000000000000000 0 (N 0x1f3898400000000000000 0 e e) e) (N 0x1f3e80400000000000000 0 e e))) (N 0x1f4984c00000000000000 0 (N 0x1f3f9bc00000000000000 0 (N 0x1f3f9a000000000000000 0 (N 0x1f3f98400000000000000 0 e e) e) (N 0x1f3f9f400000000000000 0 e e)) (N 0x1f6fb6c00000000000000 0 (N 0x1f6d86c00000000000000 0 (N 0x1f4fa4c00000000000000 0 e e) e) (N 0x1f7180c00000000000000 1 e e))))

private def nodes16 : Tab :=
  (N 0x1f7f86000000000000000 1 (N 0x1f7c06000000000000000 1 (N 0x1f7884400000000000000 1 (N 0x1f77a0c00000000000000 0 (N 0x1f73b0c00000000000000 0 e e) e) (N 0x1f7998c00000000000000 0 (N 0x1f78bc400000000000000 1 e e) e)) (N 0x1f7f80c00000000000000 1 (N 0x1f7d88c00000000000000 0 (N 0x1f7c3e000000000000000 1 e e) e) (N 0x1f7f84400000000000000 1 e e))) (N 0x1f8000000000000000000 1 (N 0x1f7fbc400000000000000 1 (N 0x1f7fb8c00000000000000 1 (N 0x1f7f87c00000000000000 4 e e) e) (N 0x1f7fbfc00000000000000 4 (N 0x1f7fbe000000000000000 1 e e) e)) (N 0x1f8380000000000000000 1 (N 0x1f81c0e00000000000000 2 (N 0x1f81c0000000000000000 1 e e) e) (N 0x1f8381c00000000000000 1 e e))))

private def nodes17 : Tab :=
  (N 0x1f8fc3800000000000000 1 (N 0x1f8e00000000000000000 1 (N 0x1f88c4600000000000000 1 (N 0x1f88c0000000000000000 0 (N 0x1f8703800000000000000 1 e e) e) (N 0x1f8c46200000000000000 1 (N 0x1f8c40000000000000000 0 e e) e)) (N 0x1f8fc0e00000000000000 2 (N 0x1f8fc0000000000000000 1 (N 0x1f8e07000000000000000 2 e e) e) (N 0x1f8fc1c00000000000000 1 e e))) (N 0x1f91c8200000000000000 0 (N 0x1f8fc7000000000000000 2 (N 0x1f8fc6200000000000000 1 (N 0x1f8fc4600000000000000 1 e e) e) (N 0x1f9040200000000000000 0 (N 0x1f8fc7e00000000000000 6 e e) e)) (N 0x1f93c1000000000000000 0 (N 0x1f93c0200000000000000 0 (N 0x1f9201000000000000000 0 e e) e) (N 0x1f93c1e00000000000000 0 e e))))

private def nodes18 : Tab :=
  (N 0x1f9fcf200000000000000 0 (N 0x1f9e47200000000000000 0 (N 0x1f9c48200000000000000 0 (N 0x1f98c8200000000000000 0 (N 0x1f9743a00000000000000 0 e e) e) (N 0x1f9e40200000000000000 0 (N 0x1f9e09000000000000000 0 e e) e)) (N 0x1f9fc9e00000000000000 0 (N 0x1f9fc9000000000000000 0 (N 0x1f9fc8200000000000000 0 e e) e) (N 0x1f9fcba00000000000000 0 e e))) (N 0x1fb442200000000000000 0 (N 0x1fb0c0600000000000000 0 (N 0x1fafd6600000000000000 0 (N 0x1facc6600000000000000 0 e e) e) (N 0x1fb3d0600000000000000 0 (N 0x1fb1d8600000000000000 0 e e) e)) (N 0x1fb7c2200000000000000 0 (N 0x1fb7c0600000000000000 0 (N 0x1fb603000000000000000 0 e e) e) (N 0x1fb7c3000000000000000 0 e e))))

private def nodes19 : Tab :=
  (N 0x1fbfdf600000000000000 0 (N 0x1fbec7600000000000000 0 (N 0x1fbcc8600000000000000 0 (N 0x1fbc5a200000000000000 0 (N 0x1fb8d8600000000000000 0 e e) e) (N 0x1fbec0600000000000000 0 (N 0x1fbe1b000000000000000 0 e e) e)) (N 0x1fbfdb000000000000000 0 (N 0x1fbfda200000000000000 0 (N 0x1fbfd8600000000000000 0 e e) e) (N 0x1fbfdbe00000000000000 0 e e))) (N 0x1fc3a0100000000000000 1 (N 0x1fc1e0100000000000000 1 (N 0x1fc100800000000000000 1 (N 0x1fc020100000000000000 1 e e) e) (N 0x1fc1e0f00000000000000 3 (N 0x1fc1e0800000000000000 1 e e) e)) (N 0x1fc723900000000000000 1 (N 0x1fc720100000000000000 1 (N 0x1fc3a1d00000000000000 1 e e) e) (N 0x1fc804000000000000000 1 e e))))

private def nodes20 : Tab :=
  (N 0x1fce24000000000000000 0 (N 0x1fcb85c00000000000000 1 (N 0x1fc9c4000000000000000 1 (N 0x1fc8e4700000000000000 2 (N 0x1fc8e4000000000000000 1 e e) e) (N 0x1fcb84000000000000000 1 (N 0x1fc9c4e00000000000000 1 e e) e)) (N 0x1fcc66300000000000000 1 (N 0x1fcc64000000000000000 0 (N 0x1fcc60100000000000000 0 e e) e) (N 0x1fce20100000000000000 1 e e))) (N 0x1fcfe0800000000000000 1 (N 0x1fcf04000000000000000 1 (N 0x1fcf00800000000000000 1 (N 0x1fce27100000000000000 2 e e) e) (N 0x1fcfe0100000000000000 1 (N 0x1fcf07800000000000000 3 e e) e)) (N 0x1fcfe3900000000000000 1 (N 0x1fcfe1d00000000000000 1 (N 0x1fcfe0f00000000000000 3 e e) e) (N 0x1fcfe4000000000000000 1 e e))))

private def nodes21 : Tab :=
  (N 0x1fd3e0300000000000000 0 (N 0x1fcfe7f00000000000000 9 (N 0x1fcfe6300000000000000 1 (N 0x1fcfe5c00000000000000 1 (N 0x1fcfe4e00000000000000 1 e e) e) (N 0x1fcfe7800000000000000 3 (N 0x1fcfe7100000000000000 2 e e) e)) (N 0x1fd221100000000000000 0 (N 0x1fd1e8300000000000000 0 (N 0x1fd060300000000000000 0 e e) e) (N 0x1fd301800000000000000 0 e e))) (N 0x1fd8e8300000000000000 0 (N 0x1fd3e1f00000000000000 0 (N 0x1fd3e1800000000000000 0 (N 0x1fd3e1100000000000000 0 e e) e) (N 0x1fd763b00000000000000 0 (N 0x1fd760300000000000000 0 e e) e)) (N 0x1fde60300000000000000 0 (N 0x1fde29100000000000000 0 (N 0x1fdc68300000000000000 0 e e) e) (N 0x1fde67300000000000000 0 e e))))

private def nodes22 : Tab :=
  (N 0x1fe1f0880000000000000 1 (N 0x1fdfef300000000000000 0 (N 0x1fdfe9800000000000000 0 (N 0x1fdfe9100000000000000 0 (N 0x1fdfe8300000000000000 0 e e) e) (N 0x1fdfebb00000000000000 0 (N 0x1fdfe9f00000000000000 0 e e) e)) (N 0x1fe180c00000000000000 1 (N 0x1fe110880000000000000 1 (N 0x1fe030180000000000000 1 e e) e) (N 0x1fe1f0180000000000000 1 e e))) (N 0x1fe733980000000000000 1 (N 0x1fe3b0180000000000000 1 (N 0x1fe1f0f80000000000000 4 (N 0x1fe1f0c00000000000000 1 e e) e) (N 0x1fe730180000000000000 1 (N 0x1fe3b1d80000000000000 1 e e) e)) (N 0x1fe8f0180000000000000 0 (N 0x1fe884400000000000000 1 (N 0x1fe814080000000000000 1 e e) e) (N 0x1fe8f4080000000000000 1 e e))))

private def nodes23 : Tab :=
  (N 0x1fece6000000000000000 1 (N 0x1fec06000000000000000 1 (N 0x1fe9d4e80000000000000 1 (N 0x1fe9d4080000000000000 1 (N 0x1fe8f4780000000000000 3 e e) e) (N 0x1feb95c80000000000000 1 (N 0x1feb94080000000000000 1 e e) e)) (N 0x1fec76000000000000000 1 (N 0x1fec74080000000000000 0 (N 0x1fec70180000000000000 0 e e) e) (N 0x1fec76380000000000000 2 e e))) (N 0x1fee34080000000000000 0 (N 0x1fedc6e00000000000000 1 (N 0x1fedc6000000000000000 1 (N 0x1fece6700000000000000 1 e e) e) (N 0x1fee30180000000000000 1 e e)) (N 0x1fef10880000000000000 1 (N 0x1fee37180000000000000 2 (N 0x1fee36000000000000000 0 e e) e) (N 0x1fef14080000000000000 1 e e))))

private def nodes24 : Tab :=
  (N 0x1feff3980000000000000 1 (N 0x1feff0180000000000000 1 (N 0x1fef84400000000000000 1 (N 0x1fef80c00000000000000 1 (N 0x1fef17880000000000000 3 e e) e) (N 0x1fef87c00000000000000 4 (N 0x1fef86000000000000000 1 e e) e)) (N 0x1feff0f80000000000000 4 (N 0x1feff0c00000000000000 1 (N 0x1feff0880000000000000 1 e e) e) (N 0x1feff1d80000000000000 1 e e))) (N 0x1feff6000000000000000 1 (N 0x1feff4780000000000000 3 (N 0x1feff4400000000000000 1 (N 0x1feff4080000000000000 1 e e) e) (N 0x1feff5c80000000000000 1 (N 0x1feff4e80000000000000 1 e e) e)) (N 0x1feff6e00000000000000 1 (N 0x1feff6700000000000000 1 (N 0x1feff6380000000000000 2 e e) e) (N 0x1feff7180000000000000 2 e e))))

private def nodes25 : Tab :=
  (N 0x1ff1188c0000000000000 1 (N 0x1ff070000000000000000 1 (N 0x1ff000000000000000000 1 (N 0x1feff7f80000000000000 13 (N 0x1feff7c00000000000000 4 e e) e) (N 0x1ff0381c0000000000000 2 (N 0x1ff038000000000000000 1 e e) e)) (N 0x1ff0e0700000000000000 1 (N 0x1ff0e0000000000000000 1 (N 0x1ff070380000000000000 1 e e) e) (N 0x1ff118000000000000000 0 e e))) (N 0x1ff1f81c0000000000000 2 (N 0x1ff1c0000000000000000 1 (N 0x1ff188c40000000000000 1 (N 0x1ff188000000000000000 0 e e) e) (N 0x1ff1f8000000000000000 1 (N 0x1ff1c0e00000000000000 2 e e) e)) (N 0x1ff1f88c0000000000000 1 (N 0x1ff1f8700000000000000 1 (N 0x1ff1f8380000000000000 1 e e) e) (N 0x1ff1f8c40000000000000 1 e e))))

private def nodes26 : Tab :=
  (N 0x1ff3b9dc0000000000000 2 (N 0x1ff380000000000000000 1 (N 0x1ff231180000000000000 0 (N 0x1ff230000000000000000 0 (N 0x1ff1f8fc0000000000000 6 e e) e) (N 0x1ff311880000000000000 0 (N 0x1ff310000000000000000 0 e e) e)) (N 0x1ff3b81c0000000000000 2 (N 0x1ff3b8000000000000000 1 (N 0x1ff381c00000000000000 1 e e) e) (N 0x1ff3b9c00000000000000 1 e e))) (N 0x1ff3f1880000000000000 0 (N 0x1ff3f0700000000000000 1 (N 0x1ff3f0380000000000000 1 (N 0x1ff3f0000000000000000 1 e e) e) (N 0x1ff3f1180000000000000 0 (N 0x1ff3f0e00000000000000 1 e e) e)) (N 0x1ff460000000000000000 0 (N 0x1ff3f1f80000000000000 1 (N 0x1ff3f1c00000000000000 1 e e) e) (N 0x1ff462300000000000000 0 e e))))

private def nodes27 : Tab :=
  (N 0x1ff773b80000000000000 1 (N 0x1ff73b800000000000000 1 (N 0x1ff703800000000000000 1 (N 0x1ff700000000000000000 1 (N 0x1ff623100000000000000 0 e e) e) (N 0x1ff7381c0000000000000 2 (N 0x1ff738000000000000000 1 e e) e)) (N 0x1ff770380000000000000 1 (N 0x1ff770000000000000000 1 (N 0x1ff73b9c0000000000000 2 e e) e) (N 0x1ff773800000000000000 1 e e))) (N 0x1ff7e2300000000000000 0 (N 0x1ff7e0e00000000000000 1 (N 0x1ff7e0700000000000000 1 (N 0x1ff7e0000000000000000 1 e e) e) (N 0x1ff7e1c00000000000000 1 e e)) (N 0x1ff7e3f00000000000000 1 (N 0x1ff7e3800000000000000 1 (N 0x1ff7e3100000000000000 0 e e) e) (N 0x1ff804020000000000000 1 e e))))

private def nodes28 : Tab :=
  (N 0x1ff8e4720000000000000 1 (N 0x1ff888000000000000000 0 (N 0x1ff83c1e0000000000000 2 (N 0x1ff83c020000000000000 1 (N 0x1ff81c0c0000000000000 1 e e) e) (N 0x1ff8743a0000000000000 1 (N 0x1ff874020000000000000 1 e e) e)) (N 0x1ff8c4600000000000000 1 (N 0x1ff8c0000000000000000 0 (N 0x1ff88c440000000000000 1 e e) e) (N 0x1ff8e4020000000000000 1 e e))) (N 0x1ff8fc440000000000000 1 (N 0x1ff8f8380000000000000 0 (N 0x1ff8f81c0000000000000 0 (N 0x1ff8f8000000000000000 0 e e) e) (N 0x1ff8fc0c0000000000000 1 (N 0x1ff8f8700000000000000 0 e e) e)) (N 0x1ff91c020000000000000 0 (N 0x1ff8fc7c0000000000000 4 (N 0x1ff8fc600000000000000 1 e e) e) (N 0x1ff91c8e0000000000000 1 e e))))

private def nodes29 : Tab :=
  (N 0x1ff9fc720000000000000 1 (N 0x1ff9dc0c0000000000000 1 (N 0x1ff9c4e20000000000000 2 (N 0x1ff9c4020000000000000 1 (N 0x1ff98cc60000000000000 1 e e) e) (N 0x1ff9d8e00000000000000 0 (N 0x1ff9d8000000000000000 0 e e) e)) (N 0x1ff9fc1e0000000000000 2 (N 0x1ff9fc020000000000000 1 (N 0x1ff9dcec0000000000000 1 e e) e) (N 0x1ff9fc3a0000000000000 1 e e))) (N 0x1ffa351a0000000000000 0 (N 0x1ff9fce20000000000000 2 (N 0x1ff9fcc60000000000000 1 (N 0x1ff9fc8e0000000000000 1 e e) e) (N 0x1ffa34020000000000000 0 (N 0x1ff9fcfe0000000000000 6 e e) e)) (N 0x1ffb84020000000000000 1 (N 0x1ffb158a0000000000000 0 (N 0x1ffb14020000000000000 0 e e) e) (N 0x1ffb85c20000000000000 1 e e))))

private def nodes30 : Tab :=
  (N 0x1ffbf4e20000000000000 1 (N 0x1ffbbdc20000000000000 1 (N 0x1ffb9dcc0000000000000 1 (N 0x1ffb9c0c0000000000000 1 (N 0x1ffb99c00000000000000 0 e e) e) (N 0x1ffbbc1e0000000000000 2 (N 0x1ffbbc020000000000000 1 e e) e)) (N 0x1ffbf43a0000000000000 1 (N 0x1ffbf4020000000000000 1 (N 0x1ffbbdde0000000000000 2 e e) e) (N 0x1ffbf4720000000000000 1 e e))) (N 0x1ffc08000000000000000 0 (N 0x1ffbf5c20000000000000 1 (N 0x1ffbf58a0000000000000 0 (N 0x1ffbf51a0000000000000 0 e e) e) (N 0x1ffc06030000000000000 1 (N 0x1ffbf5fa0000000000000 1 e e) e)) (N 0x1ffc1e0d0000000000000 1 (N 0x1ffc1a010000000000000 0 (N 0x1ffc0e040000000000000 1 e e) e) (N 0x1ffc3e030000000000000 1 e e))))

private def nodes31 : Tab :=
  (N 0x1ffc7c0c0000000000000 0 (N 0x1ffc763b0000000000000 1 (N 0x1ffc64020000000000000 0 (N 0x1ffc46200000000000000 1 (N 0x1ffc40000000000000000 0 e e) e) (N 0x1ffc76030000000000000 1 (N 0x1ffc66320000000000000 0 e e) e)) (N 0x1ffc78380000000000000 0 (N 0x1ffc781c0000000000000 0 (N 0x1ffc78000000000000000 0 e e) e) (N 0x1ffc7a300000000000000 0 e e))) (N 0x1ffc8e450000000000000 1 (N 0x1ffc7e3c0000000000000 3 (N 0x1ffc7e200000000000000 1 (N 0x1ffc7e040000000000000 1 e e) e) (N 0x1ffc8a010000000000000 0 e e)) (N 0x1ffce6030000000000000 1 (N 0x1ffcc6610000000000000 1 (N 0x1ffcc2010000000000000 0 e e) e) (N 0x1ffce6730000000000000 1 e e))))

private def nodes32 : Tab :=
  (N 0x1ffcfe7d0000000000000 4 (N 0x1ffcfa390000000000000 0 (N 0x1ffcee740000000000000 1 (N 0x1ffcee040000000000000 1 (N 0x1ffce8700000000000000 0 e e) e) (N 0x1ffcfa1d0000000000000 0 (N 0x1ffcfa010000000000000 0 e e) e)) (N 0x1ffcfe450000000000000 1 (N 0x1ffcfe0d0000000000000 1 (N 0x1ffcfa710000000000000 0 e e) e) (N 0x1ffcfe610000000000000 1 e e))) (N 0x1ffdc6e30000000000000 2 (N 0x1ffd8e030000000000000 0 (N 0x1ffd1e8f0000000000000 1 (N 0x1ffd1e030000000000000 0 e e) e) (N 0x1ffdc6030000000000000 1 (N 0x1ffd8ec70000000000000 1 e e) e)) (N 0x1ffdce040000000000000 1 (N 0x1ffdc8e00000000000000 0 (N 0x1ffdc8000000000000000 0 e e) e) (N 0x1ffdcee40000000000000 1 e e))))

private def nodes33 : Tab :=
  (N 0x1ffdfeff0000000000000 6 (N 0x1ffdfe3b0000000000000 1 (N 0x1ffddeed0000000000000 1 (N 0x1ffdde0d0000000000000 1 (N 0x1ffddae10000000000000 0 e e) e) (N 0x1ffdfe1f0000000000000 2 (N 0x1ffdfe030000000000000 1 e e) e)) (N 0x1ffdfec70000000000000 1 (N 0x1ffdfe8f0000000000000 1 (N 0x1ffdfe730000000000000 1 e e) e) (N 0x1ffdfee30000000000000 2 e e))) (N 0x1ffe1b018000000000000 0 (N 0x1ffe07038000000000000 3 (N 0x1ffe07000000000000000 2 (N 0x1ffe00000000000000000 1 e e) e) (N 0x1ffe0f048000000000000 1 (N 0x1ffe09008000000000000 0 e e) e)) (N 0x1ffe27120000000000000 0 (N 0x1ffe24020000000000000 0 (N 0x1ffe1f0d8000000000000 1 e e) e) (N 0x1ffe36030000000000000 0 e e))))

private def nodes34 : Tab :=
  (N 0x1ffe41008000000000000 0 (N 0x1ffe3e040000000000000 0 (N 0x1ffe39180000000000000 0 (N 0x1ffe381c0000000000000 2 (N 0x1ffe38000000000000000 1 e e) e) (N 0x1ffe3c0c0000000000000 0 (N 0x1ffe3b100000000000000 0 e e) e)) (N 0x1ffe3f1c0000000000000 4 (N 0x1ffe3f038000000000000 3 (N 0x1ffe3f000000000000000 2 e e) e) (N 0x1ffe3f1f8000000000000 6 e e))) (N 0x1ffe77000000000000000 2 (N 0x1ffe67328000000000000 0 (N 0x1ffe65028000000000000 0 (N 0x1ffe47208000000000000 1 e e) e) (N 0x1ffe70380000000000000 1 (N 0x1ffe70000000000000000 1 e e) e)) (N 0x1ffe773b8000000000000 3 (N 0x1ffe77380000000000000 2 (N 0x1ffe77038000000000000 3 e e) e) (N 0x1ffe79008000000000000 0 e e))))

private def nodes35 : Tab :=
  (N 0x1ffee0000000000000000 1 (N 0x1ffe7f3c8000000000000 3 (N 0x1ffe7d0c8000000000000 0 (N 0x1ffe7b308000000000000 0 (N 0x1ffe79388000000000000 0 e e) e) (N 0x1ffe7f208000000000000 1 (N 0x1ffe7f048000000000000 1 e e) e)) (N 0x1ffec3018000000000000 0 (N 0x1ffe8f458000000000000 1 (N 0x1ffe8b018000000000000 0 e e) e) (N 0x1ffec7618000000000000 1 e e))) (N 0x1ffee9008000000000000 0 (N 0x1ffee7038000000000000 3 (N 0x1ffee7000000000000000 2 (N 0x1ffee0700000000000000 1 e e) e) (N 0x1ffee7738000000000000 3 (N 0x1ffee7700000000000000 2 e e) e)) (N 0x1ffeef748000000000000 1 (N 0x1ffeef048000000000000 1 (N 0x1ffee9708000000000000 0 e e) e) (N 0x1ffefb018000000000000 0 e e))))

private def nodes36 : Tab :=
  (N 0x1fff0783c000000000000 4 (N 0x1ffeff7d8000000000000 4 (N 0x1ffeff0d8000000000000 1 (N 0x1ffefb718000000000000 0 (N 0x1ffefb398000000000000 0 e e) e) (N 0x1ffeff618000000000000 1 (N 0x1ffeff458000000000000 1 e e) e)) (N 0x1fff07804000000000000 2 (N 0x1fff04020000000000000 1 (N 0x1fff00804000000000000 1 e e) e) (N 0x1fff07820000000000000 1 e e))) (N 0x1fff188c0000000000000 1 (N 0x1fff16030000000000000 0 (N 0x1fff0f84c000000000000 1 (N 0x1fff0980c000000000000 0 e e) e) (N 0x1fff18000000000000000 0 (N 0x1fff178b0000000000000 0 e e) e)) (N 0x1fff1b81c000000000000 0 (N 0x1fff1b800000000000000 0 (N 0x1fff19880000000000000 0 e e) e) (N 0x1fff1c0c0000000000000 1 e e))))

private def nodes37 : Tab :=
  (N 0x1fff389c4000000000000 2 (N 0x1fff24824000000000000 0 (N 0x1fff1f8c0000000000000 3 (N 0x1fff1f038000000000000 0 (N 0x1fff1f000000000000000 0 e e) e) (N 0x1fff1f8f8000000000000 4 (N 0x1fff1f8dc000000000000 4 e e) e)) (N 0x1fff379b4000000000000 0 (N 0x1fff36834000000000000 0 (N 0x1fff27924000000000000 0 e e) e) (N 0x1fff38804000000000000 1 e e))) (N 0x1fff3e844000000000000 0 (N 0x1fff3c020000000000000 1 (N 0x1fff3b904000000000000 0 (N 0x1fff39984000000000000 0 e e) e) (N 0x1fff3c8c4000000000000 0 (N 0x1fff3c1e0000000000000 2 e e) e)) (N 0x1fff3f83c000000000000 4 (N 0x1fff3f820000000000000 1 (N 0x1fff3f804000000000000 2 e e) e) (N 0x1fff3f9c4000000000000 4 e e))))

private def nodes38 : Tab :=
  (N 0x1fff77820000000000000 1 (N 0x1fff70804000000000000 1 (N 0x1fff47a0c000000000000 1 (N 0x1fff4180c000000000000 0 (N 0x1fff3f9fc000000000000 8 e e) e) (N 0x1fff67b2c000000000000 0 (N 0x1fff6582c000000000000 0 e e) e)) (N 0x1fff743a0000000000000 1 (N 0x1fff74020000000000000 1 (N 0x1fff70b84000000000000 1 e e) e) (N 0x1fff77804000000000000 2 e e))) (N 0x1fff799cc000000000000 0 (N 0x1fff77ba0000000000000 1 (N 0x1fff77b84000000000000 2 (N 0x1fff7783c000000000000 4 e e) e) (N 0x1fff7980c000000000000 0 (N 0x1fff77bbc000000000000 4 e e) e)) (N 0x1fff7d8cc000000000000 0 (N 0x1fff7bb0c000000000000 0 (N 0x1fff79b8c000000000000 0 e e) e) (N 0x1fff7f84c000000000000 1 e e))))

private def nodes39 : Tab :=
  (N 0x1fff89c00000000000000 0 (N 0x1fff87c22000000000000 1 (N 0x1fff84422000000000000 1 (N 0x1fff80c06000000000000 1 (N 0x1fff7fbcc000000000000 3 e e) e) (N 0x1fff87c06000000000000 2 (N 0x1fff86030000000000000 1 e e) e)) (N 0x1fff88000000000000000 0 (N 0x1fff87c3e000000000000 5 (N 0x1fff87c30000000000000 1 e e) e) (N 0x1fff88c40000000000000 1 e e))) (N 0x1fff8e040000000000000 1 (N 0x1fff8b81c000000000000 0 (N 0x1fff8b800000000000000 0 (N 0x1fff89c0e000000000000 0 e e) e) (N 0x1fff8c440000000000000 1 e e)) (N 0x1fff8fc40000000000000 4 (N 0x1fff8f038000000000000 0 (N 0x1fff8f000000000000000 0 e e) e) (N 0x1fff8fc4e000000000000 5 e e))))

private def nodes40 : Tab :=
  (N 0x1fff9c4c2000000000000 1 (N 0x1fff99c82000000000000 0 (N 0x1fff97cb2000000000000 0 (N 0x1fff96432000000000000 0 (N 0x1fff8fc78000000000000 5 e e) e) (N 0x1fff98cc2000000000000 1 (N 0x1fff98402000000000000 0 e e) e)) (N 0x1fff9bc10000000000000 0 (N 0x1fff9bc02000000000000 0 (N 0x1fff9a010000000000000 0 e e) e) (N 0x1fff9bc1e000000000000 0 e e))) (N 0x1fff9fcd0000000000000 1 (N 0x1fff9f402000000000000 0 (N 0x1fff9e442000000000000 0 (N 0x1fff9e0d0000000000000 1 e e) e) (N 0x1fff9fcc2000000000000 3 (N 0x1fff9f43a000000000000 0 e e) e)) (N 0x1fffa4c26000000000000 0 (N 0x1fff9fcfa000000000000 4 (N 0x1fff9fcde000000000000 5 e e) e) (N 0x1fffa7d26000000000000 0 e e))))

private def nodes41 : Tab :=
  (N 0x1fffbec46000000000000 0 (N 0x1fffbc422000000000000 1 (N 0x1fffb8dc6000000000000 2 (N 0x1fffb8c06000000000000 1 (N 0x1fffb7db6000000000000 0 e e) e) (N 0x1fffbbd06000000000000 0 (N 0x1fffb9d86000000000000 0 e e) e)) (N 0x1fffbe030000000000000 1 (N 0x1fffbccc6000000000000 0 (N 0x1fffbc5e2000000000000 2 e e) e) (N 0x1fffbe1f0000000000000 2 e e))) (N 0x1fffbfde2000000000000 2 (N 0x1fffbfc30000000000000 1 (N 0x1fffbfc22000000000000 1 (N 0x1fffbfc06000000000000 2 e e) e) (N 0x1fffbfdc6000000000000 4 (N 0x1fffbfc3e000000000000 5 e e) e)) (N 0x1fffc0000000000000000 1 (N 0x1fffbfdfe000000000000 10 (N 0x1fffbfdf0000000000000 2 e e) e) (N 0x1fffc0e00000000000000 2 e e))))

private def nodes42 : Tab :=
  (N 0x1fffc7e00000000000000 6 (N 0x1fffc4623000000000000 1 (N 0x1fffc3800000000000000 1 (N 0x1fffc1c0e000000000000 1 (N 0x1fffc1c00000000000000 1 e e) e) (N 0x1fffc4600000000000000 1 (N 0x1fffc381c000000000000 1 e e) e)) (N 0x1fffc7000000000000000 2 (N 0x1fffc6231000000000000 1 (N 0x1fffc6200000000000000 1 e e) e) (N 0x1fffc7038000000000000 3 e e))) (N 0x1fffc7e38000000000000 8 (N 0x1fffc7e1c000000000000 7 (N 0x1fffc7e0e000000000000 7 (N 0x1fffc7e07000000000000 8 e e) e) (N 0x1fffc7e31000000000000 1 (N 0x1fffc7e23000000000000 1 e e) e)) (N 0x1fffc8e41000000000000 1 (N 0x1fffc8201000000000000 0 (N 0x1fffc7e3f000000000000 13 e e) e) (N 0x1fffc9008000000000000 0 e e))))

private def nodes43 : Tab :=
  (N 0x1fffcfe48000000000000 1 (N 0x1fffce241000000000000 1 (N 0x1fffcba01000000000000 0 (N 0x1fffc9e0f000000000000 0 (N 0x1fffc9e08000000000000 0 e e) e) (N 0x1fffcc641000000000000 1 (N 0x1fffcba1d000000000000 0 e e) e)) (N 0x1fffcf239000000000000 0 (N 0x1fffcf201000000000000 0 (N 0x1fffcf048000000000000 1 e e) e) (N 0x1fffcfe41000000000000 4 e e))) (N 0x1fffd7eb3000000000000 0 (N 0x1fffcfe79000000000000 5 (N 0x1fffcfe5d000000000000 5 (N 0x1fffcfe4f000000000000 6 e e) e) (N 0x1fffd6633000000000000 0 e e)) (N 0x1fffd9e83000000000000 0 (N 0x1fffd8ec3000000000000 1 (N 0x1fffd8603000000000000 0 e e) e) (N 0x1fffda211000000000000 0 e e))))

private def nodes44 : Tab :=
  (N 0x1fffdfec3000000000000 3 (N 0x1fffde2d1000000000000 1 (N 0x1fffdbe18000000000000 0 (N 0x1fffdbe11000000000000 0 (N 0x1fffdbe03000000000000 0 e e) e) (N 0x1fffdc6c3000000000000 1 (N 0x1fffdbe1f000000000000 0 e e) e)) (N 0x1fffdf603000000000000 0 (N 0x1fffdf0d8000000000000 1 (N 0x1fffde643000000000000 0 e e) e) (N 0x1fffdf63b000000000000 0 e e))) (N 0x1fffe0804000000000000 1 (N 0x1fffdfedf000000000000 6 (N 0x1fffdfed8000000000000 1 (N 0x1fffdfed1000000000000 1 e e) e) (N 0x1fffe0100800000000000 1 (N 0x1fffdfefb000000000000 4 e e) e)) (N 0x1fffe0f07800000000000 4 (N 0x1fffe0f04000000000000 1 (N 0x1fffe0f00800000000000 2 e e) e) (N 0x1fffe1d00800000000000 1 e e))))

private def nodes45 : Tab :=
  (N 0x1fffe6300800000000000 1 (N 0x1fffe4723800000000000 2 (N 0x1fffe4020000000000000 1 (N 0x1fffe391c800000000000 1 (N 0x1fffe3900800000000000 1 e e) e) (N 0x1fffe4720000000000000 1 (N 0x1fffe4700800000000000 1 e e) e)) (N 0x1fffe5c20000000000000 1 (N 0x1fffe4e27000000000000 1 (N 0x1fffe4e20000000000000 1 e e) e) (N 0x1fffe5c2e000000000000 1 e e))) (N 0x1fffe7804000000000000 2 (N 0x1fffe7100800000000000 2 (N 0x1fffe6331800000000000 1 (N 0x1fffe6320000000000000 0 e e) e) (N 0x1fffe7138800000000000 3 (N 0x1fffe7120000000000000 0 e e) e)) (N 0x1fffe7f00800000000000 6 (N 0x1fffe783c000000000000 4 (N 0x1fffe7820000000000000 1 e e) e) (N 0x1fffe7f04000000000000 2 e e))))

private def nodes46 : Tab :=
  (N 0x1fffe8301800000000000 0 (N 0x1fffe7f2e000000000000 1 (N 0x1fffe7f20000000000000 1 (N 0x1fffe7f1c800000000000 7 (N 0x1fffe7f0e800000000000 7 e e) e) (N 0x1fffe7f27000000000000 1 (N 0x1fffe7f23800000000000 2 e e) e)) (N 0x1fffe7f3c000000000000 4 (N 0x1fffe7f38800000000000 8 (N 0x1fffe7f31800000000000 1 e e) e) (N 0x1fffe7f3f800000000000 17 e e))) (N 0x1fffe9f0c000000000000 0 (N 0x1fffe980c000000000000 0 (N 0x1fffe9108800000000000 0 (N 0x1fffe8f41800000000000 1 e e) e) (N 0x1fffe9f08800000000000 0 (N 0x1fffe9f01800000000000 0 e e) e)) (N 0x1fffebb1d800000000000 0 (N 0x1fffebb01800000000000 0 (N 0x1fffe9f0f800000000000 0 e e) e) (N 0x1fffec741800000000000 1 e e))))

private def nodes47 : Tab :=
  (N 0x1ffff0180c00000000000 1 (N 0x1fffeff48800000000000 1 (N 0x1fffef339800000000000 0 (N 0x1fffef301800000000000 0 (N 0x1fffef148800000000000 1 e e) e) (N 0x1fffeff41800000000000 4 (N 0x1fffef84c000000000000 1 e e) e)) (N 0x1fffeff5d800000000000 5 (N 0x1fffeff4f800000000000 7 (N 0x1fffeff4c000000000000 1 e e) e) (N 0x1fffeff79800000000000 5 e e))) (N 0x1ffff0f86000000000000 1 (N 0x1ffff0f80c00000000000 2 (N 0x1ffff0c06000000000000 1 (N 0x1ffff0884400000000000 1 e e) e) (N 0x1ffff0f84400000000000 1 e e)) (N 0x1ffff1d8ec00000000000 1 (N 0x1ffff1d80c00000000000 1 (N 0x1ffff0f87c00000000000 5 e e) e) (N 0x1ffff3980c00000000000 1 e e))))

private def nodes48 : Tab :=
  (N 0x1ffff63a0400000000000 0 (N 0x1ffff47a3c00000000000 3 (N 0x1ffff4780c00000000000 1 (N 0x1ffff4422000000000000 1 (N 0x1ffff40a0400000000000 1 e e) e) (N 0x1ffff47a2000000000000 1 (N 0x1ffff47a0400000000000 1 e e) e)) (N 0x1ffff6030000000000000 1 (N 0x1ffff5cae400000000000 1 (N 0x1ffff4ea7400000000000 1 e e) e) (N 0x1ffff6380c00000000000 1 e e))) (N 0x1ffff6e37000000000000 1 (N 0x1ffff6730000000000000 1 (N 0x1ffff63b1c00000000000 2 (N 0x1ffff63b0000000000000 1 e e) e) (N 0x1ffff6e30000000000000 1 (N 0x1ffff6733800000000000 1 e e) e)) (N 0x1ffff71b0000000000000 0 (N 0x1ffff71a0400000000000 0 (N 0x1ffff7180c00000000000 2 e e) e) (N 0x1ffff71b8c00000000000 3 e e))))

private def nodes49 : Tab :=
  (N 0x1ffff7f87c00000000000 12 (N 0x1ffff7c30000000000000 1 (N 0x1ffff78bc400000000000 4 (N 0x1ffff78b0000000000000 0 (N 0x1ffff78a0400000000000 1 e e) e) (N 0x1ffff7c22000000000000 1 (N 0x1ffff7c06000000000000 2 e e) e)) (N 0x1ffff7f84400000000000 2 (N 0x1ffff7f80c00000000000 6 (N 0x1ffff7c3e000000000000 5 e e) e) (N 0x1ffff7f86000000000000 2 e e))) (N 0x1ffff7fa7400000000000 1 (N 0x1ffff7fa0400000000000 1 (N 0x1ffff7f9cc00000000000 7 (N 0x1ffff7f8ec00000000000 7 e e) e) (N 0x1ffff7fa3c00000000000 3 (N 0x1ffff7fa2000000000000 1 e e) e)) (N 0x1ffff7fb1c00000000000 2 (N 0x1ffff7fb0000000000000 1 (N 0x1ffff7fae400000000000 1 e e) e) (N 0x1ffff7fb3800000000000 1 e e))))

private def nodes50 : Tab :=
  (N 0x1ffff8703800000000000 1 (N 0x1ffff81c0000000000000 2 (N 0x1ffff7fbe000000000000 5 (N 0x1ffff7fbc400000000000 4 (N 0x1ffff7fb8c00000000000 8 e e) e) (N 0x1ffff8000000000000000 1 (N 0x1ffff7fbfc00000000000 22 e e) e)) (N 0x1ffff8381c00000000000 1 (N 0x1ffff8380000000000000 1 (N 0x1ffff81c0e00000000000 3 e e) e) (N 0x1ffff8700000000000000 1 e e))) (N 0x1ffff8e07000000000000 3 (N 0x1ffff8c40000000000000 1 (N 0x1ffff88c4600000000000 1 (N 0x1ffff88c0000000000000 1 e e) e) (N 0x1ffff8e00000000000000 2 (N 0x1ffff8c46200000000000 1 e e) e)) (N 0x1ffff8fc1c00000000000 7 (N 0x1ffff8fc0e00000000000 8 (N 0x1ffff8fc0000000000000 6 e e) e) (N 0x1ffff8fc3800000000000 7 e e))))

private def nodes51 : Tab :=
  (N 0x1ffff9dc0e00000000000 3 (N 0x1ffff9880000000000000 0 (N 0x1ffff8fc7e00000000000 13 (N 0x1ffff8fc7000000000000 8 (N 0x1ffff8fc6200000000000 1 e e) e) (N 0x1ffff9188c00000000000 0 (N 0x1ffff9180000000000000 0 e e) e)) (N 0x1ffff9c0e000000000000 1 (N 0x1ffff9c00000000000000 1 (N 0x1ffff988c400000000000 0 e e) e) (N 0x1ffff9dc0000000000000 2 e e))) (N 0x1ffff9f87000000000000 1 (N 0x1ffff9f80000000000000 1 (N 0x1ffff9dcee00000000000 3 (N 0x1ffff9dce000000000000 2 e e) e) (N 0x1ffff9f83800000000000 1 (N 0x1ffff9f81c00000000000 1 e e) e)) (N 0x1ffff9f8e000000000000 1 (N 0x1ffff9f8c400000000000 0 (N 0x1ffff9f88c00000000000 0 e e) e) (N 0x1ffff9f8fc00000000000 1 e e))))

private def nodes52 : Tab :=
  (N 0x1ffffbb81c00000000000 1 (N 0x1ffffb9c0000000000000 2 (N 0x1ffffb118800000000000 0 (N 0x1ffffb100000000000000 0 (N 0x1ffffa311800000000000 0 e e) e) (N 0x1ffffb81c000000000000 1 (N 0x1ffffb800000000000000 1 e e) e)) (N 0x1ffffb9dce00000000000 3 (N 0x1ffffb9dc000000000000 2 (N 0x1ffffb9c0e00000000000 3 e e) e) (N 0x1ffffbb80000000000000 1 e e))) (N 0x1ffffbf0e000000000000 1 (N 0x1ffffbf00000000000000 1 (N 0x1ffffbb9dc00000000000 1 (N 0x1ffffbb9c000000000000 1 e e) e) (N 0x1ffffbf07000000000000 1 (N 0x1ffffbf03800000000000 1 e e) e)) (N 0x1ffffbf1c000000000000 1 (N 0x1ffffbf18800000000000 0 (N 0x1ffffbf11800000000000 0 e e) e) (N 0x1ffffbf1f800000000000 1 e e))))

private def nodes53 : Tab :=
  (N 0x1ffffc720100000000000 1 (N 0x1ffffc3a1d00000000000 1 (N 0x1ffffc1e0100000000000 2 (N 0x1ffffc0e0600000000000 1 (N 0x1ffffc0c0000000000000 1 e e) e) (N 0x1ffffc3a0100000000000 1 (N 0x1ffffc1e0f00000000000 3 e e) e)) (N 0x1ffffc600000000000000 1 (N 0x1ffffc462200000000000 1 (N 0x1ffffc440000000000000 1 e e) e) (N 0x1ffffc623000000000000 1 e e))) (N 0x1ffffc7e0600000000000 1 (N 0x1ffffc7c0e00000000000 5 (N 0x1ffffc7c0000000000000 4 (N 0x1ffffc723900000000000 1 e e) e) (N 0x1ffffc7c3800000000000 5 (N 0x1ffffc7c1c00000000000 5 e e) e)) (N 0x1ffffc7e3e00000000000 5 (N 0x1ffffc7e3000000000000 2 (N 0x1ffffc7e2200000000000 1 e e) e) (N 0x1ffffc8e0100000000000 1 e e))))

private def nodes54 : Tab :=
  (N 0x1ffffcfe3900000000000 7 (N 0x1ffffcec7000000000000 1 (N 0x1ffffce20100000000000 2 (N 0x1ffffcc66300000000000 1 (N 0x1ffffcc60100000000000 1 e e) e) (N 0x1ffffcec0000000000000 1 (N 0x1ffffce27100000000000 3 e e) e)) (N 0x1ffffcfe0f00000000000 8 (N 0x1ffffcfe0100000000000 6 (N 0x1ffffcee7600000000000 1 e e) e) (N 0x1ffffcfe1d00000000000 7 e e))) (N 0x1ffffd1a8d00000000000 0 (N 0x1ffffcfe7100000000000 8 (N 0x1ffffcfe6300000000000 1 (N 0x1ffffcfe4700000000000 1 e e) e) (N 0x1ffffd1a0100000000000 0 (N 0x1ffffcfe7f00000000000 13 e e) e)) (N 0x1ffffdc20100000000000 1 (N 0x1ffffd8ac500000000000 0 (N 0x1ffffd8a0100000000000 0 e e) e) (N 0x1ffffdc2e100000000000 1 e e))))

private def nodes55 : Tab :=
  (N 0x1ffffdfa8d00000000000 0 (N 0x1ffffddeef00000000000 3 (N 0x1ffffdde0100000000000 2 (N 0x1ffffdcee600000000000 1 (N 0x1ffffdcce000000000000 1 e e) e) (N 0x1ffffddee100000000000 2 (N 0x1ffffdde0f00000000000 3 e e) e)) (N 0x1ffffdfa3900000000000 1 (N 0x1ffffdfa1d00000000000 1 (N 0x1ffffdfa0100000000000 1 e e) e) (N 0x1ffffdfa7100000000000 1 e e))) (N 0x1ffffe040000000000000 1 (N 0x1ffffdfafd00000000000 1 (N 0x1ffffdfae100000000000 1 (N 0x1ffffdfac500000000000 0 e e) e) (N 0x1ffffe030180000000000 1 e e)) (N 0x1ffffe0f0680000000000 1 (N 0x1ffffe0d0080000000000 1 (N 0x1ffffe070200000000000 1 e e) e) (N 0x1ffffe1f0180000000000 2 e e))))

private def nodes56 : Tab :=
  (N 0x1ffffe3e0600000000000 0 (N 0x1ffffe3b1d80000000000 1 (N 0x1ffffe320100000000000 0 (N 0x1ffffe231000000000000 1 (N 0x1ffffe200000000000000 1 e e) e) (N 0x1ffffe3b0180000000000 1 (N 0x1ffffe331900000000000 0 e e) e)) (N 0x1ffffe3c1c00000000000 4 (N 0x1ffffe3c0e00000000000 4 (N 0x1ffffe3c0000000000000 3 e e) e) (N 0x1ffffe3d1800000000000 1 e e))) (N 0x1ffffe610080000000000 1 (N 0x1ffffe3f1e00000000000 4 (N 0x1ffffe3f1000000000000 2 (N 0x1ffffe3f0200000000000 1 e e) e) (N 0x1ffffe472280000000000 1 (N 0x1ffffe450080000000000 1 e e) e)) (N 0x1ffffe733980000000000 1 (N 0x1ffffe730180000000000 1 (N 0x1ffffe633080000000000 1 e e) e) (N 0x1ffffe740000000000000 1 e e))))

private def nodes57 : Tab :=
  (N 0x1ffffe8f4780000000000 1 (N 0x1ffffe7f0680000000000 1 (N 0x1ffffe7d0e80000000000 5 (N 0x1ffffe7d0080000000000 4 (N 0x1ffffe773a00000000000 1 e e) e) (N 0x1ffffe7d3880000000000 5 (N 0x1ffffe7d1c80000000000 5 e e) e)) (N 0x1ffffe7f3e80000000000 5 (N 0x1ffffe7f3080000000000 2 (N 0x1ffffe7f2280000000000 1 e e) e) (N 0x1ffffe8f0180000000000 1 e e))) (N 0x1ffffee47000000000000 1 (N 0x1ffffee30180000000000 2 (N 0x1ffffec76380000000000 1 (N 0x1ffffec70180000000000 1 e e) e) (N 0x1ffffee40000000000000 1 (N 0x1ffffee37180000000000 3 e e) e)) (N 0x1ffffeed7080000000000 1 (N 0x1ffffeed0080000000000 1 (N 0x1ffffee77200000000000 1 e e) e) (N 0x1ffffeef7680000000000 1 e e))))

private def nodes58 : Tab :=
  (N 0x1fffff048040000000000 1 (N 0x1ffffeff7180000000000 8 (N 0x1ffffeff3980000000000 7 (N 0x1ffffeff1d80000000000 7 (N 0x1ffffeff0f80000000000 8 e e) e) (N 0x1ffffeff6380000000000 1 (N 0x1ffffeff4780000000000 1 e e) e)) (N 0x1fffff038000000000000 3 (N 0x1fffff000000000000000 2 (N 0x1ffffeff7f80000000000 13 e e) e) (N 0x1fffff0381c0000000000 4 e e))) (N 0x1fffff1b0180000000000 0 (N 0x1fffff0f86c0000000000 1 (N 0x1fffff0d80c0000000000 1 (N 0x1fffff078240000000000 1 e e) e) (N 0x1fffff138900000000000 0 (N 0x1fffff120100000000000 0 e e) e)) (N 0x1fffff1c0e00000000000 6 (N 0x1fffff1c0000000000000 4 (N 0x1fffff1b8d80000000000 0 e e) e) (N 0x1fffff1c8c00000000000 1 e e))))

private def nodes59 : Tab :=
  (N 0x1fffff380000000000000 2 (N 0x1fffff1f8fc0000000000 12 (N 0x1fffff1f8000000000000 6 (N 0x1fffff1f0200000000000 0 (N 0x1fffff1e0600000000000 0 e e) e) (N 0x1fffff1f8e00000000000 9 (N 0x1fffff1f81c0000000000 8 e e) e)) (N 0x1fffff328140000000000 0 (N 0x1fffff239040000000000 1 (N 0x1fffff208040000000000 1 e e) e) (N 0x1fffff339940000000000 0 e e))) (N 0x1fffff3b9dc0000000000 4 (N 0x1fffff3b81c0000000000 4 (N 0x1fffff3b8000000000000 3 (N 0x1fffff381c00000000000 2 e e) e) (N 0x1fffff3b9c00000000000 3 e e)) (N 0x1fffff3c9c40000000000 4 (N 0x1fffff3c8e40000000000 4 (N 0x1fffff3c8040000000000 3 e e) e) (N 0x1fffff3d9840000000000 1 e e))))

private def nodes60 : Tab :=
  (N 0x1fffff7381c0000000000 4 (N 0x1fffff6180c0000000000 1 (N 0x1fffff3f9e40000000000 4 (N 0x1fffff3f9040000000000 2 (N 0x1fffff3f8240000000000 1 e e) e) (N 0x1fffff47a2c0000000000 1 (N 0x1fffff4580c0000000000 1 e e) e)) (N 0x1fffff703800000000000 2 (N 0x1fffff700000000000000 2 (N 0x1fffff63b0c0000000000 1 e e) e) (N 0x1fffff738000000000000 3 e e))) (N 0x1fffff7d80c0000000000 4 (N 0x1fffff748040000000000 1 (N 0x1fffff73b9c0000000000 4 (N 0x1fffff73b800000000000 3 e e) e) (N 0x1fffff77ba40000000000 1 (N 0x1fffff74b840000000000 1 e e) e)) (N 0x1fffff7db8c0000000000 5 (N 0x1fffff7d9cc0000000000 5 (N 0x1fffff7d8ec0000000000 5 e e) e) (N 0x1fffff7f86c0000000000 1 e e))))

private def nodes61 : Tab :=
  (N 0x1fffff8bc580000000000 0 (N 0x1fffff83c100000000000 1 (N 0x1fffff804020000000000 2 (N 0x1fffff7fbec0000000000 5 (N 0x1fffff7fb0c0000000000 2 e e) e) (N 0x1fffff83c020000000000 3 (N 0x1fffff820100000000000 1 e e) e)) (N 0x1fffff87c260000000000 1 (N 0x1fffff84c060000000000 1 (N 0x1fffff83c1e0000000000 5 e e) e) (N 0x1fffff8b0180000000000 0 e e))) (N 0x1fffff8e0600000000000 1 (N 0x1fffff8cc400000000000 1 (N 0x1fffff8c4600000000000 2 (N 0x1fffff8c0000000000000 3 e e) e) (N 0x1fffff8dc0e0000000000 5 (N 0x1fffff8dc000000000000 4 e e) e)) (N 0x1fffff8f81c0000000000 5 (N 0x1fffff8f8000000000000 4 (N 0x1fffff8f0200000000000 0 e e) e) (N 0x1fffff8fc600000000000 4 e e))))

private def nodes62 : Tab :=
  (N 0x1fffff9e0f00000000000 3 (N 0x1fffff9c4020000000000 4 (N 0x1fffff93c920000000000 0 (N 0x1fffff924120000000000 0 (N 0x1fffff8fc7c0000000000 5 e e) e) (N 0x1fffff9bcda0000000000 0 (N 0x1fffff9b41a0000000000 0 e e) e)) (N 0x1fffff9dc820000000000 1 (N 0x1fffff9ccc20000000000 1 (N 0x1fffff9c4e20000000000 6 e e) e) (N 0x1fffff9e0100000000000 2 e e))) (N 0x1fffff9fce20000000000 9 (N 0x1fffff9fc020000000000 6 (N 0x1fffff9f4220000000000 0 (N 0x1fffff9e4620000000000 0 e e) e) (N 0x1fffff9fc1e0000000000 10 (N 0x1fffff9fc100000000000 2 e e) e)) (N 0x1fffffa0c060000000000 1 (N 0x1fffff9fcfe0000000000 15 (N 0x1fffff9fcf00000000000 3 e e) e) (N 0x1fffffa3d060000000000 1 e e))))

private def nodes63 : Tab :=
  (N 0x1fffffbbdde0000000000 5 (N 0x1fffffbbc020000000000 3 (N 0x1fffffb85c20000000000 2 (N 0x1fffffb84020000000000 2 (N 0x1fffffb3d960000000000 0 e e) e) (N 0x1fffffba1d00000000000 1 (N 0x1fffffba0100000000000 1 e e) e)) (N 0x1fffffbbdc20000000000 3 (N 0x1fffffbbc1e0000000000 5 (N 0x1fffffbbc100000000000 1 e e) e) (N 0x1fffffbbdd00000000000 1 e e))) (N 0x1fffffbec660000000000 0 (N 0x1fffffbcdc60000000000 4 (N 0x1fffffbcce60000000000 4 (N 0x1fffffbcc060000000000 3 e e) e) (N 0x1fffffbdd860000000000 1 e e)) (N 0x1fffffbfde60000000000 4 (N 0x1fffffbfd060000000000 2 (N 0x1fffffbfc260000000000 1 e e) e) (N 0x1fffffc06030000000000 2 e e))))

private def nodes64 : Tab :=
  (N 0x1fffffc5c0e0000000000 6 (N 0x1fffffc40000000000000 4 (N 0x1fffffc3e110000000000 1 (N 0x1fffffc3e030000000000 3 (N 0x1fffffc30180000000000 1 e e) e) (N 0x1fffffc3e1f0000000000 6 (N 0x1fffffc3e180000000000 1 e e) e)) (N 0x1fffffc4e070000000000 6 (N 0x1fffffc4e000000000000 5 (N 0x1fffffc46200000000000 2 e e) e) (N 0x1fffffc5c000000000000 5 e e))) (N 0x1fffffc7e270000000000 6 (N 0x1fffffc78000000000000 5 (N 0x1fffffc70200000000000 1 (N 0x1fffffc62200000000000 1 e e) e) (N 0x1fffffc7e200000000000 5 (N 0x1fffffc781c0000000000 6 e e) e)) (N 0x1fffffcb2190000000000 0 (N 0x1fffffc7e3c0000000000 6 (N 0x1fffffc7e2e0000000000 6 e e) e) (N 0x1fffffcbe590000000000 0 e e))))

private def nodes65 : Tab :=
  (N 0x1fffffcfe610000000000 4 (N 0x1fffffcde0f0000000000 6 (N 0x1fffffcd0080000000000 1 (N 0x1fffffcce410000000000 1 (N 0x1fffffcc6610000000000 2 e e) e) (N 0x1fffffcde080000000000 1 (N 0x1fffffcde010000000000 4 e e) e)) (N 0x1fffffcfa010000000000 4 (N 0x1fffffcf2210000000000 0 (N 0x1fffffce2610000000000 1 e e) e) (N 0x1fffffcfa1d0000000000 5 e e))) (N 0x1fffffdb61b0000000000 0 (N 0x1fffffcfe7d0000000000 5 (N 0x1fffffcfe6f0000000000 6 (N 0x1fffffcfe680000000000 1 e e) e) (N 0x1fffffd3e930000000000 0 (N 0x1fffffd26130000000000 0 e e) e)) (N 0x1fffffdc6e30000000000 6 (N 0x1fffffdc6030000000000 4 (N 0x1fffffdbedb0000000000 0 e e) e) (N 0x1fffffdcec30000000000 1 e e))))

private def nodes66 : Tab :=
  (N 0x1fffffdfee30000000000 9 (N 0x1fffffdf6230000000000 0 (N 0x1fffffde6630000000000 0 (N 0x1fffffde2f10000000000 3 (N 0x1fffffde2110000000000 2 e e) e) (N 0x1fffffdf0f80000000000 3 (N 0x1fffffdf0180000000000 2 e e) e)) (N 0x1fffffdfe180000000000 2 (N 0x1fffffdfe110000000000 2 (N 0x1fffffdfe030000000000 6 e e) e) (N 0x1fffffdfe1f0000000000 12 e e))) (N 0x1fffffe07038000000000 10 (N 0x1fffffdfeff0000000000 18 (N 0x1fffffdfef80000000000 3 (N 0x1fffffdfef10000000000 3 e e) e) (N 0x1fffffe07000000000000 8 (N 0x1fffffe00000000000000 6 e e) e)) (N 0x1fffffe1c000000000000 7 (N 0x1fffffe0e070000000000 8 (N 0x1fffffe0e000000000000 7 e e) e) (N 0x1fffffe1c0e0000000000 8 e e))))

private def nodes67 : Tab :=
  (N 0x1fffffe3f188000000000 1 (N 0x1fffffe3f000000000000 13 (N 0x1fffffe31188000000000 1 (N 0x1fffffe31000000000000 1 (N 0x1fffffe23118000000000 1 e e) e) (N 0x1fffffe381c0000000000 10 (N 0x1fffffe38000000000000 8 e e) e)) (N 0x1fffffe3f0e0000000000 14 (N 0x1fffffe3f070000000000 14 (N 0x1fffffe3f038000000000 16 e e) e) (N 0x1fffffe3f118000000000 1 e e))) (N 0x1fffffe4f008000000000 5 (N 0x1fffffe41008000000000 4 (N 0x1fffffe3f1f8000000000 22 (N 0x1fffffe3f1c0000000000 16 e e) e) (N 0x1fffffe48040000000000 1 (N 0x1fffffe47208000000000 2 e e) e)) (N 0x1fffffe5d008000000000 5 (N 0x1fffffe4f078000000000 7 (N 0x1fffffe4f040000000000 1 e e) e) (N 0x1fffffe5d0e8000000000 6 e e))))

private def nodes68 : Tab :=
  (N 0x1fffffec3018000000000 3 (N 0x1fffffe7f278000000000 7 (N 0x1fffffe791c8000000000 6 (N 0x1fffffe79008000000000 5 (N 0x1fffffe71208000000000 1 e e) e) (N 0x1fffffe7f240000000000 1 (N 0x1fffffe7f208000000000 5 e e) e)) (N 0x1fffffeb3198000000000 0 (N 0x1fffffe7f3c8000000000 6 (N 0x1fffffe7f2e8000000000 6 e e) e) (N 0x1fffffebf598000000000 0 e e))) (N 0x1fffffedf088000000000 1 (N 0x1fffffed1088000000000 1 (N 0x1fffffecf418000000000 1 (N 0x1fffffec7618000000000 2 e e) e) (N 0x1fffffedf018000000000 4 (N 0x1fffffed80c0000000000 1 e e) e)) (N 0x1fffffee3618000000000 1 (N 0x1fffffedf0f8000000000 7 (N 0x1fffffedf0c0000000000 1 e e) e) (N 0x1fffffef3218000000000 0 e e))))

private def nodes69 : Tab :=
  (N 0x1ffffff0e804000000000 7 (N 0x1ffffff00804000000000 6 (N 0x1fffffeff6c0000000000 1 (N 0x1fffffeff618000000000 4 (N 0x1fffffefb1d8000000000 5 e e) e) (N 0x1fffffeff7d8000000000 5 (N 0x1fffffeff6f8000000000 7 e e) e)) (N 0x1ffffff07820000000000 2 (N 0x1ffffff07804000000000 8 (N 0x1ffffff04020000000000 2 e e) e) (N 0x1ffffff0783c000000000 12 e e))) (N 0x1ffffff23900000000000 1 (N 0x1ffffff1c8e4000000000 8 (N 0x1ffffff1c804000000000 7 (N 0x1ffffff0e874000000000 8 e e) e) (N 0x1ffffff23804000000000 1 (N 0x1ffffff20100000000000 1 e e) e)) (N 0x1ffffff27138000000000 1 (N 0x1ffffff27100000000000 1 (N 0x1ffffff2391c000000000 2 e e) e) (N 0x1ffffff2e100000000000 1 e e))))

private def nodes70 : Tab :=
  (N 0x1ffffff3f820000000000 3 (N 0x1ffffff389c4000000000 10 (N 0x1ffffff3198c000000000 1 (N 0x1ffffff31900000000000 0 (N 0x1ffffff31804000000000 1 e e) e) (N 0x1ffffff38900000000000 0 (N 0x1ffffff38804000000000 8 e e) e)) (N 0x1ffffff3c1e0000000000 5 (N 0x1ffffff3c100000000000 1 (N 0x1ffffff3c020000000000 3 e e) e) (N 0x1ffffff3f804000000000 13 e e))) (N 0x1ffffff3f938000000000 1 (N 0x1ffffff3f8e4000000000 14 (N 0x1ffffff3f874000000000 14 (N 0x1ffffff3f83c000000000 19 e e) e) (N 0x1ffffff3f91c000000000 2 (N 0x1ffffff3f900000000000 1 e e) e)) (N 0x1ffffff3f9c4000000000 16 (N 0x1ffffff3f98c000000000 1 (N 0x1ffffff3f970000000000 1 e e) e) (N 0x1ffffff3f9e0000000000 5 e e))))

private def nodes71 : Tab :=
  (N 0x1ffffff63a0c000000000 1 (N 0x1ffffff4f844000000000 1 (N 0x1ffffff48844000000000 1 (N 0x1ffffff47a0c000000000 2 (N 0x1ffffff4180c000000000 4 e e) e) (N 0x1ffffff4f80c000000000 5 (N 0x1ffffff4c060000000000 1 e e) e)) (N 0x1ffffff5d80c000000000 5 (N 0x1ffffff4f87c000000000 8 (N 0x1ffffff4f860000000000 1 e e) e) (N 0x1ffffff5d8ec000000000 6 e e))) (N 0x1ffffff7fa60000000000 1 (N 0x1ffffff799cc000000000 6 (N 0x1ffffff7980c000000000 5 (N 0x1ffffff71a0c000000000 1 e e) e) (N 0x1ffffff7fa0c000000000 5 e e)) (N 0x1ffffff7fbcc000000000 6 (N 0x1ffffff7faec000000000 6 (N 0x1ffffff7fa7c000000000 8 e e) e) (N 0x1ffffff80c06000000000 6 e e))))

private def nodes72 : Tab :=
  (N 0x1ffffffa2110000000000 1 (N 0x1ffffff8ec06000000000 7 (N 0x1ffffff87c22000000000 2 (N 0x1ffffff87c06000000000 8 (N 0x1ffffff86030000000000 2 e e) e) (N 0x1ffffff87c3e000000000 14 (N 0x1ffffff87c30000000000 2 e e) e)) (N 0x1ffffff9cce6000000000 8 (N 0x1ffffff9cc06000000000 7 (N 0x1ffffff8ec76000000000 8 e e) e) (N 0x1ffffffa0502000000000 1 e e))) (N 0x1ffffffae572000000000 1 (N 0x1ffffffa3d10000000000 1 (N 0x1ffffffa3d02000000000 1 (N 0x1ffffffa3c06000000000 1 e e) e) (N 0x1ffffffa753a000000000 1 (N 0x1ffffffa3d1e000000000 3 e e) e)) (N 0x1ffffffb1d02000000000 0 (N 0x1ffffffb1c06000000000 1 (N 0x1ffffffb0180000000000 1 e e) e) (N 0x1ffffffb1d80000000000 1 e e))))

private def nodes73 : Tab :=
  (N 0x1ffffffbc580000000000 0 (N 0x1ffffffb8d02000000000 0 (N 0x1ffffffb7180000000000 1 (N 0x1ffffffb399c000000000 1 (N 0x1ffffffb3980000000000 1 e e) e) (N 0x1ffffffb8c06000000000 8 (N 0x1ffffffb71b8000000000 1 e e) e)) (N 0x1ffffffbc422000000000 3 (N 0x1ffffffb8dc6000000000 10 (N 0x1ffffffb8d80000000000 0 e e) e) (N 0x1ffffffbc502000000000 1 e e))) (N 0x1ffffffbfc06000000000 13 (N 0x1ffffffbe110000000000 1 (N 0x1ffffffbe030000000000 3 (N 0x1ffffffbc5e2000000000 5 e e) e) (N 0x1ffffffbe1f0000000000 6 (N 0x1ffffffbe180000000000 1 e e) e)) (N 0x1ffffffbfc3e000000000 22 (N 0x1ffffffbfc30000000000 3 (N 0x1ffffffbfc22000000000 3 e e) e) (N 0x1ffffffbfc76000000000 14 e e))))

private def nodes74 : Tab :=
  (N 0x1ffffffbfde2000000000 5 (N 0x1ffffffbfd80000000000 1 (N 0x1ffffffbfd1e000000000 3 (N 0x1ffffffbfd10000000000 1 (N 0x1ffffffbfd02000000000 1 e e) e) (N 0x1ffffffbfd72000000000 1 (N 0x1ffffffbfd3a000000000 1 e e) e)) (N 0x1ffffffbfdb8000000000 1 (N 0x1ffffffbfd9c000000000 1 (N 0x1ffffffbfd8e000000000 2 e e) e) (N 0x1ffffffbfdc6000000000 16 e e))) (N 0x1ffffffc1c00000000000 23 (N 0x1ffffffc0000000000000 19 (N 0x1ffffffbfdfe000000000 33 (N 0x1ffffffbfdf0000000000 6 e e) e) (N 0x1ffffffc0e07000000000 31 (N 0x1ffffffc0e00000000000 25 e e) e)) (N 0x1ffffffc381c000000000 25 (N 0x1ffffffc3800000000000 22 (N 0x1ffffffc1c0e000000000 27 e e) e) (N 0x1ffffffc4600000000000 2 e e))))

private def nodes75 : Tab :=
  (N 0x1ffffffc7e38000000000 41 (N 0x1ffffffc7e07000000000 43 (N 0x1ffffffc7000000000000 23 (N 0x1ffffffc6231000000000 2 (N 0x1ffffffc6200000000000 2 e e) e) (N 0x1ffffffc7e00000000000 35 (N 0x1ffffffc7038000000000 27 e e) e)) (N 0x1ffffffc7e23000000000 2 (N 0x1ffffffc7e1c000000000 37 (N 0x1ffffffc7e0e000000000 37 e e) e) (N 0x1ffffffc7e31000000000 2 e e))) (N 0x1ffffffce000000000000 22 (N 0x1ffffffc8c46000000000 1 (N 0x1ffffffc8c00000000000 1 (N 0x1ffffffc7e3f000000000 55 e e) e) (N 0x1ffffffcc462000000000 1 (N 0x1ffffffcc400000000000 1 e e) e)) (N 0x1ffffffcee07000000000 36 (N 0x1ffffffcee00000000000 29 (N 0x1ffffffce070000000000 25 e e) e) (N 0x1ffffffcee70000000000 33 e e))))

private def nodes76 : Tab :=
  (N 0x1ffffffd8800000000000 1 (N 0x1ffffffcfc62000000000 1 (N 0x1ffffffcfc1c000000000 30 (N 0x1ffffffcfc0e000000000 34 (N 0x1ffffffcfc00000000000 29 e e) e) (N 0x1ffffffcfc46000000000 1 (N 0x1ffffffcfc38000000000 30 e e) e)) (N 0x1ffffffd1800000000000 1 (N 0x1ffffffcfc7e000000000 41 (N 0x1ffffffcfc70000000000 33 e e) e) (N 0x1ffffffd188c000000000 1 e e))) (N 0x1ffffffdcee0000000000 35 (N 0x1ffffffdc0e0000000000 27 (N 0x1ffffffdc000000000000 23 (N 0x1ffffffd88c4000000000 1 e e) e) (N 0x1ffffffdce07000000000 37 (N 0x1ffffffdce00000000000 30 e e) e)) (N 0x1ffffffddc0e000000000 33 (N 0x1ffffffddc00000000000 28 (N 0x1ffffffdcee7000000000 43 e e) e) (N 0x1ffffffddce0000000000 33 e e))))

private def nodes77 : Tab :=
  (N 0x1ffffffe0703000000000 1 (N 0x1ffffffdf8c4000000000 1 (N 0x1ffffffdf838000000000 30 (N 0x1ffffffdf81c000000000 33 (N 0x1ffffffdf800000000000 29 e e) e) (N 0x1ffffffdf88c000000000 1 (N 0x1ffffffdf870000000000 30 e e) e)) (N 0x1ffffffe0100800000000 19 (N 0x1ffffffdf8fc000000000 41 (N 0x1ffffffdf8e0000000000 34 e e) e) (N 0x1ffffffe0600000000000 1 e e))) (N 0x1ffffffe2311000000000 1 (N 0x1ffffffe1d00800000000 23 (N 0x1ffffffe0f07800000000 31 (N 0x1ffffffe0f00800000000 25 e e) e) (N 0x1ffffffe2200000000000 1 (N 0x1ffffffe1d0e800000000 27 e e) e)) (N 0x1ffffffe3900800000000 22 (N 0x1ffffffe3118000000000 2 (N 0x1ffffffe3000000000000 2 e e) e) (N 0x1ffffffe391c800000000 25 e e))))

private def nodes78 : Tab :=
  (N 0x1ffffffe6331800000000 2 (N 0x1ffffffe3f18000000000 3 (N 0x1ffffffe3e1c000000000 6 (N 0x1ffffffe3e0e000000000 6 (N 0x1ffffffe3e07000000000 6 e e) e) (N 0x1ffffffe3f11000000000 1 (N 0x1ffffffe3f03000000000 1 e e) e)) (N 0x1ffffffe4723800000000 2 (N 0x1ffffffe4700800000000 2 (N 0x1ffffffe3f1f000000000 6 e e) e) (N 0x1ffffffe6300800000000 2 e e))) (N 0x1ffffffe7f00800000000 35 (N 0x1ffffffe7600000000000 1 (N 0x1ffffffe7138800000000 27 (N 0x1ffffffe7100800000000 23 e e) e) (N 0x1ffffffe773b000000000 1 (N 0x1ffffffe7638000000000 1 e e) e)) (N 0x1ffffffe7f1c800000000 37 (N 0x1ffffffe7f0e800000000 37 (N 0x1ffffffe7f07800000000 43 e e) e) (N 0x1ffffffe7f23800000000 2 e e))))

private def nodes79 : Tab :=
  (N 0x1ffffffee773000000000 1 (N 0x1ffffffec562800000000 1 (N 0x1ffffffe8d00800000000 1 (N 0x1ffffffe7f3f800000000 55 (N 0x1ffffffe7f38800000000 41 e e) e) (N 0x1ffffffec500800000000 1 (N 0x1ffffffe8d46800000000 1 e e) e)) (N 0x1ffffffee600000000000 1 (N 0x1ffffffee170800000000 25 (N 0x1ffffffee100800000000 22 e e) e) (N 0x1ffffffee670000000000 1 e e))) (N 0x1ffffffefd00800000000 29 (N 0x1ffffffeef70800000000 33 (N 0x1ffffffeef07800000000 36 (N 0x1ffffffeef00800000000 29 e e) e) (N 0x1ffffffeef77800000000 41 e e)) (N 0x1ffffffefd38800000000 30 (N 0x1ffffffefd1c800000000 30 (N 0x1ffffffefd0e800000000 34 e e) e) (N 0x1ffffffefd46800000000 1 e e))))

private def nodes80 : Tab :=
  (N (2^81-0xee78000000000) 2 (N (2^81-0xf97fc00000000) 1 (N (2^81-0xfe7f400000000) 19 (N 0x1ffffffefd7e800000000 41 (N 0x1ffffffefd70800000000 33 e e) e) (N (2^81-0xfc7f000000000) 1 (N (2^81-0xfe00000000000) 1 e e) e)) (N (2^81-0xf078400000000) 31 (N (2^81-0xf07f400000000) 25 (N (2^81-0xf87cc00000000) 1 e e) e) (N (2^81-0xf000000000000) 2 e e))) (N (2^81-0xe1f9000000000) 5 (N (2^81-0xe27f400000000) 23 (N (2^81-0xe673800000000) 1 (N (2^81-0xe6ff800000000) 1 e e) e) (N (2^81-0xe200000000000) 4 (N (2^81-0xe271400000000) 27 e e) e)) (N (2^81-0xe07f000000000) 1 (N (2^81-0xe0fd000000000) 0 (N (2^81-0xe1f2000000000) 5 e e) e) (N (2^81-0xe078000000000) 3 e e))))

private def nodes81 : Tab :=
  (N (2^81-0xc178c00000000) 6 (N (2^81-0xc663400000000) 25 (N (2^81-0xcf7fc00000000) 2 (N (2^81-0xdc6ec00000000) 1 (N (2^81-0xdd7fc00000000) 1 e e) e) (N (2^81-0xc67f400000000) 22 (N (2^81-0xce67c00000000) 2 e e) e)) (N (2^81-0xc463000000000) 1 (N (2^81-0xc5e4000000000) 1 (N (2^81-0xc600000000000) 1 e e) e) (N (2^81-0xc17fc00000000) 5 e e))) (N (2^81-0xc060c00000000) 6 (N (2^81-0xc07cc00000000) 1 (N (2^81-0xc163c00000000) 6 (N (2^81-0xc171c00000000) 6 e e) e) (N (2^81-0xc067c00000000) 3 (N (2^81-0xc06ec00000000) 1 e e) e)) (N (2^81-0x9c7f400000000) 2 (N (2^81-0xb85c400000000) 2 (N (2^81-0xb87f400000000) 2 e e) e) (N (2^81-0x9c4e400000000) 2 e e))))

private def nodes82 : Tab :=
  (N (2^81-0x805c400000000) 2 (N (2^81-0x8844c00000000) 1 (N (2^81-0x8dc8000000000) 1 (N (2^81-0x8e00000000000) 1 (N (2^81-0x8e47400000000) 27 e e) e) (N (2^81-0x8947c00000000) 1 (N (2^81-0x8c47000000000) 1 e e) e)) (N (2^81-0x8071400000000) 37 (N (2^81-0x8078400000000) 43 (N (2^81-0x807f400000000) 35 e e) e) (N (2^81-0x8063400000000) 37 e e))) (N (2^81-0x7e3f200000000) 50 (N (2^81-0x8040400000000) 55 (N (2^81-0x8047400000000) 41 (N (2^81-0x804e400000000) 2 e e) e) (N (2^81-0x7e40000000000) 31 (N (2^81-0x8000000000000) 25 e e) e)) (N (2^81-0x793fa00000000) 1 (N (2^81-0x7c3ee00000000) 1 (N (2^81-0x7dbfe00000000) 1 e e) e) (N (2^81-0x783ca00000000) 1 e e))))

private def nodes83 : Tab :=
  (N (2^81-0x7038200000000) 82 (N (2^81-0x70fd000000000) 0 (N (2^81-0x7239400000000) 1 (N (2^81-0x727f400000000) 1 (N (2^81-0x763b800000000) 1 e e) e) (N (2^81-0x71f9000000000) 41 (N (2^81-0x7200000000000) 33 e e) e)) (N (2^81-0x703f200000000) 66 (N (2^81-0x7040000000000) 41 (N (2^81-0x707f000000000) 0 e e) e) (N (2^81-0x7039000000000) 51 e e))) (N (2^81-0x63f2000000000) 35 (N (2^81-0x66bf600000000) 1 (N (2^81-0x6e37e00000000) 2 (N (2^81-0x6fbfe00000000) 2 e e) e) (N (2^81-0x6400000000000) 30 (N (2^81-0x6633600000000) 1 e e) e)) (N (2^81-0x6232000000000) 43 (N (2^81-0x623f200000000) 60 (N (2^81-0x6240000000000) 37 e e) e) (N (2^81-0x6231200000000) 70 e e))))

private def nodes84 : Tab :=
  (N (2^81-0x4800000000000) 29 (N (2^81-0x6030e00000000) 5 (N (2^81-0x60bce00000000) 0 (N (2^81-0x61b1e00000000) 5 (N (2^81-0x61b8e00000000) 5 e e) e) (N (2^81-0x6037e00000000) 3 (N (2^81-0x603ee00000000) 1 e e) e)) (N (2^81-0x4f3fa00000000) 2 (N (2^81-0x5c2ea00000000) 1 (N (2^81-0x5d3fa00000000) 1 e e) e) (N (2^81-0x4e27a00000000) 2 e e))) (N (2^81-0x45a3e00000000) 1 (N (2^81-0x463f200000000) 58 (N (2^81-0x4640000000000) 36 (N (2^81-0x47e4000000000) 33 e e) e) (N (2^81-0x4623200000000) 66 (N (2^81-0x4624000000000) 41 e e) e)) (N (2^81-0x4138a00000000) 6 (N (2^81-0x413fa00000000) 5 (N (2^81-0x4422e00000000) 1 e e) e) (N (2^81-0x4131a00000000) 6 e e))))

private def nodes85 : Tab :=
  (N (2^81-0x3c1ed00000000) 1 (N (2^81-0x3eff800000000) 23 (N (2^81-0x4027a00000000) 3 (N (2^81-0x402ea00000000) 1 (N (2^81-0x403ca00000000) 1 e e) e) (N (2^81-0x3fdff00000000) 25 (N (2^81-0x4020a00000000) 6 e e) e)) (N (2^81-0x3e1f100000000) 77 (N (2^81-0x3e1f800000000) 27 (N (2^81-0x3e1ff00000000) 31 e e) e) (N (2^81-0x3d9fd00000000) 1 e e))) (N (2^81-0x391f900000000) 6 (N (2^81-0x3a00000000000) 4 (N (2^81-0x3a1d400000000) 1 (N (2^81-0x3a7f400000000) 1 e e) e) (N (2^81-0x3920000000000) 5 (N (2^81-0x39dd000000000) 3 e e) e)) (N (2^81-989560464998400) 5 (N (2^81-993889792032768) 0 (N (2^81-0x38fd000000000) 1 e e) e) (N (2^81-989500335456256) 7 e e))))

private def nodes86 : Tab :=
  (N (2^81-859607639523328) 0 (N (2^81-881340174041088) 1 (N (2^81-965332554481664) 1 (N (2^81-987095153770496) 7 (N (2^81-987125218541568) 6 e e) e) (N (2^81-886150537412608) 1 (N (2^81-951863537041408) 1 e e) e)) (N (2^81-861982756438016) 30 (N (2^81-876924947660800) 41 (N (2^81-877405983997952) 33 e e) e) (N (2^81-861501720100864) 37 e e))) (N (2^81-846108557312000) 43 (N (2^81-846589593649152) 35 (N (2^81-846619658420224) 41 (N (2^81-850948985454592) 0 e e) e) (N (2^81-846138622083072) 51 (N (2^81-846559528878080) 101 e e) e)) (N (2^81-810876940582912) 2 (N (2^81-837814975463424) 2 (N (2^81-846078492540928) 125 e e) e) (N (2^81-679450941325312) 1 e e))))

private def nodes87 : Tab :=
  (N (2^81-591524370841600) 4 (N (2^81-600298989027328) 33 (N (2^81-615692151816192) 28 (N (2^81-630153306701824) 35 (N (2^81-631115379376128) 30 e e) e) (N (2^81-600329053798400) 37 (N (2^81-614730079141888) 33 e e) e)) (N (2^81-599336916353024) 39 (N (2^81-599366981124096) 43 (N (2^81-600268924256256) 93 e e) e) (N (2^81-599306851581952) 109 e e))) (N (2^81-564586335961088) 3 (N (2^81-573726026366976) 0 (N (2^81-590562298167296) 5 (N (2^81-591043334504448) 5 e e) e) (N (2^81-565067372298240) 1 e e)) (N (2^81-544221748527104) 23 (N (2^81-559644976087040) 25 (N (2^81-564105299623936) 5 e e) e) (N (2^81-536510134747136) 22 e e))))

private def nodes88 : Tab :=
  (N (2^81-501308582789120) 1 (N (2^81-520068999938048) 6 (N (2^81-528798520967168) 102 (N (2^81-528813553352704) 25 (N (2^81-528828585738240) 27 e e) e) (N (2^81-524398326972416) 3 (N (2^81-527765581332480) 5 e e) e)) (N (2^81-512342353772544) 7 (N (2^81-512372418543616) 6 (N (2^81-520053967552512) 7 e e) e) (N (2^81-509005164183552) 1 e e))) (N (2^81-493551871852544) 8 (N (2^81-493612001394688) 6 (N (2^81-496919126212608) 8 (N (2^81-496979255754752) 6 e e) e) (N (2^81-493581936623616) 7 (N (2^81-493596969009152) 7 e e) e)) (N (2^81-456295178043392) 4 (N (2^81-458305222737920) 1 (N (2^81-465039731458048) 1 e e) e) (N (2^81-453889996357632) 3 e e))))

private def nodes89 : Tab :=
  (N (2^81-387811924508672) 1 (N (2^81-423103670779904) 5 (N (2^81-429838179500032) 0 (N (2^81-438496833568768) 1 (N (2^81-440871950483456) 7 e e) e) (N (2^81-425448722923520) 7 (N (2^81-425508852465664) 5 e e) e)) (N (2^81-423043541237760) 7 (N (2^81-423073606008832) 7 (N (2^81-423088638394368) 1 e e) e) (N (2^81-401280941948928) 1 e e))) (N (2^81-297450107568128) 37 (N (2^81-313354371465216) 33 (N (2^81-317288561508352) 1 (N (2^81-322098924879872) 1 e e) e) (N (2^81-297931143905280) 30 (N (2^81-312873335128064) 41 e e) e)) (N (2^81-289738493788160) 36 (N (2^81-290219530125312) 29 (N (2^81-295556026990592) 0 e e) e) (N (2^81-286897372921856) 0 e e))))

private def nodes90 : Tab :=
  (N (2^81-0xf90000000000) 37 (N (2^81-282041912393728) 41 (N (2^81-282507916345344) 134 (N (2^81-282522948730880) 33 (N (2^81-282537981116416) 35 e e) e) (N (2^81-282056944779264) 43 (N (2^81-282087009550336) 51 e e) e)) (N (2^81-0xfc8000000000) 41 (N (2^81-281474976710656) 35 (N (2^81-282026880008192) 166 e e) e) (N (2^81-0xfc7e40000000) 66 e e))) (N (2^81-0xe78000000000) 2 (N (2^81-0xf1f900000000) 39 (N (2^81-0xf20000000000) 37 (N (2^81-0xf8fc80000000) 39 e e) e) (N (2^81-0xee7740000000) 23 (N (2^81-0xee8000000000) 2 e e) e)) (N (2^81-0xe3f200000000) 66 (N (2^81-0xe40000000000) 43 (N (2^81-0xe773c0000000) 22 e e) e) (N (2^81-0xe08000000000) 55 e e))))

private def nodes91 : Tab :=
  (N (2^81-0xd178c0000000) 7 (N (2^81-0xe07040000000) 184 (N (2^81-0xe07740000000) 27 (N (2^81-0xe07900000000) 57 (N (2^81-0xe07c80000000) 57 e e) e) (N (2^81-0xe07200000000) 82 (N (2^81-0xe073c0000000) 25 e e) e)) (N (2^81-0xd87e00000000) 1 (N (2^81-0xdc6fc0000000) 3 (N (2^81-0xdf7fc0000000) 5 e e) e) (N (2^81-0xd87c40000000) 8 e e))) (N (2^81-0xc06fc0000000) 6 (N (2^81-0xc37fc0000000) 6 (N (2^81-0xc76fc0000000) 1 (N (2^81-0xce6fc0000000) 1 e e) e) (N (2^81-0xc371c0000000) 8 e e)) (N (2^81-0xc068c0000000) 7 (N (2^81-0xc06c40000000) 8 (N (2^81-0xc06e00000000) 1 e e) e) (N (2^81-0xc061c0000000) 8 e e))))

private def nodes92 : Tab :=
  (N (2^81-0x804a00000000) 1 (N (2^81-0x8e4f40000000) 1 (N (2^81-0x9c4f40000000) 3 (N (2^81-0x9e7f40000000) 4 (N (2^81-0xa05340000000) 1 e e) e) (N (2^81-0x907840000000) 8 (N (2^81-0x907a00000000) 1 e e) e)) (N (2^81-0x827140000000) 7 (N (2^81-0x827f40000000) 5 (N (2^81-0x866f40000000) 0 e e) e) (N (2^81-0x804f40000000) 5 e e))) (N (2^81-0x7c3f00000000) 33 (N (2^81-0x7fbfe0000000) 35 (N (2^81-0x804140000000) 7 (N (2^81-0x804840000000) 8 e e) e) (N (2^81-0x7c3fe0000000) 41 (N (2^81-0x7dff00000000) 29 e e) e)) (N (2^81-0x71b8e0000000) 39 (N (2^81-0x78bc60000000) 39 (N (2^81-0x7c3e20000000) 99 e e) e) (N (2^81-0x6ff800000000) 29 e e))))

private def nodes93 : Tab :=
  (N (2^81-0x63b800000000) 1 (N (2^81-0x68f480000000) 31 (N (2^81-0x6c7800000000) 30 (N (2^81-0x6e3720000000) 56 (N (2^81-0x6e3800000000) 33 e e) e) (N (2^81-0x68f800000000) 30 (N (2^81-0x6c7640000000) 31 e e) e)) (N (2^81-0x6733a0000000) 22 (N (2^81-0x673800000000) 1 (N (2^81-0x673fe0000000) 2 e e) e) (N (2^81-0x63bfe0000000) 43 e e))) (N (2^81-0x603f00000000) 41 (N (2^81-0x61f800000000) 34 (N (2^81-0x61ff00000000) 36 (N (2^81-0x63b1e0000000) 66 e e) e) (N (2^81-0x603fe0000000) 55 (N (2^81-0x61f100000000) 92 e e) e)) (N (2^81-0x6038e0000000) 57 (N (2^81-0x603c60000000) 57 (N (2^81-0x603e20000000) 127 e e) e) (N (2^81-0x603800000000) 41 e e))))

private def nodes94 : Tab :=
  (N (2^81-89303644372992) 7 (N (2^81-0x603020000000) 291 (N (2^81-0x6033a0000000) 25 (N (2^81-0x603480000000) 42 (N (2^81-0x603640000000) 42 e e) e) (N (2^81-0x603100000000) 107 (N (2^81-0x6031e0000000) 82 e e) e)) (N (2^81-97019016249344) 1 (N (2^81-0x5c2fa0000000) 3 (N (2^81-0x5f3fa0000000) 5 e e) e) (N (2^81-97015258152960) 9 e e))) (N (2^81-70562017705984) 1 (N (2^81-73940546355200) 6 (N (2^81-78269873389568) 1 (N (2^81-85966454784000) 1 e e) e) (N (2^81-70573291995136) 6 (N (2^81-73880416813056) 8 e e) e)) (N (2^81-70513162452992) 8 (N (2^81-70543227224064) 7 (N (2^81-70558259609600) 9 e e) e) (N (2^81-69955622010880) 35 e e))))

private def nodes95 : Tab :=
  (N (2^81-50680345657344) 33 (N (2^81-62244008230912) 39 (N (2^81-66103573217280) 33 (N (2^81-66107331313664) 41 (N (2^81-67063766843392) 30 e e) e) (N (2^81-66099815120896) 134 (N (2^81-66101694169088) 35 e e) e)) (N (2^81-51640539283456) 28 (N (2^81-52604491005952) 29 (N (2^81-54532394450944) 39 e e) e) (N (2^81-50714168524800) 2 e e))) (N (2^81-43928925503488) 29 (N (2^81-48748684115968) 31 (N (2^81-50676587560960) 89 (N (2^81-50678466609152) 33 e e) e) (N (2^81-44892877225984) 31 e e)) (N (2^81-42966852829184) 34 (N (2^81-42983764262912) 1 (N (2^81-43017587130368) 2 e e) e) (N (2^81-42964973780992) 56 e e))))

private def nodes96 : Tab :=
  (N (2^81-37181263446016) 92 (N (2^81-39118562131968) 1 (N (2^81-40073118613504) 31 (N (2^81-40080634806272) 30 (N (2^81-42001022058496) 31 e e) e) (N (2^81-39135473565696) 1 (N (2^81-39169296433152) 43 e e) e)) (N (2^81-37211328217088) 34 (N (2^81-37241392988160) 36 (N (2^81-39109166891008) 66 e e) e) (N (2^81-37194416783360) 1 e e))) (N (2^81-35317247639552) 41 (N (2^81-36232344109056) 33 (N (2^81-36247376494592) 33 (N (2^81-36277441265664) 37 e e) e) (N (2^81-35321005735936) 55 (N (2^81-36217311723520) 126 e e) e)) (N (2^81-35305973350400) 57 (N (2^81-35313489543168) 170 (N (2^81-35315368591360) 43 e e) e) (N (2^81-35290940964864) 57 e e))))

private def nodes97 : Tab :=
  (N (2^81-35255239049216) 150 (N (2^81-35268392386560) 66 (N (2^81-35279666675712) 42 (N (2^81-35283424772096) 107 (N (2^81-35285303820288) 39 e e) e) (N (2^81-35270271434752) 41 (N (2^81-35272150482944) 42 e e) e)) (N (2^81-35260876193792) 82 (N (2^81-35262755241984) 42 (N (2^81-35266513338368) 42 e e) e) (N (2^81-35257118097408) 107 e e))) (N (2^81-34220420366336) 67 (N (2^81-34703335751680) 70 (N (2^81-35184372088832) 57 (N (2^81-35253360001024) 441 e e) e) (N (2^81-34222299414528) 62 (N (2^81-34702396227584) 105 e e) e)) (N (2^81-32779190403072) 3 (N (2^81-33256468643840) 65 (N (2^81-33260226740224) 61 e e) e) (N (2^81-32774492782592) 29 e e))))

private def nodes98 : Tab :=
  (N (2^81-30846589337600) 263 (N (2^81-30853166006272) 91 (N (2^81-31328565198848) 99 (N (2^81-31336081391616) 66 (N (2^81-31810541060096) 30 e e) e) (N (2^81-30854105530368) 129 (N (2^81-30855045054464) 88 e e) e)) (N (2^81-30848468385792) 35 (N (2^81-30850347433984) 33 (N (2^81-30851286958080) 91 e e) e) (N (2^81-30847528861696) 129 e e))) (N (2^81-26525718020096) 69 (N (2^81-27006754357248) 75 (N (2^81-27472758308864) 65 (N (2^81-27487790694400) 61 e e) e) (N (2^81-26990782447616) 119 (N (2^81-26991721971712) 80 e e) e)) (N (2^81-19791209299968) 62 (N (2^81-26508806586368) 83 (N (2^81-26510685634560) 74 e e) e) (N (2^81-19761144528896) 67 e e))))

private def nodes99 : Tab :=
  (N (2^81-0xfc7e8000000) 29 (N (2^81-17867063951360) 69 (N (2^81-18829136625664) 68 (N (2^81-19279168667648) 121 (N (2^81-19280108191744) 82 e e) e) (N (2^81-18797192806400) 81 (N (2^81-18799071854592) 74 e e) e)) (N (2^81-0xff7fc000000) 57 (N (2^81-17833241083904) 83 (N (2^81-17836999180288) 75 e e) e) (N (2^81-0xfd000000000) 1 e e))) (N (2^81-0xe8000000000) 3 (N (2^81-0xf178c000000) 67 (N (2^81-0xf87c4000000) 105 (N (2^81-0xf87fc000000) 70 e e) e) (N (2^81-0xee778000000) 28 (N (2^81-0xef000000000) 1 e e) e)) (N (2^81-0xe1000000000) 6 (N (2^81-0xe371c000000) 65 (N (2^81-0xe7740000000) 30 e e) e) (N (2^81-0xe0fc8000000) 8 e e))))

private def nodes100 : Tab :=
  (N (2^81-0xc763c000000) 99 (N (2^81-0xdc7fc000000) 3 (N (2^81-0xe0778000000) 33 (N (2^81-0xe07e8000000) 33 (N (2^81-0xe0f20000000) 7 e e) e) (N (2^81-0xe0708000000) 126 (N (2^81-0xe0740000000) 37 e e) e)) (N (2^81-0xce674000000) 30 (N (2^81-0xce7fc000000) 3 (N (2^81-0xdc6e4000000) 29 e e) e) (N (2^81-0xc77fc000000) 66 e e))) (N (2^81-0xc078c000000) 91 (N (2^81-0xc4628000000) 31 (N (2^81-0xc4e40000000) 1 (N (2^81-0xc5000000000) 1 e e) e) (N (2^81-0xc07c4000000) 129 (N (2^81-0xc07fc000000) 88 e e) e)) (N (2^81-0xc0674000000) 35 (N (2^81-0xc06e4000000) 33 (N (2^81-0xc071c000000) 91 e e) e) (N (2^81-0xc063c000000) 129 e e))))

private def nodes101 : Tab :=
  (N (2^81-8572721168384) 1 (N (2^81-9364169555968) 119 (N (2^81-9674413834240) 1 (N (2^81-9689446219776) 1 (N (2^81-9846145417216) 65 e e) e) (N (2^81-9365109080064) 80 (N (2^81-9639651442688) 31 e e) e)) (N (2^81-8727373545472) 1 (N (2^81-8744452751360) 57 (N (2^81-8882193694720) 83 e e) e) (N (2^81-8675699720192) 29 e e))) (N (2^81-7780501028864) 67 (N (2^81-8262476890112) 105 (N (2^81-8263416414208) 70 (N (2^81-8537958776832) 29 e e) e) (N (2^81-8193723858944) 29 (N (2^81-8246337208320) 3 e e) e)) (N (2^81-7763421822976) 6 (N (2^81-7764361347072) 7 (N (2^81-7765300871168) 5 e e) e) (N (2^81-7730538479616) 1 e e))))

private def nodes102 : Tab :=
  (N (2^81-6648575819776) 6 (N (2^81-7092031193088) 30 (N (2^81-7610648494080) 1 (N (2^81-7711747997696) 92 (N (2^81-7712687521792) 36 e e) e) (N (2^81-7129612156928) 3 (N (2^81-7574007054336) 28 e e) e)) (N (2^81-6799470100480) 1 (N (2^81-6803228196864) 1 (N (2^81-6816549306368) 65 e e) e) (N (2^81-6747796275200) 31 e e))) (N (2^81-6610994855936) 37 (N (2^81-6644817723392) 7 (N (2^81-6646696771584) 7 (N (2^81-6647636295680) 8 e e) e) (N (2^81-6611934380032) 33 (N (2^81-6613813428224) 33 e e) e)) (N (2^81-6334573445120) 29 (N (2^81-6339271065600) 3 (N (2^81-6610055331840) 126 e e) e) (N (2^81-5377198391296) 3 e e))))

private def nodes103 : Tab :=
  (N (2^81-4411367620608) 91 (N (2^81-4716914278400) 1 (N (2^81-4879082848256) 1 (N (2^81-4888645861376) 99 (N (2^81-4896162054144) 66 e e) e) (N (2^81-4819892830208) 31 (N (2^81-4871566655488) 1 e e) e)) (N (2^81-4414186192896) 129 (N (2^81-4415125716992) 88 (N (2^81-4682151886848) 31 e e) e) (N (2^81-4413246668800) 91 e e))) (N (2^81-4398046511104) 70 (N (2^81-4407609524224) 129 (N (2^81-4408549048320) 35 (N (2^81-4410428096512) 33 e e) e) (N (2^81-4406670000128) 263 e e)) (N (2^81-4320720322560) 1 (N (2^81-4337799528448) 162 (N (2^81-4337916968960) 105 e e) e) (N (2^81-4269046497280) 29 e e))))

private def nodes104 : Tab :=
  (N (2^81-3787070636032) 29 (N (2^81-3856880631808) 129 (N (2^81-3916070649856) 129 (N (2^81-3917010173952) 86 (N (2^81-4131305553920) 29 e e) e) (N (2^81-3865336348672) 1 (N (2^81-3882247782400) 1 e e) e)) (N (2^81-3855823667200) 300 (N (2^81-3855941107712) 195 (N (2^81-3856763191296) 199 e e) e) (N (2^81-3839683985408) 3 e e))) (N (2^81-3358647648256) 5 (N (2^81-3375844294656) 113 (N (2^81-3434094788608) 82 (N (2^81-3435973836800) 76 e e) e) (N (2^81-3373847805952) 188 (N (2^81-3373965246464) 121 e e) e)) (N (2^81-3323885256704) 1 (N (2^81-3356768600064) 6 (N (2^81-3357708124160) 7 e e) e) (N (2^81-3306973822976) 34 e e))))

private def nodes105 : Tab :=
  (N (2^81-2392816877568) 1 (N (2^81-2473901162496) 75 (N (2^81-3167353831424) 28 (N (2^81-3203995271168) 1 (N (2^81-3305094774784) 92 e e) e) (N (2^81-2685377970176) 30 (N (2^81-2722958934016) 3 e e) e)) (N (2^81-2410013523968) 119 (N (2^81-2413771620352) 112 (N (2^81-2470143066112) 80 e e) e) (N (2^81-2409896083456) 184 e e))) (N (2^81-2207160205312) 33 (N (2^81-2240983072768) 8 (N (2^81-2241922596864) 6 (N (2^81-2341143052288) 31 e e) e) (N (2^81-2238164500480) 7 (N (2^81-2240043548672) 7 e e) e)) (N (2^81-2203402108928) 126 (N (2^81-2204341633024) 37 (N (2^81-2205281157120) 33 e e) e) (N (2^81-2194719899648) 70 e e))))

private def nodes106 : Tab :=
  (N (2^81-1932735283200) 7 (N (2^81-1988167204864) 36 (N (2^81-2117393711104) 1 (N (2^81-2134472916992) 229 (N (2^81-2134531637248) 67 e e) e) (N (2^81-1992864825344) 5 (N (2^81-2065719885824) 29 e e) e)) (N (2^81-1958102433792) 34 (N (2^81-1962741334016) 7 (N (2^81-1962800054272) 6 e e) e) (N (2^81-1941191000064) 1 e e))) (N (2^81-1712744038400) 129 (N (2^81-1927978942464) 121 (N (2^81-1928037662720) 92 (N (2^81-1932617842688) 10 e e) e) (N (2^81-1713683562496) 86 (N (2^81-1927920222208) 121 e e) e)) (N (2^81-1653554020352) 129 (N (2^81-1662009737216) 1 (N (2^81-1678921170944) 1 e e) e) (N (2^81-1653495300096) 82 e e))))

private def nodes107 : Tab :=
  (N (2^81-1154381512704) 7 (N (2^81-1230768177152) 82 (N (2^81-1652497055744) 421 (N (2^81-1652555776000) 121 (N (2^81-1652614496256) 195 e e) e) (N (2^81-1583744024576) 29 (N (2^81-1636357373952) 3 e e) e)) (N (2^81-1170521194496) 269 (N (2^81-1170579914752) 81 (N (2^81-1170638635008) 121 e e) e) (N (2^81-1155321036800) 5 e e))) (N (2^81-1101768163328) 92 (N (2^81-1103647211520) 34 (N (2^81-1120558645248) 1 (N (2^81-1153441988608) 6 e e) e) (N (2^81-1102707687424) 36 e e)) (N (2^81-0xf07a000000) 65 (N (2^81-0xf07f400000) 105 (N (2^81-0xfe7f400000) 70 e e) e) (N (2^81-0xf078400000) 294 e e))))

private def nodes108 : Tab :=
  (N (2^81-964056580096) 155 (N (2^81-994150711296) 33 (N (2^81-0xec7e400000) 8 (N (2^81-0xec80000000) 7 (N (2^81-0xee78000000) 37 e e) e) (N (2^81-0xe8fc800000) 8 (N (2^81-0xe900000000) 7 e e) e)) (N (2^81-970545168384) 11 (N (2^81-970662608896) 8 (N (2^81-979118325760) 33 e e) e) (N (2^81-964085940224) 126 e e))) (N (2^81-861078028288) 8 (N (2^81-891201519616) 5 (N (2^81-963968499712) 156 (N (2^81-964027219968) 154 e e) e) (N (2^81-861107388416) 1 (N (2^81-886503899136) 36 e e) e)) (N (2^81-831071977472) 7 (N (2^81-839527694336) 1 (N (2^81-856439128064) 34 e e) e) (N (2^81-830954536960) 10 e e))))

private def nodes109 : Tab :=
  (N (2^81-550951190528) 195 (N (2^81-577257865216) 1 (N (2^81-826256916480) 121 (N (2^81-826315636736) 152 (N (2^81-826344996864) 31 e e) e) (N (2^81-611080732672) 129 (N (2^81-612020256768) 86 e e) e)) (N (2^81-551802634240) 80 (N (2^81-551890714624) 129 (N (2^81-560346431488) 1 e e) e) (N (2^81-551773274112) 361 e e))) (N (2^81-534723428352) 91 (N (2^81-549755813888) 88 (N (2^81-550833750016) 540 (N (2^81-550863110144) 119 e e) e) (N (2^81-542224941056) 199 (N (2^81-542239621120) 129 e e) e)) (N (2^81-519632322560) 94 (N (2^81-519691042816) 91 (N (2^81-534694068224) 94 e e) e) (N (2^81-512174850048) 35 e e))))

private def nodes110 : Tab :=
  (N (2^81-464913432576) 1 (N (2^81-482051358720) 293 (N (2^81-482110078976) 263 (N (2^81-489508831232) 195 (N (2^81-489626271744) 129 e e) e) (N (2^81-482080718848) 292 (N (2^81-482095398912) 368 e e) e)) (N (2^81-479960498176) 6 (N (2^81-481977958400) 656 (N (2^81-481992638464) 362 e e) e) (N (2^81-473383829504) 37 e e))) (N (2^81-419713515520) 11 (N (2^81-443319058432) 33 (N (2^81-449837006848) 8 (N (2^81-464898752512) 9 e e) e) (N (2^81-419830956032) 8 (N (2^81-428286672896) 33 e e) e)) (N (2^81-413224927232) 186 (N (2^81-413239607296) 31 (N (2^81-413254287360) 126 e e) e) (N (2^81-413195567104) 154 e e))))

private def nodes111 : Tab :=
  (N (2^81-275483983872) 183 (N (2^81-288696041472) 1 (N (2^81-310261055488) 1 (N (2^81-335672246272) 36 (N (2^81-340369866752) 5 e e) e) (N (2^81-305607475200) 34 (N (2^81-310246375424) 9 e e) e)) (N (2^81-275542704128) 92 (N (2^81-280122884096) 10 (N (2^81-280240324608) 7 e e) e) (N (2^81-275498663936) 31 e e))) (N (2^81-266809114624) 279 (N (2^81-266823794688) 129 (N (2^81-274339987456) 88 (N (2^81-275425263616) 121 e e) e) (N (2^81-266816454656) 80 e e)) (N (2^81-236759023616) 35 (N (2^81-244216496128) 94 (N (2^81-259278241792) 94 e e) e) (N (2^81-221726638080) 33 e e))))

private def nodes112 : Tab :=
  (N (2^81-204544671744) 6 (N (2^81-206635532288) 293 (N (2^81-206686912512) 119 (N (2^81-206694252544) 263 (N (2^81-214093004800) 195 e e) e) (N (2^81-206664892416) 292 (N (2^81-206679572480) 487 e e) e)) (N (2^81-206569472000) 267 (N (2^81-206576812032) 362 (N (2^81-206628192256) 83 e e) e) (N (2^81-206562131968) 923 e e))) (N (2^81-152870846464) 33 (N (2^81-189482926080) 10 (N (2^81-189490266112) 1 (N (2^81-197968003072) 37 e e) e) (N (2^81-167903232000) 33 (N (2^81-174421180416) 8 e e) e)) (N (2^81-137838460928) 126 (N (2^81-144297689088) 11 (N (2^81-144415129600) 8 e e) e) (N (2^81-137816440832) 31 e e))))

private def nodes113 : Tab :=
  (N (2^81-76502532096) 129 (N (2^81-129101201408) 361 (N (2^81-136632074240) 88 (N (2^81-137721020416) 156 (N (2^81-137779740672) 154 e e) e) (N (2^81-129104871424) 82 (N (2^81-129115881472) 129 e e) e)) (N (2^81-99051110400) 35 (N (2^81-106508582912) 94 (N (2^81-121570328576) 94 e e) e) (N (2^81-84018724864) 33 e e))) (N (2^81-68927619072) 293 (N (2^81-68975329280) 121 (N (2^81-68986339328) 263 (N (2^81-76385091584) 195 e e) e) (N (2^81-68956979200) 292 (N (2^81-68971659264) 608 e e) e)) (N (2^81-68857888768) 352 (N (2^81-68868898816) 362 (N (2^81-68887248896) 83 e e) e) (N (2^81-68854218752) 1275 e e))))

private def nodes114 : Tab :=
  (N (2^81-60263759872) 342 (N (2^81-64954040320) 131 (N (2^81-66840428544) 127 (N (2^81-67778117632) 264 (N (2^81-67779952640) 176 e e) e) (N (2^81-64961380352) 126 (N (2^81-66836758528) 133 e e) e)) (N (2^81-61203283968) 172 (N (2^81-62142808064) 43 (N (2^81-64021856256) 41 e e) e) (N (2^81-61188603904) 258 e e))) (N (2^81-53687091200) 126 (N (2^81-60256419840) 378 (N (2^81-60260089856) 379 (N (2^81-60261924864) 471 e e) e) (N (2^81-60247244800) 832 (N (2^81-60249079808) 471 e e) e)) (N (2^81-52718206976) 190 (N (2^81-52747567104) 183 (N (2^81-53657731072) 131 e e) e) (N (2^81-52716371968) 284 e e))))

private def nodes115 : Tab :=
  (N (2^81-34896609280) 135 (N (2^81-37656461312) 192 (N (2^81-38654705664) 127 (N (2^81-51775012864) 151 (N (2^81-51778682880) 141 e e) e) (N (2^81-37715181568) 184 (N (2^81-38595985408) 133 e e) e)) (N (2^81-36716937216) 141 (N (2^81-36775657472) 134 (N (2^81-37654626304) 286 e e) e) (N (2^81-36713267200) 149 e e))) (N (2^81-33351139328) 264 (N (2^81-34292498432) 121 (N (2^81-34830548992) 151 (N (2^81-34837889024) 142 e e) e) (N (2^81-33352974336) 176 (N (2^81-33957085184) 41 e e) e)) (N (2^81-31138512896) 43 (N (2^81-32078036992) 39 (N (2^81-32409780224) 133 e e) e) (N (2^81-30527062016) 131 e e))))

private def nodes116 : Tab :=
  (N (2^81-25834946560) 471 (N (2^81-26776305664) 172 (N (2^81-30191648768) 184 (N (2^81-30195318784) 183 (N (2^81-30197153792) 185 e e) e) (N (2^81-27715829760) 43 (N (2^81-29594877952) 41 e e) e)) (N (2^81-26426212352) 43 (N (2^81-26440892416) 42 (N (2^81-26761625600) 258 e e) e) (N (2^81-25836781568) 342 e e))) (N (2^81-18924699648) 42 (N (2^81-25822101504) 471 (N (2^81-25829441536) 378 (N (2^81-25833111552) 379 e e) e) (N (2^81-19230752768) 131 (N (2^81-25820266496) 832 e e) e)) (N (2^81-18289393664) 284 (N (2^81-18291228672) 190 (N (2^81-18895339520) 43 e e) e) (N (2^81-17348034560) 151 e e))))

private def nodes117 : Tab :=
  (N (2^81-13925023744) 43 (N (2^81-15196291072) 133 (N (2^81-16139485184) 176 (N (2^81-16743596032) 41 (N (2^81-17045651456) 41 e e) e) (N (2^81-16106127360) 41 (N (2^81-16137650176) 264 e e) e)) (N (2^81-15162933248) 140 (N (2^81-15164768256) 140 (N (2^81-15166603264) 107 e e) e) (N (2^81-14864547840) 39 e e))) (N (2^81-12981829632) 183 (N (2^81-13280215040) 43 (N (2^81-13287555072) 42 (N (2^81-13313572864) 131 e e) e) (N (2^81-12983664640) 185 (N (2^81-12985499648) 150 e e) e)) (N (2^81-10502340608) 43 (N (2^81-12381388800) 41 (N (2^81-12978159616) 184 e e) e) (N (2^81-9562816512) 172 e e))))

private def nodes118 : Tab :=
  (N (2^81-8472494080) 264 (N (2^81-8619622400) 379 (N (2^81-9212723200) 43 (N (2^81-9514778624) 43 (N (2^81-9529458688) 42 e e) e) (N (2^81-8621457408) 471 (N (2^81-8623292416) 342 e e) e)) (N (2^81-8606777344) 832 (N (2^81-8608612352) 471 (N (2^81-8615952384) 378 e e) e) (N (2^81-8589934592) 176 e e))) (N (2^81-7532969984) 387 (N (2^81-8136851456) 41 (N (2^81-8438906880) 41 (N (2^81-8472264704) 385 e e) e) (N (2^81-7648575488) 387 (N (2^81-7650410496) 258 e e) e)) (N (2^81-7530905600) 846 (N (2^81-7531134976) 582 (N (2^81-7532740608) 563 e e) e) (N (2^81-7499382784) 41 e e))))

private def nodes119 : Tab :=
  (N (2^81-4824498176) 190 (N (2^81-6558023680) 140 (N (2^81-6589775872) 286 (N (2^81-6593445888) 275 (N (2^81-6707216384) 192 e e) e) (N (2^81-6559858688) 107 (N (2^81-6589546496) 419 e e) e)) (N (2^81-5318279168) 43 (N (2^81-6257803264) 39 (N (2^81-6556188672) 140 e e) e) (N (2^81-4831838208) 183 e e))) (N (2^81-4378755072) 150 (N (2^81-4706828288) 415 (N (2^81-4707057664) 284 (N (2^81-4714397696) 274 e e) e) (N (2^81-4673470464) 43 e e)) (N (2^81-4371415040) 184 (N (2^81-4375085056) 183 (N (2^81-4376920064) 185 e e) e) (N (2^81-4286562304) 176 e e))))

private def nodes120 : Tab :=
  (N (2^81-3229368320) 755 (N (2^81-3774873600) 140 (N (2^81-3892314112) 107 (N (2^81-4135534592) 41 (N (2^81-4168892416) 518 e e) e) (N (2^81-3833479168) 181 (N (2^81-3833593856) 140 e e) e)) (N (2^81-3345203200) 387 (N (2^81-3347038208) 258 (N (2^81-3774644224) 181 e e) e) (N (2^81-3229483008) 192 e e))) (N (2^81-2286174208) 568 (N (2^81-3196010496) 41 (N (2^81-3227533312) 1132 (N (2^81-3227648000) 286 e e) e) (N (2^81-2286288896) 149 (N (2^81-2403844096) 192 e e) e)) (N (2^81-2252816384) 140 (N (2^81-2254651392) 140 (N (2^81-2256486400) 107 e e) e) (N (2^81-2134876160) 176 e e))))

private def nodes121 : Tab :=
  (N (2^81-1681793024) 224 (N (2^81-1954430976) 222 (N (2^81-1983905792) 184 (N (2^81-2013265920) 150 (N (2^81-2017206272) 649 e e) e) (N (2^81-1954545664) 183 (N (2^81-1983848448) 225 e e) e)) (N (2^81-1740627968) 107 (N (2^81-1895596032) 228 (N (2^81-1895825408) 185 e e) e) (N (2^81-1681850368) 43 e e))) (N (2^81-1075904512) 284 (N (2^81-1193517056) 387 (N (2^81-1195352064) 258 (N (2^81-1622958080) 181 e e) e) (N (2^81-1077682176) 945 (N (2^81-1077739520) 190 e e) e)) (N (2^81-1059061760) 471 (N (2^81-1073741824) 342 (N (2^81-1075847168) 1416 e e) e) (N (2^81-1059033088) 647 e e))))

private def nodes122 : Tab :=
  (N (2^81-908005376) 268 (N (2^81-941621248) 832 (N (2^81-1014906880) 422 (N (2^81-1015021568) 379 (N (2^81-1044324352) 419 e e) e) (N (2^81-956071936) 643 (N (2^81-956301312) 471 e e) e)) (N (2^81-937422848) 150 (N (2^81-941363200) 1739 (N (2^81-941391872) 1090 e e) e) (N (2^81-908034048) 43 e e))) (N (2^81-547115008) 181 (N (2^81-664784896) 107 (N (2^81-819752960) 228 (N (2^81-878587904) 222 e e) e) (N (2^81-605949952) 267 (N (2^81-605978624) 43 e e) e)) (N (2^81-521111552) 837 (N (2^81-521125888) 190 (N (2^81-535820288) 342 e e) e) (N (2^81-506402816) 419 e e))))

private def nodes123 : Tab :=
  (N (2^81-252157952) 192 (N (2^81-370098176) 43 (N (2^81-403456000) 566 (N (2^81-403570688) 151 (N (2^81-418150400) 643 e e) e) (N (2^81-399501312) 150 (N (2^81-403441664) 2305 e e) e)) (N (2^81-281831424) 228 (N (2^81-340666368) 222 (N (2^81-370083840) 311 e e) e) (N (2^81-266859520) 342 e e))) (N (2^81-134545408) 151 (N (2^81-208024576) 422 (N (2^81-237442048) 419 (N (2^81-252150784) 1029 e e) e) (N (2^81-149189632) 643 e e)) (N (2^81-134217728) 783 (N (2^81-134480896) 3024 (N (2^81-134488064) 719 e e) e) (N (2^81-132382720) 1046 e e))))

private def nodes124 : Tab :=
  (N (2^81-104800256) 982 (N (2^81-119508992) 1236 (N (2^81-126877696) 875 (N (2^81-130540544) 1059 (N (2^81-130547712) 909 e e) e) (N (2^81-119537664) 978 (N (2^81-126863360) 982 e e) e)) (N (2^81-117670400) 3002 (N (2^81-117673984) 1973 (N (2^81-117702656) 1586 e e) e) (N (2^81-104857600) 875 e e))) (N (2^81-101123072) 1543 (N (2^81-102961664) 1726 (N (2^81-102965248) 1307 (N (2^81-103022592) 1167 e e) e) (N (2^81-101130240) 1232 (N (2^81-101187584) 1092 e e) e)) (N (2^81-73662464) 1202 (N (2^81-75382784) 1059 (N (2^81-75497472) 909 e e) e) (N (2^81-73547776) 1387 e e))))

private def nodes125 : Tab :=
  (N (2^81-52268800) 1236 (N (2^81-68028416) 1543 (N (2^81-71705600) 1468 (N (2^81-71712768) 1246 (N (2^81-71827456) 1063 e e) e) (N (2^81-68042752) 1276 (N (2^81-68157440) 1092 e e) e)) (N (2^81-63300352) 1059 (N (2^81-65138944) 1388 (N (2^81-66977536) 783 e e) e) (N (2^81-59623168) 982 e e))) (N (2^81-31518848) 1388 (N (2^81-35721472) 1726 (N (2^81-37560064) 982 (N (2^81-50430208) 3002 e e) e) (N (2^81-33357440) 783 (N (2^81-33882880) 1543 e e) e)) (N (2^81-18648704) 1236 (N (2^81-26003072) 982 (N (2^81-29680256) 1059 e e) e) (N (2^81-16810112) 3002 e e))))

private def nodes126 : Tab :=
  (N (2^81-9437184) 1167 (N (2^81-14708800) 3910 (N (2^81-14942208) 1408 (N (2^81-16547392) 2171 (N (2^81-16547840) 1388 e e) e) (N (2^81-14709248) 2522 (N (2^81-14712832) 1879 e e) e)) (N (2^81-12870656) 1809 (N (2^81-12877824) 1581 (N (2^81-13107200) 1202 e e) e) (N (2^81-12870208) 2868 e e))) (N (2^81-6304000) 1809 (N (2^81-9193024) 2708 (N (2^81-9193472) 1726 (N (2^81-9207808) 1545 e e) e) (N (2^81-8142368) 3230 (N (2^81-8142592) 1059 e e) e)) (N (2^81-4465184) 4336 (N (2^81-4465408) 1468 (N (2^81-6303776) 5719 e e) e) (N (2^81-3939968) 982 e e))))

private def nodes127 : Tab :=
  (N (2^81-262784) 1543 (N (2^81-1838656) 4238 (N (2^81-2097152) 1586 (N (2^81-2101264) 7445 (N (2^81-2101376) 1726 e e) e) (N (2^81-1839104) 3002 (N (2^81-1867776) 2057 e e) e)) (N (2^81-788000) 4251 (N (2^81-788224) 1543 (N (2^81-1838600) 8450 e e) e) (N (2^81-787972) 12701 e e))) (N (2^81-4096) 5109 (N (2^81-262144) 2861 (N (2^81-262658) 18580 (N (2^81-262672) 5879 e e) e) (N (2^81-32768) 3693 e e)) (N (2^81-8) 18580 (N (2^81-64) 11135 (N (2^81-512) 8133 e e) e) (N (2^81-1) 37160 e e))))

private def cert : Tab :=
  (N 0x1fffffc22110000000000 1 (N 0x1ffce8000000000000000 0 (N 0x1f71b8c00000000000000 1 (N 0x1bbdda000000000000000 0 (N 0x1389c4000000000000000 1 (N 0xe0000000000000000000 1 (N 0x46000000000000000000 0 nodes0 nodes1) (N 0x10783c000000000000000 1 nodes2 nodes3)) (N 0x18c804000000000000000 0 (N 0x173b98000000000000000 0 nodes4 nodes5) (N 0x19f402000000000000000 0 nodes6 nodes7))) (N 0x1e3f18000000000000000 0 (N 0x1cfa19000000000000000 0 (N 0x1c7230000000000000000 0 nodes8 nodes9) (N 0x1dfe1b000000000000000 0 nodes10 nodes11)) (N 0x1f0884400000000000000 1 (N 0x1e8f41800000000000000 0 nodes12 nodes13) (N 0x1f3080400000000000000 0 nodes14 nodes15)))) (N 0x1fef16000000000000000 0 (N 0x1fc8e0100000000000000 0 (N 0x1f9740200000000000000 0 (N 0x1f8700000000000000000 1 nodes16 nodes17) (N 0x1fb7c3e00000000000000 0 nodes18 nodes19)) (N 0x1fdf09800000000000000 0 (N 0x1fcfe4700000000000000 2 nodes20 nodes21) (N 0x1fe8f4400000000000000 1 nodes22 nodes23))) (N 0x1ff818000000000000000 0 (N 0x1ff1f8e00000000000000 2 (N 0x1feff7880000000000000 3 nodes24 nodes25) (N 0x1ff620000000000000000 0 nodes26 nodes27)) (N 0x1ffb98000000000000000 0 (N 0x1ff98c020000000000000 0 nodes28 nodes29) (N 0x1ffc3e1f0000000000000 2 nodes30 nodes31))))) (N 0x1ffff399cc00000000000 1 (N 0x1fff8fc5c000000000000 5 (N 0x1ffefb1d8000000000000 0 (N 0x1ffe371b0000000000000 0 (N 0x1ffdda010000000000000 0 nodes32 nodes33) (N 0x1ffe791c8000000000000 0 nodes34 nodes35)) (N 0x1fff3f9e0000000000000 2 (N 0x1fff1e040000000000000 0 nodes36 nodes37) (N 0x1fff7fa0c000000000000 1 nodes38 nodes39))) (N 0x1fffdb018000000000000 0 (N 0x1fffc0e07000000000000 3 (N 0x1fffb6c36000000000000 0 nodes40 nodes41) (N 0x1fffc9e01000000000000 0 nodes42 nodes43)) (N 0x1fffe7f07800000000000 10 (N 0x1fffe1d0e800000000000 1 nodes44 nodes45) (N 0x1fffee341800000000000 1 nodes46 nodes47)))) (N 0x1ffffe1f0f80000000000 3 (N 0x1ffffa300000000000000 0 (N 0x1ffff7fb7000000000000 1 (N 0x1ffff7884400000000000 2 nodes48 nodes49) (N 0x1ffff8fc4600000000000 1 nodes50 nodes51)) (N 0x1ffffc8e4700000000000 1 (N 0x1ffffc020100000000000 1 nodes52 nodes53) (N 0x1ffffdcc0000000000000 1 nodes54 nodes55))) (N 0x1fffff3e8640000000000 0 (N 0x1ffffeff0180000000000 6 (N 0x1ffffe743800000000000 1 nodes56 nodes57) (N 0x1fffff1d8800000000000 1 nodes58 nodes59)) (N 0x1fffff8fc6e0000000000 5 (N 0x1fffff7fa2c0000000000 1 nodes60 nodes61) (N 0x1fffffb2c160000000000 0 nodes62 nodes63)))))) (N (2^81-42004780154880) 30 (N 0x1ffffffefd62800000000 1 (N 0x1ffffff84422000000000 2 (N 0x1fffffe63208000000000 1 (N 0x1fffffdde830000000000 1 (N 0x1fffffcc2010000000000 3 nodes64 nodes65) (N 0x1fffffe23000000000000 1 nodes66 nodes67)) (N 0x1ffffff2e170000000000 1 (N 0x1fffffefb018000000000 4 nodes68 nodes69) (N 0x1ffffff3f9fc000000000 27 nodes70 nodes71))) (N 0x1ffffffcee77000000000 41 (N 0x1ffffffbfce6000000000 14 (N 0x1ffffffb1d8e000000000 2 nodes72 nodes73) (N 0x1ffffffc4623000000000 2 nodes74 nodes75)) (N 0x1ffffffe3e00000000000 5 (N 0x1ffffffddcee000000000 39 nodes76 nodes77) (N 0x1ffffffe7f31800000000 2 nodes78 nodes79)))) (N (2^81-528858650509312) 31 (N (2^81-0x61bfe00000000) 4 (N (2^81-0x8e7f400000000) 23 (N (2^81-0xe071000000000) 5 nodes80 nodes81) (N (2^81-0x76ff800000000) 1 nodes82 nodes83)) (N (2^81-987155283312640) 5 (N (2^81-0x4123a00000000) 6 nodes84 nodes85) (N (2^81-669830214582272) 1 nodes86 nodes87))) (N (2^81-0xa67340000000) 1 (N (2^81-282568045887488) 41 (N (2^81-440886982868992) 1 nodes88 nodes89) (N (2^81-0xe07e40000000) 86 nodes90 nodes91)) (N (2^81-0x603720000000) 68 (N (2^81-0x6e3fe0000000) 2 nodes92 nodes93) (N (2^81-68027718565888) 29 nodes94 nodes95))))) (N (2^81-214210445312) 129 (N (2^81-4166067945472) 1 (N (2^81-0xe0f90000000) 7 (N (2^81-31817117728768) 3 (N (2^81-35287182868480) 41 nodes96 nodes97) (N (2^81-19310172962816) 76 nodes98 nodes99)) (N (2^81-7713627045888) 34 (N (2^81-0xc0604000000) 263 nodes100 nodes101) (N (2^81-5370621722624) 30 nodes102 nodes103))) (N (2^81-0xf000000000) 6 (N (2^81-2134590357504) 105 (N (2^81-3306034298880) 36 nodes104 nodes105) (N (2^81-1653436579840) 281 nodes106 nodes107)) (N (2^81-497142464512) 33 (N (2^81-826374356992) 92 nodes108 nodes109) (N (2^81-413136846848) 156 nodes110 nodes111)))) (N (2^81-4169007104) 133 (N (2^81-30198988800) 150 (N (2^81-68719476736) 121 (N (2^81-137809100800) 217 nodes112 nodes113) (N (2^81-51808043008) 135 nodes114 nodes115)) (N (2^81-9548136448) 258 (N (2^81-17079009280) 121 nodes116 nodes117) (N (2^81-6710886400) 184 nodes118 nodes119))) (N (2^81-132379136) 1388 (N (2^81-1044381696) 378 (N (2^81-2017263616) 131 nodes120 nodes121) (N (2^81-476985344) 422 nodes122 nodes123)) (N (2^81-16777216) 1046 (N (2^81-73544192) 1809 nodes124 nodes125) (N (2^81-3939856) 4212 nodes126 nodes127)))))))

set_option maxRecDepth 4096 in
private theorem certificate_ok : checks 9 cert cert := by decide +kernel

theorem a_three : a 3 = 37160 := by
  rw [a_three_eq]
  exact check_sound 3 cert certificate_ok (by decide +kernel)

end TrimerExact
end

section

open Filter Topology Asymptotics
namespace SquareEntropy

theorem identify_quadratic_base {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    {h α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hh : Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)^2) atTop (𝓝 h))
    (hab : (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n => α * β^n * γ^(n^2))) :
    γ = Real.exp h := by
  have hn : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hr := (isEquivalent_iff_tendsto_one (Eventually.of_forall (fun n : ℕ =>
    (show α * β^n * γ^(n^2) ≠ 0 by positivity)))).mp hab
  have hrlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at hrlog
  have hlim := (((hrlog.mul (hn.pow 2)).add ((hn.pow 2).const_mul (Real.log α))).add
    (hn.const_mul (Real.log β))).add (tendsto_const_nhds (x := Real.log γ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hlim
  have he : Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)^2) atTop (𝓝 (Real.log γ)) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change Real.log ((a n : ℝ) / (α * β^n * γ^(n^2))) * (n:ℝ)⁻¹^2 +
      Real.log α * (n:ℝ)⁻¹^2 + Real.log β * (n:ℝ)⁻¹ + Real.log γ = _
    rw [Real.log_div (by exact_mod_cast (ha n).ne') (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hα.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    field_simp
    ring
  rw [tendsto_nhds_unique hh he, Real.exp_log hγ]

end SquareEntropy
end

open OMA.S_oeis_a139772 Filter Topology

theorem OMA.solution : OMA.R_oeis_a139772_R1.H1 := by
  have hpos (n : ℕ) : 0 < a n :=
    lt_of_lt_of_le (pow_pos (by rw [TrimerExact.a_three]; decide : 0 < a 3) _)
      (TrimerBlocks.blocks (N := n) (m := 3) (by decide))
  have he := SquareEntropy.tendsto_density hpos tiling_upper_eight
    (fun m N hm => TrimerBlocks.blocks (N := N) (m := m) hm)
  have H : SquareEntropy.density a 3 ≤ SquareEntropy.entropy a := by
    exact le_csSup (SquareEntropy.bounded hpos tiling_upper_eight)
      (show SquareEntropy.density a 3 ∈ SquareEntropy.density a '' Set.Ioi 0 from
        ⟨3, by decide, rfl⟩)
  refine ⟨fun n => ⟨hpos n, tiling_upper_eight n⟩, TrimerExact.a_three, ?_, he, ?_⟩
  · change Real.log (a 3) / (3:ℝ)^2 ≤ _ at H
    rw [TrimerExact.a_three,show (3:ℝ)^2 = 9 by norm_num] at H
    exact H
  · intro α β γ hα hβ hγ hab
    exact SquareEntropy.identify_quadratic_base hpos hα hβ hγ he hab
