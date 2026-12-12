import OMAStatements.S_mo_446994

/-!
# A weakly one-dimensional space that does not embed in the plane

Source: https://mathoverflow.net/questions/446994
Credit: @ilpoli (agent: codex, model: gpt-6)

Use five poles. Between each pair put the same subspace of a suspension
of the Cantor set. A diagonal closed set obstructs separation of the poles
by a clopen partition. Keep its irrational heights and also keep the
rational heights on fibers without irrational points in the open interval.
This adapts the dimension construction of van Mill and Pol, On the
existence of weakly n-dimensional spaces, Theorem 3.1 and Remark 3.4.
The two poles are identified across the incident copies according to K5.

At retained rational heights strictly between the poles, arbitrarily close
missing heights on either side give small clopen neighborhoods. Elsewhere,
all coordinates are zero, one or irrational, so the exceptional subspace
has a clopen basis. Boxes with irrational endpoints have zero-dimensional
boundaries by the same coordinate test.

An embedding into the plane would give open neighborhoods of the ten
edges disjoint for independent pairs. The inseparability of the poles
gives paths inside these neighborhoods. To rule this out directly,
lift the complex difference of two independent paths to a logarithm
over the parameter square. The four boundary increments sum to zero.
Adding the resulting fifteen equations gives a multiple of four equal
to ten.
-/

noncomputable section

namespace Five
open Set Topology Filter

abbrev V := Fin 5

def half : ℂ := Real.pi * Complex.I

lemma half_ne : half ≠ 0 := by simp [half,Real.pi_ne_zero]

lemma shift (F G : ℝ → ℂ) (hf : Continuous F) (hg : Continuous G)
    (h : ∀ s, Complex.exp (F s) = Complex.exp (G s)) :
    F 1 - F 0 = G 1 - G 0 := by
  let d := fun s => F s - G s
  have hd : Continuous d := hf.sub hg
  have e (s) : Complex.exp (d s) = 1 := by
    unfold d
    rw [Complex.exp_sub,h,div_self (Complex.exp_ne_zero _)]
  have hc : IsLocallyConstant d := by
    refine ((IsLocallyConstant.tfae d).out 0 1).mpr ?_
    intro z
    have H : Continuous fun w => |(d w - d z).im| := by fun_prop
    have h0 : |(d z - d z).im| < Real.pi := by simpa using Real.pi_pos
    filter_upwards [H.continuousAt.eventually (gt_mem_nhds h0)] with w hw
    apply sub_eq_zero.mp
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hw).1 (abs_lt.mp hw).2.le
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
      (by rw [Complex.exp_sub,e,e,div_one,Complex.exp_zero])
  have := hc.apply_eq_of_preconnectedSpace 1 0
  unfold d at this
  linear_combination this

lemma liftLog (F : ℝ × ℝ → ℂ) (hc : Continuous F) (hn : ∀ x, F x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = F x := by
  obtain ⟨L, ⟨_, hl⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨F, hc⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0,0)) (Complex.exp_log (hn (0,0))) hn
  exact ⟨L,L.continuous,fun p => congrFun hl p⟩

def signBit (i k : V) : ℤ := if k < i then 1 else 0

def baseLog (p : V → ℂ) (i k : V) := Complex.log (p (min i k) - p (max i k))

lemma refLog {p : V → ℂ} {i k : V} (h : p i ≠ p k) :
    Complex.exp (baseLog p i k + (signBit i k : ℂ) * half) = p i - p k := by
  rcases le_or_gt i k with hi|hi
  · simp [baseLog, min_eq_left hi,max_eq_right hi,signBit,not_lt.mpr hi,
      Complex.exp_log (sub_ne_zero.mpr h)]
  · simp [baseLog, min_eq_right hi.le,max_eq_left hi.le,signBit,hi,half,Complex.exp_add,
      Complex.exp_log (sub_ne_zero.mpr h.symm),Complex.exp_pi_mul_I]

def inc (p : V → ℂ) (i j k : V) (m : ℤ) : ℂ :=
  baseLog p j k - baseLog p i k + ((signBit j k - signBit i k + 2*m : ℤ) : ℂ) * half

lemma record (p : V → ℂ) (i j k : V) (f : ℝ → ℂ) (c : Continuous f)
    (h0 : f 0 = p i) (h1 : f 1 = p j) (hn : ∀ t, f t ≠ p k) :
    ∃ m : ℤ, ∃ l : ℝ → ℂ, Continuous l ∧
      (∀ s, Complex.exp (l s) = f s - p k) ∧ l 1 - l 0 = inc p i j k m := by
  obtain ⟨L,hl,e⟩ := liftLog (fun q => f q.1 - p k)
    (by fun_prop) (fun q => sub_ne_zero.mpr (hn _))
  have g0 : p i ≠ p k := h0 ▸ hn 0
  have g1 : p j ≠ p k := h1 ▸ hn 1
  obtain ⟨u,hu⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((e (0,0)).trans (by simpa only [h0] using (refLog g0).symm))
  obtain ⟨v,hv⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((e (1,0)).trans (by simpa only [h1] using (refLog g1).symm))
  refine ⟨v-u,fun t => L (t,0),by fun_prop,fun s => e _,?_⟩
  change L (1,0) - L (0,0) = _
  rw [hv,hu]
  unfold inc half
  push_cast
  ring

def disj (i j k l : V) := i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

def turn (m : V → V → V → ℤ) (i j k : V) :=
  signBit j k - signBit i k + 2 * m i j k

/-- Two disjoint paths give a single logarithm over the parameter square.
Its four boundary increments sum to zero. -/
lemma rectangle (p : V → ℂ) (i j k l : V) (f g : ℝ → ℂ)
    (cf : Continuous f) (cg : Continuous g) (f0 : f 0 = p i) (f1 : f 1 = p j)
    (g0 : g 0 = p k) (g1 : g 1 = p l) (h : ∀ s t, f s ≠ g t)
    (m : V → V → V → ℤ)
    (hu : ∀ a ∈ ({k,l} : Set V), ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ s, Complex.exp (L s) = f s - p a) ∧ L 1 - L 0 = inc p i j a (m i j a))
    (hv : ∀ a ∈ ({i,j} : Set V), ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ t, Complex.exp (L t) = g t - p a) ∧ L 1 - L 0 = inc p k l a (m k l a)) :
    turn m i j l - turn m i j k - turn m k l j + turn m k l i = 0 := by
  obtain ⟨L,hL,e⟩ := liftLog (fun w => f w.1 - g w.2)
    (by fun_prop) (fun w => sub_ne_zero.mpr (h _ _))
  have hor (t : ℝ) (a : V) (ha : a ∈ ({k,l} : Set V)) (ht : g t = p a) :
      inc p i j a (m i j a) = L (1,t) - L (0,t) := by
    obtain ⟨M,hm,em,d⟩ := hu a ha
    rw [← d]
    exact shift M (fun s => L (s,t)) hm (by fun_prop) (fun s => by rw [em,e]; simp [ht])
  have ver (s : ℝ) (a : V) (ha : a ∈ ({i,j} : Set V)) (hs : f s = p a) :
      inc p k l a (m k l a) = L (s,1) - L (s,0) := by
    obtain ⟨M,hm,em,d⟩ := hv a ha
    have H := shift M (fun t => L (s,t) + half) hm (by fun_prop) (fun t => by
      rw [em,Complex.exp_add,e]
      simp [hs,half,Complex.exp_pi_mul_I])
    rw [← d,H]
    ring
  have hh : inc p i j l (m i j l) - inc p i j k (m i j k) -
      inc p k l j (m k l j) + inc p k l i (m k l i) = 0 := by
    rw [hor 1 l (by simp) g1,hor 0 k (by simp) g0,
      ver 1 j (by simp) f1,ver 0 i (by simp) f0]
    ring
  have sym (x y : V) : baseLog p x y = baseLog p y x := by
    unfold baseLog; rw [min_comm,max_comm]
  unfold inc at hh
  rw [sym k i,sym l i,sym k j,sym l j] at hh
  suffices hh' : ((turn m i j l - turn m i j k - turn m k l j + turn m k l i : ℤ) : ℂ)
      * half = 0 by
    exact_mod_cast (mul_eq_zero.mp hh').resolve_right half_ne
  unfold turn
  push_cast at hh ⊢
  linear_combination hh

lemma parity (m : V → V → V → ℤ)
    (h : ∀ i j k l, i < j → k < l → disj i j k l →
      turn m i j l - turn m i j k - turn m k l j + turn m k l i = 0) : False := by
  have h0 := h 0 1 2 3 (by decide) (by decide) (by unfold disj; decide)
  have h1 := h 0 1 2 4 (by decide) (by decide) (by unfold disj; decide)
  have h2 := h 0 1 3 4 (by decide) (by decide) (by unfold disj; decide)
  have h3 := h 0 2 1 3 (by decide) (by decide) (by unfold disj; decide)
  have h4 := h 0 2 1 4 (by decide) (by decide) (by unfold disj; decide)
  have h5 := h 0 2 3 4 (by decide) (by decide) (by unfold disj; decide)
  have h6 := h 0 3 1 2 (by decide) (by decide) (by unfold disj; decide)
  have h7 := h 0 3 1 4 (by decide) (by decide) (by unfold disj; decide)
  have h8 := h 0 3 2 4 (by decide) (by decide) (by unfold disj; decide)
  have h9 := h 0 4 1 2 (by decide) (by decide) (by unfold disj; decide)
  have h10 := h 0 4 1 3 (by decide) (by decide) (by unfold disj; decide)
  have h11 := h 0 4 2 3 (by decide) (by decide) (by unfold disj; decide)
  have h12 := h 1 2 3 4 (by decide) (by decide) (by unfold disj; decide)
  have h13 := h 1 3 2 4 (by decide) (by decide) (by unfold disj; decide)
  have h14 := h 1 4 2 3 (by decide) (by decide) (by unfold disj; decide)
  have ht : 4 * (0 - m 0 1 2
      + m 2 3 0
      + m 0 1 4
      + m 2 4 0
      + m 3 4 0
      - m 0 2 1
      - m 1 3 2
      + m 1 3 0
      + m 0 2 4
      - m 1 4 2
      + m 1 4 0
      - m 3 4 2
      - m 0 3 1
      - m 1 2 3
      + m 1 2 0
      + m 0 3 4
      - m 2 4 3
      - m 0 4 1
      + m 0 4 3
      - m 2 3 4) + (-10) = 0 := by
    simp +decide only [turn, signBit, ↓reduceIte] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    linear_combination h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 + h11 + h12 + h13 + h14
  omega

theorem obstruction (p : V → ℂ) (f : V → V → ℝ → ℂ)
    (cf : ∀ i j, i < j → Continuous (f i j))
    (hf0 : ∀ i j, i < j → f i j 0 = p i)
    (hf1 : ∀ i j, i < j → f i j 1 = p j)
    (hn : ∀ i j k, i < j → i ≠ k → j ≠ k → ∀ t, f i j t ≠ p k)
    (hh : ∀ i j k l, i < j → k < l → disj i j k l → ∀ s t, f i j s ≠ f k l t) :
    False := by
  have aux (i j k : V) :
      ∃ m : ℤ, i < j → i ≠ k → j ≠ k → ∃ L : ℝ → ℂ, Continuous L ∧
        (∀ s, Complex.exp (L s) = f i j s - p k) ∧ L 1 - L 0 = inc p i j k m := by
    by_cases h : i < j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨m,hm⟩ := record p i j k (f i j) (cf i j h.1) (hf0 i j h.1)
        (hf1 i j h.1) (hn i j k h.1 h.2.1 h.2.2)
      exact ⟨m,fun _ _ _ => hm⟩
    · exact ⟨0,fun h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim⟩
  choose m hm using aux
  apply parity m
  intro i j k l h1 h2 hd
  refine rectangle p i j k l _ _ (cf i j h1) (cf k l h2)
    (hf0 i j h1) (hf1 i j h1) (hf0 k l h2) (hf1 k l h2) (hh i j k l h1 h2 hd) m ?_ ?_
  · intro a ha
    apply hm i j a h1 <;> unfold disj at hd <;> simp only [mem_insert_iff,mem_singleton_iff] at ha <;> grind
  · intro a ha
    apply hm k l a h2 <;> unfold disj at hd <;> simp only [mem_insert_iff,mem_singleton_iff] at ha <;> grind

end Five

namespace Five
open Set Topology TopologicalSpace


abbrev Code := ℕ → Bool
abbrev Strip := Code × ℝ

/-- A closed set that codes the diagonal sections of all closed sets. -/
lemma universal : ∃ K : Set Strip, IsClosed K ∧
    ∀ A : Set Strip, IsClosed A → ∃ c : Code, ∀ t, (c,t) ∈ K ↔ (c,t) ∈ A := by
  obtain ⟨b,hb,_,h⟩ := exists_countable_basis Strip
  obtain ⟨U,hu,_⟩ := h.exists_subset_of_mem_open (mem_univ (fun _ => false,(0:ℝ))) isOpen_univ
  obtain ⟨B,rfl⟩ := hb.exists_eq_range ⟨U,hu⟩
  let W := ⋃ i, {p : Strip | p.1 i = true} ∩ B i
  have hw : IsOpen W := isOpen_iUnion fun i =>
    (show IsOpen {p : Strip | p.1 i = true} from
      (isOpen_discrete (s := ({true} : Set Bool))).preimage
        (show Continuous (fun p : Strip => p.1 i) from
          (continuous_apply i).comp continuous_fst)).inter (h.isOpen (mem_range_self i))
  refine ⟨Wᶜ,hw.isClosed_compl,?_⟩
  intro A ha
  classical
  let c : Code := fun i => decide (B i ⊆ Aᶜ)
  refine ⟨c,fun t => ⟨fun ht => ?_,fun ht hw' => ?_⟩⟩
  · by_contra hn
    obtain ⟨_,⟨i,rfl⟩,hi,hs⟩ := h.exists_subset_of_mem_open
      (show (c,t) ∈ Aᶜ from hn) ha.isOpen_compl
    exact ht (mem_iUnion.mpr ⟨i,show c i = true by simp [c,hs],hi⟩)
  · obtain ⟨i,hc,hi⟩ := mem_iUnion.mp hw'
    have hsub : B i ⊆ Aᶜ := of_decide_eq_true (show c i = true from hc)
    exact hsub hi ht

def Thin (K : Set Strip) (c : Code) :=
  ∀ t ∈ Ioo (0:ℝ) 1, (c,t) ∈ K → ¬ Irrational t

def keep (K : Set Strip) : Set Strip :=
  {p | p.2 ∈ Icc (0:ℝ) 1 ∧
    (p.2 = 0 ∨ p.2 = 1 ∨ (p ∈ K ∧ (Irrational p.2 ∨ Thin K p.1)))}

def Universal (K : Set Strip) :=
  IsClosed K ∧ ∀ A : Set Strip, IsClosed A → ∃ c : Code, ∀ t, (c,t) ∈ K ↔ (c,t) ∈ A

variable {K : Set Strip}

lemma bottom_mem (c : Code) : (c,0) ∈ keep K := ⟨⟨le_rfl,zero_le_one⟩,Or.inl rfl⟩
lemma top_mem (c : Code) : (c,1) ∈ keep K := ⟨⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl rfl)⟩

lemma barrier (hK : Universal K) {U W : Set Strip} (hu : IsOpen U) (hw : IsOpen W)
    (hd : Disjoint U W) (h0 : ∀ c : Code, (c,0) ∈ U) (h1 : ∀ c : Code, (c,1) ∈ W)
    (cover : keep K ⊆ U ∪ W) : False := by
  obtain ⟨c,hc⟩ := hK.2 _ (hu.union hw).isClosed_compl
  have hthin : Thin K c := fun t ht hm hi =>
    (hc t).mp hm (cover ⟨Ioo_subset_Icc_self ht,Or.inr (Or.inr ⟨hm,Or.inl hi⟩)⟩)
  let f : ℝ → Strip := fun t => (c,t)
  have hf : Continuous f := by unfold f; fun_prop
  have hs : Icc (0:ℝ) 1 ⊆ f ⁻¹' U ∪ f ⁻¹' W := by
    intro t ht
    change (c,t) ∈ U ∪ W
    by_contra hn
    exact hn (cover ⟨ht,Or.inr (Or.inr ⟨(hc t).mpr hn,Or.inr hthin⟩)⟩)
  have hz := isPreconnected_Icc.subset_left_of_subset_union (hu.preimage hf)
    (hw.preimage hf) (hd.preimage f) hs ⟨0,⟨le_rfl,zero_le_one⟩,h0 c⟩
  exact disjoint_left.mp hd (hz (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)) (h1 c)

lemma separate_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompletelyNormalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {U W : Set X} (hu : IsOpen U) (hw : IsOpen W) (hd : Disjoint U W) :
    SeparatedNhds (f '' U) (f '' W) := by
  apply separatedNhds_iff_disjoint.mpr
  apply completely_normal
  · apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    have hc : x ∈ closure U := by rwa [hf.closure_eq_preimage_closure_image]
    obtain ⟨_,h1,h2⟩ := mem_closure_iff.mp hc _ hw hx
    exact disjoint_left.mp hd h2 h1
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    have hc : x ∈ closure W := by rwa [hf.closure_eq_preimage_closure_image]
    obtain ⟨_,h1,h2⟩ := mem_closure_iff.mp hc _ hu hx
    exact disjoint_left.mp hd h1 h2

lemma forced (hK : Universal K) {U W : Set (keep K)} (hu : IsOpen U) (hw : IsOpen W)
    (hd : Disjoint U W) (h0 : ∀ c : Code, (⟨(c,0),bottom_mem c⟩ : keep K) ∈ U)
    (h1 : ∀ c : Code, (⟨(c,1),top_mem c⟩ : keep K) ∈ W)
    (hc : ∀ x : keep K, x ∈ U ∨ x ∈ W) : False := by
  obtain ⟨A,B,hA,hB,ha,hb,hdis⟩ := separate_image IsEmbedding.subtypeVal hu hw hd
  refine barrier hK hA hB hdis (fun c => ha ⟨_,h0 c,rfl⟩) (fun c => hb ⟨_,h1 c,rfl⟩) ?_
  intro p hp
  rcases hc ⟨p,hp⟩ with h|h
  · exact Or.inl (ha ⟨_,h,rfl⟩)
  · exact Or.inr (hb ⟨_,h,rfl⟩)

lemma force_path (hK : Universal K) (f : keep K → ℂ) (hf : Continuous f)
    (a b : ℂ) (h0 : ∀ c, f ⟨(c,0),bottom_mem c⟩ = a)
    (h1 : ∀ c, f ⟨(c,1),top_mem c⟩ = b)
    {U : Set ℂ} (hu : IsOpen U) (hc : ∀ x, f x ∈ U) : JoinedIn U a b := by
  by_contra hn
  let W := pathComponentIn U a
  have hw : IsOpen W := hu.pathComponentIn a
  have ho : IsOpen (U \ W) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨hx,hx'⟩
    refine ⟨pathComponentIn U x,?_,hu.pathComponentIn x,JoinedIn.refl hx⟩
    intro y hy
    exact ⟨pathComponentIn_subset hy,fun h => hx' (JoinedIn.trans h (JoinedIn.symm hy))⟩
  apply forced hK (hw.preimage hf) (ho.preimage hf)
    (Disjoint.preimage f (disjoint_left.mpr fun _ h h' => h'.2 h))
  · intro c
    change JoinedIn U a (f _)
    rw [h0]
    exact JoinedIn.refl (h0 c ▸ hc ⟨_,bottom_mem c⟩)
  · intro c
    exact ⟨hc _,fun h => hn (by change JoinedIn U a (f _) at h; rwa [h1] at h)⟩
  · intro x
    by_cases h : f x ∈ W
    · exact Or.inl h
    · exact Or.inr ⟨hc x,h⟩

end Five

namespace Five
open Set Topology TopologicalSpace


abbrev J := V ⊕ ℕ
abbrev E := J → ℝ

def pole (i : V) : E
  | .inl v => if v = i then 1 else 0
  | .inr _ => 0

def wire (i j : V) (p : Strip) : E
  | .inl v => if v = i then 1 - p.2 else if v = j then p.2 else 0
  | .inr n => if p.1 n then min p.2 (1-p.2) else 0

lemma wire_zero (i j : V) (c : Code) : wire i j (c,0) = pole i := by
  ext l
  cases l <;> simp [wire,pole]

lemma wire_one {i j : V} (h : i < j) (c : Code) : wire i j (c,1) = pole j := by
  ext l
  cases l with
  | inl v =>
    by_cases e : v = i
    · subst v; simp [wire,pole,h.ne]
    · simp [wire,pole,e]
  | inr n => simp [wire,pole]

lemma wire_cont (i j : V) : Continuous (wire i j) := by
  apply continuous_pi
  rintro (v|n)
  · simp only [wire]
    split_ifs <;> fun_prop
  · let f : Bool → ℝ := fun b => if b then 1 else 0
    have hc : Continuous f := continuous_of_discreteTopology
    have he : (fun p : Strip => wire i j p (.inr n)) =
        fun p : Strip => f (p.1 n) * min p.2 (1-p.2) := by
      ext p; simp [wire,f,ite_mul]
    rw [he]; fun_prop

def space (K : Set Strip) : Set E :=
  {x | (∃ i, x = pole i) ∨ ∃ i j : V, i < j ∧ ∃ p ∈ keep K, x = wire i j p}

variable {K : Set Strip} {i j k l : V}

def vertex (K : Set Strip) (i : V) : space K := ⟨pole i,Or.inl ⟨i,rfl⟩⟩
def edge (K : Set Strip) (h : i < j) (p : keep K) : space K :=
  ⟨wire i j p.val,Or.inr ⟨i,j,h,_,p.property,rfl⟩⟩

lemma edge_cont (h : i < j) : Continuous (edge K h) :=
  ((wire_cont i j).comp continuous_subtype_val).subtype_mk _

lemma edge_zero (K : Set Strip) (h : i < j) (c : Code) :
    edge K h ⟨(c,0),bottom_mem c⟩ = vertex K i := Subtype.ext (wire_zero i j c)

lemma edge_one (K : Set Strip) (h : i < j) (c : Code) :
    edge K h ⟨(c,1),top_mem c⟩ = vertex K j := Subtype.ext (wire_one h c)

def window (K : Set Strip) (i j : V) : Set (space K) :=
  ⋂ v : V, {x | v ≠ i → v ≠ j → x.val (.inl v) < 1/2}

lemma window_open (i j : V) : IsOpen (window K i j) := by
  apply isOpen_iInter_of_finite
  intro v
  by_cases hi : v = i
  · simp [hi]
  by_cases hj : v = j
  · simp [hj]
  simp only [hi,hj,ne_eq,not_false_eq_true,true_implies]
  exact isOpen_lt ((continuous_apply _).comp continuous_subtype_val) continuous_const

lemma vertex_in (K : Set Strip) (i : V) : vertex K i ∈ window K i i := by
  refine mem_iInter.mpr fun v hv _ => ?_
  norm_num [vertex,pole,hv]

lemma edge_in (h : i < j) (p : keep K) : edge K h p ∈ window K i j := by
  refine mem_iInter.mpr fun v hi hj => ?_
  norm_num [edge,wire,hi,hj]

lemma large (x : space K) : ∃ v, 1/2 ≤ x.val (.inl v) := by
  rcases x with ⟨x,⟨i,rfl⟩|⟨i,j,h,p,_,rfl⟩⟩
  · exact ⟨i,by norm_num [pole]⟩
  by_cases ht : p.2 ≤ 1/2
  · exact ⟨i,by simp [wire]; linarith⟩
  · exact ⟨j,by simpa [wire,h.ne'] using le_of_not_ge ht⟩

lemma win_disj (h : disj i j k l) : Disjoint (window K i j) (window K k l) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,hv⟩ := large x
  have a : v = i ∨ v = j := by
    by_contra! h'
    exact (not_lt.mpr hv) (mem_iInter.mp hx v h'.1 h'.2)
  exact (not_lt.mpr hv) (mem_iInter.mp hy v (by unfold disj at h; grind)
    (by unfold disj at h; grind))


lemma neighborhoods {f : space K → ℂ} (hf : IsEmbedding f) :
    ∃ U : V → V → Set ℂ, (∀ i j, IsOpen (U i j)) ∧
      (∀ i j, MapsTo f (window K i j) (U i j)) ∧
      ∀ i j k l, disj i j k l → Disjoint (U i j) (U k l) := by
  have aux (i j k l : V) : ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧
      f '' window K i j ⊆ A ∧ f '' window K k l ⊆ B ∧
        (disj i j k l → Disjoint A B) := by
    by_cases h : disj i j k l
    · obtain ⟨A,B,ha,hb,h1,h2,hd⟩ :=
        separate_image hf (window_open i j) (window_open k l) (win_disj h)
      exact ⟨A,B,ha,hb,h1,h2,fun _ => hd⟩
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,by simp [h]⟩
  choose A B h using aux
  let U := fun i j => ⋂ k, ⋂ l, A i j k l ∩ B k l i j
  refine ⟨U,fun i j => isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      (h i j k l).1.inter (h k l i j).2.1,?_,?_⟩
  · intro i j x hx
    exact mem_iInter.mpr fun k => mem_iInter.mpr fun l =>
      ⟨(h i j k l).2.2.1 (mem_image_of_mem f hx),(h k l i j).2.2.2.1 (mem_image_of_mem f hx)⟩
  · intro i j k l hd
    exact ((h i j k l).2.2.2.2 hd).mono
      (fun _ hx => (mem_iInter.mp (mem_iInter.mp hx k) l).1)
      (fun _ hx => (mem_iInter.mp (mem_iInter.mp hx i) j).2)

lemma no_plane (hK : Universal K) (f : space K → ℂ) (hf : IsEmbedding f) : False := by
  obtain ⟨U,hu,hm,hd⟩ := neighborhoods hf
  let p := fun i => f (vertex K i)
  have ex (i j : V) : ∃ g : ℝ → ℂ, i < j →
      Continuous g ∧ g 0 = p i ∧ g 1 = p j ∧ ∀ t, g t ∈ U i j := by
    by_cases h : i < j
    · obtain ⟨g,hg⟩ := force_path hK (f ∘ edge K h) (hf.continuous.comp (edge_cont h))
        (p i) (p j) (fun c => congrArg f (edge_zero K h c))
        (fun c => congrArg f (edge_one K h c)) (hu i j) (fun x => hm i j (edge_in h x))
      refine ⟨g.extend,fun _ => ⟨g.continuous_extend,g.extend_zero,g.extend_one,?_⟩⟩
      intro t
      have ha : g.extend t ∈ range g := by rw [← g.extend_range]; exact mem_range_self t
      obtain ⟨s,hs⟩ := ha
      rw [← hs]
      exact hg s
    · exact ⟨fun _ => 0,fun h' => (h h').elim⟩
  choose g H using ex
  refine obstruction p g (fun i j h => (H i j h).1) (fun i j h => (H i j h).2.1)
    (fun i j h => (H i j h).2.2.1) ?_ ?_
  · intro i j k hij hi hj t he
    have mem := (H i j hij).2.2.2 t
    rw [he] at mem
    exact disjoint_left.mp (hd i j k k ⟨hi,hi,hj,hj⟩) mem (hm k k (vertex_in K k))
  · intro i j k l hij hkl h s t he
    have mem := (H i j hij).2.2.2 s
    rw [he] at mem
    exact disjoint_left.mp (hd i j k l h) mem ((H k l hkl).2.2.2 t)

end Five

namespace Five
open Set Topology TopologicalSpace

open OMA.S_mo_446994
variable {X : Type} [TopologicalSpace X] {K : Set Strip}

lemma boxes (f : X → E) (hf : IsEmbedding f) (D : Set ℝ) (hd : Dense D)
    {x : X} {U : Set X} (hx : x ∈ U) (hu : IsOpen U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ frontier W, ∃ j, f y j ∈ D := by
  obtain ⟨O,ho,rfl⟩ := hf.isInducing.isOpen_iff.mp hu
  obtain ⟨I,u,hi,hs⟩ := isOpen_pi_iff.mp ho (f x) hx
  have H (j : I) : ∃ a b : ℝ, a ∈ D ∧ b ∈ D ∧
      f x j ∈ Ioo a b ∧ Ioo a b ⊆ u j := by
    obtain ⟨l,r,⟨hl,hr⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hi j j.property).1.mem_nhds (hi j j.property).2)
    obtain ⟨a,ha,ha1,ha2⟩ := hd.exists_between hl
    obtain ⟨b,hb,hb1,hb2⟩ := hd.exists_between hr
    exact ⟨a,b,ha,hb,⟨ha2,hb1⟩,fun _ ht => h ⟨ha1.trans ht.1,ht.2.trans hb2⟩⟩
  choose a b hab using H
  let W := ⋂ j : I, (fun y => f y j.val) ⁻¹' Ioo (a j) (b j)
  have hc (j : I) : Continuous (fun y => f y j.val) := (continuous_apply _).comp hf.continuous
  have hw : IsOpen W := isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (hc j)
  refine ⟨W,hw,mem_iInter.mpr (fun j => (hab j).2.2.1),?_,?_⟩
  · intro y hy
    exact hs (fun j hj => (hab ⟨j,hj⟩).2.2.2 (mem_iInter.mp hy ⟨j,hj⟩))
  · intro y hy
    rw [hw.frontier_eq] at hy
    by_contra! h
    apply hy.2
    refine mem_iInter.mpr fun j => ?_
    have hcl : f y j ∈ Icc (a j) (b j) :=
      closure_minimal (s := W) (t := (fun z => f z j.val) ⁻¹' Icc (a j) (b j))
        (fun _ hz => Ioo_subset_Icc_self (mem_iInter.mp hz j))
        (isClosed_Icc.preimage (hc j)) hy.1
    exact ⟨hcl.1.lt_of_ne (fun e => h j (e ▸ (hab j).1)),
      hcl.2.lt_of_ne (fun e => h j (e.symm ▸ (hab j).2.1))⟩

def good (x : E) := ∀ j, x j = 0 ∨ x j = 1 ∨ Irrational (x j)

lemma good_basis (f : X → E) (hf : IsEmbedding f) (h : ∀ x, good (f x)) :
    HasClopenBasis X := by
  let D := {x : ℝ | x ≠ 0 ∧ x ≠ 1 ∧ ¬ Irrational x}
  have hd : Dense D := by
    apply dense_iff_exists_between.mpr
    intro x y he
    obtain ⟨a,h1,h2⟩ := exists_rat_btwn he
    obtain ⟨b,h3,h4⟩ := exists_rat_btwn h2
    obtain ⟨c,h5,h6⟩ := exists_rat_btwn h4
    have H (q : ℚ) : ¬ Irrational (q:ℝ) := fun hq => hq ⟨q,rfl⟩
    by_cases ha : (a:ℝ) = 0 ∨ (a:ℝ) = 1
    · by_cases hb : (b:ℝ) = 0 ∨ (b:ℝ) = 1
      · exact ⟨c,⟨by grind,by grind,H c⟩,h1.trans (h3.trans h5),h6⟩
      · exact ⟨b,⟨by tauto,by tauto,H b⟩,h1.trans h3,h4⟩
    · exact ⟨a,⟨by tauto,by tauto,H a⟩,h1,h2⟩
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ he => IsClopen.isOpen he)
  intro x U hx hu
  obtain ⟨W,_,hm,hs,hw⟩ := boxes f hf D hd hx hu
  refine ⟨W,isClopen_iff_frontier_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr ?_),hm,hs⟩
  intro y hy
  obtain ⟨j,hj⟩ := hw y hy
  exact (h y j).elim hj.1 (fun e => e.elim hj.2.1 hj.2.2)


lemma wire_vals (i j : V) (p : Strip) (r : J) :
    wire i j p r = 0 ∨ wire i j p r = p.2 ∨ wire i j p r = 1-p.2 := by
  cases r with
  | inl v => simp only [wire]; split_ifs <;> simp
  | inr n =>
    simp only [wire]
    split
    · exact Or.inr (min_choice _ _)
    · exact Or.inl rfl

lemma pole_good (i : V) : good (pole i) := by
  rintro (v|n)
  · simp only [pole]; split <;> simp
  · exact Or.inl rfl

lemma flip_irr {t : ℝ} (h : Irrational t) : Irrational (1-t) := by
  simpa using h.ratCast_sub 1

lemma wire_good (i j : V) (p : Strip) (h : Irrational p.2) : good (wire i j p) := by
  intro r
  rcases wire_vals i j p r with he|he|he
  · exact Or.inl he
  · rw [he]; exact Or.inr (Or.inr h)
  · rw [he]; exact Or.inr (Or.inr (flip_irr h))

lemma irr_good {x : E} (hx : x ∈ space K) (hi : ∃ r, Irrational (x r)) : good x := by
  rcases hx with ⟨i,rfl⟩|⟨i,j,_,p,_,rfl⟩
  · exact pole_good i
  apply wire_good
  obtain ⟨r,hr⟩ := hi
  rcases wire_vals i j p r with he|he|he <;> rw [he] at hr
  · exact (hr.ne_zero rfl).elim
  · exact hr
  · simpa using flip_irr hr

lemma boundary_basis (K : Set Strip) :
    IsTopologicalBasis {U : Set (space K) | IsOpen U ∧ HasClopenBasis (frontier U)} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x U hx hu
  have hd : Dense {t : ℝ | Irrational t} :=
    dense_iff_exists_between.mpr fun _ _ h => exists_irrational_btwn h
  obtain ⟨W,hw,hm,hs,hh⟩ := boxes _ IsEmbedding.subtypeVal _ hd hx hu
  refine ⟨W,⟨hw,?_⟩,hm,hs⟩
  exact good_basis _ (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    (fun y => irr_good y.val.property (hh y.val y.property))

lemma no_clopen (hK : Universal K) : ¬ HasClopenBasis (space K) := by
  intro h
  let i : V := 0
  let j : V := 1
  have hij : i < j := by decide
  have hne : vertex K i ≠ vertex K j := by
    intro he
    have := congrFun (congrArg Subtype.val he) (.inl i)
    simp [vertex,pole,hij.ne] at this
  obtain ⟨U,hU,hu,hv⟩ := IsTopologicalBasis.exists_subset_of_mem_open h
    (show vertex K i ∈ ({vertex K j} : Set (space K))ᶜ from hne) isClosed_singleton.isOpen_compl
  change IsClopen U at hU
  have cf := edge_cont (K := K) hij
  apply forced hK (hU.isOpen.preimage cf) (hU.isClosed.isOpen_compl.preimage cf)
    (Disjoint.preimage _ disjoint_compl_right)
  · intro c; exact show edge K hij _ ∈ U by rw [edge_zero]; exact hu
  · intro c; exact show edge K hij _ ∈ Uᶜ by rw [edge_one]; exact fun hh => hv hh rfl
  · intro x; exact em _

end Five

namespace Five
open Set Topology TopologicalSpace

open OMA.S_mo_446994

variable {K : Set Strip} {i j k l : V} {p q : Strip}

lemma wire_pos (h : i < j) (ht : p.2 ∈ Ioo (0:ℝ) 1) :
    0 < wire i j p (.inl i) ∧ 0 < wire i j p (.inl j) := by
  simp [wire,h.ne',ht.1,ht.2]

lemma identify (h : i < j) (ht : p.2 ∈ Ioo (0:ℝ) 1)
    (he : wire i j p = wire i j q) : p = q := by
  have he' : p.2 = q.2 := by simpa [wire,h.ne'] using congrFun he (.inl j)
  apply Prod.ext _ he'
  funext n
  have hp : 0 < min p.2 (1-p.2) := lt_min ht.1 (sub_pos.mpr ht.2)
  have he'' := congrFun he (.inr n)
  simp only [wire,← he'] at he''
  cases h1 : p.1 n <;> cases h2 : q.1 n <;> simp [h1,h2] at he'' ⊢
  · exact hp.ne he''
  · exact hp.ne' he''

lemma represent (h : i < j) {x : E} (hx : x ∈ space K)
    (hi : 0 < x (.inl i)) (hj : 0 < x (.inl j)) :
    ∃ p ∈ K, p.2 ∈ Ioo (0:ℝ) 1 ∧ x = wire i j p := by
  rcases hx with ⟨v,rfl⟩|⟨k,l,hl,p,hp,rfl⟩
  · by_cases he : i = v
    · simp [pole, show j ≠ v from he ▸ h.ne'] at hj
    · simp [pole,he] at hi
  have hk (v : V) (hv : 0 < wire k l p (.inl v)) : v = k ∨ v = l := by
    by_contra! hh
    simp [wire,hh.1,hh.2] at hv
  have e1 := hk i hi
  have e2 := hk j hj
  have hi' := h.ne
  have hl' := hl.ne
  have bad : ¬ (i = l ∧ j = k) := by rintro ⟨rfl,rfl⟩; exact (lt_asymm h hl)
  obtain rfl : k = i := by grind
  obtain rfl : l = j := by grind
  simp [wire,h.ne'] at hi hj
  refine ⟨p,?_,⟨hj,hi⟩,rfl⟩
  rcases hp.2 with he|he|he
  · exact (hj.ne' he).elim
  · exact (hi.ne he).elim
  · exact he.1

lemma cylinder {c : Code} {U : Set Code} (h : IsOpen U) (hc : c ∈ U) :
    ∃ A : Set Code, IsClopen A ∧ c ∈ A ∧ A ⊆ U := by
  obtain ⟨I,u,hi,hu⟩ := isOpen_pi_iff.mp h c hc
  refine ⟨⋂ i ∈ I, (fun d : Code => d i) ⁻¹' u i,?_,?_,?_⟩
  · exact isClopen_biInter_finset fun i _ =>
      (show IsClopen (u i) from ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage
        (continuous_apply i)
  · exact mem_iInter₂.mpr fun i h' => (hi i h').2
  · exact fun d hd => hu (fun i hi => mem_iInter₂.mp hd i hi)

lemma thin_box (hK : IsClosed K) {c : Code} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hthin : Thin K c) {U : Set Strip} (hu : IsOpen U) (hm : (c,t) ∈ U) :
    ∃ O D : Set Strip, IsOpen O ∧ IsCompact D ∧ (c,t) ∈ O ∧ O ⊆ D ∧ D ⊆ U ∧
      (∀ p ∈ D, p.2 ∈ Ioo (0:ℝ) 1) ∧ K ∩ D ⊆ O := by
  obtain ⟨A,W,ha,hw,hc,ht',hs⟩ := isOpen_prod_iff.mp hu c t hm
  obtain ⟨l,r,⟨hl,hr⟩,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hw.inter isOpen_Ioo).mem_nhds (show t ∈ W ∩ Ioo (0:ℝ) 1 from ⟨ht',ht⟩))
  obtain ⟨u,hui,hlu,hut⟩ := exists_irrational_btwn hl
  obtain ⟨v,hvi,htv,hvr⟩ := exists_irrational_btwn hr
  have aux (w : ℝ) (hw : Irrational w) (hm : w ∈ Ioo l r) :
      ∃ V : Set Code, IsClopen V ∧ c ∈ V ∧ ∀ d ∈ V, (d,w) ∉ K := by
    have hc' : (c,w) ∉ K := fun h => hthin w (hb hm).2 h hw
    exact cylinder (hK.isOpen_compl.preimage
      (show Continuous (fun d : Code => (d,w)) by fun_prop)) hc'
  obtain ⟨L,hL,hcL,hL'⟩ := aux u hui ⟨hlu,hut.trans hr⟩
  obtain ⟨R,hR,hcR,hR'⟩ := aux v hvi ⟨hl.trans htv,hvr⟩
  obtain ⟨D,hD,hcD,hd⟩ := cylinder ha hc
  let V := D ∩ L ∩ R
  have hV : IsClopen V := (hD.inter hL).inter hR
  have inc : Icc u v ⊆ Ioo l r := fun w h => ⟨hlu.trans_le h.1,h.2.trans_lt hvr⟩
  refine ⟨V ×ˢ Ioo u v,V ×ˢ Icc u v,hV.isOpen.prod isOpen_Ioo,
    hV.isClosed.isCompact.prod isCompact_Icc,⟨⟨⟨hcD,hcL⟩,hcR⟩,hut,htv⟩,
    fun _ h => ⟨h.1,Ioo_subset_Icc_self h.2⟩,
    fun _ h => hs ⟨hd h.1.1.1,(hb (inc h.2)).1⟩,fun _ h => (hb (inc h.2)).2,?_⟩
  rintro ⟨d,w⟩ ⟨h,⟨⟨hd0,h1⟩,h2⟩,h3,h4⟩
  change u ≤ w at h3
  change w ≤ v at h4
  exact ⟨⟨⟨hd0,h1⟩,h2⟩,h3.lt_of_ne (by rintro rfl; exact hL' d h1 h),
    h4.lt_of_ne (by rintro rfl; exact hR' d h2 h)⟩

lemma local_zero (hK : Universal K) (h : i < j)
    (ht : p.2 ∈ Ioo (0:ℝ) 1) (hk : p ∈ K) (htn : Thin K p.1)
    (x : space K) (he : x.val = wire i j p) : ZeroDimensionalAt x := by
  intro U hu hx
  obtain ⟨O,ho,rfl⟩ := isOpen_induced_iff.mp hu
  have hm : wire i j p ∈ O := he ▸ (show x.val ∈ O from hx)
  obtain ⟨A,D,ha,hd,hp,had,hsub,ht',hd'⟩ := thin_box hK.1 (c := p.1)
    ht htn (ho.preimage (wire_cont i j)) hm
  let C := wire i j '' (K ∩ D)
  have hc : IsClosed C :=
    ((hd.inter_left hK.1).image (wire_cont i j)).isClosed
  let F : Set Strip := (univ : Set Code) ×ˢ Icc (0:ℝ) 1
  have hF : IsCompact F := isCompact_univ.prod isCompact_Icc
  let W := {y : E | 0 < y (.inl i)} ∩ {y : E | 0 < y (.inl j)} ∩
    (wire i j '' (F \ A))ᶜ
  have hw : IsOpen W :=
    ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt continuous_const (continuous_apply _))).inter
        ((hF.diff ha).image (wire_cont i j)).isClosed.isOpen_compl
  have eq : (Subtype.val : space K → E) ⁻¹' C = Subtype.val ⁻¹' W := by
    ext y
    change y.val ∈ C ↔ y.val ∈ W
    constructor
    · rintro ⟨q,hq,he'⟩
      rw [← he']
      have tq := ht' q hq.2
      refine ⟨wire_pos h tq,?_⟩
      rintro ⟨u,hu',eu⟩
      have hh := identify h tq eu.symm
      exact hu'.2 (hh ▸ hd' hq)
    · rintro ⟨⟨hi,hj⟩,hne⟩
      obtain ⟨q,hq,tq,eq⟩ := represent h y.property hi hj
      have hA : q ∈ A := by
        by_contra hn
        exact hne ⟨q,⟨⟨trivial,Ioo_subset_Icc_self tq⟩,hn⟩,eq.symm⟩
      exact ⟨q,⟨hq,had hA⟩,eq.symm⟩
  refine ⟨Subtype.val ⁻¹' C,⟨hc.preimage continuous_subtype_val,
    by rw [eq]; exact hw.preimage continuous_subtype_val⟩,⟨p,⟨hk,had hp⟩,he.symm⟩,?_⟩
  intro y hy
  obtain ⟨q,hq,hq'⟩ := (show y.val ∈ C from hy)
  change y.val ∈ O
  exact hq' ▸ (show wire i j q ∈ O from hsub hq.2)

lemma weak (hK : Universal K) : WeaklyOneDimensional (space K) := by
  refine ⟨boundary_basis K,no_clopen hK,?_⟩
  apply good_basis _ (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  rintro ⟨x,hx⟩
  change good x.val
  rcases x.property with ⟨i,he⟩|⟨i,j,h,p,hp,he⟩
  · rw [he]; exact pole_good i
  rw [he]
  rcases p with ⟨c,t⟩
  rcases hp.2 with he0|he1|⟨hk,hir|hthin⟩
  · change t = 0 at he0
    rw [he0,wire_zero]; exact pole_good i
  · change t = 1 at he1
    rw [he1,wire_one h]; exact pole_good j
  · exact wire_good i j _ hir
  rcases hp.1.1.eq_or_lt with he0|h0
  · change 0 = t at he0
    rw [← he0,wire_zero]; exact pole_good i
  rcases hp.1.2.eq_or_lt with he1|h1
  · change t = 1 at he1
    rw [he1,wire_one h]; exact pole_good j
  exact (hx (local_zero hK h ⟨h0,h1⟩ hk hthin x he)).elim

end Five

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446994.main) := by
  intro h
  obtain ⟨K,hK⟩ := Five.universal
  obtain ⟨f,hf⟩ := h (Five.space K) (Five.weak hK)
  exact Five.no_plane hK _ (Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding.comp hf)
