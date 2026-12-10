import OMAStatements.S_mo_446791
import Mathlib

-- Credit: @bufoproover for the two-orientation construction and its coordinate uniqueness lemmas, from
-- https://github.com/lefttosolve2/open-math-agents/blob/a43ec0eab248c1afea12dfe3a05da28bb82bde73/proofs/mo-446791.lean
-- We amplify that finite construction on fresh, pairwise coprime factors.

namespace TrapezoidProduct

section
variable {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]

abbrev X (g : R × S × T) := g.1 = 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 ≠ 0
abbrev Y (g : R × S × T) := g.1 ≠ 0 ∧ g.2.1 = 0 ∧ g.2.2 ≠ 0
abbrev Z (g : R × S × T) := g.1 ≠ 0 ∧ g.2.1 ≠ 0 ∧ g.2.2 = 0
abbrev PA (g : R × S × T) := Z g ∨ X g
abbrev PB (g : R × S × T) := X g ∨ Y g
abbrev PC (g : R × S × T) := Y g ∨ Z g

lemma shape {a b c : R × S × T} (ha : PA a) (hb : PB b) (hc : PC c)
    (hs : a + b + c = 0) : (Z a ∧ X b ∧ Y c) ∨ (X a ∧ Y b ∧ Z c) := by
  have h₁ : a.1 + b.1 + c.1 = 0 := congrArg Prod.fst hs
  have h₂ : a.2.1 + b.2.1 + c.2.1 = 0 := congrArg (fun g => g.2.1) hs
  have h₃ : a.2.2 + b.2.2 + c.2.2 = 0 := congrArg (fun g => g.2.2) hs
  rcases ha with ⟨a1,a2,a3⟩ | ⟨a1,a2,a3⟩ <;>
    rcases hb with ⟨b1,b2,b3⟩ | ⟨b1,b2,b3⟩ <;>
    rcases hc with ⟨c1,c2,c3⟩ | ⟨c1,c2,c3⟩ <;> simp_all [X, Y, Z]

lemma mixed {a' b' a b c : R × S × T} (ha' : PA a') (hb' : PB b')
    (ha : PA a) (hb : PB b) (hc : PC c)
    (h : a' + b + c = 0) (k : a + b' + c = 0) :
    (Z a' ∧ Z a ∧ X b ∧ Y c) ∨ (X a' ∧ X a ∧ Y b ∧ Z c) := by
  rcases shape ha' hb hc h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
    rcases shape ha hb' hc k with ⟨k₁,k₂,k₃⟩ | ⟨k₁,k₂,k₃⟩ <;>
    simp_all [X, Y, Z]

lemma cancelCoord {D : Type} [AddCommGroup D] {a' b' a b c u v w : D}
    (h : a' + b + c = 0) (k : a + b' + c = 0)
    (h' : a' + v + w = 0) (k' : u + b' + w = 0)
    (hz : (a = 0 ∧ u = 0) ∨ (b = 0 ∧ v = 0) ∨ (c = 0 ∧ w = 0)) : c = w := by
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact add_left_cancel ((by simpa only [zero_add] using k.trans k'.symm) : b' + c = b' + w)
  · exact add_left_cancel ((by simpa only [add_zero] using h.trans h'.symm) : a' + c = a' + w)
  · rfl

lemma cross {a' b' a b c u v w : R × S × T} (ha' : PA a') (hb' : PB b')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a' + b + c = 0) (k : a + b' + c = 0)
    (h' : a' + v + w = 0) (k' : u + b' + w = 0) : (a,b,c) = (u,v,w) := by
  have zeros : ((a.1 = 0 ∧ u.1 = 0) ∨ (b.1 = 0 ∧ v.1 = 0) ∨ (c.1 = 0 ∧ w.1 = 0)) ∧
      ((a.2.1 = 0 ∧ u.2.1 = 0) ∨ (b.2.1 = 0 ∧ v.2.1 = 0) ∨ (c.2.1 = 0 ∧ w.2.1 = 0)) ∧
      ((a.2.2 = 0 ∧ u.2.2 = 0) ∨ (b.2.2 = 0 ∧ v.2.2 = 0) ∨ (c.2.2 = 0 ∧ w.2.2 = 0)) := by
    rcases mixed ha' hb' ha hb hc h k with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩ <;>
      rcases mixed ha' hb' hu hv hw h' k' with ⟨p',q',r',s'⟩ | ⟨p',q',r',s'⟩ <;>
      simp_all [X, Y, Z]
  have hcw : c = w := Prod.ext
    (cancelCoord (congrArg Prod.fst h) (congrArg Prod.fst k) (congrArg Prod.fst h')
      (congrArg Prod.fst k') zeros.1)
    (Prod.ext
      (cancelCoord (congrArg (fun g => g.2.1) h) (congrArg (fun g => g.2.1) k)
        (congrArg (fun g => g.2.1) h') (congrArg (fun g => g.2.1) k') zeros.2.1)
      (cancelCoord (congrArg (fun g => g.2.2) h) (congrArg (fun g => g.2.2) k)
        (congrArg (fun g => g.2.2) h') (congrArg (fun g => g.2.2) k') zeros.2.2))
  subst w
  have hav : a = u := add_right_cancel (add_right_cancel (k.trans k'.symm))
  have hbv : b = v := add_left_cancel (add_right_cancel (h.trans h'.symm))
  rw [hav, hbv]

def rot : (R × S × T) ≃+ (S × T × R) where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma rotPat (g : R × S × T) :
    (PB g → PA (rot g)) ∧ (PC g → PB (rot g)) ∧ (PA g → PC (rot g)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rintro (⟨i,j,k⟩ | ⟨i,j,k⟩); exact Or.inl ⟨j,k,i⟩; exact Or.inr ⟨j,k,i⟩)

lemma rotEq {a b c : R × S × T} (h : a + b + c = 0) : rot b + rot c + rot a = 0 := by
  rw [← map_add, ← map_add, show b + c + a = a + b + c by ac_rfl, h, map_zero]

lemma unrotate {a b c u v w : R × S × T}
    (h : (rot b,rot c,rot a) = (rot v,rot w,rot u)) : (a,b,c) = (u,v,w) :=
  congrArg (fun p : (S × T × R) × (S × T × R) × (S × T × R) =>
    (rot.symm p.2.2, rot.symm p.1, rot.symm p.2.1)) h

lemma crossBC {b' c' a b c u v w : R × S × T} (hb' : PB b') (hc' : PC c')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a + b' + c = 0) (k : a + b + c' = 0)
    (h' : u + b' + w = 0) (k' : u + v + c' = 0) : (a,b,c) = (u,v,w) :=
  unrotate (cross ((rotPat b').1 hb') ((rotPat c').2.1 hc')
    ((rotPat b).1 hb) ((rotPat c).2.1 hc) ((rotPat a).2.2 ha)
    ((rotPat v).1 hv) ((rotPat w).2.1 hw) ((rotPat u).2.2 hu)
    (rotEq h) (rotEq k) (rotEq h') (rotEq k'))

lemma crossAC {a' c' a b c u v w : R × S × T} (ha' : PA a') (hc' : PC c')
    (ha : PA a) (hb : PB b) (hc : PC c) (hu : PA u) (hv : PB v) (hw : PC w)
    (h : a' + b + c = 0) (k : a + b + c' = 0)
    (h' : a' + v + w = 0) (k' : u + v + c' = 0) : (a,b,c) = (u,v,w) :=
  unrotate (crossBC ((rotPat c').2.1 hc') ((rotPat a').2.2 ha')
    ((rotPat b).1 hb) ((rotPat c).2.1 hc) ((rotPat a).2.2 ha)
    ((rotPat v).1 hv) ((rotPat w).2.1 hw) ((rotPat u).2.2 hu)
    (rotEq k) (rotEq h) (rotEq k') (rotEq h'))

end

section General

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def Link (P Q R : G → Prop) (a' b' c : G) : Prop :=
  R c ∧ (∃ a, P a ∧ a+b'+c=0) ∧ (∃ b, Q b ∧ a'+b+c=0)

def Sep (P Q R : G → Prop) : Prop :=
  ∀ ⦃a' b' c w⦄, P a' → Q b' → Link P Q R a' b' c → Link P Q R a' b' w → c=w

lemma link_map {P Q R : G → Prop} {A B C : H → Prop} (f : G →+ H)
    (pa : ∀ x, P x → A (f x)) (qb : ∀ x, Q x → B (f x)) (rc : ∀ x, R x → C (f x))
    {i j k} (h : Link P Q R i j k) : Link A B C (f i) (f j) (f k) := by
  obtain ⟨hc,⟨a,ha,ea⟩,b,hb,eb⟩ := h
  exact ⟨rc _ hc,⟨f a,pa _ ha, by rw [← map_add, ← map_add, ea, map_zero]⟩,
    f b,qb _ hb, by rw [← map_add, ← map_add, eb, map_zero]⟩

def both (P : G → Prop) (A : H → Prop) (x : G × H) : Prop := P x.1 ∧ A x.2

lemma sep_both {P Q R : G → Prop} {A B C : H → Prop} (h : Sep P Q R) (h' : Sep A B C) :
    Sep (both P A) (both Q B) (both R C) := by
  intro i j k l hi hj hk hl
  have fst := fun {v} (hv : Link (both P A) (both Q B) (both R C) i j v) =>
    link_map (AddMonoidHom.fst G H) (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx => hx.1) hv
  have snd := fun {v} (hv : Link (both P A) (both Q B) (both R C) i j v) =>
    link_map (AddMonoidHom.snd G H) (fun _ hx => hx.2) (fun _ hx => hx.2) (fun _ hx => hx.2) hv
  exact Prod.ext (h hi.1 hj.1 (fst hk) (fst hl)) (h' hi.2 hj.2 (snd hk) (snd hl))

lemma sep_pull {P Q R : H → Prop} (e : G ≃+ H) (h : Sep P Q R) :
    Sep (P ∘ e) (Q ∘ e) (R ∘ e) := by
  intro i j k l hi hj hk hl
  exact e.injective (h hi hj (link_map (A := P) (B := Q) (C := R) e.toAddMonoidHom (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) hk)
    (link_map (A := P) (B := Q) (C := R) e.toAddMonoidHom (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) hl))

structure Family (G W : Type) [AddCommGroup G] where
  A : G → Prop
  B : G → Prop
  C : G → Prop
  ab : Sep A B C
  bc : Sep B C A
  ca : Sep C A B
  edge : W → G × G × G
  inj : Function.Injective edge
  valid : ∀ w, let t := edge w
               A t.1 ∧ B t.2.1 ∧ C t.2.2 ∧ t.1+t.2.1+t.2.2=0

variable {U V : Type}

def joinEdges (x : G × G × G) (y : H × H × H) : (G × H) × (G × H) × (G × H) :=
  ((x.1,y.1),(x.2.1,y.2.1),(x.2.2,y.2.2))

def Family.prod (a : Family G U) (b : Family H V) : Family (G × H) (U × V) where
  A := both a.A b.A
  B := both a.B b.B
  C := both a.C b.C
  ab := sep_both a.ab b.ab
  bc := sep_both a.bc b.bc
  ca := sep_both a.ca b.ca
  edge t := joinEdges (a.edge t.1) (b.edge t.2)
  inj := by
    intro x y he
    exact Prod.ext (a.inj (congrArg (fun t => (t.1.1,t.2.1.1,t.2.2.1)) he))
      (b.inj (congrArg (fun t => (t.1.2,t.2.1.2,t.2.2.2)) he))
  valid := by
    intro w
    obtain ⟨ha,hb,hc,he⟩ := a.valid w.1
    obtain ⟨ia,ib,ic,ie⟩ := b.valid w.2
    exact ⟨⟨ha,ia⟩,⟨hb,ib⟩,⟨hc,ic⟩,Prod.ext he ie⟩

def Family.pull (e : G ≃+ H) (a : Family H U) : Family G U where
  A := a.A ∘ e
  B := a.B ∘ e
  C := a.C ∘ e
  ab := sep_pull e a.ab
  bc := sep_pull e a.bc
  ca := sep_pull e a.ca
  edge t := (e.symm (a.edge t).1,e.symm (a.edge t).2.1,e.symm (a.edge t).2.2)
  inj := by
    intro x y he
    apply a.inj
    simpa using congrArg (fun t : G × G × G => (e t.1,e t.2.1,e t.2.2)) he
  valid := by
    intro w
    obtain ⟨ha,hb,hc,he⟩ := a.valid w
    simpa [Function.comp_def, ← map_add, he] using And.intro ha (And.intro hb (And.intro hc
      (show e.symm ((a.edge w).1+(a.edge w).2.1+(a.edge w).2.2)=0 by rw [he,map_zero])))

end General

section Atom

variable {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]

lemma sepAB : Sep (@PA R S T _ _ _) PB PC := by
  rintro a' b' c w ha' hb' ⟨hc,⟨a,ha,ea⟩,b,hb,eb⟩ ⟨hw,⟨u,hu,eu⟩,v,hv,ev⟩
  exact congrArg (fun t => t.2.2) (cross ha' hb' ha hb hc hu hv hw eb ea ev eu)

lemma sepBC : Sep (@PB R S T _ _ _) PC PA := by
  rintro b' c' a u hb' hc' ⟨ha,⟨b,hb,eb⟩,c,hc,ec⟩ ⟨hu,⟨v,hv,ev⟩,w,hw,ew⟩
  apply congrArg Prod.fst (crossBC hb' hc' ha hb hc hu hv hw ?_ ?_ ?_ ?_)
  all_goals first | assumption | solve | simpa only [add_comm,add_left_comm,add_assoc] using ec
                                       | simpa only [add_comm,add_left_comm,add_assoc] using eb
                                       | simpa only [add_comm,add_left_comm,add_assoc] using ew
                                       | simpa only [add_comm,add_left_comm,add_assoc] using ev

lemma sepCA : Sep (@PC R S T _ _ _) PA PB := by
  rintro c' a' b v hc' ha' ⟨hb,⟨c,hc,ec⟩,a,ha,ea⟩ ⟨hv,⟨w,hw,ew⟩,u,hu,eu⟩
  apply congrArg (fun t => t.2.1) (crossAC ha' hc' ha hb hc hu hv hw ?_ ?_ ?_ ?_)
  all_goals first | assumption | solve | simpa only [add_comm,add_left_comm,add_assoc] using ec
                                       | simpa only [add_comm,add_left_comm,add_assoc] using ea
                                       | simpa only [add_comm,add_left_comm,add_assoc] using ew
                                       | simpa only [add_comm,add_left_comm,add_assoc] using eu

abbrev Nonzero (D : Type) [Zero D] := {x : D // x ≠ 0}
abbrev Ticket (R S T : Type) [Zero R] [Zero S] [Zero T] :=
  (Nonzero R × Nonzero S × Nonzero T) × Bool

def atomEdge (p : Ticket R S T) : (R × S × T) × (R × S × T) × (R × S × T) :=
  let x := p.1.1.val
  let y := p.1.2.1.val
  let z := p.1.2.2.val
  if p.2 then ((0,y,-z),(-x,0,z),(x,-y,0))
  else ((-x,y,0),(0,-y,z),(x,0,-z))

noncomputable def readAtom (t : (R × S × T) × (R × S × T) × (R × S × T)) :
    (R × S × T) × Bool := by
  classical exact ((t.2.2.1,t.1.2.1,t.2.1.2.2),decide (t.1.1=0))

lemma atomRecover (p : Ticket R S T) :
    readAtom (atomEdge p) = ((p.1.1.val,p.1.2.1.val,p.1.2.2.val),p.2) := by
  classical
  rcases p with ⟨⟨x,y,z⟩,i⟩
  cases i <;> simp [readAtom,atomEdge,x.property]

def atom : Family (R × S × T) (Ticket R S T) where
  A := PA
  B := PB
  C := PC
  ab := sepAB
  bc := sepBC
  ca := sepCA
  edge := atomEdge
  inj := by
    rintro ⟨⟨x,y,z⟩,b⟩ ⟨⟨u,v,w⟩,c⟩ h
    have e := congrArg readAtom h
    rw [atomRecover,atomRecover] at e
    simpa [Prod.ext_iff, Subtype.ext_iff] using e
  valid := by
    rintro ⟨⟨x,y,z⟩,b⟩
    cases b <;> simp [atomEdge,PA,PB,PC,X,Y,Z,x.property,y.property,z.property,Prod.ext_iff]

end Atom

lemma cardNZ (p : ℕ) [NeZero p] : Fintype.card (Nonzero (ZMod p)) = p-1 := by
  classical
  simp [Nonzero, Fintype.card_subtype_compl, ZMod.card]

def oneFamily : Family (ZMod 1) Unit where
  A := fun _ => True
  B := fun _ => True
  C := fun _ => True
  ab := by intro i j k l _ _ _ _; exact Subsingleton.elim _ _
  bc := by intro i j k l _ _ _ _; exact Subsingleton.elim _ _
  ca := by intro i j k l _ _ _ _; exact Subsingleton.elim _ _
  edge := fun _ => (0,0,0)
  inj := fun _ _ _ => Subsingleton.elim _ _
  valid := by simp

lemma fresh (n : ℕ) (hn : 0 < n) :
    ∃ p q r : ℕ, 16 ≤ p ∧ 16 ≤ q ∧ 16 ≤ r ∧
      n.Coprime (p*(q*r)) ∧ p.Coprime (q*r) ∧ q.Coprime r := by
  let p := 16*n+1
  let q := 16*(n*p)+1
  let r := 16*(n*p*q)+1
  have hp : 16 ≤ p := by dsimp [p]; omega
  have hq : 16 ≤ q := by dsimp [q]; nlinarith
  have hr : 16 ≤ r := by dsimp [r]; nlinarith [Nat.mul_pos hn (by omega : 0 < p),Nat.mul_le_mul (by omega : 1 ≤ n*p) hq]
  have np : n.Coprime p := (Nat.coprime_mul_right_add_right _ _ _).2 (by simp)
  have nq : (n*p).Coprime q := (Nat.coprime_mul_right_add_right _ _ _).2 (by simp)
  have nr : (n*p*q).Coprime r := (Nat.coprime_mul_right_add_right _ _ _).2 (by simp)
  rw [Nat.coprime_mul_iff_left] at nq
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at nr
  exact ⟨p,q,r,hp,hq,hr,np.mul_right (nq.1.mul_right nr.1.1),nq.2.mul_right nr.1.2,nr.2⟩

lemma ticket_bound (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hp : 16 ≤ p) (hq : 16 ≤ q) (hr : 16 ≤ r) :
    3*(p*(q*r)) ≤ 2*Fintype.card (Ticket (ZMod p) (ZMod q) (ZMod r)) := by
  simp only [Ticket,Fintype.card_prod,cardNZ,Fintype.card_bool]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [show ∀ x : ℕ, 16+x-1=15+x by omega]
  ring_nf
  omega

theorem grow (k : ℕ) : ∃ n : ℕ, 0 < n ∧ ∃ (W : Type) (fw : Fintype W),
    Nonempty (Family (ZMod n) W) ∧ (k+2)*n ≤ 2*@Fintype.card W fw := by
  induction k with
  | zero => exact ⟨1,by decide,Unit,inferInstance,⟨oneFamily⟩,by decide⟩
  | succ k ih =>
    obtain ⟨n,hn,W,fw,⟨a⟩,hc⟩ := ih
    let : Fintype W := fw
    obtain ⟨p,q,r,hp,hq,hr,h0,h1,h2⟩ := fresh n hn
    let : NeZero p := ⟨by omega⟩
    let : NeZero q := ⟨by omega⟩
    let : NeZero r := ⟨by omega⟩
    let e := (ZMod.chineseRemainder h0).trans
      (RingEquiv.prodCongr (RingEquiv.refl _) ((ZMod.chineseRemainder h1).trans
        (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.chineseRemainder h2))))
    let T := Ticket (ZMod p) (ZMod q) (ZMod r)
    refine ⟨n*(p*(q*r)),by positivity,W × T,inferInstance,
      ⟨(a.prod atom).pull e.toAddEquiv⟩,?_⟩
    rw [Fintype.card_prod]
    have hb : 3*(p*(q*r)) ≤ 2*Fintype.card T := ticket_bound _ _ _ hp hq hr
    have hh := Nat.mul_le_mul hc hb
    nlinarith [Nat.zero_le (k*n*p*q*r)]

end TrapezoidProduct
namespace TrapezoidProduct

noncomputable def points {G : Type} [Fintype G] (P : G → Prop) : Finset G := by
  classical exact Finset.univ.filter P

@[simp] lemma mem_points {G : Type} [Fintype G] {P : G → Prop} {x : G} :
    x ∈ points P ↔ P x := by classical simp [points]

lemma intersections {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P Q R : G → Prop} (h : Sep P Q R) {i j : G} (hi : P i) (hj : Q j) :
    (((points P).image (· + j) ∩ (points Q).image (· + i)) ∩
      (points R).image (fun c => -c)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_inter,Finset.mem_image,mem_points] at hx hy
  obtain ⟨⟨⟨a,ha,ea⟩,b,hb,eb⟩,c,hc,ec⟩ := hx
  obtain ⟨⟨⟨u,hu,eu⟩,v,hv,ev⟩,w,hw,ew⟩ := hy
  have K : c=w := h hi hj
    ⟨hc,⟨a,ha,by rw [ea,←ec,neg_add_cancel]⟩,b,hb,by rw [add_comm i b,eb,←ec,neg_add_cancel]⟩
    ⟨hw,⟨u,hu,by rw [eu,←ew,neg_add_cancel]⟩,v,hv,by rw [add_comm i v,ev,←ew,neg_add_cancel]⟩
  rw [←ec,←ew,K]

open OMA.S_mo_446791

lemma admissible {n : ℕ} [NeZero n] {W : Type} (a : Family (ZMod n) W) :
    Admissible n (points a.A) (points a.B) (points a.C) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    exact intersections a.ab (mem_points.mp hi) (mem_points.mp hj)
  · intro i hi j hj
    simpa only [Finset.inter_comm,Finset.inter_left_comm,Finset.inter_assoc] using
      intersections a.ca (mem_points.mp hj) (mem_points.mp hi)
  · intro i hi j hj
    simpa only [Finset.inter_comm,Finset.inter_left_comm,Finset.inter_assoc] using
      intersections a.bc (mem_points.mp hi) (mem_points.mp hj)

lemma enough {n : ℕ} [NeZero n] {W : Type} [Fintype W] (a : Family (ZMod n) W) :
    Fintype.card W ≤ numSolutions n (points a.A) (points a.B) (points a.C) := by
  classical
  change (Finset.univ : Finset W).card ≤ _
  apply Finset.card_le_card_of_injOn a.edge
  · intro w _
    have hv := a.valid w
    simpa [numSolutions,Finset.mem_product,and_assoc] using hv
  · exact a.inj.injOn

end TrapezoidProduct

open TrapezoidProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446791.main) := by
  rintro ⟨K,hK⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (2*K)
  obtain ⟨n,hn,W,fw,⟨a⟩,hg⟩ := grow k
  let : Fintype W := fw
  let : NeZero n := ⟨by omega⟩
  have hu := hK n hn _ _ _ (admissible a)
  have he : (Fintype.card W : ℝ) ≤ _ := Nat.cast_le.mpr (enough a)
  have hg' : ((k:ℝ)+2)*n ≤ 2*(Fintype.card W:ℝ) := by exact_mod_cast hg
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  nlinarith [mul_lt_mul_of_pos_right hk hn']
