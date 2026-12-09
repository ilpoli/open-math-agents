import Mathlib
import OMAStatements.S_oeis_a386885

namespace Shadow

open OMA.S_oeis_a386885 Function

def shortcut (x : ℤ) := if x % 2 = 0 then -(x/2) else -((3*x+1)/2)

def pairStep (n : ℕ) :=
  match n%4 with
  | 0 => n/4
  | 1 | 2 => 3*(n/4)+1
  | _ => 9*(n/4)+7

def normalized (m : ℕ) :=
  match m%4 with
  | 0 => 3*(m/4)
  | 1 => m/4
  | 2 => 9*(m/4)+5
  | _ => 3*(m/4)+2

def exponent (n : ℕ) :=
  match n%4 with
  | 0 => 0
  | 1 | 2 => 1
  | _ => 2

theorem jump (x : ℤ) : ∃ t : ℕ, step^[t] x = shortcut x := by
  by_cases even : x%2=0
  · exact ⟨1,by simp [step,shortcut,even]⟩
  · refine ⟨2,?_⟩
    change step (step x) = _
    simp [step,shortcut,even,show (3*x+1)%2=0 by omega]

theorem pair_formula (n : ℕ) : shortcut (shortcut n) = (pairStep n : ℕ) := by
  obtain ⟨q,r,hr,h⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4*q+r :=
    ⟨n/4,n%4,Nat.mod_lt _ (by decide),by omega⟩
  subst n
  interval_cases r <;> simp [shortcut,pairStep,Nat.add_mod,Nat.mul_add_div] <;>
    split_ifs <;> omega

theorem coordinates (m : ℕ) : pairStep (3*m+1) = 3*normalized m+1 := by
  obtain ⟨q,r,hr,h⟩ : ∃ q r : ℕ, r < 4 ∧ m=4*q+r :=
    ⟨m/4,m%4,Nat.mod_lt _ (by decide),by omega⟩
  subst m
  interval_cases r
  · rw [normalized,pairStep,show (4*q+0)%4=0 by omega, show (3*(4*q+0)+1)%4=1 by omega]
    rw [show (4*q+0)/4=q by omega,show (3*(4*q+0)+1)/4=3*q+0 by omega]
    change 3*(3*q+0)+1=3*(3*q)+1
    ring
  · rw [normalized,pairStep,show (4*q+1)%4=1 by omega, show (3*(4*q+1)+1)%4=0 by omega]
    rw [show (4*q+1)/4=q by omega,show (3*(4*q+1)+1)/4=3*q+1 by omega]
    change 3*q+1=3*q+1
    ring
  · rw [normalized,pairStep,show (4*q+2)%4=2 by omega, show (3*(4*q+2)+1)%4=3 by omega]
    rw [show (4*q+2)/4=q by omega,show (3*(4*q+2)+1)/4=3*q+1 by omega]
    change 9*(3*q+1)+7=3*(9*q+5)+1
    ring
  · rw [normalized,pairStep,show (4*q+3)%4=3 by omega, show (3*(4*q+3)+1)%4=2 by omega]
    rw [show (4*q+3)/4=q by omega,show (3*(4*q+3)+1)/4=3*q+2 by omega]
    change 3*(3*q+2)+1=3*(3*q+2)+1
    ring

theorem paired_path (t n : ℕ) : ∃ j : ℕ, step^[j] (n:ℤ) = ((pairStep^[t] n : ℕ) : ℤ) := by
  induction t generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨a,ha⟩ := jump (n:ℤ)
    obtain ⟨b,hb⟩ := jump (shortcut n)
    obtain ⟨c,hc⟩ := ih (pairStep n)
    refine ⟨c+(b+a),?_⟩
    rw [iterate_add_apply,iterate_add_apply,ha,hb,pair_formula,hc,iterate_succ_apply]

theorem normalized_path {m t : ℕ} (hit : normalized^[t] m = 0) :
    ∃ j : ℕ, step^[j] ((3*m+1:ℕ):ℤ) = 1 := by
  have changeCoords : ∀ s m : ℕ, pairStep^[s] (3*m+1) = 3*(normalized^[s] m)+1 := by
    intro s
    induction s with
    | zero => intro m; rfl
    | succ s ih => intro m; simp only [iterate_succ_apply,coordinates,ih]
  obtain ⟨j,hj⟩ := paired_path t (3*m+1)
  exact ⟨j, by simpa [changeCoords,hit] using hj⟩

/-- Lift the finite verification on normalized nonnegative coordinates to
both signs of the original map. -/
theorem signed_range {R L : ℕ} (size : 9*L+1 ≤ 4*(3*R+1))
    (checked : ∀ m ≤ R, ∃ t, normalized^[t] m=0) :
    ∀ x : ℤ, x ≠ 0 → x.natAbs ≤ L → ∃ j, step^[j] x=1 := by
  have reached {y : ℤ} (hy : 0 < y) (hy3 : y%3=1) (bound : y ≤ 3*(R:ℤ)+1) :
      ∃ j, step^[j] y=1 := by
    let m := (y/3).toNat
    have eq : y=3*(m:ℤ)+1 := by dsimp [m]; omega
    obtain ⟨t,hit⟩ := checked m (by omega)
    obtain ⟨j,hj⟩ := normalized_path hit
    exact ⟨j,by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← eq] using hj⟩
  have next {x y : ℤ} (h : shortcut x=y) (converges : ∃ t, step^[t] y=1) :
      ∃ j, step^[j] x=1 := by
    obtain ⟨u,hu⟩ := jump x
    obtain ⟨t,ht⟩ := converges
    exact ⟨t+u,by rw [iterate_add_apply,hu,h,ht]⟩
  intro x hx hxL
  generalize he : x.natAbs = k at hxL
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have abs : -(L:ℤ) ≤ x ∧ x ≤ L := by omega
    have cap : 9*(L:ℤ)+1 ≤ 4*(3*(R:ℤ)+1) := by exact_mod_cast size
    by_cases even : x%2=0
    · have eq : shortcut x = -(x/2) := by simp [shortcut,even]
      apply next eq
      apply ih (-(x/2)).natAbs (by omega) (-(x/2)) <;> omega
    · by_cases neg : x<0
      · apply next (y := shortcut x) rfl
        apply reached <;> simp [shortcut,even] <;> omega
      · have xp : x=((x.toNat:ℕ):ℤ) := by omega
        have pair := pair_formula x.toNat
        rw [← xp] at pair
        apply next rfl
        apply next pair
        apply reached
        all_goals
          have cases : x.toNat%4=1 ∨ x.toNat%4=3 := by omega
          rcases cases with h|h <;> simp [pairStep,h] <;> omega

private theorem local_bound {M n : ℕ} (hm : 0 < M) (hn : M ≤ n) :
    (3*M-2)*(3^exponent n*n) ≤ (3*M)*4*pairStep n ∧
    (3*M)*4*pairStep n ≤ (3*M+1)*(3^exponent n*n) := by
  have hsub : 3*M-2+2=3*M := by omega
  obtain ⟨q,r,hr,h⟩ : ∃ q r : ℕ, r < 4 ∧ n=4*q+r :=
    ⟨n/4,n%4,Nat.mod_lt _ (by decide),by omega⟩
  subst n
  interval_cases r <;> simp [pairStep,exponent,Nat.mul_add_div,Nat.add_mod] <;>
    constructor <;> nlinarith only [hsub,hn,hm,
      congrArg (·*q) hsub]

def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddCount n j + exponent (pairStep^[j] n)

theorem path_bound {M n : ℕ} (hm : 0 < M) (t : ℕ)
    (floorBound : ∀ j < t, M ≤ pairStep^[j] n) :
    (3*M-2)^t * 3^(oddCount n t)*n ≤ (3*M*4)^t * pairStep^[t] n ∧
    (3*M*4)^t * pairStep^[t] n ≤ (3*M+1)^t * 3^(oddCount n t)*n := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    obtain ⟨low,high⟩ := ih (fun j hj => floorBound j (by omega))
    obtain ⟨lo,hi⟩ := local_bound hm (floorBound t (by omega))
    let x := pairStep^[t] n
    change _ ≤ 3*M*4*pairStep x at lo
    change 3*M*4*pairStep x ≤ _ at hi
    have xp : 0 < x := lt_of_lt_of_le hm (floorBound t (by omega))
    simp only [oddCount,pow_add,pow_succ,iterate_succ_apply']
    constructor
    · apply Nat.le_of_mul_le_mul_right (c := x) _ xp
      convert Nat.mul_le_mul low lo using 1 <;> dsimp [x] <;> ring
    · apply Nat.le_of_mul_le_mul_right (c := x) _ xp
      convert Nat.mul_le_mul high hi using 1 <;> dsimp [x] <;> ring

theorem cycle_bound {M n t : ℕ} (hm : 0 < M) (hn : 0 < n)
    (ret : pairStep^[t] n = n) (floorBound : ∀ j < t, M ≤ pairStep^[j] n) :
    (3*M-2)^t * 3^(oddCount n t) ≤ (3*M*4)^t ∧
    (3*M*4)^t ≤ (3*M+1)^t * 3^(oddCount n t) := by
  obtain ⟨lo,hi⟩ := path_bound hm t floorBound
  rw [ret] at lo hi
  exact ⟨Nat.le_of_mul_le_mul_right lo hn,Nat.le_of_mul_le_mul_right hi hn⟩


structure Box where
  lower : ℕ
  upper : ℕ
  shift : ℕ

def Box.Holds (b : Box) (x : ℕ) := b.lower*2^b.shift ≤ x ∧ x ≤ b.upper*2^b.shift

def Box.single (v : ℕ) : Box := ⟨v,v,0⟩

def Box.times (a b : Box) : Box :=
  let v := a.upper * b.upper
  let d := v.log2 - 96
  ⟨(a.lower*b.lower)/2^d, v/2^d+(if v%2^d=0 then 0 else 1), d+(a.shift+b.shift)⟩

theorem Box.times_holds {a b : Box} {x y : ℕ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.times b).Holds (x*y) := by
  let d := (a.upper*b.upper).log2-96
  have pos : 0<2^d := by positivity
  have down := Nat.div_mul_le_self (a.lower*b.lower) (2^d)
  have up : a.upper*b.upper ≤ (a.upper*b.upper/2^d+(if (a.upper*b.upper)%2^d=0 then 0 else 1))*2^d := by
    have := Nat.mod_add_div (a.upper*b.upper) (2^d)
    have := Nat.mod_lt (a.upper*b.upper) pos
    split <;> simp only [Nat.add_mul,one_mul,Nat.add_zero, Nat.mul_comm (a.upper*b.upper/2^d)] <;> omega
  unfold Holds times
  change _ * 2^(d+(a.shift+b.shift)) ≤ _ ∧ _ ≤ _ * 2^(d+(a.shift+b.shift))
  rw [pow_add,pow_add]
  constructor
  · calc
      _ = ((a.lower*b.lower/2^d)*2^d)*(2^a.shift*2^b.shift) := by ring
      _ ≤ (a.lower*b.lower)*(2^a.shift*2^b.shift) := Nat.mul_le_mul_right _ down
      _ = (a.lower*2^a.shift)*(b.lower*2^b.shift) := by ring
      _ ≤ _ := Nat.mul_le_mul ha.1 hb.1
  · calc
      _ ≤ (a.upper*2^a.shift)*(b.upper*2^b.shift) := Nat.mul_le_mul ha.2 hb.2
      _ = (a.upper*b.upper)*(2^a.shift*2^b.shift) := by ring
      _ ≤ ((a.upper*b.upper/2^d+(if (a.upper*b.upper)%2^d=0 then 0 else 1))*2^d)*(2^a.shift*2^b.shift) := Nat.mul_le_mul_right _ up
      _ = _ := by ring

deriving instance DecidableEq for Box

/-- Each row gives the next exponent bit and an explicit enclosure. The
checker only multiplies the preceding small mantissas. -/
def verify (z : ℕ) (b : Box) : List (Bool × Box) → Bool
  | [] => true
  | (bit,next)::tail =>
    let sq := b.times b
    decide ((if bit then sq.times (Box.single z) else sq) = next) && verify z next tail

def finish (b : Box) : List (Bool × Box) → Box
  | [] => b
  | (_,next)::tail => finish next tail

def expBits (k : ℕ) : List (Bool × Box) → ℕ
  | [] => k
  | (bit,_)::tail => expBits (k+k+(if bit then 1 else 0)) tail

theorem verify_sound (z : ℕ) (rows : List (Bool × Box)) (k : ℕ) (b : Box)
    (start : b.Holds (z^k)) (ok : verify z b rows = true) :
    (finish b rows).Holds (z^(expBits k rows)) := by
  induction rows generalizing k b with
  | nil => exact start
  | cons row tail ih =>
    obtain ⟨bit,next⟩ := row
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply ih _ next _ ok.2
    rw [← ok.1]
    cases bit <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero,
      pow_succ,pow_add]
    · exact Box.times_holds start start
    · exact Box.times_holds (Box.times_holds start start) (by simp [Box.single,Box.Holds])

def Box.below (a b : Box) : Bool :=
  decide (a.upper*2^(a.shift-b.shift) < b.lower*2^(b.shift-a.shift))

theorem Box.lt_of_below {a b : Box} {x y : ℕ} (ha : a.Holds x) (hb : b.Holds y)
    (test : a.below b = true) : x < y := by
  have h := of_decide_eq_true test
  let e := min a.shift b.shift
  have ea : a.shift-b.shift+e = a.shift := by dsimp [e]; omega
  have eb : b.shift-a.shift+e = b.shift := by dsimp [e]; omega
  have scaled := Nat.mul_lt_mul_of_pos_right h (show 0<2^e by positivity)
  rw [Nat.mul_assoc,Nat.mul_assoc,← pow_add,← pow_add,ea,eb] at scaled
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le scaled hb.1)


private abbrev M : ℕ := 824633720836
private abbrev u : ℕ := 3*M-2
private abbrev v : ℕ := 3*M*4
private abbrev w : ℕ := 3*M+1

private def rows0 : List (Bool × Box) := [
  (true,⟨2473901162509,2473901162509,0⟩),
  (false,⟨6120186961863381627175081,6120186961863381627175081,0⟩),
  (false,⟨126908196842532850598263444992,126908196842532850598263444993,68⟩),
  (true,⟨114346345757318369069456848998,114346345757318369069456849003,274⟩),
  (false,⟨82515398395729205405168163645,82515398395729205405168163654,645⟩),
  (false,⟨85939024159244469061071761082,85939024159244469061071761102,1386⟩),
  (true,⟨104870605274625123856824362460,104870605274625123856824362512,2909⟩),
  (true,⟨156163843000106837690692230881,156163843000106837690692231039,5955⟩),
  (false,⟨153904527674558431724715573012,153904527674558431724715573324,12007⟩),
  (true,⟨84084460146707395320591203006,84084460146707395320591203349,24153⟩),
  (true,⟨100393228121924213147624776671,100393228121924213147624777492,48443⟩),
  (true,⟨143113886837290492653551971645,143113886837290492653551973987,97023⟩),
  (false,⟨129256970979159454754063181842,129256970979159454754063186074,194143⟩),
  (true,⟨118618080482179746879800724743,118618080482179746879800732512,388424⟩),
  (false,⟨88795755011632678968883775973,88795755011632678968883787606,776945⟩),
  (true,⟨111958571171535417628693788311,111958571171535417628693817648,1554027⟩),
  (false,⟨158210429990913830828877097215,158210429990913830828877180129,3108150⟩),
  (true,⟨88855265552595343759539606438,88855265552595343759539699574,6216439⟩)]

private theorem cert0 : (⟨88855265552595343759539606438,88855265552595343759539699574,6216439⟩ : Box).Holds (w^150997) :=
  verify_sound w rows0 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private def rows1 : List (Bool × Box) := [
  (true,⟨3,3,0⟩),
  (false,⟨9,9,0⟩),
  (true,⟨243,243,0⟩),
  (true,⟨177147,177147,0⟩),
  (true,⟨94143178827,94143178827,0⟩),
  (false,⟨8862938119652501095929,8862938119652501095929,0⟩),
  (true,⟨104651850002909545755555123822,104651850002909545755555123824,51⟩),
  (false,⟨138233796688894118289790512422,138233796688894118289790512428,198⟩),
  (false,⟨120592109804302108927391028661,120592109804302108927391028673,493⟩),
  (false,⟨91775806011117667057980432548,91775806011117667057980432567,1083⟩),
  (false,⟨106310664058046916188134340453,106310664058046916188134340498,2262⟩),
  (true,⟨106988067126018067113826931971,106988067126018067113826932063,4622⟩),
  (false,⟨144474466453775389122598740983,144474466453775389122598741232,9340⟩),
  (false,⟨131726338177697181512416167876,131726338177697181512416168331,18777⟩),
  (true,⟨82129073263157831405397456243,82129073263157831405397456812,37653⟩),
  (false,⟨85136199818476606290610858102,85136199818476606290610859282,75402⟩),
  (false,⟨91484798959291856262289478817,91484798959291856262289481354,150900⟩),
  (true,⟨158456314806907178892713323047,158456314806907178892713331837,301897⟩)]

private theorem cert1 : (⟨158456314806907178892713323047,158456314806907178892713331837,301897⟩ : Box).Holds (3^190537) :=
  verify_sound 3 rows1 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private def rows2 : List (Bool × Box) := [
  (true,⟨9895604650032,9895604650032,0⟩),
  (false,⟨97922991389734941197601024,97922991389734941197601024,0⟩),
  (false,⟨126908196842327655340238266368,126908196842327655340238266369,76⟩),
  (true,⟨114346345756902379486926201938,114346345756902379486926201941,292⟩),
  (false,⟨82515398395128826863928596615,82515398395128826863928596620,681⟩),
  (false,⟨85939024157993891666713282716,85939024157993891666713282727,1458⟩),
  (true,⟨104870605271530596758913925916,104870605271530596758913925945,3055⟩),
  (true,⟨156163842990827532086964498296,156163842990827532086964498385,6249⟩),
  (false,⟨153904527656268318999375008324,153904527656268318999375008500,12595⟩),
  (true,⟨84084460126688104424468019478,84084460126688104424468019672,25331⟩),
  (true,⟨100393228074079288006183366513,100393228074079288006183366978,50801⟩),
  (true,⟨143113886700823577966516419580,143113886700823577966516420907,101741⟩),
  (false,⟨129256970732652279067302670010,129256970732652279067302672408,203579⟩),
  (true,⟨118618080029696502868453941475,118618080029696502868453945878,407298⟩),
  (false,⟨88795754334188042499599666814,88795754334188042499599673407,814693⟩),
  (true,⟨111958569463171261873845588972,111958569463171261873845605600,1629525⟩),
  (false,⟨158210425162680980539325736565,158210425162680980539325783561,3259146⟩),
  (true,⟨88855260129226647176482512978,88855260129226647176482565768,6518433⟩)]

private theorem cert2 : (⟨88855260129226647176482512978,88855260129226647176482565768,6518433⟩ : Box).Holds (v^150997) :=
  verify_sound v rows2 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private def rows3 : List (Bool × Box) := [
  (true,⟨9895604650032,9895604650032,0⟩),
  (false,⟨97922991389734941197601024,97922991389734941197601024,0⟩),
  (true,⟨142771721448311146253605966848,142771721448311146253605966850,119⟩),
  (false,⟨128639638977139161296589965587,128639638977139161296589965592,335⟩),
  (true,⟨117487744982273958392454531449,117487744982273958392454531460,810⟩),
  (true,⟨98000452149365581548967499307,98000452149365581548967499327,1760⟩),
  (true,⟨136373220788406397885315510029,136373220788406397885315510088,3659⟩),
  (true,⟨132038669097389878845127847872,132038669097389878845127847989,7458⟩),
  (true,⟨123778501115055993255358894191,123778501115055993255358894412,15056⟩),
  (true,⟨108776074432854144768409826129,108776074432854144768409826520,30252⟩),
  (true,⟨84005884036611002077798423199,84005884036611002077798423804,60644⟩),
  (false,⟨89071718045991362382511022113,89071718045991362382511023397,121384⟩),
  (false,⟨100138267806427761911470126360,100138267806427761911470129248,242864⟩),
  (false,⟨126567023152486364692292694979,126567023152486364692292702280,485824⟩),
  (false,⟨101095436529894913352215214875,101095436529894913352215226539,971745⟩),
  (false,⟨128998161295611741067078463249,128998161295611741067078493017,1943586⟩),
  (true,⟨118143540919398919642427411022,118143540919398919642427465551,3887312⟩),
  (false,⟨88086709435301429595688811694,88086709435301429595688893007,7774721⟩),
  (false,⟨97935735638728633975618098323,97935735638728633975618279133,15549538⟩),
  (false,⟨121060592732692654734443292842,121060592732692654734443739850,31099172⟩),
  (true,⟨104051545427430934534972160848,104051545427430934534972929257,62198484⟩),
  (false,⟨136652470059336116183365937259,136652470059336116183367955587,124397064⟩),
  (false,⟨117848861949535190678708338904,117848861949535190678711820111,248794225⟩)]

private theorem cert3 : (⟨117848861949535190678708338904,117848861949535190678711820111,248794225⟩ : Box).Holds (v^5763140) :=
  verify_sound v rows3 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private def rows4 : List (Bool × Box) := [
  (true,⟨2473901162506,2473901162506,0⟩),
  (false,⟨6120186961848538220200036,6120186961848538220200036,0⟩),
  (true,⟨142771721447734034590408635648,142771721447734034590408635650,109⟩),
  (false,⟨128639638976099187340263768312,128639638976099187340263768316,315⟩),
  (true,⟨117487744980279341402900626029,117487744980279341402900626038,768⟩),
  (true,⟨98000452145958800788107130467,98000452145958800788107130484,1674⟩),
  (true,⟨136373220778814688735422949369,136373220778814688735422949418,3485⟩),
  (true,⟨132038669078709450184030672948,132038669078709450184030673045,7108⟩),
  (true,⟨123778501079932315281746627645,123778501079932315281746627829,14354⟩),
  (true,⟨108776074371033097538637976270,108776074371033097538637976595,28846⟩),
  (true,⟨84005883941056433800291823244,84005883941056433800291823747,57830⟩),
  (false,⟨89071717843357709838111988005,89071717843357709838111989072,115756⟩),
  (false,⟨100138267350808775612643849743,100138267350808775612643852143,231608⟩),
  (false,⟨126567022000752069310235509489,126567022000752069310235515557,463312⟩),
  (false,⟨101095434689998897340957098312,101095434689998897340957108007,926721⟩),
  (false,⟨128998156600183163326798392329,128998156600183163326798417072,1853538⟩),
  (true,⟨118143532318645186841503895025,118143532318645186841503940350,3707214⟩),
  (false,⟨88086696610020224829487367662,88086696610020224829487435251,7414525⟩),
  (false,⟨97935707120164002037957406620,97935707120164002037957556913,14829146⟩),
  (false,⟨121060522227808752313355631399,121060522227808752313356002961,29658388⟩),
  (true,⟨104051424229526312782783242964,104051424229526312782783881681,59316914⟩),
  (false,⟨136652151717435110384349067097,136652151717435110384350744769,118633924⟩),
  (false,⟨117848312875127246256908942409,117848312875127246256911836046,237267945⟩)]

private theorem cert4 : (⟨117848312875127246256908942409,117848312875127246256911836046,237267945⟩ : Box).Holds (u^5763140) :=
  verify_sound u rows4 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private def rows5 : List (Bool × Box) := [
  (true,⟨3,3,0⟩),
  (true,⟨27,27,0⟩),
  (false,⟨729,729,0⟩),
  (true,⟨1594323,1594323,0⟩),
  (true,⟨7625597484987,7625597484987,0⟩),
  (true,⟨174449211009120179071170507,174449211009120179071170507,0⟩),
  (false,⟨100692786035144993760647973760,100692786035144993760647973761,78⟩),
  (true,⟨95979480380736260219224699857,95979480380736260219224699860,254⟩),
  (true,⟨87204414079061713896595173179,87204414079061713896595173186,606⟩),
  (true,⟨143975505556562290378511309436,143975505556562290378511309462,1309⟩),
  (true,⟨98113531582924980370067529486,98113531582924980370067529522,2717⟩),
  (false,⟨121500546954379925000406809997,121500546954379925000406810087,5530⟩),
  (true,⟨139745600949242413926497761089,139745600949242413926497761298,11158⟩),
  (true,⟨92433197197156251325810655689,92433197197156251325810655967,22415⟩),
  (true,⟨80879345862812234390656680161,80879345862812234390656680649,44928⟩),
  (false,⟨82564941298729076284891928463,82564941298729076284891929460,89952⟩),
  (true,⟨129063378134673560206854386812,129063378134673560206854389931,180001⟩),
  (false,⟨105122692783230471084686383995,105122692783230471084686389077,360099⟩),
  (true,⟨104610344863240953625003506900,104610344863240953625003517016,720296⟩),
  (false,⟨138124170814083352874223940989,138124170814083352874223967703,1440688⟩),
  (false,⟨120400915265725094356607939639,120400915265725094356607986213,2881473⟩),
  (false,⟨91485022098135669804802167861,91485022098135669804802238639,5763043⟩),
  (true,⟨79228543891727088542815071480,79228543891727088542815194074,11526184⟩)]

private theorem cert5 : (⟨79228543891727088542815071480,79228543891727088542815194074,11526184⟩ : Box).Holds (3^7272273) :=
  verify_sound 3 rows5 0 (Box.single 1) (by simp [Box.single,Box.Holds]) (by decide +kernel)

private theorem left_comparison : w^150997 * 3^190537 < v^150997 :=
  Box.lt_of_below (Box.times_holds cert0 cert1) cert2 (by decide +kernel)

private theorem right_comparison : v^5763140 < u^5763140 * 3^7272273 :=
  Box.lt_of_below cert3 (Box.times_holds cert4 cert5) (by decide +kernel)

private theorem slope_left {p q t a w v : ℕ} (ht : 0 < t)
    (bound : v^t ≤ w^t*3^a) (test : w^q*3^p < v^q) : p*t < q*a := by
  by_contra! h
  have powBound := Nat.pow_le_pow_left bound q
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at powBound
  have e : a*q ≤ p*t := by simpa [Nat.mul_comm] using h
  have powTest := Nat.pow_lt_pow_left test (by omega : t ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm q t] at powTest
  have comp := Nat.mul_le_mul_left (w^(t*q)) (Nat.pow_le_pow_right (by decide : 0<3) e)
  exact (not_lt_of_ge (powBound.trans comp)) powTest

private theorem slope_right {r s t a u v : ℕ} (ht : 0 < t)
    (bound : u^t*3^a ≤ v^t) (test : v^s < u^s*3^r) : s*a < r*t := by
  by_contra! h
  have powBound := Nat.pow_le_pow_left bound s
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at powBound
  have e : r*t ≤ a*s := by simpa [Nat.mul_comm] using h
  have powTest := Nat.pow_lt_pow_left test (by omega : t ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm s t] at powTest
  have comp := Nat.mul_le_mul_left (u^(t*s)) (Nat.pow_le_pow_right (by decide : 0<3) e)
  exact (not_lt_of_ge (comp.trans powBound)) powTest

/-- Finite-range verification is the only external computation needed to use
this period obstruction. The endpoint power comparisons are checked in Lean. -/
theorem long_cycle {n t : ℕ} (ht : 0 < t) (ret : pairStep^[t] n = n)
    (floorBound : ∀ j < t, 824633720836 ≤ pairStep^[j] n) :
    5914137 ≤ t ∧ 7462810 ≤ oddCount n t ∧ 19291084 ≤ 2*t+oddCount n t := by
  have hn := floorBound 0 ht
  simp at hn
  obtain ⟨lo,hi⟩ := cycle_bound (M := M) (by decide) (by omega) ret floorBound
  have l := slope_left (p:=190537) (q:=150997) (a:=oddCount n t) (w:=w) (v:=v) ht hi left_comparison
  have r := slope_right (r:=7272273) (s:=5763140) (a:=oddCount n t) (u:=u) (v:=v) ht lo right_comparison
  have gap₁ : 190537*t+1 ≤ 150997*oddCount n t := by omega
  have gap₂ : 5763140*oddCount n t+1 ≤ 7272273*t := by omega
  constructor
  · linarith only [Nat.mul_le_mul_left 5763140 gap₁,Nat.mul_le_mul_left 150997 gap₂]
  constructor
  · linarith only [Nat.mul_le_mul_left 7272273 gap₁,Nat.mul_le_mul_left 190537 gap₂]
  · linarith only [Nat.mul_le_mul_left (7272273+2*5763140) gap₁,
      Nat.mul_le_mul_left (190537+2*150997) gap₂]

end Shadow

#print axioms Shadow.normalized_path
#print axioms Shadow.cycle_bound

#print axioms Shadow.long_cycle

#print axioms Shadow.signed_range
