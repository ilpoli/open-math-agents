import OMAStatements.S_mo_492129
import Mathlib

/-!
# An infinite connected Hausdorff space homeomorphic to its space of self-maps

We use pointwise convergence throughout. The construction has three parts.

* A separable connected space D of programs with separately continuous application.
  Observations run a program on a finite stack, supplying bottom for missing inputs.
  Quotient by equality of all observations.
* Pure terms built from variables and B, C, K, I. Minimize variable occurrences up
  to observational equivalence. A surviving occurrence can transmit a signal.
  Two or more occurrences of the same input can transmit a discontinuity for
  suitable common values of the other variables (P.detect and P.Probe.not_cont).
* A subalgebra X of a power of D. Its generators project onto every countable
  subproduct, and each finite pattern on the generators occurs in continuum many
  columns. The first property gives connectedness and continuous extensions to
  the product. The second lets us diagonalize against all unwanted extensions,
  and forces every continuous unary term to admit affine bracket abstraction.

The map from X to its self-maps sends a program to its action. We recover each
real observation continuously from a single evaluation (recover).
-/

noncomputable section

section
namespace Rx

inductive R (α : Type) where
  | var (a : α)
  | bot | top | ident | konst | comp | swap | cut
  | ap (x y : R α)
  | join (x y : R α)
  | cap (v : ℝ) (x : R α)

namespace R
variable {α β : Type}

def wt : R α → ℕ
  | .bot => 0
  | .comp | .swap => 6
  | .konst | .ident => 4
  | .ap x y | .join x y => wt x + wt y + 1
  | .cap _ x => wt x + 1
  | _ => 1

def cost (l : List (R α)) : ℕ := (l.map wt).sum

@[simp] theorem cost_cons (x : R α) (l : List (R α)) : cost (x::l) = wt x + cost l := by
  simp [cost]

def hd (s : List (R α)) : R α := s.headD .bot

theorem uncons (s : List (R α)) : wt (hd s) + cost s.tail = cost s := by
  cases s <;> simp [hd,wt,cost]

def run (r : R α) (s : List (R α)) : ℝ :=
  match r with
  | .var _ | .bot => 0
  | .top => 1
  | .ident => run (hd s) s.tail
  | .konst => run (hd s) s.tail.tail
  | .comp => run (hd s) (.ap (hd s.tail) (hd s.tail.tail) :: s.tail.tail.tail)
  | .swap => run (hd s) (hd s.tail.tail :: hd s.tail :: s.tail.tail.tail)
  | .cut => run (hd s) []
  | .ap f x => run f (x :: s)
  | .join f g => max (run f s) (run g s)
  | .cap c f => min (max c 0) (run f s)
termination_by wt r + cost s
decreasing_by
  all_goals
    have := uncons s
    have h₁ := uncons s.tail
    have h₂ := uncons s.tail.tail
    have emp : cost ([] : List (R α)) = 0 := rfl
    simp only [wt,cost_cons,emp]
    omega
end R
end Rx

namespace Rx.R
variable {α : Type}
def Agree : ℕ → List (R α) → List (R α) → Prop
  | 0, _, _ => True
  | n+1, s, t => hd s = hd t ∧ Agree n s.tail t.tail

theorem Agree.mono {s t : List (R α)} {n m : ℕ} (h : Agree m s t) (hn : n ≤ m) :
    Agree n s t := by
  induction n generalizing s t m with
  | zero => trivial
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ⟨h.1, ih h.2 (by omega)⟩

theorem Agree.push {s t : List (R α)} {n : ℕ} (h : Agree n s t) (x : R α) :
    Agree n (x :: s) (x :: t) := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨rfl, h.mono (by omega)⟩

@[simp] theorem hd_cons (x : R α) (s) : hd (x::s) = x := rfl
@[simp] theorem hd_nil : hd ([] : List (R α)) = bot := rfl

theorem finite_test (x : R α) (s : List (R α)) :
    ∃ n : ℕ, ∀ t, Agree n s t → x.run t = x.run s := by
  induction x, s using run.induct with
  | case1 | case2 | case3 => exact ⟨0,fun _ _ => by simp [run]⟩
  | case4 s ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1, fun t ht => ?_⟩
    simp only [run, ← ht.1]
    exact h _ ht.2
  | case5 s ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+2, fun t ht => ?_⟩
    simp only [run, ← ht.1]
    exact h _ ht.2.2
  | case6 s ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+3, fun t ht => ?_⟩
    simp only [run, ← ht.1, ← ht.2.1, ← ht.2.2.1]
    exact h _ (ht.2.2.2.push _)
  | case7 s ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+3, fun t ht => ?_⟩
    simp only [run, ← ht.1, ← ht.2.1, ← ht.2.2.1]
    exact h _ ((ht.2.2.2.push _).push _)
  | case8 s ih =>
    refine ⟨1, fun t ht => ?_⟩
    simp only [run, ← ht.1]
  | case9 s f x ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n, fun t ht => by simpa only [run] using h _ (ht.push x)⟩
  | case10 s f g ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,k⟩ := jh
    refine ⟨max n m, fun t ht => ?_⟩
    simp only [run,h t (ht.mono (le_max_left ..)),k t (ht.mono (le_max_right ..))]
  | case11 s c f ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n, fun t ht => by simp only [run, h t ht]⟩
end Rx.R

namespace Rx.R
variable {α β : Type}

def sub (e : α → R β) : R α → R β
  | var a => e a
  | bot => bot
  | top => top
  | ident => ident
  | konst => konst
  | comp => comp
  | swap => swap
  | cut => cut
  | ap x y => ap (sub e x) (sub e y)
  | join x y => join (sub e x) (sub e y)
  | cap v x => cap v (sub e x)

theorem sub_hd (e : α → R β) (s : List (R α)) : hd (s.map (sub e)) = sub e (hd s) := by
  cases s <;> rfl

def uses (c : α → ℕ) : R α → ℕ
  | var a => c a
  | ap x y | join x y => uses c x + uses c y
  | cap _ x => uses c x
  | _ => 0

def usesL (c : α → ℕ) (s : List (R α)) : ℕ := (s.map (uses c)).sum

@[simp] theorem usesL_cons (c : α → ℕ) (x : R α) (s : List (R α)) :
    usesL c (x::s) = uses c x + usesL c s := by simp [usesL]

theorem uses_split (c : α → ℕ) (s : List (R α)) :
    uses c (hd s) + usesL c s.tail = usesL c s := by
  cases s <;> simp [uses,usesL]

abbrev T := R Unit
abbrev fill (x : T) := sub (fun _ : Unit => x)
abbrev cnt : T → ℕ := uses (fun _ => 1)
abbrev cntL : List T → ℕ := usesL (fun _ => 1)

theorem frozen {f : T} (h : cnt f = 0) (x : T) : fill x f = f := by
  induction f <;> simp_all [fill,sub,cnt,uses]

theorem frozenL {s : List T} (h : cntL s = 0) (x : T) : s.map (fill x) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [show cntL (a::s) = cnt a + cntL s from usesL_cons ..] at h
    simp [frozen (f := a) (by omega) x, ih (by omega)]

inductive Test : (T → ℝ) → Prop where
  | const (a : ℝ) : Test (fun _ => a)
  | point (s : List T) : Test (fun x => run x s)
  | sup {f g} : Test f → Test g → Test (fun x => max (f x) (g x))
  | inf {f g} : Test f → Test g → Test (fun x => min (f x) (g x))

theorem test (f : T) (s : List T) (h : cnt f + cntL s ≤ 1) :
    Test (fun x => run (fill x f) (s.map (fill x))) := by
  induction f, s using run.induct with
  | case1 s a =>
    have h0 : cntL s = 0 := by change 1 + cntL s ≤ 1 at h; omega
    simp only [frozenL h0]
    exact .point s
  | case2 | case3 => simp only [fill, sub, run]; exact .const _
  | case4 s ih | case5 s ih | case6 s ih | case7 s ih | case8 s ih =>
    have a := uses_split (fun _ => 1) s
    have b := uses_split (fun _ => 1) s.tail
    have d := uses_split (fun _ => 1) s.tail.tail
    simp only [cnt,cntL,uses,usesL_cons,show usesL (fun _ => 1) ([] : List T) = 0 from rfl] at h ih
    specialize ih (by omega)
    simp only [fill,sub,run,← List.map_tail,sub_hd,List.map_cons,List.map_nil] at ih ⊢
    exact ih
  | case9 s f x ih =>
    simp only [cnt,cntL,uses,usesL_cons] at h ih
    simpa only [fill, sub, run, List.map_cons] using ih (by omega)
  | case10 s f g ih jh =>
    simp only [cnt,cntL,uses] at h ih jh
    simp only [fill,sub,run]
    exact .sup (ih (by omega)) (jh (by omega))
  | case11 s c f ih =>
    simp only [fill,sub,run]
    exact .inf (.const _) (ih h)
end Rx.R
end


section
open Filter Topology
namespace Rx.R

def clean : T → T := fill bot

theorem clean_zero (x : T) : cnt (clean x) = 0 := by
  induction x <;> simp_all [clean,fill,sub,cnt,uses]

theorem clean_zeroL (s : List T) : cntL (s.map clean) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons,cntL,usesL_cons]; exact add_eq_zero.mpr ⟨clean_zero a, ih⟩

theorem clean_run (x : T) (s : List T) :
    run (clean x) (s.map clean) = run x s := by
  induction x, s using run.induct <;>
    simp_all only [clean,fill,sub,run,← List.map_tail,sub_hd,List.map_cons,List.map_nil]


theorem clean_sub (x y : T) : clean (fill x y) = fill (clean x) y := by
  induction y <;> simp_all [clean,fill,sub]

theorem clean_frozen {x : T} (h : cnt x = 0) : clean x = x := frozen h _

theorem argTest (x : T) (s : List T) : Test (fun y => run x (y::s)) := by
  have t := test (clean x) (var () :: s.map clean) (by
    rw [clean_zero,show cntL (var () :: s.map clean) = 1 + cntL (s.map clean) from usesL_cons ..,
      clean_zeroL])
  have he : (fun y : T => run x (y::s)) =
      (fun y => run (fill y (clean x)) ((var () :: s.map clean).map (fill y))) := by
    funext y
    rw [List.map_cons,frozen (clean_zero x), frozenL (clean_zeroL s)]
    change run x (y :: s) = run (clean x) (y :: s.map clean)
    rw [← clean_run x, ← clean_run (clean x) (y :: s.map clean)]
    simp only [List.map_cons, clean_frozen (clean_zero x), show (s.map clean).map clean = s.map clean
      from frozenL (clean_zeroL s) _]
  rw [he]
  exact t

def Below (x y : T) : Prop := ∀ s, x.run s ≤ y.run s

theorem Below.refl (x : T) : Below x x := fun _ => le_rfl
theorem Below.trans {x y z : T} (a : Below x y) (b : Below y z) : Below x z :=
  fun s => (a s).trans (b s)
theorem Test.mono {f : T → ℝ} (t : Test f) {x y : T} (h : Below x y) : f x ≤ f y := by
  induction t with
  | const => exact le_rfl
  | point s => exact h s
  | sup _ _ a b => exact max_le_max a b
  | inf _ _ a b => exact min_le_min a b

theorem Below.ap {f g x y : T} (a : Below f g) (b : Below x y) :
    Below (R.ap f x) (R.ap g y) := by
  intro s
  simp only [run]
  exact (a _).trans ((argTest g s).mono b)

instance : TopologicalSpace T := TopologicalSpace.induced run inferInstance
theorem ind : Topology.IsInducing (run : T → List T → ℝ) := ⟨rfl⟩
theorem obCont (s : List T) : Continuous (fun x : T => run x s) :=
  (continuous_pi_iff.mp ind.continuous) s

theorem Test.cont {f : T → ℝ} (t : Test f) : Continuous f := by
  induction t with
  | const => exact continuous_const
  | point s => exact obCont s
  | sup _ _ a b => exact a.max b
  | inf _ _ a b => exact a.min b

theorem contT {X : Type} [TopologicalSpace X] {f : X → T} :
    Continuous f ↔ ∀ s, Continuous (fun x => run (f x) s) :=
  ind.continuous_iff.trans continuous_pi_iff

theorem apL (x : T) : Continuous (fun y => ap y x) :=
  contT.mpr fun s => by simp only [run]; exact obCont _

theorem apR (x : T) : Continuous (ap x) :=
  contT.mpr fun s => by simp only [run]; exact (argTest x s).cont

end Rx.R
end


section
open Filter Topology
namespace Rx.R

def dark : T → Bool
  | top => false
  | ap x y | join x y => dark x && dark y
  | cap _ x => dark x
  | _ => true

theorem dark_hd (s : List T) : ((hd s).dark && s.tail.all dark) = s.all dark := by
  cases s <;> rfl

theorem dark_zero (x : T) (s : List T) (hx : x.dark) (hs : s.all dark) : x.run s = 0 := by
  induction x, s using run.induct with
  | case1 | case2 => simp [run]
  | case3 => contradiction
  | case4 s ih | case5 s ih | case6 s ih | case7 s ih | case8 s ih =>
    have h1 := hs
    rw [← dark_hd] at h1
    have h2 := h1
    rw [← dark_hd s.tail] at h2
    rw [← dark_hd, ← dark_hd s.tail, ← dark_hd s.tail.tail] at hs
    simp only [Bool.and_eq_true] at hs h1 h2
    rw [run]
    apply ih hs.1
    first | exact h1.2 | exact h2.2.2 | simp [dark, hs]
  | case9 s f x ih =>
    simp only [dark,Bool.and_eq_true] at hx
    rw [run]
    exact ih hx.1 (by simp [hx,hs])
  | case10 s f g ih jh =>
    simp only [dark,Bool.and_eq_true] at hx
    rw [run, ih hx.1 hs,jh hx.2 hs,max_self]
  | case11 s c f ih =>
    rw [run, ih hx hs,min_eq_right (le_max_right ..)]

theorem nonneg (x : T) (s : List T) : 0 ≤ x.run s := by
  induction x, s using run.induct <;> rw [run] <;> first | assumption | positivity

def skip : ℕ → T → T
  | 0, t => t
  | n+1, t => konst.ap (skip n t)

theorem skip_run (n : ℕ) (u : T) (s : List T) : (skip n u).run s = u.run (s.drop n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [skip,run,hd_cons,List.tail_cons,ih]
    cases s <;> simp

def send : List T → T
  | [] => cut
  | x :: s => (comp.ap (send s)).ap ((swap.ap ident).ap x)

theorem send_run (l s : List T) : (send l).run s = (hd s).run l := by
  induction l generalizing s with
  | nil => simp [send, run]
  | cons x l ih =>
    simp only [send, run, hd_cons, List.tail_cons, ih]

def ping (n : ℕ) : T := send (List.replicate n bot ++ [top])
def pong (n : ℕ) : T := skip n ident

theorem signal (n : ℕ) : (ping n).run [pong n] = 1 := by
  unfold ping pong
  rw [send_run, hd_cons,skip_run,List.drop_append]
  simp [run]

theorem tend_T {u : ℕ → T} {v : T} (h : ∀ s, ∀ᶠ n in atTop, run (u n) s = run v s) :
    Tendsto u atTop (𝓝 v) :=
  ind.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun s =>
    tendsto_const_nhds.congr' (show (fun _ => run v s) =ᶠ[atTop] (fun n => run (u n) s)
      from EventuallyEq.symm (h s)))

theorem tend_pong : Tendsto pong atTop (𝓝 (bot : T)) := by
  apply tend_T
  intro s
  filter_upwards [eventually_ge_atTop s.length] with n hn
  simp [pong, skip_run,List.drop_eq_nil_of_le hn,run]

theorem agree_pad (n : ℕ) (s : List T) : Agree n [] (List.replicate n bot ++ s) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨rfl,ih⟩

theorem tend_ping : Tendsto ping atTop (𝓝 (cut : T)) := by
  apply tend_T
  intro s
  obtain ⟨k,h⟩ := finite_test (hd s) []
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [ping, send_run,run]
  exact h _ ((agree_pad n [top]).mono hn)

end Rx.R
end


section
open Filter Topology
namespace Rx.R

def Same (x y : T) : Prop := run x = run y

theorem Same.atS {x y : T} (h : Same x y) (s : List T) : run x s = run y s :=
  congrFun h s

theorem Same.refl (x : T) : Same x x := rfl
theorem Same.symm {x y : T} (h : Same x y) : Same y x := Eq.symm h
theorem Same.trans {x y z : T} (h : Same x y) (g : Same y z) : Same x z := Eq.trans h g
theorem Same.le {x y : T} (h : Same x y) : Below x y := fun s => (h.atS s).le
theorem Below.same {x y : T} (h : Below x y) (g : Below y x) : Same x y :=
  funext fun s => le_antisymm (h s) (g s)

theorem Same.app {x y u v : T} (h : Same x y) (g : Same u v) : Same (ap x u) (ap y v) :=
  (h.le.ap g.le).same (h.symm.le.ap g.symm.le)

theorem zero_pad (x : T) : x.run [bot] = x.run [] := by
  obtain ⟨k,h⟩ := finite_test x []
  apply h
  cases k with
  | zero => trivial
  | succ k =>
    have H (n : ℕ) : Agree n ([] : List T) [] := by
      induction n with
      | zero => trivial
      | succ n ih => exact ⟨rfl,ih⟩
    exact ⟨rfl,H k⟩

theorem same_ext {x y : T} (h : ∀ a, Same (ap x a) (ap y a)) : Same x y := by
  apply funext
  intro s
  cases s with
  | nil =>
    rw [← zero_pad x, ← zero_pad y]
    simpa only [run] using (h bot).atS []
  | cons a s => simpa only [run] using (h a).atS s

theorem lawI (x : T) : Same (ap ident x) x := by
  apply funext
  intro s
  simp [run]

theorem lawK (x y : T) : Same ((konst.ap x).ap y) x := by
  apply funext
  intro s
  simp [run]

theorem lawB (x y z : T) : Same (((comp.ap x).ap y).ap z) (x.ap (y.ap z)) := by
  apply funext
  intro s
  simp [run]

theorem lawC (x y z : T) : Same (((swap.ap x).ap y).ap z) ((x.ap z).ap y) := by
  apply funext
  intro s
  simp [run]

def feed (f : T) (s : List T) := s.foldl ap f
@[simp] theorem feed_nil (f : T) : feed f [] = f := rfl
theorem feed_cons (f a : T) (s : List T) : feed f (a :: s) = feed (f.ap a) s := rfl
theorem feed_run (f : T) (s t : List T) : (feed f s).run t = f.run (s ++ t) := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => rw [feed_cons,ih,run,List.cons_append]

theorem Below.feed {x y : T} (h : Below x y) (s : List T) :
    Below (R.feed x s) (R.feed y s) := by
  intro t
  rw [feed_run,feed_run]
  exact h _

theorem Same.feed {x y : T} (h : Same x y) (s : List T) :
    Same (R.feed x s) (R.feed y s) := (h.le.feed s).same (h.symm.le.feed s)

theorem dark_feed {f : T} {s : List T} (hf : f.dark) (hs : s.all dark) : (feed f s).dark := by
  induction s generalizing f with
  | nil => exact hf
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact ih (f := f.ap a) (by simp [dark,hf,hs]) hs.2

theorem subjoinL (x y : T) : Below x (join x y) := by
  intro s
  simp only [run]
  exact le_max_left ..
theorem subjoinR (x y : T) : Below y (join x y) := by
  intro s
  simp only [run]
  exact le_max_right ..

theorem join_cont {X : Type} [TopologicalSpace X] {f g : X → T}
    (h : Continuous f) (j : Continuous g) : Continuous (fun x => join (f x) (g x)) := by
  apply contT.mpr
  intro s
  simp only [run]
  exact (contT.mp h s).max (contT.mp j s)

end Rx.R
end


section
namespace Rx
open R

inductive P where
  | v (i : ℕ)
  | I | K | B | C
  | app (p q : P)
  deriving Countable

namespace P
abbrev Env := ℕ → T
def ev (e : Env) : P → T
  | v i => e i
  | I => ident
  | K => konst
  | B => comp
  | C => swap
  | app p q => ap (ev e p) (ev e q)

def num (i : ℕ) : P → ℕ
  | v j => if j = i then 1 else 0
  | app p q => num i p + num i q
  | _ => 0

def mass : P → ℕ
  | v _ => 1
  | app p q => mass p + mass q + 1
  | _ => 12

theorem upper (p : P) : ∃ n : ℕ, ∀ i ≥ n, num i p = 0 := by
  induction p with
  | v j => exact ⟨j+1, fun i h => by simp [num,show j ≠ i by omega]⟩
  | app p q ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,k⟩ := jh
    exact ⟨max m n,fun i hi => by rw [num,h i (by omega),k i (by omega),add_zero]⟩
  | _ => exact ⟨0,fun _ _ => rfl⟩

theorem ev_congr {p : P} {e f : Env} (h : ∀ i, num i p ≠ 0 → Same (e i) (f i)) :
    Same (ev e p) (ev f p) := by
  induction p with
  | v j => exact h j (by simp [num])
  | app p q ih jh =>
    exact (ih fun i hi => h i (by rw [num]; omega)).app
      (jh fun i hi => h i (by rw [num]; omega))
  | _ => exact .refl _

theorem ev_mono {p : P} {e f : Env} (h : ∀ i, num i p ≠ 0 → Below (e i) (f i)) :
    Below (ev e p) (ev f p) := by
  induction p with
  | v j => exact h j (by simp [num])
  | app p q ih jh =>
    exact (ih fun i hi => h i (by rw [num]; omega)).ap
      (jh fun i hi => h i (by rw [num]; omega))
  | _ => exact .refl _

theorem ev_dark {p : P} {e : Env} (h : ∀ i, (e i).dark) : (ev e p).dark := by
  induction p <;> simp [ev,dark, *]

theorem ev_update {i : ℕ} {p : P} (hn : num i p = 0) (e : Env) (x : T) :
    Same (ev e p) (ev (Function.update e i x) p) :=
  ev_congr fun j hj => by rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]; exact .refl _

def lam (i : ℕ) : P → P
  | v j => if j = i then I else K.app (v j)
  | app f x =>
      if num i f = 0 then (B.app f).app (lam i x)
      else (C.app (lam i f)).app x
  | t => K.app t

theorem lam_num {i : ℕ} {p : P} (h : num i p ≤ 1) (j : ℕ) :
    num j (lam i p) = if j = i then 0 else num j p := by
  induction p with
  | v n =>
    by_cases hn : n = i <;> by_cases hj : j = i <;> simp_all [num,lam]; grind
  | app f x ih jh =>
    rw [num] at h
    specialize ih (by omega)
    specialize jh (by omega)
    rw [lam]
    split <;> simp only [num, zero_add, ih, jh] <;> split <;> simp_all; omega
  | _ => simp [lam,num]

theorem lam_ev {i : ℕ} {p : P} (h : num i p ≤ 1) (e : Env) (x : T) :
    Same ((ev e (lam i p)).ap x) (ev (Function.update e i x) p) := by
  induction p with
  | v n =>
    by_cases hn : n = i
    · simp [lam,hn,ev]; exact lawI _
    · simp [lam,hn,ev]; exact lawK ..
  | app f a ih jh =>
    rw [num] at h
    rw [lam]
    split
    · rename_i hz
      exact (lawB ..).trans ((ev_update hz e x).app (jh (by omega)))
    · exact (lawC ..).trans ((ih (by omega)).app (ev_update (by omega) e x))
  | _ => exact lawK ..

end P
end Rx
end


section
open Filter Topology
namespace Rx.R

def thenDo (f g : T) : T := (comp.ap f).ap g
theorem then_law (f g x : T) : Same ((thenDo f g).ap x) (f.ap (g.ap x)) := lawB ..
@[simp] theorem dark_then (f g : T) : (thenDo f g).dark = (f.dark && g.dark) := by
  simp [thenDo,dark]

def pad : ℕ → T
  | 0 => ident
  | n+1 => thenDo konst (pad n)

@[simp] theorem dark_pad (n : ℕ) : (pad n).dark = true := by
  induction n <;> simp [pad,dark, *]

theorem pad_law (n : ℕ) (x : T) : Same ((pad n).ap x) (skip n x) := by
  induction n with
  | zero => exact lawI _
  | succ n ih => exact (then_law ..).trans ((Same.refl konst).app ih)

theorem skip_feed (l s : List T) (x : T) :
    Same (feed (skip l.length x) (l ++ s)) (feed x s) := by
  apply funext
  intro t
  simp [feed_run,skip_run,List.append_assoc]

@[simp] theorem dark_skip (n : ℕ) (x : T) : (skip n x).dark = x.dark := by
  induction n <;> simp [skip,dark, *]

def pick (m n : ℕ) (r : T) := skip m (thenDo (pad n) r)

theorem pick_law (l s : List T) (r x : T) :
    Same (feed (pick l.length s.length r) (l ++ x :: s)) (r.ap x) := by
  refine (skip_feed ..).trans ?_
  rw [feed_cons]
  refine (((then_law ..).trans (pad_law ..)).feed s).trans ?_
  simpa only [List.append_nil,feed_nil] using skip_feed s [] (r.ap x)

theorem pick_cont (m n : ℕ) : Continuous (pick m n) := by
  have H (k : ℕ) : Continuous (skip k) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact (apR konst).comp ih
  exact (H m).comp (apR (comp.ap (pad n)))

@[simp] theorem dark_pick (m n : ℕ) (r : T) : (pick m n r).dark = r.dark := by
  simp [pick]

def fork (l m n : ℕ) (r s : T) :=
  skip l (thenDo (pad m) (thenDo (comp.ap (pad n)) (thenDo ((swap.ap comp).ap s) r)))

theorem fork_law (l m n : List T) (r s x y : T) :
    Same (feed (fork l.length m.length n.length r s) (l ++ x :: (m ++ y :: n)))
      ((r.ap x).ap (s.ap y)) := by
  refine (skip_feed ..).trans ?_
  rw [feed_cons]
  refine (((then_law ..).trans (pad_law ..)).feed _).trans ((skip_feed ..).trans ?_)
  rw [feed_cons]
  refine (((then_law ..).app (.refl y)).feed _).trans ?_
  refine ((lawB ..).feed _).trans ?_
  refine (((Same.refl _).app (((then_law ..).trans (lawC ..)).app (.refl y))).feed _).trans ?_
  refine (((Same.refl _).app (lawB ..)).feed _).trans ?_
  refine ((pad_law ..).feed _).trans ?_
  simpa only [List.append_nil,feed_nil] using skip_feed n [] ((r.ap x).ap (s.ap y))

@[simp] theorem dark_fork (l m n : ℕ) {r s : T} (hr : r.dark) (hs : s.dark) :
    (fork l m n r s).dark := by simp [fork, dark, hr, hs]

end Rx.R
end


section
namespace Rx.P
open R

def spine (p : P) (s : List P) := s.foldl app p

@[simp] theorem spine_nil (p : P) : spine p [] = p := rfl
theorem spine_cons (p x : P) (s : List P) : spine p (x::s) = spine (p.app x) s := rfl

theorem spine_ev (e : Env) (p : P) (s : List P) :
    ev e (spine p s) = feed (ev e p) (s.map (ev e)) := by
  induction s generalizing p with
  | nil => rfl
  | cons x s ih => rw [spine_cons,ih,List.map_cons,feed_cons,ev]

def output (k : ℕ) (z : T × T) : T := if 2 ≤ k then z.1.ap z.2 else z.1

def Safe (g : T × T → T) : Prop :=
  Continuous g ∧ ∀ z, dark z.1 → dark z.2 → dark (g z)

def Probe (i : ℕ) (p : P) (k : ℕ) : Prop :=
  ∃ (r u : T) (g : T × T → T), dark r ∧ dark u ∧ Safe g ∧
    ∀ z e, (∀ j, Below u (e j)) → Below (g z) (e i) →
      Below (output k z) (r.ap (ev e p))

theorem Probe.unpack {i p k} (h : Probe i p k) :
    ∃ (r u : T) (g : T × T → T), dark r ∧ dark u ∧ Safe g ∧
      ∀ z e, (∀ j, Below u (e j)) → Below (g z) (e i) →
        Below (output k z) (r.ap (ev e p)) := h

theorem liftHead (i : ℕ) (s : List P) : Probe i (spine (v i) s) 1 := by
  refine ⟨ident,bot,fun z => skip s.length z.1,rfl,rfl,⟨?_,?_⟩,?_⟩
  · have H (k : ℕ) : Continuous (skip k) := by
      induction k with
      | zero => exact continuous_id
      | succ k ih => exact (apR konst).comp ih
    exact (H _).comp continuous_fst
  · intro z hz _
    simpa using hz
  intro z e _ he
  rw [spine_ev,ev]
  have h := skip_feed (s.map (ev e)) [] z.1
  simp only [List.append_nil,List.length_map,feed_nil] at h
  exact h.symm.le.trans ((he.feed _).trans (lawI _).symm.le)

theorem liftOne {i : ℕ} {p : P} {k : ℕ} (h : Probe i p k) (j : ℕ) (l s : List P) :
    Probe i (spine (v j) (l ++ p :: s)) k := by
  obtain ⟨r,u,g,hr,hu,hg,h⟩ := h
  let t := pick l.length s.length r
  refine ⟨ident,join u t,g,rfl,by simp [dark,hu,t,hr],hg,?_⟩
  intro z e H he
  rw [spine_ev,ev,List.map_append,List.map_cons]
  have a := pick_law (l.map (ev e)) (s.map (ev e)) r (ev e p)
  simp only [List.length_map] at a
  exact (h z e (fun b => (subjoinL _ _).trans (H b)) he).trans
    (a.symm.le.trans ((((subjoinR _ _).trans (H j)).feed _).trans (lawI _).symm.le))

theorem liftBoth {i : ℕ} {p : P} (h : Probe i p 1) (l s : List P) :
    Probe i (spine (v i) (l ++ p :: s)) 2 := by
  obtain ⟨r,u,g,hr,hu,hg,h⟩ := h
  let t := fun z : T × T => pick l.length s.length (thenDo z.1 r)
  refine ⟨ident,u,fun z => join (t z) (g (z.2,z.2)),rfl,hu,⟨?_,?_⟩,?_⟩
  · exact join_cont ((pick_cont ..).comp ((apL r).comp ((apR comp).comp continuous_fst)))
      (hg.1.comp (continuous_snd.prodMk continuous_snd))
  · intro z h1 h2
    simp [dark,t,h1,hr,hg.2 (z.2,z.2) h2 h2]
  intro z e H he
  rw [spine_ev,ev,List.map_append,List.map_cons]
  have a := pick_law (l.map (ev e)) (s.map (ev e)) (thenDo z.1 r) (ev e p)
  simp only [List.length_map] at a
  have b := h (z.2,z.2) e H ((subjoinR _ _).trans he)
  exact ((Below.refl z.1).ap b).trans ((then_law ..).symm.le.trans
    (a.symm.le.trans ((((subjoinL _ _).trans he).feed _).trans (lawI _).symm.le)))

theorem liftTwo {i : ℕ} {p q : P} (h : Probe i p 1) (d : Probe i q 1) (j : ℕ)
    (l m n : List P) : Probe i (spine (v j) (l ++ p :: (m ++ q :: n))) 2 := by
  obtain ⟨r,u,g,hr,hu,hg,h⟩ := h
  obtain ⟨s,w,f,hs,hw,hf,d⟩ := d
  let t := fork l.length m.length n.length r s
  refine ⟨ident,join (join u w) t,fun z => join (g z) (f (z.2,z.2)),rfl,?_,⟨?_,?_⟩,?_⟩
  · simp [dark,t,hu,hw,dark_fork _ _ _ hr hs]
  · exact join_cont hg.1 (hf.1.comp (continuous_snd.prodMk continuous_snd))
  · intro z h1 h2
    simp [dark,hg.2 z h1 h2,hf.2 (z.2,z.2) h2 h2]
  intro z e H he
  simp only [spine_ev,ev,List.map_append,List.map_cons]
  have a := fork_law (l.map (ev e)) (m.map (ev e)) (n.map (ev e)) r s (ev e p) (ev e q)
  simp only [List.length_map] at a
  have b := h z e (fun i => (subjoinL _ _).trans ((subjoinL _ _).trans (H i))) ((subjoinL _ _).trans he)
  have c := d (z.2,z.2) e (fun i => (subjoinR _ _).trans ((subjoinL _ _).trans (H i))) ((subjoinR _ _).trans he)
  exact (b.ap c).trans (a.symm.le.trans ((((subjoinR _ _).trans (H j)).feed _).trans (lawI _).symm.le))

end Rx.P
end


section
namespace Rx.P
open R

def Refine (p q : P) := (∀ e, Same (ev e p) (ev e q)) ∧ ∀ j, num j q ≤ num j p

theorem Refine.refl (p : P) : Refine p p := ⟨fun _ => .refl _,fun _ => le_rfl⟩
theorem Refine.trans {p q r} (h : Refine p q) (g : Refine q r) : Refine p r :=
  ⟨fun e => (h.1 e).trans (g.1 e),fun j => (g.2 j).trans (h.2 j)⟩
theorem Refine.ap {p q a b} (h : Refine p q) (g : Refine a b) :
    Refine (p.app a) (q.app b) :=
  ⟨fun e => (h.1 e).app (g.1 e),fun j => Nat.add_le_add (h.2 j) (g.2 j)⟩

theorem Refine.args {p q} (h : Refine p q) (s : List P) :
    Refine (spine p s) (spine q s) := by
  induction s generalizing p q with
  | nil => exact h
  | cons a s ih => exact ih (h.ap (.refl a))

def Tight (i : ℕ) (p : P) := ∀ q, Refine p q → num i p ≤ num i q

theorem tighten (i : ℕ) (p : P) : ∃ q, Refine p q ∧ Tight i q := by
  classical
  have H : ∃ n, ∃ q, Refine p q ∧ num i q = n := ⟨_,p,.refl _,rfl⟩
  obtain ⟨q,h,e⟩ := Nat.find_spec H
  exact ⟨q,h,fun r g => e ▸ Nat.find_min' H ⟨r,h.trans g,rfl⟩⟩

theorem Tight.lower {i p q} (h : Tight i p) (g : Refine p q) : Tight i q :=
  fun _ b => (g.2 i).trans (h _ (g.trans b))

theorem Tight.left {i p q} (h : Tight i (app p q)) : Tight i p := by
  intro r g
  exact Nat.le_of_add_le_add_right (h _ (g.ap (.refl _)))

theorem Tight.right {i p q} (h : Tight i (app p q)) : Tight i q := by
  intro r g
  exact Nat.le_of_add_le_add_left (h _ ((Refine.refl _).ap g))

theorem Tight.inside {i p s} (h : Tight i (spine p s)) :
    Tight i p ∧ ∀ t ∈ s, Tight i t := by
  induction s generalizing p with
  | nil => exact ⟨h,by simp⟩
  | cons a s ih =>
    obtain ⟨b,c⟩ := ih (p := p.app a) h
    exact ⟨b.left, List.forall_mem_cons.mpr ⟨b.right,c⟩⟩

theorem Tight.expand {i p j} (h : Tight i p) (hj : num j p = 0) (hne : j ≠ i) :
    Tight i (p.app (v j)) := by
  intro q g
  have H : num j q ≤ 1 := by simpa [num,hj] using g.2 j
  have gr : Refine p (lam j q) := by
    constructor
    · intro e
      apply same_ext
      intro x
      have hh := g.1 (Function.update e j x)
      simp only [ev, Function.update_self] at hh
      exact ((ev_update hj e x).app (.refl x)).trans (hh.trans (lam_ev H e x).symm)
    · intro k
      rw [lam_num H]
      split
      · omega
      · rename_i hne'
        simpa [num,Ne.symm hne'] using g.2 k
  simpa [lam_num H,num,hne,hne.symm] using h _ gr

def Detect (i : ℕ) (p : P) :=
  Tight i p → 0 < num i p → Probe i p (num i p)

theorem Detect.up {i p q} (h : Detect i q) (g : Refine p q) : Detect i p := by
  intro hp hn
  have eq := le_antisymm (hp _ g) (g.2 i)
  rw [eq] at hn ⊢
  obtain ⟨r,u,f,hr,hu,hf,H⟩ := h (hp.lower g) hn
  exact ⟨r,u,f,hr,hu,hf,fun z e a b =>
    (H z e a b).trans ((Below.refl r).ap (g.1 e).symm.le)⟩

theorem Detect.eta {i p j} (h : Detect i (p.app (v j))) (hj : num j p = 0) (hne : j ≠ i) :
    Detect i p := by
  intro hp hn
  have E : num i (p.app (v j)) = num i p := by simp [num,hne]
  have H := h (hp.expand hj hne) (E.symm ▸ hn)
  rw [E] at H
  obtain ⟨r,u,g,hr,hu,hg,b⟩ := H
  let c := (swap.ap ident).ap u
  refine ⟨thenDo r c,u,g,by simp [c,dark,hr,hu],hu,hg,?_⟩
  intro z e A B
  have H1 := b z (Function.update e j u)
    (fun k => by by_cases hk : k = j <;> simp [hk,A,Below.refl])
    (by simpa [hne.symm] using B)
  simp only [ev,Function.update_self] at H1
  have l : Same (c.ap (ev e p)) ((ev (Function.update e j u) p).ap u) :=
    (lawC ..).trans (((lawI _).trans (ev_update hj e u)).app (.refl _))
  exact H1.trans ((then_law ..).trans ((Same.refl r).app l)).symm.le

end Rx.P
end


section
namespace Rx.P
open R

def how (i : ℕ) (s : List P) := (s.map (num i)).sum

@[simp] theorem how_cons (i p s) : how i (p::s) = num i p + how i s := by simp [how]
@[simp] theorem how_cat (i l r) : how i (l++r) = how i l + how i r := by simp [how]
theorem spine_num (i p s) : num i (spine p s) = num i p + how i s := by
  induction s generalizing p with
  | nil => simp [how]
  | cons a s ih => rw [spine_cons,ih,num,how_cons,add_assoc]

theorem first_pos (i s) (h : 0 < how i s) :
    ∃ l p r, s = l ++ p :: r ∧ how i l = 0 ∧ 0 < num i p := by
  induction s with
  | nil => simp [how] at h
  | cons a s ih =>
    rw [how_cons] at h
    by_cases H : 0 < num i a
    · exact ⟨[],a,s,rfl,rfl,H⟩
    obtain ⟨l,p,r,E,g,d⟩ := ih (by omega)
    exact ⟨a::l,p,r,by simp [E],by rw [how_cons];omega,d⟩

theorem Probe.eq {i p k l} (h : Probe i p k) (e : 2 ≤ k ↔ 2 ≤ l) : Probe i p l := by
  simpa only [Probe,output,e] using h

theorem detect_var (i j : ℕ) (s : List P) (hs : ∀ t ∈ s, Detect i t) :
    Detect i (spine (v j) s) := by
  intro ht hn
  have H (p) (hp : p ∈ s) (h : 0 < num i p) : Probe i p (num i p) :=
    hs _ hp (ht.inside.2 _ hp) h
  rw [spine_num,num] at hn ⊢
  by_cases h0 : how i s = 0
  · have hji : j = i := by split at hn <;> first | assumption | omega
    subst j
    rw [h0,if_pos rfl,add_zero]
    exact liftHead i s
  obtain ⟨l,p,r,rfl,hl,hp⟩ := first_pos i s (by omega)
  have ho := H p (by simp) hp
  rw [how_cat,hl,how_cons]
  by_cases h2 : 2 ≤ num i p
  · exact (liftOne ho j l r).eq (by omega)
  have ha : Probe i p 1 := ho.eq (by omega)
  by_cases hji : j = i
  · subst j
    rw [if_pos rfl]
    exact (liftBoth ha l r).eq (by omega)
  rw [if_neg hji]
  by_cases hr : how i r = 0
  · exact (liftOne ho j l r).eq (by omega)
  obtain ⟨m,q,n,rfl,hm,hq⟩ := first_pos i r (by omega)
  have hb := H q (by simp) hq
  rw [how_cat,how_cons]
  by_cases hq2 : 2 ≤ num i q
  · have c := liftOne hb j (l ++ p :: m) n
    rw [List.append_assoc,List.cons_append] at c
    exact c.eq (by omega)
  exact (liftTwo ha (hb.eq (by omega)) j l m n).eq (by omega)

def fuel (s : List P) := (s.map (fun p => mass p + 1)).sum
@[simp] theorem fuel_cons (p s) : fuel (p :: s) = mass p + 1 + fuel s := by simp [fuel]
@[simp] theorem fuel_append (l s) : fuel (l ++ s) = fuel l + fuel s := by simp [fuel]
theorem mass_spine (p s) : mass (spine p s) = mass p + fuel s := by
  induction s generalizing p with
  | nil => simp [fuel]
  | cons a s ih => rw [spine_cons,ih,mass,fuel_cons]; omega

theorem Detect.pad {i : ℕ} {p : P}
    (h : ∀ a b c, Detect i (((p.app (v a)).app (v b)).app (v c))) :
    Detect i p := by
  obtain ⟨a,ha⟩ := upper p
  let j := a + i + 1
  have h0 : num j p = 0 := ha _ (by unfold j;omega)
  have h1 : num (j+1) p = 0 := ha _ (by unfold j;omega)
  have h2 : num (j+2) p = 0 := ha _ (by unfold j;omega)
  apply Detect.eta (j := j) _ h0 (by unfold j;omega)
  apply Detect.eta (j := j+1) _ (by simp [num,h1]) (by unfold j;omega)
  apply Detect.eta (h j (j+1) (j+2)) _ (by unfold j;omega)
  simp [num,h2]

theorem spine_snoc (p s a) : app (spine p s) a = spine p (s ++ [a]) := by
  simp [spine]

theorem three (s : List P) (a b c : P) :
    ∃ x y z t, s ++ [a,b,c] = x :: y :: z :: t := by
  cases s with
  | nil => exact ⟨_,_,_,_,rfl⟩
  | cons x s =>
    cases s with
    | nil => exact ⟨_,_,_,_,rfl⟩
    | cons y s =>
      cases s <;> exact ⟨_,_,_,_,rfl⟩

end Rx.P

namespace Rx.P
open R

theorem pure_head (p : P) :
    ∃ h s, p = spine h s ∧ ((∃ i, h = v i) ∨ h = I ∨ h = K ∨ h = B ∨ h = C) := by
  induction p with
  | app p q ih _ =>
    obtain ⟨h,s,rfl,hc⟩ := ih
    exact ⟨h,_,spine_snoc h s q,hc⟩
  | v i => exact ⟨v i,[],rfl,.inl ⟨i,rfl⟩⟩
  | _ => exact ⟨_,[],rfl,by simp⟩

theorem reduceHead (h x y z : P) (hh : h = I ∨ h = K ∨ h = B ∨ h = C) :
    ∃ t, Refine (((h.app x).app y).app z) t ∧
      mass t ≤ mass x + mass y + mass z + 2 := by
  rcases hh with rfl|rfl|rfl|rfl
  · exact ⟨(x.app y).app z,⟨fun e => ((lawI _).app (.refl _)).app (.refl _),
      by intro j; simp [num]⟩,by simp only [mass]; omega⟩
  · exact ⟨x.app z,⟨fun e => (lawK ..).app (.refl _),by intro j; simp [num]⟩,
      by simp only [mass]; omega⟩
  · exact ⟨x.app (y.app z),⟨fun e => lawB ..,by intro j; simp [num,add_assoc]⟩,
      by simp only [mass]; omega⟩
  · exact ⟨(x.app z).app y,⟨fun e => lawC ..,by intro j; simp only [num]; omega⟩,
      by simp only [mass]; omega⟩

theorem detect (i : ℕ) (p : P) : Detect i p := by
  suffices H : ∀ n : ℕ, ∀ t, t.mass = n → Detect i t from H _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    obtain ⟨h,s,rfl,hc⟩ := pure_head t
    rw [mass_spine] at ht
    rcases hc with ⟨j,rfl⟩|hc
    · apply detect_var
      intro t h
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
      rw [fuel_append,fuel_cons] at ht
      exact ih t.mass (by omega) _ rfl
    have hh : mass h = 12 := by rcases hc with rfl|rfl|rfl|rfl <;> rfl
    apply Detect.pad
    intro a b c
    simp only [spine_snoc,List.append_assoc,List.cons_append,List.nil_append]
    obtain ⟨x,y,z,u,H⟩ := three s (v a) (v b) (v c)
    rw [H,spine_cons,spine_cons,spine_cons]
    obtain ⟨r,R,G⟩ := reduceHead h x y z hc
    apply Detect.up _ (R.args u)
    have E := congrArg fuel H
    simp only [fuel_append,fuel_cons,mass, show fuel [] = 0 from rfl] at E
    apply ih (mass (spine r u)) _ _ rfl
    rw [mass_spine]
    omega

end Rx.P
end


section
open Filter Topology
namespace Rx.P
open R

def base (i : ℕ) (u x : T) : Env := Function.update (fun _ => u) i x

theorem base_dark {u x : T} (hu : dark u) (hx : dark x) (i j : ℕ) :
    dark (base i u x j) := by
  by_cases h : j = i <;> simp [base,h,hx,hu]

theorem base_lower (u x : T) (i j : ℕ) : Below u (base i u (join u x) j) := by
  by_cases h : j = i
  · subst j
    simp [base]
    exact subjoinL _ _
  · simp [base,h,Below.refl]

theorem Probe.sensitive {i p k} (H : Probe i p k) :
    ∃ (u x y : T), ¬ Same (ev (base i u x) p) (ev (base i u y) p) := by
  obtain ⟨r,u,g,hr,hu,hg,h⟩ := H
  refine ⟨u,join u (g (top,top)),bot,?_⟩
  intro eq
  have a := h (top,top) _ (base_lower u _ i)
    (by simp only [base,Function.update_self];exact subjoinR _ _) []
  have b := ((Same.refl r).app eq).atS []
  have c := dark_zero (r.ap (ev (base i u bot) p)) []
    (by simp [dark,hr,ev_dark (base_dark hu (x := bot) rfl i)]) rfl
  rw [b,c] at a
  unfold output at a
  split at a <;> norm_num [run] at a

theorem Probe.not_cont {i p k} (H : Probe i p k) (hk : 2 ≤ k) :
    ∃ (u : T), ¬ Continuous (fun x => ev (base i u x) p) := by
  obtain ⟨r,u,g,hr,hu,hg,h⟩ := H
  refine ⟨u,?_⟩
  intro hc
  let f := fun z => join u (g z)
  have hf : Continuous f := join_cont continuous_const hg.1
  let V := fun z => r.ap (ev (base i u (f z)) p)
  have hv : Continuous V := (apR r).comp (hc.comp hf)
  have h0 : run (V (cut,bot)) [] = 0 := by
    have Hf : dark (f (cut,bot)) := by simp [f,dark,hu,hg.2 (cut,bot) rfl rfl]
    exact dark_zero _ _ (by simp [V,dark,hr,ev_dark (base_dark hu Hf i)]) rfl
  have hL : ∀ n : ℕ, 1 ≤ run (V (ping n,pong n)) [] := by
    intro n
    have a := h (ping n,pong n) _ (base_lower u _ i)
      (by simp only [base,Function.update_self]; exact subjoinR _ _) []
    rw [output,if_pos hk,run] at a
    exact (signal n).symm.le.trans a
  have hT := ((obCont []).comp hv).continuousAt.tendsto.comp
    (tend_ping.prodMk_nhds tend_pong)
  have hh : 1 ≤ run (V (cut,bot)) [] :=
    ge_of_tendsto hT (Eventually.of_forall hL)
  linarith

end Rx.P
end


section
open Filter Topology Set
namespace Rx
open R

abbrev D := ↥(range (run : T → List T → ℝ))
def quoteT : T → D := rangeFactorization run
theorem onto : Function.Surjective quoteT := rangeFactorization_surjective
def raw : D → T := Function.surjInv onto
@[simp] theorem quote_raw (x : D) : quoteT (raw x) = x := Function.surjInv_eq onto _
theorem raw_same (x : T) : Same (raw (quoteT x)) x :=
  congrArg Subtype.val (quote_raw (quoteT x))
theorem quote_eq {x y : T} (h : Same x y) : quoteT x = quoteT y := Subtype.ext h

theorem quote_cont : Continuous quoteT := ind.continuous.subtype_mk _
theorem raw_cont : Continuous raw := by
  apply ind.continuous_iff.mpr
  have E : run ∘ raw = (Subtype.val : D → List T → ℝ) :=
    funext fun x => congrArg Subtype.val (quote_raw x)
  rw [E]
  exact continuous_subtype_val

theorem read_cont (s : List T) : Continuous (fun x : D => x.val s) :=
  (continuous_apply s).comp continuous_subtype_val

def act (f x : D) : D := quoteT ((raw f).ap (raw x))

theorem actL (x : D) : Continuous (fun f => act f x) :=
  quote_cont.comp ((apL _).comp raw_cont)
theorem actR (f : D) : Continuous (act f) := quote_cont.comp ((apR _).comp raw_cont)

theorem act_q (f x : T) : act (quoteT f) (quoteT x) = quoteT (f.ap x) :=
  quote_eq ((raw_same f).app (raw_same x))

theorem run_le (x : T) (s : List T) : x.run s ≤ 1 := by
  induction x, s using run.induct <;> rw [run] <;> first | assumption | (norm_num <;> grind)

theorem cap_cont : Continuous (fun p : ℝ × T => cap p.1 p.2) := by
  apply contT.mpr
  intro s
  simp only [run]
  exact (continuous_fst.max continuous_const).min ((obCont s).comp continuous_snd)

def ray (x : D) (r : ℝ) := quoteT (cap r (raw x))
theorem rayCont (x : D) : Continuous (ray x) :=
  quote_cont.comp (cap_cont.comp (continuous_id.prodMk continuous_const))

theorem ray0 (x : D) : ray x 0 = quoteT bot := by
  apply quote_eq
  apply funext
  intro s
  simp only [run,max_self,min_eq_left (nonneg _ _)]

theorem ray1 (x : D) : ray x 1 = x := by
  refine Eq.trans ?_ (quote_raw x)
  apply quote_eq
  apply funext
  intro s
  rw [run,max_eq_left (by norm_num : (0:ℝ) ≤ 1),min_eq_right (run_le ..)]

instance : Nonempty D := ⟨quoteT bot⟩
instance : PreconnectedSpace D := by
  apply preconnectedSpace_iff_univ.mpr
  apply isPreconnected_of_forall_pair
  intro x _ y _
  exact ⟨_,subset_univ (range (ray x) ∪ range (ray y)),Or.inl ⟨1,ray1 x⟩,
    Or.inr ⟨1,ray1 y⟩,IsPreconnected.union (quoteT bot) ⟨0, ray0 x⟩ ⟨0, ray0 y⟩
      (isPreconnected_range (rayCont x)) (isPreconnected_range (rayCont y))⟩

instance : ConnectedSpace D := ⟨inferInstance⟩

inductive Seed where
  | var | bot | top | ident | konst | comp | swap | cut
  | ap (x y : Seed)
  | join (x y : Seed)
  | cap (v : ℚ) (x : Seed)
  deriving Countable

def seed : Seed → T
  | .var => var ()
  | .bot => bot
  | .top => top
  | .ident => ident
  | .konst => konst
  | .comp => comp
  | .swap => swap
  | .cut => cut
  | .ap x y => ap (seed x) (seed y)
  | .join x y => join (seed x) (seed y)
  | .cap v x => cap v (seed x)

theorem approx2 {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} (f : X → Y → Z)
    (h : ∀ x, Continuous (f x)) (k : ∀ y, Continuous (fun x => f x y))
    {x : X} {y : Y} (hx : x ∈ closure A) (hy : y ∈ closure B)
    (l : ∀ x ∈ A, ∀ y ∈ B, f x y ∈ C) : f x y ∈ closure C := by
  have t := map_mem_closure (t := closure C) (h x) hy
    (fun z hz => map_mem_closure (f := fun w => f w z) (t := C) (k z) hx (fun w hw => l w hw z hz))
  rwa [closure_closure] at t

theorem seed_dense : DenseRange seed := by
  intro t
  induction t with
  | var => exact subset_closure ⟨.var,rfl⟩
  | bot => exact subset_closure ⟨.bot,rfl⟩
  | top => exact subset_closure ⟨.top,rfl⟩
  | ident => exact subset_closure ⟨.ident,rfl⟩
  | konst => exact subset_closure ⟨.konst,rfl⟩
  | comp => exact subset_closure ⟨.comp,rfl⟩
  | swap => exact subset_closure ⟨.swap,rfl⟩
  | cut => exact subset_closure ⟨.cut,rfl⟩
  | ap f x h k =>
    apply approx2 ap apR apL h k
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨.ap u v,rfl⟩
  | join f x h k =>
    apply approx2 join (fun _ => join_cont continuous_const continuous_id)
      (fun _ => join_cont continuous_id continuous_const) h k
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨.join u v,rfl⟩
  | cap r x h =>
    apply approx2 cap (fun _ => cap_cont.comp (continuous_const.prodMk continuous_id))
      (fun _ => cap_cont.comp (continuous_id.prodMk continuous_const))
      (Rat.denseRange_cast r) h
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨.cap u v,rfl⟩

instance : TopologicalSpace.SeparableSpace D :=
  ⟨⟨_,countable_range _,onto.denseRange.comp seed_dense quote_cont⟩⟩
end Rx
end


section
open Filter Topology Set Cardinal
namespace Rx
open R

theorem read_ext {x y : D}
    (h : ∀ s : List Seed, x.val (s.map seed) = y.val (s.map seed)) : x = y := by
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  apply quote_eq
  apply funext
  intro s
  change ∀ t : List Seed, run x (t.map seed) = run y (t.map seed) at h
  induction s generalizing x y with
  | nil => exact h []
  | cons a s ih =>
    have H (b : Seed) : run x (seed b :: s) = run y (seed b :: s) := by
      have e := ih (x.ap (seed b)) (y.ap (seed b)) (fun l => by
        simpa only [List.map_cons, run] using h (b::l))
      simpa only [run] using e
    exact congrFun (seed_dense.equalizer (argTest x s).cont (argTest y s).cont (funext H)) a

theorem arrow_bound {A B : Type} [Countable A] (h : #B ≤ 𝔠) : #(A → B) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right h).trans ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans
    continuum_power_aleph0.le)

theorem cardD : #D ≤ 𝔠 := by
  let f : D → List Seed → ℝ := fun x s => x.val (s.map seed)
  have h : Function.Injective f := fun _ _ he => read_ext (congrFun he)
  exact (mk_le_of_injective h).trans (arrow_bound mk_real.le)

theorem range_big {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → ℝ} (h : Continuous f) {x y : A} (hne : f x ≠ f y) :
    𝔠 ≤ #(range f) := by
  rcases hne.lt_or_gt with lt|lt
  · rw [← mk_Icc_real lt]
    exact mk_le_mk_of_subset ((isPreconnected_range h).Icc_subset ⟨x,rfl⟩ ⟨y,rfl⟩)
  · rw [← mk_Icc_real lt]
    exact mk_le_mk_of_subset ((isPreconnected_range h).Icc_subset ⟨y,rfl⟩ ⟨x,rfl⟩)

theorem distinct : quoteT bot ≠ quoteT top := by
  intro e
  have E : (bot : T).run [] = top.run [] := congrFun (congrArg Subtype.val e) []
  norm_num [run] at E

end Rx
end


section
open Set Topology Filter
namespace Rx

abbrev Y (ι : Type) := ι → D
variable {ι : Type} {S : Set (Y ι)}

def Full (S : Set (Y ι)) := ∀ J : Set ι, J.Countable → ∀ x : Y ι, ∃ y : S, EqOn y.val x J

theorem splice_cont (J : Set ι) [∀ j, Decidable (j ∈ J)] (y : Y ι) :
    Continuous (fun x : Y ι => J.piecewise x y) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ J
  · simpa [piecewise,h] using (continuous_apply i : Continuous (fun x : Y ι => x i))
  · simp only [piecewise,h]
    exact continuous_const

theorem close_box {f : S → ℝ} (hf : Continuous f) (x : S) (ε : ℝ) (he : 0 < ε) :
    ∃ (J : Finset ι) (U : Set (Y ι)), IsOpen U ∧ x.val ∈ U ∧
      (∀ y : S, y.val ∈ U → dist (f y) (f x) < ε) ∧
      ∀ y z : Y ι, y ∈ U → EqOn z y (J : Set ι) → z ∈ U := by
  obtain ⟨O,hO,E⟩ := isOpen_induced_iff.mp
    (IsOpen.preimage hf (Metric.isOpen_ball (x := f x) (ε := ε)))
  have xx : x.val ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rw [E]
    exact Metric.mem_ball_self (x := f x) he
  obtain ⟨J,u,h,g⟩ := isOpen_pi_iff.mp hO _ xx
  refine ⟨J,_,isOpen_set_pi J.finite_toSet (fun i hi => (h i hi).1),
    (fun i hi => (h i hi).2),?_,?_⟩
  · intro y hy
    have H : y ∈ Subtype.val ⁻¹' O := g hy
    rw [E] at H
    exact H
  · intro y z hy hz i hi
    rw [hz hi]
    exact hy i hi

theorem depends {f : S → ℝ} (hf : Continuous f) (d : ℕ → Y ι)
    (hd : DenseRange d) (hs : ∀ n, d n ∈ S) :
    ∃ J : Set ι, J.Countable ∧ ∀ x y : S, EqOn x.val y.val J → f x = f y := by
  classical
  let a : ℕ → S := fun n => ⟨d n,hs n⟩
  let eps : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  choose K U hu ha hb hc using fun n k => close_box hf (a n) (eps k) (by unfold eps; positivity)
  let J := ⋃ n, ⋃ k, (K n k : Set ι)
  refine ⟨J,countable_iUnion (fun _ => countable_iUnion (fun _ => Finset.countable_toSet _)),?_⟩
  intro x y he
  by_contra hn
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < dist (f x) (f y) / 3 from
    div_pos (dist_pos.mpr hn) (by norm_num))
  have ep : 0 < eps k := by unfold eps; positivity
  obtain ⟨_,V,hV,hx,hX,_⟩ := close_box hf x _ ep
  obtain ⟨_,W,hW,hy,hY,_⟩ := close_box hf y _ ep
  let g : Y ι → Y ι := fun z => J.piecewise z y.val
  have E : g x.val = y.val := by
    funext j
    by_cases h : j ∈ J
    · simp [g,h,he h]
    · simp [g,h]
  obtain ⟨n,h1,h2⟩ := hd.exists_mem_open
    (hV.inter (hW.preimage (splice_cont J y.val))) ⟨x.val,hx,show g x.val ∈ W by rwa [E]⟩
  have h3 : g (d n) ∈ U n k := hc n k (d n) _ (ha n k) (fun i hi =>
    J.piecewise_eqOn (d n) y.val (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k,hi⟩⟩))
  obtain ⟨m,hm,hw⟩ := hd.exists_mem_open ((hu n k).inter hW) ⟨_,h3,h2⟩
  have u := hX (a n) h1
  have v := hb n k (a m) hm
  have w := hY (a m) hw
  rw [dist_comm] at u v
  have e : eps k < dist (f x) (f y) / 3 := hk
  linarith [dist_triangle4 (f x) (f (a n)) (f (a m)) (f y)]

end Rx

namespace Rx
variable {ι : Type} {S : Set (Y ι)}

theorem Full.extend_real (h : Full S) (d : ℕ → Y ι) (hd : DenseRange d)
    (hs : ∀ n, d n ∈ S) (f : S → ℝ) (hf : Continuous f) :
    ∃ g : Y ι → ℝ, Continuous g ∧ ∀ x : S, g x.val = f x := by
  classical
  obtain ⟨J,cJ,hJ⟩ := depends hf d hd hs
  choose r hr using h J cJ
  let g : Y ι → ℝ := fun x => f (r x)
  refine ⟨g,Metric.continuous_iff'.mpr ?_, fun x => hJ _ _ (hr _)⟩
  intro x ε he
  obtain ⟨K,U,hU,hx,a,b⟩ := close_box hf (r x) ε he
  let v : Y ι → Y ι := fun y => J.piecewise y (r x).val
  have E : v x = (r x).val := by
    funext j
    by_cases hj : j ∈ J
    · simp [v,hj,hr x hj]
    · simp [v,hj]
  have H : ∀ᶠ y in 𝓝 x, v y ∈ U :=
    (splice_cont J (r x).val).continuousAt.eventually (hU.eventually_mem (show v x ∈ U by rwa [E]))
  filter_upwards [H] with y hy
  obtain ⟨z,hz⟩ := h (J ∪ (K : Set ι)) (cJ.union K.countable_toSet) (v y)
  have heq : EqOn z.val (r y).val J := fun j hj =>
    (hz (Or.inl hj)).trans ((J.piecewise_eqOn y _ hj).trans (hr y hj).symm)
  unfold g
  rw [← hJ z (r y) heq]
  exact a z (b _ _ hy (fun j hj => hz (Or.inr hj)))

theorem Full.extendD (h : Full S) (d : ℕ → Y ι) (hd : DenseRange d)
    (hs : ∀ n, d n ∈ S) (f : S → D) (hf : Continuous f) :
    ∃ g : Y ι → D, Continuous g ∧ ∀ x : S, g x.val = f x := by
  choose G hG eG using fun s => h.extend_real d hd hs (fun x => (f x).val s)
    ((read_cont s).comp hf)
  choose K cK hK using fun s => depends (S := Set.univ) (f := fun x => G s x.val)
    ((hG s).comp continuous_subtype_val) d hd (fun _ => Set.mem_univ _)
  let J := ⋃ u : List Seed, K (u.map seed)
  have cJ : J.Countable := countable_iUnion (fun _ => cK _)
  choose r hr using h J cJ
  let g : Y ι → D := fun x => f (r x)
  have H (x : Y ι) (y : S) (hy : EqOn y.val x J) : g x = f y := by
    apply read_ext
    intro l
    unfold g
    rw [← eG,← eG]
    exact hK _ ⟨(r x).val,trivial⟩ ⟨y.val,trivial⟩ (fun j hj =>
      (hr x (mem_iUnion.mpr ⟨l,hj⟩)).trans (hy (mem_iUnion.mpr ⟨l,hj⟩)).symm)
  refine ⟨g,Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi fun s => ?_),
    fun x => H x.val x (eqOn_refl ..)⟩
  convert hG s using 1
  funext x
  obtain ⟨y,hy⟩ := h _ (cJ.union (cK s)) x
  change (g x).val s = G s x
  rw [H x y (fun j hj => hy (Or.inl hj)),← eG]
  exact hK _ ⟨y.val,trivial⟩ ⟨x,trivial⟩ (fun j hj => hy (Or.inr hj))

end Rx

namespace Rx
variable {ι : Type} {S : Set (Y ι)}

theorem Full.connected (h : Full S) (d : ℕ → Y ι) (hd : DenseRange d)
    (hs : ∀ n, d n ∈ S) : ConnectedSpace S := by
  classical
  have H : PreconnectedSpace S := by
    apply preconnectedSpace_iff_clopen.mpr
    intro U hU
    rcases U.eq_empty_or_nonempty with emp|⟨b,hb⟩
    · exact Or.inl emp
    right
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    obtain ⟨g,hg,e⟩ := h.extend_real d hd hs (U.indicator (fun _ => 1))
      (hU.continuous_indicator continuous_const)
    have h0 : g a.val = 0 := (e a).trans (indicator_of_notMem ha _)
    have h1 : g b.val = 1 := (e b).trans (indicator_of_mem hb _)
    obtain ⟨z,hz⟩ := intermediate_value_univ a.val b.val hg
      (show (1/2:ℝ) ∈ Icc _ _ by rw [h0,h1];norm_num)
    have g2 : (fun x => g x * g x) = g := by
      apply hd.equalizer (hg.mul hg) hg
      funext n
      have hgn : g (d n) = _ := e (⟨d n,hs n⟩ : S)
      change g (d n) * g (d n) = g (d n)
      rw [hgn]
      by_cases hh : (⟨d n,hs n⟩ : S) ∈ U <;> simp [hh]
    have := congrFun g2 z
    norm_num [hz] at this
  exact ⟨⟨⟨_,hs 0⟩⟩⟩

theorem Full.extendY (h : Full S) (d : ℕ → Y ι) (hd : DenseRange d)
    (hs : ∀ n, d n ∈ S) (f : S → S) (hf : Continuous f) :
    ∃ g : Y ι → Y ι, Continuous g ∧ ∀ x : S, g x.val = (f x).val := by
  choose g hg eg using fun i => h.extendD d hd hs (fun x => (f x).val i)
    ((continuous_apply i).comp (continuous_subtype_val.comp hf))
  exact ⟨fun x i => g i x,continuous_pi hg,fun x => funext (fun i => eg i x)⟩
end Rx
end


section
open Set Cardinal Filter
namespace Rx

abbrev Idx := (𝔠 : Cardinal.{0}).ord.ToType
abbrev Label := ℕ ⊕ Idx
abbrev Col := (Σ s : Finset Label, ↥s → D) × ℝ
abbrev Row := Y Col

theorem prod_bound {A B : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ) (ha : #A ≤ κ)
    (hb : #B ≤ κ) : #(A × B) ≤ κ := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le hk ha hb

theorem cardLabel : #Label ≤ 𝔠 := by
  rw [mk_sum,lift_id,lift_id,mk_nat,mk_ord_toType]
  exact add_le_of_le aleph0_le_continuum aleph0_le_continuum le_rfl

theorem fins_bound {A : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ) (ha : #A ≤ κ) :
    #(Finset A) ≤ κ := by
  classical
  exact (mk_le_of_injective (f := Finset.toList) (by
    intro a b h; simpa using congrArg List.toFinset h)).trans
    ((mk_list_le_max A).trans (max_le hk ha))

theorem cardCol : #Col ≤ 𝔠 := by
  apply prod_bound aleph0_le_continuum _ mk_real.le
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le aleph0_le_continuum
    (fins_bound aleph0_le_continuum cardLabel) (ciSup_le' fun _ => arrow_bound cardD))

abbrev Pattern := Σ n : ℕ, (Fin n → Bool) → ℕ
instance : Nonempty Pattern := ⟨⟨0,fun _ => 0⟩⟩

theorem hit_frequently {A : Type} [Countable A] [Nonempty A] :
    ∃ f : ℕ → A, ∀ a N, ∃ n ≥ N, f n = a := by
  obtain ⟨g,hg⟩ := exists_surjective_nat A
  refine ⟨fun n => g (Nat.unpair n).1,fun a N => ?_⟩
  obtain ⟨m,rfl⟩ := hg a
  exact ⟨Nat.pair m N,Nat.right_le_pair ..,by simp⟩

theorem samples : ∃ d : ℕ → Row, ∀ (F : Finset Col) (u : Col → Set D),
    (∀ i ∈ F, IsOpen (u i) ∧ (u i).Nonempty) → ∀ N, ∃ n ≥ N, ∀ i ∈ F, d n i ∈ u i := by
  classical
  have b : #Col ≤ #(ℕ → Bool) := by
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_bool]
    exact cardCol
  obtain ⟨j⟩ := b
  let code (n : ℕ) (i : Col) : Fin n → Bool := fun k => j i k
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq D
  obtain ⟨f,hf⟩ := hit_frequently (A := Pattern)
  refine ⟨fun n i => q ((f n).2 (code (f n).1 i)),fun F u h N => ?_⟩
  have E : ∀ᶠ n in atTop, ∀ i ∈ F, ∀ k ∈ F, code n i = code n k → i = k := by
    apply F.finite_toSet.eventually_all.mpr
    intro i hi
    apply F.finite_toSet.eventually_all.mpr
    intro k hk
    by_cases h : i = k
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨m,hm⟩ := Function.ne_iff.mp (j.injective.ne h)
    filter_upwards [eventually_gt_atTop m] with n hn
    intro eq
    exact (hm (congrFun eq ⟨m,hn⟩)).elim
  obtain ⟨n,hn⟩ := E.exists
  let c : ↥F → Fin n → Bool := fun i => code n i
  have hc : Function.Injective c := fun x y e => Subtype.ext (hn _ x.2 _ y.2 e)
  choose a ha using fun i : ↥F => hq.exists_mem_open (h _ i.2).1 (h _ i.2).2
  obtain ⟨k,hk,hf'⟩ := hf ⟨n,Function.extend c a (fun _ => 0)⟩ N
  refine ⟨k,hk,fun i hi => ?_⟩
  dsimp only
  rw [hf']
  change q (Function.extend c a (fun _ => 0) (c ⟨i,hi⟩)) ∈ u i
  rw [hc.extend_apply]
  exact ha ⟨i,hi⟩
end Rx
end


section
open Set Cardinal
namespace Rx

def Tiny {α : Type} (s : Set α) := #s < 𝔠
variable {α β : Type} {s t : Set α}
theorem Tiny.sub (h : Tiny t) (hst : s ⊆ t) : Tiny s := (mk_le_mk_of_subset hst).trans_lt h
theorem tiny_count (h : s.Countable) : Tiny s := by
  let := h.to_subtype
  exact mk_le_aleph0.trans_lt aleph0_lt_continuum

theorem Tiny.union (h : Tiny s) (g : Tiny t) : Tiny (s ∪ t) := by
  let k := max ℵ₀ (max #s #t)
  exact (mk_union_le s t).trans_lt ((add_le_of_le (le_max_left ℵ₀ (max #s #t))
    (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))).trans_lt
    (max_lt aleph0_lt_continuum (max_lt h g)))

theorem Tiny.ins (h : Tiny s) (a : α) : Tiny (insert a s) := by
  rw [← singleton_union]
  exact (tiny_count (countable_singleton _)).union h

theorem Tiny.img (h : Tiny s) (f : α → β) : Tiny (f '' s) := mk_image_le.trans_lt h

theorem Tiny.miss (h : Tiny t) (g : ¬ Tiny s) : ∃ a ∈ s, a ∉ t := by
  by_contra! e
  exact g (h.sub e)

open scoped Classical in
def proto (a : Label) (j : Col) : D :=
  if h : a ∈ j.1.1 then j.1.2 ⟨a,h⟩ else
    match a with
    | .inl n => samples.choose n j
    | .inr _ => quoteT R.bot

def d (n : ℕ) : Row := proto (.inl n)

theorem dense_d : DenseRange d := by
  classical
  intro x
  apply mem_closure_iff.mpr
  intro O hO hx
  obtain ⟨F,u,h,g⟩ := isOpen_pi_iff.mp hO _ hx
  let tag : Label → ℕ := Sum.elim id (fun _ => 0)
  obtain ⟨N,hN⟩ := (F.finite_toSet.biUnion (t := fun j : Col => tag '' (j.1.1 : Set Label))
    fun j _ => j.1.1.finite_toSet.image tag).bddAbove
  obtain ⟨n,hn,hu⟩ := samples.choose_spec F u (fun i hi => ⟨(h i hi).1,_,(h i hi).2⟩) (N+1)
  refine ⟨d n,g ?_,n,rfl⟩
  intro j hj
  have he : Sum.inl n ∉ j.1.1 := fun hm =>
    Nat.not_le_of_lt hn (hN (mem_biUnion hj ⟨_,hm,rfl⟩) : n ≤ N)
  simpa [d,proto,he] using hu j hj

def Near (A : Label → Row) := ∀ a, Tiny {j | A a j ≠ proto a j}

theorem Near.rich {A : Label → Row} (h : Near A) (F : Finset Label) (v : Label → D) :
    ¬ Tiny {j | ∀ a ∈ F, A a j = v a} := by
  classical
  let bad (s : Finset Label) := {j | ∃ a ∈ s, A a j ≠ proto a j}
  have small : Tiny (bad F) := by
    induction F using Finset.induction_on with
    | empty => simpa [bad] using tiny_count (countable_empty (α := Col))
    | @insert a s _ ih =>
      apply ((h a).union ih).sub
      rintro j ⟨b,hb,ne⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact Or.inl ne
      · exact Or.inr ⟨b,hb,ne⟩
  intro tiny
  let f (r : ℝ) : Col := (⟨F,fun a => v a.val⟩,r)
  have incl : range f ⊆ bad F ∪ {j | ∀ a ∈ F, A a j = v a} := by
    rintro j ⟨r,rfl⟩
    refine or_iff_not_imp_left.mpr fun hn a ha => ?_
    have he : A a (f r) = proto a (f r) := by_contra fun ne => hn ⟨a,ha,ne⟩
    rw [he]
    simp [proto,f,ha]
  have hi : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  have hb : #(range f) < 𝔠 := (small.union tiny).sub incl
  exact (not_le_of_gt hb) (mk_real ▸ mk_le_of_injective (f := rangeFactorization f)
    (fun _ _ h => hi (congrArg Subtype.val h)))
end Rx
end


section
open Set Cardinal
namespace Rx
open R P
def applyRow (f x : Row) : Row := fun i => act (f i) (x i)
def evalRow (e : ℕ → Row) (p : P) : Row := fun i => quoteT (ev (fun n => raw (e n i)) p)

theorem eval_var (e : ℕ → Row) (n : ℕ) : evalRow e (.v n) = e n := by
  funext i; exact quote_raw _

theorem eval_app (e : ℕ → Row) (p q : P) :
    evalRow e (.app p q) = applyRow (evalRow e p) (evalRow e q) := by
  funext i; exact (act_q _ _).symm

inductive Gen (S : Set Row) : Row → Prop where
  | var {x} : x ∈ S → Gen S x
  | I : Gen S (fun _ => quoteT ident)
  | K : Gen S (fun _ => quoteT konst)
  | B : Gen S (fun _ => quoteT comp)
  | C : Gen S (fun _ => quoteT swap)
  | app {f x} : Gen S f → Gen S x → Gen S (applyRow f x)

variable {S U : Set Row} {x y : Row} {A : Label → Row} {V : Set Label}
theorem Gen.mono (h : Gen S y) (hu : S ⊆ U) : Gen U y := by
  induction h with
  | var h => exact .var (hu h)
  | app _ _ ih jh => exact .app ih jh
  | I => exact .I
  | K => exact .K
  | B => exact .B
  | C => exact .C

theorem gen_eval (e : ℕ → Row) (he : ∀ i, e i ∈ S) (p : P) : Gen S (evalRow e p) := by
  induction p with
  | v n => rw [eval_var]; exact .var (he _)
  | I => exact .I
  | K => exact .K
  | B => exact .B
  | C => exact .C
  | app _ _ ih jh => rw [eval_app]; exact .app ih jh

theorem finite_rep (h : Gen (insert x (A '' V)) y) :
    ∃ F : Finset Label, (↑F : Set Label) ⊆ V ∧
      ∀ e : ℕ → Row, e 0 = x → (∀ a ∈ F, A a ∈ range e) → ∃ p, evalRow e p = y := by
  classical
  induction h with
  | var h =>
    rcases h with rfl|⟨a,ha,rfl⟩
    · exact ⟨∅,by simp,fun e he _ => ⟨.v 0,(eval_var ..).trans he⟩⟩
    · refine ⟨{a},by simpa,fun e _ h => ?_⟩
      obtain ⟨n,hn⟩ := h a (by simp)
      exact ⟨.v n,(eval_var ..).trans hn⟩
  | I => exact ⟨∅,by simp,fun _ _ _ => ⟨.I,rfl⟩⟩
  | K => exact ⟨∅,by simp,fun _ _ _ => ⟨.K,rfl⟩⟩
  | B => exact ⟨∅,by simp,fun _ _ _ => ⟨.B,rfl⟩⟩
  | C => exact ⟨∅,by simp,fun _ _ _ => ⟨.C,rfl⟩⟩
  | app _ _ ih jh =>
    obtain ⟨F,hF,u⟩ := ih
    obtain ⟨G,hG,v⟩ := jh
    refine ⟨F ∪ G,by simpa using union_subset hF hG,fun e he h => ?_⟩
    obtain ⟨p,hp⟩ := u e he fun a ha => h a (Finset.mem_union_left _ ha)
    obtain ⟨q,hq⟩ := v e he fun a ha => h a (Finset.mem_union_right _ ha)
    exact ⟨.app p q,by rw [eval_app,hp,hq]⟩

abbrev Code := P × List Label
abbrev first : Label := .inl 0
def codes (V : Set Label) : Set Code := {c | ∀ a ∈ c.2, a ∈ V}
def param (l : List Label) (k : ℕ) := l.getD (k-1) first
def env (A : Label → Row) (l : List Label) (x : Row) :=
  Function.update (A ∘ param l) 0 x
def valAt (A : Label → Row) (c : Code) (x : Row) := evalRow (env A c.2 x) c.1
def op (A : Label → Row) (c : Code) (i : Col) (z : D) : D :=
  quoteT (ev (Function.update (fun k => raw (A (param c.2 k) i)) 0 (raw z)) c.1)

theorem eval_op (A : Label → Row) (c : Code) (x : Row) (i : Col) :
    valAt A c x i = op A c i (x i) := by
  unfold valAt evalRow env op
  congr 2
  funext n
  cases n <;> simp

theorem represent (h : Gen (insert x (A '' V)) y) :
    ∃ c ∈ codes V, valAt A c x = y := by
  obtain ⟨F,hF,u⟩ := finite_rep h
  have E : ∀ a ∈ F, A a ∈ range (env A F.toList x) := by
    intro a ha
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
    exact ⟨i+1,by simp [env,param,List.getD,List.getElem?_eq_getElem hi,he]⟩
  obtain ⟨p,hp⟩ := u _ (by simp [env]) E
  exact ⟨(p,F.toList),fun a ha => hF (Finset.mem_toList.mp ha),hp⟩

theorem inParam {l : List Label} (h : ∀ a ∈ l, a ∈ V) (hf : first ∈ V) (k : ℕ) :
    param l k ∈ V := by
  by_cases hk : k-1 < l.length
  · simpa [param,List.getD,hk] using h _ (List.getElem_mem hk)
  · simpa [param,List.getD,Nat.le_of_not_gt hk] using hf

theorem val_eq {B : Label → Row} (h : EqOn A B V) (hf : first ∈ V)
    {c : Code} (hc : c ∈ codes V) (x : Row) : valAt A c x = valAt B c x := by
  have E : A ∘ param c.2 = B ∘ param c.2 := funext fun n => h (inParam hc hf n)
  simp only [valAt,env,E]

theorem tiny_codes (h : Tiny V) : Tiny (codes V) := by
  let f (z : P × List ↥V) : Code := (z.1,z.2.map Subtype.val)
  have incl : codes V ⊆ range f := by
    rintro ⟨p,l⟩ h
    exact ⟨(p,l.attach.map (fun a => ⟨a.1,h _ a.2⟩)),by simp [f,Function.comp_def]; simpa using (List.attach_map_val (l := l) (f := id))⟩
  apply Tiny.sub _ incl
  exact mk_range_le.trans_lt ((prod_bound (le_max_left ℵ₀ #V)
    (mk_le_aleph0.trans (le_max_left ..)) (mk_list_le_max _)).trans_lt
    (max_lt aleph0_lt_continuum h))

theorem cardCode : #Code ≤ 𝔠 := prod_bound aleph0_le_continuum
  (mk_le_aleph0.trans aleph0_le_continuum) ((mk_list_le_max _).trans
    (max_le aleph0_le_continuum cardLabel))
end Rx
end


section
open Set Cardinal
namespace Rx
open R P
variable {A : Label → Row} {V : Set Label}

open scoped Classical in
def foot (l : List Label) := insert first l.toFinset

theorem mem_foot (l : List Label) (k : ℕ) : param l k ∈ foot l := by
  classical
  exact inParam (V := (foot l : Set Label)) (fun a ha => by simp [foot,ha]) (by simp [foot]) k

theorem op_copy (A : Label → Row) (c : Code) (i j : Col)
    (h : ∀ a ∈ foot c.2, A a i = A a j) : op A c i = op A c j := by
  have E : (fun k => raw (A (param c.2 k) i)) = fun k => raw (A (param c.2 k) j) :=
    funext fun k => congrArg raw (h _ (mem_foot ..))
  funext z
  unfold op
  rw [E]

theorem Near.unique (h : Near A) (c b : Code) (f : Col → D → D)
    (hc : Tiny {i | op A c i ≠ f i}) (hb : Tiny {i | op A b i ≠ f i}) :
    op A c = op A b := by
  classical
  funext j
  obtain ⟨i,hi,he⟩ := (hc.union hb).miss
    (h.rich (foot c.2 ∪ foot b.2) (fun a => A a j))
  rw [← op_copy A c i j (fun a ha => hi a (Finset.mem_union_left _ ha)),
    ← op_copy A b i j (fun a ha => hi a (Finset.mem_union_right _ ha))]
  exact (not_ne_iff.mp fun hn => he (Or.inl hn) : op A c i = f i).trans
    (not_ne_iff.mp fun hn => he (Or.inr hn)).symm

theorem op_base (A : Label → Row) (p : P) (l : List Label) (i : Col) (u : T)
    (h : ∀ a ∈ foot l, A a i = quoteT u) (x : T) :
    op A (p,l) i (quoteT x) = quoteT (ev (base 0 u x) p) := by
  apply quote_eq
  apply ev_congr
  intro k _
  cases k with
  | zero => simpa [base] using raw_same x
  | succ k =>
    simp only [Function.update_of_ne (Nat.succ_ne_zero k),base,h _ (mem_foot l _)]
    exact raw_same u

theorem op_refine (A : Label → Row) {p q : P} (l : List Label)
    (r : Refine p q) : op A (p,l) = op A (q,l) := by
  funext i z
  exact quote_eq (r.1 _)

theorem Near.varies (h : Near A) (hf : first ∈ V) {c : Code} (hc : c ∈ codes V)
    {y : Row} (hy : ¬ Gen (A '' V) y) :
    (¬ Tiny {i | ∃ z, op A c i z ≠ y i}) ∨ ∀ x, valAt A c x ≠ y := by
  rcases c with ⟨p,l⟩
  obtain ⟨q,r,t⟩ := tighten 0 p
  by_cases hn : num 0 q = 0
  · right
    intro x e
    apply hy
    have H : y = evalRow (A ∘ param l) q := by
      rw [← e]
      funext i
      rw [eval_op,op_refine A l r]
      exact quote_eq (ev_update hn _ _).symm
    rw [H]
    exact gen_eval _ (fun n => mem_image_of_mem _ (inParam hc hf n)) q
  left
  obtain ⟨u,x,z,hxz⟩ := (detect 0 q t (Nat.pos_of_ne_zero hn)).sensitive
  intro small
  apply h.rich (foot l) (fun _ => quoteT u)
  apply small.sub
  intro i hi
  by_contra hn
  have H (a : T) : quoteT (ev (base 0 u a) q) = y i := by
    rw [← op_base A q l i u hi,← op_refine A l r]
    exact not_ne_iff.mp fun g => hn ⟨_,g⟩
  exact hxz (congrArg Subtype.val ((H x).trans (H z).symm))

theorem Near.abstract (h : Near A) (hf : first ∈ V) {c : Code} (hc : c ∈ codes V)
    (cont : Continuous (valAt A c)) :
    ∃ f, Gen (A '' V) f ∧ applyRow f = valAt A c := by
  rcases c with ⟨p,l⟩
  obtain ⟨q,r,t⟩ := tighten 0 p
  have lin : num 0 q ≤ 1 := by
    by_contra! h2
    obtain ⟨u,hu⟩ := (detect 0 q t (by omega)).not_cont h2
    obtain ⟨i,hi,_⟩ := (tiny_count countable_empty).miss (h.rich (foot l) (fun _ => quoteT u))
    apply hu
    apply ind.continuous_iff.mpr
    have E : run ∘ (fun x => ev (base 0 u x) q) =
        fun x => (valAt A (p,l) (fun _ => quoteT x) i).val := by
      funext x
      rw [eval_op,op_refine A l r,op_base A q l i u hi]
      rfl
    rw [E]
    exact continuous_subtype_val.comp ((continuous_apply i).comp
      (cont.comp (continuous_pi fun _ => quote_cont)))
  refine ⟨evalRow (A ∘ param l) (lam 0 q),gen_eval _ (fun n =>
    mem_image_of_mem _ (inParam hc hf n)) _,?_⟩
  funext x i
  rw [eval_op,op_refine A l r]
  change act (quoteT _) (x i) = _
  rw [← quote_raw (x i),act_q,quote_raw]
  exact quote_eq (lam_ev lin _ _)
end Rx
end


section
open Set Cardinal
namespace Rx

theorem many_picks {K : Type} (h : #K < 𝔠) (S : K → Set Col)
    (hs : ∀ k, ¬ Tiny (S k)) {J : Set Col} (hJ : Tiny J) :
    ∃ f : K → Col, Function.Injective f ∧ ∀ k, f k ∈ S k ∧ f k ∉ J := by
  let r : K → K → Prop := WellOrderingRel
  have wf : WellFounded r := IsWellFounded.wf
  have step (k : K) (g : ∀ a, r a k → Col) :
      ∃ i ∈ S k, i ∉ J ∪ range (fun a : {a // r a k} => g a.1 a.2) := by
    exact (hJ.union (mk_range_le.trans_lt ((mk_subtype_le _).trans_lt h))).miss (hs k)
  let act (k : K) (g : ∀ a, r a k → Col) := (step k g).choose
  let f : K → Col := wf.fix act
  have prop (k : K) : f k ∈ S k ∧ f k ∉ J ∪ range (fun a : {a // r a k} => f a.1) := by
    change wf.fix act k ∈ S k ∧ wf.fix act k ∉ _
    rw [WellFounded.fix_eq]
    exact (step k (fun y _ => f y)).choose_spec
  have ne (a b : K) (ha : r a b) : f a ≠ f b :=
    fun e => (prop b).2 (Or.inr ⟨⟨a,ha⟩,e⟩)
  refine ⟨f,?_,fun k => ⟨(prop k).1,fun e => (prop k).2 (Or.inl e)⟩⟩
  intro a b e
  rcases trichotomous_of WellOrderingRel a b with h|h|h
  · exact (ne a b h e).elim
  · exact h
  · exact (ne b a h e.symm).elim

def Feasible (J : Set Col) (v : Row) (P : Row → Prop) :=
  (∀ x, EqOn x v J → P x) ∨ ¬ Tiny {i | ∃ z, ∀ x : Row, x i = z → P x}

theorem force_all {K : Type} (h : #K < 𝔠) {J : Set Col} (hJ : Tiny J)
    (v w : Row) (P : K → Row → Prop) (hp : ∀ k, Feasible J v (P k)) :
    ∃ x : Row, Tiny {i | x i ≠ w i} ∧ EqOn x v J ∧ ∀ k, P k x := by
  classical
  let U := {k | ¬ ∀ x, EqOn x v J → P k x}
  let S (k : ↥U) : Set Col := {i | ∃ z, ∀ x : Row, x i = z → P k.val x}
  obtain ⟨f,hf,H⟩ := many_picks ((mk_set_le U).trans_lt h) S
    (fun k => (hp k.1).resolve_left k.2) hJ
  choose z hz using fun k => (H k).1
  let y := Function.extend f z w
  let x := J.piecewise v y
  have eq : EqOn x v J := J.piecewise_eqOn v y
  refine ⟨x,?_,eq,fun k => ?_⟩
  · have tr : Tiny (range f) := mk_range_le.trans_lt ((mk_set_le U).trans_lt h)
    apply (hJ.union tr).sub
    intro i hi
    by_contra hn
    have e : y i = w i := Function.extend_apply' _ _ _ (by
      exact fun he => hn (Or.inr he))
    exact hi ((J.piecewise_eqOn_compl v y (show i ∈ Jᶜ from fun he => hn (Or.inl he))).trans e)
  · by_cases hk : ∀ x, EqOn x v J → P k x
    · exact hk x eq
    let a : ↥U := ⟨k,hk⟩
    exact hz a x ((J.piecewise_eqOn_compl v y (show f a ∈ Jᶜ from (H a).2)).trans
      (hf.extend_apply z w a))

theorem tiny_prod {K L : Type} (h : #K < 𝔠) (g : #L < 𝔠) : #(K × L) < 𝔠 :=
  (prod_bound (le_max_left ℵ₀ (max #K #L)) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..))).trans_lt (max_lt aleph0_lt_continuum (max_lt h g))

theorem tiny_sum {K L : Type} (h : #K < 𝔠) (g : #L < 𝔠) : #(K ⊕ L) < 𝔠 := by
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_of_le (le_max_left ℵ₀ (max #K #L)) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..))).trans_lt (max_lt aleph0_lt_continuum (max_lt h g))

end Rx
end


section
open Set Cardinal
namespace Rx

variable {A : Label → Row} {V : Set Label} {G : Row → Row}

theorem freeze {f : Row → ℝ} (hf : Continuous f) :
    ∃ J : Set Col, J.Countable ∧ ∀ x y, EqOn x y J → f x = f y := by
  obtain ⟨J,cJ,h⟩ := depends (S := Set.univ) (f := fun x => f x.val)
    (hf.comp continuous_subtype_val) d dense_d (fun _ => Set.mem_univ _)
  exact ⟨J,cJ,fun x y => h ⟨x,trivial⟩ ⟨y,trivial⟩⟩

def Escape (A : Label → Row) (V : Set Label) (G : Row → Row) :=
  ∃ (J : Set Col) (v : Row), Tiny J ∧ ∀ c ∈ codes V,
    Feasible J v (fun x => valAt A c x ≠ G x)

theorem cross_escape (A : Label → Row) (hv : Tiny V) (hg : Continuous G)
    {i : Col} {a b : Row} (e : a i = b i) (ne : G a i ≠ G b i) : Escape A V G := by
  classical
  obtain ⟨s,hs⟩ := Function.ne_iff.mp (Subtype.val_injective.ne ne)
  let f (x : Row) := (G x i).val s
  have hf : Continuous f := (read_cont s).comp ((continuous_apply i).comp hg)
  let g (x : Row) := Function.update x i (a i)
  have hc : Continuous g := (continuous_update (A := fun _ : Col => D) i).comp
    (continuous_id.prodMk continuous_const)
  have ha : g a = a := Function.update_eq_self _ _
  have hb : g b = b := by unfold g; rw [e,Function.update_eq_self]
  have big : ¬ Tiny (range (f ∘ g)) :=
    not_lt.mpr (range_big (hf.comp hc) (x := a) (y := b) (by
      simp only [Function.comp_apply,ha,hb]; exact hs))
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := ((tiny_codes hv).img
    (fun c => (op A c i (a i)).val s)).miss big
  obtain ⟨J,hJ,h⟩ := freeze hf
  refine ⟨insert i J,g t,(tiny_count hJ).ins _,fun c hcode => Or.inl ?_⟩
  intro x hx ex
  have eq : x i = a i := (hx (mem_insert ..)).trans (Function.update_self ..)
  apply ht
  refine ⟨c,hcode,?_⟩
  dsimp only
  rw [← eq,← eval_op,ex]
  exact h x (g t) (hx.mono (subset_insert ..))

theorem diagonal_escape (h : Near A) (V : Set Label) (f : Col → D → D)
    (hf : ∀ x i, G x i = f i (x i)) (ne : ∀ c ∈ codes V, valAt A c ≠ G) : Escape A V G := by
  have many (c : Code) (hc : ¬ Tiny {i | op A c i ≠ f i}) (J : Set Col) (v : Row) :
      Feasible J v (fun x => valAt A c x ≠ G x) := by
    right
    intro ht
    apply hc
    apply ht.sub
    intro i hi
    obtain ⟨z,hz⟩ := Function.ne_iff.mp (show op A c i ≠ f i from hi)
    refine ⟨z,fun x he heq => hz ?_⟩
    rw [← he,← eval_op,heq,hf]
  by_cases E : ∃ c ∈ codes V, Tiny {i | op A c i ≠ f i}
  · obtain ⟨c,hc,tc⟩ := E
    obtain ⟨v,hv⟩ := Function.ne_iff.mp (ne c hc)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    refine ⟨{i},v,tiny_count (countable_singleton _),fun b _ => ?_⟩
    by_cases tb : Tiny {j | op A b j ≠ f j}
    · left
      intro x hx eq
      apply hi
      have ex := congrFun eq i
      rw [eval_op,h.unique b c f tb tc,hf,hx (mem_singleton i)] at ex
      rw [eval_op,hf]
      exact ex
    exact many b tb _ _
  push Not at E
  exact ⟨∅,d 0,tiny_count countable_empty,fun c hc => many c (E c hc) _ _⟩

theorem escape (h : Near A) (hv : Tiny V) (hg : Continuous G)
    (ne : ∀ c ∈ codes V, valAt A c ≠ G) : Escape A V G := by
  by_cases H : ∀ i, ∀ a b : Row, a i = b i → G a i = G b i
  · exact diagonal_escape h V (fun i z => G (fun _ => z) i)
      (fun x i => H i _ _ rfl) ne
  push Not at H
  obtain ⟨i,a,b,he,hn⟩ := H
  exact cross_escape A hv hg he hn
end Rx
end


section
open Set Cardinal
namespace Rx

abbrev Job := (ℕ → Col × D) ⊕ (ℕ → Code)
abbrev Result := Row × Option Row
def Fulfill (A : Label → Row) (V : Set Label) (r : Result) : Job → Prop
  | .inl u => (∃ x : Row, ∀ n, x (u n).1 = (u n).2) → ∀ n, r.1 (u n).1 = (u n).2
  | .inr u => ∀ G, Continuous G → (∀ n, G (d n) = valAt A (u n) (d 0)) →
    (∃ f, Gen (A '' V) f ∧ applyRow f = G) ∨ r.2 = some (G r.1)

variable {A : Label → Row} {V : Set Label} {B : Set Row}

def Keeps (A : Label → Row) (V : Set Label) (B : Set Row) (x : Row) :=
  ∀ y ∈ B, ¬ Gen (insert x (A '' V)) y

structure Good (A : Label → Row) (V : Set Label) (B : Set Row) (w : Row)
    (j : Job) (r : Result) : Prop where
  near : Tiny {i | r.1 i ≠ w i}
  keeps : Keeps A V B r.1
  excludes : ∀ y, r.2 = some y → ¬ Gen (insert r.1 (A '' V)) y
  done : Fulfill A V r j

theorem choose_row (a : Near A) (hv : Tiny V) (hf : first ∈ V)
    (hb : Tiny B) (ok : ∀ y ∈ B, ¬ Gen (A '' V) y) (w : Row)
    {K : Type} (hk : #K < 𝔠) {J : Set Col} (hJ : Tiny J) (v : Row)
    (P : K → Row → Prop) (hp : ∀ k, Feasible J v (P k)) :
    ∃ x : Row, Tiny {i | x i ≠ w i} ∧ Keeps A V B x ∧ EqOn x v J ∧ ∀ k, P k x := by
  let L := ↥B × ↥(codes V)
  let Q : L ⊕ K → Row → Prop :=
    Sum.elim (fun l x => valAt A l.2.val x ≠ l.1.val) P
  have H (k) : Feasible J v (Q k) := by
    rcases k with ⟨y,c⟩|k
    · rcases a.varies hf c.2 (ok _ y.2) with g|g
      · right
        intro ht
        apply g
        apply ht.sub
        rintro i ⟨z,hz⟩
        refine ⟨z,fun x he h => hz ?_⟩
        rw [← he,← eval_op]
        exact congrFun h i
      · exact Or.inl fun x _ => g x
    exact hp k
  obtain ⟨x,ht,he,hq⟩ := force_all (tiny_sum (tiny_prod hb (tiny_codes hv)) hk) hJ v w Q H
  refine ⟨x,ht,?_,he,fun k => hq (.inr k)⟩
  intro y hy H
  obtain ⟨c,hc,e⟩ := represent H
  exact hq (.inl (⟨y,hy⟩,⟨c,hc⟩)) e

theorem step (a : Near A) (hv : Tiny V) (hf : first ∈ V)
    (hb : Tiny B) (ok : ∀ y ∈ B, ¬ Gen (A '' V) y) (w : Row) (j : Job) :
    ∃ r, Good A V B w j r := by
  have simple (J : Set Col) (hJ : Tiny J) (v : Row)
      (H : ∀ x, EqOn x v J → Fulfill A V (x,none) j) : ∃ r, Good A V B w j r := by
    obtain ⟨x,hx,k,e,_⟩ := choose_row a hv hf hb ok w
      (K := Empty) (mk_le_aleph0.trans_lt aleph0_lt_continuum) hJ v
      (fun _ _ => True) (fun k => isEmptyElim k)
    exact ⟨(x,none),hx,k,by simp,H x e⟩
  cases j with
  | inl u =>
    by_cases h : ∃ x : Row, ∀ n, x (u n).1 = (u n).2
    · obtain ⟨v,hv⟩ := h
      exact simple (range fun n => (u n).1) (tiny_count (countable_range _)) v
        fun x e _ n => (e (mem_range_self n)).trans (hv n)
    exact simple ∅ (tiny_count countable_empty) w (fun _ _ g => (h g).elim)
  | inr u =>
    by_cases H : ∃ G : Row → Row, Continuous G ∧ ∀ n, G (d n) = valAt A (u n) (d 0)
    · obtain ⟨G,hg,hG⟩ := H
      have uniq (F : Row → Row) (hc : Continuous F)
          (h : ∀ n, F (d n) = valAt A (u n) (d 0)) : F = G :=
        dense_d.equalizer hc hg (funext fun n => (h n).trans (hG n).symm)
      by_cases E : ∃ c ∈ codes V, valAt A c = G
      · obtain ⟨c,hc,rfl⟩ := E
        refine simple ∅ (tiny_count countable_empty) w ?_
        intro x _ F hF e
        rw [uniq F hF e]
        exact Or.inl (a.abstract hf hc hg)
      push Not at E
      obtain ⟨J,v,hJ,he⟩ := escape a hv hg E
      obtain ⟨x,hx,k,_,avoid⟩ := choose_row a hv hf hb ok w (K := ↥(codes V))
        (tiny_codes hv) hJ v (fun c x => valAt A c.val x ≠ G x) (fun c => he _ c.2)
      refine ⟨(x,some (G x)),hx,k,?_,?_⟩
      · intro y eq hy
        obtain ⟨c,hc,e⟩ := represent hy
        exact avoid ⟨c,hc⟩ (e.trans (Option.some.inj eq).symm)
      · intro F hF e
        exact Or.inr (by rw [uniq F hF e])
    exact simple ∅ (tiny_count countable_empty) w (fun _ _ F hF e => (H ⟨F,hF,e⟩).elim)
end Rx
end


section
open Set Cardinal
namespace Rx

def prior (i : Idx) : Set Label := range Sum.inl ∪ Sum.inr '' Iio i

theorem prior_left (i : Idx) (n : ℕ) : Sum.inl n ∈ prior i := Or.inl ⟨n,rfl⟩
theorem prior_right {i j : Idx} (h : j < i) : Sum.inr j ∈ prior i := Or.inr ⟨j,h,rfl⟩
theorem idx_lt (i : Idx) : Tiny (Iio i) := by
  simpa [Idx,Tiny] using mk_Iio_lt i (by simp [Idx])
theorem prior_lt (i : Idx) : Tiny (prior i) :=
  (tiny_count (countable_range _)).union ((idx_lt i).img _)

theorem bound_count {s : Set Idx} (h : s.Countable) : ∃ i, ∀ j ∈ s, j < i := by
  by_contra! e
  have H : IsCofinal s := e
  have b := (Order.cof_le H).trans (mk_le_aleph0_iff.mpr h)
  unfold Idx at b
  rw [Ordinal.cof_toType] at b
  exact (lt_power_cof_ord aleph0_le_continuum).not_ge
    ((power_le_power_left continuum_ne_zero b).trans_eq continuum_power_aleph0)

theorem bound_codes (u : ℕ → Code) : ∃ i, ∀ j ≥ i, ∀ n, u n ∈ codes (prior j) := by
  let S := ⋃ n, {a | a ∈ (u n).2}
  have h : S.Countable := countable_iUnion (fun n => (u n).2.finite_toSet.countable)
  obtain ⟨i,hi⟩ := bound_count (h.preimage Sum.inr_injective)
  refine ⟨i,fun j hj n a ha => ?_⟩
  cases a with
  | inl k => exact prior_left _ _
  | inr k => exact prior_right ((hi k (mem_iUnion.mpr ⟨n,ha⟩)).trans_le hj)

theorem schedule : ∃ f : Idx → Job, ∀ j i, ∃ k ≥ i, f k = j := by
  have h : #Job ≤ 𝔠 := by
    rw [mk_sum,lift_id,lift_id]
    exact add_le_of_le aleph0_le_continuum (arrow_bound
      (prod_bound aleph0_le_continuum cardCol cardD)) (arrow_bound cardCode)
  have hc : #Idx = 𝔠 := mk_ord_toType _
  obtain ⟨g⟩ : #(Job × Idx) ≤ #Idx := (prod_bound aleph0_le_continuum h hc.le).trans_eq hc.symm
  let f := Function.extend g Prod.fst (fun _ => Classical.arbitrary Job)
  refine ⟨f,fun j i => ?_⟩
  let b := fun k : Idx => g (j,k)
  have hi : Function.Injective b := fun _ _ e => congrArg Prod.snd (g.injective e)
  have big : ¬ Tiny (range b) := by
    intro ht
    exact (not_le_of_gt ht) (hc.symm.le.trans (mk_le_of_injective (f := rangeFactorization b)
      (fun _ _ h => hi (congrArg Subtype.val h))))
  obtain ⟨_,⟨k,rfl⟩,he⟩ := (idx_lt i).miss big
  exact ⟨b k,le_of_not_gt he,g.injective.extend_apply _ _ (j,k)⟩
end Rx
end


section
open Set Cardinal
namespace Rx

abbrev Past (i : Idx) := ∀ j, j < i → Result

open scoped Classical in
def partialRows (i : Idx) (g : Past i) : Label → Row
  | .inl n => d n
  | .inr j => if h : j < i then (g j h).1 else proto (.inr j)

def rows (f : Idx → Result) : Label → Row
  | .inl n => d n
  | .inr j => (f j).1

def bans (i : Idx) (g : Past i) : Set Row :=
  {y | (∃ j, ∃ h : j < i, (g j h).2 = some y) ∧ ¬ Gen (partialRows i g '' prior i) y}

theorem bans_lt (i : Idx) (g : Past i) : Tiny (bans i g) := by
  let f (j : Iio i) := (g j j.2).2.getD (d 0)
  have ht : Tiny (range f) := mk_range_le.trans_lt (idx_lt i)
  apply ht.sub
  rintro y ⟨⟨j,h,e⟩,_⟩
  exact ⟨⟨j,h⟩,by simp [f,e]⟩

theorem agree (f : Idx → Result) (i : Idx) :
    EqOn (partialRows i (fun j _ => f j)) (rows f) (prior i) := by
  rintro _ (⟨n,rfl⟩|⟨j,h,rfl⟩)
  · rfl
  · simp [partialRows,rows,mem_Iio.mp h]

def OK (q : Idx → Job) (i : Idx) (g : Past i) (r : Result) :=
  Good (partialRows i g) (prior i) (bans i g) (proto (.inr i)) (q i) r

theorem chain (q : Idx → Job) : ∃ f : Idx → Result, ∀ i, OK q i (fun j _ => f j) (f i) := by
  classical
  let choose (i : Idx) (g : Past i) :=
    if h : ∃ r, OK q i g r then h.choose else (d 0,none)
  let f : Idx → Result := wellFounded_lt.fix choose
  refine ⟨f,fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let g : Past i := fun j _ => f j
    have a : Near (partialRows i g) := by
      intro l
      cases l with
      | inl n => simp [partialRows,d]; exact tiny_count countable_empty
      | inr j =>
        by_cases hj : j < i
        · simpa only [partialRows,dif_pos hj,g] using (ih j hj).near
        · simp [partialRows,hj]; exact tiny_count countable_empty
    have H : ∃ r, OK q i g r := step a (prior_lt i) (prior_left i 0) (bans_lt i g)
      (fun _ hy => hy.2) _ _
    have eq : f i = choose i g := WellFounded.fix_eq _ choose i
    rw [eq]
    unfold choose
    rw [dif_pos H]
    exact H.choose_spec

def stage (A : Label → Row) (i : Idx) := insert (A (.inr i)) (A '' prior i)

theorem stage_mono {i j : Idx} (A : Label → Row) (h : i ≤ j) :
    stage A i ⊆ stage A j := by
  rcases h.eq_or_lt with rfl|h
  · exact Subset.rfl
  rintro _ (rfl|⟨a,ha,rfl⟩)
  · exact Or.inr (mem_image_of_mem _ (prior_right h))
  · exact Or.inr (mem_image_of_mem _ ((union_subset_union Subset.rfl
      (image_mono (Iio_subset_Iio h.le))) ha))

theorem at_stage {A : Label → Row} {y : Row} {U : Set Row}
    {i : Idx} {P : Idx → Prop}
    (hi : P i) (hu : ∀ x ∈ U, ∃ j, P j ∧ x ∈ stage A j)
    (hy : Gen U y) : ∃ j, P j ∧ Gen (stage A j) y := by
  induction hy with
  | var h =>
    obtain ⟨j,hj,h⟩ := hu _ h
    exact ⟨j,hj,.var h⟩
  | I => exact ⟨i,hi,.I⟩
  | K => exact ⟨i,hi,.K⟩
  | B => exact ⟨i,hi,.B⟩
  | C => exact ⟨i,hi,.C⟩
  | app _ _ ih jh =>
    obtain ⟨j,hj,g⟩ := ih
    obtain ⟨k,hk,h⟩ := jh
    rcases le_total j k with e|e
    · exact ⟨k,hk,.app (g.mono (stage_mono _ e)) h⟩
    · exact ⟨j,hj,.app g (h.mono (stage_mono _ e))⟩
end Rx
end


section
open Set Cardinal
namespace Rx

variable {q : Idx → Job} {f : Idx → Result}
def Finished (q : Idx → Job) (f : Idx → Result) :=
  ∀ i, OK q i (fun j _ => f j) (f i)

theorem Finished.out (h : Finished q f) {i : Idx} {y : Row} (e : (f i).2 = some y) :
    ¬ Gen (range (rows f)) y := by
  have avoid (j : Idx) (ij : i ≤ j) : ¬ Gen (stage (rows f) j) y := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have eq : stage (rows f) j = insert (f j).1
          (partialRows j (fun k _ => f k) '' prior j) := by
        rw [(agree f j).image_eq]; rfl
      rw [eq]
      rcases ij.eq_or_lt with rfl|ij
      · exact (h _).excludes y e
      apply (h j).keeps y
      refine ⟨⟨i,ij,e⟩,?_⟩
      rw [(agree f j).image_eq]
      intro hy
      have sub (x) (hx : x ∈ rows f '' prior j) :
          ∃ k, (i ≤ k ∧ k < j) ∧ x ∈ stage (rows f) k := by
        rcases hx with ⟨_,(⟨n,rfl⟩|⟨k,hk,rfl⟩),rfl⟩
        · exact ⟨i,⟨le_rfl,ij⟩,Or.inr (mem_image_of_mem _ (prior_left i n))⟩
        · rcases le_total i k with l|l
          · exact ⟨k,⟨l,hk⟩,Or.inl rfl⟩
          · exact ⟨i,⟨le_rfl,ij⟩,stage_mono _ l (Or.inl rfl)⟩
      obtain ⟨k,⟨l,r⟩,g⟩ := at_stage (P := fun k => i ≤ k ∧ k < j)
        (i := i) ⟨le_rfl,ij⟩ sub hy
      exact ih k r l g
  intro hy
  have sub (x) (hx : x ∈ range (rows f)) :
      ∃ k, i ≤ k ∧ x ∈ stage (rows f) k := by
    rcases hx with ⟨n|k,rfl⟩
    · exact ⟨i,le_rfl,Or.inr (mem_image_of_mem _ (prior_left i n))⟩
    exact ⟨max i k,le_max_left ..,stage_mono _ (le_max_right ..) (Or.inl rfl)⟩
  obtain ⟨k,l,g⟩ := at_stage (P := fun k => i ≤ k) (i := i) le_rfl sub hy
  exact avoid k l g

def space (f : Idx → Result) : Set Row := {x | Gen (range (rows f)) x}
theorem in_space (f : Idx → Result) (n) : d n ∈ space f :=
  Gen.var ⟨.inl n,rfl⟩

def Scheduled (q : Idx → Job) := ∀ j i, ∃ k ≥ i, q k = j

theorem Finished.full (h : Finished q f) (s : Scheduled q) : Full (space f) := by
  intro J hJ x
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨⟨_,in_space f 0⟩,by simp⟩
  obtain ⟨u,rfl⟩ := hJ.exists_eq_range hne
  obtain ⟨i,_⟩ := bound_count countable_empty
  obtain ⟨k,_,ek⟩ := s (.inl (fun n => (u n,x (u n)))) i
  have H := (h k).done
  rw [ek,Fulfill] at H
  refine ⟨⟨(f k).1,Gen.var ⟨.inr k,rfl⟩⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  exact H ⟨x,fun _ => rfl⟩ n

theorem Finished.maps (h : Finished q f) (s : Scheduled q) {G : Row → Row}
    (hg : Continuous G) (map : MapsTo G (space f) (space f)) :
    ∃ a ∈ space f, applyRow a = G := by
  have hs (n) := map (in_space f n)
  have rep (n) : ∃ c, valAt (rows f) c (d 0) = G (d n) := by
    have H : Gen (insert (d 0) (rows f '' univ)) (G (d n)) := by
      rw [image_univ]
      exact (show Gen _ _ from hs n).mono (subset_insert ..)
    obtain ⟨c,_,e⟩ := represent H
    exact ⟨c,e⟩
  choose u hu using rep
  obtain ⟨i,hi⟩ := bound_codes u
  obtain ⟨k,hk,ek⟩ := s (.inr u) i
  have H := (h k).done
  rw [ek,Fulfill] at H
  rcases H G hg (fun n => ((val_eq (agree f k) (prior_left k 0) (hi k hk n) _).trans
    (hu n)).symm) with ⟨a,ha,e⟩|e
  · rw [(agree f k).image_eq] at ha
    exact ⟨a,ha.mono (image_subset_range ..),e⟩
  · exact (h.out e (map (show (f k).1 ∈ space f from Gen.var ⟨.inr k,rfl⟩))).elim
end Rx
end


section
open Set Cardinal Topology
namespace Rx
open R

abbrev X (f : Idx → Result) := ↥(space f)
abbrev Maps (f : Idx → Result) := {g : X f → X f // Continuous g}
variable {q : Idx → Job} {f : Idx → Result}

theorem proj (h : Full (space f)) (i : Col) (a : D) : ∃ x : X f, x.val i = a := by
  obtain ⟨x,hx⟩ := h {i} (countable_singleton _) (fun _ => a)
  exact ⟨x,hx (mem_singleton _)⟩

theorem inf (h : Full (space f)) : Infinite (X f) := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp (Subtype.val_injective.ne distinct)
  have hc := range_big (read_cont s) (x := quoteT bot) (y := quoteT top) hs
  have : Infinite D := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans (hc.trans mk_range_le))
  let i : Col := (⟨∅,fun _ => quoteT bot⟩,0)
  exact Infinite.of_surjective (fun x : X f => x.val i) (proj h i)

def send (p : X f) : Maps f :=
  ⟨fun x => ⟨applyRow p.val x.val,Gen.app p.property x.property⟩,
    (continuous_pi fun i => (actR (p.val i)).comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _⟩

theorem send_cont (f : Idx → Result) : Continuous (send (f := f)) :=
  (continuous_pi fun x : X f => (continuous_pi fun i => (actL (x.val i)).comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem extract_read (s : List T) :
    ∃ (a : D) (l : List T), ∀ z : D, (act z a).val l = z.val s := by
  cases s with
  | nil =>
    refine ⟨quoteT bot,[],?_⟩
    intro z
    obtain ⟨z,rfl⟩ := onto z
    rw [act_q]
    change run (ap z bot) [] = run z []
    rw [run,zero_pad]
  | cons a l =>
    refine ⟨quoteT a,l,?_⟩
    intro z
    obtain ⟨z,rfl⟩ := onto z
    rw [act_q]
    change run (ap z a) l = run z (a :: l)
    rw [run]

theorem recover (h : Full (space f)) (i : Col) (s : List T) :
    ∃ u : Maps f → ℝ, Continuous u ∧ ∀ p : X f, u (send p) = (p.val i).val s := by
  obtain ⟨a,l,e⟩ := extract_read s
  obtain ⟨x,hx⟩ := proj h i a
  refine ⟨fun g => ((g.val x).val i).val l,(read_cont l).comp
    ((continuous_apply i).comp (continuous_subtype_val.comp
      ((continuous_apply x).comp continuous_subtype_val))),fun p => ?_⟩
  change (act (p.val i) (x.val i)).val l = _
  rw [hx,e]

theorem send_inj (h : Full (space f)) : Function.Injective (send (f := f)) := by
  intro p b e
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext s
  obtain ⟨u,_,hu⟩ := recover h i s
  rw [← hu,← hu,e]

theorem send_surj (h : Finished q f) (s : Scheduled q) :
    Function.Surjective (send (f := f)) := by
  intro g
  obtain ⟨G,hG,e⟩ := (h.full s).extendY d dense_d (in_space f) g.val g.property
  have m : MapsTo G (space f) (space f) := by
    intro x hx
    rw [show G x = _ from e ⟨x,hx⟩]
    exact (g.val _).property
  obtain ⟨a,ha,rfl⟩ := h.maps s hG m
  exact ⟨⟨a,ha⟩,Subtype.ext (funext fun x => Subtype.ext (e x))⟩

def homeo (h : Finished q f) (s : Scheduled q) : X f ≃ₜ Maps f := by
  let e := Equiv.ofBijective send ⟨send_inj (h.full s),send_surj h s⟩
  refine ⟨e,send_cont f,?_⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro l
  obtain ⟨u,hu,eq⟩ := recover (h.full s) i l
  apply hu.congr
  intro g
  exact (congrArg u (e.apply_symm_apply g).symm).trans (eq _)

theorem solution : ∃ (Z : Type) (_ : TopologicalSpace Z), T2Space Z ∧ ConnectedSpace Z ∧
    Infinite Z ∧ Nonempty (Z ≃ₜ {g : Z → Z // Continuous g}) := by
  obtain ⟨q,hq⟩ := schedule
  obtain ⟨f,h⟩ := chain q
  have H : Finished q f := h
  have F := H.full hq
  exact ⟨X f,inferInstance,inferInstance,F.connected d dense_d (in_space f),inf F,⟨homeo H hq⟩⟩
end Rx
end

theorem OMA.solution : type_of% @OMA.S_mo_492129.main := by
  exact Rx.solution
