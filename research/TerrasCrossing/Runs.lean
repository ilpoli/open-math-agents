import Ordinary

/-! A finite obstruction test at every fixed number of odd runs.
The odd-run growth argument adapts the method in De Jesús, 2611.00459. -/
namespace TerrasOrder
open OMA.S_oeis_a126241 Function

/-- A decomposition of the first d shortcut departures into r nonempty odd blocks
and any number of individual even departures. Maximal odd blocks give such a decomposition. -/
inductive Blocks (n : ℕ) : ℕ → ℕ → Prop
  | start : Blocks n 0 0
  | even {d r} : Blocks n d r → T^[d] n % 2=0 → Blocks n (d+1) r
  | odds {d r a} : Blocks n d r → 0<a →
      (∀ i<a, T^[d+i] n % 2=1) → Blocks n (d+a) (r+1)

private theorem odd_block {n d a : ℕ} (od : ∀ i<a,T^[d+i] n % 2=1) :
    2^a*(T^[d+a] n+1)=3^a*(T^[d] n+1) ∧ oddSteps n (d+a)=oddSteps n d+a := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨prod,num⟩ := ih (fun i hi => od i (by omega))
    have par := od a (by omega)
    have step : 2*(T^[d+a+1] n+1)=3*(T^[d+a] n+1) := by
      rw [iterate_succ_apply']
      generalize T^[d+a] n = x at par ⊢
      simp only [T,if_neg (by omega : ¬ x%2=0)]
      omega
    rw [←Nat.add_assoc, OMA.A126241H1.oddSteps_succ, if_pos par, num, pow_succ, pow_succ]
    refine ⟨?_,by omega⟩
    calc _ = 2^a*(2*(T^[d+a+1] n+1)) := by ring
         _ = 3*(2^a*(T^[d+a] n+1)) := by rw [step];ring
         _ = _ := by rw [prod];ring

private theorem orbit_size (n d : ℕ) : T^[d] n+1 ≤ 2^oddSteps n d*(n+1) := by
  induction d with
  | zero => simp [oddSteps]
  | succ d ih =>
    rcases Nat.mod_two_eq_zero_or_one (T^[d] n) with ev | od
    · rw [OMA.A126241H1.oddSteps_succ,if_neg (by omega),Nat.add_zero,iterate_succ_apply']
      simp only [T,ev,if_true,Nat.add_zero]
      omega
    · rw [OMA.A126241H1.oddSteps_succ,if_pos od,pow_succ,iterate_succ_apply']
      simp only [T,if_neg (by omega : ¬T^[d] n % 2=0)]
      nlinarith only [ih,Nat.div_mul_le_self (3*T^[d] n+1) 2]

theorem blocks_size {n d r : ℕ} (b : Blocks n d r) : 2^oddSteps n d ≤ (n+1)^(2^r-1) := by
  induction b with
  | start => simp [oddSteps]
  | even _ ev ih =>
    rw [OMA.A126241H1.oddSteps_succ,if_neg (by omega),Nat.add_zero]
    exact ih
  | @odds d r a _ _ od ih =>
    obtain ⟨prod,num⟩ := odd_block od
    have cp : Nat.Coprime (2^a) (3^a) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right a
    have dv : 2^a ∣ T^[d] n+1 := cp.dvd_of_dvd_mul_left ⟨_,prod.symm⟩
    have size := (Nat.le_of_dvd (by omega) dv).trans (orbit_size n d)
    have pos : 0<2^r := by positivity
    have expon : 2^(r+1)-1=(2^r-1)+(2^r-1)+1 := by rw [pow_succ];omega
    rw [num,pow_add,expon,pow_succ,pow_add]
    calc
      _ ≤ 2^oddSteps n d*(2^oddSteps n d*(n+1)) := Nat.mul_le_mul_left _ size
      _ = (2^oddSteps n d*2^oddSteps n d)*(n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul ih ih)

private theorem square_lt_pow (k : ℕ) (hk : 10≤k) : k^2 ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have link : 2^k = 2*2^(k-1) := by
      calc _ = 2^(k-1+1) := by congr 1;omega
           _ = _ := by rw [pow_succ];omega
    simp only [Nat.add_one_sub_one]
    rw [link]
    nlinarith [ih]

def runLimit (r : ℕ) := max 512 ((97*2^r)^2)

theorem bounded_order_of_blocks {n u r : ℕ} (mem : n∈exceptions u) (b : Blocks n (depth u) r) :
    u ≤ runLimit r := by
  obtain ⟨hn,first,count,miss⟩ := mem_exceptions.mp mem
  obtain ⟨hu,_,poly⟩ := counterexample_bound hn first miss
  rw [count] at hu poly
  have cap := blocks_size b
  rw [count] at cap
  by_cases small : u≤512
  · exact small.trans (le_max_left ..)
  let k := Nat.log 2 u+1
  have uk : u < 2^k := Nat.lt_pow_succ_log_self (by decide) u
  have hk : 10≤k := by
    by_contra! h
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show k≤9 by omega)
    omega
  have sq : k^2≤u := (square_lt_pow k hk).trans (by
    simp only [k,Nat.add_one_sub_one]
    exact Nat.pow_log_le_self 2 (by omega))
  have poly2 : n+1≤2^(80+17*k) := by
    have q := Nat.pow_le_pow_left uk.le 17
    have nonzero : 0<u^17 := by positivity
    calc n+1 ≤ 2^79*u^17 + 2^79*u^17 := by omega
         _ ≤ 2^80*(2^k)^17 := by rw [show (2:ℕ)^80=2^79+2^79 by decide,add_mul];gcongr
         _ = _ := by rw [pow_add (2:ℕ) 80 (17*k),Nat.mul_comm 17 k,pow_mul]
  have maj := cap.trans (Nat.pow_le_pow_left poly2 (2^r-1))
  rw [←pow_mul] at maj
  have lin := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp maj
  let c := 97*2^r
  have prod : u≤c*k := calc
    u ≤ (80+17*k)*(2^r-1) := lin
    _ ≤ (97*k)*(2^r) := Nat.mul_le_mul (show 80+17*k≤97*k by omega) (Nat.sub_le _ _)
    _ = _ := by dsimp [c];ring
  have squared := Nat.pow_le_pow_left prod 2
  rw [mul_pow] at squared
  have bound : u^2 ≤ c^2*u := squared.trans (Nat.mul_le_mul_left _ sq)
  rw [pow_two] at bound
  exact (Nat.le_of_mul_le_mul_right bound (by omega)).trans (le_max_right ..)


def flush (closed tail : ℕ) := closed + (if tail=0 then 0 else 1)

def parseRuns (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | d+1 =>
    let (closed,tail) := parseRuns n d
    if T^[d] n % 2=1 then (closed,tail+1) else (flush closed tail,0)

def runCount (n d : ℕ) := flush (parseRuns n d).1 (parseRuns n d).2

private theorem close_blocks {n j tail r : ℕ} (b : Blocks n j r)
    (od : ∀ i<tail, T^[j+i] n % 2=1) : Blocks n (j+tail) (flush r tail) := by
  by_cases z : tail=0
  · simpa [z,flush] using b
  · simpa [flush,z] using b.odds (by omega : 0<tail) od

private theorem parse_spec (n d : ℕ) : ∃ j, j+(parseRuns n d).2=d ∧
    Blocks n j (parseRuns n d).1 ∧ ∀ i<(parseRuns n d).2, T^[j+i] n % 2=1 := by
  induction d with
  | zero => exact ⟨0,rfl,Blocks.start,by simp [parseRuns]⟩
  | succ d ih =>
    obtain ⟨j,eq,before,tail⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (T^[d] n) with ev | od
    · simp only [parseRuns, ev, Nat.zero_ne_one, if_false]
      refine ⟨d+1,by omega,?_,by simp⟩
      apply Blocks.even _ ev
      simpa only [eq] using close_blocks before tail
    · simp only [parseRuns, od, if_true]
      refine ⟨j,by omega,before,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact tail i lt
      · rwa [eq]

theorem canonical_blocks (n d : ℕ) : Blocks n d (runCount n d) := by
  obtain ⟨j,eq,b,od⟩ := parse_spec n d
  simpa only [eq,runCount] using close_blocks b od

/-- All exceptional starting integers for one exact number of maximal odd runs. -/
def runExceptions (r : ℕ) : Finset ℕ :=
  (Finset.range (runLimit r+1)).biUnion fun u =>
    (exceptions u).filter fun n => runCount n (depth u)=r

theorem mem_runExceptions {r n : ℕ} : n ∈ runExceptions r ↔
    ∃ d, 2≤n ∧ IsCoefTime n d ∧ n≤T^[d] n ∧ runCount n d=r := by
  simp only [runExceptions, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨u,_,mem,rc⟩
    obtain ⟨hn,first,_,miss⟩ := mem_exceptions.mp mem
    exact ⟨depth u,hn,first,miss,rc⟩
  · rintro ⟨d,hn,first,miss,rc⟩
    let u := oddSteps n d
    have dep : d=depth u := crossing_depth first
    have mem : n∈exceptions u := mem_exceptions.mpr (by rw [←dep]; exact ⟨hn,first,rfl,miss⟩)
    have b : Blocks n (depth u) r := by rw [←dep,←rc]; exact canonical_blocks n d
    exact ⟨u,Nat.lt_succ_of_le (bounded_order_of_blocks mem b),mem,dep ▸ rc⟩

/-- If the original obstruction fails, then beyond every starting cutoff it
has actual first-crossing exceptions with arbitrarily many maximal odd runs. -/
theorem unbounded_runs_of_obstruction_failure
    (failure : ¬OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1.H2) (M R : ℕ) :
    ∃ n d, M≤n ∧ hard n ∧ IsCoefTime n d ∧ n≤T^[d] n ∧ R<runCount n d := by
  have unbounded := mt ordinary_obstruction_iff_bounded.mpr failure
  push Not at unbounded
  let cutoff := max 10000 (max M (2^79*(runLimit R)^17+1))
  obtain ⟨u,n,mem,residue,large⟩ := unbounded cutoff (le_max_left ..)
  obtain ⟨hn,first,num,miss⟩ := mem_exceptions.mp mem
  have largeM : M≤n := (le_max_left ..).trans ((le_max_right ..).trans large)
  refine ⟨n,depth u,largeM,residue,first,miss,?_⟩
  by_contra! short
  have h := bounded_order_of_blocks mem (canonical_blocks n (depth u))
  have mono : runLimit (runCount n (depth u))≤runLimit R := by
    unfold runLimit
    gcongr <;> decide
  have poly := (counterexample_bound hn first miss).2.2
  rw [num] at poly
  have top := Nat.mul_le_mul_left (2^79) (Nat.pow_le_pow_left (h.trans mono) 17)
  have impossible : 2^79*(runLimit R)^17+1≤n :=
    (le_max_right ..).trans ((le_max_right ..).trans large)
  omega

#print axioms unbounded_runs_of_obstruction_failure
#print axioms mem_runExceptions
end TerrasOrder
