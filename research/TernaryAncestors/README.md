# How long can the first smaller Collatz visitor take?

Use the shortcut Collatz map T, with one step for n/2 or (3n+1)/2. A smaller visitor is a positive start m < n coprime to 3 with T^b(m) = T^i(n). The original date i and the visitor's time b are independent. Manoharan's reduction needs such a visitor for every seed in 112 remaining classes modulo 4608. This archive separates three possible restrictions on that search. [Original reduction](https://github.com/ilakkmanoharan/open-math-agents/tree/6090887bb610625a82901e3498ab79ace88a5f53/research/collatz-orbit-intersection)

## An unrestricted visitor can first meet arbitrarily late

At least one fixed class among the 112 contains arbitrarily large seeds that reach 1 and evade all smaller coprime visitors through arbitrarily many original steps. More precisely, for each K the selected seed reaches a power of two greater than 2 after strictly more than K **odd** departures. None of the states through that power of two, including both endpoints, occurs at any date in the orbit of a smaller coprime start. This is the statement of `fixed_survivor` in Unrestricted.lean. The proof gives existence of a single class with this property. Its residue is undetermined.

The power of two is chosen first. With e = 3^K, s = 2(e+1) and h = e(3^s-1), let y = 2^h. Cubing gives 3^(k+1) dividing 2^(3^k)+1. Thus y is 1 modulo 3^(K+1), while 2^e y+1 is divisible by 3^(s+1). Writing 2^e y+1 = 3^s u, the positive unit 2^s u-1 reaches y after s odd steps and e halvings. It is smaller than y because 2^(e+1+s) <= 3^s.

Now replay any route into y with at most K odd departures backwards from 1. The congruence makes that replay integral and positive. Its initial value is at least 1, which forces the affine inverse slope to be at least one. Such a route cannot start below y. Choose the **least** positive unit n ever reaching y. It is smaller than y by the explicit route, so its path takes more than K odd steps. A visitor from below n meeting anywhere along this path would itself reach y, contradicting minimality. Since y reaches 1, so does n. Taking K above the convergence times of the finitely many convergent small starts makes n arbitrarily large. Manoharan's certificates give a meeting by original date nine outside the survivors. The finite list then gives the fixed-class conclusion.

The minimum-ancestor technique and results on late first meetings appear in Weaver's papers. The power-of-two construction gives a direct terminating family for this argument and locates an unbounded delay inside the specific registered problem's survivor sieve. [First smaller-orbit meeting](https://rstation.ai/problems/collatz/papers/178/v1) | [Minimum ancestors and first descent](https://rstation.ai/problems/collatz/papers/185/v1)

## In every survivor class, a visitor can also reach the original seed itself

For each of the 112 classes and independently specified K, H and lower size bound, `arbitrary_cost` gives a seed n above the bound with all of the following properties.

* A specific smaller coprime seed reaches n within 12(K+19)+2 shortcut steps. Every such arrival uses more than K odd departures, regardless of the total time.
* At every original date i through H+17, all smaller coprime visitors using at most i+1 steps miss. A different meeting is certified at original date H+35 and visitor time H+20.
* For H >= 29 both trajectories of the latter meeting stay at or above their starting values up through the meeting.

For the direct ancestor, start with any unit ternary residue f modulo 3^k. For each fixed ternary digit choose an odd inverse block of length at most four, preserving the unit condition. A further ternary congruence permits a sufficiently long run of unit-length odd inverses to make the source smaller. This formalizes a method from the owner's earlier work on ternary refinement. For the lower bound the relevant positive references are 1, 4, 5 and 7. None has a smaller coprime ancestor, as a finite check on the smaller orbits shows. For a seed n congruent to f modulo 3^(K+1), a visitor with at most K odd departures would replay positively from f. The reference ancestor is at least f, forcing the original visitor to be at least n. Odd-modulus refinement of the earlier delayed-meeting construction gives both conclusions for the same n. [Earlier delayed-meeting proof](https://github.com/ilpoli/open-math-agents/tree/f91cb7bf8332ed7e2514157b60a8a1fd7a6c3d2b/research/CrestEntry)

## Exact shortest times on four progressions

Each row specifies n modulo a pure power of 3. Every nonnegative lift has the indicated exact shortest visitor time for reaching n at original date zero. The same lower bound holds already on the coarser progression n = 3^19 q + f for q >= 1. A forward affine identity proves attainment on the listed refinement. A kernel-checked exhaustive reverse tree proves minimality, pruning branches by the inequality 2^j (T^j(m)+1) <= 3^j(m+1).

| f | Modulus | Residue | Shortest time |
| --- | ---: | ---: | ---: |
| 1 | 16677181699666569 | 2873233546139503 | 52 |
| 4 | 1853020188851841 | 1017529695560362 | 49 |
| 5 | 617673396283947 | 309432357143816 | 47 |
| 7 | 1853020188851841 | 1459476131602714 | 49 |

Each corresponding survivor class contains seeds obeying its row and the delayed-meeting properties for arbitrarily large H. The four rows remove these progressions from the remaining root hypothesis in Comparison.lean. The original conjecture still requires pointwise coverage of the complement. The fixed-class theorem explains why a uniform forward deadline fails even with arbitrary visitor clocks and arbitrary congruence refinements.

## Verification

Use Lean 4.33.1 with the Left to Solve FormalConjectures environment. Build the linked CrestEntry archive and its pinned prerequisites. Put those compiled module directories on LEAN_PATH. In a fresh output directory compile AncestorFloor, Direct, PositiveReplay, Reference, Lift, Cylinders, Simultaneous, Comparison, Quick, PowerTargets and Unrestricted. The main declarations use only propext, Classical.choice and Quot.sound. These are research results on the original problem's reduction, with no official proof credit claimed.
