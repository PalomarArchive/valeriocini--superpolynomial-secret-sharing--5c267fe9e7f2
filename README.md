# A Superpolynomial Lower Bound for Perfect Secret Sharing

Jarosław Błasiok, Jeffrey Champion, Valerio Cini, Paul Lou, Giulio Malavolta (Bocconi University)

This Lean 4 project proves that perfect secret sharing needs superpolynomial share size.

**Theorem.** There is a sequence $\varepsilon_n \to 0$ with the following property. For every sufficiently large $n$, there is a monotone access structure $\Gamma_n$ on $n$ parties such that every perfect secret-sharing scheme $(S, X_1, \dots, X_n)$ for $\Gamma_n$, with discrete random variables and $0 < H(S) < \infty$, satisfies

$$
\max_{i \in [n]} H(X_i) \ \ge\ n^{(1/2-\varepsilon_n)\log_2\log_2 n}\, H(S).
$$

Here *perfect* means $H(S \mid X_A) = 0$ for every authorized set $A$ and $H(S \mid X_A) = H(S)$ for every unauthorized set $A$. The access structure is fixed before the scheme. The best lower bound for general access structures previously known to the authors is Csirmaz's $\Omega(n/\log n)$ (J. Cryptology, 1997).

## Statement and proof

- [`Challenge.lean`](Challenge.lean) is the self-contained statement, importing only Mathlib. It defines discrete laws, observations (partitions of the atoms into level sets), conditional entropy, access structures and perfect schemes, then states `Secrets.theorem_one_asymptotic`.
- [`Solution.lean`](Solution.lean) imports the proof development. [`comparator.json`](comparator.json) asks Comparator to check that `Secrets.theorem_one_asymptotic` has the same statement in both, over identical definitions, using only `propext`, `Classical.choice` and `Quot.sound`.
- The development also proves the fixed-loss form `Secrets.theorem_one` (for each $\delta > 0$, with the explicit family `Secrets.accessN`). It is not compared, because its statement would bring the whole construction into the Challenge.

Proof map:

| Argument | Lean source |
|---|---|
| Recursive words and intersection | `Construction` |
| Finite entropy and passage to discrete laws | `Information`, `Shannon`, `Discrete`, `Reduction` |
| XOR base case and conditional sampling | `Base`, `Product`, `Exchange`, `Sampling`, `LemmaFour` |
| Block coupling and distribution of both tests | `Block`, `Coupling`, `Draw`, `Symmetry` |
| Construction and cost of messages | `Append`, `Program`, `Views`, `Cost`, `Schedule`, `Assemble` |
| Concrete row observations and their comparison | `Slices`, `Positions`, `History`, `Dealer`, `Blind`, `Compare`, `Ends` |
| Claim 5 and the permutation sum | `PrefixSwap`, `Prefix`, `Outside`, `Conditional`, `Resample`, `Marked`, `Fixed`, `ClaimFive` |
| Recursion, parameters and Theorem 1 | `Composition`, `Parameters`, `Theorem`, `Asymptotic` |

## Check the project

The project uses Lean 4.37.1 and Mathlib v4.37.1 (see `lean-toolchain` and `lake-manifest.json`).

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command runs `lake comparator` from the toolchain, including its independent kernels.

## How this was produced

GPT Astra 6.3 found the proof and wrote the original Lean development (Lean 4.30.0). The authors checked the formal statement; the Lean proof was not reviewed by humans line by line, and its correctness rests on the Lean kernel and independent checkers. Claude Opus 5.5 ported the development to Lean 4.37.1 and the module system and prepared this repository for the [Palomar registry](https://palomar-registry.org/), whose submission form is <https://submit.palomar-registry.org/>. Details are in [`formalization.yaml`](formalization.yaml).

## Licence

[CC BY 4.0](LICENSE).
