# What the proof checker covers

The single input [Memory.lean](Memory.lean) was checked with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Use a built Mathlib environment pinned to this commit. In a POSIX shell with that environment active run

```sh
export LEAN_NUM_THREADS=1
lean -j1 --stdin < Memory.lean
```

Equivalently use `lake env lean -j1 /absolute/path/to/Memory.lean` inside that Mathlib checkout. Check the exit status. Compare each printed declaration with [the recorded output](results/lean.txt), ignoring line endings. No compiled project object file is required. The reference check used the first command with an explicit Lean binary and prebuilt Mathlib search path. All 20 transitive axiom reports contain only propext, Classical.choice and Quot.sound. This is a Lean elaboration and kernel check, without a separate external replay.

## Reading the statements

All names below are in namespace Cue. The manuscript uses real vectors. The implementation uses coordinate functions, finite sums and Bool strings with the two signs in sign. The finite probability law is a nonnegative, unit-mass vector. The symbols t, r, u, H in randomCatalogue mean threshold, matched correlation, weak test correlation and likelihood cutoff. In Proposition 3 the weak test is written t. The signed table is a real function constrained to three values. Static and History are propositions about a fixed catalogue.

- **Section 3**. Reach starts with the zero table and state and is closed under every legal noisy write. A state records the exact score at each query before adding noise. The projection of the actual vector update follows by linearity of inner products. The program model at this interface is step. It has no argument for the true old value. Reach uses the intended update only to enforce the load and define the target. ok requires every possible query and error to pass, including the write form (false). invariant proves the sum representation. attain reaches every legal table by induction on support. equivalence is the history/static equivalence. emptyBound and liveBound give the strict inequalities for every eligible subset, accounting for the extra live slot. sufficient proves the reverse implication by absolute values. Maximizing over these finite subsets gives the top sums in the text. The projection from a physical vector is mathematical glue outside Lean.
- **Sections 3 and 4**. spectral expands the noisy expectation, budget bounds the absolute Walsh masses for arbitrary unequal unit-ball maps, and finite combines the quadratic tail with the exact third likelihood moment and a pointwise heavy-term estimate. trimming and rectangle bound the heavy sum under a good event and a finite dependency graph. capacity combines these assuming the specified marginal and separated-edge moments. The stronger **randomCatalogue** proves those identities itself for iid draws from joint. The product distribution, normalization, both uniform marginals, resampling and factorization are in this file. The two groups are nonempty finite types with injective disjoint placements into the catalogue. The theorem allows any Boolean failure flag of mass at most δ ≤ 1/2 whose complement guarantees History, 0 ≤ u ≤ r ≤ 1, H > 0, radius η ≥ 0 and positive load. It proves the exact finite inequality of Proposition 3 for arbitrary input and feature dimensions. No hypothesis of small independent interference is required. The elementary identification of the density with bit flips is by multiplying the one-bit probabilities.
- **Sections 8 and 9**. offset checks the real quadratic leading-coefficient comparison at zero and two symmetric points. tensorUnit and outerHistory check unit normalization and recovery with the ordinary two-block tensor, given each matched block overlap at least r ≥ 0, each foreign absolute overlap at most c, and 2(s c² + η) < r². This gives the order construction. For independent normalized sign blocks use r near ρ and c of order √(log d/d). tail proves an independent finite sum bound for any centered real summand of magnitude at most two with exponent −m r²/16 for deviations m r, 0 ≤ r ≤ 2. One can use it on centered sign products and their negatives. The block instantiation, union bounds, attainability by sampling and the sharper constants are on paper.
- **Sections 10 and 11**. decorrelation proves the scalar spectral variance comparison in correlation form. drift checks a repeated pair of projected increments given a strict final blank score. symmetricDrift and asymmetricDrift prove the two spectral estimates used at shorter horizons. They do not infer the entire moving-write experiment. fourth bounds the high moment in a retained column from a fourth-moment bound and a small exceptional probability. It takes the hypercontractive estimate as an explicit hypothesis.

## Open formalization work

The estimates for sequences of growing catalogues, including the passage from Proposition 3 to the order bound, are on paper. The general-degree extremal argument, degree-dependent conditioning bands, endpoint tilt, rank, Bonami-Beckner, concentration with sharp rates, archive correctness and space counting have not been formalized end to end. Neither the empirical programs nor their performance are certified by Lean. The next bridge would formalize the conditional row and column exclusions of Lemma 4 and their effect on the masked kernel. The finite-law proof avoids assuming independence after selection. That independence would generally be false.

## Revision 1.1.0

[Finite.lean](Finite.lean) is a continuation in the same input stream. It leaves Memory.lean unchanged. With the same pinned environment run

```sh
cat Memory.lean Finite.lean | LEAN_NUM_THREADS=1 lean -j1 --stdin
```

The combined [output](results/combined.txt) adds four axiom reports (24 in total). shifted159 proves success for every history up to 159 entries at threshold 0.3108 and error 7/25 given the stated lower diagonal and two upper interference envelopes. plain151 excludes every threshold at every load from 151 given one weak row and 150 foreign contributions meeting the stated cut. rankBudget checks the telescoping sum of rank error allowances. lowerTail verifies the algebra converting a sufficient count mean to the Chernoff exponent.

These are conditional deterministic and algebraic parts of the finite checks. The binomial laws, quantile search, Chernoff probability theorem, union bound and integer programs are not certified by Lean. The independent [integer verifier](certificate.py) checks the inputs for the reported comparison. Sections 20 and 21 supply the distributional proof and state the probability scope.
