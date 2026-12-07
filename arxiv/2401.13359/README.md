# Formalization of *Reconfigurable routing in data center networks* (`arXiv:2401.13359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of David C. Kutner and Iain A. Stewart, *Reconfigurable routing in data center networks*, `arXiv:2401.13359v1` (2024; subsequently published in *Theoretical Computer Science*, 2025, DOI: `10.1016/j.tcs.2025.115154`).

## Source & Attribution

- **Title**: *Reconfigurable routing in data center networks*
- **Author(s)**: David C. Kutner, Iain A. Stewart
- **Copyright**: Copyright © 2024–2025 David C. Kutner, Iain A. Stewart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13359v1 (`arXiv:2401.13359v1`, submitted 2024-01-24); DOI: https://doi.org/10.1016/j.tcs.2025.115154
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the **Reconfigurable Routing Problem** (`RRP(Δ_S, σ, δ, λ)`) in hybrid data center networks combining a static graph `G` with reconfigurable optical circuit switches `S`, establishing a sharp boundary between polynomial-time tractability and `NP`-completeness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Tractability (Theorems 6, 10, Corollary 1)**: With a single switch, `RRP(σ = 0, δ = 1)` (`[FPS19, Theorem 3.1]`, both under uniform dynamic-link weight `μ` and under non-uniform pairwise dynamic-link weights `μ(u, v)`), `RRP(Δ_S = 1, σ = 0)`, and `RRP(Δ_S = 1, σ)` on equal-weight complete graphs (for every `σ ∈ ℕ ∪ {∞}`) are solvable in polynomial time via all-pairs shortest static paths (Floyd–Warshall) and Tutte's reduction from capacitated simple `b`-matching to Edmonds' maximum-weight matching.
- **Intractability on arbitrary polynomial families (Theorems 8, 9)**: For every polynomial family of static networks `ℋ` and every segregation parameter `σ`, both 2-switched `RRP(Δ_S = 2, σ)` (with `μ ∈ Θ(1/poly(n))`, exponent `dμ ≥ 1`) and 3-switched `RRP(Δ_S = 3, σ)` (with `μ ∈ Θ(1/log(n))`) are `NP`-complete, proved via polynomial-time reductions from `3-Min-Bisection` and `RXC3`, respectively.
- **Intractability on hypercubes (Theorem 11)**: For every fixed rational `μ ∈ (0, 1)`, 1-switched `RRP(Δ_S = 1, σ = 3)` restricted to the hypercube family `𝒬` is `NP`-complete, proved via a polynomial-time reduction from `RXC3` on `Q_{8m}`.

## Module Structure

### Shared `PaperLib` Modules (`namespace PaperLib.Complexity`)
- `PaperLib.Computability.Complexity.MaxWeightMatching`: `WeightedEdge`, `MaxWeightMatching`, `MaxWeightSimpleBMatching`, polynomial-time rational list summation, `NP`-membership, and Tutte's polynomial-time reduction from simple `b`-matching to maximum-weight matching.
- `PaperLib.Computability.Complexity.EdmondsMatching` & `EdmondsMatching.{Defs,Hierarchy,Expand,Grow,Shrink,Rebase,Augment,DualStep,Correctness,StepPolyTime,PolyTime}`: complete formalization of Edmonds' primal-dual blossom algorithm (`edmonds_maxWeightMatching_mem_P`) and `maxWeightSimpleBMatching_mem_P` under standard Lean axioms.
- `PaperLib.Computability.Complexity.RestrictedExactCover.Defs` & `RestrictedExactCover`: `RXC3`, `RXC3Scaled`, and `NP`-completeness (Gonzalez 1985, Theorem A.1) from `Cslib.Complexity.PositiveOneInExactThreeSATThree`.
- `PaperLib.Computability.Complexity.SimpleMinBisection`, `ThreeMinBisection.Defs`, `ThreeMinBisection.Gadget`, & `ThreeMinBisection`: `MinBisection` and `ThreeMinBisection` `NP`-completeness from `Cslib.Complexity.SimpleMaxCut` (Garey–Johnson–Stockmeyer 1976; Bui–Chaudhuri–Leighton–Sipser 1987).

### Paper Modules (`namespace Papers.arxiv_2401_13359`)
- `Defs` & `NP`: Definitions 1–7 (`StaticLink`, `HybridNetwork`, `Demand`, `RRPInstance`, `AugmentedStep`, `FlowPath`, `RRP`), `PolyGraphFamily` (`hypercubeFamily`, `completeGraphFamily`), restricted problem sets, and `NP`-membership proofs.
- `FloydWarshall`, `TheoremSeven`, `TheoremSevenNonUniformDefs`, `TheoremSevenNonUniform`, & `Tractability`: polynomial-time all-pairs shortest static paths and proofs of Theorem 6 (both uniform and non-uniform dynamic link weights), Theorem 10, and Corollary 1.
- `TwoSwitchedDefs`, `TwoSwitchedTrace`, `TwoSwitchedDist`, `TwoSwitchedClaim2`, `TwoSwitchedBalance`, `TwoSwitchedForward`, & `TwoSwitched`: construction, Claims 1–2, path-tracing and distance bounds, balance, forward/backward soundness, and Theorem 8.
- `ThreeSwitchedDefs`, `ThreeSwitchedBackward`, & `ThreeSwitched`: construction, Claim 1, potential-function lower bound, and Theorem 9.
- `HypercubeDefs`, `HypercubePolyTime`, `HypercubeClaims`, `HypercubeBackward`, & `Hypercube`: hypercube bit-string encodings, polynomial-time computability of the reduction, matching claim, `α`/`β`-forcing claims, backward soundness, and Theorem 11.
- `Witnesses`: explicit non-degenerate yes-instances witnessing joint non-vacuity of every restricted problem class (including `RRPSigmaZeroDeltaOneNonUniform` and `RRPClique σ`).

## Statement Fidelity Table

| Paper Item | Source Location | Lean Declaration | Exact Mathlib / Upstream / PaperLib Carriers | Status | Proof Strategy | Axioms |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Defs 1–7 (`def:hybridnet`–`def:restrictnum`) | `IAIN-SAND-Jan-18.tex:156–255` | `HybridNetwork`, `RRPInstance`, `FlowPath`, `RRP` | `Cslib.Complexity`, `enc_structure`, `Finset`, `WithTop ℕ`, `ℚ` | Proved | Direct structural encoding + `NP` verifier | Standard Lean axioms |
| Polynomial families (Sec. 4, Fn. 1) | `IAIN-SAND-Jan-18.tex:357` | `PolyGraphFamily`, `hypercubeFamily`, `completeGraphFamily` | `Cslib.Complexity.Graph`, `Polynomial ℕ`, `ComputableInPolyTime.iterateWith` | Proved | Bounded-growth iteration | Standard Lean axioms |
| Theorem 6 (`thm:seven`) | `IAIN-SAND-Jan-18.tex:321,869` | `theorem_seven`, `theorem_seven_nonUniform` | `RRPSigmaZeroDeltaOne`, `RRPSigmaZeroDeltaOneNonUniform`, `P`, `MaxWeightSimpleBMatching` | Proved | Floyd–Warshall + Tutte + Edmonds blossom algorithm | Standard Lean axioms |
| Claim 1 (`clm:2switchedRRP1`) | `IAIN-SAND-Jan-18.tex:575` | `claim_2switchedRRP1` | `twoSwitchedReduction`, `twoSwitchedEAlpha`, `HasDynamicLink` | Proved | Cost-gap contradiction (`4n^4 > κ_β + κ_1`) | Standard Lean axioms |
| Claim 2 (`clm:2switchedRRP2`) | `IAIN-SAND-Jan-18.tex:583` | `claim_2switchedRRP2` | `twoSwitchedReduction`, `twoSwitchedEBeta`, `FlowPath.IsValid` | Proved | Degree-`≤ 2` path tracing + `β`-cost bound | Standard Lean axioms |
| Theorem 8 (`thm:2switchedRRP`) | `IAIN-SAND-Jan-18.tex:360,429` | `theorem_2switchedRRP` | `1 ≤ dμ ∧ NPComplete encRRPInstance (RRP2Switched H σ dμ Cμ)` | Proved | Reduction from `ThreeMinBisection` + 1-Lipschitz cycle potential | Standard Lean axioms |
| Claim 1 (`clm:3switched1`) | `IAIN-SAND-Jan-18.tex:840` | `claim_3switched1` | `threeSwitchedReduction`, `tsEdgesDoublePrime` | Proved | Cost-gap contradiction (`μ α > 3 μ n (d + 3)`) | Standard Lean axioms |
| Theorem 9 (`thm:3switchedRRP`) | `IAIN-SAND-Jan-18.tex:375,622` | `theorem_3switchedRRP` | `NPComplete encRRPInstance (RRP3Switched H σ Cμ)` | Proved | Reduction from `RXC3Scaled 1 1024` + 1-Lipschitz potential `tsPotential` | Standard Lean axioms |
| Theorem 10 (`thm:sigma0_poly`) | `IAIN-SAND-Jan-18.tex:390,877` | `theorem_sigma0_poly` | `RRPSigmaZeroOneSwitch`, `P encRRPInstance` | Proved | `Δ_S = 1, σ = 0` collapses to `δ = 1` + Theorem 6 | Standard Lean axioms |
| Corollary 1 (`cor:cliqueP`) | `IAIN-SAND-Jan-18.tex:394,890` | `corollary_cliqueP` | `RRPClique σ`, `P encRRPInstance` | Proved | Equal-weight clique collapses to `σ = 0` + Theorem 10 | Standard Lean axioms |
| Claim 1 (`clm:matching`) | `IAIN-SAND-Jan-18.tex:972` | `claim_matching` | `hcMatchingPairs`, `hypercubeGraph (8 * m)`, `hcDist` | Proved | Complement involution + same-parity consecutive pairing | Standard Lean axioms |
| Claim 2 (`allEalpha`) | `IAIN-SAND-Jan-18.tex:1170` | `claim_allEalpha` | `hypercubeReduction`, `hcEAlpha` | Proved (typo repaired) | Cost-gap contradiction (`μ α > κ_β + κ_1`) | Standard Lean axioms |
| Claim 3 (`allEbeta`) | `IAIN-SAND-Jan-18.tex:1179` | `claim_allEbeta` | `hypercubeReduction`, `hcEBeta` | Proved | Degree-1 `X`-matching count + `β`-cost gap | Standard Lean axioms |
| Theorem 11 (`thm:hypercubeRRPsigma3`) | `IAIN-SAND-Jan-18.tex:400,910` | `theorem_hypercubeRRPsigma3` | `NPComplete encRRPInstance (RRPHypercube μ)` | Proved | Reduction from `RXC3Scaled 2 12` on `Q_{8m}` + `σ = 3` walk decomposition + pigeonhole | Standard Lean axioms |

## Formalization Notes

- **Theorem numbering**: In the compiled source `IAIN-SAND-Jan-18.tex`, an earlier theorem (`thm:five`) is commented out, so the paper's formalized theorems are numbered Theorems 6 (`thm:seven`), 8 (`thm:2switchedRRP`), 9 (`thm:3switchedRRP`), 10 (`thm:sigma0_poly`), and 11 (`thm:hypercubeRRPsigma3`), along with Corollary 1 (`cor:cliqueP`). The Lean declaration `theorem_seven` retains the source label identifier `thm:seven`, and some module docstrings refer to the unshifted numbering (7, 9, 10, 11, 12).
- **Uniform and non-uniform dynamic weights in Theorem 6 (`theorem_seven`, `theorem_seven_nonUniform`)**: `theorem_seven` formalizes the polynomial-time tractability of single-switch `RRP(σ = 0, δ = 1)` within the paper's uniform dynamic-link weight (`μ`) model (`Defs.lean`). Alongside it, `theorem_seven_nonUniform` (`TheoremSevenNonUniform.lean`) formalizes the secondary statement in Theorem 6 for arbitrary non-uniform nonnegative dynamic-link weights `μ(u, v) ≥ 0` (represented via `RRPNonUniformInstance` with sparse `dynLinks` overrides and `defaultMu`).
- **Matching construction in Claim 1 (`claim_matching`)**: In `claim_matching` (`IAIN-SAND-Jan-18.tex:981`), the claim is established uniformly for all even `n` by pairing consecutive vertices within the even-parity and odd-parity subsets of `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` (both of even cardinality by the complement involution `z ↦ z̄`), yielding a non-adjacent perfect matching in `Q_{8m}`.
- **Target cost typo and weight scaling in Claim 2 (`claim_allEalpha`)**: In the source preprint's statement of Claim 2 (`allEalpha`, `IAIN-SAND-Jan-18.tex:1170`), the total workload cost of the flow-paths serving the `α`-demands is written as `κ_1`, a minor typographical slip for `κ_α`; `claim_allEalpha` proves the intended equality `|E_α| · μ · α = κ_α`. In addition, scaling the reduction's weight `α` by the constant `μ.den + 1 > 1/μ` ensures `μ α > κ_β + κ_1`, so `claim_allEalpha` and `theorem_hypercubeRRPsigma3` hold for arbitrary valid walks without requiring simplicity.
