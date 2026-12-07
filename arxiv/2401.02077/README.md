# Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies encountered while formalizing Somphong Jitman, *"Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over Finite Fields"* (`arXiv:2401.02077v1`), together with compiling counterexamples and amended statements in Lean 4.

### 1. Proposition 2.3(1): Coprimality Index in `gcd(ord_{ord(a)}(q), q) = 1`

- **Source location**: `main.tex` (`arXiv:2401.02077v1`), Section 2.3, Proposition 2.3(1) (`\label{prop:coset}`, line 188).
- **Note**: For a prime power `q`, a positive integer `n'` with `gcd(n', q) = 1`, and an element `a ∈ ZMod n'` of additive order `d = ord(a)`, Proposition 2.3(1) states that `gcd(ord_d(q), q) = 1`. While `d ∣ n'` implies `gcd(d, q) = 1` (so the multiplicative order `ord_d(q)` is well-defined), `ord_d(q)` divides `φ(d)` and need not be coprime to `q`.
- **Counterexample**: Take `q = 2` (so `F = ZMod 2`), `n' = 3` (coprime to `2`), and `a = 1 ∈ ZMod 3`. Then `ord(a) = 3` and `ord_3(2) = 2`, so `gcd(ord_{ord(a)}(q), q) = gcd(2, 2) = 2 ≠ 1`.
- **Lean witness & repair**: Verified in `Papers.arxiv_2401_02077.counterexample_prop_coset_part1` ([`CyclotomicCosets.lean`](Papers/arxiv_2401_02077/CyclotomicCosets.lean)). The intended coprimality `Nat.Coprime (addOrderOf a) q` and coset cardinality `#(ZMod.cyclotomicCoset n' q a) = orderOf (q : ZMod (addOrderOf a))` are proved in `Papers.arxiv_2401_02077.coprime_addOrderOf` and `Papers.arxiv_2401_02077.card_cyclotomicCoset_eq_orderOf`.

### 2. Proof of Theorem 3.6: Intermediate `lcm` Identity for Repeated-Root Divisors

- **Source location**: `main.tex` (`arXiv:2401.02077v1`), Section 3.1, proof of Theorem 3.6 (`\label{thm:L(x)}`, line 326).
- **Note**: Setting `R(x) = (x ^ n - 1) / (L(x) g₁(x))`, the proof asserts that `g₂(x) ∣ g₁(x)` implies `lcm(g₁(x), g₂(x) R(x)) = lcm(g₁(x), R(x))`. That identity holds when `gcd(g₁(x), R(x)) = 1`, but fails in general for repeated-root cyclic codes where `g₁(x)` and `R(x)` share an irreducible factor of higher multiplicity in `g₂(x) R(x)`.
- **Counterexample**: Over `F = ZMod 2` with `n = 4`, `L(x) = 1`, `g₁(x) = (x + 1) ^ 2`, and `g₂(x) = x + 1`, we have `g₂(x) ∣ g₁(x) ∣ x ^ 4 - 1` and `R(x) = (x + 1) ^ 2`. Then `lcm(g₁(x), g₂(x) R(x)) = (x + 1) ^ 3`, whereas `lcm(g₁(x), R(x)) = (x + 1) ^ 2`.
- **Lean witness & repair**: Verified in `Papers.arxiv_2401_02077.counterexample_thm_L_proof_lcm` ([`Constructions.lean`](Papers/arxiv_2401_02077/Constructions.lean)). The statement of Theorem 3.6 itself remains valid without `gcd(g₁, R) = 1` because `R ∣ lcm(g₁, g₂ * R)` and `lcm(g₁, g₂ * R) ∣ g₁ * R` (since `g₂ * R ∣ g₁ * R`), which directly bounds `deg(lcm(g₁, g₂ * R))` between `n - ℓ - deg(g₁)` and `n - ℓ`. This direct divisibility proof is formalized in `Papers.arxiv_2401_02077.exists_isLinearIntersectionPair_of_dvd_div`.

### 3. Section 3.2 MDS Cyclic Code Theorem: Boundary Case `k₁ = 0`

- **Source location**: `main.tex` (`arXiv:2401.02077v1`), Section 3.2, unlabelled theorem (lines 392–395).
- **Note**: The theorem assumes `0 ≤ k₁ ≤ k₂ ≤ n`, `n ∣ q - 1`, `0 ≤ ℓ ≤ k₁`, and `k₁ + k₂ - ℓ ≤ n`, and concludes the existence of a linear `ℓ`-intersection pair of `[n, k₁, n - k₁ + 1]_q` and `[n, k₂, n - k₂ + 1]_q` MDS cyclic codes. When `k₁ = 0`, the only `0`-dimensional subspace of `𝔽_q^n` is `{0}`, which contains no nonzero codewords and is therefore not an MDS code (by definition, an MDS code is nontrivial so its minimum Hamming distance is defined, and in the Reed–Solomon construction of the proof `k₁ = 0` yields `g₁(x) = x ^ n - 1` and `C₁ = {0}`).
- **Counterexample**: Take `F = ZMod 3` (`q = 3`), `n = 2` (so `2 ∣ 3 - 1`), `k₁ = 0`, `k₂ = 1`, and `ℓ = 0`. All numerical inequalities `0 ≤ ℓ ≤ k₁ ≤ k₂ ≤ n` and `k₁ + k₂ - ℓ = 1 ≤ 2` hold, yet no `[2, 0, 3]_3` MDS code exists.
- **Lean witness & repair**: Verified in `Papers.arxiv_2401_02077.counterexample_mds_cyclic_zero_dim` ([`MDSPairs.lean`](Papers/arxiv_2401_02077/MDSPairs.lean)). The theorem is repaired under the positive-dimension hypothesis `1 ≤ k₁ ≤ k₂ ≤ n` in `Papers.arxiv_2401_02077.exists_isMDS_cyclic_linearIntersectionPair`.

---

*Typographical note*: In Corollary 3.4 (`main.tex`, line 267), the upper bound on `ℓ` is printed as `0 ≤ ℓ ≤ n` in a statement concerning cyclic codes of simple-root length `n'`; the formalization `Papers.arxiv_2401_02077.exists_cyclic_linearIntersectionPair_coprime_tfae` ([`Existence.lean`](Papers/arxiv_2401_02077/Existence.lean)) uses the intended bound `ℓ ≤ n'`.

## Source & Attribution

- **Title**: Characterizations and Constructions of Linear Intersection Pairs of Cyclic Codes over Finite Fields
- **Author**: Somphong Jitman
- **Copyright**: Copyright © 2024 Somphong Jitman (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2401.02077v1](https://arxiv.org/abs/2401.02077) (`arXiv:2401.02077v1`, submitted 2024-01-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2401_02077.lean`, `Papers/arxiv_2401_02077/*.lean`, and `README.md`) is an AI-generated adaptation translated and formalized from the source preprint.
- **No Endorsement**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, and numerical tables in Sections 2, 3, and 4 of Somphong Jitman's preprint `arXiv:2401.02077v1`, including `[n, k, d]_2` parameter verification, minimum-distance optimality (`IsOptimalBinaryLinearCode`), and `ℓ`-intersection dimensions for all 42 optimal binary cyclic code pairs in Tables 1–3. All results are proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

For three mathematical discrepancies identified in the source text (`arXiv:2401.02077v1`), the formalization provides both compiling counterexamples on the paper's exact algebraic objects and amended theorems under the sharp hypotheses; see `## Formalization Notes` for full details.

## Module Map

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Theorems 2.1–2.2) | [`Defs.lean`](Papers/arxiv_2401_02077/Defs.lean) | `IsLinearIntersectionPair`, specializations to self-orthogonal, self-dual, LCD, hull dimension, and LCP codes, and generator polynomial correspondence for `C₁ ⊓ C₂` and `C₁ ⊔ C₂` |
| Section 2.3 (Proposition 2.3) | [`CyclotomicCosets.lean`](Papers/arxiv_2401_02077/CyclotomicCosets.lean) | `q`-cyclotomic cosets in `ZMod n'`, additive-order partitions, coset counts, irreducible factorization of `X ^ n' - 1` and `X ^ (p ^ ν * n') - 1`, and `counterexample_prop_coset_part1` |
| Section 3.1 (Theorems 3.1, 3.5; Lemma 3.2; Proposition 3.3; Corollary 3.4) | [`Existence.lean`](Papers/arxiv_2401_02077/Existence.lean) | Characterization `deg(lcm(g₁, g₂)) = n - ℓ`, divisor degree equivalences, bounded divisor-sum criterion, cyclotomic coset union equivalence, `k₁ + k₂ - ℓ ≤ n`, and existence for `ℓ ∈ {0, 1, 2}` |
| Section 3.1 (Theorem 3.6; Corollaries 3.7–3.11) | [`Constructions.lean`](Papers/arxiv_2401_02077/Constructions.lean) | Algebraic constructions from `g₂ ∣ g₁ ∣ (X ^ n - 1) / L`, simple-root and repeated-root families with `L ∈ {1, X - 1, X ^ 2 - 1, a}`, and `counterexample_thm_L_proof_lcm` |
| Section 3.2 (MDS Cyclic Pairs Theorem) | [`MDSPairs.lean`](Papers/arxiv_2401_02077/MDSPairs.lean) | Reed–Solomon cyclic MDS codes (`[n, k, n - k + 1]_q`) and linear `ℓ`-intersection MDS cyclic pairs for `n ∣ q - 1` and `1 ≤ k₁ ≤ k₂ ≤ n`, plus `counterexample_mds_cyclic_zero_dim` |
| Section 4 (Tables 1–3) | [`BinaryMask.lean`](Papers/arxiv_2401_02077/BinaryMask.lean), [`BinaryOptimality.lean`](Papers/arxiv_2401_02077/BinaryOptimality.lean), [`BinaryCodeSpec.lean`](Papers/arxiv_2401_02077/BinaryCodeSpec.lean), [`Examples.lean`](Papers/arxiv_2401_02077/Examples.lean) | Bitmask polynomial arithmetic, distance-optimality proofs (`IsOptimalBinaryLinearCode`) via Griesmer, sphere-packing, puncturing, parity-check extension, and residual-code bounds, decidable `[n, k, d]_2` certificate lemmas, and formal verification of all 42 optimal binary cyclic code pairs (`table1_row1`..`24`, `table2_row1`..`5`, `table3_row1`..`13`), plus concrete MDS and repeated-root witnesses |
| Umbrella Export | [`../arxiv-2401.02077.lean`](Papers/arxiv_2401_02077/) | Re-exports all modules of the formalization |
