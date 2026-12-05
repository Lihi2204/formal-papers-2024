# Locally Integer Polynomial Functions (`arXiv:2401.17955v1`)

Lean 4 formalization of Alexander Borisov, *Locally Integer Polynomial Functions* (`arXiv:2401.17955v1`). Two literal statement discrepancies in `arXiv:2401.17955v1` (**Corollary 2** at `main.tex:193` and **Theorem 8** at `main.tex:332`) are formally disproved in their literal wording under standard Lean axioms and formalized in repaired form matching the paper's proofs (see `## Refuted Key Results` and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Locally Integer Polynomial Functions*
- **Author(s)**: Alexander Borisov
- **Copyright**: Copyright © 2024 Alexander Borisov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17955 (`arXiv:2401.17955v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2401_17955/` live inside `namespace Papers.arxiv_2401_17955`, are exported by [`Papers/arxiv_2401_17955.lean`](Papers/arxiv_2401_17955/), and compile with zero `sorry`s.
- Every compiled definition, lemma, theorem, corollary, example, and formalized mathematical remark from `main.tex` (Sections 2–5: Definitions 1–11, Lemmas 1–9, Theorems 1–9, Corollaries 1–6, Examples 1–3, and the mathematical claims of Remarks 4–6 and 8–11) is formalized.
- Following the paper's Section 5 convention (`main.tex`, lines 486–520), `ℕ` in the Kirch-topology and arithmetic-progression results denotes `ℤ_{> 0}` (`PNat` / `pnatSet` and `KirchSpace`); Lemmas 8–9 and Corollary 6 are formalized in both `ℕ+` (`PNat.arithProg`) and `0`-based `ℕ` (`natAP` with positive steps `0 < d₁, d₂`) forms.
- Open questions and informal/speculative remarks left unproved in the paper (Remark 1 on non-canonical bases, Remark 2 on infinite sums over `ℚ^{alg}`, Remark 3 on non-atomicity of `LIP(U)`, Remark 7 on complex-analytic analogy, Remark 8's open question on functions with finitely many `≥ 2` circuits, Remark 12 on Zariski/Dirichlet-density analogues, and the concluding open question on locally LIP vs. LIP functions on connected Kirch-open sets) are not turned into conjectural claims.

## Refuted Key Results

Two literal statements in `arXiv:2401.17955v1` are disproved in their literal wording under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with full details in [Formalization Notes](#formalization-notes):

1. **Corollary 2** (`main.tex:193`, `arXiv:2401.17955v1`) — literal ring-theoretic primality (`Prime (toLIPRingHom U p)`) of prime elements of `ℤ[X]` inside `LIP(U)` is disproved by `Papers.arxiv_2401_17955.not_prime_toLIPRingHom_X_univ` (`¬ Prime (toLIPRingHom Set.univ Polynomial.X)`) and `Papers.arxiv_2401_17955.not_forall_prime_toLIPRingHom`, alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_2401_17955.exists_infinite_and_prime_polynomial`. The intended mathematical result proved in `main.tex:196` (irreducibility in `LIP(U)`) is formalized as `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_irreducible` and `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_prime`.
2. **Theorem 8** (`main.tex:332`, `arXiv:2401.17955v1`) — literal two-point continuation without the non-integrality hypothesis `f_{X ⊔ {a, b}} ∉ ℤ[x]` (and with `ℤ[x]` corrected to `Int(ℤ) ⊆ ℚ[x]`) is disproved by `Papers.arxiv_2401_17955.theorem_eight_literal_counterexample`. The repaired theorem adding `interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))` is formalized as `Papers.arxiv_2401_17955.two_le_natAbs_sub_of_interpPoly_not_mem_range`, `Papers.arxiv_2401_17955.exists_lip_continuation_pair_of_interpPoly_not_mem_range`, `Papers.arxiv_2401_17955.two_le_natAbs_sub_of_intValuedInt`, and `Papers.arxiv_2401_17955.exists_lip_continuation_pair_of_intValuedInt` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2401_17955.exists_intValuedInt_repaired_theorem_eight_witness`).

Downstream results not formalized (depend on refuted claims): None (all downstream results hold under the repaired formulations and are formalized).

## Canonical Upstream Carriers Reused

- Integer-valued polynomials `Polynomial.intValuedInt`, `Polynomial.intValuedEvalAlgHom`, and `Polynomial.ringChoose_X_two_mem_intValued` from `PaperLib.RingTheory.Polynomial.IntValued`.
- Cofinite topology `TopologicalSpace.cofinite` from `Mathlib.Topology.Constructions`.
- Asymptotic natural density `ProbabilityTheory.HasAsymptoticDensity` and progression density lemmas from `PaperLib.Probability.Exchangeability.AsymptoticDensity` and `PaperLib.Combinatorics.Additive.ProgressionDensity`.
- Arithmetic progressions `PNat.arithProg`, Kirch topology `KirchSpace`, and Chinese remainder / GCD-LCM identities from `PaperLib.Topology.Instances.ArithmeticTopology` and `PaperLib.Data.Int.ChineseRemainder`.
- Dirichlet's theorem on primes in arithmetic progressions `Nat.infinite_setOfPred_prime_and_modEq` from `Mathlib.NumberTheory.LSeries.PrimesInAP`.

## Module Map

| Module | Paper Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2401_17955/Defs.lean) | §2 (lines 95–181): Defs 1–3, Lemmas 1–4, Cor 1, Thm 2 | `IsLIP`, `LIP`, `toLIPRingHom`, `interpPoly`, `interpPolyOn`, `interpIntPoly`, `eq_zero_of_infinite_zeros`, `restrict`, `isDomain_LIP`, `isUnit_iff_eq_one_or_neg_one`, `irreducible_of_infinite_prime_natAbs` |
| [`NewtonSeries.lean`](Papers/arxiv_2401_17955/NewtonSeries.lean) | §2 (lines 127–221): Thms 1, 3, 4; Cors 2–3 | `newtonSeriesEquiv`, `mem_range_toLIPRingHom_of_infinite_abs_le_mul_pow`, `irreducible_toLIPRingHom_of_prime`, `not_prime_toLIPRingHom_X_univ`, `not_forall_prime_toLIPRingHom`, `mem_range_toLIPRingHom_of_isIntegral`, `span_prodSeq_strictMono`, `exists_strictMono_span_singleton_LIP`, `not_isNoetherianRing_LIP` |
| [`GrowthLIPZ.lean`](Papers/arxiv_2401_17955/GrowthLIPZ.lean) | §3 (lines 224–311): Thms 5–7, Rem 4, Lemma 5, Ex 1 | `IsLIPZ`, `isLIPZ_comp`, `isLIPZ_leftDiff`, `exists_not_mem_range_toLIPRingHom_univ_abs_lt_rpow`, `exists_not_mem_range_toLIPRingHom_abs_lt_rpow`, `exists_mem_Icc_factorial_div_two_pow_le_abs_eval`, `mem_range_toLIPRingHom_univ_of_cofinite_abs_lt`, `altCentralSeries`, `natAbs_altCentralSeries_le_factorial` |
| [`Continuation.lean`](Papers/arxiv_2401_17955/Continuation.lean) | §4 (lines 313–363, 379–390): Def 4, Rem 5, Ex 2, Thm 8, Lemma 6 | `IsLIPContinuation`, `IsLIPContinuation.unique`, `triangularFun`, `interpPoly_insert_sub_interpPoly_insert`, `theorem_eight_literal_counterexample`, `two_le_natAbs_sub_of_intValuedInt`, `exists_lip_continuation_pair_of_intValuedInt`, `exists_intValuedInt_repaired_theorem_eight_witness` |
| [`ProgressionObstruction.lean`](Papers/arxiv_2401_17955/ProgressionObstruction.lean) | §4 (lines 365–369): Rem 6, Ex 3 | `not_isCoprime_sub_of_mem_progression`, `not_exists_interpPoly_add_mem_progression`, `not_exists_lip_continuation_pair_of_mem_progression`, `exampleThreeSet`, `exists_nonLIP_on_exampleThreeSet` |
| [`Circuits.lean`](Papers/arxiv_2401_17955/Circuits.lean) | §4 (lines 374–411): Def 5, Lemma 7, Rems 8–9 | `IsCircuit`, `not_isLIP_iff_exists_isCircuit`, `IsCircuit.coeff_card_sub_one_not_mem_range_intCast`, `IsCircuit.den_dvd_sub`, `isCircuit_iff_eq_pair_of_nonLIP_on_exampleThreeSet`, `infinite_circuits_triangularFun`, `isCircuit_pair_iff`, `isCircuit_half_sq_even` |
| [`SheafPresheaf.lean`](Papers/arxiv_2401_17955/SheafPresheaf.lean) | §5 (lines 414–455): Defs 6–7, Rems 10–11, Thm 9 | `HasInfiniteNonemptyOpens`, `lipPresheafRing`, `lipPresheafRestrict`, `IsLocallyLIP`, `locallyLIPSubring`, `existsUnique_gluing_locallyLIP`, `isLIP_iUnion_iff_of_pairwise_inter_infinite_ap`, `locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap` |
| [`SheafTopologies.lean`](Papers/arxiv_2401_17955/SheafTopologies.lean) | §5 (lines 457–482): Defs 8–10, Cors 4–5 | `hasInfiniteNonemptyOpens_cofinite`, `natDensityOneTopology`, `HasIntDensityOne`, `intDensityOneTopology`, `locallyLIPSubring_eq_lipPresheafRing_cofinite`, `locallyLIPSubring_eq_lipPresheafRing_nat_cofinite`, `locallyLIPSubring_eq_lipPresheafRing_natDensityOne`, `locallyLIPSubring_eq_lipPresheafRing_intDensityOne`, `primeSet`, `locallyLIPSubring_eq_lipPresheafRing_primes_cofinite` |
| [`KirchAP.lean`](Papers/arxiv_2401_17955/KirchAP.lean) | §5 (lines 484–522): Def 11, Lemmas 8–9, Cor 6 | `pnatSet`, `kirchTopologyPNat`, `pnatEquivKirchHomeo`, `t2Space_kirchTopologyPNat`, `connectedSpace_kirchTopologyPNat`, `locallyConnectedSpace_kirchTopologyPNat`, `isConnected_kirchTopologyPNat_arithProg`, `dense_primes_kirchTopologyPNat`, `pnat_arithProg_inter_nonempty_iff`, `pnat_arithProg_inter_eq`, `pnat_arithProg_inter_inter_progression_infinite`, `isLIP_union_pnat_arithProg_iff`, `isLIP_union_natAP_iff` |

## Verification

Built and checked on a single frozen commit via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2401_17955'`

## Formalization Notes

This file records literal statement discrepancies encountered in Alexander Borisov, *Locally Integer Polynomial Functions* (`arXiv:2401.17955v1`, `main.tex`), together with the standard-Lean-axioms counterexamples and repaired theorems included in the formalization.

### 1. Corollary 2 (`main.tex:193–197`, `arXiv:2401.17955v1`): Primality vs. Irreducibility in `LIP(U)`

- **Source statement**: Corollary 2 states that if `f(x)` is a prime element of `ℤ[x]` (a prime in `ℤ` or an irreducible integer polynomial with content `1`), then `f(x)` is a *prime* element of `LIP(U)`.
- **Discrepancy**: The source proof (`main.tex:196`) shows that if `f(x) = g(x) h(x)` in `LIP(U)`, then `|g(x)|` and `|h(x)|` grow at most polynomially on infinitely many inputs, so `g, h ∈ ℤ[x]` by Theorem 3. That proves **irreducibility** in `LIP(U)`, not ring-theoretic **primality** (`f ∣ g h → f ∣ g ∨ f ∣ h`).
- **Counterexample (`Papers/arxiv_2401_17955/NewtonSeries.lean`)**:
  - `Papers.arxiv_2401_17955.not_prime_toLIPRingHom_X_univ` proves `¬ Prime (toLIPRingHom Set.univ Polynomial.X)`: taking `g : LIP Set.univ` given by the Newton series `g(x) = ∑_{m ≥ 1} ∏_{i = 0}^{2m} (x - σ(i))` in the alternating enumeration `σ(0) = 0, σ(2m + 1) = m + 1, σ(2m + 2) = -(m + 1)`, and defining `q : ℤ → ℤ` by `q(0) = 0` and `q(x) = ∑_{m ≥ 1} ∏_{i = 1}^{2m} (x - σ(i))` for `x ≠ 0` (so `g(x) = x · q(x)` for all `x ∈ ℤ`), we have `X ∣ g^2` in `LIP(ℤ)` (since `q · g ∈ LIP(ℤ)` and `g^2(x) = x · (q(x) g(x))`), yet `X ∤ g` in `LIP(ℤ)` because any `r ∈ LIP(ℤ)` with `g(x) = x · r(x)` must satisfy `r(σ(k)) = q(σ(k))` for `k ≥ 1`, forcing `(M!)^2 (M + 1) ∣ r(0) - ∑_{m=1}^M (-1)^m (m!)^2` for all `M ≥ 2`.
  - `Papers.arxiv_2401_17955.not_forall_prime_toLIPRingHom` refutes the literal universal quantification over all infinite `U : Set ℤ` and prime `p : Polynomial ℤ`, paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2401_17955.exists_infinite_and_prime_polynomial`.
- **Repaired formalization**: `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_irreducible` and `Papers.arxiv_2401_17955.irreducible_toLIPRingHom_of_prime` establish that every irreducible (in particular, prime) polynomial in `ℤ[X]` maps to an **irreducible** element of `LIP U` for any infinite `U : Set ℤ`.

### 2. Theorem 8 (`main.tex:332–337`, `arXiv:2401.17955v1`): Polynomial Type and Omitted Non-Integrality Hypothesis

- **Source statement**: Theorem 8 assumes distinct integers `x₁, ..., xₙ, a, b` and "an integer-valued non-integer polynomial `f(x) ∈ ℤ[x]`" whose restrictions to `{x₁, ..., xₙ, a}` and `{x₁, ..., xₙ, b}` can be given by integer polynomials, and concludes (1) `|a - b| ≥ 2` and (2) existence of a LIP function on `U = {x₁, ..., xₙ} ∪ {x ∈ ℤ : gcd(x - a, a - b) = 1}` continuing simultaneously to `U ⊔ {a}` and `U ⊔ {b}` matching `f` on `X ⊔ {a, b}`.
- **Discrepancies**:
  1. Writing `f(x) ∈ ℤ[x]` is an editorial slip for an integer-valued rational polynomial `f(x) ∈ Int(ℤ) \ ℤ[x] ⊆ ℚ[x]` (in Example 2 immediately preceding Theorem 8, `f(x) = x(x + 1)/2 ∈ Int(ℤ) \ ℤ[x]`).
  2. Even with `f ∈ Int(ℤ) \ ℤ[x]`, the statement omits the hypothesis `f_{X ⊔ {a, b}} ∉ ℤ[x]` explicitly used in the proof (`main.tex:348`). Without it, `f` can be a non-integer polynomial in `Int(ℤ)` whose minimal-degree interpolant on `X ⊔ {a, b}` happens to lie in `ℤ[x]`, allowing `|a - b| = 1`.
- **Counterexample (`Papers/arxiv_2401_17955/Continuation.lean`)**:
  - `Papers.arxiv_2401_17955.theorem_eight_literal_counterexample` constructs `p(x) = \binom{x}{2}(x - 2) ∈ Polynomial.intValuedInt \ ℤ[x]` with nonempty `X = {2}`, `a = 0`, `b = 1`. On `{0, 2}`, `{1, 2}`, and `{0, 1, 2}`, `p` vanishes identically and therefore agrees with `0 ∈ ℤ[x]`, satisfying every literal hypothesis of Theorem 8 (on `Int(ℤ) \ ℤ[x]`) while `(a - b).natAbs = 1 < 2`.
- **Repaired formalization**: Adding the omitted hypothesis `interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))`, `Continuation.lean` proves both parts of Theorem 8 in general (`two_le_natAbs_sub_of_interpPoly_not_mem_range`, `exists_lip_continuation_pair_of_interpPoly_not_mem_range`, `not_isLIP_of_extends_pair`) and specialized to `Polynomial.intValuedInt` (`two_le_natAbs_sub_of_intValuedInt`, `exists_lip_continuation_pair_of_intValuedInt`), with standing-hypothesis non-vacuity witness `Papers.arxiv_2401_17955.exists_intValuedInt_repaired_theorem_eight_witness`.
