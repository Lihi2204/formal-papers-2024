# First steps towards Computational Polynomials in Lean

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of James Harold Davenport, *First steps towards Computational Polynomials in Lean* (`arXiv:2408.04564`), covering all algebraic foundations, dense/sparse distributed and recursive polynomial representations, sparse merge-addition complexity and non-associativity, Yan's geobuckets, decreasing-order term-reading bounds, Johnson's heap-based sparse polynomial multiplication, two-level heap ideal-membership verification without product construction (both leading-term max-heap and trailing-term min-heap variants), and geobucket-heap interaction Routes 1–3.

## Source & Attribution

- **Title**: *First steps towards Computational Polynomials in Lean*
- **Author(s)**: James Harold Davenport
- **Copyright**: Copyright © 2024 James Harold Davenport (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04564 (`arXiv:2408.04564`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live under `namespace Papers.arxiv_2408_04564` and are re-exported by [`Papers/arxiv_2408_04564.lean`](Papers/arxiv_2408_04564/):

- [`AlgebraicFoundations.lean`](Papers/arxiv_2408_04564/AlgebraicFoundations.lean) (§1.2, §1.3, §3): univariate vs. multivariate structural contrast (`EuclideanDomain`, `IsPrincipalIdealRing`, pseudo-division over integral domains), trivial-ring collapse (`0 = 1`), and distributed-to-recursive polynomial ring equivalences.
- [`SparsePoly.lean`](Papers/arxiv_2408_04564/SparsePoly.lean) (§2.1, §3, §3.1–3.2): dense univariate representation `DensePoly`, Davenport's `MvDegrees` total-degree-plus-exponent representation and computable `degLexLt` / `addCoreMvDegrees`, canonical distributed sparse polynomials `MvSparsePoly m R` with `CommRing` instance and `ringEquivMvPolynomial`, sparse-vs-dense size separation (`x^{10^9} + 1`), and recursive dense/sparse representations (Equations (1)–(3)).
- [`BinaryHeap.lean`](Papers/arxiv_2408_04564/BinaryHeap.lean) (supporting §4.2–4.4): computable array-backed balanced binary max-heap `BinaryMaxHeap` with verified `Nat.log 2` comparison bounds for `pushWithCost`, `popMaxWithCost`, and fused `replaceMaxWithCost`.
- [`Geobuckets.lean`](Papers/arxiv_2408_04564/Geobuckets.lean) (§2.2, §2.3, §4.1): comparison-instrumented `addCoreWithCost`, worst-case `m + n - 1` bound, non-associativity of addition cost with concrete disjoint witnesses of arbitrary positive lengths `l, m, n`, Yan's `Geobucket` data structure (`c ≥ 2`) with cascading insertion, §2.3 leading-coefficient characterization, small-to-large linear conversion, and the exact `Θ(n^2)` vs. `O(n log n)` vs. `O(n)` decreasing-order input comparison bounds.
- [`JohnsonHeap.lean`](Papers/arxiv_2408_04564/JohnsonHeap.lean) (§4.2): `JohnsonEntry` streams with `O(1)` tail advance (`List.tail`) and `johnsonMulWithCost`, establishing exact semantic equality `product = f * g`, exact extraction count `#f * #g`, heap size `≤ #f`, and `O(#f * #g * log #f)` comparison bound.
- [`HeapVerification.lean`](Papers/arxiv_2408_04564/HeapVerification.lean) (§4.3): two-level heap hierarchy (`ProductHeap`, `MasterHeap`), `twoLevelSumWithCost` with exact `∑ #λ_i #f_i (log N + log #f_i)` comparison bound (no `log #λ_i` term) and `O(N)` / `O(∑ #f_i)` space bounds, plus zero-output verifiers `verifyZeroFormWithCost` (max-heap, leading-term first) and `verifyZeroFormMinHeapWithCost` (min-heap, trailing-term first via `OrderDual m.syn`) certifying membership in `Ideal.span`.
- [`GeobucketHeaps.lean`](Papers/arxiv_2408_04564/GeobucketHeaps.lean) (§4.1, §4.4): logarithmic bucket-count bound `b = O(log #g)`, geobucket-heap interaction Routes 1–3 (`geobucketMulRoute1WithCost`, `geobucketMulRoute2WithCost`, `geobucketMulRoute3WithCost`), Macbeth's elliptic-curve cofactor term-count verification (`#λ₁ = 13`, `#(f₁ * λ₁) = 26`), and end-to-end concrete joint witnesses on `ℚ[x, y, z]`.

## Correspondence with the Source Paper

All claims in `main.tex` are presented in prose, equations, and figures (zero formal LaTeX theorem environments). Each mathematical claim maps 1:1 to verified Lean 4 declarations in `Papers.arxiv_2408_04564`:

| Source location (`main.tex`) | Paper content | Lean 4 declaration(s) |
|---|---|---|
| §1.2 (`L35–53`) | Univariate `R[x]` Euclidean/pseudo-division vs. multivariate `R[x, y]` non-comparable monomials, non-PID, non-Euclidean | `singletonMvPolyEquiv`, `univariate_exponent_ordered_cancel`, `univariate_field_division`, `univariate_pseudo_division`, `univariate_field_euclideanDomain`, `multivariate_exponent_not_comparable`, `multivariate_vars_not_dvd`, `multivariate_not_principalIdealRing`, `multivariate_not_euclideanDomain` |
| §1.3 (`L54–84`) | Distributed vs. recursive isomorphism `R[x, y, z] ≃+* ((R[x])[y])[z]`; Equations (1)–(3) dense & sparse recursive forms; `x^{10^9} + 1` sparse vs. dense size | `distributedEquivRecursiveStep`, `distributedEquivRecursiveThree`, `distributedEquivRecursiveThree_vars`, `DensePoly`, `densePoly_size_ge_natDegree_add_one`, `sparse_vs_dense_large_degree`, `sparse_vs_dense_billion`, `RecursiveDensePoly`, `RecursiveSparsePoly`, `recursive_eq1_denotes`, `recursive_eq2_eq3_agree` |
| §2.1 (`L88–90`) | Distributed sorted sparse representation with nonzero coefficients | `StrictDesc`, `AllNonzero`, `MvSparsePoly`, `MvSparsePoly.ringEquivMvPolynomial`, `MvSparsePoly.numTerms_eq_card_support` |
| §2.2 (`L91–94`) | `m + n - 1` merge cost, non-associativity `l + 2(m+n) - 2` vs. `2(l+m) + n - 2`, Yan's geobuckets (`c^k` capacity, cascading add) | `addCoreWithCost_cost_le`, `addCore_cost_nonassociative_formula`, `addCore_cost_nonassociative_witness`, `Geobucket`, `targetBucket_spec`, `Geobucket.addPolyWithCost`, `Geobucket.addPolyWithCost_toMvPoly` |
| §2.3 (`L95–96`) | Leading-coefficient determination in geobuckets | `Geobucket.leadTerm_of_strict_max_bucket` |
| §3 (`L103–122`) | Zero-ring collapse (`0 = 1`) and monomial-order axioms | `subsingleton_of_zero_eq_one`, `mvPolynomial_subsingleton_of_zero_eq_one`, `mvPolynomial_support_eq_empty_of_subsingleton`, `polynomial_subsingleton_of_subsingleton` |
| §3.1 (`L125–179`) | `MvDegrees` (total degree + exponents), `degLexLt`, `addCore` / `addCoreMvDegrees`, termination, order/sparsity/semantic preservation | `MvDegrees`, `MvDegrees.equivFinsupp`, `MvDegrees.toFinsupp_degree`, `MvDegrees.degLexLt`, `MvDegrees.degLexLt_iff_degLex`, `addCore`, `addCoreMvDegrees`, `addCoreMvDegrees_map_toFinsupp`, `addCore_strictDesc`, `addCore_allNonzero`, `addCore_toMvPoly` |
| §3.2 (`L180–183`) | Naive sparse multiplication over arbitrary commutative rings (dropping zero products) | `mulTermCore`, `mulNaiveCore`, `mulNaiveCore_strictDesc`, `mulNaiveCore_allNonzero`, `mulNaiveCore_toMvPoly`, `MvSparsePoly.instCommRing` |
| §4.1 (`L187–205`) | Macbeth elliptic-curve cofactor `#λ₁ = 13`, `#(f₁ * λ₁) = 26`; decreasing-order reading `Θ(n^2)` vs. `O(n log n)` vs. `O(n)` | `macbethLambda1`, `macbethF1`, `macbeth_term_counts`, `readNaiveWithCost_decreasing_exact`, `readGeobucketWithCost_bound`, `readDecreasingWithCost_exact` |
| §4.2 (`L206–215`) | Johnson's heap multiplication (`#f` entries, `#f #g` extractions, `#f #g log #f` comparisons) | `BinaryMaxHeap`, `JohnsonEntry`, `johnsonMulWithCost`, `johnsonMulWithCost_spec` |
| §4.3 (`L216–223`) | Two-level heap sum (`∑ #λ_i #f_i (log N + log #f_i)`, no `log #λ_i`, `O(N)`/`O(∑ #f_i)` space), zero-output verification `0 = (-1) f + ∑ f_i λ_i`, min-heap trailing-coefficient verification | `ProductHeap`, `MasterHeap`, `twoLevelSumWithCost`, `twoLevelSumWithCost_spec`, `verifyZeroFormWithCost`, `verifyZeroFormWithCost_spec`, `ideal_mem_of_verifyZeroForm`, `verifyZeroFormMinHeapWithCost`, `verifyZeroFormMinHeapWithCost_spec`, `ideal_mem_of_verifyZeroFormMinHeap` |
| §4.4 (`L224–230`) | Geobucket-heap interaction: `b = O(log #g)`, Route 1 (small-to-large convert + Johnson), Route 2 (`#f * b` heap entries), Route 3 (hybrid threshold `T`) | `Geobucket.buckets_length_le_log`, `Geobucket.toSparsePolyWithCost_linear_cost`, `geobucketMulRoute1WithCost_spec`, `geobucketMulRoute2WithCost_spec`, `geobucketMulRoute3WithCost_spec`, `concrete_verification_and_geobucket_witness` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` carriers and theorems:

- `MvPolynomial`, `Polynomial`, `MvPolynomial.finSuccEquiv`, `MvPolynomial.isEmptyAlgEquiv`, `MvPolynomial.pUnitAlgEquiv`
- `MonomialOrder`, `MonomialOrder.degLex`, `MonomialOrder.lex`, `MonomialOrder.degree`, `MonomialOrder.leadingCoeff`
- `Ideal.span`, `Ideal.mem_span_range_iff_exists_fun`, `EuclideanDomain`, `IsPrincipalIdealRing`
- `OrderDual`, `Nat.log`, `Finsupp`, `List.Perm`

## Implementation & Modeling Notes

- **Omitted PNG figures in the staged source bundle**: `main.tex` references `MvSparsePoly.PNG` (`main.tex:174`) and `AddCoreSorted.PNG` (`main.tex:178`) via `\includegraphics`, which are not included in the staged arXiv TeX bundle. Both `MvSparsePoly` and `addCore` (together with `MvDegrees` and `addCoreMvDegrees`) are reconstructed faithfully from the explicit surrounding prose (`main.tex:88, 92, 127–140, 180`).
- **Source typography**: `main.tex:189` prints `3qz^2i` for `3qz^2` in the expression for `f_3 = -y^2 + 2pxz + 3qz^2`; the formalized elliptic-curve term counts use `λ_1` and `f_1` (`main.tex:191–203`), which are unaffected.
- **Section 4.4 Routes 1 and 2 complexity precision**:
  - In Route 1 (`main.tex:227`), folding buckets small-to-large satisfies the linear bound `(c - 1) * cost ≤ (2 * c - 1) * gb.totalTerms` (`O(#g)`) whenever nonempty buckets `k ≥ 1` satisfy the non-underflowing lower bound `c ^ (k - 1) < #g^{(k)}` (`Geobucket.toSparsePolyWithCost_linear_cost`); without a lower bound on bucket sizes, `b` buckets of size `1` can incur `b(b - 1)/2` comparisons.
  - In Route 2 (`main.tex:228`), storing `#f * b` bucket streams in a single binary heap yields the sharp additive per-extraction comparison factor `Nat.log 2 #f + Nat.log 2 b + 1`, which strictly implies the stated multiplicative `O(log b) = O(log log #g)` upper bound `(Nat.log 2 b + 1) * (Nat.log 2 #f + 1)` (`geobucketMulRoute2WithCost_spec` together with `Geobucket.buckets_length_le_log`).
