# Space-Efficient Algorithm for Integer Programming with Few Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lars Rohwedder and Karol Węgrzycki,
*Space-Efficient Algorithm for Integer Programming with Few Constraints* (`arXiv:2409.03681`).

All definitions, mathematical proofs, counterexamples, and multi-tape Turing-machine / WordRAM
complexity certificates live in `namespace Papers.arxiv_2409_03681` across the 35 submodules in
`Papers/arxiv_2409_03681/`. Every theorem—including the full Lenstra–Kannan–Frank–Tardos
`n^{O(n)} \cdot \mathrm{poly}(I)`-time, polynomial-space integer programming subroutine
(Theorem 4)—is proved unconditionally under standard Lean axioms with zero `sorry`s and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *Space-Efficient Algorithm for Integer Programming with Few Constraints*
- **Author(s)**: Lars Rohwedder, Karol Węgrzycki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.03681 (`arXiv:2409.03681v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Map

Every numbered definition, equation, algorithm, lemma, and theorem in compiled
`main.tex` (`arXiv:2409.03681`) is formalized 1:1 in
`namespace Papers.arxiv_2409_03681`:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2409_03681.*`) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Equation (1) `eq:ilp` (`502–511`) | `IsFeasible`, `objVal`, `IsBounded`, `IsOptimal`, `EqILPInput`, `IneqILPInput`, `eqILP_iff_ineqILP` | `Defs.lean` | Standard equality & inequality ILP forms |
| **Theorem 1** `thm:main` (`554–564`, proof `801–810`) | `solveEqILP`, `solveEqILP_spec`, `mainTimeFactor_le_pow`, `mainTimeFactor_le_rpow`, `solveEqILP_factorTimePolySpace`, `thm_main`, `thm_main_nonvacuity_witness` | `MainCore.lean`, `Main.lean` | `(m \Delta)^{O(m(\log m + \log\log \Delta))} \cdot \mathrm{poly}(I)` time, `poly(I)` space + concrete witness |
| WordRAM remark (`576–580`) | `EqILPHasOptimal`, `EqILPFeasible`, `thm_main_wordRAM_decision` | `Main.lean` | Uniform logarithmic-word WordRAM decision corollary via `Cslib.WordRAM` |
| **Theorem 2** `lem:test` (`603–609`) | `coeffTest_small_field_counterexample`, `coeff_eq_dft_sum`, `coeff_eq_zero_iff_dft_sum`, `coeffTestZMod_eq_decide`, `coeffTestZMod_time_and_space`, `coeffTestZModByDeg_eq_decide`, `coeffTestZModByDeg_time_and_space` | `CoeffTest.lean` | See Formalization Note 1 (field-size / primitive root assumption) |
| **Theorem 3** `caratheodory` (`632–639`) | `two_pow_l0Norm_le_of_isLexMinOptimal`, `le_gammaReal_of_two_pow_le`, `caratheodory_lexMinOptimal` | `Caratheodory.lean` | Eisenbrand–Shmonin sparsity bound `\Gamma = 2(m+1)(\log_2(m+1) + \log_2\Delta + 2)` |
| **Theorem 4** `thm:lenstra` (`644–650`) | `lenstraFeas_spec`, `lenstraOpt_spec`, `lenstraOptIneq_spec`, `lkTimeFactor_le_pow`, `lenstraOptIneqCertificate_factorTimePolySpace`, `thm_lenstra` | `LenstraKannan.lean`, `LenstraKannanPoly.lean` | Unconditional Lenstra–Kannan–Frank–Tardos `n^{O(n)} \cdot \mathrm{poly}(I)` time, `poly(I)` space |
| **Lemma 5** `lem:simple` & **Algorithm 1** `alg:main` (`681–714`) | `strict_support_base_case_counterexample`, `branchAlg`, `branchAlg_sound`, `branchAlg_eq_some_of_isLexMinOptimal`, `branchAlg_gamma_correct`, `branchSolve_eq_branchAlg`, `branchSolveCertificate_factorTimePolySpace` | `Branching.lean`, `BranchingList.lean`, `BranchingComplexity.lean` | See Formalization Note 2 (base-case `\lVert x \rVert_0 \le s`) |
| **Definition 6** `def:candidates` & **Lemma 7** `lem:candidates` (`786–797`, proof `823–838`) | `IsUniformCandidateSupportSet`, `uniform_candidate_support_not_poly_in_m_delta`, `IsCandidateSupportSet`, `candidateSupportSet_isCandidateSupportSet`, `card_candidateSupportSet_le_pow`, `candidateEnum_factor_le_pow`, `streamCandidates_factorTimePolySpace`, `candidateEnum_factorTimePolySpace` | `Candidates.lean` | See Formalization Note 3 (`c`-parameterized candidate set `C(A, c)`) |
| **Lemma 8** `lem:2` (`814–822`) | `supportIndicator`, `supportIndicator_isLexMinOptimal` | `Caratheodory.lean` | Indicator `\mathrm{supp}(x^\ast)` is lex-min optimal for `A \mathrm{supp}(x^\ast)` |

## Formalization Notes

During formalization of `arXiv:2409.03681`, three minor statement-level hypotheses or boundary
conditions in `main.tex` needed explicit precision; in each case
the paper's proof strategy and Theorem 1 go through cleanly once sharpened, and we include both a
compiling counterexample to the literal phrasing and the repaired theorem under standard Lean
axioms:

1. **Field-size / primitive-root hypothesis in Theorem 2 (`lem:test`, `main.tex:603–609`, `arXiv:2409.03681`)**:
   The statement of Theorem 2 quantifies over an arbitrary field `\mathbb{F}` without requiring
   `|\mathbb{F}| > d` or a primitive `N`-th root of unity of order `N > d`. Over `\mathbb{F}_2` at
   degree `d = 2`, the polynomials `X^2 + X` and `0` induce identical evaluation functions yet
   disagree on the coefficient of `X^2`, proved in
   `Papers.arxiv_2409_03681.coeffTest_small_field_counterexample` (`CoeffTest.lean`). Under the
   standard DFT assumption from Jin–Vyas–Williams (2021, Lemma 3.2)—a primitive `N`-th root of
   unity `\omega \in \mathbb{F}` with `d < N` and `(N : \mathbb{F}) \neq 0`—exact coefficient
   extraction holds (`Papers.arxiv_2409_03681.coeff_eq_dft_sum`,
   `Papers.arxiv_2409_03681.coeff_eq_zero_iff_dft_sum`), together with the uniform streaming
   polynomial-space mod-`p` multi-tape Turing-machine certificates
   `Papers.arxiv_2409_03681.coeffTestZMod_time_and_space` and
   `Papers.arxiv_2409_03681.coeffTestZModByDeg_time_and_space` (with universal constants `C` and
   `d_exp` independent of `p`, `N`, `\omega`, `invT`, `t`, `evalF`, `cEval`, `T`, and `S`).

2. **Base-case support inequality in Algorithm 1 (`alg:main`, `main.tex:700`, `arXiv:2409.03681`)**:
   Line 700 of Algorithm 1 states the base case `s = 1` with strict support equality
   `\lVert x \rVert_0 = s`. When `s = 2`, the recursive split sets
   `\lfloor s/2 \rfloor = \lceil s/2 \rceil = 1`; as shown in
   `Papers.arxiv_2409_03681.strict_support_base_case_counterexample` (`Branching.lean`), no pair
   `(x_\ell, x_r)` with `\lVert x_\ell \rVert_0 = \lVert x_r \rVert_0 = 1` can sum to either the
   zero vector `0` or a unit vector `e_0`. Relaxing the base-case constraint to
   `\lVert x \rVert_0 \le s` preserves the exact complexity bound and proves Lemma 5 cleanly
   (`Papers.arxiv_2409_03681.branchAlg_sound`,
   `Papers.arxiv_2409_03681.branchAlg_eq_some_of_isLexMinOptimal`,
   `Papers.arxiv_2409_03681.branchSolveCertificate_factorTimePolySpace`).

3. **Objective dependence in Definition 6 & Lemma 7 (`def:candidates`, `lem:candidates`, `main.tex:786–797`, `arXiv:2409.03681`)**:
   The displayed definition of a candidate support set `\mathcal{C}` in `main.tex:786–793` takes
   only `A` as input while quantifying over all right-hand sides `b \in \mathbb{Z}^m` and all
   objective vectors `c \in \mathbb{Z}^n`. As proved in
   `Papers.arxiv_2409_03681.uniform_candidate_support_not_poly_in_m_delta` (`Candidates.lean`),
   already for `m = 1` and the nonnegative `1 \times \Delta` matrix `A = [1, 2, \dots, \Delta]`
   with pairwise distinct columns, every `c`-independent candidate support set has cardinality
   strictly greater than `\Delta^K` for every `K \in \mathbb{N}` (exceeding `(m \Delta)^{O(m)}`).
   As the paper's own proof at `main.tex:826` and Theorem 1 reduction at `main.tex:802` actually
   construct `\mathcal{C}` using the fixed objective `c` of the input instance, parameterizing
   Definition 6 as `IsCandidateSupportSet A c \Delta C` repairs Lemma 7 verbatim
   (`Papers.arxiv_2409_03681.candidateSupportSet_isCandidateSupportSet`,
   `Papers.arxiv_2409_03681.card_candidateSupportSet_le_pow`,
   `Papers.arxiv_2409_03681.streamCandidates_factorTimePolySpace`,
   `Papers.arxiv_2409_03681.candidateEnum_factorTimePolySpace`) and yields Theorem 1
   unconditionally.

## Module Architecture

The formalization comprises 35 submodules in `Papers/arxiv_2409_03681/`:

- **Core ILP & Sparsity**: `Defs.lean`, `Caratheodory.lean` (Equation `(1)`, Theorem 3, Lemma 8).
- **Coefficient Testing, Branching & Candidate Enumeration**: `CoeffTest.lean` (Theorem 2),
  `Branching.lean`, `BranchingList.lean`, `BranchingComplexity.lean` (Algorithm 1 & Lemma 5),
  `Candidates.lean` (Definition 6 & Lemma 7).
- **Polynomial-Time LP & Affine-Hull Machinery**: `EllipsoidCore.lean`, `EllipsoidFeas.lean`,
  `EllipsoidPoly.lean`, `EllipsoidLP.lean`, `EllipsoidLPPoly.lean`, `IntAffineHull.lean`,
  `IntAffineHullReduce.lean`, `IntEqAffineHull.lean`, `AffineHull.lean`.
- **Simplex Rounding & Kannan LLL/HKZ Reduction**: `SimplexRoundingCore.lean`,
  `SimplexRounding.lean`, `SimplexRoundingPoly.lean`, `KannanLLLCore.lean`, `KannanLLL.lean`,
  `KannanLLLPoly.lean`, `KannanHKZCore.lean`, `KannanHKZInsert.lean`, `KannanHKZEnum.lean`,
  `KannanHKZ.lean`, `KannanHKZEnumPoly.lean`, `KannanHKZPoly.lean`.
- **Lenstra–Kannan ILP (Theorem 4)**: `LenstraKannanCore.lean`, `LenstraKannanScheme.lean`,
  `LenstraKannan.lean`, `LenstraKannanPrimitivesPoly.lean`, `LenstraKannanPoly.lean`.
- **Main Result (Theorem 1 & WordRAM Corollary)**: `MainCore.lean`, `Main.lean`.

## Upstream Libraries Reused

- **`Mathlib`**: linear algebra, matrices, Gram–Schmidt / Euclidean spaces (`EuclideanSpace`),
  polynomials and primitive roots of unity (`IsPrimitiveRoot`), finite sets, `ZMod`, and real
  logarithms (`Real.logb`).
- **`Cslib` & `CslibFrontier`**: multi-tape Turing-machine complexity classes
  (`Turing.MultiTapeTM.ComputableInPolyTime`, `ComputableInPolySpace`, `DecidableInTimeAndSpace`),
  factored-time / polynomial-space native execution certificates
  (`Cslib.GenericRAM.NativeCertificate`, `FactorTimePolySpace`, `RecursiveScheme`,
  `IndexFold`), binary integer/rational encodings (`encIntBin`, `encRat`, `encList`, `encOption`),
  and logarithmic-word-size WordRAM simulation
  (`Cslib.WordRAM.UniformDecidableInTimeLogWord`,
  `Cslib.WordRAM.uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2409_03681.Main Papers.arxiv_2409_03681.CoeffTest
lake exe axioms --module Papers.arxiv_2409_03681.Main
lake exe axioms --module Papers.arxiv_2409_03681.CoeffTest
lake exe runLinter --no-build
```
