# Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2410.22477** (*"Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems"* by Josh Alman, Alexandr Andoni, and Hengjie Zhang), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_22477`.

## Source & Attribution

- **Title**: *Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems*
- **Author(s)**: Josh Alman, Alexandr Andoni, Hengjie Zhang
- **Copyright**: Copyright © 2024 Josh Alman, Alexandr Andoni, Hengjie Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22477 (`arXiv:2410.22477v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Machine Model

This package formalizes all nine compiled definitions, conjectures, lemmas, and theorems of `main.tex` unconditionally under standard Lean axioms:

- **Algorithms as concrete Word-RAM programs:** Lemma 2.2 (`fast_poly_eval`), Theorem 1.3 (`ov_main_theorem`), and Theorem 1.5 (`cp_main_theorem`) each construct an explicit uniform, width-blind (`¬prog.ReadsWidth`), deterministic (`prog.IsRandFree`) standard-basis Word-RAM program (`Cslib.WordRAM.Program .standard R`) whose worst-case step count and exact output semantics are verified end-to-end.
- **Word width:** Following the paper's `polylog(n)`-bit integer arithmetic (`main.tex:283,325`), the programs operate at any word width `W ≥ 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) = O(log n · log log n)`.
- **Uniformity in `p` for Theorem 1.3:** For every fixed `c > 1`, `ov_main_theorem` exhibits a single `p`-agnostic program that solves `OV(p)_{n,d}` simultaneously for all `p ∈ [0, 1]` (generalizing `p ∈ (0, 1)` to include the endpoints `0` and `1`):
  - for `1 < c ≤ 1.95`, it executes an exact Yates zeta-transform solver (`OVYates.lean`) with zero error in time `O((d + 1) · 2^d + n · d) = o(n^{1.99})`;
  - for `c > 1.95`, it executes a three-branch empirical-density dispatch program (`OVDispatch.lean`) that computes `p̂ = (∑_{i,k} X_{i,k}) / (n d)` and branches between prefix brute force (`p̂² ≤ q₁`), `none` (`p̂² ≥ q₂`), and the polynomial-method engine (`PolyMethodDriver.lean`) with `q = 2 ⌈log₂ n / (100 log₂ c)⌉` and `s = 2 ^ ⌊(δ_c / 4) log₂ n⌋`.
- **Dense matrix multiplication engine:** Lemma 2.2 (`fast_poly_eval`) and the polynomial-method driver instantiate Schönhage's rectangular matrix multiplication program from `CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.*` (`SchonhageDense.lean`, `DenseMatMulCallable.lean`).
- **Non-vacuity witnesses:** Intended-domain unconditional witnesses are proved for `fast_poly_eval` (`fast_poly_eval_nonvacuous`), `cp_main_theorem` (`cp_main_theorem_nonvacuous`), and `ov_main_theorem` (`ov_main_theorem_nonvacuous`).

## Upstream Libraries Used

- **`Mathlib`**: `PMF`, `MvPolynomial`, `Matrix`, `Real.log`, `Real.logb`, `Real.rpow`, `Nat.choose`, `Finset`, and standard analytic/combinatorial APIs.
- **`Cslib` / `CslibFrontier`**:
  - `CslibFrontier.Computability.Complexity.FineGrained` (`Cslib.Complexity.OV`, `Cslib.Complexity.encOV`, `Cslib.Complexity.DecidableInTimeO`)
  - `CslibFrontier.Probability.Distributional.Search` (`Cslib.Probability.DistributionalSearchProblem`, `ofRelation`, `experiment_pure_false`)
  - `CslibFrontier.Probability.Chernoff` (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`), `Concentration`, `IID`, `PMF.{Bind,Event,ToReal}`
  - `CslibFrontier.Foundations.Data.Nat.Choose.Real`
  - `CslibFrontier.Computability.WordRAM.*` (`Program`, `Executes`, `ExecWithin`, `Runs`, `Fits`, `Memory`, `Realizes`, `Signed`, `MemoryWindow.Dynamic`, `Call`, `SymbolicExec.Call`, `PreservesMask`, `ArrayNormalize`)
  - `CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.*` (`QueriedProduct`, `BandRead`, `Product.Width`, `Wanted.Setup`)
  - `CslibFrontier.Tactic.Realize` (`realize_prog`)

## Module Overview

| Module | Role |
| :--- | :--- |
| `Defs` | Conjecture 1.1, Defs 1.2 & 1.4, Lemma 2.1, polynomials |
| `ProbHelpers` | Binomial/Bernoulli tail and moment bounds |
| `PolynomialExpansion` | Multilinear Pascal expansion and monomial counts |
| `OVCoreLemma` | Lemma 2.3 (`ov_core_lemma`, integer companions) |
| `CPMinDist` | Closest-pair distance threshold concentration |
| `CPCoreLemma` | Lemma 3.1 (`cp_core_lemma`, `cp_core_lemma_int`) |
| `OVAnalysis` | Easy-YES / easy-NO / Markov bad-pair bounds |
| `SchonhageDense` | Rectangular dense integer matrix multiplication |
| `DenseMatMulCallable` | Relocatable Word-RAM matrix-multiply subroutine |
| `WordRAMBridge` | Vector-pair I/O layout and decoding primitives |
| `FastPolyEvalPrep` | Monomial-matrix assembly programs for Lemma 2.2 |
| `FastPolyEval` | Lemma 2.2 (`fast_poly_eval`, non-vacuity witness) |
| `PascalMath`, `PascalArith`, `PascalDP` | Exact Pascal coefficient tables and Word-RAM DP |
| `PolyMethodPrep`, `PolyMethodFill`, `PolyMethodScan` | Left/right matrix fill and threshold scan blocks |
| `PolyMethodParams`, `PolyMethodInit`, `PolyMethodStep` | Parameter computation, initialization, block step |
| `PolyMethodKernel`, `PolyAsymptotics` | Running-time envelope and asymptotic bounds |
| `PolyMethodPhaseB`, `PolyMethodDriver` | Full polynomial-method Word-RAM driver |
| `CPWordRAM` | Theorem 1.5 (`cp_main_theorem`, witness) |
| `OVYates` | Exact Yates zeta-transform solver (`1 < c ≤ 1.95`) |
| `OVDispatch` | Empirical-density 3-branch dispatch (`c > 1.95`) |
| `OVWordRAM` | Theorem 1.3 (`ov_main_theorem`, witness) |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Conjecture 1.1 (`main.tex:162-164`) | `Papers.arxiv_2410_22477.OVConjecture` | Source quantifies `∀ δ > 0`; Lean `OVConjecture : Prop` has no outer binders and quantifies `∀ δ : ℝ, 0 < δ → ...` directly in its body. | Source asserts `∃ c > 0` such that OV at `d = c log n` has no `O(n^{2-δ})` algorithm; Lean asserts `∃ c > 0, ¬DecidableInTimeO (ovLowDim c) encOV (fun p => (p.1.length : ℝ) ^ (2 - δ))`. | Canonical `Cslib.Complexity.OV`, `encOV`, `DecidableInTimeO` with `ovLowDim c` restricting equal-size lists and `dim ≤ c log₂ n`. | Defined as a `Prop` (not an axiom); exact complexity-theoretic carrier with `log₂` matching paper convention; zero dummy binders. | FAITHFUL |
| Definition 1.2 (`main.tex:179-181`) | `Papers.arxiv_2410_22477.ovProblem`, `ovDistribution`, `ovAccepts` | Explicit binders `(n d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)`; typeclasses none; matches i.i.d. `Bernoulli(p)` input parameters and extends smoothly to endpoints `0, 1`. | Defines the `DistributionalSearchProblem` on two independent sets of `n` i.i.d. `Bernoulli(p)` vectors in `{0, 1}^d` accepting `some (i, j)` iff `⟨X i, Y j⟩ = 0` and `none` iff no orthogonal pair exists. | Canonical `Cslib.Probability.DistributionalSearchProblem.ofRelation`, `Cslib.Probability.PMF.iid`, `PMF`, and exact `bitInnerProd`. | Exact product measure (`bernoulliBitPMF` → `bernoulliVecPMF` → `ovDistribution`); no totalization hazards; `ovAccepts_some`/`ovAccepts_none` verified. | FAITHFUL |
| Theorem 1.3 (`main.tex:198-200`) | `Papers.arxiv_2410_22477.ov_main_theorem`, `ov_main_theorem_nonvacuous` | Outer signature has zero outer binders; inside `∃ C_save > 0, ∀ c > 1, ...`, takes `n ≥ n₀`, integer dimension `d ∈ [c log₂ n - 1, c log₂ n]` (explicit integer rounding of `d = c log n`), word width `W ≥ 1000 (⌊log₂ n⌋ + 1)(⌊log₂(⌊log₂ n⌋ + 2)⌋ + 1)`, and `p ∈ [0, 1]` (generalizing `p ∈ (0, 1)`). | Exhibits a single `p`-agnostic, uniform, width-blind (`¬ReadsWidth`), deterministic (`IsRandFree`) standard Word-RAM program running in worst-case time `≤ n^{2 - δ}` (`δ > 0`, `δ ≥ C_save · log(log c) / log c` for `c > e`) whose decoded output solves `ovProblem n d p hp0 hp1` with failure probability `≤ 4 n^{-1/40000} = o(1)`. | Canonical `Cslib.WordRAM.Program .standard`, `Executes`, `vecPairInput`, `decodeOVOutput`, `ovProblem`, and `experiment`. | Unconditional intended-domain witness `ov_main_theorem_nonvacuous` proved at `c = 3 > e`, `n ≥ 16`, `d ≥ 3`; covers all `c > 1` (`1 < c ≤ 1.95` via Yates, `c > 1.95` via 3-branch dispatch) and all `p ∈ [0, 1]` with zero invented hypotheses. | GENERALIZES |
| Definition 1.4 (`main.tex:217-219`) | `Papers.arxiv_2410_22477.cpProblem`, `cpDistribution`, `cpAccepts` | Explicit binders `(n d : ℕ)`; typeclasses none; matches two sets of `n` uniform random vectors in `{0, 1}^d`. | Defines the `DistributionalSearchProblem` on two independent sets of `n` uniform vectors in `{0, 1}^d` accepting `(i, j)` iff `hammingDist (X i) (Y j)` attains the global minimum over `X × Y`. | Canonical `DistributionalSearchProblem.ofRelation`, `Cslib.Probability.PMF.iid`, `PMF.uniformOfFintype`, and exact `hammingDist`. | Uniformity `uniformVecPMF_apply` verified as `(2^d)⁻¹`; exact `L₁`/Hamming distance on `{0, 1}^d`; zero junk values. | FAITHFUL |
| Theorem 1.5 (`main.tex:223-225`) | `Papers.arxiv_2410_22477.cp_main_theorem`, `cp_main_theorem_nonvacuous` | Outer signature has zero outer binders; inside `∃ C_save > 0, ∀ c > 1, ...`, takes `n ≥ n₀`, integer dimension `d ∈ [c log₂ n - 1, c log₂ n]`, and word width `W ≥ 1000 (⌊log₂ n⌋ + 1)(⌊log₂(⌊log₂ n⌋ + 2)⌋ + 1)`. | Exhibits a uniform, width-blind (`¬ReadsWidth`), deterministic (`IsRandFree`) standard Word-RAM program running in worst-case time `≤ n^{2 - δ}` (`δ > 0`, `δ ≥ C_save · log(log c) / log c` for `c > e`) whose decoded output solves `cpProblem n d` with failure probability `≤ 2 n^{-1/400} = o(1)`. | Canonical `Cslib.WordRAM.Program .standard`, `Executes`, `vecPairInput`, `decodeCPOutput`, `cpProblem`, and `experiment`. | Unconditional intended-domain witness `cp_main_theorem_nonvacuous` proved at `c = 3 > e`, `n ≥ 16`, `d ≥ 3`; connects directly to `PolyMethodDriver` and `CPCoreLemma` with zero smuggled hypotheses. | FAITHFUL |
| Lemma 2.1 (`main.tex:273-277`) | `Papers.arxiv_2410_22477.chernoff_bound`, `chernoff_bound_indep` | Binders `{α : Type*} [Fintype α] (n : ℕ) (p : PMF α) (score : α → ℝ)` with `[0, 1]`-bounded support hypothesis `hscore` (standard Chernoff range implicit in `main.tex:273`) and `{δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)`; `[Fintype α]` inferred from `α`. | Proves `Pr[\lvert ∑ i, score (outcome i) - μ \rvert ≥ δ μ] ≤ 2 exp(-δ² μ / 3)` where `μ = n · E[score]`. | Canonical `Cslib.Probability.PMF.iid`, `toOuterMeasure`, and `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`. | Directly instantiated on `Bool` / `Fin d → Bool` in `ProbHelpers.lean`; `score ∈ [0, 1]` guards against unbounded random variables for which the inequality fails. | FAITHFUL |
| Lemma 2.2 (`main.tex:282-284`) | `Papers.arxiv_2410_22477.fast_poly_eval`, `fast_poly_eval_nonvacuous` | Zero outer binders; inner quantifiers take `(W N dim M A : ℕ)`, `P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ`, monomial list `ms : Fin M → MonomialSpec dim` agreeing with `P` on `{0, 1}^{2 dim}` with `\lvert coeff \rvert ≤ A`, `M^10 ≤ N` (`M ≤ N^{0.1}`), `10^50 ≤ N` (asymptotic threshold of Schönhage), `A_pts, B_pts : Fin N → Fin dim → Bool`, and logarithmic word-width `Fits W` bounds covering the input and dynamic window. | Exhibits a single uniform, width-blind, deterministic standard Word-RAM program running in time `≤ C ((dim + 1) N (M + 1) + (⌊log₂ N⌋ + 1)² N² + ⌊log₂(A + 2)⌋ + 1) = Õ(N² + dim · N^{1.1})` and writing exact `Signed.encode (MvPolynomial.eval (boolToIntVec (A_pts i) (B_pts j)) P)` at `outPtr + i N + j` for all `i, j : Fin N`. | Canonical Mathlib `MvPolynomial`, `Cslib.WordRAM.Program .standard`, `Executes`, `Runs`, `Signed.encode`, and Schönhage `DenseMatMul` (`CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.*`). | Unconditional intended-domain witness `fast_poly_eval_nonvacuous` proved for `P = 3 x₀ y₀ - 5 x₁ y₁` at `N = 10^50`, `dim = 2`, `M = 2`, `A = 5`; exact signed integer evaluation with zero truncation. | FAITHFUL |
| Lemma 2.3 (`main.tex:311-316`) | `Papers.arxiv_2410_22477.ov_core_lemma`, `ov_core_lemma_int`, `ov_core_lemma_int_any` | Binders `{c : ℝ} (hc : 1 < c)`; inside `∃ n₀`, takes `n ≥ n₀`, `d ∈ [c log₂ n - 1, c log₂ n]`, `p ∈ [0, 1]` with `√(1/c) ≤ p ≤ 3 √(1/c)` (standing §2.1 regime, `main.tex:265`), with concrete even `q = ovDegree c n` and `s = ovGroupSize c n = n^{Θ(log log c / log c)}`. | Proves `Pr[ovGroupSum p q X_i y_j < (p² d)^q] ≥ 1 - n^{-1/20000}` under `ovGroupPairPMF s d p hp0 hp1` (plus integer-centered companions `ov_core_lemma_int` and `ov_core_lemma_int_any` for `r ∈ [p² d - 2, p² d]`). | Canonical `PMF`, `Cslib.Probability.PMF.iid`, `ovGroupPairPMF`, `ovGroupSum`, `ovDegree`, `ovGroupSize`. | Jointly instantiated for all `c > 1.95` inside `OVAnalysis.lean` and `OVWordRAM.lean`; exact `1 - n^{-1/20000}` probability bound via events `E₁, E₂, E₃` matching `main.tex:335-426`. | FAITHFUL |
| Lemma 3.1 (`main.tex:458-463`) | `Papers.arxiv_2410_22477.cp_core_lemma`, `cp_core_lemma_int` | Binders `{c : ℝ} (hc : 1 < c)`; inside `∃ n₀`, takes `n ≥ n₀`, `d ∈ [c log₂ n - 1, c log₂ n]`, with even `q = ovDegree c n` and `s = ovGroupSize c n = n^{Θ(log log c / log c)}`. | Proves `Pr[∀ t ≤ (1/2 - 1/(4 √c)) d, cpGroupSum q X_i y_j < (d/2 - t)^q] ≥ 1 - n^{-1/200}` under `cpGroupPairPMF s d` (plus integer-scaled companion `cp_core_lemma_int` for `(2 z - d)^q`). | Canonical `PMF`, `PMF.uniformOfFintype`, `Cslib.Probability.PMF.iid`, `cpGroupPairPMF`, `cpGroupSum`, `cpThresholdDelta`. | Jointly instantiated for all `c > 1` inside `CPWordRAM.lean`; exact `1 - n^{-1/200}` probability bound via events `E₂, E₃` matching `main.tex:464-533`. | FAITHFUL |
