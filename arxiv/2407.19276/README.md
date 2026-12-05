# Linear maps preserving $\ell_p$-norm parallel vectors (`arXiv:2407.19276v1`)

Lean 4 formalization of Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, *"Linear maps preserving $\ell_p$-norm parallel vectors"*, [`arXiv:2407.19276v1`](https://arxiv.org/abs/2407.19276).

## Source & Attribution

- **Title**: *Linear maps preserving $\ell_p$-norm parallel vectors*
- **Author(s)**: Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, Ngai-Ching Wong
- **Copyright**: Copyright © 2024 Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, Ngai-Ching Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19276 (`arXiv:2407.19276v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, corollary, sharpness example, and remark compiled in `main.tex` (`arXiv:2407.19276v1`) is formalized in `Papers/arxiv_2407_19276/` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PiLp`, `lp`, `ZeroAtInftyContinuousMap`, `ContinuousMap`, `StoneCech`, `WeakDual`, `Matrix`).
- **Formalization notes**: Three minor repairable discrepancies in `arXiv:2407.19276v1`—in the proof step of Lemma 3.3(b)(ii) (`main.tex:1049-1054`), in Eq. (3.3) of Theorem 3.4 (`main.tex:1123`), and in Theorem 3.5 (`main.tex:1257`)—are refuted via unconditional counterexamples under standard Lean axioms and formalized in their sharp repaired forms; see [`## Formalization Notes`](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - Cited manuscript in preparation (`[LTWW-poa]`): Theorem 3.5 and Corollary 3.6 take `ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis` (defined in `PaperLib/Topology/ContinuousMap/NormParallelPreserver.lean`) explicitly as a hypothesis parameter in `Papers.arxiv_2407_19276.ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays` and `Papers.arxiv_2407_19276.lp.preservesTEAPairsBothWays_top_tfae`.
  - Open problems (Problem 3.7): formalized via canonical `Prop` conjecture definitions `ZeroAtInftyContinuousMap.{OneSidedTEAPreserverIsometryConjecture, OneSidedNormParallelIsometryConjecture}` and `lp.{OneSidedBijectiveTEAPreserverIsometryConjecture, OneSidedBijectiveNormParallelIsometryConjecture}` in `PaperLib/`, together with paper-level bridge equivalences and conditional derivations in `InfiniteCStar.lean`.

## Formalization Notes

Three repairable statements in Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, *"Linear maps preserving $\ell_p$-norm parallel vectors"* (`arXiv:2407.19276v1`, `main.tex`) are accompanied by unconditional counterexamples under standard Lean axioms together with their sharp repaired formulations:

1. **Lemma 3.3(b)(ii) proof step (`main.tex:1049-1054`, `arXiv:2407.19276v1`)**:
   - **Source text**: Assuming a unit vector $v = (v_\lambda)_{\lambda \in \Lambda} \in \ell_\infty(\Lambda)$ with $Tv = 0$ and setting $\Lambda' = \{\lambda \in \Lambda : |v_\lambda| < 1\}$, the proof asserts: *"For any $\mathbf{x}, \mathbf{y} \in \ell_\infty(\Lambda)$ such that their $\lambda$-coordinates $\mathbf{e}_\lambda^{\mathrm{t}}\mathbf{x} = \mathbf{e}_\lambda^{\mathrm{t}}\mathbf{y} = 0$ for all $\lambda$ outside $\Lambda'$, we see that $\xi\mathbf{v} + \mathbf{x}$ and $\xi\mathbf{v} + \mathbf{y}$ are parallel for large $\xi > 0$."*
   - **Mathematical clarification**: When $\Lambda'$ is infinite and $\sup_{\lambda \in \Lambda'} |v_\lambda| = 1$, there need not exist any $\xi > 0$ making $\xi v + x$ and $\xi v + y$ parallel. Specifically, on $\ell_\infty(\mathbb{N})$ with $v_n = 1 - \frac{1}{n+2}$ (so $|v_n| < 1$ for every $n \in \mathbb{N}$ and $\Lambda' = \mathbb{N}$), taking $x = \mathbf{1}_{2\mathbb{N}}$ and $y = \mathbf{1}_{2\mathbb{N}+1}$ yields $\|\xi v + x\|_\infty = \|\xi v + y\|_\infty = \xi + 1$ for every $\xi > 0$, whereas $|(\xi v + x)_n + \mu (\xi v + y)_n| \le 2\xi + 1 < 2\xi + 2$ for every unimodular scalar $\mu$ and every $n \in \mathbb{N}$.
   - **Counterexample (`InfiniteLInftyInjectivity.lean`)**: `Papers.arxiv_2407_19276.lp.exists_counterexample_proof_lem_inf_par_1dim_F_b_ii` (under standard Lean axioms).
   - **Repaired formalization**: Lemma 3.3(b)(ii) itself holds unconditionally. `Papers.arxiv_2407_19276.lp.injective_of_preservesNormParallel_of_one_lt_rank_top` and `Papers.arxiv_2407_19276.lp.injective_of_preservesNormParallel_of_one_lt_finrank_top` prove it by splitting on whether at least two coordinates satisfy $\|v_\lambda\| < 1$ (restricting to a two-dimensional coordinate subspace where $\max\{\|v_{\lambda_1}\|, \|v_{\lambda_2}\|\} < 1$ so the scaling argument applies) or at most one coordinate satisfies $\|v_\lambda\| < 1$ (leaving infinitely many coordinates of modulus $1$, handled by Stone–Čech peak separation).

2. **Eq. (3.3) in Theorem 3.4 (`main.tex:1123`, `arXiv:2407.19276v1`)**:
   - **Source text**: For arbitrary $\mathbf{x} = (x_\lambda)_{\lambda \in \Lambda} \in c_0(\Lambda)$ and $\mathbf{y} = T(\mathbf{x})$, Theorem 3.4 writes $|y_{\beta'}| \le \gamma$ when $\beta' \in \Lambda \setminus \Lambda_1$.
   - **Mathematical clarification**: The proof (`main.tex:1231-1238`) restricts to unit vectors $\|\mathbf{x}\|_\infty = 1$; for general $\mathbf{x} \in c_0(\Lambda)$ with $\|\mathbf{x}\|_\infty > 1$, the missing factor $\|\mathbf{x}\|_\infty$ is required.
   - **Counterexample (`InfiniteC0.lean`)**: `Papers.arxiv_2407_19276.ZeroAtInftyContinuousMap.exists_counterexample_eq_Lambda_2_unbounded_norm` (under standard Lean axioms) constructs the linear isometry $S : C_0(\mathbb{N}, \mathbb{K}) \to C_0(\mathbb{N}, \mathbb{K})$ given by $(Sy)_0 = y_0$, $(Sy)_1 = \frac{1}{2} y_0$, $(Sy)_{n+2} = y_{n+1}$, verifies the sharp normalized bound $\|T y \beta'\| \le \gamma \|y\|_\infty$ for $\beta' \notin \Lambda_1$, and proves that no tuple $(\gamma, \Lambda_1, \mu, \tau)$ simultaneously satisfies Eq. (3.2) and the unnormalized inequality Eq. (3.3) ($\|T y \beta'\| \le \gamma$ for all $y \in C_0(\mathbb{N}, \mathbb{K})$ and $\beta' \notin \Lambda_1$).
   - **Repaired formalization**: `Papers.arxiv_2407_19276.ZeroAtInftyContinuousMap.exists_coord_rep_of_preservesNormParallelBothWays`, `Papers.arxiv_2407_19276.ZeroAtInftyContinuousMap.exists_coord_rep_of_isometry`, and `Papers.arxiv_2407_19276.ZeroAtInftyContinuousMap.preservesTEAPairsBothWays_tfae` establish the sharp bound `‖T x β'‖ ≤ γ * ‖x‖` for all `β' ∉ Λ₁` and all `x : C₀(Λ, 𝕜)`.

3. **Theorem 3.5 (`main.tex:1257`, `arXiv:2407.19276v1`)**:
   - **Source text**: For compact Hausdorff spaces $X, Y$ with $|X|, |Y| \ge 3$ and a bijective linear map $T : C(X) \to C(Y)$ such that both $T$ and $T^{-1}$ preserve parallel pairs, Theorem 3.5 states: *"there is a homeomorphism $\sigma: Y\to X$ and a constant unimodulus function $h\in C(Y)$ such that $Tf(y) = h(y)f(\sigma(y))$ for any $f\in C(X)$ and $y\in Y$."*
   - **Mathematical clarification**: Two qualifications are needed in the stated representation:
     - Norm-parallel preservation is invariant under scaling by any $\gamma > 0$ (as used in Corollary 3.6), so $T$ need not be an isometry (e.g., $T = 2 \cdot \mathrm{id}$ on $C(\mathrm{Fin}\, 3, \mathbb{K})$).
     - The continuous unimodular multiplier $h \in C(Y)$ need not be constant (e.g., $(Tf)(y) = u(y) f(y)$ with $u(0) = 1$, $u(1) = u(2) = -1$ on $C(\mathrm{Fin}\, 3, \mathbb{K})$).
   - **Counterexamples (`InfiniteCStar.lean`)**: `Papers.arxiv_2407_19276.ContinuousMap.exists_counterexample_thm_C_X_unscaled` refutes the omitted positive scale $\gamma > 0$ and `Papers.arxiv_2407_19276.ContinuousMap.exists_counterexample_thm_C_X_constant_unimodular` refutes constancy of $h$, both under standard Lean axioms.
   - **Repaired formalization**: Both `ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis` (`PaperLib/Topology/ContinuousMap/NormParallelPreserver.lean`) and `Papers.arxiv_2407_19276.ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays` (`InfiniteCStar.lean`) use `T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y)` with `0 < γ`, homeomorphism `σ : Y ≃ₜ X`, and continuous unimodular `u : C(Y, 𝕜)` (`∀ y : Y, ‖u y‖ = 1`), matching Corollary 3.6.

## Module Map

### Paper Modules (`Papers/arxiv_2407_19276/`)

- [`Papers/arxiv_2407_19276.lean`](Papers/arxiv_2407_19276/): Root umbrella module re-exporting all 11 modules under `namespace Papers.arxiv_2407_19276`.
- [`Defs.lean`](Papers/arxiv_2407_19276/Defs.lean): Nonnegative-real `RCLike` scalars, TEA pairs (`IsTEAPair`), norm-parallel pairs (`IsNormParallel`), one-sided/two-sided preservers, strict convexity (`1 < p < ∞`) on `PiLp` and `lp`, monomial matrices (`IsMonomial`, `AtMostOneNonzeroPerRow`), and `PiLp` matrix-linear-map bridges (`matrixToLin`, `linToMatrix`).
- [`AMatrix.lean`](Papers/arxiv_2407_19276/AMatrix.lean): The $2 \times 2$ Hermitian matrix `Matrix.hermitianTwoMatrix`, Lemma 2.4 (including Eq. (2.1)) for strictly diagonally dominant unique-max preservers, and `n ≥ 3` reduction to `a • 1`.
- [`FiniteL1.lean`](Papers/arxiv_2407_19276/FiniteL1.lean): Lemma 2.1, monomial and generalized-permutation invariance, semigroup structure (`atMostOneNonzeroPerRowSubmonoid`, `preservesTEAPairsSubmonoid`, `preservesNormParallelSubmonoid`), Theorem 1.1, and invertible `ℓ₁` preservers.
- [`FiniteLInfty.lean`](Papers/arxiv_2407_19276/FiniteLInfty.lean): Lemma 2.2, Lemma 2.3, and the rank-`1` sharpness counterexample on `ℝ²`.
- [`FiniteLInftyClass.lean`](Papers/arxiv_2407_19276/FiniteLInftyClass.lean): Theorem 1.2, explicit `ℝ²`/`ℂ²` specializations, Corollary 1.3, and the bijective `n ≥ 3` equivalence remark.
- [`InfiniteChar.lean`](Papers/arxiv_2407_19276/InfiniteChar.lean): Section 3 `1 < p < ∞` strict convexity on `ℓ_p(Λ)`, Stone–Čech isometric isomorphism `ℓ_∞(Λ) ≃ₗᵢ C(StoneCech Λ, 𝕜)`, Lemma 3.1, infinite matrix representations (`lp.repMatrix`, `ZeroAtInftyContinuousMap.repMatrix`), unbounded/weak* zero-matrix counterexamples, weak*-continuous uniqueness, and infinite-dimensional monomial / generalized-permutation invariance.
- [`InfiniteL1.lean`](Papers/arxiv_2407_19276/InfiniteL1.lean): Theorem 3.2 classifying bounded linear TEA and norm-parallel preservers on `ℓ₁(Λ)`.
- [`InfiniteLInfty.lean`](Papers/arxiv_2407_19276/InfiniteLInfty.lean): Lemma 3.3(a), Lemma 3.3(b)(i) for `c₀(Λ)` and `ℓ_∞(Λ)`, Lemma 3.3(b)(ii) for `c₀(Λ)`, and right-shift non-surjective isometry sharpness on `c₀(ℕ)`.
- [`InfiniteLInftyInjectivity.lean`](Papers/arxiv_2407_19276/InfiniteLInftyInjectivity.lean): Lemma 3.3(b)(ii) for `ℓ_∞(Λ)`, right-shift sharpness on `ℓ_∞(ℕ)`, and the unconditional counterexample to the intermediate claim in `main.tex:1049-1054`.
- [`InfiniteC0.lean`](Papers/arxiv_2407_19276/InfiniteC0.lean): Theorem 3.4 for two-sided preservers and isometries on `C₀(Λ, 𝕜)`, and the counterexample for the unnormalized inequality Eq. (3.3).
- [`InfiniteCStar.lean`](Papers/arxiv_2407_19276/InfiniteCStar.lean): Theorem 3.5, its unscaled and constant-weight counterexamples, Corollary 3.6, and Problem 3.7 bridges.

### Reusable Domain Leaves (`PaperLib/`)

- [`PaperLib/Topology/ContinuousMap/NormParallelPreserver.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/ContinuousMap/NormParallelPreserver.lean): TEA/norm-parallel definitions and two-way preserver invariance for weighted compositions on `C(X, 𝕜)`, `ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis`, and `ZeroAtInftyContinuousMap.{OneSidedTEAPreserverIsometryConjecture, OneSidedNormParallelIsometryConjecture}`.
- [`PaperLib/Analysis/SequenceSpace/NormParallelPreserver.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SequenceSpace/NormParallelPreserver.lean): Scaled surjective-isometry invariance on `lp E p` (`1 ≤ p ≤ ∞`) and `lp.{OneSidedBijectiveTEAPreserverIsometryConjecture, OneSidedBijectiveNormParallelIsometryConjecture}` with implication theorem.

## Source Correspondence

All declarations in `Papers/arxiv_2407_19276/` live inside `namespace Papers.arxiv_2407_19276`.

| Paper Label / Location | Mathematical Content | Lean Declaration(s) |
|---|---|---|
| Eqs. (1.1)–(1.2) (`main.tex:181-187`) | Norm-parallel and TEA pairs | `NormedSpace.IsNormParallel`, `NormedSpace.IsTEAPair` |
| Eqs. (1.3)–(1.4) (`main.tex:190-196`) | Norm-parallel and TEA preservers | `NormedSpace.PreservesNormParallel`, `NormedSpace.PreservesTEAPairs` |
| Section 1 & 3 (`main.tex:199-208, 838-844`) | Strict convexity (`1 < p < ∞`), every linear map preserves TEA/parallel | `PiLp.preservesTEAPairs_of_one_lt_lt_top`, `PiLp.preservesNormParallel_of_one_lt_lt_top`, `lp.preservesTEAPairs_of_one_lt_lt_top`, `lp.preservesNormParallel_of_one_lt_lt_top` |
| Theorem 1.1 (`main.tex:219-229`) | Classification of TEA and parallel preservers on `(𝔽ⁿ, ‖·‖₁)` | `PiLp.preservesTEAPairs_one_iff`, `PiLp.preservesNormParallel_one_iff`, `PiLp.preservesNormParallel_one_iff_finrank_range_le_one` |
| Section 1 remarks (`main.tex:233-247`) | Semigroup structure and invertible `ℓ₁` monomial characterization | `Matrix.atMostOneNonzeroPerRowSubmonoid`, `PiLp.mem_preservesTEAPairsSubmonoid_one_iff`, `PiLp.mem_preservesNormParallelSubmonoid_one_iff`, `PiLp.bijective_and_preservesTEAPairs_one_iff_isMonomial`, `PiLp.bijective_and_preservesNormParallel_one_iff_isMonomial` |
| Theorem 1.2 (`main.tex:250-277`) | Classification of parallel and TEA preservers on `(𝔽ⁿ, ‖·‖_∞)` | `PiLp.preservesNormParallel_top_iff`, `PiLp.preservesTEAPairs_top_iff`, `PiLp.preservesTEAPairs_top_real_two_iff`, `PiLp.preservesTEAPairs_top_complex_two_iff` |
| Corollary 1.3 & remark (`main.tex:282-308`) | TFAE for `n ≥ 3` (`ℓ_∞`) and bijective equivalence | `PiLp.preservesTEAPairs_top_tfae`, `PiLp.preservesNormParallel_top_iff_preservesTEAPairs_of_bijective` |
| Lemma 2.1 & invariance (`main.tex:334-346`) | Finite `ℓ₁`/`ℓ_∞` TEA & parallel criteria; monomial / gen-perm invariance | `PiLp.isTEAPair_one_iff`, `PiLp.isNormParallel_one_iff`, `PiLp.isTEAPair_top_iff`, `PiLp.isNormParallel_top_iff`, `PiLp.preservesTEAPairs_one_comp_monomial_iff`, `PiLp.preservesNormParallel_comp_generalizedPermutation_iff` |
| Lemma 2.2 (`main.tex:444-490`) | Pairwise `ℓ_∞`-parallel subspace has dimension `≤ 1` | `PiLp.finrank_le_one_of_pairwise_isNormParallel_top` |
| Lemma 2.3 & `ℝ²` example (`main.tex:494-620`) | Invertibility of TEA and rank-`≥ 2` parallel preservers (`ℓ_∞`), `ℝ²` sharpness | `PiLp.bijective_of_preservesTEAPairs_top`, `PiLp.bijective_of_preservesNormParallel_top_of_one_lt_finrank`, `PiLp.exists_rankOne_preservesTEAPairs_and_normParallel_top_real_two` |
| Lemma 2.4, Eq. (2.1) (`main.tex:625-714`) | Strictly diagonally dominant unique-max matrices; `A = aI` for `n ≥ 3` | `Matrix.strictlyDiagDom_preserves_unique_max_iff`, `Matrix.strictlyDiagDom_eq_smul_one_of_three_le` |
| Section 3 Stone–Čech (`main.tex:848-850`) | Isometric isomorphism `ℓ_∞(Λ) ≃ₗᵢ C(StoneCech Λ, 𝕜)` | `lp.topLinearIsometryEquivContinuousMapStoneCech` |
| Lemma 3.1 (`main.tex:852-867`) | Coordinate/ultrafilter TEA & parallel characterizations (`ℓ₁`, `c₀`, `ℓ_∞`) | `lp.isTEAPair_one_iff`, `lp.isNormParallel_one_iff`, `ZeroAtInftyContinuousMap.isTEAPair_iff`, `ZeroAtInftyContinuousMap.isNormParallel_iff`, `lp.isTEAPair_top_iff`, `lp.isNormParallel_top_iff` |
| Section 3 matrix & operator remarks (`main.tex:869-902`) | Unbounded/`ℓ_∞` zero-matrix examples, weak* uniqueness, monomial operators | `ZeroAtInftyContinuousMap.exists_ne_zero_repMatrix_eq_zero`, `lp.exists_top_clm_ne_zero_repMatrix_eq_zero`, `lp.eq_of_repMatrix_eq_of_weakStarContinuous`, `lp.monomialLinearEquiv`, `lp.genPermLinearIsometryEquiv` |
| Theorem 3.2 (`main.tex:904-974`) | Bounded linear TEA & parallel preservers on `ℓ₁(Λ)` | `lp.preservesTEAPairs_one_iff`, `lp.preservesNormParallel_one_iff` |
| Lemma 3.3 & shift (`main.tex:980-1068`) | Pairwise parallel `dim ≤ 1`; injectivity on `c₀(Λ)`/`ℓ_∞(Λ)`; right shift | `lp.rank_le_one_of_pairwise_isNormParallel_top`, `ZeroAtInftyContinuousMap.injective_of_preservesTEAPairs`, `lp.injective_of_preservesTEAPairs_top`, `ZeroAtInftyContinuousMap.injective_of_preservesNormParallel_of_one_lt_rank`, `lp.injective_of_preservesNormParallel_of_one_lt_rank_top`, `ZeroAtInftyContinuousMap.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective`, `lp.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective_top`, `lp.exists_counterexample_proof_lem_inf_par_1dim_F_b_ii` |
| Theorem 3.4 (`main.tex:1104-1243`) | Two-sided preservers and isometry representation on `c₀(Λ)` (repaired Eq. (3.3)) | `ZeroAtInftyContinuousMap.preservesTEAPairsBothWays_tfae`, `ZeroAtInftyContinuousMap.exists_coord_rep_of_preservesNormParallelBothWays`, `ZeroAtInftyContinuousMap.exists_coord_rep_of_isometry`, `ZeroAtInftyContinuousMap.exists_counterexample_eq_Lambda_2_unbounded_norm` |
| Theorem 3.5 (`main.tex:1253-1261`) | Two-sided norm-parallel preservers on `C(X)` (repaired + counterexamples) | `ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays`, `ContinuousMap.preservesTEAPairsBothWays_of_pos_weightedComp`, `ContinuousMap.preservesNormParallelBothWays_of_pos_weightedComp`, `ContinuousMap.exists_counterexample_thm_C_X_unscaled`, `ContinuousMap.exists_counterexample_thm_C_X_constant_unimodular` |
| Corollary 3.6 (`main.tex:1265-1289`) | Two-sided preservers on `ℓ_∞(Λ)` | `lp.preservesTEAPairsBothWays_top_tfae` |
| Problem 3.7 (`main.tex:1291-1295`) | One-sided preserver problems on `c₀(Λ)` and bijective `ℓ_∞(Λ)` | `ZeroAtInftyContinuousMap.oneSidedTEAPreserverIsometryConjecture_iff_preservesTEAPairs`, `ZeroAtInftyContinuousMap.oneSidedNormParallelIsometryConjecture_iff_preservesNormParallel`, `lp.oneSidedBijectiveTEAPreserverIsometryConjecture_iff_preservesTEAPairs`, `lp.oneSidedBijectiveNormParallelIsometryConjecture_iff_preservesNormParallel`, `lp.exists_genPerm_of_oneSidedBijectiveNormParallelIsometryConjecture` |
