# Formalization of *A computationally efficient arc-search interior-point algorithm for nonlinear constrained optimization* (`arXiv:2406.00436v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaguang Yang, *A computationally efficient arc-search interior-point algorithm for nonlinear constrained optimization* (`2nArc.tex`, titled *An arc-search interior-point algorithm for nonlinear constrained optimization* in the TeX source, `arXiv:2406.00436v2`; published in *Computational Optimization and Applications*, 90(3), 969–995, 2025).

## Scope

- **Canonical carriers**: Nonlinear programs are represented using `Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin p)` from `PaperLib.Optimization.NonlinearProgramming.{KarushKuhnTucker,SecondOrder}`, together with `Mathlib` Fréchet derivatives, gradients, Hessians, and block-matrix algebra.
- **Coverage**: All mathematical propositions, theorems, lemmas, and analytical remarks from Sections 2–4 (Propositions 2.1 and 3.1, Theorems 3.1 and 4.1, Lemmas 3.1–3.3 and 4.1–4.14, Remarks 2.1, 3.4, 4.1, 4.2, and the warm-start analysis for Algorithms 3.1–3.3) are formalized in full, along with the analytical Section 5 example `(LD1)` (`ld1_violates_B3`) and joint non-vacuity witnesses (`prop2_1_nonvacuous`, `theorem4_1_nonvacuous`). Empirical MATLAB benchmark tables and plots in Section 5 (`HS19`, Hock–Schittkowski numerical test tables) and prose-only conclusions in Section 6 are outside the proof scope.
- **Formalization notes**: Ten minor repairable discrepancies in the compiled source `2nArc.tex` (`arXiv:2406.00436v2`) were identified, each documented under `## Formalization Notes` below with a machine-checked counterexample under standard Lean axioms in `CounterexamplesAndExamples.lean` and a sharp repaired theorem supporting the full convergence proof through Theorem 4.1.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2406_00436.lean` | Root umbrella re-exporting all eight submodules |
| `Papers/arxiv_2406_00436/Defs.lean` | `BlockIdx`, `State`, `NLP`, `kktMap`, `kktJacobian`, `hasFDerivAt_kktMapVec`, `merit`, `dualMeasure`, `schurMatrixL`, `schurMatrixH`, `arcEval`, `FirstOrderSystem`, `SecondOrderSystem`, `AlgoVariant`, `omegaSet` |
| `Papers/arxiv_2406_00436/LocalKKT.lean` | Proposition 2.1, Remark 2.1, and Proposition 3.1 (implicit-function local central path) |
| `Papers/arxiv_2406_00436/ArcSearch.lean` | Theorem 3.1, Lemmas 3.1–3.3, Remark 3.4, Lemma 4.12, and least-squares `y` warm-start lemmas |
| `Papers/arxiv_2406_00436/BlockInverse.lean` | Lemma 4.6 (Schur-complement block inversion), explicit `(D^k)⁻¹` and repaired `(H^k)⁻¹`, Lemma 4.7, and Lemma 4.8 |
| `Papers/arxiv_2406_00436/IterateBounds.lean` | Assumptions `(B1)` and accumulation-point `(B2)` (Remark 4.1), and Lemmas 4.1–4.5 |
| `Papers/arxiv_2406_00436/StepSizes.lean` | Assumption `(B4)`, Lemmas 4.9–4.11, 4.13, and 4.14 (uniform positive step-size lower bound) |
| `Papers/arxiv_2406_00436/GlobalConvergence.lean` | `AlgoNextState` (explicit Algorithm 3.1–3.3 transitions), Theorem 4.1 (inductive `Ω(ε)` invariance, uniform geometric contraction, and finite termination), and non-degenerate `NLP 2 1 2` joint non-vacuity witness |
| `Papers/arxiv_2406_00436/CounterexamplesAndExamples.lean` | Ten counterexamples for `## Formalization Notes`, Section 5 problem `(LD1)` violating `(B3)`, and Proposition 2.1 non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Item (`2nArc.tex`) | Lean Declaration (`Papers.arxiv_2406_00436.*`) |
|---|---|
| Prop. 2.1 (`yang22`, L380–400) | `kktJacobian_isUnit_of_A1_A5`, `kktJacobian_inv_exists_of_A1_A5` |
| Remark 2.1 (L402–405) | `isIsolatedLocalMinOn_of_A1_A5`, `eventually_unique_kktMap_zero_of_isUnit` |
| Prop. 3.1 (`yiy22`, L443–449) | `exists_local_centralPath_of_isUnit` (see Formalization Notes #9) |
| Thm. 3.1 (`theorem:ellip`/`arcFormula`, L731–743) | `ellipse_arcFormula`, `ellipse_arcFormula_plus` (see Formalization Notes #1) |
| Lemma 3.1 (`eqwz`, L812–816) | `arcEval_w_eq_z` |
| Lemma 3.2 (`decrease`, L831–889) | `merit_arcEval_deriv_eq`, `mul_dualMeasure_sq_le_merit`, `merit_decrease_of_armijo` (see Formalization Notes #2) |
| Remark 3.4 (`newL`, L891–896) | `merit_arcEval_deriv_neg_of_sigma_lt` (see Formalization Notes #2) |
| Lemma 3.3 (`decrease1`, L914–918) | `exists_pos_merit_decrease_of_sigma_zero`, `exists_pos_armijo_of_sigma_lt_one` |
| Warm-start `y^{k+1}` (`ykp1`, L1032–1041) | `merit_le_of_leastSquares_y`, `mem_omegaSet_of_leastSquares_y`, `algoNextState_of_leastSquares_y` (see Formalization Notes #8) |
| Algorithms 3.1–3.3 (`mainAlgo0`, `mainAlgo2`, `mainAlgo1`) | `AlgoVariant`, `FirstOrderSystem`, `SecondOrderSystem`, `ArcStepAccepted`, `AlgoNextState` |
| Remark 4.1 (`assumption0`, L1228–1236) | `AssumptionB2LimitLICQ` (accumulation-point LICQ for `(B2)`) |
| Lemma 4.1 (`kvBound`, L1244–1258) | `merit_le_initial_of_antitone`, `merit_and_kktMap_bounded` |
| Lemma 4.2 (`sBound`, L1262–1274) | `slack_bounded` |
| Lemma 4.3 (`zBound`, L1276–1312) | `multiplier_wz_bounded` (see Formalization Notes #3) |
| Lemma 4.4 (`yBound`, L1314–1342) | `slack_z_bounded_below_and_y_bounded` |
| Lemma 4.5 (`boundAboveBelow`, L1350–1357) | `iterates_bounded_and_bounded_below` |
| Lemma 4.6 (`blockInverse`, L1449–1457) | `isUnit_fromBlocks_of_schur₁₁`, `isUnit_fromBlocks_of_schur₂₂`, `inv_fromBlocks_eq_of_schur₂₂` |
| Lemma 4.7 (`lem:inverseFprime`, L1462–1550) | `isUnit_kktJacobian_of_schur`, `kktJacobian_inv_eq`, `kktJacobian_inv_bounded`, `isUnit_schurMatrixH_of_posDef` (see Formalization Notes #4–5) |
| Lemma 4.8 (`ettzTheorem`, L1554–1569) | `existsUnique_firstOrder`, `existsUnique_secondOrder`, `firstOrder_and_secondOrder_bounded` |
| Lemma 4.9 (`tildeAlpha`, L1576–1617) | `tildeAlphaBound`, `tildeAlpha_positivity_of_bounds`, `exists_uniform_tildeAlpha` (see Formalization Notes #6) |
| Lemma 4.10 (`barAlpha`, L1620–1634) | `exists_uniform_barAlpha` (see Formalization Notes #10) |
| Lemma 4.11 (`checkAlpha`, L1638–1687) | `armijo_of_le_armijoStepBound`, `fixedDelta2_decrease_on_interval` (see Formalization Notes #7) |
| Lemma 4.12 (`compWise`, L1693–1741) | `arcEval_z_mul_s` |
| Lemma 4.13 (`AlphaH`, L1743–1816) | `hatMeasure`, `exists_uniform_hatAlpha` |
| Lemma 4.14 (`alphaKS`, L1822–1835) | `exists_uniform_stepSize` |
| Thm. 4.1 (`global`, L1839–1856) | `global_convergence_of_stepSize_lower_bound`, `global_convergence_algorithms` |
| Section 5 Problem `(LD1)` & Remark 4.2 (L1441–1444, L1927–1941) | `ld1Program`, `ld1_schurMatrixL_eq`, `ld1_violates_B3` |
| Non-vacuity witnesses | `prop2_1_nonvacuous`, `theorem4_1_nonvacuous` |

## Formalization Notes

Every item below notes a literal statement or intermediate formula in the compiled source `2nArc.tex` (`arXiv:2406.00436v2`) that does not hold as printed under the paper's standing hypotheses. Each item is accompanied by a machine-checked counterexample under standard Lean axioms in `Papers/arxiv_2406_00436/CounterexamplesAndExamples.lean` and a sharp repaired theorem supporting all downstream results through Theorem 4.1.

1. **Theorem 3.1 (`theorem:ellip`, `arcFormula`, `2nArc.tex:731-743`, eq. `vAlpha`, `arXiv:2406.00436v2`) — Sign of the first derivative at `α = 0`.**
   - *Source statement*: The theorem assumes the ellipse passes through `v^k` at `α = 0` with first derivative `v̇` and second derivative `v̈` at `α = 0`, and concludes `v(α) = v^k - v̇ sin(α) + v̈ (1 - cos(α))`. Differentiating the formula at `α = 0` gives `v'(0) = -v̇`, not `+v̇` (this arises from changing the parameter direction from `t = 1 → 0` along the central path to `α = 0 → π/2`).
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_theorem3_1_sign`.
   - *Repair*: `Papers.arxiv_2406_00436.ellipse_arcFormula` states the exact formula `v^k - v̇ sin(α) + v̈ (1 - cos(α))` under initial derivatives `(-v̇, v̈)` at `α = 0`, and `Papers.arxiv_2406_00436.ellipse_arcFormula_plus` states the `+v̇ sin(α)` formula under `(+v̇, v̈)`.

2. **Lemma 3.2 proof (eq. `tmp0`, `2nArc.tex:863-869`, `arXiv:2406.00436v2`); Remark 3.4 (`newL`, `2nArc.tex:891-896`, also cited in Algorithms 3.1–3.3 Line 6 at `2nArc.tex:1063, 1097, 1153`) — Factor of `p` vs. `1/p` in `φ'(v(α))|_{α=0}`.**
   - *Source statements*: Since `μ = (zᵀ s) / p`, we have `zᵀ s = p μ` and therefore `k(v)ᵀ (σ μ ē) = σ μ (zᵀ s) = σ p μ²`, giving `φ'(v(α))|_{α=0} = -2 φ(v) + 2 σ p μ²`.
     - In the proof of Lemma 3.2 (eq. `tmp0`, `2nArc.tex:863-869`), the source instead prints `σ μ² / p`, yielding `-2 φ(v) + 2 σ μ² / p`.
     - In Remark 3.4 (`newL`, `2nArc.tex:891-896`), this carries over to the descent condition `σ < φ(v) p / μ²` (instead of the sharp condition `σ < φ(v) / (p μ²)`), which is also cited in Algorithms 3.1–3.3 Line 6 (`2nArc.tex:1063, 1097, 1153`).
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma3_2_tmp0_and_remark3_4` (`C³` program with `p = 2`: for `σ₁ = 1/2 ∈ [0, 1)`, the true derivative is `-2` while eq. `tmp0` evaluates to `-7/2 ≠ -2`; for `σ₂ = 2`, the true derivative is `+4 > 0` while eq. `tmp0` evaluates to `-2` and the Remark 3.4 inequality `σ₂ < 2 φ(v) / μ²` holds).
   - *Repair*: The statement of Lemma 3.2 (`decrease`, eq. `conC1`, `2nArc.tex:831-843`) remains valid because `p μ² = (zᵀ s)² / p ≤ ‖Z s‖₂² ≤ φ(v)` by Cauchy–Schwarz (`Papers.arxiv_2406_00436.merit_arcEval_deriv_eq`, `mul_dualMeasure_sq_le_merit`, `merit_decrease_of_armijo`). Remark 3.4 (`newL`) is repaired with the sharp threshold `σ < φ(v) / (p μ²)` in `Papers.arxiv_2406_00436.merit_arcEval_deriv_neg_of_sigma_lt`.

3. **Lemma 4.3 (`zBound`, `2nArc.tex:1276-1312`, `arXiv:2406.00436v2`) under literal pointwise Assumption `(B2)` (`2nArc.tex:1217-1224`) — Accumulation-point active set required for LICQ.**
   - *Source statement*: Assumption `(B2)` defines the active index set pointwise as `I_s^k = {i : s_i^k = 0}`. Along any strictly positive interior sequence (`s^k > 0`), `I_s^k` is identically empty, so pointwise `(B2)` imposes no condition on `∇g_i(x^k)` even as `s_i^k → 0`. However, the proof of Lemma 4.3 applies LICQ to the limiting active indices `I_s = {i : s_i^k → 0}`.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_3_literal_B2` exhibits a `C³` 1D program with `m = 0`, `p = 1`, bounded `{x^k}`, strictly positive iterates with `w^k = z^k`, `s^k > 0`, and strictly decreasing merit `φ(v^k)` for which `z^k → +∞`.
   - *Repair*: `Papers.arxiv_2406_00436.AssumptionB2LimitLICQ` formalizes LICQ at accumulation points `(x̄, s̄)` of `{(x^k, s^k)}` together with uniform lower boundedness of `(∇h(x^k))ᵀ ∇h(x^k)`, under which Lemmas 4.3–4.5 hold (`multiplier_wz_bounded`, `slack_z_bounded_below_and_y_bounded`, `iterates_bounded_and_bounded_below`).

4. **Lemma 4.7 (`lem:inverseFprime`, `2nArc.tex:1462-1550`, lines `1513-1515`, `arXiv:2406.00436v2`) — Indefinite invertible `L̄` can produce singular `H̄` and singular `k'(v)`.**
   - *Source statement*: The proof claims that invertibility of `L̄ = ∇_x² L(v^k) + ∇g(x^k) (S^k)⁻¹ Z^k (∇g(x^k))ᵀ` (from `(B3)`) and full column rank of `∇h(x^k)` (from `(B2)`) imply invertibility of `H̄ = (∇h(x^k))ᵀ L̄⁻¹ ∇h(x^k)` and hence of `k'(v^k)`. When `L̄` is invertible but indefinite, `∇h(x^k)` can span an `L̄⁻¹`-isotropic subspace, making `H̄ = 0` and `k'(v^k)` singular.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_7_indefinite_Lbar` constructs a `C³` quadratic program (`NLP 2 1 1`) with `L̄ = diag(1, -1)` (invertible), `(∇h)ᵀ ∇h = [2]` (full column rank), `H̄ = [0]`, and singular `k'(v)`.
   - *Repair*: `Papers.arxiv_2406_00436.isUnit_schurMatrixH_of_posDef` and `schurMatrixH_inv_entry_bound_of_uniformPosDef` show that `H̄` is invertible (with uniformly bounded inverse) whenever `L̄` is (uniformly) positive definite, and `isUnit_kktJacobian_of_schur` / `kktJacobian_inv_bounded` establish invertibility and uniform inverse bounds for `k'(v^k)` under explicit invertibility and inverse bounds on `L̄` and `H̄`.

5. **Lemma 4.7 proof formula for `(H^k)⁻¹` (`2nArc.tex:1537-1543`, `arXiv:2406.00436v2`) — Sign errors in the `(1, 1)` and `(2, 1)` blocks.**
   - *Source statement*: For the saddle-point matrix `H^k = [[L̄, -∇h], [(∇h)ᵀ, 0]]` with `H̄ = (∇h)ᵀ L̄⁻¹ ∇h`, the printed inverse places `+` in both the `(1, 1)` block (`L̄⁻¹ + L̄⁻¹ ∇h H̄⁻¹ (∇h)ᵀ L̄⁻¹`) and the `(2, 1)` block (`+H̄⁻¹ (∇h)ᵀ L̄⁻¹`). Multiplying `H^k` by this printed matrix yields `2 (∇h)ᵀ L̄⁻¹` instead of `0` in the `(2, 1)` block (and `I + 2 ∇h H̄⁻¹ (∇h)ᵀ L̄⁻¹` in the `(1, 1)` block).
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_7_Hinv_signs` (`C³` `NLP 2 1 1`, `n = 2 > m = 1`) proves `schurBlockH P v * paperHInv P v ≠ 1` while the repaired inverse satisfies `schurBlockH P v * schurBlockHInv P v = 1`.
   - *Repair*: `Papers.arxiv_2406_00436.schurBlockHInv` uses `-` in both the `(1, 1)` and `(2, 1)` blocks (`schurBlockH_mul_inv`, `schurBlockH_inv_eq`).

6. **Lemma 4.9 (`tildeAlpha`, `2nArc.tex:1576-1617`, lines `1585` and `1612`, `arXiv:2406.00436v2`) — Sign error in the lower bound on `α̃_k`.**
   - *Source statement*: Solving `(1 - δ₁) ζ₀ - ζ₁ α - ζ₂ α² ≥ 0` for `α ≥ 0` gives the positive root `(-ζ₁ + √(ζ₁² + 4(1 - δ₁)ζ₀ζ₂)) / (2ζ₂)`. The lemma statement and proof print `+ζ₁` instead of `-ζ₁` in the numerator, which can exceed `π/2` and fails to preserve `w(α) ≥ δ₁ w^k`.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_9_tildeAlpha_sign` exhibits parameters with `δ₁ = 1/2`, `ζ₀ = 1`, `ζ₁ = 2`, `ζ₂ = 1` where the printed bound exceeds `π/2` and positivity fails already at `α = 1/2`.
   - *Repair*: `Papers.arxiv_2406_00436.tildeAlphaBound` defines `min (π/2) ((-ζ₁ + √(ζ₁² + 4(1 - δ₁)ζ₀ζ₂)) / (2ζ₂))`, proved positive and sufficient in `tildeAlpha_positivity_of_bounds` and `exists_uniform_tildeAlpha`.

7. **Eq. (`alphaCheck`, `2nArc.tex:975-978`, `arXiv:2406.00436v2`) and Lemma 4.11 (`checkAlpha`, `2nArc.tex:1638-1687`) — Emptiness of the fixed-`δ₂` step-size interval on `(0, ᾱ_k]`.**
   - *Source statement*: Eq. (`alphaCheck`) searches for `α ∈ (0, ᾱ_k]` satisfying the fixed absolute decrease `φ(v^k(α)) < φ(v^k) - δ₂`, and Lemma 4.11 claims `α̌_k ≥ 2ε(1 - σ)/L` whenever `0 < δ₂ ≤ 2ε²(1 - σ)²/L`. When `ᾱ_k` is smaller than the left root `(-φ'(0) - √(φ'(0)² - 2Lδ₂))/L`, no `α ∈ (0, ᾱ_k]` achieves decrease `δ₂`, even though `δ₂ ≤ 2ε²(1 - σ)²/L` holds.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_11_fixed_delta2` gives `φ(α) = 1 - 2α + α²`, `ε = 1`, `σ = 0`, `L = 2`, `δ₂ = 3/4 ≤ 1`, and `ᾱ = 1/4`, where `φ(α) < φ(0) - δ₂` fails for every `α ∈ (0, ᾱ]`.
   - *Repair*: `Papers.arxiv_2406_00436.armijo_of_le_armijoStepBound` establishes the uniform step-size lower bound `armijoStepBound ε ρ σ_max L = min (π/2) (4 ε (1 - ρ) (1 - σ_max) / L)` for the paper's Armijo sufficient-decrease condition (`cond1`, `2nArc.tex:835`) on `(0, α*]`, which integrates cleanly with `ᾱ_k` and drives Theorem 4.1; in addition, `fixedDelta2_decrease_on_interval` proves the exact validity interval for the fixed-`δ₂` criterion when `δ₂` is strictly below the unconstrained quadratic bound.

8. **Section 3 warm-start slack reset (`2nArc.tex:1029-1032`, `arXiv:2406.00436v2`; Algorithms 3.2 and 3.3 Step 15, `2nArc.tex:1111, 1168`) — Setting `s^{k+1} = g(x^{k+1})` can increase the merit function `φ`.**
   - *Source statement*: The discussion before Algorithm 3.1 asserts that resetting `s^{k+1} = g(x^{k+1}) > 0` reduces `φ(v^{k+1})` because it zeroes the third block `g(x^{k+1}) - s^{k+1}` of `k(v^{k+1})`. However, increasing `s^{k+1}` simultaneously increases the complementarity block `Z^{k+1} s^{k+1}`, which can strictly increase `φ(v^{k+1}) = ‖k(v^{k+1})‖₂²`.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_warmstart_slack_merit_increase` exhibits a `C³` linear-inequality program where resetting `s := g(x)` preserves strict positivity yet increases `φ` from `201` to `500`.
   - *Repair*: In contrast, the least-squares `y^{k+1}` warm start (`ykp1`, `2nArc.tex:1032-1041`) does monotonically decrease `φ` and preserve membership in `Ω(ε)` (`merit_le_of_leastSquares_y`, `mem_omegaSet_of_leastSquares_y`, `algoNextState_of_leastSquares_y`). In `AlgoNextState` and Theorem 4.1 (`global_convergence_algorithms`), Algorithm 3.1 uses the verbatim arc step `v^{k+1} = v^k(α_k)`, while Algorithms 3.2 and 3.3 use a safeguarded warm-start preserving `w = z`, strict positivity, `φ(v^{k+1}) ≤ φ(v^k(α_k))`, and the `Ω(ε)` complementarity bound, from which `v^k ∈ Ω(ε)` and `w^k = z^k` are proved by induction from `v^0 = v₀`.

9. **Proposition 3.1 (`yiy22`, `2nArc.tex:443-449`, `arXiv:2406.00436v2`) — Global vs. local uniqueness of the homotopy curve (`KKTcurve`) on `(0, 1]`.**
   - *Source statement*: Invoking the inverse function theorem under `(B1)`–`(B4)` and `v^k ∈ Ω(ε)`, Proposition 3.1 states that the solution `v(t)` of (`KKTcurve`) (`k(v(t)) = t · k(v^k)`, `(w(t), s(t), z(t)) ≥ 0`) is unique for every `t ∈ (0, 1]`. Because the inverse function theorem guarantees only local invertibility, a smooth non-convex objective with multiple stationary points in `Ω(ε)` can admit distinct strictly positive branches for every `t ∈ (0, 1]`.
   - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_prop3_1_global_uniqueness` constructs the `C³` program `min (x₀² - 4)²` subject to `1 ≥ 0` with `v₀ = (2, 1, 1, 1)` and `ε = 1/2`, proving `v₀ ∈ Ω(ε)`, uniform boundedness of `x` on `Ω(ε)` (`(B1)`), `s₀ ≥ 1/32` on `Ω(ε)` with `m = 0` (so both pointwise `(B2)` and `AssumptionB2LimitLICQ` hold for every sequence in `Ω(ε)`), uniform invertibility of `L̄(v)` on `Ω(ε)` with `|(L̄(v))⁻¹ 0 0| ≤ 1/15` (`(B3)`), and one-sided Lipschitz merit derivatives along elliptic arcs (`(B4)`), while `v₁(t) = (2, t, 1, t)` and `v₂(t) = (-2, t, 1, t)` are distinct strictly positive solutions of `k(v(t)) = t · k(v₀)` for every `t ∈ (0, 1]` (with both `v₀, v₂(1) ∈ Ω(ε)`).
   - *Repair*: `Papers.arxiv_2406_00436.exists_local_centralPath_of_isUnit` proves the sharp local inverse-function-theorem statement: at any strictly positive `C²` point `v₀` with nonsingular `k'(v₀)`, there exist `δ > 0`, an open neighborhood `U` of `v₀`, and a continuous strictly positive curve `γ` through `γ(1) = v₀` giving the unique solution in `U` to `k(v) = t · k(v₀)` for `t ∈ (1 - δ, 1 + δ)` with tangent `γ'(1) = k'(v₀)⁻¹ k(v₀)`.

10. **Lemma 4.10 (`barAlpha`, `2nArc.tex:1620-1634`, line `1627`, `arXiv:2406.00436v2`) — `g(x^k) ≥ s^k` and uniform `ᾱ_k > 0` do not follow from `{v^k} ⊂ Ω(ε)` and `(B1)`–`(B3)` alone.**
    - *Source statement*: The proof of Lemma 4.10 argues that because `{s^k}` is bounded below and away from zero by Lemma 4.5, "it follows that `g(x^k) ≥ s^k` is bounded below and away from zero," yielding a uniform positive lower bound on `ᾱ_k` such that `g(x^k(α)) > 0` on `(0, ᾱ_k]`. However, membership in `Ω(ε)` only bounds `‖g(x^k) - s^k‖₂` and does not imply `g(x^k) ≥ s^k` (in particular, Algorithm 3.1 only requires `g(x^k) > 0`).
    - *Counterexample*: `Papers.arxiv_2406_00436.counterexample_lemma4_10_barAlpha_without_s_le_g` constructs a `C³` `NLP 2 1 1` (`n = 2 > m = 1`) with `{v^k} ⊂ Ω(ε)`, `(B1)`, `AssumptionB2LimitLICQ`, invertible `L̄(v^k)` and `H̄(v^k)`, `w^k = z^k`, `0 < g(x^k) = 1/(k + 2) < 1 = s^k`, and exact first- and second-order directions for all three algorithm variants, for which no uniform `α_bar > 0` keeps `g(x^k(α)) > 0` for all `k` and `α ∈ (0, α_bar]`.
    - *Repair*: `Papers.arxiv_2406_00436.exists_uniform_barAlpha` and `global_convergence_algorithms` explicitly retain the feasibility-margin hypothesis `∀ i, (v k).s i ≤ P.ineqCon i (v k).x` asserted in the Lemma 4.10 proof, under which `{ᾱ_k}` is uniformly bounded below and away from zero.

## Source & Attribution

- **Title**: *A computationally efficient arc-search interior-point algorithm for nonlinear constrained optimization*
- **Author(s)**: Yaguang Yang
- **Copyright**: Copyright © 2024 Yaguang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00436 (`arXiv:2406.00436v2`); Computational Optimization and Applications, 90(3), 969-995, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
