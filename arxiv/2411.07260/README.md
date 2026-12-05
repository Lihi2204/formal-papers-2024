# Formalization of *Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260v1`)

Lean 4 formalization analyzing the eight generalized Hardy and Hardy–Poincaré inequalities claimed in Shouvik Datta Choudhury, *Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260v1`), built on canonical Riemannian-manifold, Laplacian, volume-density, and divergence-theorem carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All eight claimed theorems in `main.tex` do not hold as stated (and the hypotheses of the seventh theorem are jointly inconsistent on any nonempty smooth complete Riemannian manifold). This formalization encodes the exact canonical statements and distributional predicates, exhibits joint non-vacuity witnesses for the standing hypotheses where consistent, and proves formal refutations of every theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom (`megatheorem`) dependencies and no affirmative proofs of the refuted claims.

## Formalization Notes

This document records the formal analysis of the eight claimed theorems in Shouvik Datta Choudhury, *Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260v1`, `main.tex`). All eight claimed inequalities do not hold as stated (and the hypotheses of the seventh theorem are jointly inconsistent on any nonempty smooth complete Riemannian manifold). Each discrepancy below is accompanied by a formal refutation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2411_07260`.

### Summary of Refuted Claims

### 1. First Theorem (`main.tex:86-94`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem1Stmt`
- **Standing-hypothesis consistency**: `Papers.arxiv_2411_07260.theorems1To3_nonvacuity`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem1_disproof` (`¬ Theorem1Stmt`)
- **Mathematical note**: On `EuclideanSpace ℝ (Fin 3)` with `ρ(x) = c ‖x‖` (`c > 0`), we have `|∇ρ| = c` a.e. and `Δρ = 2c / ‖x‖ = (2c²) / ρ` in the sense of distributions, so `HasDistributionalLaplaceLowerBound` holds with `C = 2c² > 1` for `c ≥ 2`. Taking `a(x) = 1`, `α = 0`, `p = 2`, and a fixed smooth bump function `testBump` supported away from the origin makes the claimed left-hand side scale as `((2c² + 1) / 2 · c)² ~ c⁶`, whereas the right-hand side `∫ a ρ² |∇ρ · ∇φ|²` scales only as `c⁴`, failing for sufficiently large `c`. In the source argument (`main.tex:99, 135, 158–170`), `div(ρ ∇ρ) ≥ c² + C` does not rescale consistently with `|∇ρ| ≥ c`, and the step replacing `(C + c² + α c²) / (p c)` by `(C + α + 1) c / p` does not preserve homogeneity under `ρ ↦ c ρ`.

### 2. Second Theorem (`main.tex:172-177`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem2Stmt`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem2_disproof` (`¬ Theorem2Stmt`)
- **Mathematical note**: Specializing the first theorem to constant `a₀ = 1` on the same `ℝ³` family `ρ(x) = c ‖x‖`, `C = 2c²`, `α = 0`, `p = 2`, and `testBump` reproduces the same `c⁶` versus `c⁴` contradiction for large `c`.

### 3. Third Theorem (`main.tex:186-191`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem3Stmt`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem3_disproof` (`¬ Theorem3Stmt`)
- **Mathematical note**: Taking `β = 1` (`a(x) = ρ(x)`), `α = 0`, `p = 2`, `ρ(x) = c ‖x‖`, `C = 2c²`, and `testBump` on `ℝ³` makes the nonnegative left-hand side grow at least as `c⁷` while the right-hand side grows at most as `c⁵`, failing for sufficiently large `c`. (The source text also has typographical cross-references `in !` at `main.tex:187` and `Theorem 2.7` at `main.tex:193`.)

### 4. Fourth Theorem (`main.tex:195-206`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem4Stmt`
- **Standing-hypothesis consistency**: `Papers.arxiv_2411_07260.theorems4To6_nonvacuity`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem4_disproof` (`¬ Theorem4Stmt`)
- **Mathematical note**: On the convex open half-space `H₊ = {x ∈ ℝ³ : x₀ > 0}` with restricted Euclidean metric (smooth, connected, noncompact, boundaryless), `ρ(x) = c ‖x‖` is smooth and strictly positive with `|∇ρ| = c` everywhere and `div(ρ ∇ρ) = div(c² x) = 3c²`, satisfying `HasDistributionalDivPLaplaceLowerBound` with `C = 3c²`, `γ = 1`, `δ = 0`, `p = 2`, and `a = 1`. For a fixed bump `φ₀` supported in `H₊` and `α = 0`, the claimed left-hand side scales as `c⁶` while the right-hand side scales as `c⁴`, failing for large `c`. Additionally, the source proof (`main.tex:237–303`) equates `|φ|^{p-1} φ` with `|φ|^p` (`main.tex:237`), drops weight factors between lines `286` and `303`, and yields `a(x)^{p'}` on the left-hand side of `main.tex:303` instead of `a(x)`.

### 5. Fifth Theorem (`main.tex:306-311`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem5Stmt`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem5_disproof` (`¬ Theorem5Stmt`)
- **Mathematical note**: On the same `H₊ ⊂ ℝ³` family with constant `a₀ = 1`, `γ = 1`, `δ = 0`, `p = 2`, `α = 0`, and `C = 3c²`, the same `c⁶` versus `c⁴` scaling discrepancy refutes the inequality for large `c`.

### 6. Sixth Theorem (`main.tex:315-320`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem6Stmt`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem6_disproof` (`¬ Theorem6Stmt`)
- **Mathematical note**: Taking `β = 1` (`a(x) = ρ(x)`), `γ = 0`, `δ = 0`, `p = 2`, `α = 0`, and `C = 3c²` on `H₊ ⊂ ℝ³` gives a nonnegative left-hand side scaling as `c⁷` against a right-hand side scaling as `c³`, failing for large `c`.

### 7. Seventh Theorem (`main.tex:324-336`, `arXiv:2411.07260v1`)
- **Claimed hypotheses and incomplete variant**: `Papers.arxiv_2411_07260.Theorem7Hypotheses`, `Papers.arxiv_2411_07260.Theorem7IncompleteStmt`
- **Counterexample and formalization**:
  - `Papers.arxiv_2411_07260.not_exists_smooth_pos_mgradient_ge`
  - `Papers.arxiv_2411_07260.theorem7_hypotheses_inconsistent` (`¬ Theorem7Hypotheses`)
  - `Papers.arxiv_2411_07260.theorem7_incomplete_counterexample` (`¬ Theorem7IncompleteStmt`)
- **Mathematical note**:
  1. **Joint inconsistency on complete manifolds**: By Ekeland's variational principle and local descent along a `C¹` curve tangent to `-∇ρ`, no nonempty smooth complete boundaryless Riemannian manifold supports a positive `C¹` function `ρ > 0` with `‖∇ρ‖ ≥ c > 0` almost everywhere (`not_exists_smooth_pos_mgradient_ge`). Because the seventh theorem assumes both completeness (`main.tex:325`) and `ρ > 0` with `|∇ρ| ≥ c > 0` a.e., its hypotheses are jointly unsatisfiable (`¬ Theorem7Hypotheses`).
  2. **Failure without completeness**: Even when completeness is omitted (`Theorem7IncompleteStmt`), all remaining hypotheses are jointly satisfiable on the convex open half-plane `U = {x ∈ ℝ² : x₀ > 0}` by `ρ(x) = x₀ + log(1 + x₀)`, `a = 1`, `b(x) = 2 / (1 + x₀)²`, `c = 1`, `δ = 0`, and `p = 3` (since `-div(|∇ρ| ∇ρ) = 2 (1 + (1 + x₀)⁻¹) / (1 + x₀)² ≥ 2 / (1 + x₀)²`). Testing with dilated bumps `φ_L(x) = B₀(L⁻¹ • x)` as `L → ∞` drives the right-hand side `∫ |∇φ_L|³ = L⁻¹ J₀ → 0` while the left-hand side stays bounded below by a positive constant `c₀ > 0` independent of `L`, giving a counterexample to the existence of a uniform constant `C₁ > 0` independent of `φ`. In the source proof (`main.tex:383`), the chosen expression for `C₁` explicitly depends on the test function `φ`.

### 8. Eighth Theorem (`main.tex:390-415`, `arXiv:2411.07260v1`)
- **Claimed statement**: `Papers.arxiv_2411_07260.Theorem8Stmt`
- **Standing-hypothesis consistency**: `Papers.arxiv_2411_07260.theorem8_nonvacuity`
- **Counterexample and formalization**: `Papers.arxiv_2411_07260.theorem8_disproof` (`¬ Theorem8Stmt`)
- **Mathematical note**: On `EuclideanSpace ℝ (Fin 2)` with `ρ(x) = exp(x₀)` and `a(x) = 1`, we have `|∇ρ| = ρ` and `Δρ = ρ` everywhere, satisfying every hypothesis with `c₁ = m₁ = c₂ = m₂ = 1`. Taking `p = 2`, `α = 0`, and translated compactly supported bumps `φ_L(x) = B₀(x - L • e₀)` keeps the right-hand side `∫ |∇φ_L|² = J₀` constant in `L`, whereas the left-hand side equals `(1/4) exp(-4 L) I₀` (`I₀ > 0`) and grows without bound as `L → -∞`.

## Source & Attribution

- **Title**: *Some generalized inequalities in Riemannian Geometry*
- **Author(s)**: Shouvik Datta Choudhury
- **Copyright**: Copyright © 2024 Shouvik Datta Choudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07260 (`arXiv:2411.07260v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Every compiled theorem in `main.tex` is formally refuted under standard Lean axioms; detailed mathematical explanations appear in [Formalization Notes](#formalization-notes).

- **Theorem 1** (`main.tex:86-94`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem1_disproof` (`¬ Theorem1Stmt`), with standing-hypothesis consistency witnessed by `Papers.arxiv_2411_07260.theorems1To3_nonvacuity` (`## Formalization Notes`).
- **Theorem 2** (`main.tex:172-177`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem2_disproof` (`¬ Theorem2Stmt`) (`## Formalization Notes`).
- **Theorem 3** (`main.tex:186-191`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem3_disproof` (`¬ Theorem3Stmt`) (`## Formalization Notes`).
- **Theorem 4** (`main.tex:195-206`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem4_disproof` (`¬ Theorem4Stmt`), with standing-hypothesis consistency witnessed by `Papers.arxiv_2411_07260.theorems4To6_nonvacuity` (`## Formalization Notes`).
- **Theorem 5** (`main.tex:306-311`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem5_disproof` (`¬ Theorem5Stmt`) (`## Formalization Notes`).
- **Theorem 6** (`main.tex:315-320`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem6_disproof` (`¬ Theorem6Stmt`) (`## Formalization Notes`).
- **Theorem 7** (`main.tex:324-336`, `arXiv:2411.07260v1`): standing hypotheses on nonempty complete Riemannian manifolds proved mutually inconsistent by `Papers.arxiv_2411_07260.theorem7_hypotheses_inconsistent` (`¬ Theorem7Hypotheses`) via `Papers.arxiv_2411_07260.not_exists_smooth_pos_mgradient_ge`; dropping completeness (`Theorem7IncompleteStmt`) is likewise refuted by `Papers.arxiv_2411_07260.theorem7_incomplete_counterexample` (`¬ Theorem7IncompleteStmt`) (`## Formalization Notes`).
- **Theorem 8** (`main.tex:390-415`, `arXiv:2411.07260v1`): refuted by `Papers.arxiv_2411_07260.theorem8_disproof` (`¬ Theorem8Stmt`), with standing-hypothesis consistency witnessed by `Papers.arxiv_2411_07260.theorem8_nonvacuity` (`## Formalization Notes`).

All eight compiled theorems in `main.tex` (`Theorem 1`–`Theorem 8`) are directly formalized and refuted above under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero omitted results.

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_07260.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2411_07260/Defs.lean` | Distributional inequality predicates, pointwise-to-distributional bridges, and faithful statements `Theorem1Stmt`–`Theorem8Stmt`, `Theorem7Hypotheses`, `Theorem7IncompleteStmt` |
| `Papers/arxiv_2411_07260/Theorems1To3.lean` | Distributional Laplacian witness `ρ(x) = c ‖x‖` on `ℝ³`, `theorems1To3_nonvacuity`, and refutations `theorem1_disproof`–`theorem3_disproof` |
| `Papers/arxiv_2411_07260/Theorems4To6.lean` | Convex open half-space `H₊ ⊂ ℝ³` witness, `theorems4To6_nonvacuity`, and refutations `theorem4_disproof`–`theorem6_disproof` |
| `Papers/arxiv_2411_07260/Theorem7.lean` | Ekeland non-existence (`not_exists_smooth_pos_mgradient_ge`, `theorem7_hypotheses_inconsistent`) and open half-plane counterexample (`theorem7_incomplete_counterexample`) |
| `Papers/arxiv_2411_07260/Theorem8.lean` | Exponential weight `ρ(x) = exp (x 0)` on `ℝ²`, `theorem8_nonvacuity`, and `theorem8_disproof` |
| `## Formalization Notes` | Mathematical notes on the eight refuted statements |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2411_07260'
```
