module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier López-Pedrares, Marcos
   Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri, "Minimum nonlinearity for
   pattern-forming Turing instability in a mathematical autocatalytic model", arXiv:2412.13783
   (v2), https://arxiv.org/abs/2412.13783. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13783.Defs
public import Papers.arxiv_2412_13783.SubcubicImpossibility

/-!
# Source Discrepancy Counterexamples for `arXiv:2412.13783v2`

Mechanically verified counterexamples on genuine carriers for the four formula and sign
discrepancies in `main.tex` (`arXiv:2412.13783v2`), documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2412.13783».erratum_cond3_offdiag_counterexample`: counterexample to omitting
  `- f_v g_u` in Condition 3 (`main.tex:113`), where `turingCond1`, `turingCond2`, and
  `dispersionDetDiag A Du Dv (m ^ 2) < 0` hold while `0 < dispersionDetFull A Du Dv (m ^ 2)`.
- `Papers.«arxiv-2412.13783».erratum_eq5_eq8_jacobian_counterexample`: counterexample showing
  that the printed matrices in `main.tex:283` (eq. `(8)`) and `main.tex:387` (eq. `(11)`)
  differ from the true partial derivatives of `f(u, v) = -λ u^α + F(1 - u)` and the `β = 1`
  system `f(u, v) = -λ u v + F(1 - u)`.
- `Papers.«arxiv-2412.13783».erratum_eq6_vertexY_counterexample`: counterexample to strict
  positivity `V_y > 0` in `main.tex:306` (eq. `(9)`), showing `V_y = 0` when `D_v f_u = D_u g_v`
  (and `V_y < 0` in general), while `dispersionDetFull` remains positive for all `m : ℝ`.
- `Papers.«arxiv-2412.13783».erratum_betaOne_nontrivial_vertexY_counterexample`: counterexample to
  the sign of `det(A)` in `main.tex:404`, showing that for `β = 1` at the nontrivial steady
  state with `λ > F + k`, the parabola minimum `V_y` can be either positive or negative
  depending on `D_u / D_v`, while the vertex abscissa `V_x < 0` prevents Condition 3 on `m² ≥ 0`.
-/

open scoped Matrix

namespace Papers.arxiv_2412_13783

@[expose] public section

/-- **Erratum 1 (`main.tex:113`, Section 2.1)**: omitting `- f_v g_u` in Condition 3 yields a
strictly negative diagonal product `(f_u - m² D_u)(g_v - m² D_v) = -27 / 8 < 0` even when
`tr(A) < 0`, `det(A) > 0`, and the true dispersion determinant
`det(A - m² diag(D_u, D_v)) = 5 / 8 > 0` is strictly positive. -/
theorem erratum_cond3_offdiag_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv m : ℝ),
      0 < Du ∧ 0 < Dv ∧ turingCond1 A ∧ turingCond2 A ∧
      dispersionDetDiag A Du Dv (m ^ 2) < 0 ∧
      0 < dispersionDetFull A Du Dv (m ^ 2) := by
  refine ⟨jacobianMatrix2 1 1 (-4) (-2), 1, 10, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [turingCond1_iff]
  · simp [turingCond2_iff]; norm_num
  · simp [dispersionDetDiag_apply]; norm_num
  · simp [dispersionDetFull_apply]; norm_num

/-- **Erratum 2 (`main.tex:283` eq. `(8)` and `main.tex:387` eq. `(11)`)**:
(a) In eq. `(8)` (`β = 0`), the printed `(0, 0)` entry `-2 λ α u₀^(α - 1) - F` carries an
extra factor of `2` relative to the true partial derivative `-λ α u₀^(α - 1) - F`.
(b) In eq. `(11)` (`β = 1`), the printed matrix repeats eq. `(8)` and differs at `(1, 0)` from
the true `β = 1` Jacobian `autocatalyticJacobian lam F k 1 u₀ v₀`. -/
theorem erratum_eq5_eq8_jacobian_counterexample :
    (-2 * (1 : ℝ) * 1 * (1 / 2 : ℝ) ^ ((1 : ℝ) - 1) - 1 ≠
      betaZeroJacobian 1 1 1 1 (1 / 2) 0 0) ∧
    (2 * (1 : ℝ) * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) ≠
      autocatalyticJacobian 1 1 1 1 1 0 1 0) := by
  constructor <;>
    (simp only [betaZeroJacobian_zero_zero, autocatalyticJacobian_one_zero]; norm_num)

/-- **Erratum 3 (`main.tex:306`, Section 3.1 eq. `(9)`)**: at the vertex
`V_x = (D_v f_u + D_u g_v) / (2 D_u D_v) < 0`, the parabola value
`V_y = -(D_v f_u - D_u g_v)² / (4 D_u D_v)` equals `0` (not `> 0`) whenever `D_v f_u = D_u g_v`,
such as `λ = 1, F = 1, k = 1, α = 1, u₀ = 1/2, D_u = 1, D_v = 1`. -/
theorem erratum_eq6_vertexY_counterexample :
    ∃ (lam F k α u₀ Du Dv : ℝ),
      0 < lam ∧ 0 < F ∧ 0 < k ∧ 0 < α ∧ 0 < u₀ ∧ 0 < Du ∧ 0 < Dv ∧
      let J := betaZeroJacobian lam F k α u₀
      betaZeroVertexX (J 0 0) (J 1 1) Du Dv < 0 ∧
      betaZeroVertexY (J 0 0) (J 1 1) Du Dv = 0 := by
  refine ⟨1, 1, 1, 1, 1 / 2, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  simp only [betaZeroJacobian_zero_zero, betaZeroJacobian_one_one, sub_self,
    betaZeroVertexX_def, betaZeroVertexY_def, dispersionDetDiag_apply]
  norm_num

/-- **Erratum 4 (`main.tex:404`, Section 3.2(ii))**: at the nontrivial steady state for `β = 1`
with `λ = 3 > F + k = 2` (`F = 1, k = 1`), the true vertex ordinate
`V_y = det(A) - (D_v f_u + D_u g_v)² / (4 D_u D_v)` changes sign with `D_u` (`V_y = 1591/1600 > 0`
at `D_u = 100, D_v = 1`, whereas `V_y = -37/8 < 0` at `D_u = 1/10, D_v = 1`), showing that
`V_y` is not identically `-F(λ - F - k) - ... < 0`; Condition 3 fails for all `m : ℝ` because
`V_x = -(F λ) / (2 D_u (F + k)) < 0`. -/
theorem erratum_betaOne_nontrivial_vertexY_counterexample :
    let lam : ℝ := 3; let F : ℝ := 1; let k : ℝ := 1
    let u₀ : ℝ := (F + k) / lam
    let v₀ : ℝ := (F / lam) * ((lam - F - k) / (F + k))
    let A := autocatalyticJacobian lam F k 1 u₀ v₀
    let vertexY := fun Du Dv : ℝ ↦
      dispersionDetFull A Du Dv ((Dv * A 0 0 + Du * A 1 1) / (2 * Du * Dv))
    0 < vertexY 100 1 ∧ vertexY (1 / 10) 1 < 0 := by
  dsimp only
  simp only [autocatalyticJacobian_def, dispersionDetFull_apply, det_jacobianMatrix2,
    jacobianMatrix2_zero_zero, jacobianMatrix2_one_one]
  norm_num

end

end Papers.arxiv_2412_13783
