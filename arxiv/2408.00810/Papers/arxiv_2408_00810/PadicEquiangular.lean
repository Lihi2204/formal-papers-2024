module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Equiangular
   Lines and p-adic van Lint-Seidel Relative Bound", arXiv:2408.00810,
   https://arxiv.org/abs/2408.00810, DOI: https://doi.org/10.4064/ba240825-18-10. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2408_00810.UltrametricBounds

/-!
# $p$-adic Equiangular Lines, $p$-adic van Lint–Seidel Relative Bounds, and $p$-adic Gerzon Bound

Specialization to the standard $p$-adic Hilbert space $\mathbb{Q}_p^d$ (`Fin d → ℚ_[p]`, equipped
with Mathlib's canonical coordinate bilinear form `dotProduct`, `x ⬝ᵥ y = ∑ j, x j * y j`, and
canonical $L^\infty$ Pi norm) for Section 2 of K. Mahesh Krishna, *$p$-adic Equiangular Lines and
$p$-adic van Lint–Seidel Relative Bound* (`arXiv:2408.00810`,
`P-ADIC_EQUIANGULAR.tex`), built on top of
`Papers.arxiv_2408_00810.UltrametricHilbert` and `Papers.arxiv_2408_00810.UltrametricBounds`.
Concrete intended-domain $p$-adic constructions live in
`Papers.arxiv_2408_00810.PadicTetrahedron`.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2408_00810`:

- **Standard $p$-adic Hilbert space $\mathbb{Q}_p^d$, operators, and orthonormal bases (`Padic`)**:
  `Padic.norm_pi_eq_sup'`, `Padic.isPadicHilbertInnerProduct_dotProduct`,
  `Padic.isPadicHilbertSpace_pi`, `Padic.frameOp`, `Padic.frameOp_def`, `Padic.frameOp_apply`,
  `Padic.rankOneOp`, `Padic.rankOneOp_def`, `Padic.rankOneOp_apply`,
  `Padic.exists_conj_diagonal_iff_exists_eigenbasis`, `Padic.frameOp_eq_id_of_orthonormalBasis`,
  `Padic.sum_dotProduct_smul_of_orthonormalBasis`.
- **$p$-adic tight frames, equiangular lines, relative bounds, Welch bounds, and Gerzon bound
  (`Padic`)**:
  `Padic.IsTightFrame`, `Padic.isTightFrame_def`, `Padic.isTightFrame_iff`,
  `Padic.isTightFrame_iff_isUltrametricTightFrame`,
  `Padic.IsTightFrame.exists_conj_diagonal_and_trace_eq`, `Padic.IsEquiangularLines`,
  `Padic.isEquiangularLines_def`, `Padic.isEquiangularLines_iff`,
  `Padic.isEquiangularLines_iff_isUltrametricEquiangularLines`,
  `Padic.IsEquiangularLines.vanLintSeidel_bound`,
  `Padic.IsEquiangularLines.vanLintSeidel_of_norm_le`,
  `Padic.IsEquiangularLines.vanLintSeidel_of_norm_ge`, `Padic.isEquiangularLines_of_tightFrame`,
  `Padic.vanLintSeidel_of_tightFrame`, `Padic.welch_bound`, `Padic.welch_bound_of_one_lt`,
  `Padic.IsScaledEquiangularLines`, `Padic.isScaledEquiangularLines_def`,
  `Padic.isScaledEquiangularLines_iff`,
  `Padic.isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines`,
  `Padic.isScaledEquiangularLines_one_iff`, `Padic.IsScaledEquiangularLines.norm_sq_a_pos`,
  `Padic.IsScaledEquiangularLines.vanLintSeidel_bound`,
  `Padic.IsScaledEquiangularLines.vanLintSeidel_of_norm_le`,
  `Padic.IsScaledEquiangularLines.vanLintSeidel_of_norm_ge`,
  `Padic.isScaledEquiangularLines_of_tightFrame`, `Padic.scaledVanLintSeidel_of_tightFrame`,
  `Padic.scaledWelch_bound`, `Padic.scaledWelch_bound_of_one_lt`,
  `Padic.linearIndependent_rankOneOp`, `Padic.gerzon_bound`, `Padic.gerzon_bound_real`.

## Source correspondence

Anchored to `P-ADIC_EQUIANGULAR.tex` (Section 2, lines 126–367;
`\label{PADICDEF}` on lines 128–136 and the concluding remark on line 366 replacing $\mathbb{Q}_p$
by any non-Archimedean field live in `Papers.arxiv_2408_00810.UltrametricHilbert` and
`Papers.arxiv_2408_00810.UltrametricBounds`):
- Example 2.2 (lines 138–147): `Padic.norm_pi_eq_sup'`,
  `Padic.isPadicHilbertInnerProduct_dotProduct`, `Padic.isPadicHilbertSpace_pi` (stated on
  Mathlib's canonical `dotProduct` `a ⬝ᵥ b = ∑ j, a j * b j`).
- `\label{EL}` (Def. 2.3, lines 149–163): `Padic.frameOp`,
  `Padic.exists_conj_diagonal_iff_exists_eigenbasis`, `Padic.IsEquiangularLines`,
  `Padic.isEquiangularLines_iff_isUltrametricEquiangularLines`.
- Observations 1 & 2 (lines 165–175): `Padic.frameOp_eq_id_of_orthonormalBasis`,
  `Padic.sum_dotProduct_smul_of_orthonormalBasis`, `Padic.IsTightFrame`,
  `Padic.isTightFrame_iff_isUltrametricTightFrame`,
  `Padic.IsTightFrame.exists_conj_diagonal_and_trace_eq`.
- `\label{PE}` (Thm. 2.4, lines 178–194): `Padic.IsEquiangularLines.vanLintSeidel_bound`,
  `Padic.IsEquiangularLines.vanLintSeidel_of_norm_le`,
  `Padic.IsEquiangularLines.vanLintSeidel_of_norm_ge`.
- Cor. 2.5 & Thm. 2.6 (lines 211–244): `Padic.isEquiangularLines_of_tightFrame`,
  `Padic.vanLintSeidel_of_tightFrame`, `Padic.welch_bound`, `Padic.welch_bound_of_one_lt`.
- `\label{A}`, Thm. 2.8, Cor. 2.9, Thm. 2.10 (lines 246–313): `Padic.IsScaledEquiangularLines`,
  `Padic.isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines`,
  `Padic.isScaledEquiangularLines_one_iff`, `Padic.IsScaledEquiangularLines.vanLintSeidel_bound`,
  `Padic.IsScaledEquiangularLines.vanLintSeidel_of_norm_le`,
  `Padic.IsScaledEquiangularLines.vanLintSeidel_of_norm_ge`,
  `Padic.isScaledEquiangularLines_of_tightFrame`, `Padic.scaledVanLintSeidel_of_tightFrame`,
  `Padic.scaledWelch_bound`, `Padic.scaledWelch_bound_of_one_lt`.
- `\label{PGERZON}` (Thm. 2.12, lines 324–365): `Padic.rankOneOp`,
  `Padic.linearIndependent_rankOneOp`, `Padic.gerzon_bound`, `Padic.gerzon_bound_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00810

namespace Padic

/-! ### Standard `p`-adic Hilbert space `ℚ_[p]^d` -/

section StandardSpace

/-- For positive `d` (`[NeZero d]`), the canonical `L^∞` Pi norm on `Fin d → ℚ_[p]` equals the
coordinatewise maximum `Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖x j‖)`. -/
theorem norm_pi_eq_sup' {p : ℕ} [Fact p.Prime] {d : ℕ} [NeZero d] (x : Fin d → ℚ_[p]) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖x j‖) :=
  NormedSpace.norm_pi_eq_sup' x

/-- For every prime `p` and `d : ℕ`, the standard coordinate dot product
`dotProduct : (Fin d → ℚ_[p]) → (Fin d → ℚ_[p]) → ℚ_[p]` (`a ⬝ᵥ b = ∑ j, a j * b j`) is a
Kalisch–Diagana `p`-adic inner product with respect to the canonical `L^∞` Pi norm. -/
theorem isPadicHilbertInnerProduct_dotProduct (p : ℕ) [Fact p.Prime] (d : ℕ) :
    NormedSpace.IsPadicHilbertInnerProduct ℚ_[p]
      (dotProduct : (Fin d → ℚ_[p]) → (Fin d → ℚ_[p]) → ℚ_[p]) :=
  NormedSpace.isPadicHilbertInnerProduct_dotProduct ℚ_[p] d

/-- For every prime `p` and `d : ℕ`, `Fin d → ℚ_[p]` is a Kalisch–Diagana `p`-adic Hilbert space. -/
theorem isPadicHilbertSpace_pi (p : ℕ) [Fact p.Prime] (d : ℕ) :
    NormedSpace.IsPadicHilbertSpace ℚ_[p] (Fin d → ℚ_[p]) :=
  NormedSpace.isPadicHilbertSpace_pi ℚ_[p] d

end StandardSpace

/-! ### `p`-adic tight frames, equiangular lines, Welch bounds, and Gerzon bound -/

section EquiangularAndGerzon

variable {p : ℕ} [Fact p.Prime]

/-- The `p`-adic frame operator `S_τ : x ↦ ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j` on `Fin d → ℚ_[p]`. -/
noncomputable def frameOp {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p]) :
    (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p]) :=
  _root_.Matrix.toLin' (Matrix.dotFrameMatrix τ)

/-- Definitional representation of `Padic.frameOp` via `Matrix.dotFrameMatrix`. -/
theorem frameOp_def {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p]) :
    frameOp τ = _root_.Matrix.toLin' (Matrix.dotFrameMatrix τ) := rfl

/-- Evaluating `Padic.frameOp τ` on `x` gives the frame sum `∑ j : Fin n, (x ⬝ᵥ τ j) • τ j`. -/
@[simp, grind =]
theorem frameOp_apply {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p]) (x : Fin d → ℚ_[p]) :
    frameOp τ x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j := by
  rw [frameOp_def, _root_.Matrix.toLin'_apply, Matrix.mulVec_dotFrameMatrix]

/-- The `p`-adic rank-one operator `u ⊗ u : x ↦ (x ⬝ᵥ u) • u` on `Fin d → ℚ_[p]`. -/
noncomputable def rankOneOp {d : ℕ} (u : Fin d → ℚ_[p]) :
    (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p]) :=
  Matrix.rankOneOp u

/-- Definitional representation of `Padic.rankOneOp` via `Matrix.rankOneOp`. -/
theorem rankOneOp_def {d : ℕ} (u : Fin d → ℚ_[p]) :
    rankOneOp u = Matrix.rankOneOp u := rfl

/-- Evaluating `Padic.rankOneOp u` on `x` gives `(x ⬝ᵥ u) • u`. -/
@[simp, grind =]
theorem rankOneOp_apply {d : ℕ} (u x : Fin d → ℚ_[p]) :
    rankOneOp u x = (x ⬝ᵥ u) • u :=
  Matrix.rankOneOp_apply u x

/-- Linear similarity of `S : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p])` to
`Matrix.toLin' (Matrix.diagonal lam)` is equivalent to existence of a `ℚ_[p]`-eigenbasis `B` with
`S (B j) = lam j • B j` for all `j : Fin d`. -/
theorem exists_conj_diagonal_iff_exists_eigenbasis {d : ℕ}
    (S : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]) :
    (∃ e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam)) ↔
    ∃ B : Module.Basis (Fin d) ℚ_[p] (Fin d → ℚ_[p]), ∀ j : Fin d, S (B j) = lam j • B j :=
  Matrix.exists_conj_diagonal_iff_exists_eigenbasis S lam

/-- For any `ℚ_[p]`-basis `B : Module.Basis (Fin n) ℚ_[p] (Fin d → ℚ_[p])` satisfying the
Kronecker-delta dot-product relation `B j ⬝ᵥ B k = if j = k then 1 else 0`, the frame operator
`frameOp B` equals `LinearMap.id`. -/
theorem frameOp_eq_id_of_orthonormalBasis {d n : ℕ}
    (B : Module.Basis (Fin n) ℚ_[p] (Fin d → ℚ_[p]))
    (hortho : ∀ j k : Fin n, B j ⬝ᵥ B k = if j = k then 1 else 0) :
    frameOp B = LinearMap.id :=
  Matrix.toLin'_dotFrameMatrix_eq_id_of_orthonormalBasis B hortho

/-- Orthonormal-basis reconstruction in `Fin d → ℚ_[p]`: for any `ℚ_[p]`-basis `B` satisfying
`B j ⬝ᵥ B k = if j = k then 1 else 0`, every vector `x : Fin d → ℚ_[p]` expands as
`∑ j : Fin n, (x ⬝ᵥ B j) • B j = x`. -/
theorem sum_dotProduct_smul_of_orthonormalBasis {d n : ℕ}
    (B : Module.Basis (Fin n) ℚ_[p] (Fin d → ℚ_[p]))
    (hortho : ∀ j k : Fin n, B j ⬝ᵥ B k = if j = k then 1 else 0)
    (x : Fin d → ℚ_[p]) :
    ∑ j : Fin n, (x ⬝ᵥ B j) • B j = x :=
  Matrix.sum_dotProduct_smul_of_orthonormalBasis B hortho x

/-- `p`-adic tight frame `τ : Fin n → Fin d → ℚ_[p]`: there exists a nonzero scalar `b : ℚ_[p]`
such that `∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x` for all `x : Fin d → ℚ_[p]`. -/
def IsTightFrame {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x

/-- Definitional expansion of `Padic.IsTightFrame`. -/
theorem isTightFrame_def {d n : ℕ} (τ : Fin n → Fin d → ℚ_[p]) :
    IsTightFrame τ =
      ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x := rfl

/-- Characterization of `Padic.IsTightFrame` via existence of a nonzero frame scalar. -/
@[simp, grind =]
theorem isTightFrame_iff {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} :
    IsTightFrame τ ↔
      ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j = b • x :=
  Iff.rfl

/-- `Padic.IsTightFrame` on `Fin n → Fin d → ℚ_[p]` coincides with
`Matrix.IsUltrametricTightFrame`. -/
theorem isTightFrame_iff_isUltrametricTightFrame {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} :
    IsTightFrame τ ↔ Matrix.IsUltrametricTightFrame τ :=
  Iff.rfl

/-- Every `p`-adic tight frame `τ` has a diagonal scalar frame operator `frameOp τ` whose constant
eigenvalue `b ≠ 0` satisfies `‖∑ _ : Fin d, b‖ ^ 2 = ‖(d : ℚ_[p])‖ * ‖∑ _ : Fin d, b ^ 2‖`. -/
theorem IsTightFrame.exists_conj_diagonal_and_trace_eq {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]}
    (hτ : IsTightFrame τ) :
    ∃ b : ℚ_[p], b ≠ 0 ∧
      frameOp τ = _root_.Matrix.toLin' (_root_.Matrix.diagonal fun _ : Fin d ↦ b) ∧
      ‖∑ _ : Fin d, b‖ ^ 2 = ‖(d : ℚ_[p])‖ * ‖∑ _ : Fin d, b ^ 2‖ := by
  obtain ⟨b, hb0, hb⟩ := hτ
  refine ⟨b, hb0, Matrix.toLin'_dotFrameMatrix_eq_diagonal_of_forall hb, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [norm_mul, mul_pow, norm_mul, norm_pow, ← mul_assoc, ← sq]

/-- System of `p`-adic `γ`-equiangular lines `τ : Fin n → Fin d → ℚ_[p]`: `0 ≤ γ`,
`τ j ⬝ᵥ τ j = 1` for all `j`, `‖τ j ⬝ᵥ τ k‖ = γ` for `j ≠ k`, and `frameOp τ` is linearly similar
over `ℚ_[p]` to a diagonal operator with eigenvalues `lam` satisfying
`‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖`. -/
def IsEquiangularLines {d n : ℕ} (γ : ℝ) (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧
  (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
  ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
    e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
      _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
    ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖

/-- Definitional expansion of `Padic.IsEquiangularLines`. -/
theorem isEquiangularLines_def {d n : ℕ} (γ : ℝ) (τ : Fin n → Fin d → ℚ_[p]) :
    IsEquiangularLines γ τ = (0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧
      (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
        e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
          _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) := rfl

/-- Characterization of `Padic.IsEquiangularLines` by its defining conditions. -/
@[simp, grind =]
theorem isEquiangularLines_iff {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → ℚ_[p]} :
    IsEquiangularLines γ τ ↔ 0 ≤ γ ∧ (∀ j, τ j ⬝ᵥ τ j = 1) ∧
      (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
        e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
          _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖ := Iff.rfl

/-- `Padic.IsEquiangularLines` on `Fin n → Fin d → ℚ_[p]` coincides with
`Matrix.IsUltrametricEquiangularLines`. -/
theorem isEquiangularLines_iff_isUltrametricEquiangularLines {d n : ℕ} {γ : ℝ}
    {τ : Fin n → Fin d → ℚ_[p]} :
    IsEquiangularLines γ τ ↔ Matrix.IsUltrametricEquiangularLines γ τ :=
  Iff.rfl

namespace IsEquiangularLines

variable {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → ℚ_[p]}

/-- Nonnegativity `0 ≤ γ` of the common off-diagonal coherence parameter. -/
theorem nonneg (hτ : IsEquiangularLines γ τ) : 0 ≤ γ := hτ.1

/-- Every vector `τ j` in a `p`-adic `γ`-equiangular system satisfies `τ j ⬝ᵥ τ j = 1`. -/
theorem dotProduct_self (hτ : IsEquiangularLines γ τ) (j : Fin n) :
    τ j ⬝ᵥ τ j = 1 := hτ.2.1 j

/-- Distinct vectors `τ j` and `τ k` (`j ≠ k`) have inner-product norm `‖τ j ⬝ᵥ τ k‖ = γ`. -/
theorem norm_dotProduct_of_ne (hτ : IsEquiangularLines γ τ) {j k : Fin n} (hjk : j ≠ k) :
    ‖τ j ⬝ᵥ τ k‖ = γ := hτ.2.2.1 j k hjk

/-- Diagonalizability and eigenvalue-sum inequality for `Padic.frameOp τ`. -/
theorem exists_conj_diagonal (hτ : IsEquiangularLines γ τ) :
    ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j : Fin d, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j : Fin d, lam j ^ 2‖ := hτ.2.2.2

/-- **`p`-adic van Lint–Seidel relative bound**: for any `p`-adic `γ`-equiangular system
`τ : Fin n → Fin d → ℚ_[p]`, `‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2)`. -/
theorem vanLintSeidel_bound (hτ : IsEquiangularLines γ τ) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2) :=
  (isEquiangularLines_iff_isUltrametricEquiangularLines.mp hτ).vanLintSeidel_bound

/-- **`p`-adic van Lint–Seidel bound (large-coherence regime)**: when `‖(n : ℚ_[p])‖ ≤ γ ^ 2`, one
has `‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * γ ^ 2`. -/
theorem vanLintSeidel_of_norm_le (hτ : IsEquiangularLines γ τ) (hn : ‖(n : ℚ_[p])‖ ≤ γ ^ 2) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * γ ^ 2 :=
  (isEquiangularLines_iff_isUltrametricEquiangularLines.mp hτ).vanLintSeidel_of_norm_le hn

/-- **`p`-adic van Lint–Seidel bound (small-coherence regime)**: when `γ ^ 2 ≤ ‖(n : ℚ_[p])‖`, one
has `‖(n : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖`. -/
theorem vanLintSeidel_of_norm_ge (hτ : IsEquiangularLines γ τ) (hn : γ ^ 2 ≤ ‖(n : ℚ_[p])‖) :
    ‖(n : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖ :=
  (isEquiangularLines_iff_isUltrametricEquiangularLines.mp hτ).vanLintSeidel_of_norm_ge hn

end IsEquiangularLines

/-- Any collection `τ : Fin n → Fin d → ℚ_[p]` with `τ j ⬝ᵥ τ j = 1`, off-diagonal inner-product
norm `γ ≥ 0`, and scalar tight-frame identity `b • x = ∑ j, (x ⬝ᵥ τ j) • τ j` (`b ≠ 0`) forms
`p`-adic `γ`-equiangular lines. -/
theorem isEquiangularLines_of_tightFrame {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → ℚ_[p]}
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    IsEquiangularLines γ τ :=
  isEquiangularLines_iff_isUltrametricEquiangularLines.mpr
    (Matrix.isUltrametricEquiangularLines_of_tightFrame h1 hγ h2 h3)

/-- **`p`-adic van Lint–Seidel relative bound for unit tight frames**: any tight frame
`τ : Fin n → Fin d → ℚ_[p]` with `τ j ⬝ᵥ τ j = 1` and off-diagonal inner-product norm `γ ≥ 0`
satisfies `‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2)`. -/
theorem vanLintSeidel_of_tightFrame {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → ℚ_[p]}
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2) :=
  (isEquiangularLines_of_tightFrame h1 hγ h2 h3).vanLintSeidel_bound

/-- **General `p`-adic Welch bound** on `Fin n → Fin d → ℚ_[p]`, valid unconditionally for all
`n : ℕ`. -/
theorem welch_bound {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} (h1 : ∀ j, τ j ⬝ᵥ τ j = 1)
    (h2 : ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * (insert ‖(n : ℚ_[p])‖
      (Finset.univ.offDiag.image fun jk ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2)).max'
      (Finset.insert_nonempty _ _) :=
  Matrix.ultrametric_unit_welch_bound h1 h2

/-- **General `p`-adic Welch bound for `1 < n`** on `Fin n → Fin d → ℚ_[p]`, expressed with binary
`max` and the nonempty off-diagonal `Finset.sup'`. -/
theorem welch_bound_of_one_lt {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} (hn : 1 < n)
    (h1 : ∀ j, τ j ⬝ᵥ τ j = 1)
    (h2 : ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖
      (Finset.univ.offDiag.sup' ⟨(⟨0, by omega⟩, ⟨1, hn⟩), by simp [Fin.ext_iff]⟩
        fun jk : Fin n × Fin n ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2) :=
  Matrix.ultrametric_unit_welch_bound_of_one_lt hn h1 h2

/-- System of `p`-adic `(γ, a)`-equiangular lines `τ : Fin n → Fin d → ℚ_[p]`: `0 ≤ γ`, `a ≠ 0`,
`τ j ⬝ᵥ τ j = a` for all `j`, `‖τ j ⬝ᵥ τ k‖ = γ` for `j ≠ k`, and `frameOp τ` is linearly similar
over `ℚ_[p]` to a diagonal operator with eigenvalues `lam` satisfying
`‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖`. -/
def IsScaledEquiangularLines {d n : ℕ} (γ : ℝ) (a : ℚ_[p]) (τ : Fin n → Fin d → ℚ_[p]) : Prop :=
  0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧
  (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
  ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
    e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
      _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
    ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖

/-- Definitional expansion of `Padic.IsScaledEquiangularLines`. -/
theorem isScaledEquiangularLines_def {d n : ℕ} (γ : ℝ) (a : ℚ_[p]) (τ : Fin n → Fin d → ℚ_[p]) :
    IsScaledEquiangularLines γ a τ = (0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧
      (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
        e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
          _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) := rfl

/-- Characterization of `Padic.IsScaledEquiangularLines` by its defining conditions. -/
@[simp, grind =]
theorem isScaledEquiangularLines_iff {d n : ℕ} {γ : ℝ} {a : ℚ_[p]}
    {τ : Fin n → Fin d → ℚ_[p]} :
    IsScaledEquiangularLines γ a τ ↔ 0 ≤ γ ∧ a ≠ 0 ∧ (∀ j, τ j ⬝ᵥ τ j = a) ∧
      (∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ) ∧
      ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
        e.symm.toLinearMap ∘ₗ Padic.frameOp τ ∘ₗ e.toLinearMap =
          _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
        ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖ := Iff.rfl

/-- `Padic.IsScaledEquiangularLines` on `Fin n → Fin d → ℚ_[p]` coincides with
`Matrix.IsUltrametricScaledEquiangularLines`. -/
theorem isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines {d n : ℕ} {γ : ℝ}
    {a : ℚ_[p]} {τ : Fin n → Fin d → ℚ_[p]} :
    IsScaledEquiangularLines γ a τ ↔ Matrix.IsUltrametricScaledEquiangularLines γ a τ :=
  Iff.rfl

/-- `p`-adic `(γ, 1)`-equiangular lines coincide with `p`-adic `γ`-equiangular lines. -/
theorem isScaledEquiangularLines_one_iff {d n : ℕ} {γ : ℝ} {τ : Fin n → Fin d → ℚ_[p]} :
    IsScaledEquiangularLines γ 1 τ ↔ IsEquiangularLines γ τ := by
  simp

namespace IsScaledEquiangularLines

variable {d n : ℕ} {γ : ℝ} {a : ℚ_[p]} {τ : Fin n → Fin d → ℚ_[p]}

/-- Nonnegativity `0 ≤ γ` of the common off-diagonal coherence parameter. -/
theorem nonneg (hτ : IsScaledEquiangularLines γ a τ) : 0 ≤ γ := hτ.1

/-- Non-vanishing `a ≠ 0` of the common self inner-product scalar. -/
theorem a_ne_zero (hτ : IsScaledEquiangularLines γ a τ) : a ≠ 0 := hτ.2.1

/-- Strict positivity `0 < ‖a ^ 2‖` of the denominator in the `p`-adic `(γ, a)` relative bound. -/
theorem norm_sq_a_pos (hτ : IsScaledEquiangularLines γ a τ) : 0 < ‖a ^ 2‖ :=
  (isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines.mp hτ).norm_sq_a_pos

/-- Every vector `τ j` in a `p`-adic `(γ, a)`-equiangular system satisfies `τ j ⬝ᵥ τ j = a`. -/
theorem dotProduct_self (hτ : IsScaledEquiangularLines γ a τ) (j : Fin n) :
    τ j ⬝ᵥ τ j = a := hτ.2.2.1 j

/-- Distinct vectors `τ j` and `τ k` (`j ≠ k`) have inner-product norm `‖τ j ⬝ᵥ τ k‖ = γ`. -/
theorem norm_dotProduct_of_ne (hτ : IsScaledEquiangularLines γ a τ) {j k : Fin n} (hjk : j ≠ k) :
    ‖τ j ⬝ᵥ τ k‖ = γ := hτ.2.2.2.1 j k hjk

/-- Diagonalizability and eigenvalue-sum inequality for `Padic.frameOp τ`. -/
theorem exists_conj_diagonal (hτ : IsScaledEquiangularLines γ a τ) :
    ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j : Fin d, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j : Fin d, lam j ^ 2‖ := hτ.2.2.2.2

/-- **`p`-adic van Lint–Seidel relative bound for `(γ, a)`-equiangular lines**: for any `p`-adic
`(γ, a)`-equiangular system `τ : Fin n → Fin d → ℚ_[p]`,
`‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem vanLintSeidel_bound (hτ : IsScaledEquiangularLines γ a τ) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2 / ‖a ^ 2‖) :=
  (isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines.mp hτ).vanLintSeidel_bound

/-- **`p`-adic `(γ, a)`-equiangular bound (large-coherence regime)**: when
`‖a ^ 2 * (n : ℚ_[p])‖ ≤ γ ^ 2`, one has
`‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem vanLintSeidel_of_norm_le (hτ : IsScaledEquiangularLines γ a τ)
    (hn : ‖a ^ 2 * (n : ℚ_[p])‖ ≤ γ ^ 2) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * (γ ^ 2 / ‖a ^ 2‖) :=
  (isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines.mp hτ).vanLintSeidel_of_norm_le
    hn

/-- **`p`-adic `(γ, a)`-equiangular bound (small-coherence regime)**: when
`γ ^ 2 ≤ ‖a ^ 2 * (n : ℚ_[p])‖`, one has `‖(n : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖`. -/
theorem vanLintSeidel_of_norm_ge (hτ : IsScaledEquiangularLines γ a τ)
    (hn : γ ^ 2 ≤ ‖a ^ 2 * (n : ℚ_[p])‖) : ‖(n : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖ :=
  (isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines.mp hτ).vanLintSeidel_of_norm_ge
    hn

end IsScaledEquiangularLines

/-- Any collection `τ : Fin n → Fin d → ℚ_[p]` with `τ j ⬝ᵥ τ j = a ≠ 0`, off-diagonal
inner-product norm `γ ≥ 0`, and scalar tight-frame identity `b • x = ∑ j, (x ⬝ᵥ τ j) • τ j`
(`b ≠ 0`) forms `p`-adic `(γ, a)`-equiangular lines. -/
theorem isScaledEquiangularLines_of_tightFrame {d n : ℕ} {γ : ℝ} {a : ℚ_[p]}
    {τ : Fin n → Fin d → ℚ_[p]} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    IsScaledEquiangularLines γ a τ :=
  isScaledEquiangularLines_iff_isUltrametricScaledEquiangularLines.mpr
    (Matrix.isUltrametricScaledEquiangularLines_of_tightFrame ha h1 hγ h2 h3)

/-- **`p`-adic `(γ, a)`-equiangular relative bound for tight frames**: any tight frame
`τ : Fin n → Fin d → ℚ_[p]` with `τ j ⬝ᵥ τ j = a ≠ 0` and off-diagonal inner-product norm `γ ≥ 0`
satisfies `‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2 / ‖a ^ 2‖)`. -/
theorem scaledVanLintSeidel_of_tightFrame {d n : ℕ} {γ : ℝ} {a : ℚ_[p]}
    {τ : Fin n → Fin d → ℚ_[p]} (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a) (hγ : 0 ≤ γ)
    (h2 : ∀ j k, j ≠ k → ‖τ j ⬝ᵥ τ k‖ = γ)
    (h3 : ∃ b : ℚ_[p], b ≠ 0 ∧ ∀ x : Fin d → ℚ_[p], b • x = ∑ j : Fin n, (x ⬝ᵥ τ j) • τ j) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖ (γ ^ 2 / ‖a ^ 2‖) :=
  (isScaledEquiangularLines_of_tightFrame ha h1 hγ h2 h3).vanLintSeidel_bound

/-- **Scaled general `p`-adic Welch bound** on `Fin n → Fin d → ℚ_[p]`, valid unconditionally for
all `n : ℕ`. -/
theorem scaledWelch_bound {d n : ℕ} {a : ℚ_[p]} {τ : Fin n → Fin d → ℚ_[p]} (ha : a ≠ 0)
    (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * (insert ‖(n : ℚ_[p])‖
      (Finset.univ.offDiag.image fun jk ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖)).max'
      (Finset.insert_nonempty _ _) :=
  Matrix.ultrametric_scaledWelch_bound ha h1 h2

/-- **Scaled general `p`-adic Welch bound for `1 < n`** on `Fin n → Fin d → ℚ_[p]`, expressed with
binary `max` and the nonempty off-diagonal `Finset.sup'`. -/
theorem scaledWelch_bound_of_one_lt {d n : ℕ} {a : ℚ_[p]} {τ : Fin n → Fin d → ℚ_[p]}
    (hn : 1 < n) (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∃ (e : (Fin d → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])) (lam : Fin d → ℚ_[p]),
      e.symm.toLinearMap ∘ₗ frameOp τ ∘ₗ e.toLinearMap =
        _root_.Matrix.toLin' (_root_.Matrix.diagonal lam) ∧
      ‖∑ j, lam j‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * ‖∑ j, lam j ^ 2‖) :
    ‖(n : ℚ_[p])‖ ^ 2 ≤ ‖(d : ℚ_[p])‖ * max ‖(n : ℚ_[p])‖
      (Finset.univ.offDiag.sup' ⟨(⟨0, by omega⟩, ⟨1, hn⟩), by simp [Fin.ext_iff]⟩
        fun jk : Fin n × Fin n ↦ ‖τ jk.1 ⬝ᵥ τ jk.2‖ ^ 2 / ‖a ^ 2‖) :=
  Matrix.ultrametric_scaledWelch_bound_of_one_lt hn ha h1 h2

/-- **`p`-adic rank-one operator linear independence**: if `τ : Fin n → Fin d → ℚ_[p]` satisfies
`τ j ⬝ᵥ τ j = a ≠ 0` for all `j` and `(τ j ⬝ᵥ τ k) ^ 2 = b ≠ a ^ 2` for all `j ≠ k`, then
`j ↦ rankOneOp (τ j)` is `ℚ_[p]`-linearly independent. -/
theorem linearIndependent_rankOneOp {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} {a b : ℚ_[p]}
    (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) :
    LinearIndependent ℚ_[p] (fun j : Fin n ↦ rankOneOp (τ j)) :=
  Matrix.linearIndependent_rankOneOp ha h1 h2 h3

/-- **`p`-adic Gerzon bound**: if `τ : Fin n → Fin d → ℚ_[p]` satisfies `τ j ⬝ᵥ τ j = a ≠ 0` for
all `j` and `(τ j ⬝ᵥ τ k) ^ 2 = b ≠ a ^ 2` for all `j ≠ k`, then `n ≤ d * (d + 1) / 2`. -/
theorem gerzon_bound {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} {a b : ℚ_[p]}
    (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) : n ≤ d * (d + 1) / 2 :=
  Matrix.ultrametric_gerzon_bound ha h1 h2 h3

/-- Exact `ℝ`-valued form of `Padic.gerzon_bound`, confirming zero `ℕ`-division truncation since
`d * (d + 1)` is always even. -/
theorem gerzon_bound_real {d n : ℕ} {τ : Fin n → Fin d → ℚ_[p]} {a b : ℚ_[p]}
    (ha : a ≠ 0) (h1 : ∀ j, τ j ⬝ᵥ τ j = a)
    (h2 : ∀ j k, j ≠ k → (τ j ⬝ᵥ τ k) ^ 2 = b) (h3 : a ^ 2 ≠ b) :
    (n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 :=
  Matrix.ultrametric_gerzon_bound_real ha h1 h2 h3

end EquiangularAndGerzon

end Padic

end Papers.arxiv_2408_00810
