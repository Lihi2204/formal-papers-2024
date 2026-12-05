module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Shubin Fu, Yingjie Zhou,
   Changqing Ye, Eric T. Chung, "Learning a generalized multiscale prolongation operator",
   arXiv:2410.06832, https://arxiv.org/abs/2410.06832. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# TPFA Discretization, Local Spectral Problem Symmetries, and Karhunen–Loève Expansion

Formalizes the finite-volume / mixed-FEM two-point flux approximation (TPFA) bilinear forms,
stiffness matrix, local spectral problem (LSP), geometric symmetry invariance on rectangular and
square coarse grids, and truncated Karhunen–Loève random field expansion for Darcy flow in
heterogeneous porous media:

1. **TPFA harmonic edge permeability and discrete bilinear forms**:
   harmonic mean $\kappa_e = 2 / (\kappa_{e,+}^{-1} + \kappa_{e,-}^{-1})$, discrete stiffness form
   $a(u, v) = \sum_{e \in \mathcal{E}^h} \kappa_e \llbracket u \rrbracket_e
   \llbracket v \rrbracket_e |e|^2 / (h_x h_y)$, weighted mass form
   $s(u, v) = h_x h_y \sum_\tau \tilde{\kappa}_\tau u_\tau v_\tau$, and stiffness/mass matrices
   (`tpfaMatrix`, `massMatrix`) with symmetry and positive semidefiniteness/definiteness.
2. **Local spectral problem (LSP) and constant zero-eigenvalue mode**:
   eigenpair predicate `IsLspEigenpair` for $a_j(\Phi, w) = \lambda s_j(\Phi, w)$, nonnegativity
   of all LSP eigenvalues for $\kappa \ge 0$, $\tilde{\kappa} > 0$, and exact realization of
   $\lambda = 0$ by constant functions.
3. **Dihedral and rectangular grid symmetries of the LSP**:
   row reflection (`rowSymm`), column reflection (`colSymm`), principal-diagonal transpose
   (`diagSymm`), auxiliary-diagonal reflection (`antiDiagSymm`), and general dihedral symmetries
   (`IsSquareGridSymmetry`) preserving edge adjacency, proving LSP equivariance for row/column
   symmetries on general rectangular grids ($h_x \neq h_y$) and for all $D_4$ symmetries when
   $h_x = h_y$.
4. **Empirical Karhunen–Loève (KL) reconstruction**:
   sample mean $\hat{\mathbb{E}}[Z]$, sample covariance $\hat{\mathbb{C}}_Z$ (with symmetry and
   positive semidefiniteness), $l$-truncated KL expansion, and positive log-permeability field
   $\kappa = \exp(Z)$.

## Main declarations

- `Papers.arxiv_2410_06832.harmonicPermeability`, `Papers.arxiv_2410_06832.tpfaBilinear`,
  `Papers.arxiv_2410_06832.massBilinear`, `Papers.arxiv_2410_06832.tpfaMatrix`,
  `Papers.arxiv_2410_06832.massMatrix`, `Papers.arxiv_2410_06832.tpfaMatrix_posSemidef`,
  `Papers.arxiv_2410_06832.massMatrix_posDef`.
- `Papers.arxiv_2410_06832.IsLspEigenpair`,
  `Papers.arxiv_2410_06832.isLspEigenpair_zero_const`,
  `Papers.arxiv_2410_06832.IsLspEigenpair.eigenvalue_nonneg`.
- `Papers.arxiv_2410_06832.rowSymm`, `Papers.arxiv_2410_06832.colSymm`,
  `Papers.arxiv_2410_06832.diagSymm`, `Papers.arxiv_2410_06832.antiDiagSymm`,
  `Papers.arxiv_2410_06832.IsSquareGridSymmetry`,
  `Papers.arxiv_2410_06832.isLspEigenpair_rowSymm`,
  `Papers.arxiv_2410_06832.isLspEigenpair_colSymm`,
  `Papers.arxiv_2410_06832.isLspEigenpair_diagSymm`,
  `Papers.arxiv_2410_06832.isLspEigenpair_antiDiagSymm`,
  `Papers.arxiv_2410_06832.isLspEigenpair_of_isSquareGridSymmetry`.
- `Papers.arxiv_2410_06832.sampleMean`, `Papers.arxiv_2410_06832.sampleCov`,
  `Papers.arxiv_2410_06832.sampleCov_posSemidef`, `Papers.arxiv_2410_06832.klTruncatedField`,
  `Papers.arxiv_2410_06832.klPermeability`, `Papers.arxiv_2410_06832.klPermeability_pos`.

## Source correspondence

- `main.tex` (`arXiv:2410.06832v2`):
  - `\label{eq:apxfinal}`, `\label{eq:linearsystem}`: `harmonicPermeability`, `tpfaBilinear`,
    `tpfaMatrix`, `tpfaMatrix_posSemidef`.
  - `\label{eq:two_bilinear}`, `\label{eq:spepb}`: `massBilinear`, `massMatrix`,
    `massMatrix_posDef`, `IsLspEigenpair`.
  - Section 4.1.1 (constant mode remark): `isLspEigenpair_zero_const`,
    `IsLspEigenpair.eigenvalue_nonneg`.
  - `\label{symmetric invariants}` and following remark: `rowSymm`, `colSymm`, `diagSymm`,
    `antiDiagSymm`, `IsSquareGridSymmetry`, `isLspEigenpair_rowSymm`, `isLspEigenpair_colSymm`,
    `isLspEigenpair_diagSymm`, `isLspEigenpair_antiDiagSymm`,
    `isLspEigenpair_of_isSquareGridSymmetry`.
  - `\label{eq: KL truncated}`, `\label{KL}`: `sampleMean`, `sampleCov`,
    `sampleCov_posSemidef`, `klTruncatedField`, `klPermeability`, `klPermeability_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06832

open Matrix

/-! ### 1. Harmonic Edge Permeability and TPFA / Mass Bilinear Forms -/

section TPFA

/-- Harmonic mean edge permeability $\kappa_e = 2 / (\kappa_-^{-1} + \kappa_+^{-1})$ across an
internal mesh face separating cells with permeabilities `κ₁` and `κ₂`. -/
noncomputable def harmonicPermeability (κ₁ κ₂ : ℝ) : ℝ :=
  2 / (κ₁⁻¹ + κ₂⁻¹)

/-- Definitional expansion of `harmonicPermeability`. -/
theorem harmonicPermeability_def (κ₁ κ₂ : ℝ) :
    harmonicPermeability κ₁ κ₂ = 2 / (κ₁⁻¹ + κ₂⁻¹) := rfl

/-- Symmetry of the harmonic mean edge permeability: `κ_e(κ₁, κ₂) = κ_e(κ₂, κ₁)`. -/
theorem harmonicPermeability_comm (κ₁ κ₂ : ℝ) :
    harmonicPermeability κ₁ κ₂ = harmonicPermeability κ₂ κ₁ := by
  simp only [harmonicPermeability_def, add_comm]

/-- For strictly positive cell permeabilities `κ₁, κ₂ > 0`, `harmonicPermeability κ₁ κ₂ > 0`. -/
theorem harmonicPermeability_pos {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    0 < harmonicPermeability κ₁ κ₂ := by
  rw [harmonicPermeability_def]
  exact div_pos two_pos (add_pos (inv_pos.mpr h₁) (inv_pos.mpr h₂))

/-- For nonnegative cell permeabilities `κ₁, κ₂ ≥ 0`, `0 ≤ harmonicPermeability κ₁ κ₂`. -/
theorem harmonicPermeability_nonneg {κ₁ κ₂ : ℝ} (h₁ : 0 ≤ κ₁) (h₂ : 0 ≤ κ₂) :
    0 ≤ harmonicPermeability κ₁ κ₂ := by
  rw [harmonicPermeability_def]
  exact div_nonneg zero_le_two (add_nonneg (inv_nonneg.mpr h₁) (inv_nonneg.mpr h₂))

/-- For equal nonzero permeabilities `κ ≠ 0`, `harmonicPermeability κ κ = κ`. -/
theorem harmonicPermeability_self {κ : ℝ} (hκ : κ ≠ 0) :
    harmonicPermeability κ κ = κ := by
  rw [harmonicPermeability_def]
  field_simp [hκ]
  norm_num

/-- Reciprocal identity `(harmonicPermeability κ₁ κ₂)⁻¹ = (κ₁⁻¹ + κ₂⁻¹) / 2` matching
`\label{eq:apxfinal}`. -/
theorem harmonicPermeability_inv (κ₁ κ₂ : ℝ) :
    (harmonicPermeability κ₁ κ₂)⁻¹ = (κ₁⁻¹ + κ₂⁻¹) / 2 := by
  rw [harmonicPermeability_def, inv_div]

/-- Cell index on a 2D `mx × my` Cartesian grid. -/
abbrev GridCell (mx my : ℕ) : Type := Fin mx × Fin my

/-- Left cell `(r, c)` of vertical internal edge `(r, c)` (`0 ≤ r < mx - 1`). -/
def vertEdgeLeft {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) : GridCell mx my :=
  (⟨r.1, by omega⟩, c)

/-- Definitional expansion of `vertEdgeLeft`. -/
theorem vertEdgeLeft_def {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    vertEdgeLeft r c = (⟨r.1, by omega⟩, c) := rfl

/-- Right cell `(r + 1, c)` of vertical internal edge `(r, c)` (`0 ≤ r < mx - 1`). -/
def vertEdgeRight {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) : GridCell mx my :=
  (⟨r.1 + 1, by omega⟩, c)

/-- Definitional expansion of `vertEdgeRight`. -/
theorem vertEdgeRight_def {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    vertEdgeRight r c = (⟨r.1 + 1, by omega⟩, c) := rfl

/-- Bottom cell `(r, c)` of horizontal internal edge `(r, c)` (`0 ≤ c < my - 1`). -/
def horizEdgeBottom {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) : GridCell mx my :=
  (r, ⟨c.1, by omega⟩)

/-- Definitional expansion of `horizEdgeBottom`. -/
theorem horizEdgeBottom_def {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    horizEdgeBottom r c = (r, ⟨c.1, by omega⟩) := rfl

/-- Top cell `(r, c + 1)` of horizontal internal edge `(r, c)` (`0 ≤ c < my - 1`). -/
def horizEdgeTop {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) : GridCell mx my :=
  (r, ⟨c.1 + 1, by omega⟩)

/-- Definitional expansion of `horizEdgeTop`. -/
theorem horizEdgeTop_def {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    horizEdgeTop r c = (r, ⟨c.1 + 1, by omega⟩) := rfl

/-- Discrete TPFA stiffness bilinear form on an `mx × my` Cartesian grid with cell sizes `hx, hy`:
$$a(u, v) = \sum_{\text{vert } e} \kappa_e \llbracket u \rrbracket_e \llbracket v \rrbracket_e
\frac{h_y}{h_x} + \sum_{\text{horiz } e} \kappa_e \llbracket u \rrbracket_e \llbracket v
\rrbracket_e \frac{h_x}{h_y}.$$ -/
noncomputable def tpfaBilinear {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) : ℝ :=
  (hy / hx) * ∑ r : Fin (mx - 1), ∑ c : Fin my,
    harmonicPermeability (κ (vertEdgeLeft r c)) (κ (vertEdgeRight r c)) *
      (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) *
      (v (vertEdgeRight r c) - v (vertEdgeLeft r c)) +
  (hx / hy) * ∑ r : Fin mx, ∑ c : Fin (my - 1),
    harmonicPermeability (κ (horizEdgeBottom r c)) (κ (horizEdgeTop r c)) *
      (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) *
      (v (horizEdgeTop r c) - v (horizEdgeBottom r c))

/-- Definitional expansion of `tpfaBilinear`. -/
theorem tpfaBilinear_def {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    tpfaBilinear hx hy κ u v =
      (hy / hx) * ∑ r : Fin (mx - 1), ∑ c : Fin my,
        harmonicPermeability (κ (vertEdgeLeft r c)) (κ (vertEdgeRight r c)) *
          (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) *
          (v (vertEdgeRight r c) - v (vertEdgeLeft r c)) +
      (hx / hy) * ∑ r : Fin mx, ∑ c : Fin (my - 1),
        harmonicPermeability (κ (horizEdgeBottom r c)) (κ (horizEdgeTop r c)) *
          (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) *
          (v (horizEdgeTop r c) - v (horizEdgeBottom r c)) := rfl

/-- Weighted $L^2$ mass bilinear form on an `mx × my` Cartesian grid with cell area `hx * hy`:
$$s(u, v) = h_x h_y \sum_{r, c} \tilde{\kappa}_{r, c} u_{r, c} v_{r, c}.$$ -/
def massBilinear {mx my : ℕ} (hx hy : ℝ) (κtilde : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) : ℝ :=
  (hx * hy) * ∑ p : GridCell mx my, κtilde p * u p * v p

/-- Definitional expansion of `massBilinear`. -/
theorem massBilinear_def {mx my : ℕ} (hx hy : ℝ) (κtilde : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    massBilinear hx hy κtilde u v =
      (hx * hy) * ∑ p : GridCell mx my, κtilde p * u p * v p := rfl

/-- Symmetry of `tpfaBilinear`: `tpfaBilinear hx hy κ u v = tpfaBilinear hx hy κ v u`. -/
theorem tpfaBilinear_comm {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    tpfaBilinear hx hy κ u v = tpfaBilinear hx hy κ v u := by
  simp only [tpfaBilinear]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- Symmetry of `massBilinear`: `massBilinear hx hy κtilde u v = massBilinear hx hy κtilde v u`. -/
theorem massBilinear_comm {mx my : ℕ} (hx hy : ℝ) (κtilde : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    massBilinear hx hy κtilde u v = massBilinear hx hy κtilde v u := by
  simp only [massBilinear]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Nonnegativity of the TPFA energy `tpfaBilinear hx hy κ u u` when `hx, hy > 0` and `κ ≥ 0`. -/
theorem tpfaBilinear_self_nonneg {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κ : GridCell mx my → ℝ} (hκ : ∀ p, 0 ≤ κ p) (u : GridCell mx my → ℝ) :
    0 ≤ tpfaBilinear hx hy κ u u := by
  rw [tpfaBilinear]
  refine add_nonneg ?_ ?_
  · refine mul_nonneg (div_nonneg hhy.le hhx.le) (Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun c _ ↦ ?_)
    have hk := harmonicPermeability_nonneg (hκ (vertEdgeLeft r c)) (hκ (vertEdgeRight r c))
    have hsq : 0 ≤ (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) *
        (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) := mul_self_nonneg _
    nlinarith
  · refine mul_nonneg (div_nonneg hhx.le hhy.le) (Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun c _ ↦ ?_)
    have hk := harmonicPermeability_nonneg (hκ (horizEdgeBottom r c)) (hκ (horizEdgeTop r c))
    have hsq : 0 ≤ (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) *
        (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) := mul_self_nonneg _
    nlinarith

/-- Nonnegativity of `massBilinear hx hy κtilde u u` when `hx, hy > 0` and `κtilde ≥ 0`. -/
theorem massBilinear_self_nonneg {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κtilde : GridCell mx my → ℝ} (hκ : ∀ p, 0 ≤ κtilde p) (u : GridCell mx my → ℝ) :
    0 ≤ massBilinear hx hy κtilde u u := by
  rw [massBilinear]
  refine mul_nonneg (mul_nonneg hhx.le hhy.le) (Finset.sum_nonneg fun p _ ↦ ?_)
  have hk := hκ p
  have hsq : 0 ≤ u p * u p := mul_self_nonneg _
  nlinarith

/-- Strict positivity of `massBilinear hx hy κtilde u u` for `u ≠ 0` when `hx, hy > 0` and
`κtilde > 0`. -/
theorem massBilinear_self_pos {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κtilde : GridCell mx my → ℝ} (hκ : ∀ p, 0 < κtilde p) {u : GridCell mx my → ℝ} (hu : u ≠ 0) :
    0 < massBilinear hx hy κtilde u u := by
  rw [massBilinear]
  refine mul_pos (mul_pos hhx hhy) ?_
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · have hk := (hκ p).le
    have hsq : 0 ≤ u p * u p := mul_self_nonneg _
    nlinarith
  · simpa [mul_assoc] using mul_pos (hκ p₀) (mul_self_pos.mpr hp₀)

/-- TPFA stiffness matrix `A` representing `tpfaBilinear hx hy κ` via `u ⬝ᵥ (A *ᵥ v)`. -/
noncomputable def tpfaMatrix {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ) :
    Matrix (GridCell mx my) (GridCell mx my) ℝ :=
  Matrix.of fun p q ↦ tpfaBilinear hx hy κ (Pi.single p 1) (Pi.single q 1)

/-- Diagonal weighted mass matrix `S` representing `massBilinear hx hy κtilde`. -/
def massMatrix {mx my : ℕ} (hx hy : ℝ) (κtilde : GridCell mx my → ℝ) :
    Matrix (GridCell mx my) (GridCell mx my) ℝ :=
  Matrix.diagonal fun p ↦ hx * hy * κtilde p

private lemma tpfaBilinear_linear_left {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u₁ u₂ v : GridCell mx my → ℝ) (a b : ℝ) :
    tpfaBilinear hx hy κ (a • u₁ + b • u₂) v =
      a * tpfaBilinear hx hy κ u₁ v + b * tpfaBilinear hx hy κ u₂ v := by
  simp only [tpfaBilinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by ring

private lemma tpfaBilinear_linear_right {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u v₁ v₂ : GridCell mx my → ℝ) (a b : ℝ) :
    tpfaBilinear hx hy κ u (a • v₁ + b • v₂) =
      a * tpfaBilinear hx hy κ u v₁ + b * tpfaBilinear hx hy κ u v₂ := by
  rw [tpfaBilinear_comm, tpfaBilinear_linear_left, tpfaBilinear_comm hx hy κ v₁ u,
    tpfaBilinear_comm hx hy κ v₂ u]

private lemma sum_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    ∑ p : ι, u p • Pi.single p (1 : ℝ) = u := by
  ext q
  simp [Pi.single_apply]

/-- Quadratic-form representation `u ⬝ᵥ (tpfaMatrix hx hy κ *ᵥ v) = tpfaBilinear hx hy κ u v`. -/
theorem dotProduct_tpfaMatrix_mulVec {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    dotProduct u (tpfaMatrix hx hy κ *ᵥ v) = tpfaBilinear hx hy κ u v := by
  have hleft : ∀ w : GridCell mx my → ℝ,
      ∑ p : GridCell mx my, u p * tpfaBilinear hx hy κ (Pi.single p 1) w =
        tpfaBilinear hx hy κ u w := by
    intro w
    have hlin : ∀ s : Finset (GridCell mx my),
        tpfaBilinear hx hy κ (∑ p ∈ s, u p • Pi.single p (1 : ℝ)) w =
          ∑ p ∈ s, u p * tpfaBilinear hx hy κ (Pi.single p 1) w := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 := tpfaBilinear_linear_left hx hy κ 0 0 w (0 : ℝ) (0 : ℝ)
        simpa using h0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simpa using tpfaBilinear_linear_left hx hy κ (Pi.single a 1)
          (∑ p ∈ s, u p • Pi.single p 1) w (u a) 1
    simpa only [sum_smul_single] using (hlin Finset.univ).symm
  have hright : ∀ p : GridCell mx my,
      ∑ q : GridCell mx my, tpfaBilinear hx hy κ (Pi.single p 1) (Pi.single q 1) * v q =
        tpfaBilinear hx hy κ (Pi.single p 1) v := by
    intro p
    have hlin : ∀ s : Finset (GridCell mx my),
        tpfaBilinear hx hy κ (Pi.single p 1) (∑ q ∈ s, v q • Pi.single q (1 : ℝ)) =
          ∑ q ∈ s, v q * tpfaBilinear hx hy κ (Pi.single p 1) (Pi.single q 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 := tpfaBilinear_linear_right hx hy κ (Pi.single p 1) 0 0 (0 : ℝ) (0 : ℝ)
        simpa using h0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simpa using tpfaBilinear_linear_right hx hy κ (Pi.single p 1) (Pi.single a 1)
          (∑ q ∈ s, v q • Pi.single q 1) (v a) 1
    have hfin := (hlin Finset.univ).symm
    simpa only [sum_smul_single, mul_comm] using hfin
  simp only [dotProduct, mulVec, tpfaMatrix, of_apply, hright, hleft]

/-- Symmetry of the TPFA stiffness matrix. -/
theorem tpfaMatrix_isSymm {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ) :
    (tpfaMatrix hx hy κ).IsSymm := by
  ext p q
  simp only [transpose_apply, tpfaMatrix, of_apply, tpfaBilinear_comm]

/-- Positive semidefiniteness of `tpfaMatrix hx hy κ` when `hx, hy > 0` and `κ ≥ 0`. -/
theorem tpfaMatrix_posSemidef {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κ : GridCell mx my → ℝ} (hκ : ∀ p, 0 ≤ κ p) :
    (tpfaMatrix hx hy κ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (tpfaMatrix_isSymm hx hy κ) fun u ↦ ?_
  rw [star_trivial, dotProduct_tpfaMatrix_mulVec]
  exact tpfaBilinear_self_nonneg hhx hhy hκ u

/-- Quadratic-form representation
`u ⬝ᵥ (massMatrix hx hy κtilde *ᵥ v) = massBilinear hx hy κtilde u v`. -/
theorem dotProduct_massMatrix_mulVec {mx my : ℕ} (hx hy : ℝ) (κtilde : GridCell mx my → ℝ)
    (u v : GridCell mx my → ℝ) :
    dotProduct u (massMatrix hx hy κtilde *ᵥ v) = massBilinear hx hy κtilde u v := by
  simp only [dotProduct, massMatrix, mulVec_diagonal, massBilinear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Positive definiteness of `massMatrix hx hy κtilde` when `hx, hy > 0` and `κtilde > 0`. -/
theorem massMatrix_posDef {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κtilde : GridCell mx my → ℝ} (hκ : ∀ p, 0 < κtilde p) :
    (massMatrix hx hy κtilde).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isSymm_diagonal (fun p ↦ hx * hy * κtilde p)) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_massMatrix_mulVec]
  exact massBilinear_self_pos hhx hhy hκ hu

end TPFA

/-! ### 2. Local Spectral Problem (LSP) and Dihedral Grid Symmetries -/

section LocalSpectralProblem

/-- Local spectral problem (LSP) eigenpair predicate: `(lam, phi)` satisfies
$a_j(\Phi, w) = \lambda s_j(\Phi, w)$ for all $w \in W_h(K_j)$ with $\Phi \neq 0$. -/
def IsLspEigenpair {mx my : ℕ} (hx hy : ℝ) (κ κtilde : GridCell mx my → ℝ)
    (lam : ℝ) (phi : GridCell mx my → ℝ) : Prop :=
  phi ≠ 0 ∧ ∀ w : GridCell mx my → ℝ,
    tpfaBilinear hx hy κ phi w = lam * massBilinear hx hy κtilde phi w

/-- Constant functions (`fun _ ↦ 1`) are always LSP eigenvectors with eigenvalue `0` on any
nonempty grid `[Nonempty (GridCell mx my)]`. -/
theorem isLspEigenpair_zero_const {mx my : ℕ} [Nonempty (GridCell mx my)]
    (hx hy : ℝ) (κ κtilde : GridCell mx my → ℝ) :
    IsLspEigenpair hx hy κ κtilde 0 (fun _ ↦ 1) := by
  refine ⟨fun h ↦ ?_, fun w ↦ ?_⟩
  · exact one_ne_zero (congrFun h (Classical.arbitrary _))
  · simp [tpfaBilinear]

/-- Every LSP eigenvalue is nonnegative when `hx, hy > 0`, `κ ≥ 0`, and `κtilde > 0`. -/
theorem IsLspEigenpair.eigenvalue_nonneg {mx my : ℕ} {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {κ κtilde : GridCell mx my → ℝ} (hκ : ∀ p, 0 ≤ κ p) (hκt : ∀ p, 0 < κtilde p)
    {lam : ℝ} {phi : GridCell mx my → ℝ} (h : IsLspEigenpair hx hy κ κtilde lam phi) :
    0 ≤ lam := by
  have heq := h.2 phi
  have ha : 0 ≤ tpfaBilinear hx hy κ phi phi := tpfaBilinear_self_nonneg hhx hhy hκ phi
  have hs : 0 < massBilinear hx hy κtilde phi phi := massBilinear_self_pos hhx hhy hκt h.1
  rw [heq] at ha
  exact nonneg_of_mul_nonneg_left ha hs

/-- Row reflection $\mathcal{T}_{\mathrm{row}}$ on an `mx × my` grid: `(r, c) ↦ (r.rev, c)`. -/
def rowSymm {mx my : ℕ} : GridCell mx my ≃ GridCell mx my where
  toFun p := (p.1.rev, p.2)
  invFun p := (p.1.rev, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Column reflection $\mathcal{T}_{\mathrm{col}}$ on an `mx × my` grid: `(r, c) ↦ (r, c.rev)`. -/
def colSymm {mx my : ℕ} : GridCell mx my ≃ GridCell mx my where
  toFun p := (p.1, p.2.rev)
  invFun p := (p.1, p.2.rev)
  left_inv p := by simp
  right_inv p := by simp

/-- Principal diagonal transpose $\mathcal{T}_{\mathrm{diag}}$ on a square `m × m` grid:
`(r, c) ↦ (c, r)`. -/
def diagSymm {m : ℕ} : GridCell m m ≃ GridCell m m :=
  Equiv.prodComm (Fin m) (Fin m)

/-- Auxiliary diagonal reflection $\mathcal{T}_{\mathrm{anti}}$ on a square `m × m` grid:
`(r, c) ↦ (c.rev, r.rev)`. -/
def antiDiagSymm {m : ℕ} : GridCell m m ≃ GridCell m m where
  toFun p := (p.2.rev, p.1.rev)
  invFun p := (p.2.rev, p.1.rev)
  left_inv p := by simp
  right_inv p := by simp

/-- A permutation `σ` of `GridCell m m` is a *square grid symmetry* (an element of the dihedral
group $D_4$) if it preserves unit-step cell adjacency `|r₁ - r₂| + |c₁ - c₂| = 1`. -/
def IsSquareGridSymmetry {m : ℕ} (σ : GridCell m m ≃ GridCell m m) : Prop :=
  ∀ p q : GridCell m m,
    Int.natAbs ((σ p).1.1 - (σ q).1.1) + Int.natAbs ((σ p).2.1 - (σ q).2.1) =
      Int.natAbs (p.1.1 - q.1.1) + Int.natAbs (p.2.1 - q.2.1)

private lemma massBilinear_comp_equiv {mx my : ℕ} (hx hy : ℝ) (σ : GridCell mx my ≃ GridCell mx my)
    (κ u v : GridCell mx my → ℝ) :
    massBilinear hx hy (κ ∘ σ) (u ∘ σ) (v ∘ σ) = massBilinear hx hy κ u v := by
  simp only [massBilinear, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun p ↦ κ p * u p * v p

private lemma rowSymm_vertEdgeLeft {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    rowSymm (vertEdgeLeft r c) = vertEdgeRight r.rev c := by
  ext <;> simp [rowSymm, vertEdgeLeft, vertEdgeRight, Fin.rev]
  omega

private lemma rowSymm_vertEdgeRight {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    rowSymm (vertEdgeRight r c) = vertEdgeLeft r.rev c := by
  ext <;> simp [rowSymm, vertEdgeLeft, vertEdgeRight, Fin.rev]
  omega

private lemma rowSymm_horizEdgeBottom {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    rowSymm (horizEdgeBottom r c) = horizEdgeBottom r.rev c := rfl

private lemma rowSymm_horizEdgeTop {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    rowSymm (horizEdgeTop r c) = horizEdgeTop r.rev c := rfl

private lemma tpfaBilinear_comp_rowSymm {mx my : ℕ} (hx hy : ℝ) (κ u v : GridCell mx my → ℝ) :
    tpfaBilinear hx hy (κ ∘ rowSymm) (u ∘ rowSymm) (v ∘ rowSymm) = tpfaBilinear hx hy κ u v := by
  simp only [tpfaBilinear, Function.comp_apply, rowSymm_vertEdgeLeft, rowSymm_vertEdgeRight,
    rowSymm_horizEdgeBottom, rowSymm_horizEdgeTop]
  congr 1
  · congr 1
    let gV : Fin (mx - 1) → ℝ := fun r ↦ ∑ c : Fin my,
      harmonicPermeability (κ (vertEdgeLeft r c)) (κ (vertEdgeRight r c)) *
        (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) *
        (v (vertEdgeRight r c) - v (vertEdgeLeft r c))
    have hV : ∑ r : Fin (mx - 1), ∑ c : Fin my,
        harmonicPermeability (κ (vertEdgeRight r.rev c)) (κ (vertEdgeLeft r.rev c)) *
          (u (vertEdgeLeft r.rev c) - u (vertEdgeRight r.rev c)) *
          (v (vertEdgeLeft r.rev c) - v (vertEdgeRight r.rev c)) =
        ∑ r : Fin (mx - 1), gV (Fin.revPerm r) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Fin.revPerm_apply]
      rw [harmonicPermeability_comm]; ring
    exact hV.trans (Equiv.sum_comp Fin.revPerm gV)
  · congr 1
    exact Equiv.sum_comp Fin.revPerm (fun r : Fin mx ↦ ∑ c : Fin (my - 1),
      harmonicPermeability (κ (horizEdgeBottom r c)) (κ (horizEdgeTop r c)) *
        (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) *
        (v (horizEdgeTop r c) - v (horizEdgeBottom r c)))

private lemma colSymm_vertEdgeLeft {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    colSymm (vertEdgeLeft r c) = vertEdgeLeft r c.rev := rfl

private lemma colSymm_vertEdgeRight {mx my : ℕ} (r : Fin (mx - 1)) (c : Fin my) :
    colSymm (vertEdgeRight r c) = vertEdgeRight r c.rev := rfl

private lemma colSymm_horizEdgeBottom {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    colSymm (horizEdgeBottom r c) = horizEdgeTop r c.rev := by
  ext <;> simp [colSymm, horizEdgeBottom, horizEdgeTop, Fin.rev]
  omega

private lemma colSymm_horizEdgeTop {mx my : ℕ} (r : Fin mx) (c : Fin (my - 1)) :
    colSymm (horizEdgeTop r c) = horizEdgeBottom r c.rev := by
  ext <;> simp [colSymm, horizEdgeBottom, horizEdgeTop, Fin.rev]
  omega

private lemma tpfaBilinear_comp_colSymm {mx my : ℕ} (hx hy : ℝ) (κ u v : GridCell mx my → ℝ) :
    tpfaBilinear hx hy (κ ∘ colSymm) (u ∘ colSymm) (v ∘ colSymm) = tpfaBilinear hx hy κ u v := by
  simp only [tpfaBilinear, Function.comp_apply, colSymm_vertEdgeLeft, colSymm_vertEdgeRight,
    colSymm_horizEdgeBottom, colSymm_horizEdgeTop]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Equiv.sum_comp Fin.revPerm (fun c : Fin my ↦
      harmonicPermeability (κ (vertEdgeLeft r c)) (κ (vertEdgeRight r c)) *
        (u (vertEdgeRight r c) - u (vertEdgeLeft r c)) *
        (v (vertEdgeRight r c) - v (vertEdgeLeft r c)))
  · congr 1
    rw [Finset.sum_comm]
    have hH : ∑ c : Fin (my - 1), ∑ r : Fin mx,
        harmonicPermeability (κ (horizEdgeTop r c.rev)) (κ (horizEdgeBottom r c.rev)) *
          (u (horizEdgeBottom r c.rev) - u (horizEdgeTop r c.rev)) *
          (v (horizEdgeBottom r c.rev) - v (horizEdgeTop r c.rev)) =
        ∑ c : Fin (my - 1), ∑ r : Fin mx,
          harmonicPermeability (κ (horizEdgeBottom r c.rev)) (κ (horizEdgeTop r c.rev)) *
            (u (horizEdgeTop r c.rev) - u (horizEdgeBottom r c.rev)) *
            (v (horizEdgeTop r c.rev) - v (horizEdgeBottom r c.rev)) := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [harmonicPermeability_comm]; ring
    refine (hH.trans (Equiv.sum_comp Fin.revPerm (fun c : Fin (my - 1) ↦ ∑ r : Fin mx,
      harmonicPermeability (κ (horizEdgeBottom r c)) (κ (horizEdgeTop r c)) *
        (u (horizEdgeTop r c) - u (horizEdgeBottom r c)) *
        (v (horizEdgeTop r c) - v (horizEdgeBottom r c))))).trans ?_
    exact Finset.sum_comm

private lemma diagSymm_vertEdgeLeft {m : ℕ} (r : Fin (m - 1)) (c : Fin m) :
    diagSymm (vertEdgeLeft r c) = horizEdgeBottom c r := rfl

private lemma diagSymm_vertEdgeRight {m : ℕ} (r : Fin (m - 1)) (c : Fin m) :
    diagSymm (vertEdgeRight r c) = horizEdgeTop c r := rfl

private lemma diagSymm_horizEdgeBottom {m : ℕ} (r : Fin m) (c : Fin (m - 1)) :
    diagSymm (horizEdgeBottom r c) = vertEdgeLeft c r := rfl

private lemma diagSymm_horizEdgeTop {m : ℕ} (r : Fin m) (c : Fin (m - 1)) :
    diagSymm (horizEdgeTop r c) = vertEdgeRight c r := rfl

private lemma tpfaBilinear_comp_diagSymm {m : ℕ} {hx hy : ℝ} (hsq : hx = hy)
    (κ u v : GridCell m m → ℝ) :
    tpfaBilinear hx hy (κ ∘ diagSymm) (u ∘ diagSymm) (v ∘ diagSymm) = tpfaBilinear hx hy κ u v := by
  subst hsq
  simp only [tpfaBilinear, Function.comp_apply, diagSymm_vertEdgeLeft, diagSymm_vertEdgeRight,
    diagSymm_horizEdgeBottom, diagSymm_horizEdgeTop]
  rw [add_comm]
  congr 1
  · congr 1
    exact Finset.sum_comm
  · congr 1
    exact Finset.sum_comm

private lemma isLspEigenpair_comp_of_bilin {mx my : ℕ} (hx hy : ℝ)
    (σ : GridCell mx my ≃ GridCell mx my) (κ κtilde : GridCell mx my → ℝ)
    (ha : ∀ u v, tpfaBilinear hx hy (κ ∘ σ) (u ∘ σ) (v ∘ σ) = tpfaBilinear hx hy κ u v)
    {lam : ℝ} {phi : GridCell mx my → ℝ} (h : IsLspEigenpair hx hy κ κtilde lam phi) :
    IsLspEigenpair hx hy (κ ∘ σ) (κtilde ∘ σ) lam (phi ∘ σ) := by
  refine ⟨fun h0 ↦ h.1 (funext fun p ↦ ?_), fun w ↦ ?_⟩
  · have := congrFun h0 (σ.symm p)
    simpa using this
  · have hw : w = (w ∘ σ.symm) ∘ σ := by ext p; simp
    rw [hw, ha phi (w ∘ σ.symm), massBilinear_comp_equiv hx hy σ κtilde phi (w ∘ σ.symm)]
    exact h.2 (w ∘ σ.symm)

/-- **Rectangular-grid row-symmetry invariance** (Theorem 3.4 Remark): for any `hx, hy > 0`
(even with `hx ≠ hy`), row reflection `rowSymm` maps LSP eigenpairs for `κ` to LSP eigenpairs for
`κ ∘ rowSymm` with the same eigenvalue. -/
theorem isLspEigenpair_rowSymm {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    {lam : ℝ} {phi : GridCell mx my → ℝ} (h : IsLspEigenpair hx hy κ κ lam phi) :
    IsLspEigenpair hx hy (κ ∘ rowSymm) (κ ∘ rowSymm) lam (phi ∘ rowSymm) :=
  isLspEigenpair_comp_of_bilin hx hy rowSymm κ κ (tpfaBilinear_comp_rowSymm hx hy κ) h

/-- **Rectangular-grid column-symmetry invariance** (Theorem 3.4 Remark): for any `hx, hy > 0`
(even with `hx ≠ hy`), column reflection `colSymm` maps LSP eigenpairs for `κ` to LSP eigenpairs
for `κ ∘ colSymm` with the same eigenvalue. -/
theorem isLspEigenpair_colSymm {mx my : ℕ} (hx hy : ℝ) (κ : GridCell mx my → ℝ)
    {lam : ℝ} {phi : GridCell mx my → ℝ} (h : IsLspEigenpair hx hy κ κ lam phi) :
    IsLspEigenpair hx hy (κ ∘ colSymm) (κ ∘ colSymm) lam (phi ∘ colSymm) :=
  isLspEigenpair_comp_of_bilin hx hy colSymm κ κ (tpfaBilinear_comp_colSymm hx hy κ) h

/-- **Square-grid principal diagonal invariance** (Theorem 3.4): when `hx = hy`, principal diagonal
reflection `diagSymm` maps LSP eigenpairs for `κ` to LSP eigenpairs for `κ ∘ diagSymm` with the
same eigenvalue. -/
theorem isLspEigenpair_diagSymm {m : ℕ} {hx hy : ℝ} (hsq : hx = hy) (κ : GridCell m m → ℝ)
    {lam : ℝ} {phi : GridCell m m → ℝ} (h : IsLspEigenpair hx hy κ κ lam phi) :
    IsLspEigenpair hx hy (κ ∘ diagSymm) (κ ∘ diagSymm) lam (phi ∘ diagSymm) :=
  isLspEigenpair_comp_of_bilin hx hy diagSymm κ κ (tpfaBilinear_comp_diagSymm hsq κ) h

/-- **Square-grid auxiliary diagonal invariance** (Theorem 3.4): when `hx = hy`, auxiliary diagonal
reflection `antiDiagSymm` maps LSP eigenpairs for `κ` to LSP eigenpairs for `κ ∘ antiDiagSymm`
with the same eigenvalue. -/
theorem isLspEigenpair_antiDiagSymm {m : ℕ} {hx hy : ℝ} (hsq : hx = hy) (κ : GridCell m m → ℝ)
    {lam : ℝ} {phi : GridCell m m → ℝ} (h : IsLspEigenpair hx hy κ κ lam phi) :
    IsLspEigenpair hx hy (κ ∘ antiDiagSymm) (κ ∘ antiDiagSymm) lam (phi ∘ antiDiagSymm) := by
  have hcomp : antiDiagSymm (m := m) = (rowSymm.trans colSymm).trans diagSymm := by
    ext p <;> simp [antiDiagSymm, rowSymm, colSymm, diagSymm]
  rw [hcomp]
  exact isLspEigenpair_diagSymm hsq _
    (isLspEigenpair_colSymm hx hy _ (isLspEigenpair_rowSymm hx hy _ h))

/-- Row reflection `rowSymm` is a square grid symmetry (`IsSquareGridSymmetry`). -/
theorem isSquareGridSymmetry_rowSymm (m : ℕ) :
    IsSquareGridSymmetry (rowSymm (mx := m) (my := m)) := by
  intro p q
  simp only [rowSymm, Equiv.coe_fn_mk, Fin.val_rev]
  omega

/-- Column reflection `colSymm` is a square grid symmetry (`IsSquareGridSymmetry`). -/
theorem isSquareGridSymmetry_colSymm (m : ℕ) :
    IsSquareGridSymmetry (colSymm (mx := m) (my := m)) := by
  intro p q
  simp only [colSymm, Equiv.coe_fn_mk, Fin.val_rev]
  omega

/-- Principal diagonal reflection `diagSymm` is a square grid symmetry (`IsSquareGridSymmetry`). -/
theorem isSquareGridSymmetry_diagSymm (m : ℕ) : IsSquareGridSymmetry (diagSymm (m := m)) := by
  intro p q
  simp only [diagSymm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  omega

/-- Auxiliary diagonal reflection `antiDiagSymm` is a square grid symmetry
(`IsSquareGridSymmetry`). -/
theorem isSquareGridSymmetry_antiDiagSymm (m : ℕ) :
    IsSquareGridSymmetry (antiDiagSymm (m := m)) := by
  intro p q
  simp only [antiDiagSymm, Equiv.coe_fn_mk, Fin.val_rev]
  omega

private lemma sqGridSum_eq_half_adj {m : ℕ} (wκ wu wv : GridCell m m → ℝ) :
    (∑ r : Fin (m - 1), ∑ c : Fin m,
      harmonicPermeability (wκ (vertEdgeLeft r c)) (wκ (vertEdgeRight r c)) *
        (wu (vertEdgeRight r c) - wu (vertEdgeLeft r c)) *
        (wv (vertEdgeRight r c) - wv (vertEdgeLeft r c))) +
    (∑ r : Fin m, ∑ c : Fin (m - 1),
      harmonicPermeability (wκ (horizEdgeBottom r c)) (wκ (horizEdgeTop r c)) *
        (wu (horizEdgeTop r c) - wu (horizEdgeBottom r c)) *
        (wv (horizEdgeTop r c) - wv (horizEdgeBottom r c))) =
    (1 / 2 : ℝ) * ∑ p : GridCell m m, ∑ q : GridCell m m,
      if Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 then
        harmonicPermeability (wκ p) (wκ q) * (wu q - wu p) * (wv q - wv p)
      else 0 := by
  let f (p q : GridCell m m) : ℝ :=
    harmonicPermeability (wκ p) (wκ q) * (wu q - wu p) * (wv q - wv p)
  have hf_symm : ∀ p q, f p q = f q p := fun p q ↦ by
    simp only [f]; rw [harmonicPermeability_comm]; ring
  have hsplit : ∀ p q : GridCell m m,
      (if Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 then f p q
        else 0) =
      (if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then f p q else 0) +
      (if q.1.1 + 1 = p.1.1 ∧ p.2 = q.2 then f p q else 0) +
      (if p.2.1 + 1 = q.2.1 ∧ p.1 = q.1 then f p q else 0) +
      (if q.2.1 + 1 = p.2.1 ∧ p.1 = q.1 then f p q else 0) := by
    intro p q
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hsum_eq : ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 then f p q
        else 0) =
      ∑ p : GridCell m m, ∑ q : GridCell m m,
        ((if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then f p q else 0) +
         (if q.1.1 + 1 = p.1.1 ∧ p.2 = q.2 then f p q else 0) +
         (if p.2.1 + 1 = q.2.1 ∧ p.1 = q.1 then f p q else 0) +
         (if q.2.1 + 1 = p.2.1 ∧ p.1 = q.1 then f p q else 0)) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hsplit p q
  rw [hsum_eq]
  simp only [Finset.sum_add_distrib]
  have hV1 : ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then f p q else 0) =
      ∑ r : Fin (m - 1), ∑ c : Fin m, f (vertEdgeLeft r c) (vertEdgeRight r c) := by
    rw [Fintype.sum_prod_type]
    have hstep : ∑ r : Fin m, ∑ c : Fin m, ∑ q : GridCell m m,
        (if r.1 + 1 = q.1.1 ∧ c = q.2 then f (r, c) q else 0) =
        ∑ r : Fin m, if r.1 < m - 1 then ∑ c : Fin m, ∑ q : GridCell m m,
          (if r.1 + 1 = q.1.1 ∧ c = q.2 then f (r, c) q else 0) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · rfl
      · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        rw [ite_eq_right_iff]; omega
    rw [hstep, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (r : Fin m) (hr : r ∈ Finset.univ.filter fun r : Fin m ↦ r.1 < m - 1) ↦
        (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h))
      (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
      (fun r hr ↦ ?_)
    have hr' : r.1 < m - 1 := (Finset.mem_filter.mp hr).2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (⟨r.1 + 1, by omega⟩, c)]
    · simp [vertEdgeLeft, vertEdgeRight]
    · intro q _ hq
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exfalso; apply hq; ext <;> simp [← h1, ← h2]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hV2 : ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if q.1.1 + 1 = p.1.1 ∧ p.2 = q.2 then f p q else 0) =
      ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then f p q else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact ite_congr (propext ⟨fun h1 ↦ ⟨h1.1, h1.2.symm⟩, fun h1 ↦ ⟨h1.1, h1.2.symm⟩⟩)
      (fun _ ↦ hf_symm p q) (fun _ ↦ rfl)
  have hH1 : ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if p.2.1 + 1 = q.2.1 ∧ p.1 = q.1 then f p q else 0) =
      ∑ r : Fin m, ∑ c : Fin (m - 1), f (horizEdgeBottom r c) (horizEdgeTop r c) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hstep : ∑ c : Fin m, ∑ q : GridCell m m,
        (if c.1 + 1 = q.2.1 ∧ r = q.1 then f (r, c) q else 0) =
        ∑ c : Fin m, if c.1 < m - 1 then ∑ q : GridCell m m,
          (if c.1 + 1 = q.2.1 ∧ r = q.1 then f (r, c) q else 0) else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hc
      · rfl
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [ite_eq_right_iff]; omega
    rw [hstep, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (c : Fin m) (hc : c ∈ Finset.univ.filter fun c : Fin m ↦ c.1 < m - 1) ↦
        (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h))
      (fun c _ ↦ ⟨⟨c.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun c hc ↦ ?_)
    have hc' : c.1 < m - 1 := (Finset.mem_filter.mp hc).2
    rw [Finset.sum_eq_single (r, ⟨c.1 + 1, by omega⟩)]
    · simp [horizEdgeBottom, horizEdgeTop]
    · intro q _ hq
      rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩
      exfalso; apply hq; ext <;> simp [← h1, ← h2]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hH2 : ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if q.2.1 + 1 = p.2.1 ∧ p.1 = q.1 then f p q else 0) =
      ∑ p : GridCell m m, ∑ q : GridCell m m,
      (if p.2.1 + 1 = q.2.1 ∧ p.1 = q.1 then f p q else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact ite_congr (propext ⟨fun h1 ↦ ⟨h1.1, h1.2.symm⟩, fun h1 ↦ ⟨h1.1, h1.2.symm⟩⟩)
      (fun _ ↦ hf_symm p q) (fun _ ↦ rfl)
  rw [hV2, hV1, hH2, hH1]
  change _ = (1 / 2 : ℝ) * _
  ring

/-- Every element of `IsSquareGridSymmetry` (the dihedral group $D_4$) leaves `tpfaBilinear`
invariant on square grids (`hx = hy`), hence preserves LSP eigenpairs. -/
theorem isLspEigenpair_of_isSquareGridSymmetry {m : ℕ} {hx hy : ℝ} (hsq : hx = hy)
    {σ : GridCell m m ≃ GridCell m m} (hσ : IsSquareGridSymmetry σ) (κ : GridCell m m → ℝ)
    {lam : ℝ} {phi : GridCell m m → ℝ} (h : IsLspEigenpair hx hy κ κ lam phi) :
    IsLspEigenpair hx hy (κ ∘ σ) (κ ∘ σ) lam (phi ∘ σ) := by
  refine isLspEigenpair_comp_of_bilin hx hy σ κ κ (fun u v ↦ ?_) h
  subst hsq
  simp only [tpfaBilinear]
  by_cases hh : hx = 0
  · simp [hh]
  · have h1 : hx / hx = 1 := div_self hh
    simp only [h1, one_mul]
    rw [sqGridSum_eq_half_adj (κ ∘ σ) (u ∘ σ) (v ∘ σ), sqGridSum_eq_half_adj κ u v]
    simp only [Function.comp_apply]
    congr 1
    have hσ_eq : ∀ p q : GridCell m m,
        (Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1) =
        (Int.natAbs (((σ p).1.1 : ℤ) - (σ q).1.1) +
          Int.natAbs (((σ p).2.1 : ℤ) - (σ q).2.1) = 1) :=
      fun p q ↦ propext ⟨fun h1 ↦ (hσ p q).trans h1, fun h1 ↦ (hσ p q).symm.trans h1⟩
    have hrewr : ∑ p : GridCell m m, ∑ q : GridCell m m,
        (if Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 then
          harmonicPermeability (κ (σ p)) (κ (σ q)) * (u (σ q) - u (σ p)) * (v (σ q) - v (σ p))
        else 0) =
        ∑ p : GridCell m m, ∑ q : GridCell m m,
        (if Int.natAbs (((σ p).1.1 : ℤ) - (σ q).1.1) +
            Int.natAbs (((σ p).2.1 : ℤ) - (σ q).2.1) = 1 then
          harmonicPermeability (κ (σ p)) (κ (σ q)) * (u (σ q) - u (σ p)) * (v (σ q) - v (σ p))
        else 0) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        ite_congr (hσ_eq p q) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hrewr]
    let g : GridCell m m → ℝ := fun p ↦ ∑ q : GridCell m m,
      if Int.natAbs ((p.1.1 : ℤ) - q.1.1) + Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 then
        harmonicPermeability (κ p) (κ q) * (u q - u p) * (v q - v p)
      else 0
    have houter : ∑ p : GridCell m m, ∑ q : GridCell m m,
        (if Int.natAbs (((σ p).1.1 : ℤ) - (σ q).1.1) +
            Int.natAbs (((σ p).2.1 : ℤ) - (σ q).2.1) = 1 then
          harmonicPermeability (κ (σ p)) (κ (σ q)) * (u (σ q) - u (σ p)) * (v (σ q) - v (σ p))
        else 0) = ∑ p : GridCell m m, g (σ p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Equiv.sum_comp σ (fun q : GridCell m m ↦
        if Int.natAbs (((σ p).1.1 : ℤ) - q.1.1) + Int.natAbs (((σ p).2.1 : ℤ) - q.2.1) = 1 then
          harmonicPermeability (κ (σ p)) (κ q) * (u q - u (σ p)) * (v q - v (σ p))
        else 0)
    exact houter.trans (Equiv.sum_comp σ g)

end LocalSpectralProblem

/-! ### 3. Empirical Karhunen–Loève (KL) Expansion -/

section KarhunenLoeve

/-- Empirical sample mean
$\hat{\mathbb{E}}[Z](\mathbf{x}) = \frac{1}{m} \sum_{s=1}^m Z_s(\mathbf{x})$
from `m` random field samples. -/
noncomputable def sampleMean {ι : Type*} {m : ℕ} (Z : Fin m → ι → ℝ) (x : ι) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, Z s x

/-- Empirical sample covariance
$\hat{\mathbb{C}}_Z(\mathbf{x}, \mathbf{y}) = \frac{1}{m} \sum_{s=1}^m
(Z_s(\mathbf{x}) - \hat{\mathbb{E}}[Z](\mathbf{x}))
(Z_s(\mathbf{y}) - \hat{\mathbb{E}}[Z](\mathbf{y}))$. -/
noncomputable def sampleCov {ι : Type*} {m : ℕ} (Z : Fin m → ι → ℝ) (x y : ι) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, (Z s x - sampleMean Z x) * (Z s y - sampleMean Z y)

/-- Symmetry of the empirical sample covariance: `sampleCov Z x y = sampleCov Z y x`. -/
theorem sampleCov_comm {ι : Type*} {m : ℕ} (Z : Fin m → ι → ℝ) (x y : ι) :
    sampleCov Z x y = sampleCov Z y x := by
  simp only [sampleCov, mul_comm]

/-- Positive semidefiniteness of the empirical sample covariance matrix on any finite mesh `ι`. -/
theorem sampleCov_posSemidef {ι : Type*} [Finite ι] {m : ℕ} (Z : Fin m → ι → ℝ) :
    let : Fintype ι := Fintype.ofFinite ι
    (Matrix.of (sampleCov Z)).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  have hsymm : (Matrix.of (sampleCov Z)).IsSymm := by
    ext x y; simp only [transpose_apply, of_apply, sampleCov_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun u ↦ ?_
  rw [star_trivial]
  have hquad : dotProduct u (Matrix.of (sampleCov Z) *ᵥ u) =
      (1 / (m : ℝ)) * ∑ s : Fin m, (∑ x : ι, u x * (Z s x - sampleMean Z x)) ^ 2 := by
    simp only [dotProduct, mulVec, of_apply, sampleCov, Finset.mul_sum, Finset.sum_mul]
    have hinner : ∑ x : ι, ∑ y : ι, ∑ s : Fin m,
        u x * ((1 / (m : ℝ)) * ((Z s x - sampleMean Z x) * (Z s y - sampleMean Z y)) * u y) =
        ∑ x : ι, ∑ s : Fin m, ∑ y : ι,
          u x * ((1 / (m : ℝ)) * ((Z s x - sampleMean Z x) * (Z s y - sampleMean Z y)) * u y) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hswap : ∑ x : ι, ∑ y : ι,
        u x * ((1 / (m : ℝ)) * ((Z s x - sampleMean Z x) * (Z s y - sampleMean Z y)) * u y) =
        (1 / (m : ℝ)) * ∑ x : ι, ∑ y : ι,
          (u x * (Z s x - sampleMean Z x)) * (u y * (Z s y - sampleMean Z y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum (a := 1 / (m : ℝ))]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hswap, sq, Finset.sum_mul_sum]
  rw [hquad]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)

/-- The $l$-truncated Karhunen–Loève expansion
$Z^{(l)}(\mathbf{x}; \omega) = \bar{Z}(\mathbf{x}) + \sum_{\alpha=1}^l \omega_\alpha
\sqrt{\mu^\alpha} f_\alpha(\mathbf{x})$. -/
noncomputable def klTruncatedField {ι : Type*} {l : ℕ} (mean : ι → ℝ)
    (eigvals : Fin l → ℝ) (eigfuncs : Fin l → ι → ℝ) (omega : Fin l → ℝ) (x : ι) : ℝ :=
  mean x + ∑ α : Fin l, omega α * Real.sqrt (eigvals α) * eigfuncs α x

/-- Reconstructed positive log-permeability field $\kappa^{(l)}(\mathbf{x}; \omega) =
\exp(Z^{(l)}(\mathbf{x}; \omega))$. -/
noncomputable def klPermeability {ι : Type*} {l : ℕ} (mean : ι → ℝ)
    (eigvals : Fin l → ℝ) (eigfuncs : Fin l → ι → ℝ) (omega : Fin l → ℝ) (x : ι) : ℝ :=
  Real.exp (klTruncatedField mean eigvals eigfuncs omega x)

/-- Every Karhunen–Loève reconstructed permeability field `klPermeability` is strictly positive
everywhere on the computational domain. -/
theorem klPermeability_pos {ι : Type*} {l : ℕ} (mean : ι → ℝ)
    (eigvals : Fin l → ℝ) (eigfuncs : Fin l → ι → ℝ) (omega : Fin l → ℝ) (x : ι) :
    0 < klPermeability mean eigvals eigfuncs omega x :=
  Real.exp_pos _

end KarhunenLoeve

end Papers.arxiv_2410_06832
