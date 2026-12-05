module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Vasilyeva, "Implicit-Explicit schemes
   for decoupling multicontinuum problems in porous media", arXiv:2404.16576 (v1),
   https://arxiv.org/abs/2404.16576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Papers.arxiv_2404_16576.FineScaleFVM

/-!
# Nonlocal Multicontinuum (NLMC) Multiscale Spatial Approximation

Formalizes the coarse-scale nonlocal multicontinuum (NLMC) constrained-energy-minimization spatial
approximation (Section 2.2) under standard Lean axioms for Maria Vasilyeva, *Implicit-Explicit
schemes for decoupling multicontinuum problems in porous media*, `arXiv:2404.16576v1`:

1. **Local Constrained Energy-Minimizing Basis (`nlmcBasisSystem_existsUnique`,
   `nlmcBasis_strict_energy_minimizer`)**: proves unique solvability and strict constrained
   quadratic-energy minimization for the local oversampled saddle-point basis problem.
2. **Macroscale Coarse-Cell Mean Constraints (`coarseCellVol`, `coarseCellAvg`,
   `IsNLMCBasisProjection`)**: proves exact coarse-cell average reproduction
   `coarseCellAvg ... (Rᵀ *ᵥ u_H) = u_H`, full row rank `R.HasFullRowRank` of the global
   projection matrix `R`, and full row rank `(nlmcProjBlock R a a).HasFullRowRank` of every
   continuum diagonal block `R_{\alpha\alpha}`.
3. **Coarse Coupled Galerkin & Piecewise-Constant NLMC System**: defines `nlmcProjBlock`,
   `nlmcCoarseDiff`, `nlmcCoarseStiffness`, `nlmcGalerkinMassBlock`, `nlmcGalerkinCouplingBlock`,
   `nlmcGalerkinRhsBlock`, `nlmcCoarseMassBlock`, and `nlmcCoarseRhs`, proves the exact block
   decomposition `nlmcCoarseDiff_block`, proves that `nlmcGalerkinRhsBlock` reduces to
   `f_{\alpha, j} |K^\alpha_j|` when the source is piecewise constant on coarse cells, and proves
   symmetry, positive definiteness of `nlmcGalerkinMassBlock` and `nlmcCoarseMass`, and positive
   semidefiniteness of `nlmcCoarseDiff` and `nlmcCoarseStiffness`.

## Main declarations

- Local basis saddle-point problem: `nlmcBasisSystem_existsUnique`,
  `nlmcBasis_strict_energy_minimizer`.
- Coarse-cell averages & Kronecker basis constraints: `coarseCellVol`, `coarseCellAvg`,
  `IsNLMCBasisProjection`, `coarseCellAvg_reconstruct`,
  `hasFullRowRank_of_isNLMCBasisProjection`,
  `hasFullRowRank_nlmcProjBlock_diag_of_isNLMCBasisProjection`.
- NLMC coarse matrices & positivity: `nlmcProjBlock`, `nlmcCoarseDiff`, `nlmcCoarseDiff_block`,
  `nlmcCoarseStiffness`, `nlmcGalerkinMassBlock`, `nlmcGalerkinCouplingBlock`,
  `nlmcGalerkinRhsBlock`, `nlmcGalerkinRhsBlock_eq_of_const_coarse`, `nlmcCoarseMassBlock`,
  `nlmcCoarseMass`, `nlmcCoarseRhs`, `nlmcCoarseDiff_posSemidef`,
  `nlmcCoarseStiffness_posSemidef`, `nlmcGalerkinMassBlock_posDef`,
  `nlmcGalerkinMassBlock_posDef_of_isNLMCBasisProjection`, `nlmcCoarseMass_posDef`.

## Source correspondence

Corresponds to Section 2.2 (lines 283–438) of `paper6.tex`
(`arXiv:2404.16576v1`):
- `\label{eq:basis}`: `nlmcBasisSystem_existsUnique`, `nlmcBasis_strict_energy_minimizer`,
  `IsNLMCBasisProjection`, `coarseCellAvg_reconstruct`,
  `hasFullRowRank_of_isNLMCBasisProjection`,
  `hasFullRowRank_nlmcProjBlock_diag_of_isNLMCBasisProjection`.
- `\label{app-nlmc}`: `nlmcProjBlock`, `nlmcCoarseDiff`, `nlmcCoarseDiff_block`,
  `nlmcCoarseStiffness`, `nlmcGalerkinMassBlock`, `nlmcGalerkinCouplingBlock`,
  `nlmcGalerkinRhsBlock`, `nlmcGalerkinRhsBlock_eq_of_const_coarse`, `nlmcCoarseMassBlock`,
  `nlmcCoarseMass`, `nlmcCoarseRhs`, `nlmcCoarseStiffness_posSemidef`,
  `nlmcGalerkinMassBlock_posDef`, `nlmcCoarseMass_posDef`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2404_16576

/-! ### 1. Local Oversampled Constrained Energy-Minimizing Basis Problem -/

section LocalBasisProblem

/-- Unique solvability of the local constrained energy-minimizing NLMC basis saddle-point system
`[[A_loc, C_locᵀ], [C_loc, 0]] *ᵥ (ψ, μ) = (0, f_c)` when the local fine-grid stiffness matrix
`A_loc` (with zero Dirichlet boundary conditions on `\partial K^+_i`) is positive definite and the
local coarse-cell constraint operator `C_loc` has full row rank. -/
theorem nlmcBasisSystem_existsUnique {n m : Type*} [Fintype n] [Fintype m]
    {A_loc : Matrix n n ℝ} {C_loc : Matrix m n ℝ}
    (hA : A_loc.PosDef) (hC : C_loc.HasFullRowRank) (f_c : m → ℝ) :
    ∃! sol : n ⊕ m → ℝ,
      Matrix.stabilizedSaddleMatrix A_loc C_loc 0 *ᵥ sol = Sum.elim (0 : n → ℝ) f_c :=
  Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef hA Matrix.PosSemidef.zero
    (fun _ hCq _ ↦ hC.transpose_mulVec_eq_zero_iff.mp hCq) (0 : n → ℝ) f_c

/-- Variational characterization of the local NLMC basis problem: if `(ψ, μ)` solves the local
saddle-point system `A_loc *ᵥ ψ + C_locᵀ *ᵥ μ = 0` and `C_loc *ᵥ ψ = f_c`, then `ψ` is the
unique strict minimizer of the local quadratic energy `(1 / 2) φ ⬝ᵥ A_loc *ᵥ φ` among all
functions `φ` satisfying the linear constraint `C_loc *ᵥ φ = f_c`. -/
theorem nlmcBasis_strict_energy_minimizer {n m : Type*} [Fintype n] [Fintype m]
    {A_loc : Matrix n n ℝ} {C_loc : Matrix m n ℝ}
    (hA : A_loc.PosDef) {ψ φ : n → ℝ} {μ : m → ℝ} {f_c : m → ℝ}
    (hstat : A_loc *ᵥ ψ + C_locᵀ *ᵥ μ = 0)
    (hconsψ : C_loc *ᵥ ψ = f_c) (hconsφ : C_loc *ᵥ φ = f_c) (hne : φ ≠ ψ) :
    ψ ⬝ᵥ A_loc *ᵥ ψ < φ ⬝ᵥ A_loc *ᵥ φ := by
  have hd : φ - ψ ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (φ - ψ) ⬝ᵥ A_loc *ᵥ (φ - ψ) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hd
  have hCd : C_loc *ᵥ (φ - ψ) = 0 := by
    rw [Matrix.mulVec_sub, hconsφ, hconsψ, sub_self]
  have horth : (φ - ψ) ⬝ᵥ A_loc *ᵥ ψ = 0 := by
    have hmul : A_loc *ᵥ ψ = -(C_locᵀ *ᵥ μ) := eq_neg_of_add_eq_zero_left hstat
    calc (φ - ψ) ⬝ᵥ A_loc *ᵥ ψ
        = (φ - ψ) ⬝ᵥ (-(C_locᵀ *ᵥ μ)) := by rw [hmul]
      _ = -((φ - ψ) ⬝ᵥ C_locᵀ *ᵥ μ) := dotProduct_neg _ _
      _ = -((C_loc *ᵥ (φ - ψ)) ⬝ᵥ μ) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [hCd, zero_dotProduct, neg_zero]
  have hsym : ψ ⬝ᵥ A_loc *ᵥ (φ - ψ) = (φ - ψ) ⬝ᵥ A_loc *ᵥ ψ := by
    have hAsym : A_loc.IsSymm := by simpa using hA.isHermitian
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, dotProduct_comm]
  have hexp : φ ⬝ᵥ A_loc *ᵥ φ =
      ψ ⬝ᵥ A_loc *ᵥ ψ + 2 * ((φ - ψ) ⬝ᵥ A_loc *ᵥ ψ) + (φ - ψ) ⬝ᵥ A_loc *ᵥ (φ - ψ) := by
    have hφ : φ = ψ + (φ - ψ) := by abel
    conv_lhs => rw [hφ]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
    ring
  rw [horth, mul_zero, add_zero] at hexp
  linarith

end LocalBasisProblem

/-! ### 2. Coarse-Cell Averages, Kronecker Constraints, and Coarse Operators -/

section CoarseOperators

section CoarseDefs

variable {α : Type*} {ι : α → Type*} {κ : α → Type*}

/-- Block entry `(a, b)` of the NLMC projection matrix `R`, with rows indexed by coarse cells
`κ a` and columns by fine cells `ι b`. -/
def nlmcProjBlock (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) : Matrix (κ a) (ι b) ℝ :=
  R.submatrix (Sigma.mk a) (Sigma.mk b)

/-- Definitional unfolding of `nlmcProjBlock`. -/
theorem nlmcProjBlock_def (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) :
    nlmcProjBlock R a b = R.submatrix (Sigma.mk a) (Sigma.mk b) := by rfl

@[simp, grind =]
theorem nlmcProjBlock_apply (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) (i : κ a) (j : ι b) :
    nlmcProjBlock R a b i j = R ⟨a, i⟩ ⟨b, j⟩ := by rfl

/-- Coarse-cell-averaged mass block `M^H_\alpha = \mathrm{diag}(c_{\alpha, i} |K^\alpha_i|)`
under piecewise-constant coarse properties `c_{\alpha, i}`. -/
def nlmcCoarseMassBlock (c_H vol_H : ∀ b, κ b → ℝ) (a : α) :
    Matrix (κ a) (κ a) ℝ := by
  classical
  exact Matrix.diagonal fun i ↦ c_H a i * vol_H a i

/-- Diagonal formula for `nlmcCoarseMassBlock` over a decidable coarse-cell index type. -/
theorem nlmcCoarseMassBlock_def (c_H vol_H : ∀ b, κ b → ℝ) (a : α) [DecidableEq (κ a)] :
    nlmcCoarseMassBlock c_H vol_H a = Matrix.diagonal fun i ↦ c_H a i * vol_H a i := by
  dsimp only [nlmcCoarseMassBlock]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [@Matrix.diagonal_apply_eq (κ a) ℝ (Classical.decEq (κ a)) _ _ i, Matrix.diagonal_apply_eq]
  · rw [@Matrix.diagonal_apply_ne (κ a) ℝ (Classical.decEq (κ a)) _ _ i j hij,
      Matrix.diagonal_apply_ne _ hij]

@[simp, grind =]
theorem nlmcCoarseMassBlock_apply_same (c_H vol_H : ∀ b, κ b → ℝ) (a : α) (i : κ a) :
    nlmcCoarseMassBlock c_H vol_H a i i = c_H a i * vol_H a i := by
  classical
  dsimp only [nlmcCoarseMassBlock]
  rw [Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem nlmcCoarseMassBlock_apply_ne (c_H vol_H : ∀ b, κ b → ℝ) (a : α) {i j : κ a}
    (hij : i ≠ j) :
    nlmcCoarseMassBlock c_H vol_H a i j = 0 := by
  classical
  dsimp only [nlmcCoarseMassBlock]
  rw [Matrix.diagonal_apply_ne _ hij]

/-- Global block-diagonal NLMC coarse mass matrix `M^H = \mathrm{blockDiag}(M^H_\alpha)`. -/
def nlmcCoarseMass (c_H vol_H : ∀ a, κ a → ℝ) : Matrix (Σ a, κ a) (Σ a, κ a) ℝ := by
  classical
  exact Matrix.blockDiagonal' (nlmcCoarseMassBlock c_H vol_H)

@[simp, grind =]
theorem nlmcCoarseMass_apply_eq (c_H vol_H : ∀ a, κ a → ℝ) (a : α) (i j : κ a) :
    nlmcCoarseMass c_H vol_H ⟨a, i⟩ ⟨a, j⟩ = nlmcCoarseMassBlock c_H vol_H a i j := by
  classical
  dsimp only [nlmcCoarseMass]
  rw [Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem nlmcCoarseMass_apply_ne (c_H vol_H : ∀ a, κ a → ℝ) {a b : α} (hab : a ≠ b)
    (i : κ a) (j : κ b) :
    nlmcCoarseMass c_H vol_H ⟨a, i⟩ ⟨b, j⟩ = 0 := by
  classical
  dsimp only [nlmcCoarseMass]
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Block-diagonal formula for `nlmcCoarseMass` over a decidable continuum index type. -/
theorem nlmcCoarseMass_def [DecidableEq α] (c_H vol_H : ∀ a, κ a → ℝ) :
    nlmcCoarseMass c_H vol_H = Matrix.blockDiagonal' (nlmcCoarseMassBlock c_H vol_H) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    rw [Matrix.blockDiagonal'_apply_eq]
    exact nlmcCoarseMass_apply_eq c_H vol_H a i j
  · rw [nlmcCoarseMass_apply_ne c_H vol_H hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Coarse right-hand side vector `F^H` with `(F^H)_{\alpha, j} = f_{\alpha, j} |K^\alpha_j|` under
piecewise-constant coarse sources `f_H`. -/
def nlmcCoarseRhs (f_H vol_H : ∀ a, κ a → ℝ) : (Σ a, κ a) → ℝ :=
  fun ⟨a, j⟩ ↦ f_H a j * vol_H a j

/-- Definitional unfolding of `nlmcCoarseRhs`. -/
theorem nlmcCoarseRhs_def (f_H vol_H : ∀ a, κ a → ℝ) :
    nlmcCoarseRhs f_H vol_H = fun ⟨a, j⟩ ↦ f_H a j * vol_H a j := by rfl

@[simp, grind =]
theorem nlmcCoarseRhs_apply (f_H vol_H : ∀ a, κ a → ℝ) (a : α) (j : κ a) :
    nlmcCoarseRhs f_H vol_H ⟨a, j⟩ = f_H a j * vol_H a j := by rfl

/-- `nlmcCoarseMassBlock c_H vol_H a` is positive definite whenever `0 < c_H a i` and
`0 < vol_H a i` for all coarse cells `i : κ a`. -/
theorem nlmcCoarseMassBlock_posDef (a : α) [Finite (κ a)] {c_H vol_H : ∀ b, κ b → ℝ}
    (hc : ∀ b i, 0 < c_H b i) (hvol : ∀ b i, 0 < vol_H b i) :
    (nlmcCoarseMassBlock c_H vol_H a).PosDef := by
  classical
  cases nonempty_fintype (κ a)
  rw [nlmcCoarseMassBlock_def, Matrix.posDef_diagonal_iff]
  intro i
  exact mul_pos (hc a i) (hvol a i)

/-- Global NLMC coarse mass matrix `nlmcCoarseMass c_H vol_H` is positive definite whenever
`0 < c_H a i` and `0 < vol_H a i`. -/
theorem nlmcCoarseMass_posDef [Finite α] [∀ a, Finite (κ a)]
    {c_H vol_H : ∀ a, κ a → ℝ} (hc : ∀ a i, 0 < c_H a i) (hvol : ∀ a i, 0 < vol_H a i) :
    (nlmcCoarseMass c_H vol_H).PosDef := by
  classical
  cases nonempty_fintype α
  have : ∀ a, Fintype (κ a) := fun a ↦ Fintype.ofFinite (κ a)
  rw [nlmcCoarseMass_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.blockDiagonal'_transpose]
    congr 1
    ext a i j
    exact (nlmcCoarseMassBlock_posDef a hc hvol).isHermitian.apply i j
  · have hx_ne : ∃ a i, x ⟨a, i⟩ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun ⟨a, i⟩ ↦ h a i)
    obtain ⟨a₀, i₀, hne⟩ := hx_ne
    have hdiag : ∀ (a : α) (i : κ a),
        star x ⟨a, i⟩ * ((Matrix.blockDiagonal' (nlmcCoarseMassBlock c_H vol_H) *ᵥ x) ⟨a, i⟩) =
          c_H a i * vol_H a i * (x ⟨a, i⟩) ^ 2 := fun a i ↦ by
      have hMx : (Matrix.blockDiagonal' (nlmcCoarseMassBlock c_H vol_H) *ᵥ x) ⟨a, i⟩ =
          c_H a i * vol_H a i * x ⟨a, i⟩ := by
        rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
          Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single i]
          · rw [Matrix.blockDiagonal'_apply_eq, nlmcCoarseMassBlock_apply_same]
          · intro j _ hji
            rw [Matrix.blockDiagonal'_apply_eq,
              nlmcCoarseMassBlock_apply_ne c_H vol_H a hji.symm, zero_mul]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        · intro b _ hba
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hba.symm, zero_mul]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      rw [star_trivial, hMx]
      ring
    rw [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    simp_rw [hdiag]
    refine Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
      ⟨a₀, Finset.mem_univ a₀, Finset.sum_pos' (fun i _ ↦ ?_)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
    · exact mul_nonneg (mul_pos (hc a i) (hvol a i)).le (sq_nonneg _)
    · exact mul_nonneg (mul_pos (hc a₀ i) (hvol a₀ i)).le (sq_nonneg _)
    · exact mul_pos (mul_pos (hc a₀ i₀) (hvol a₀ i₀)) (sq_pos_of_ne_zero hne)

/-- Coarse-cell volume `|K^\alpha_j|` obtained by summing the volumes of all fine cells assigned
to coarse cell `j : κ a` under `coarseOf a : ι a → κ a`. -/
def coarseCellVol (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) (a : α) [Finite (ι a)] (j : κ a) : ℝ := by
  classical
  have := Fintype.ofFinite (ι a)
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j), mesh.cellVol a i

/-- Explicit sum formula for `coarseCellVol` over a decidable coarse-cell index type. -/
theorem coarseCellVol_def (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) (a : α) [Fintype (ι a)] [DecidableEq (κ a)] (j : κ a) :
    coarseCellVol mesh coarseOf a j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j), mesh.cellVol a i := by
  dsimp only [coarseCellVol]
  convert rfl

/-- Under `IsAdmissibleFVMMesh mesh` and surjectivity of `coarseOf a`, every coarse cell has
strictly positive volume `0 < coarseCellVol mesh coarseOf a j`. -/
theorem coarseCellVol_pos (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    (coarseOf : ∀ a, ι a → κ a)
    (a : α) [Finite (ι a)] (hsurj : Function.Surjective (coarseOf a)) (j : κ a) :
    0 < coarseCellVol mesh coarseOf a j := by
  classical
  cases nonempty_fintype (ι a)
  obtain ⟨i₀, hi₀⟩ := hsurj j
  rw [coarseCellVol_def]
  refine Finset.sum_pos' (fun i _ ↦ (IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a i).le)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩,
      IsAdmissibleFVMMesh.cellVol_pos (mesh := mesh) a i₀⟩

/-- Coarse-cell volume-weighted average operator mapping a fine vector `u_h` on `(Σ a, ι a)` to
its continuum-wise cell averages `(1 / |K^\beta_j|) \sum_{i \in K^\beta_j} |\varsigma^\beta_i|
u_{h, \beta, i}` on `(Σ a, κ a)`. -/
def coarseCellAvg (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) [∀ a, Finite (ι a)]
    (u_h : (Σ a, ι a) → ℝ) : (Σ a, κ a) → ℝ :=
  fun ⟨b, j⟩ ↦ by
    classical
    have := Fintype.ofFinite (ι b)
    exact (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf b i = j),
      mesh.cellVol b i * u_h ⟨b, i⟩) / coarseCellVol mesh coarseOf b j

/-- Explicit formula for `coarseCellAvg` over a decidable coarse-cell index type. -/
theorem coarseCellAvg_def (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a) [∀ a, Finite (ι a)]
    (u_h : (Σ a, ι a) → ℝ) (b : α) [Fintype (ι b)] [DecidableEq (κ b)] (j : κ b) :
    coarseCellAvg mesh coarseOf u_h ⟨b, j⟩ =
      (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf b i = j),
        mesh.cellVol b i * u_h ⟨b, i⟩) / coarseCellVol mesh coarseOf b j := by
  dsimp only [coarseCellAvg]
  congr 1
  convert rfl

/-- **NLMC Kronecker-Delta Mean Property**: each row `x = ⟨a, i_c⟩` of the projection matrix `R`
(whose row is the multiscale basis function `\psi^{i_c, a}`) has volume-weighted coarse-cell mean
`1` on `y = x` (`b = a` and `j_c = i_c`) and `0` on every other coarse degree of freedom `y ≠ x`. -/
def IsNLMCBasisProjection [∀ a, Finite (ι a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) : Prop :=
  ∀ x y : Σ a, κ a,
    (x = y → coarseCellAvg mesh coarseOf (R x) y = 1) ∧
    (x ≠ y → coarseCellAvg mesh coarseOf (R x) y = 0)

/-- Definitional unfolding of `IsNLMCBasisProjection`. -/
theorem isNLMCBasisProjection_def [∀ a, Finite (ι a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    IsNLMCBasisProjection mesh coarseOf R ↔
      ∀ x y : Σ a, κ a,
        (x = y → coarseCellAvg mesh coarseOf (R x) y = 1) ∧
        (x ≠ y → coarseCellAvg mesh coarseOf (R x) y = 0) := by rfl

@[simp, grind =]
theorem isNLMCBasisProjection_iff [∀ a, Finite (ι a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ} :
    IsNLMCBasisProjection mesh coarseOf R ↔
      ∀ x y : Σ a, κ a,
        (x = y → coarseCellAvg mesh coarseOf (R x) y = 1) ∧
        (x ≠ y → coarseCellAvg mesh coarseOf (R x) y = 0) := by rfl

/-- Kronecker-delta `if` evaluation of `coarseCellAvg mesh coarseOf (R x) y` under
`IsNLMCBasisProjection`. -/
theorem IsNLMCBasisProjection.coarseCellAvg_eq [∀ a, Finite (ι a)]
    {mesh : FVMMulticontinuumMesh α ι} {coarseOf : ∀ a, ι a → κ a}
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R)
    [DecidableEq (Σ a, κ a)] (x y : Σ a, κ a) :
    coarseCellAvg mesh coarseOf (R x) y = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    exact (hR y y).1 rfl
  · simp only [hxy, ↓reduceIte]
    exact (hR x y).2 hxy

private lemma coarseCellAvg_sum_const [∀ a, Finite (ι a)]
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    {γ : Type*} (s : Finset γ) (c : γ → ℝ)
    (v : γ → (Σ a, ι a) → ℝ) (b : α) (j_c : κ b) :
    coarseCellAvg mesh coarseOf (fun x ↦ ∑ g ∈ s, c g * v g x) ⟨b, j_c⟩ =
      ∑ g ∈ s, c g * coarseCellAvg mesh coarseOf (v g) ⟨b, j_c⟩ := by
  classical
  have : ∀ a, Fintype (ι a) := fun a ↦ Fintype.ofFinite (ι a)
  simp only [coarseCellAvg_def]
  have hnum : (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf b i = j_c),
        mesh.cellVol b i * ∑ g ∈ s, c g * v g ⟨b, i⟩) =
      ∑ g ∈ s, c g * ∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf b i = j_c),
        mesh.cellVol b i * v g ⟨b, i⟩ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ ↦ by rw [mul_div_assoc]

end CoarseDefs

section CoarseReconstructAndGalerkin

/-- **Exact Coarse-Cell Average Reproduction**: for any coarse coefficient vector `u_H`,
the fine-scale NLMC reconstruction `Rᵀ *ᵥ u_H` reproduces `u_H` identically on every coarse cell
`K^\beta_j`: `coarseCellAvg mesh coarseOf (Rᵀ *ᵥ u_H) = u_H`. -/
theorem coarseCellAvg_reconstruct {α : Type*} [Fintype α]
    {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*} [∀ a, Fintype (κ a)]
    (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) (u_H : (Σ a, κ a) → ℝ) :
    coarseCellAvg mesh coarseOf (Rᵀ *ᵥ u_H) = u_H := by
  ext ⟨b, j_c⟩
  have hvec : Rᵀ *ᵥ u_H =
      fun x ↦ ∑ y : Σ a, κ a, u_H y * R y x := by
    ext x
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.transpose_apply, mul_comm]
  rw [hvec, coarseCellAvg_sum_const (mesh := mesh) (coarseOf := coarseOf)
    (s := (Finset.univ : Finset (Σ a, κ a))) (c := u_H) (v := fun y x ↦ R y x)]
  rw [Finset.sum_eq_single (⟨b, j_c⟩ : Σ a, κ a)]
  · rw [(hR ⟨b, j_c⟩ ⟨b, j_c⟩).1 rfl, mul_one]
  · intro y _ hy
    rw [(hR y ⟨b, j_c⟩).2 hy, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Full Row Rank of the NLMC Projection Matrix `R`**: because `coarseCellAvg` is a left
inverse to `Rᵀ.mulVec`, `Rᵀ.mulVec` is injective and hence `R.HasFullRowRank`. -/
theorem hasFullRowRank_of_isNLMCBasisProjection {α : Type*} [Fintype α]
    {ι : α → Type*} [∀ a, Fintype (ι a)]
    {κ : α → Type*} [∀ a, Finite (κ a)]
    (mesh : FVMMulticontinuumMesh α ι)
    (coarseOf : ∀ a, ι a → κ a)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) :
    R.HasFullRowRank := by
  have : ∀ a, Fintype (κ a) := fun a ↦ Fintype.ofFinite (κ a)
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro u₁ u₂ hu
  have h1 := coarseCellAvg_reconstruct mesh coarseOf hR u₁
  have h2 := coarseCellAvg_reconstruct mesh coarseOf hR u₂
  rw [hu] at h1
  exact h1.symm.trans h2

/-- **Full Row Rank of Each Diagonal Continuum Block `R_{\alpha\alpha}`**: because `coarseCellAvg`
on continuum `a` depends only on `nlmcProjBlock R a a`, `IsNLMCBasisProjection` implies
`(nlmcProjBlock R a a).HasFullRowRank` for every continuum `a : α` even when `R` has non-zero
inter-continuum blocks. -/
theorem hasFullRowRank_nlmcProjBlock_diag_of_isNLMCBasisProjection
    {α : Type*} {ι : α → Type*} [∀ b, Finite (ι b)] {κ : α → Type*}
    (mesh : FVMMulticontinuumMesh α ι) (coarseOf : ∀ a, ι a → κ a)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) (a : α) [Fintype (ι a)] [Finite (κ a)] :
    (nlmcProjBlock R a a).HasFullRowRank := by
  classical
  cases nonempty_fintype (κ a)
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro v₁ v₂ hv
  ext j_c
  let avg_a : (ι a → ℝ) → ℝ := fun w ↦
    (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j_c), mesh.cellVol a i * w i) /
      coarseCellVol mesh coarseOf a j_c
  have havg_R (i_c : κ a) :
      avg_a (nlmcProjBlock R a a i_c) = coarseCellAvg mesh coarseOf (R ⟨a, i_c⟩) ⟨a, j_c⟩ := by
    rw [coarseCellAvg_def]
    simp only [avg_a, nlmcProjBlock_apply]
  have hexp (v : κ a → ℝ) : avg_a ((nlmcProjBlock R a a)ᵀ *ᵥ v) = v j_c := by
    have hmul : (nlmcProjBlock R a a)ᵀ *ᵥ v =
        fun i ↦ ∑ i_c : κ a, v i_c * nlmcProjBlock R a a i_c i := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i_c _ ↦ by rw [Matrix.transpose_apply, mul_comm]
    dsimp only [avg_a]
    rw [hmul]
    have hnum : (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j_c),
          mesh.cellVol a i * ∑ i_c : κ a, v i_c * nlmcProjBlock R a a i_c i) =
        ∑ i_c : κ a, v i_c * ∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j_c),
          mesh.cellVol a i * nlmcProjBlock R a a i_c i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i_c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnum, Finset.sum_div]
    have hterm (i_c : κ a) :
        v i_c * (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = j_c),
            mesh.cellVol a i * nlmcProjBlock R a a i_c i) /
            coarseCellVol mesh coarseOf a j_c =
          v i_c * coarseCellAvg mesh coarseOf (R ⟨a, i_c⟩) ⟨a, j_c⟩ := by
      rw [mul_div_assoc, ← havg_R i_c]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j_c]
    · rw [(hR ⟨a, j_c⟩ ⟨a, j_c⟩).1 rfl, mul_one]
    · intro i_c _ hij
      have hne : (⟨a, i_c⟩ : Σ c, κ c) ≠ ⟨a, j_c⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
      rw [(hR ⟨a, i_c⟩ ⟨a, j_c⟩).2 hne, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j_c) hj
  have h1 := hexp v₁
  have h2 := hexp v₂
  rw [hv] at h1
  exact h1.symm.trans h2

end CoarseReconstructAndGalerkin

private lemma sum_sigma_eq_sum_univ_sum' {α' : Type*} [Fintype α']
    {ι' : α' → Type*} [∀ a, Fintype (ι' a)] {β : Type*}
    [AddCommMonoid β] (f : (Σ a, ι' a) → β) :
    ∑ x : Σ a, ι' a, f x = ∑ a : α', ∑ j : ι' a, f ⟨a, j⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

section CoarseGalerkinOps

/-- NLMC coarse diffusion operator `D^H = R D^h R^T`. -/
def nlmcCoarseDiff {α : Type*} [Finite α] {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*} (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    Matrix (Σ a, κ a) (Σ a, κ a) ℝ := by
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  exact R * fvmDiff mesh * Rᵀ

/-- Formula for `nlmcCoarseDiff` over `Fintype` index families. -/
theorem nlmcCoarseDiff_def {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Fintype (ι a)]
    {κ : α → Type*} (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    nlmcCoarseDiff mesh R = R * fvmDiff mesh * Rᵀ := by
  dsimp only [nlmcCoarseDiff]
  convert rfl

/-- Exact block formula `D^H_{ab} = \sum_\gamma R_{a\gamma} D^h_\gamma R_{b\gamma}^T`. -/
theorem nlmcCoarseDiff_block {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Fintype (ι a)]
    {κ : α → Type*} (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) :
    (nlmcCoarseDiff mesh R).submatrix (Sigma.mk a) (Sigma.mk b) =
      ∑ c : α, nlmcProjBlock R a c * fvmDiffBlock mesh c * (nlmcProjBlock R b c)ᵀ := by
  classical
  ext i j
  simp only [nlmcCoarseDiff_def, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.transpose_apply, nlmcProjBlock_apply]
  rw [sum_sigma_eq_sum_univ_sum']
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (∑ x : Σ d, ι d, R ⟨a, i⟩ x * fvmDiff mesh x ⟨c, k⟩) =
      ∑ l : ι c, R ⟨a, i⟩ ⟨c, l⟩ * fvmDiffBlock mesh c l k := by
    rw [sum_sigma_eq_sum_univ_sum', Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fvmDiff_apply_eq]
    · intro d _ hdc
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [fvmDiff_apply_ne mesh hdc, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rw [hinner]

/-- NLMC coarse stiffness matrix `A^H = R A^h R^T`. -/
def nlmcCoarseStiffness {α : Type*} [Finite α] {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*} (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    Matrix (Σ a, κ a) (Σ a, κ a) ℝ := by
  have := Fintype.ofFinite α
  have := fun a ↦ Fintype.ofFinite (ι a)
  exact R * fvmStiffness mesh * Rᵀ

/-- Formula for `nlmcCoarseStiffness` over `Fintype` index families. -/
theorem nlmcCoarseStiffness_def {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Fintype (ι a)]
    {κ : α → Type*} (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    nlmcCoarseStiffness mesh R = R * fvmStiffness mesh * Rᵀ := by
  dsimp only [nlmcCoarseStiffness]
  convert rfl

/-- When `R` is block-diagonal (`R_{a b} = 0` for `a ≠ b`), the off-diagonal `(a, b)` block of
`nlmcCoarseStiffness mesh R` equals `-R_{aa} Q^h_{ab} R_{bb}^T`. -/
theorem nlmcCoarseStiffness_submatrix_ne_of_blockDiag {α : Type*} [Finite α]
    {ι : α → Type*} [∀ a, Fintype (ι a)] {κ : α → Type*}
    (mesh : FVMMulticontinuumMesh α ι)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR_diag : ∀ a b (i : κ a) (j : ι b), a ≠ b → R ⟨a, i⟩ ⟨b, j⟩ = 0)
    {a b : α} (hab : a ≠ b) :
    (nlmcCoarseStiffness mesh R).submatrix (Sigma.mk a) (Sigma.mk b) =
      -(nlmcProjBlock R a a * fvmCouplingBlock mesh a b * (nlmcProjBlock R b b)ᵀ) := by
  classical
  cases nonempty_fintype α
  ext i j
  simp only [nlmcCoarseStiffness_def, Matrix.submatrix_apply, Matrix.neg_apply,
    Matrix.mul_apply, Matrix.transpose_apply, nlmcProjBlock_apply]
  rw [sum_sigma_eq_sum_univ_sum', Finset.sum_eq_single b]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : (∑ x : Σ c, ι c, R ⟨a, i⟩ x * fvmStiffness mesh x ⟨b, l⟩) =
        -(∑ k : ι a, R ⟨a, i⟩ ⟨a, k⟩ * fvmCouplingBlock mesh a b k l) := by
      rw [sum_sigma_eq_sum_univ_sum', Finset.sum_eq_single a, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fvmStiffness_def, Matrix.add_apply, fvmDiff_apply_ne mesh hab, zero_add,
          fvmCoupling_apply_ne mesh hab, fvmCouplingBlock_apply]
        ring
      · intro c _ hca
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hR_diag a c i k (Ne.symm hca), zero_mul]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hinner]
    ring
  · intro c _ hcb
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hR_diag b c j l (Ne.symm hcb), mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end CoarseGalerkinOps

section CoarseGalerkinBlocks

variable {α : Type*} {ι : α → Type*} {κ : α → Type*}

/-- Galerkin-projected NLMC mass block `M^H_\alpha = R_{\alpha\alpha} M^h_\alpha
R_{\alpha\alpha}^T`. -/
def nlmcGalerkinMassBlock (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a : α) [Finite (ι a)] :
    Matrix (κ a) (κ a) ℝ := by
  have := Fintype.ofFinite (ι a)
  exact nlmcProjBlock R a a * fvmMassBlock mesh a * (nlmcProjBlock R a a)ᵀ

/-- Formula for `nlmcGalerkinMassBlock` over a `Fintype` fine-cell index type. -/
theorem nlmcGalerkinMassBlock_def (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a : α) [Fintype (ι a)] :
    nlmcGalerkinMassBlock mesh R a =
      nlmcProjBlock R a a * fvmMassBlock mesh a * (nlmcProjBlock R a a)ᵀ := by
  dsimp only [nlmcGalerkinMassBlock]
  convert rfl

/-- Galerkin-projected NLMC inter-continuum coupling block `Q^H_{\alpha\beta} =
R_{\alpha\alpha} Q^h_{\alpha\beta} R_{\beta\beta}^T`. -/
def nlmcGalerkinCouplingBlock (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) [Finite (ι a)] [Finite (ι b)] :
    Matrix (κ a) (κ b) ℝ := by
  have := Fintype.ofFinite (ι a)
  have := Fintype.ofFinite (ι b)
  exact nlmcProjBlock R a a * fvmCouplingBlock mesh a b * (nlmcProjBlock R b b)ᵀ

/-- Formula for `nlmcGalerkinCouplingBlock` over `Fintype` fine-cell index types. -/
theorem nlmcGalerkinCouplingBlock_def (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a b : α) [Fintype (ι a)] [Fintype (ι b)] :
    nlmcGalerkinCouplingBlock mesh R a b =
      nlmcProjBlock R a a * fvmCouplingBlock mesh a b * (nlmcProjBlock R b b)ᵀ := by
  dsimp only [nlmcGalerkinCouplingBlock]
  convert rfl

/-- Galerkin-projected NLMC coarse right-hand side block `F^H_\alpha = R_{\alpha\alpha} F^h_\alpha`.
-/
def nlmcGalerkinRhsBlock (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a : α) [Finite (ι a)] :
    κ a → ℝ := by
  have := Fintype.ofFinite (ι a)
  exact nlmcProjBlock R a a *ᵥ fun i ↦ fvmRhs mesh ⟨a, i⟩

/-- Formula for `nlmcGalerkinRhsBlock` over a `Fintype` fine-cell index type. -/
theorem nlmcGalerkinRhsBlock_def (mesh : FVMMulticontinuumMesh α ι)
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) (a : α) [Fintype (ι a)] :
    nlmcGalerkinRhsBlock mesh R a =
      nlmcProjBlock R a a *ᵥ fun i ↦ fvmRhs mesh ⟨a, i⟩ := by
  dsimp only [nlmcGalerkinRhsBlock]
  convert rfl

/-- **Piecewise-Constant Coarse RHS Reduction**: when `mesh.src a i = f_H a (coarseOf a i)` is
piecewise constant on each coarse cell `K^\alpha_j` (with positive coarse-cell volumes) and `R`
satisfies `IsNLMCBasisProjection`, the Galerkin coarse right-hand side `F^H_\alpha =
R_{\alpha\alpha} F^h_\alpha` equals `f_H a j * |K^\alpha_j|` directly on the coarse grid. -/
theorem nlmcGalerkinRhsBlock_eq_of_const_coarse [∀ b, Finite (ι b)]
    (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    (coarseOf : ∀ b, ι b → κ b)
    {R : Matrix (Σ b, κ b) (Σ b, ι b) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R)
    (a : α) [Finite (κ a)]
    (hsurj : Function.Surjective (coarseOf a))
    {f_H : κ a → ℝ} (hsrc : ∀ i : ι a, mesh.src a i = f_H (coarseOf a i)) (j : κ a) :
    nlmcGalerkinRhsBlock mesh R a j = f_H j * coarseCellVol mesh coarseOf a j := by
  classical
  cases nonempty_fintype (ι a)
  cases nonempty_fintype (κ a)
  rw [nlmcGalerkinRhsBlock_def, Matrix.mulVec, dotProduct]
  have hpart : (∑ i : ι a, nlmcProjBlock R a a j i * fvmRhs mesh ⟨a, i⟩) =
      ∑ k : κ a, f_H k * ∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = k),
        mesh.cellVol a i * R ⟨a, j⟩ ⟨a, i⟩ := by
    have hrewrite : (∑ i : ι a, nlmcProjBlock R a a j i * fvmRhs mesh ⟨a, i⟩) =
        ∑ i : ι a, f_H (coarseOf a i) * (mesh.cellVol a i * R ⟨a, j⟩ ⟨a, i⟩) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nlmcProjBlock_apply, fvmRhs_apply, hsrc i]
      ring
    rw [hrewrite, ← Finset.sum_fiberwise_of_maps_to (g := coarseOf a)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  rw [hpart]
  have hterm (k : κ a) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ coarseOf a i = k),
        mesh.cellVol a i * R ⟨a, j⟩ ⟨a, i⟩) =
      coarseCellAvg mesh coarseOf (R ⟨a, j⟩) ⟨a, k⟩ * coarseCellVol mesh coarseOf a k := by
    have hvol_ne : coarseCellVol mesh coarseOf a k ≠ 0 :=
      (coarseCellVol_pos mesh coarseOf a hsurj k).ne'
    rw [coarseCellAvg_def, div_mul_cancel₀ _ hvol_ne]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · rw [(hR ⟨a, j⟩ ⟨a, j⟩).1 rfl, one_mul]
  · intro k _ hkj
    have hne : (⟨a, j⟩ : Σ b, κ b) ≠ ⟨a, k⟩ :=
      fun h ↦ hkj (eq_of_heq (Sigma.mk.inj h).2).symm
    rw [(hR ⟨a, j⟩ ⟨a, k⟩).2 hne, zero_mul, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end CoarseGalerkinBlocks

section CoarsePositivity

/-- Under `IsAdmissibleFVMMesh mesh`, `nlmcCoarseDiff mesh R` is symmetric and positive
semidefinite for any projection matrix `R`. -/
theorem nlmcCoarseDiff_posSemidef {α : Type*} [Finite α]
    {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*} [Finite (Σ a, κ a)]
    (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    (nlmcCoarseDiff mesh R).PosSemidef := by
  cases nonempty_fintype α
  have : ∀ a, Fintype (ι a) := fun a ↦ Fintype.ofFinite (ι a)
  cases nonempty_fintype (Σ a, κ a)
  simpa only [nlmcCoarseDiff_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (fvmDiff_posSemidef mesh).mul_mul_conjTranspose_same R

/-- Under `IsAdmissibleFVMMesh mesh`, `nlmcCoarseStiffness mesh R = R A^h R^T` is symmetric and
positive semidefinite for any projection matrix `R`. -/
theorem nlmcCoarseStiffness_posSemidef {α : Type*} [Finite α]
    {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*} [Finite (Σ a, κ a)]
    (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    (R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ) :
    (nlmcCoarseStiffness mesh R).PosSemidef := by
  cases nonempty_fintype α
  have : ∀ a, Fintype (ι a) := fun a ↦ Fintype.ofFinite (ι a)
  cases nonempty_fintype (Σ a, κ a)
  simpa only [nlmcCoarseStiffness_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (fvmStiffness_posSemidef mesh).mul_mul_conjTranspose_same R

/-- Under `IsAdmissibleFVMMesh mesh`, if the diagonal projection block `nlmcProjBlock R a a` has
full row rank, then `nlmcGalerkinMassBlock mesh R a` is positive definite
(`M^H_\alpha = (M^H_\alpha)^T > 0`). -/
theorem nlmcGalerkinMassBlock_posDef {α : Type*}
    {ι : α → Type*} {κ : α → Type*}
    (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ} (a : α)
    [Fintype (ι a)] [Finite (κ a)]
    (hRa : (nlmcProjBlock R a a).HasFullRowRank) :
    (nlmcGalerkinMassBlock mesh R a).PosDef := by
  cases nonempty_fintype (κ a)
  rw [nlmcGalerkinMassBlock_def]
  exact hRa.posDef_mul_mul_transpose (fvmMassBlock_posDef mesh a)

/-- Under `IsAdmissibleFVMMesh mesh` and `IsNLMCBasisProjection mesh coarseOf R`, every continuum
Galerkin mass block `nlmcGalerkinMassBlock mesh R a` is positive definite unconditionally. -/
theorem nlmcGalerkinMassBlock_posDef_of_isNLMCBasisProjection {α : Type*}
    {ι : α → Type*} [∀ a, Finite (ι a)]
    {κ : α → Type*}
    (mesh : FVMMulticontinuumMesh α ι) [IsAdmissibleFVMMesh mesh]
    (coarseOf : ∀ a, ι a → κ a)
    {R : Matrix (Σ a, κ a) (Σ a, ι a) ℝ}
    (hR : IsNLMCBasisProjection mesh coarseOf R) (a : α) [Finite (κ a)] :
    (nlmcGalerkinMassBlock mesh R a).PosDef := by
  cases nonempty_fintype (ι a)
  exact nlmcGalerkinMassBlock_posDef mesh a
    (hasFullRowRank_nlmcProjBlock_diag_of_isNLMCBasisProjection mesh coarseOf hR a)

end CoarsePositivity

end CoarseOperators

end Papers.arxiv_2404_16576
