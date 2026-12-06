module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "On the generalization
   ability of coarse-grained molecular dynamics models for non-equilibrium processes",
   arXiv:2409.11519 (v1), https://arxiv.org/abs/2409.11519. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry-Preserving Free Energy, Memory Kernel, Newton's Third Law, and Lyapunov Stability

Formalizes the symmetry-preserving free energy and memory-kernel constructions, Newton's third
law for coarse-grained forces, and the Lyapunov dissipation condition from Sections 2.3 and 2.4
of Lyu and Lei (`arXiv:2409.11519v1`).

## Main declarations

- `Papers.arxiv_2409_11519.radialCutoff`: piecewise smooth radial cutoff $s(r)$ distinguishing
  intra- and inter-molecular interactions, with boundary continuity at $r_{cs}$ and $r_c$.
- `Papers.arxiv_2409_11519.localEnvFeature`, `Papers.arxiv_2409_11519.totalFreeEnergy`:
  symmetry-preserving local environment descriptor $\mathbf{D}(\tilde{\mathbf{Q}}_\mu)$ and
  extensive free energy $U(\mathbf{Q})$.
- `Papers.arxiv_2409_11519.totalFreeEnergy_translate`,
  `Papers.arxiv_2409_11519.totalFreeEnergy_rotate_so3`,
  `Papers.arxiv_2409_11519.totalFreeEnergy_permute_molecules`: invariance of $U(\mathbf{Q})$
  under spatial translations, $\mathrm{SO}(3)$ rotations, and molecular index permutations.
- `Papers.arxiv_2409_11519.offDiagFrictionBlock`, `Papers.arxiv_2409_11519.frictionTensor`:
  state-dependent friction tensor $\boldsymbol{\Xi}(\mathbf{Q})$ satisfying translational
  invariance, $\mathrm{SO}(3)$ equivariance, and molecular permutation equivariance.
- `Papers.arxiv_2409_11519.newton_third_law_cg_force`: exact force balance
  $\sum_{I,i} \mathbf{F}^I_i = 0$ under row-stochastic weights and antisymmetric pair forces.
- `Papers.arxiv_2409_11519.lyapunov_coupling_posSemidef`,
  `Papers.arxiv_2409_11519.lyapunov_kronecker_posSemidef`: positive semidefiniteness of
  $\hat{\boldsymbol{\Lambda}} + \hat{\boldsymbol{\Lambda}}^T$ and
  $\boldsymbol{\Lambda} + \boldsymbol{\Lambda}^T$ for
  $\hat{\boldsymbol{\Lambda}} = \hat{\mathbf{L}}\hat{\mathbf{L}}^T + \hat{\mathbf{L}}^a$.

## Source correspondence

- `main.tex`, Section 2.3 (`sec:free_energy`, Eqs. 10–13 and
  radial cutoff $s(r)$) and Section 2.4 (`sec:memory`, Eqs. 14–21 and Lyapunov condition).

## Formalization Notes

- `offDiagFrictionBlock_rotate_so3` and `frictionTensor_rotate_so3` prove the right-action
  $\mathrm{SO}(3)$ equivariance $\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}\mathcal{U}) =
  \mathcal{U}^T \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) \mathcal{U}$, repairing the transpose
  order $\mathcal{U}\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q})\mathcal{U}^T$ written in Eq. (17)
  of `main.tex` (refuted for non-symmetric $\mathcal{U} \in \mathrm{SO}(3)$ in
  `frictionTensor_rotate_so3_literal_conj_false`).
- `localEnvFeature` and `genCoordFeature` restrict sums to the neighbor set
  $\mathcal{N}_\mu = \{\nu \neq \mu : I_\nu = I_\mu \lor r_{\mu\nu} < r_c\}$ (`isNeighbor`),
  while `frictionTensor` sets
  $\boldsymbol{\Xi}_{\mu\mu} = -\sum_{\nu \neq \mu} \boldsymbol{\Xi}_{\mu\nu}$
  as in Eq. (21) so row sums vanish identically (`frictionTensor_row_sum_zero`).
-/

public section

namespace Papers.arxiv_2409_11519

open Matrix
open scoped BigOperators

section CutoffAndGeometry

/-- Piecewise radial weight $s(r)$ separating intra-molecular pairs (`sameMol = true`, linear
scaling $r / r_c^2$) from inter-molecular pairs (`sameMol = false`, smooth cosine taper on
$[r_{cs}, r_c]$). -/
@[nolint defsWithUnderscore]
noncomputable def radialCutoff (sameMol : Bool) (r rcs rc : ℝ) : ℝ :=
  if sameMol then
    r / rc ^ 2
  else if r < rcs then
    1 / r
  else if r < rc then
    (1 / (2 * r)) * (1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs)))
  else
    0

theorem radialCutoff_def (sameMol : Bool) (r rcs rc : ℝ) :
    radialCutoff sameMol r rcs rc =
      if sameMol then
        r / rc ^ 2
      else if r < rcs then
        1 / r
      else if r < rc then
        (1 / (2 * r)) * (1 + Real.cos (Real.pi * (r - rcs) / (rc - rcs)))
      else
        0 := by
  rfl

/-- Continuity of the inter-molecular cutoff at the inner transition radius $r = r_{cs}$:
the cosine-taper branch evaluates to $1 / r_{cs}$. -/
theorem radialCutoff_inter_at_rcs {rcs rc : ℝ} (hrcs : rcs ≠ 0) (hlt : rcs < rc) :
    radialCutoff false rcs rcs rc = 1 / rcs := by
  have hnotlt : ¬ rcs < rcs := lt_irrefl rcs
  simp only [radialCutoff, Bool.false_eq_true, ↓reduceIte, hnotlt, hlt, sub_self, mul_zero,
    zero_div, Real.cos_zero]
  field_simp [hrcs]
  norm_num

/-- Continuity of the inter-molecular cosine-taper expression as $r \to r_c^-$:
at $r = r_c$ the cosine factor vanishes. -/
theorem radialCutoff_taper_at_rc {rcs rc : ℝ} (hdiff : rc - rcs ≠ 0) :
    (1 / (2 * rc)) * (1 + Real.cos (Real.pi * (rc - rcs) / (rc - rcs))) = 0 := by
  have harg : Real.pi * (rc - rcs) / (rc - rcs) = Real.pi := by
    field_simp [hdiff]
  rw [harg, Real.cos_pi]
  ring

/-- Global coarse-grained position configuration for $M$ molecules with $m$ CG coordinates each
in $\mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
abbrev GlobalCGPos (M m : ℕ) := Matrix (Fin M × Fin m) (Fin 3) ℝ

/-- Global spatial translation of all CG coordinates by $c \in \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
def translateGlobalCG {M m : ℕ} (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) : GlobalCGPos M m :=
  Matrix.of fun μ α ↦ Q μ α + c α

theorem translateGlobalCG_def {M m : ℕ} (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) :
    translateGlobalCG Q c = Matrix.of fun μ α ↦ Q μ α + c α := by
  rfl

/-- Global right-action rotation of all CG coordinates by $\mathcal{U} \in \mathrm{SO}(3)$. -/
@[nolint defsWithUnderscore]
def rotateGlobalCG {M m : ℕ} (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : GlobalCGPos M m :=
  Q * (U : Matrix (Fin 3) (Fin 3) ℝ)

theorem rotateGlobalCG_def {M m : ℕ} (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    rotateGlobalCG Q U = Q * (U : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- Molecular index permutation action
$(\sigma \cdot \mathbf{Q})_{(I, i)} = \mathbf{Q}_{(\sigma I, i)}$ for $\sigma \in S_M$. -/
@[nolint defsWithUnderscore]
def permuteMoleculesCG {M m : ℕ} (σ : Equiv.Perm (Fin M)) (Q : GlobalCGPos M m) :
    GlobalCGPos M m :=
  Matrix.of fun μ α ↦ Q (σ μ.1, μ.2) α

theorem permuteMoleculesCG_def {M m : ℕ} (σ : Equiv.Perm (Fin M)) (Q : GlobalCGPos M m) :
    permuteMoleculesCG σ Q = Matrix.of fun μ α ↦ Q (σ μ.1, μ.2) α := by
  rfl

/-- Squared Euclidean distance between CG coordinates $\mu$ and $\nu$. -/
@[nolint defsWithUnderscore]
def pairSqDist {M m : ℕ} (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) : ℝ :=
  ∑ α : Fin 3, (Q ν α - Q μ α) ^ 2

theorem pairSqDist_def {M m : ℕ} (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    pairSqDist Q μ ν = ∑ α : Fin 3, (Q ν α - Q μ α) ^ 2 := by
  rfl

/-- Euclidean distance $r_{\nu\mu} = \|\mathbf{Q}_\nu - \mathbf{Q}_\mu\|_2$. -/
@[nolint defsWithUnderscore]
noncomputable def pairDist {M m : ℕ} (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) : ℝ :=
  Real.sqrt (pairSqDist Q μ ν)

theorem pairDist_def {M m : ℕ} (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    pairDist Q μ ν = Real.sqrt (pairSqDist Q μ ν) := by
  rfl

/-- Intra- and inter-molecular indicator $b_{\nu\mu} \in \{1, -1\}$: equals $1$ when $\mu$ and
$\nu$ belong to the same molecule and $-1$ otherwise. -/
@[nolint defsWithUnderscore]
def molPairSign {M m : ℕ} (μ ν : Fin M × Fin m) : ℝ :=
  if μ.1 = ν.1 then 1 else -1

theorem molPairSign_def {M m : ℕ} (μ ν : Fin M × Fin m) :
    molPairSign μ ν = if μ.1 = ν.1 then 1 else -1 := by
  rfl

/-- Normalized displacement vector
$\hat{\mathbf{r}}_{\nu\mu} = \frac{s(r_{\nu\mu})}{r_{\nu\mu}} (\mathbf{Q}_\nu - \mathbf{Q}_\mu)$
(set to $0$ when $r_{\nu\mu} = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def scaledDisp {M m : ℕ} (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) (α : Fin 3) : ℝ :=
  let r := pairDist Q μ ν
  let s := radialCutoff (decide (μ.1 = ν.1)) r rcs rc
  if r = 0 then 0 else (s / r) * (Q ν α - Q μ α)

theorem scaledDisp_def {M m : ℕ} (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) (α : Fin 3) :
    scaledDisp rcs rc Q μ ν α =
      let r := pairDist Q μ ν
      let s := radialCutoff (decide (μ.1 = ν.1)) r rcs rc
      if r = 0 then 0 else (s / r) * (Q ν α - Q μ α) := by
  rfl

theorem pairSqDist_translate {M m : ℕ} (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν : Fin M × Fin m) :
    pairSqDist (translateGlobalCG Q c) μ ν = pairSqDist Q μ ν := by
  simp [pairSqDist, translateGlobalCG]

theorem pairDist_translate {M m : ℕ} (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν : Fin M × Fin m) :
    pairDist (translateGlobalCG Q c) μ ν = pairDist Q μ ν := by
  simp [pairDist, pairSqDist_translate]

theorem scaledDisp_translate {M m : ℕ} (rcs rc : ℝ) (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν : Fin M × Fin m) (α : Fin 3) :
    scaledDisp rcs rc (translateGlobalCG Q c) μ ν α = scaledDisp rcs rc Q μ ν α := by
  simp only [scaledDisp, pairDist_translate]
  simp [translateGlobalCG]

/-- Key $\mathrm{SO}(3)$ inner-product preservation lemma: for any row vectors
$u, v \in \mathbb{R}^3$ and $U \in \mathrm{SO}(3)$,
$\sum_\alpha (u U)_\alpha (v U)_\alpha = \sum_\alpha u_\alpha v_\alpha$. -/
theorem dot_mul_so3 (u v : Fin 3 → ℝ) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∑ α : Fin 3, (∑ β : Fin 3, u β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α) *
      (∑ γ : Fin 3, v γ * (U : Matrix (Fin 3) (Fin 3) ℝ) γ α)) =
      ∑ β : Fin 3, u β * v β := by
  have horth : (U : Matrix (Fin 3) (Fin 3) ℝ) * (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    have hu : (U : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.unitaryGroup (Fin 3) ℝ := U.2.1
    rw [Matrix.mem_unitaryGroup_iff] at hu
    simpa [Matrix.star_eq_conjTranspose] using hu
  calc
    (∑ α : Fin 3, (∑ β : Fin 3, u β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α) *
      (∑ γ : Fin 3, v γ * (U : Matrix (Fin 3) (Fin 3) ℝ) γ α))
      = ∑ β : Fin 3, ∑ γ : Fin 3, u β * v γ *
          (((U : Matrix (Fin 3) (Fin 3) ℝ) * (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) β γ) := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        ring
    _ = ∑ β : Fin 3, ∑ γ : Fin 3, u β * v γ * (1 : Matrix (Fin 3) (Fin 3) ℝ) β γ := by
        rw [horth]
    _ = ∑ β : Fin 3, u β * v β := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp [Matrix.one_apply]

theorem pairSqDist_rotate_so3 {M m : ℕ} (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin M × Fin m) :
    pairSqDist (rotateGlobalCG Q U) μ ν = pairSqDist Q μ ν := by
  simp only [pairSqDist, rotateGlobalCG, Matrix.mul_apply, sq]
  have hdiff : ∀ α : Fin 3,
      (∑ β : Fin 3, Q ν β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α) -
      (∑ β : Fin 3, Q μ β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α) =
      ∑ β : Fin 3, (Q ν β - Q μ β) * (U : Matrix (Fin 3) (Fin 3) ℝ) β α := by
    intro α
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  simp_rw [hdiff]
  exact dot_mul_so3 (fun β ↦ Q ν β - Q μ β) (fun β ↦ Q ν β - Q μ β) U

theorem pairDist_rotate_so3 {M m : ℕ} (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin M × Fin m) :
    pairDist (rotateGlobalCG Q U) μ ν = pairDist Q μ ν := by
  simp [pairDist, pairSqDist_rotate_so3]

theorem scaledDisp_rotate_so3 {M m : ℕ} (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin M × Fin m) (α : Fin 3) :
    scaledDisp rcs rc (rotateGlobalCG Q U) μ ν α =
      ∑ β : Fin 3, scaledDisp rcs rc Q μ ν β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α := by
  simp only [scaledDisp, pairDist_rotate_so3]
  split_ifs with hr
  · simp
  · simp only [rotateGlobalCG, Matrix.mul_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring

theorem pairDist_permuteMolecules {M m : ℕ} (σ : Equiv.Perm (Fin M)) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) :
    pairDist (permuteMoleculesCG σ Q) μ ν = pairDist Q (σ μ.1, μ.2) (σ ν.1, ν.2) := by
  simp [pairDist, pairSqDist, permuteMoleculesCG]

theorem scaledDisp_permuteMolecules {M m : ℕ} (rcs rc : ℝ) (σ : Equiv.Perm (Fin M))
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) (α : Fin 3) :
    scaledDisp rcs rc (permuteMoleculesCG σ Q) μ ν α =
      scaledDisp rcs rc Q (σ μ.1, μ.2) (σ ν.1, ν.2) α := by
  have heq : decide (μ.1 = ν.1) = decide (σ μ.1 = σ ν.1) := by
    simp [σ.injective.eq_iff]
  simp only [scaledDisp, pairDist_permuteMolecules, heq]
  simp [permuteMoleculesCG]

end CutoffAndGeometry

section FreeEnergySymmetry

variable {M m K₁ K₂ : ℕ}

/-- Neighbor-set membership $\nu \in \mathcal{N}_\mu$: $\nu \neq \mu$, and either $\mu$ and $\nu$
belong to the same molecule (intra-molecular interactions are always retained) or their Euclidean
distance satisfies $r_{\mu\nu} < r_c$. -/
@[nolint defsWithUnderscore]
noncomputable def isNeighbor {M m : ℕ} (rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) : Bool :=
  @decide (ν ≠ μ ∧ (μ.1 = ν.1 ∨ pairDist Q μ ν < rc)) (Classical.propDecidable _)

theorem isNeighbor_def {M m : ℕ} (rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) :
    isNeighbor rc Q μ ν =
      @decide (ν ≠ μ ∧ (μ.1 = ν.1 ∨ pairDist Q μ ν < rc)) (Classical.propDecidable _) := by
  rfl

theorem isNeighbor_eq_true {M m : ℕ} (rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) :
    isNeighbor rc Q μ ν = true ↔ ν ≠ μ ∧ (μ.1 = ν.1 ∨ pairDist Q μ ν < rc) := by
  classical
  simp [isNeighbor]

theorem isNeighbor_translate {M m : ℕ} (rc : ℝ) (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν : Fin M × Fin m) :
    isNeighbor rc (translateGlobalCG Q c) μ ν = isNeighbor rc Q μ ν := by
  rw [Bool.eq_iff_iff, isNeighbor_eq_true, isNeighbor_eq_true, pairDist_translate]

theorem isNeighbor_rotate_so3 {M m : ℕ} (rc : ℝ) (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin M × Fin m) :
    isNeighbor rc (rotateGlobalCG Q U) μ ν = isNeighbor rc Q μ ν := by
  rw [Bool.eq_iff_iff, isNeighbor_eq_true, isNeighbor_eq_true, pairDist_rotate_so3]

theorem isNeighbor_permuteMolecules {M m : ℕ} (rc : ℝ) (σ : Equiv.Perm (Fin M))
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    isNeighbor rc (permuteMoleculesCG σ Q) μ ν =
      isNeighbor rc Q (σ μ.1, μ.2) (σ ν.1, ν.2) := by
  rw [Bool.eq_iff_iff, isNeighbor_eq_true, isNeighbor_eq_true, pairDist_permuteMolecules]
  simp [Prod.ext_iff, σ.injective.eq_iff]

example :
    let Q : GlobalCGPos 2 2 := 0
    isNeighbor 1 Q (0, 0) (0, 1) = true := by
  intro Q
  rw [isNeighbor_eq_true]
  exact ⟨by decide, Or.inl rfl⟩

example :
    let Q : GlobalCGPos 2 1 := Matrix.of fun μ α ↦ if μ.1 = 1 ∧ α = 0 then (1 : ℝ) else 0
    isNeighbor 2 Q (0, 0) (1, 0) = true := by
  intro Q
  rw [isNeighbor_eq_true]
  refine ⟨by decide, Or.inr ?_⟩
  simp only [pairDist, pairSqDist, Q, Matrix.of_apply, Fin.sum_univ_three]
  norm_num

/-- Scalar feature tuple $(s(r_{\nu\mu}), a_\nu, a_\mu, b_{\nu\mu}) \in \mathbb{R}^4$ feeding
the radial-type embedding networks $\mathbf{g}_1, \mathbf{g}_2, \mathbf{g}_3$. -/
@[nolint defsWithUnderscore]
noncomputable def scalarPairTuple (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) : Fin 4 → ℝ :=
  ![radialCutoff (decide (μ.1 = ν.1)) (pairDist Q μ ν) rcs rc,
    (ν.2.val : ℝ), (μ.2.val : ℝ), molPairSign μ ν]

theorem scalarPairTuple_def (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν : Fin M × Fin m) :
    scalarPairTuple rcs rc Q μ ν =
      ![radialCutoff (decide (μ.1 = ν.1)) (pairDist Q μ ν) rcs rc,
        (ν.2.val : ℝ), (μ.2.val : ℝ), molPairSign μ ν] := by
  rfl

/-- Inner product $\langle \tilde{\mathbf{Q}}_{\nu\mu}, \tilde{\mathbf{Q}}_{\lambda\mu} \rangle_7$
between two 7-dimensional local environment rows $(a_\nu, a_\mu, b_{\nu\mu}, s_{\nu\mu},
\hat{\mathbf{r}}_{\nu\mu})$ and $(a_\lambda, a_\mu, b_{\lambda\mu}, s_{\lambda\mu},
\hat{\mathbf{r}}_{\lambda\mu})$. -/
@[nolint defsWithUnderscore]
noncomputable def localEnvRowDot (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν lam : Fin M × Fin m) : ℝ :=
  (ν.2.val : ℝ) * (lam.2.val : ℝ) +
    (μ.2.val : ℝ) * (μ.2.val : ℝ) +
    molPairSign μ ν * molPairSign μ lam +
    radialCutoff (decide (μ.1 = ν.1)) (pairDist Q μ ν) rcs rc *
      radialCutoff (decide (μ.1 = lam.1)) (pairDist Q μ lam) rcs rc +
    ∑ α : Fin 3, scaledDisp rcs rc Q μ ν α * scaledDisp rcs rc Q μ lam α

theorem localEnvRowDot_def (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (μ ν lam : Fin M × Fin m) :
    localEnvRowDot rcs rc Q μ ν lam =
      (ν.2.val : ℝ) * (lam.2.val : ℝ) +
        (μ.2.val : ℝ) * (μ.2.val : ℝ) +
        molPairSign μ ν * molPairSign μ lam +
        radialCutoff (decide (μ.1 = ν.1)) (pairDist Q μ ν) rcs rc *
          radialCutoff (decide (μ.1 = lam.1)) (pairDist Q μ lam) rcs rc +
        ∑ α : Fin 3, scaledDisp rcs rc Q μ ν α * scaledDisp rcs rc Q μ lam α := by
  rfl

/-- Symmetry-preserving local environment descriptor matrix
$\mathbf{D}(\tilde{\mathbf{Q}}_\mu) = \mathbf{G}_{1,\mu}^T \tilde{\mathbf{Q}}_\mu
\tilde{\mathbf{Q}}_\mu^T \mathbf{G}_{2,\mu} \in \mathbb{R}^{K_1 \times K_2}$,
summing over pairs $\nu, \lambda \in \mathcal{N}_\mu$. -/
@[nolint defsWithUnderscore]
noncomputable def localEnvFeature (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (Q : GlobalCGPos M m) (μ : Fin M × Fin m) : Matrix (Fin K₁) (Fin K₂) ℝ :=
  Matrix.of fun k₁ k₂ ↦
    ∑ ν : Fin M × Fin m, ∑ lam : Fin M × Fin m,
      if isNeighbor rc Q μ ν && isNeighbor rc Q μ lam then
        g₁ (scalarPairTuple rcs rc Q μ ν) k₁ *
          g₂ (scalarPairTuple rcs rc Q μ lam) k₂ *
          localEnvRowDot rcs rc Q μ ν lam
      else 0

theorem localEnvFeature_def (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (Q : GlobalCGPos M m) (μ : Fin M × Fin m) :
    localEnvFeature rcs rc g₁ g₂ Q μ =
      Matrix.of fun k₁ k₂ ↦
        ∑ ν : Fin M × Fin m, ∑ lam : Fin M × Fin m,
          if isNeighbor rc Q μ ν && isNeighbor rc Q μ lam then
            g₁ (scalarPairTuple rcs rc Q μ ν) k₁ *
              g₂ (scalarPairTuple rcs rc Q μ lam) k₂ *
              localEnvRowDot rcs rc Q μ ν lam
          else 0 := by
  rfl

/-- Extensive coarse-grained free energy
$U(\mathbf{Q}) = \sum_{\mu} \tilde{U}(\mathbf{D}(\tilde{\mathbf{Q}}_\mu))$. -/
@[nolint defsWithUnderscore]
noncomputable def totalFreeEnergy (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (uLocal : Matrix (Fin K₁) (Fin K₂) ℝ → ℝ) (Q : GlobalCGPos M m) : ℝ :=
  ∑ μ : Fin M × Fin m, uLocal (localEnvFeature rcs rc g₁ g₂ Q μ)

theorem totalFreeEnergy_def (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (uLocal : Matrix (Fin K₁) (Fin K₂) ℝ → ℝ) (Q : GlobalCGPos M m) :
    totalFreeEnergy rcs rc g₁ g₂ uLocal Q =
      ∑ μ : Fin M × Fin m, uLocal (localEnvFeature rcs rc g₁ g₂ Q μ) := by
  rfl

theorem scalarPairTuple_translate (rcs rc : ℝ) (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν : Fin M × Fin m) :
    scalarPairTuple rcs rc (translateGlobalCG Q c) μ ν = scalarPairTuple rcs rc Q μ ν := by
  simp [scalarPairTuple, pairDist_translate]

theorem scalarPairTuple_rotate_so3 (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin M × Fin m) :
    scalarPairTuple rcs rc (rotateGlobalCG Q U) μ ν = scalarPairTuple rcs rc Q μ ν := by
  simp [scalarPairTuple, pairDist_rotate_so3]

theorem localEnvRowDot_translate (rcs rc : ℝ) (Q : GlobalCGPos M m) (c : Fin 3 → ℝ)
    (μ ν lam : Fin M × Fin m) :
    localEnvRowDot rcs rc (translateGlobalCG Q c) μ ν lam = localEnvRowDot rcs rc Q μ ν lam := by
  simp [localEnvRowDot, pairDist_translate, scaledDisp_translate]

theorem localEnvRowDot_rotate_so3 (rcs rc : ℝ) (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν lam : Fin M × Fin m) :
    localEnvRowDot rcs rc (rotateGlobalCG Q U) μ ν lam = localEnvRowDot rcs rc Q μ ν lam := by
  simp only [localEnvRowDot, pairDist_rotate_so3, scaledDisp_rotate_so3]
  congr 1
  exact dot_mul_so3 (scaledDisp rcs rc Q μ ν) (scaledDisp rcs rc Q μ lam) U

/-- Translational invariance of the CG free energy:
$U(\mathbf{Q} + \mathbf{c}) = U(\mathbf{Q})$. -/
theorem totalFreeEnergy_translate (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (uLocal : Matrix (Fin K₁) (Fin K₂) ℝ → ℝ) (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) :
    totalFreeEnergy rcs rc g₁ g₂ uLocal (translateGlobalCG Q c) =
      totalFreeEnergy rcs rc g₁ g₂ uLocal Q := by
  simp [totalFreeEnergy, localEnvFeature, scalarPairTuple_translate, localEnvRowDot_translate,
    isNeighbor_translate]

/-- $\mathrm{SO}(3)$-rotational invariance of the CG free energy:
$U(\mathbf{Q}\mathcal{U}) = U(\mathbf{Q})$ for every $\mathcal{U} \in \mathrm{SO}(3)$. -/
theorem totalFreeEnergy_rotate_so3 (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (uLocal : Matrix (Fin K₁) (Fin K₂) ℝ → ℝ) (Q : GlobalCGPos M m)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    totalFreeEnergy rcs rc g₁ g₂ uLocal (rotateGlobalCG Q U) =
      totalFreeEnergy rcs rc g₁ g₂ uLocal Q := by
  simp [totalFreeEnergy, localEnvFeature, scalarPairTuple_rotate_so3, localEnvRowDot_rotate_so3,
    isNeighbor_rotate_so3]

/-- Molecular permutation invariance of the CG free energy:
for every permutation $\sigma \in S_M$ of the molecule indices,
$U(\mathbf{Q}^{\sigma(1)}, \dots, \mathbf{Q}^{\sigma(M)}) =
U(\mathbf{Q}^1, \dots, \mathbf{Q}^M)$. -/
theorem totalFreeEnergy_permute_molecules (rcs rc : ℝ)
    (g₁ : (Fin 4 → ℝ) → Fin K₁ → ℝ) (g₂ : (Fin 4 → ℝ) → Fin K₂ → ℝ)
    (uLocal : Matrix (Fin K₁) (Fin K₂) ℝ → ℝ) (σ : Equiv.Perm (Fin M))
    (Q : GlobalCGPos M m) :
    totalFreeEnergy rcs rc g₁ g₂ uLocal (permuteMoleculesCG σ Q) =
      totalFreeEnergy rcs rc g₁ g₂ uLocal Q := by
  let e : (Fin M × Fin m) ≃ (Fin M × Fin m) := Equiv.prodCongr σ (Equiv.refl (Fin m))
  have he : ∀ x : Fin M × Fin m, e x = (σ x.1, x.2) := fun _ ↦ rfl
  have htuple : ∀ μ ν, scalarPairTuple rcs rc (permuteMoleculesCG σ Q) μ ν =
      scalarPairTuple rcs rc Q (e μ) (e ν) := by
    intro μ ν
    have heq : decide (μ.1 = ν.1) = decide (σ μ.1 = σ ν.1) := by
      simp [σ.injective.eq_iff]
    have hsign : molPairSign μ ν = molPairSign (e μ) (e ν) := by
      simp [molPairSign, he, σ.injective.eq_iff]
    simp only [scalarPairTuple, pairDist_permuteMolecules, heq, hsign, he]
  have hdot : ∀ μ ν lam, localEnvRowDot rcs rc (permuteMoleculesCG σ Q) μ ν lam =
      localEnvRowDot rcs rc Q (e μ) (e ν) (e lam) := by
    intro μ ν lam
    have heq₁ : decide (μ.1 = ν.1) = decide (σ μ.1 = σ ν.1) := by
      simp [σ.injective.eq_iff]
    have heq₂ : decide (μ.1 = lam.1) = decide (σ μ.1 = σ lam.1) := by
      simp [σ.injective.eq_iff]
    have hsign₁ : molPairSign μ ν = molPairSign (e μ) (e ν) := by
      simp [molPairSign, he, σ.injective.eq_iff]
    have hsign₂ : molPairSign μ lam = molPairSign (e μ) (e lam) := by
      simp [molPairSign, he, σ.injective.eq_iff]
    simp only [localEnvRowDot, pairDist_permuteMolecules, scaledDisp_permuteMolecules,
      heq₁, heq₂, hsign₁, hsign₂, he]
  have hneigh : ∀ μ ν, isNeighbor rc (permuteMoleculesCG σ Q) μ ν =
      isNeighbor rc Q (e μ) (e ν) := fun μ ν ↦
    isNeighbor_permuteMolecules rc σ Q μ ν
  have hfeat : ∀ μ, localEnvFeature rcs rc g₁ g₂ (permuteMoleculesCG σ Q) μ =
      localEnvFeature rcs rc g₁ g₂ Q (e μ) := by
    intro μ
    ext k₁ k₂
    simp only [localEnvFeature, Matrix.of_apply, htuple, hdot, hneigh]
    have hstep1 :
        (∑ ν : Fin M × Fin m, ∑ lam : Fin M × Fin m,
          if isNeighbor rc Q (e μ) (e ν) && isNeighbor rc Q (e μ) (e lam) then
            g₁ (scalarPairTuple rcs rc Q (e μ) (e ν)) k₁ *
              g₂ (scalarPairTuple rcs rc Q (e μ) (e lam)) k₂ *
              localEnvRowDot rcs rc Q (e μ) (e ν) (e lam)
          else 0) =
        ∑ ν : Fin M × Fin m, ∑ lam : Fin M × Fin m,
          if isNeighbor rc Q (e μ) ν && isNeighbor rc Q (e μ) (e lam) then
            g₁ (scalarPairTuple rcs rc Q (e μ) ν) k₁ *
              g₂ (scalarPairTuple rcs rc Q (e μ) (e lam)) k₂ *
              localEnvRowDot rcs rc Q (e μ) ν (e lam)
          else 0 :=
      Equiv.sum_comp e fun ν ↦ ∑ lam : Fin M × Fin m,
        if isNeighbor rc Q (e μ) ν && isNeighbor rc Q (e μ) (e lam) then
          g₁ (scalarPairTuple rcs rc Q (e μ) ν) k₁ *
            g₂ (scalarPairTuple rcs rc Q (e μ) (e lam)) k₂ *
            localEnvRowDot rcs rc Q (e μ) ν (e lam)
        else 0
    rw [hstep1]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    exact Equiv.sum_comp e fun lam ↦
      if isNeighbor rc Q (e μ) ν && isNeighbor rc Q (e μ) lam then
        g₁ (scalarPairTuple rcs rc Q (e μ) ν) k₁ *
          g₂ (scalarPairTuple rcs rc Q (e μ) lam) k₂ *
          localEnvRowDot rcs rc Q (e μ) ν lam
      else 0
  simp only [totalFreeEnergy, hfeat]
  exact Equiv.sum_comp e fun μ ↦ uLocal (localEnvFeature rcs rc g₁ g₂ Q μ)

end FreeEnergySymmetry

section FrictionAndDissipation

variable {M m K₃ : ℕ}

/-- Generalized coordinate feature vector
$\widehat{\mathbf{Q}}_\mu^k = \mathbf{Q}_\mu +
\sum_{\nu \in \mathcal{N}_\mu} g_{3,k}(s_{\nu\mu}, a_\nu, a_\mu, b_{\nu\mu})
\hat{\mathbf{r}}_{\nu\mu} \in \mathbb{R}^3$ for $k \in \{1, \dots, K_3\}$. -/
@[nolint defsWithUnderscore]
noncomputable def genCoordFeature (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) : ℝ :=
  Q μ α + ∑ ν : Fin M × Fin m,
    if isNeighbor rc Q μ ν then
      g₃ (scalarPairTuple rcs rc Q μ ν) k * scaledDisp rcs rc Q μ ν α
    else 0

theorem genCoordFeature_def (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) :
    genCoordFeature rcs rc g₃ Q μ k α =
      Q μ α + ∑ ν : Fin M × Fin m,
        if isNeighbor rc Q μ ν then
          g₃ (scalarPairTuple rcs rc Q μ ν) k * scaledDisp rcs rc Q μ ν α
        else 0 := by
  rfl

/-- Relative generalized coordinate difference
$\widehat{\mathbf{Q}}_{\mu\nu}^k = \widehat{\mathbf{Q}}_\mu^k - \widehat{\mathbf{Q}}_\nu^k$. -/
@[nolint defsWithUnderscore]
noncomputable def relGenCoordDiff (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) : ℝ :=
  genCoordFeature rcs rc g₃ Q μ k α - genCoordFeature rcs rc g₃ Q ν k α

theorem relGenCoordDiff_def (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) :
    relGenCoordDiff rcs rc g₃ Q μ ν k α =
      genCoordFeature rcs rc g₃ Q μ k α - genCoordFeature rcs rc g₃ Q ν k α := by
  rfl

/-- Gram matrix $\widehat{\mathbf{Q}}_{\mu\nu} \widehat{\mathbf{Q}}_{\mu\nu}^T
\in \mathbb{R}^{K_3 \times K_3}$. -/
@[nolint defsWithUnderscore]
noncomputable def relGenCoordGram (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) : Matrix (Fin K₃) (Fin K₃) ℝ :=
  Matrix.of fun k l ↦
    ∑ α : Fin 3, relGenCoordDiff rcs rc g₃ Q μ ν k α * relGenCoordDiff rcs rc g₃ Q μ ν l α

theorem relGenCoordGram_def (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    relGenCoordGram rcs rc g₃ Q μ ν =
      Matrix.of fun k l ↦
        ∑ α : Fin 3, relGenCoordDiff rcs rc g₃ Q μ ν k α *
          relGenCoordDiff rcs rc g₃ Q μ ν l α := by
  rfl

/-- Off-diagonal $3 \times 3$ state-dependent friction block
$\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) =
\sum_{k=1}^{K_3} h_k(\widehat{\mathbf{Q}}_{\mu\nu}\widehat{\mathbf{Q}}_{\mu\nu}^T)
(\hat{\mathbf{Q}}_{\mu\nu}^k \otimes \hat{\mathbf{Q}}_{\mu\nu}^k) +
h_0(\widehat{\mathbf{Q}}_{\mu\nu}\widehat{\mathbf{Q}}_{\mu\nu}^T) I_3$. -/
@[nolint defsWithUnderscore]
noncomputable def offDiagFrictionBlock (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) : Matrix (Fin 3) (Fin 3) ℝ :=
  let G := relGenCoordGram rcs rc g₃ Q μ ν
  Matrix.of fun α β ↦
    (∑ k : Fin K₃, h G k * relGenCoordDiff rcs rc g₃ Q μ ν k α *
      relGenCoordDiff rcs rc g₃ Q μ ν k β) +
      h₀ G * (1 : Matrix (Fin 3) (Fin 3) ℝ) α β

theorem offDiagFrictionBlock_def (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    offDiagFrictionBlock rcs rc g₃ h h₀ Q μ ν =
      let G := relGenCoordGram rcs rc g₃ Q μ ν
      Matrix.of fun α β ↦
        (∑ k : Fin K₃, h G k * relGenCoordDiff rcs rc g₃ Q μ ν k α *
          relGenCoordDiff rcs rc g₃ Q μ ν k β) +
          h₀ G * (1 : Matrix (Fin 3) (Fin 3) ℝ) α β := by
  rfl

/-- Full friction tensor $\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q})$ incorporating Newton's third
law $\boldsymbol{\Xi}_{\mu\mu} = -\sum_{\nu \neq \mu} \boldsymbol{\Xi}_{\mu\nu}$ on the
diagonal. -/
@[nolint defsWithUnderscore]
noncomputable def frictionTensor (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) : Matrix (Fin 3) (Fin 3) ℝ :=
  if μ = ν then
    -∑ lam ∈ Finset.univ.erase μ, offDiagFrictionBlock rcs rc g₃ h h₀ Q μ lam
  else
    offDiagFrictionBlock rcs rc g₃ h h₀ Q μ ν

theorem frictionTensor_def (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    frictionTensor rcs rc g₃ h h₀ Q μ ν =
      if μ = ν then
        -∑ lam ∈ Finset.univ.erase μ, offDiagFrictionBlock rcs rc g₃ h h₀ Q μ lam
      else
        offDiagFrictionBlock rcs rc g₃ h h₀ Q μ ν := by
  rfl

theorem relGenCoordDiff_translate (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) (μ ν : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) :
    relGenCoordDiff rcs rc g₃ (translateGlobalCG Q c) μ ν k α =
      relGenCoordDiff rcs rc g₃ Q μ ν k α := by
  simp only [relGenCoordDiff, genCoordFeature, scalarPairTuple_translate, scaledDisp_translate,
    isNeighbor_translate]
  simp only [translateGlobalCG, Matrix.of_apply]
  ring

theorem relGenCoordGram_translate (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) (μ ν : Fin M × Fin m) :
    relGenCoordGram rcs rc g₃ (translateGlobalCG Q c) μ ν =
      relGenCoordGram rcs rc g₃ Q μ ν := by
  ext k l
  simp [relGenCoordGram, relGenCoordDiff_translate]

/-- Translational invariance of the friction tensor
$\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q} + \mathbf{c}) =
\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q})$. -/
theorem frictionTensor_translate (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (c : Fin 3 → ℝ) (μ ν : Fin M × Fin m) :
    frictionTensor rcs rc g₃ h h₀ (translateGlobalCG Q c) μ ν =
      frictionTensor rcs rc g₃ h h₀ Q μ ν := by
  simp [frictionTensor, offDiagFrictionBlock, relGenCoordGram_translate, relGenCoordDiff_translate]

theorem relGenCoordDiff_rotate_so3 (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ ν : Fin M × Fin m) (k : Fin K₃) (α : Fin 3) :
    relGenCoordDiff rcs rc g₃ (rotateGlobalCG Q U) μ ν k α =
      ∑ β : Fin 3, relGenCoordDiff rcs rc g₃ Q μ ν k β *
        (U : Matrix (Fin 3) (Fin 3) ℝ) β α := by
  simp only [relGenCoordDiff, genCoordFeature, scalarPairTuple_rotate_so3, scaledDisp_rotate_so3,
    isNeighbor_rotate_so3]
  simp only [rotateGlobalCG, Matrix.mul_apply]
  have hswap : ∀ a : Fin M × Fin m,
      (∑ x : Fin M × Fin m,
        if isNeighbor rc Q a x then
          g₃ (scalarPairTuple rcs rc Q a x) k *
            ∑ β : Fin 3, scaledDisp rcs rc Q a x β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α
        else 0) =
      ∑ β : Fin 3, (∑ x : Fin M × Fin m,
        if isNeighbor rc Q a x then
          g₃ (scalarPairTuple rcs rc Q a x) k * scaledDisp rcs rc Q a x β
        else 0) * (U : Matrix (Fin 3) (Fin 3) ℝ) β α := by
    intro a
    have hsplit : ∀ x : Fin M × Fin m,
        (if isNeighbor rc Q a x then
          g₃ (scalarPairTuple rcs rc Q a x) k *
            ∑ β : Fin 3, scaledDisp rcs rc Q a x β * (U : Matrix (Fin 3) (Fin 3) ℝ) β α
        else 0) =
        ∑ β : Fin 3, (if isNeighbor rc Q a x then
          g₃ (scalarPairTuple rcs rc Q a x) k * scaledDisp rcs rc Q a x β
        else 0) * (U : Matrix (Fin 3) (Fin 3) ℝ) β α := by
      intro x
      split_ifs
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        ring
      · simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap μ, hswap ν]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

theorem relGenCoordGram_rotate_so3 (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (Q : GlobalCGPos M m) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ ν : Fin M × Fin m) :
    relGenCoordGram rcs rc g₃ (rotateGlobalCG Q U) μ ν =
      relGenCoordGram rcs rc g₃ Q μ ν := by
  ext k l
  simp only [relGenCoordGram, Matrix.of_apply, relGenCoordDiff_rotate_so3]
  exact dot_mul_so3 (relGenCoordDiff rcs rc g₃ Q μ ν k) (relGenCoordDiff rcs rc g₃ Q μ ν l) U

/-- $\mathrm{SO}(3)$-rotational equivariance of the off-diagonal friction block:
$\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}\mathcal{U}) =
\mathcal{U}^T \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) \mathcal{U}$
for every $\mathcal{U} \in \mathrm{SO}(3)$. -/
theorem offDiagFrictionBlock_rotate_so3 (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ ν : Fin M × Fin m) :
    offDiagFrictionBlock rcs rc g₃ h h₀ (rotateGlobalCG Q U) μ ν =
      (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        offDiagFrictionBlock rcs rc g₃ h h₀ Q μ ν *
        (U : Matrix (Fin 3) (Fin 3) ℝ) := by
  have horth : (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (U : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have hu : (U : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.unitaryGroup (Fin 3) ℝ := U.2.1
    rw [Matrix.mem_unitaryGroup_iff'] at hu
    simpa [Matrix.star_eq_conjTranspose] using hu
  ext α β
  simp only [offDiagFrictionBlock, relGenCoordGram_rotate_so3, relGenCoordDiff_rotate_so3,
    Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : (∑ k : Fin K₃, h (relGenCoordGram rcs rc g₃ Q μ ν) k *
      (∑ γ : Fin 3, relGenCoordDiff rcs rc g₃ Q μ ν k γ * (U : Matrix (Fin 3) (Fin 3) ℝ) γ α) *
      (∑ δ : Fin 3, relGenCoordDiff rcs rc g₃ Q μ ν k δ * (U : Matrix (Fin 3) (Fin 3) ℝ) δ β)) =
      ∑ δ : Fin 3, (∑ γ : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℝ) γ α *
        (∑ k : Fin K₃, h (relGenCoordGram rcs rc g₃ Q μ ν) k *
          relGenCoordDiff rcs rc g₃ Q μ ν k γ * relGenCoordDiff rcs rc g₃ Q μ ν k δ)) *
        (U : Matrix (Fin 3) (Fin 3) ℝ) δ β := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : h₀ (relGenCoordGram rcs rc g₃ Q μ ν) * (1 : Matrix (Fin 3) (Fin 3) ℝ) α β =
      ∑ δ : Fin 3, (∑ γ : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℝ) γ α *
        (h₀ (relGenCoordGram rcs rc g₃ Q μ ν) * (1 : Matrix (Fin 3) (Fin 3) ℝ) γ δ)) *
        (U : Matrix (Fin 3) (Fin 3) ℝ) δ β := by
    have hentry : (((U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (U : Matrix (Fin 3) (Fin 3) ℝ)) α β) = (1 : Matrix (Fin 3) (Fin 3) ℝ) α β := by
      rw [horth]
    rw [← hentry]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [← add_mul, ← Finset.sum_add_distrib]
  refine congrArg (· * (U : Matrix (Fin 3) (Fin 3) ℝ) δ β) ?_
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  ring

/-- $\mathrm{SO}(3)$-rotational equivariance of the full friction tensor
$\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}\mathcal{U}) =
\mathcal{U}^T \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) \mathcal{U}$. -/
theorem frictionTensor_rotate_so3 (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ ν : Fin M × Fin m) :
    frictionTensor rcs rc g₃ h h₀ (rotateGlobalCG Q U) μ ν =
      (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        frictionTensor rcs rc g₃ h h₀ Q μ ν *
        (U : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp only [frictionTensor]
  split_ifs with heq
  · simp_rw [offDiagFrictionBlock_rotate_so3]
    rw [Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum, Finset.sum_mul]
  · exact offDiagFrictionBlock_rotate_so3 rcs rc g₃ h h₀ Q U μ ν

/-- Counterexample showing that the literal matrix conjugation order
$\mathcal{U}\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q})\mathcal{U}^T$ stated in Eq. (17)
(`eq:memory_symmetry_condition`) fails under right multiplication
$\mathbf{Q} \mapsto \mathbf{Q}\mathcal{U}$ for non-symmetric $\mathcal{U} \in \mathrm{SO}(3)$:
the true right-action equivariance is
$\mathcal{U}^T \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) \mathcal{U}$ (`frictionTensor_rotate_so3`). -/
theorem frictionTensor_rotate_so3_literal_conj_false :
    ∃ (M m K₃ : ℕ) (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
      (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
      (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
      (Q : GlobalCGPos M m) (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (μ ν : Fin M × Fin m),
      frictionTensor rcs rc g₃ h h₀ (rotateGlobalCG Q U) μ ν ≠
        (U : Matrix (Fin 3) (Fin 3) ℝ) *
          frictionTensor rcs rc g₃ h h₀ Q μ ν *
          (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  let Umat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  have hUmem : Umat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Umat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
    · norm_num [Umat, Matrix.det_fin_three]
  let U : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨Umat, hUmem⟩
  let Q : GlobalCGPos 2 1 := Matrix.of fun μ α ↦
    if μ.1 = 0 ∧ (α = 0 ∨ α = 2) then 1 else 0
  let g₃ : (Fin 4 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 0
  let h : Matrix (Fin 1) (Fin 1) ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let h₀ : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ ↦ 0
  refine ⟨2, 1, 1, 1, 2, g₃, h, h₀, Q, U, (0, 0), (1, 0), ?_⟩
  intro heq
  have h12 := congrArg (fun M' : Matrix (Fin 3) (Fin 3) ℝ ↦ M' 1 2) heq
  rw [frictionTensor_rotate_so3] at h12
  have hQ0 : frictionTensor 1 2 g₃ h h₀ Q (0, 0) (1, 0) =
      Matrix.of fun α β : Fin 3 ↦ (if α = 0 ∨ α = 2 then (1 : ℝ) else 0) *
        (if β = 0 ∨ β = 2 then 1 else 0) := by
    ext α β
    simp only [frictionTensor, offDiagFrictionBlock, relGenCoordDiff, genCoordFeature,
      g₃, h, h₀, Q, Matrix.of_apply, Fin.sum_univ_one, zero_mul, ite_self, Finset.sum_const_zero,
      add_zero, one_mul]
    fin_cases α <;> fin_cases β <;> simp
  rw [hQ0] at h12
  simp only [U, Umat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three] at h12
  norm_num at h12

/-- Molecular permutation equivariance of the friction tensor:
$\boldsymbol{\Xi}_{(I, i), (J, j)}(\sigma \cdot \mathbf{Q}) =
\boldsymbol{\Xi}_{(\sigma I, i), (\sigma J, j)}(\mathbf{Q})$ for every $\sigma \in S_M$. -/
theorem frictionTensor_permute_molecules (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (σ : Equiv.Perm (Fin M)) (Q : GlobalCGPos M m) (μ ν : Fin M × Fin m) :
    frictionTensor rcs rc g₃ h h₀ (permuteMoleculesCG σ Q) μ ν =
      frictionTensor rcs rc g₃ h h₀ Q (σ μ.1, μ.2) (σ ν.1, ν.2) := by
  let e : (Fin M × Fin m) ≃ (Fin M × Fin m) := Equiv.prodCongr σ (Equiv.refl (Fin m))
  have he : ∀ x : Fin M × Fin m, e x = (σ x.1, x.2) := fun _ ↦ rfl
  have htuple : ∀ a b, scalarPairTuple rcs rc (permuteMoleculesCG σ Q) a b =
      scalarPairTuple rcs rc Q (e a) (e b) := by
    intro a b
    have heq : decide (a.1 = b.1) = decide (σ a.1 = σ b.1) := by
      simp [σ.injective.eq_iff]
    have hsign : molPairSign a b = molPairSign (e a) (e b) := by
      simp [molPairSign, he, σ.injective.eq_iff]
    simp only [scalarPairTuple, pairDist_permuteMolecules, heq, hsign, he]
  have hneigh : ∀ a b, isNeighbor rc (permuteMoleculesCG σ Q) a b =
      isNeighbor rc Q (e a) (e b) := fun a b ↦
    isNeighbor_permuteMolecules rc σ Q a b
  have hgen : ∀ a k α, genCoordFeature rcs rc g₃ (permuteMoleculesCG σ Q) a k α =
      genCoordFeature rcs rc g₃ Q (e a) k α := by
    intro a k α
    simp only [genCoordFeature, htuple, scaledDisp_permuteMolecules, hneigh]
    simp only [permuteMoleculesCG, Matrix.of_apply, he]
    congr 1
    exact Equiv.sum_comp e fun lam ↦
      if isNeighbor rc Q (σ a.1, a.2) lam then
        g₃ (scalarPairTuple rcs rc Q (σ a.1, a.2) lam) k *
          scaledDisp rcs rc Q (σ a.1, a.2) lam α
      else 0
  have hdiff : ∀ a b k α, relGenCoordDiff rcs rc g₃ (permuteMoleculesCG σ Q) a b k α =
      relGenCoordDiff rcs rc g₃ Q (e a) (e b) k α := by
    intro a b k α
    rw [relGenCoordDiff, relGenCoordDiff, hgen, hgen]
  have hgram : ∀ a b, relGenCoordGram rcs rc g₃ (permuteMoleculesCG σ Q) a b =
      relGenCoordGram rcs rc g₃ Q (e a) (e b) := by
    intro a b
    ext k l
    simp [relGenCoordGram, hdiff]
  have hoff : ∀ a b, offDiagFrictionBlock rcs rc g₃ h h₀ (permuteMoleculesCG σ Q) a b =
      offDiagFrictionBlock rcs rc g₃ h h₀ Q (e a) (e b) := by
    intro a b
    ext α β
    simp [offDiagFrictionBlock, hgram, hdiff]
  have hμν : (μ = ν) ↔ ((σ μ.1, μ.2) = (σ ν.1, ν.2)) := by
    simp [Prod.ext_iff, σ.injective.eq_iff]
  simp only [frictionTensor]
  split_ifs with h1 h2 h2
  · congr 1
    simp_rw [hoff]
    refine Finset.sum_bij (fun lam _ ↦ e lam) ?_ ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hlam ⊢
      exact fun h_eq ↦ hlam (e.injective h_eq)
    · intro a _ b _ hab
      exact e.injective hab
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h_eq
      have happ := congrArg e h_eq
      rw [e.apply_symm_apply, he] at happ
      exact hb happ
    · intro lam _
      rfl
  · exact False.elim (h2 (hμν.mp h1))
  · exact False.elim (h1 (hμν.mpr h2))
  · exact hoff μ ν

/-- Row-sum conservation (Newton's third law) for the friction tensor:
$\sum_{\nu} \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) = 0$ for every $\mu$. -/
theorem frictionTensor_row_sum_zero (rcs rc : ℝ) (g₃ : (Fin 4 → ℝ) → Fin K₃ → ℝ)
    (h : Matrix (Fin K₃) (Fin K₃) ℝ → Fin K₃ → ℝ)
    (h₀ : Matrix (Fin K₃) (Fin K₃) ℝ → ℝ)
    (Q : GlobalCGPos M m) (μ : Fin M × Fin m) :
    ∑ ν : Fin M × Fin m, frictionTensor rcs rc g₃ h h₀ Q μ ν = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
  have hdiag : frictionTensor rcs rc g₃ h h₀ Q μ μ =
      -∑ lam ∈ Finset.univ.erase μ, offDiagFrictionBlock rcs rc g₃ h h₀ Q μ lam := by
    simp [frictionTensor]
  have hoff : ∑ ν ∈ Finset.univ.erase μ, frictionTensor rcs rc g₃ h h₀ Q μ ν =
      ∑ ν ∈ Finset.univ.erase μ, offDiagFrictionBlock rcs rc g₃ h h₀ Q μ ν := by
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hne : μ ≠ ν := Ne.symm (Finset.ne_of_mem_erase hν)
    simp [frictionTensor, hne]
  rw [hdiag, hoff, neg_add_cancel]

/-- Newton's third law for total coarse-grained forces:
when atomic pair forces satisfy $\mathbf{f}^{IJ}_{nl} = -\mathbf{f}^{JI}_{ln}$ and the CG
weights satisfy $\sum_{i=1}^m w_{ni} = 1$, the total CG force vanishes identically:
$\sum_{I=1}^M \sum_{i=1}^m \mathbf{F}^I_i = 0$. -/
theorem newton_third_law_cg_force {N_m : ℕ}
    (W : Matrix (Fin N_m) (Fin m) ℝ) (hrow : ∀ n : Fin N_m, (∑ i : Fin m, W n i) = 1)
    (fPair : Fin M → Fin M → Fin N_m → Fin N_m → Fin 3 → ℝ)
    (hanti : ∀ I J n l α, fPair I J n l α = -fPair J I l n α) (α : Fin 3) :
    ∑ I : Fin M, ∑ i : Fin m,
      (∑ n : Fin N_m, W n i * ∑ J : Fin M, ∑ l : Fin N_m, fPair I J n l α) = 0 := by
  have hcollapse : ∀ I : Fin M,
      (∑ i : Fin m, ∑ n : Fin N_m, W n i * ∑ J : Fin M, ∑ l : Fin N_m, fPair I J n l α) =
      ∑ n : Fin N_m, ∑ J : Fin M, ∑ l : Fin N_m, fPair I J n l α := by
    intro I
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, hrow n, one_mul]
  simp_rw [hcollapse]
  have hself :
      (∑ I : Fin M, ∑ n : Fin N_m, ∑ J : Fin M, ∑ l : Fin N_m, fPair I J n l α) =
      -(∑ I : Fin M, ∑ n : Fin N_m, ∑ J : Fin M, ∑ l : Fin N_m, fPair I J n l α) := by
    conv_lhs =>
      arg 2
      ext I
      rw [Finset.sum_comm (f := fun n J ↦ ∑ l : Fin N_m, fPair I J n l α)]
    conv_lhs =>
      rw [Finset.sum_comm (f := fun I J ↦ ∑ n : Fin N_m, ∑ l : Fin N_m, fPair I J n l α)]
      arg 2
      ext J
      rw [Finset.sum_comm (f := fun I n ↦ ∑ l : Fin N_m, fPair I J n l α)]
      arg 2
      ext n
      rw [Finset.sum_comm (f := fun I l ↦ fPair I J n l α)]
    have hneg : (∑ J : Fin M, ∑ n : Fin N_m, ∑ l : Fin N_m, ∑ I : Fin M, fPair I J n l α) =
        ∑ J : Fin M, ∑ n : Fin N_m, ∑ l : Fin N_m, ∑ I : Fin M, -fPair J I l n α := by
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun n _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun I _ ↦ hanti I J n l α
    rw [hneg]
    simp only [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm (f := fun n l ↦ ∑ I : Fin M, fPair J I l n α)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Finset.sum_comm (f := fun n I ↦ fPair J I l n α)
  linarith

/-- Positive semidefiniteness of $A A^T$ for any real matrix $A$. -/
private theorem real_mul_transpose_posSemidef {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (A * Aᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  · have hquad : star x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = ∑ k : Fin q, (∑ i : Fin p, A i k * x i) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      trans ∑ i : Fin p, ∑ k : Fin q, ∑ j : Fin p, x i * (A i k * A j k * x j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (f := fun j k ↦ x i * (A i k * A j k * x j))]
      · rw [Finset.sum_comm (f := fun i k ↦ ∑ j : Fin p, x i * (A i k * A j k * x j))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Lyapunov stability condition for the non-Markovian coupling matrix
$\hat{\boldsymbol{\Lambda}} = \hat{\mathbf{L}}\hat{\mathbf{L}}^T + \hat{\mathbf{L}}^a$
with skew-symmetric $\hat{\mathbf{L}}^a$ ($(\hat{\mathbf{L}}^a)^T = -\hat{\mathbf{L}}^a$):
$\hat{\boldsymbol{\Lambda}} + \hat{\boldsymbol{\Lambda}}^T = 2\,\hat{\mathbf{L}}\hat{\mathbf{L}}^T$
is positive semidefinite. -/
theorem lyapunov_coupling_posSemidef {D : ℕ}
    (L La : Matrix (Fin D) (Fin D) ℝ) (hLa : Laᵀ = -La) :
    ((L * Lᵀ + La) + (L * Lᵀ + La)ᵀ).PosSemidef := by
  have hsymm : (L * Lᵀ + La) + (L * Lᵀ + La)ᵀ = L * Lᵀ + L * Lᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hLa]
    abel
  rw [hsymm]
  exact (real_mul_transpose_posSemidef L).add (real_mul_transpose_posSemidef L)

/-- Kronecker-extended Lyapunov stability condition for
$\boldsymbol{\Lambda} = \hat{\boldsymbol{\Lambda}} \otimes_K I_{K}$:
$\boldsymbol{\Lambda} + \boldsymbol{\Lambda}^T$ is positive semidefinite. -/
theorem lyapunov_kronecker_posSemidef {D K : ℕ}
    (L La : Matrix (Fin D) (Fin D) ℝ) (hLa : Laᵀ = -La) :
    let Λ := Matrix.kronecker (L * Lᵀ + La) (1 : Matrix (Fin K) (Fin K) ℝ)
    (Λ + Λᵀ).PosSemidef := by
  intro Λ
  have hsymm : Λ + Λᵀ =
      Matrix.kronecker (L * Lᵀ + L * Lᵀ) (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    have hLa_ij : La i j = -La j i := by
      have h := congrFun (congrFun hLa j) i
      simpa [Matrix.transpose_apply] using h
    simp only [Λ, Matrix.add_apply, Matrix.transpose_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      have hmul_ji : ∑ x : Fin D, L j x * L i x = ∑ x : Fin D, L i x * L j x :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      linarith
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk]
  rw [hsymm, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      have h1 : ∑ r : Fin D, L j r * L i r = ∑ r : Fin D, L i r * L j r :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [h1]
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk]
  · have hquad : star x ⬝ᵥ (Matrix.kronecker (L * Lᵀ + L * Lᵀ)
        (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ x) =
        ∑ k : Fin K, 2 * ∑ r : Fin D, (∑ i : Fin D, L i r * x (i, k)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.kronecker,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm (f := fun i k ↦
        ∑ j : Fin D, x (i, k) * ((L * Lᵀ + L * Lᵀ) i j * x (j, k)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (∑ i : Fin D, ∑ j : Fin D,
            x (i, k) * ((L * Lᵀ + L * Lᵀ) i j * x (j, k))) =
          (∑ i : Fin D, ∑ j : Fin D, x (i, k) * ((L * Lᵀ) i j * x (j, k))) +
          (∑ i : Fin D, ∑ j : Fin D, x (i, k) * ((L * Lᵀ) i j * x (j, k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.add_apply]
        ring
      rw [hk, ← two_mul, ← Finset.mul_sum]
      refine congrArg ((2 : ℝ) * ·) ?_
      conv_lhs =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      conv_rhs =>
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
      trans ∑ i : Fin D, ∑ r : Fin D, ∑ j : Fin D, x (i, k) * (L i r * L j r * x (j, k))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (f := fun j r ↦ x (i, k) * (L i r * L j r * x (j, k)))]
      · rw [Finset.sum_comm (f := fun i r ↦ ∑ j : Fin D, x (i, k) * (L i r * L j r * x (j, k)))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)

end FrictionAndDissipation

end Papers.arxiv_2409_11519
