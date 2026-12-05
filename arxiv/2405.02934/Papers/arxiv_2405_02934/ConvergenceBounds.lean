module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu,
   Haifeng Song, "Projected gradient descent algorithm for $\textit{ab initio}$ crystal
   structure relaxation under a fixed unit cell volume", arXiv:2405.02934 (v1),
   https://arxiv.org/abs/2405.02934v1, DOI: https://doi.org/10.1103/PhysRevB.109.224108. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2405_02934.Geometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Analytical Bounds and Lipschitz Constants for Fixed-Volume Crystal Relaxation

Foundational analytical estimates for the global convergence proof of `PANBB`:

1. **Product configuration space & force operators**: `ConfigProd`, `prodConfig`, `prodEnergy`,
   `atomicForce`, `latticeForce`, gradient splitting (`gradient_prodEnergy_eq`), and continuity
   of forces and tangent-space projections (`continuous_atomicForce`, `continuous_latticeForce`,
   `continuousOn_reciprocalLattice`, `continuousOn_projectLatticeForce`).
2. **Regularity & coercivity assumptions**: `IsLocallyLipschitzGrad`, `IsCoerciveOnFeasible`,
   equivalence with the $\ell^2$-operator norm formulation (`isCoerciveOnFeasible_iff_l2_opNorm`),
   and boundedness, compactness, and attainment on sublevel sets
   (`isBounded_sublevelFeasibleSet`, `isCompact_sublevelFeasibleSet`,
   `exists_isMinOn_sublevelFeasibleSet`).
3. **Uniform sublevel bounds & minimum singular value estimate**: `min_singularValue_ge_of_det_eq`
   and `sublevel_uniform_bound`.
4. **Local Lipschitz constants & backtracking iteration bounds**: `gradBall`,
   `gradLipschitzOnBall`, `latticeEnergyLipschitzOnBall`, `scalingErrorConst`,
   `rawBacktrackingBound`, `backtrackingBound`, and `backtrackingBound_le_spec`.

## Source correspondence

Corresponds to `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`),
Section II.C and Appendix A:
* Assumptions 1 and 2: `IsLocallyLipschitzGrad`, `IsCoerciveOnFeasible`,
  `isCoerciveOnFeasible_iff_l2_opNorm`.
* Lemma 1: `min_singularValue_ge_of_det_eq`, `sublevel_uniform_bound`.
* Eq. (A4) (`eqn:constants`): `gradBall`, `gradLipschitzOnBall`, `latticeEnergyLipschitzOnBall`,
  `scalingErrorConst`, `rawBacktrackingBound`, `backtrackingBound`, `backtrackingBound_le_spec`.

## Formalization Notes

* In Appendix A, Eq. (A4) (`eqn:constants`), the unclipped ceiling formula `rawBacktrackingBound`
  can be negative when step-size bounds and Lipschitz constants are small; `backtrackingBound`
  repairs this via `Nat.ceil` and `max 1 ...` inside each logarithm.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_02934

open Filter Set
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  Papers.arxiv_2405_02934 Topology

/-! ### 1. Product Configuration Space, Forces, and Continuity -/

section ProductConfigAndForces

/-- $L^2$-product Hilbert space of atomic coordinate matrices $R \in \mathbb{R}^{3 \times N}$
and lattice matrices $A \in \mathbb{R}^{3 \times 3}$. -/
abbrev ConfigProd (N : ℕ) :=
  WithLp 2 (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ)

/-- Scoped $L^2$-product normed space instance on `ConfigProd N` sharing `WithLp.instModule`. -/
@[instance_reducible]
scoped instance configProdNormedSpace (N : ℕ) : NormedSpace ℝ (ConfigProd N) where
  toModule := WithLp.instModule 2 ℝ (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ)
  norm_smul_le r x :=
    (WithLp.instProdNormedSpace 2 ℝ (Matrix (Fin 3) (Fin N) ℝ)
      (Matrix (Fin 3) (Fin 3) ℝ)).norm_smul_le r x

/-- Scoped $L^2$-product inner product space instance on `ConfigProd N`. -/
@[instance_reducible]
scoped instance configProdInnerProductSpace (N : ℕ) : InnerProductSpace ℝ (ConfigProd N) where
  toNormedSpace := configProdNormedSpace N
  inner x y := ⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ
  norm_sq_eq_re_inner x := by simp [WithLp.prod_norm_sq_eq_of_L2]
  conj_inner_symm x y := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, starRingEnd_apply, star_trivial, mul_comm]
  add_left x y z := by simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left]; ring
  smul_left x y r := by
    simp only [WithLp.smul_fst, WithLp.smul_snd, Matrix.frobenius_inner_smul_left,
      starRingEnd_apply, star_trivial]; ring

/-- Scoped `ContinuousAdd` instance on `ConfigProd N`. -/
scoped instance configProdContinuousAdd (N : ℕ) : ContinuousAdd (ConfigProd N) :=
  inferInstanceAs (ContinuousAdd (WithLp 2 ((Fin 3 → Fin N → ℝ) × (Fin 3 → Fin 3 → ℝ))))

/-- Scoped `ContinuousSMul` instance on `ConfigProd N`. -/
scoped instance configProdContinuousSMul (N : ℕ) :
    ContinuousSMul ℝ (ConfigProd N) :=
  inferInstanceAs (ContinuousSMul ℝ (WithLp 2 ((Fin 3 → Fin N → ℝ) × (Fin 3 → Fin 3 → ℝ))))

/-- Embeds a configuration pair `(R, A)` into `ConfigProd N`. -/
def prodConfig {N : ℕ} (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ConfigProd N := WithLp.toLp 2 (R, A)

theorem prodConfig_def {N : ℕ} (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    prodConfig R A = WithLp.toLp 2 (R, A) := rfl

theorem prodConfig_fst {N : ℕ} (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (WithLp.ofLp (prodConfig R A)).1 = R := rfl

theorem prodConfig_snd {N : ℕ} (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (WithLp.ofLp (prodConfig R A)).2 = A := rfl

@[simp, grind =]
theorem prodConfig_withLp_fst {N : ℕ}
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    WithLp.fst (prodConfig R A) = R := rfl

@[simp, grind =]
theorem prodConfig_withLp_snd {N : ℕ}
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    WithLp.snd (prodConfig R A) = A := rfl

/-- Uncurried potential energy functional on `ConfigProd N`. -/
def prodEnergy {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (z : ConfigProd N) : ℝ := E (WithLp.ofLp z).1 (WithLp.ofLp z).2

theorem prodEnergy_def {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (z : ConfigProd N) : prodEnergy E z = E (WithLp.ofLp z).1 (WithLp.ofLp z).2 := rfl

@[simp, grind =]
theorem prodEnergy_apply {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    prodEnergy E (prodConfig R A) = E R A := rfl

/-- Atomic force $F_{\mathrm{atom}}(R, A) = -\nabla_R E(R, A)$. -/
def atomicForce {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin N) ℝ := -gradient (fun R' ↦ E R' A) R

theorem atomicForce_def {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    atomicForce E R A = -gradient (fun R' ↦ E R' A) R := rfl

/-- Lattice force $F_{\mathrm{latt}}(R, A) = -\nabla_A E(R, A)$. -/
def latticeForce {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := -gradient (fun A' ↦ E R A') A

theorem latticeForce_def {N : ℕ} (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForce E R A = -gradient (fun A' ↦ E R A') A := rfl

/-- Continuity of the canonical embedding `(R, A) ↦ prodConfig R A`. -/
theorem continuous_prodConfig {N : ℕ} :
    Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      prodConfig p.1 p.2) :=
  (WithLp.prod_continuous_toLp 2 (Matrix (Fin 3) (Fin N) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)).comp
    (continuous_fst.prodMk continuous_snd)

private lemma continuous_ofLp_configProd {N : ℕ} :
    Continuous (@WithLp.ofLp 2 (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ)) :=
  WithLp.prod_continuous_ofLp 2 (Matrix (Fin 3) (Fin N) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)

/-- Splitting of the product Fréchet gradient into atomic and lattice forces. -/
theorem gradient_prodEnergy_eq {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {R : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : DifferentiableAt ℝ (prodEnergy E) (prodConfig R A)) :
    gradient (prodEnergy E) (prodConfig R A) =
      prodConfig (-atomicForce E R A) (-latticeForce E R A) := by
  set z := prodConfig R A; set g := gradient (prodEnergy E) z
  set g₁ := (WithLp.ofLp g).1; set g₂ := (WithLp.ofLp g).2
  have htend := hasFDerivAt_iff_tendsto.mp (hasGradientAt_iff_hasFDerivAt.mp hE.hasGradientAt)
  rw [show gradient (prodEnergy E) z = g from rfl] at htend
  have hg₁ : HasGradientAt (fun R' ↦ E R' A) g₁ R := by
    rw [hasGradientAt_iff_tendsto]
    refine (htend.comp (continuous_prodConfig.comp
      (continuous_id.prodMk continuous_const)).continuousAt).congr fun R' ↦ ?_
    have hdiff : prodConfig R' A - z = prodConfig (R' - R) 0 :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (sub_self A))
    have hnorm : ‖prodConfig R' A - z‖ = ‖R' - R‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
          change ‖R' - R‖ ^ 2 + ‖(0 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = ‖R' - R‖ ^ 2; simp)
    have hinner : (InnerProductSpace.toDual ℝ (ConfigProd N) g) (prodConfig R' A - z) =
        ⟪g₁, R' - R⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, hdiff, WithLp.prod_inner_apply]
      change ⟪g₁, R' - R⟫_ℝ + ⟪g₂, (0 : Matrix (Fin 3) (Fin 3) ℝ)⟫_ℝ = ⟪g₁, R' - R⟫_ℝ; simp
    simp only [Function.comp_apply, id_eq, hnorm, hinner]; rfl
  have hg₂ : HasGradientAt (fun A' ↦ E R A') g₂ A := by
    rw [hasGradientAt_iff_tendsto]
    refine (htend.comp (continuous_prodConfig.comp
      (continuous_const.prodMk continuous_id)).continuousAt).congr fun A' ↦ ?_
    have hdiff : prodConfig R A' - z = prodConfig 0 (A' - A) :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_self R) rfl)
    have hnorm : ‖prodConfig R A' - z‖ = ‖A' - A‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
          change ‖(0 : Matrix (Fin 3) (Fin N) ℝ)‖ ^ 2 + ‖A' - A‖ ^ 2 = ‖A' - A‖ ^ 2; simp)
    have hinner : (InnerProductSpace.toDual ℝ (ConfigProd N) g) (prodConfig R A' - z) =
        ⟪g₂, A' - A⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, hdiff, WithLp.prod_inner_apply]
      change ⟪g₁, (0 : Matrix (Fin 3) (Fin N) ℝ)⟫_ℝ + ⟪g₂, A' - A⟫_ℝ = ⟪g₂, A' - A⟫_ℝ; simp
    simp only [Function.comp_apply, id_eq, hnorm, hinner]; rfl
  rw [atomicForce_def, latticeForce_def, hg₁.gradient, hg₂.gradient, neg_neg, neg_neg]
  exact WithLp.ofLp_injective 2 rfl

/-- Continuity of `atomicForce E` when `prodEnergy E` is continuously differentiable. -/
theorem continuous_atomicForce {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hdiff : Differentiable ℝ (prodEnergy E)) (hgrad : Continuous (gradient (prodEnergy E))) :
    Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      atomicForce E p.1 p.2) := by
  have heq : (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      atomicForce E p.1 p.2) =
      fun p ↦ -(WithLp.ofLp (gradient (prodEnergy E) (prodConfig p.1 p.2))).1 := by
    ext p i j; rw [gradient_prodEnergy_eq (hdiff (prodConfig p.1 p.2)), prodConfig_fst, neg_neg]
  rw [heq]
  exact ((continuous_fst.comp continuous_ofLp_configProd).comp
    (hgrad.comp continuous_prodConfig)).neg

/-- Continuity of `latticeForce E` when `prodEnergy E` is continuously differentiable. -/
theorem continuous_latticeForce {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hdiff : Differentiable ℝ (prodEnergy E)) (hgrad : Continuous (gradient (prodEnergy E))) :
    Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      latticeForce E p.1 p.2) := by
  have heq : (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      latticeForce E p.1 p.2) =
      fun p ↦ -(WithLp.ofLp (gradient (prodEnergy E) (prodConfig p.1 p.2))).2 := by
    ext p i j; rw [gradient_prodEnergy_eq (hdiff (prodConfig p.1 p.2)), prodConfig_snd, neg_neg]
  rw [heq]
  exact ((continuous_snd.comp continuous_ofLp_configProd).comp
    (hgrad.comp continuous_prodConfig)).neg

/-- Continuity of the reciprocal lattice map `A ↦ (A⁻¹)ᵀ` on `{A | A.det ≠ 0}`. -/
theorem continuousOn_reciprocalLattice :
    ContinuousOn reciprocalLattice {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} := by
  have heq : EqOn reciprocalLattice (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ((A.det)⁻¹ • A.adjugate)ᵀ)
      {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} :=
    fun A _ ↦ by rw [reciprocalLattice_def, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_transpose.comp_continuousOn
    ((ContinuousOn.inv₀ continuous_id.matrix_det.continuousOn fun _ h ↦ h).smul
      continuous_id.matrix_adjugate.continuousOn)).congr heq

/-- Continuity of `(A, Flatt) ↦ projectLatticeForce A Flatt` on `{A | A.det ≠ 0} ×ˢ univ`. -/
theorem continuousOn_projectLatticeForce :
    ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      projectLatticeForce p.1 p.2)
      ({A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ×ˢ Set.univ) := by
  have heq : EqOn
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        projectLatticeForce p.1 p.2)
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        p.2 - (⟪reciprocalLattice p.1, p.2⟫_ℝ / ‖reciprocalLattice p.1‖ ^ 2) •
          reciprocalLattice p.1)
      ({A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ×ˢ Set.univ) :=
    fun p _ ↦ projectLatticeForce_def p.1 p.2
  have hB : ContinuousOn
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ reciprocalLattice p.1)
      ({A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ×ˢ Set.univ) :=
    continuousOn_reciprocalLattice.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hquot : ContinuousOn
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        ⟪reciprocalLattice p.1, p.2⟫_ℝ / ‖reciprocalLattice p.1‖ ^ 2)
      ({A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ×ˢ Set.univ) :=
    (hB.inner continuous_snd.continuousOn).div (hB.norm.pow 2) fun p hp ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (reciprocalLattice_ne_zero hp.1))
  exact (continuous_snd.continuousOn.sub (hquot.smul hB)).congr heq

end ProductConfigAndForces

/-! ### 2. Regularity, Coercivity, and Sublevel Compactness -/

section AssumptionsAndCompactness

/-- Local Lipschitz continuous differentiability of `prodEnergy E`. -/
def IsLocallyLipschitzGrad {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  Differentiable ℝ (prodEnergy E) ∧ LocallyLipschitz (gradient (prodEnergy E))

theorem isLocallyLipschitzGrad_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsLocallyLipschitzGrad E =
      (Differentiable ℝ (prodEnergy E) ∧ LocallyLipschitz (gradient (prodEnergy E))) := rfl

@[simp, grind =]
theorem isLocallyLipschitzGrad_iff {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    IsLocallyLipschitzGrad E ↔
      Differentiable ℝ (prodEnergy E) ∧ LocallyLipschitz (gradient (prodEnergy E)) := Iff.rfl

/-- Coercivity of `E` over the constant-determinant feasible region `{A | A.det = V}`. -/
def IsCoerciveOnFeasible {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ C : ℝ, ∃ K : ℝ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
    A.det = V → (K ≤ ‖R‖ ∨ K ≤ ‖A‖) → C ≤ E R A

theorem isCoerciveOnFeasible_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V : ℝ) :
    IsCoerciveOnFeasible E V =
      (∀ C : ℝ, ∃ K : ℝ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        A.det = V → (K ≤ ‖R‖ ∨ K ≤ ‖A‖) → C ≤ E R A) := rfl

@[simp, grind =]
theorem isCoerciveOnFeasible_iff {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V : ℝ) :
    IsCoerciveOnFeasible E V ↔
      ∀ C : ℝ, ∃ K : ℝ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        A.det = V → (K ≤ ‖R‖ ∨ K ≤ ‖A‖) → C ≤ E R A := Iff.rfl

/-- Upper bound `‖A‖₂ ≤ ‖A‖_F` relating the $\ell^2$-operator norm and Frobenius norm. -/
theorem l2_opNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.toEuclideanLin, ← sq]
  calc ∑ i : m, (∑ j : n, A i j * x.ofLp j) ^ 2
      ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x.ofLp j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x.ofLp j ^ 2 :=
        (Finset.sum_mul Finset.univ _ _).symm

/-- Equivalence between Frobenius-norm coercivity (`IsCoerciveOnFeasible`) and spectral-norm
coercivity on `{A | A.det = V}`. -/
theorem isCoerciveOnFeasible_iff_l2_opNorm {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V : ℝ) :
    IsCoerciveOnFeasible E V ↔
      ∀ C : ℝ, ∃ K : ℝ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        A.det = V →
        (K ≤ @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm R ∨
         K ≤ @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A) → C ≤ E R A := by
  let opNormR := @Norm.norm (Matrix (Fin 3) (Fin N) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
  let opNormA := @Norm.norm (Matrix (Fin 3) (Fin 3) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
  rw [isCoerciveOnFeasible_iff]; constructor
  · intro h C; obtain ⟨K, hK⟩ := h C; refine ⟨max K 0, fun R A hdet hnorm ↦ hK R A hdet ?_⟩
    rcases hnorm with hR | hA
    · exact Or.inl ((le_max_left K 0).trans (hR.trans (l2_opNorm_le_frobenius R)))
    · exact Or.inr ((le_max_left K 0).trans (hA.trans (l2_opNorm_le_frobenius A)))
  · intro h C; obtain ⟨K, hK⟩ := h C; let s : ℝ := max (Real.sqrt N) (Real.sqrt 3)
    have hs_pos : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_right _ _)
    refine ⟨max K 0 * s + 1, fun R A hdet hnorm ↦ hK R A hdet ?_⟩
    rcases hnorm with hR | hA
    · have hop_nn : 0 ≤ opNormR R := by
        change 0 ≤ @Norm.norm (Matrix (Fin 3) (Fin N) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm R
        rw [Matrix.l2_opNorm_def]; exact norm_nonneg _
      have h1 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm R; rw [Fintype.card_fin] at h1
      have hRfrob : ‖R‖ ≤ s * opNormR R :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hop_nn)
      exact Or.inl ((le_max_left K 0).trans (by nlinarith [le_max_right K 0]))
    · have hop_nn : 0 ≤ opNormA A := by
        change 0 ≤ @Norm.norm (Matrix (Fin 3) (Fin 3) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm A
        rw [Matrix.l2_opNorm_def]; exact norm_nonneg _
      have h1 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A; rw [Fintype.card_fin] at h1
      have hAfrob : ‖A‖ ≤ s * opNormA A :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hop_nn)
      exact Or.inr ((le_max_left K 0).trans (by nlinarith [le_max_right K 0]))

/-- Boundedness of `sublevelFeasibleSet E V E₀` under coercivity. -/
theorem isBounded_sublevelFeasibleSet {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ} {V : ℝ}
    (hcoerc : IsCoerciveOnFeasible E V) (E₀ : ℝ) :
    Bornology.IsBounded (sublevelFeasibleSet E V E₀) := by
  obtain ⟨K, hK⟩ := hcoerc (E₀ + 1)
  rw [Metric.isBounded_iff_subset_closedBall
    (0 : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ)]
  refine ⟨max K 0, fun p hp ↦ ?_⟩
  rw [mem_sublevelFeasibleSet_iff] at hp; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hnot : ¬ (K ≤ ‖p.1‖ ∨ K ≤ ‖p.2‖) := fun h ↦ by linarith [hK p.1 p.2 hp.2 h, hp.1]
  push Not at hnot
  exact max_le (hnot.1.le.trans (le_max_left K 0)) (hnot.2.le.trans (le_max_left K 0))

/-- Compactness of `sublevelFeasibleSet E V E₀` under continuous differentiability and
coercivity. -/
theorem isCompact_sublevelFeasibleSet {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ} {V : ℝ}
    (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V) (E₀ : ℝ) :
    IsCompact (sublevelFeasibleSet E V E₀) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_sublevelFeasibleSet (hE.1.continuous.comp continuous_prodConfig) V E₀)
    (isBounded_sublevelFeasibleSet hcoerc E₀)

/-- Attainment of the global minimum of `E` on `sublevelFeasibleSet E V E₀` whenever nonempty. -/
theorem exists_isMinOn_sublevelFeasibleSet {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ} {V : ℝ}
    (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V) {E₀ : ℝ}
    (hne : (sublevelFeasibleSet E V E₀).Nonempty) :
    ∃ p ∈ sublevelFeasibleSet E V E₀,
      IsMinOn (fun q ↦ E q.1 q.2) (sublevelFeasibleSet E V E₀) p :=
  (isCompact_sublevelFeasibleSet hE hcoerc E₀).exists_isMinOn hne
    (hE.1.continuous.comp continuous_prodConfig).continuousOn

end AssumptionsAndCompactness

/-! ### 3. Minimum Singular Value Bound and Uniform Sublevel Estimates -/

section SublevelUniformBounds

private lemma frobenius_norm_sq_diagonal_fin_three (d : Fin 3 → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_three, sq, add_assoc]

/-- Lower bound `V / M ^ 2 ≤ A.minSingularValue` on the smallest singular value of a
$3 \times 3$ matrix `A` with `A.det = V > 0` and Frobenius norm `‖A‖ ≤ M`. -/
theorem min_singularValue_ge_of_det_eq {A : Matrix (Fin 3) (Fin 3) ℝ} {V M : ℝ}
    (hV : 0 < V) (hdet : A.det = V) (hM : 0 < M) (hA : ‖A‖ ≤ M) :
    V / M ^ 2 ≤ A.minSingularValue := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  obtain ⟨U, W, hUW⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  set σ : Fin 3 → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hunit_det : ∀ Q : Matrix.unitaryGroup (Fin 3) ℝ,
      |(Q : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := fun Q ↦ by
    have hmul : (Q : Matrix (Fin 3) (Fin 3) ℝ).det * (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
      have h := congrArg Matrix.det (Unitary.coe_mul_star_self Q)
      change ((Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᴴ).det =
        (1 : Matrix (Fin 3) (Fin 3) ℝ).det at h
      rwa [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h
    rcases mul_self_eq_one_iff.mp hmul with h1 | h1 <;> simp [h1]
  have hprod : σ 0 * σ 1 * σ 2 = V := by
    have hdetUW := congrArg Matrix.det hUW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, hdet] at hdetUW
    have habs := congrArg abs hdetUW
    rw [abs_of_pos hV, abs_mul, abs_mul, hunit_det U, hunit_det W, one_mul, mul_one] at habs
    change V = |σ 0 * σ 1 * σ 2| at habs
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hσ_nn 0) (hσ_nn 1)) (hσ_nn 2))] at habs
    exact habs.symm
  have hnorm_diag : ‖Matrix.diagonal σ‖ = ‖A‖ := by
    have h1 : ‖(U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal σ * W‖ = ‖Matrix.diagonal σ‖ := by
      rw [Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]
    rw [← h1]; exact congrArg norm hUW.symm
  have hdiag_sq : σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 ≤ M ^ 2 := by
    rw [← frobenius_norm_sq_diagonal_fin_three σ, hnorm_diag]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hσ0_le : σ 0 ≤ M :=
    (sq_le_sq₀ (hσ_nn 0) hM.le).mp (by nlinarith [sq_nonneg (σ 1), sq_nonneg (σ 2)])
  have hσ1_le : σ 1 ≤ M :=
    (sq_le_sq₀ (hσ_nn 1) hM.le).mp (by nlinarith [sq_nonneg (σ 0), sq_nonneg (σ 2)])
  have hV_le : V ≤ M ^ 2 * σ 2 := by
    rw [← hprod, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hσ0_le hσ1_le (hσ_nn 1) hM.le) (hσ_nn 2)
  change V / M ^ 2 ≤ σ 2
  exact (div_le_iff₀' (sq_pos_of_pos hM)).mpr hV_le

private lemma frobenius_norm_transpose_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  rfl

private lemma frobenius_norm_mul_le_real {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]
  rw [show (∑ i : n, ∑ j : p, B i j ^ 2) = ∑ k : p, ∑ j : n, B j k ^ 2 from Finset.sum_comm]
  calc ∑ i : m, ∑ k : p, (A * B) i k ^ 2
      ≤ ∑ i : m, ∑ k : p, (∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ k : p, ∑ j : n, B j k ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma exists_bound_norm_on_compact {α β : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup β] {s : Set α} (hs : IsCompact s) {f : α → β}
    (hf : ContinuousOn f s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖f x‖ ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  · obtain ⟨x₀, _, hx₀⟩ := hs.exists_isMaxOn hne hf.norm
    exact ⟨max ‖f x₀‖ 0, le_max_right _ _, fun x hx ↦ (hx₀ hx).trans (le_max_left _ _)⟩

/-- Uniform sublevel bounds on `‖R‖`, `‖A‖`, `‖reciprocalLattice A‖`, `‖atomicForce E R A‖`,
`‖transformedLatticeDir A (latticeForce E R A)‖`, and `A.minSingularValue` over
`sublevelFeasibleSet E V E₀`. -/
theorem sublevel_uniform_bound {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ} {V : ℝ}
    (hV : 0 < V) (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V) (E₀ : ℝ) :
    ∃ M > 0, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (R, A) ∈ sublevelFeasibleSet E V E₀ →
      ‖R‖ ≤ M ∧ ‖A‖ ≤ M ∧ ‖reciprocalLattice A‖ ≤ M ∧
        ‖atomicForce E R A‖ ≤ M ∧
        ‖transformedLatticeDir A (latticeForce E R A)‖ ≤ M ∧
        V / M ^ 2 ≤ A.minSingularValue := by
  obtain ⟨K, hK⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ)).mp
    (isBounded_sublevelFeasibleSet hcoerc E₀)
  let M₀ : ℝ := max K 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let box : Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) := Metric.closedBall 0 M₀
  have hsub_box : sublevelFeasibleSet E V E₀ ⊆ box :=
    hK.trans (Metric.closedBall_subset_closedBall (le_max_left K 1))
  obtain ⟨Matom, _, hMatom⟩ := exists_bound_norm_on_compact (isCompact_closedBall 0 M₀)
    (continuous_atomicForce hE.1 hE.2.continuous).continuousOn
  obtain ⟨Mlatt, _, hMlatt⟩ := exists_bound_norm_on_compact (isCompact_closedBall 0 M₀)
    (continuous_latticeForce hE.1 hE.2.continuous).continuousOn
  let MB : ℝ := (1 / V) * M₀ ^ 2; let MD : ℝ := MB * Mlatt
  let M : ℝ := max M₀ (max MB (max Matom MD))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  refine ⟨M, hM_pos, fun R A hRA ↦ ?_⟩
  have hRA_box : (R, A) ∈ box := hsub_box hRA
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hRA_box
  have hdet : A.det = V := ((mem_sublevelFeasibleSet_iff E V E₀ (R, A)).mp hRA).2
  have hB_MB : ‖reciprocalLattice A‖ ≤ MB := by
    have h1 := norm_reciprocalLattice_le hdet; rw [abs_of_pos hV] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hRA_box.2 2) (by positivity))
  have hA_M : ‖A‖ ≤ M := hRA_box.2.trans (le_max_left _ _)
  have hD_M : ‖transformedLatticeDir A (latticeForce E R A)‖ ≤ M := by
    have hmul : ‖transformedLatticeDir A (latticeForce E R A)‖ ≤
        ‖reciprocalLattice A‖ * ‖projectLatticeForce A (latticeForce E R A)‖ := by
      rw [transformedLatticeDir_def, ← frobenius_norm_transpose_real (reciprocalLattice A)]
      exact frobenius_norm_mul_le_real _ _
    have hproj := (norm_projectLatticeForce_le A (latticeForce E R A)).trans
      (hMlatt (R, A) (hsub_box hRA))
    exact (hmul.trans (mul_le_mul hB_MB hproj (norm_nonneg _) (by positivity))).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨hRA_box.1.trans (le_max_left _ _), hA_M,
    hB_MB.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hMatom (R, A) (hsub_box hRA)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hD_M, min_singularValue_ge_of_det_eq hV hdet hM_pos hA_M⟩

end SublevelUniformBounds

/-! ### 4. Local Lipschitz Constants and Backtracking Bounds -/

section LipschitzAndBacktrackingConstants

/-- Closed norm ball in `ConfigProd N` containing all atomic and intermediate lattice trials. -/
def gradBall {N : ℕ} (M αatomMax : ℝ) : Set (ConfigProd N) :=
  {z | ‖(WithLp.ofLp z).1‖ ≤ (1 + αatomMax) * M ∧ ‖(WithLp.ofLp z).2‖ ≤ (3 / 2 : ℝ) * M}

theorem gradBall_def {N : ℕ} (M αatomMax : ℝ) :
    gradBall M αatomMax =
      {z : ConfigProd N |
        ‖(WithLp.ofLp z).1‖ ≤ (1 + αatomMax) * M ∧ ‖(WithLp.ofLp z).2‖ ≤ (3 / 2 : ℝ) * M} := rfl

@[simp, grind =]
theorem mem_gradBall_iff {N : ℕ} (M αatomMax : ℝ) (z : ConfigProd N) :
    z ∈ gradBall M αatomMax ↔
      ‖(WithLp.ofLp z).1‖ ≤ (1 + αatomMax) * M ∧ ‖(WithLp.ofLp z).2‖ ≤ (3 / 2 : ℝ) * M := Iff.rfl

private lemma convex_prod_norm_box {N : ℕ} (r₁ r₂ : ℝ) :
    Convex ℝ {z : ConfigProd N | ‖(WithLp.ofLp z).1‖ ≤ r₁ ∧ ‖(WithLp.ofLp z).2‖ ≤ r₂} := by
  intro x hx y hy a b ha hb hab; rw [Set.mem_ofPred_eq] at hx hy ⊢
  change ‖a • x.fst + b • y.fst‖ ≤ r₁ ∧ ‖a • x.snd + b • y.snd‖ ≤ r₂
  refine ⟨(norm_add_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc a * ‖x.fst‖ + b * ‖y.fst‖ ≤ a * r₁ + b * r₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = r₁ := by rw [← add_mul, hab, one_mul]
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc a * ‖x.snd‖ + b * ‖y.snd‖ ≤ a * r₂ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = r₂ := by rw [← add_mul, hab, one_mul]

private lemma isCompact_prod_norm_box {N : ℕ} (r₁ r₂ : ℝ) :
    IsCompact {z : ConfigProd N | ‖(WithLp.ofLp z).1‖ ≤ r₁ ∧ ‖(WithLp.ofLp z).2‖ ≤ r₂} := by
  let S : Set (ConfigProd N) := {z | ‖(WithLp.ofLp z).1‖ ≤ r₁ ∧ ‖(WithLp.ofLp z).2‖ ≤ r₂}
  have hclosed : IsClosed S :=
    (isClosed_le (continuous_fst.comp continuous_ofLp_configProd).norm continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_ofLp_configProd).norm continuous_const)
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ConfigProd N)]
    refine ⟨Real.sqrt (max r₁ 0 ^ 2 + max r₂ 0 ^ 2), fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hz.1.trans (le_max_left r₁ 0)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hz.2.trans (le_max_left r₂ 0)) 2)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Convexity of `gradBall M αatomMax`. -/
theorem convex_gradBall {N : ℕ} (M αatomMax : ℝ) : Convex ℝ (gradBall (N := N) M αatomMax) :=
  convex_prod_norm_box _ _

/-- Compactness of `gradBall M αatomMax`. -/
theorem isCompact_gradBall {N : ℕ} (M αatomMax : ℝ) : IsCompact (gradBall (N := N) M αatomMax) :=
  isCompact_prod_norm_box _ _

private lemma exists_lipschitzOn_of_locallyLipschitz_of_isCompact
    {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    {f : α → β} (hf : LocallyLipschitz f) {s : Set α} (hs : IsCompact s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  have hcov : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K f (Metric.ball x (2 * r)) := fun x _ ↦ by
    obtain ⟨K, t, ht, hKt⟩ := hf x; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨ε / 2, half_pos hε, K, hKt.mono ?_⟩; rw [show 2 * (ε / 2) = ε by ring]; exact hball
  choose r hr K hK using hcov
  obtain ⟨t, htcov⟩ := hs.elim_nhds_subcover'
    (fun x hx ↦ Metric.ball x (r x hx)) (fun x hx ↦ Metric.ball_mem_nhds x (hr x hx))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨i, hit, _⟩ := Set.mem_iUnion₂.mp (htcov hx₀); exact ⟨i, hit⟩
  let rmin : ℝ := t.inf' ht_ne (fun x ↦ r x.1 x.2)
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hr x.1 x.2
  let Kmax : ℝ := t.sup' ht_ne (fun x ↦ (K x.1 x.2 : ℝ))
  have hKmax_nn : 0 ≤ Kmax := le_trans (K ht_ne.choose.1 ht_ne.choose.2).2
    (Finset.le_sup' (fun x : s ↦ (K x.1 x.2 : ℝ)) ht_ne.choose_spec)
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (hs.image hf.continuous).isBounded
  let L : ℝ := max Kmax (max D 0 / rmin)
  have hL_nn : 0 ≤ L := le_trans hKmax_nn (le_max_left _ _)
  refine ⟨L, hL_nn, fun x hx y hy ↦ ?_⟩
  by_cases hdist : dist x y < rmin
  · obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (htcov hx); rw [Metric.mem_ball] at hxi
    have hrle : rmin ≤ r i.1 i.2 := Finset.inf'_le (fun z ↦ r z.1 z.2) hit
    have hyi : y ∈ Metric.ball (i : α) (2 * r i.1 i.2) := by
      rw [Metric.mem_ball]
      have htri : dist y (i : α) ≤ dist x y + dist x (i : α) := by
        rw [dist_comm x y]; exact dist_triangle y x i
      linarith
    have hxi2 : x ∈ Metric.ball (i : α) (2 * r i.1 i.2) :=
      Metric.ball_subset_ball (by linarith [hr i.1 i.2]) hxi
    have hKi : (K i.1 i.2 : ℝ) ≤ L :=
      (Finset.le_sup' (fun z : s ↦ (K z.1 z.2 : ℝ)) hit).trans (le_max_left _ _)
    exact ((hK i.1 i.2).dist_le_mul x hxi2 y hyi).trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
  · push Not at hdist
    have hDxy : dist (f x) (f y) ≤ max D 0 :=
      (hD (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)).trans (le_max_left _ _)
    calc dist (f x) (f y) ≤ max D 0 := hDxy
      _ = (max D 0 / rmin) * rmin := (div_mul_cancel₀ _ hrmin_pos.ne').symm
      _ ≤ L * rmin := mul_le_mul_of_nonneg_right (le_max_right _ _) hrmin_pos.le
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_left hdist hL_nn

/-- Local gradient Lipschitz constant $L_{\nabla E}$ on `gradBall M αatomMax`. -/
def gradLipschitzOnBall {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) : ℝ :=
  sSup ((fun p : ConfigProd N × ConfigProd N ↦
    ‖gradient (prodEnergy E) p.1 - gradient (prodEnergy E) p.2‖ / ‖p.1 - p.2‖) ''
    (gradBall M αatomMax ×ˢ gradBall M αatomMax))

theorem gradLipschitzOnBall_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) :
    gradLipschitzOnBall E M αatomMax =
      sSup ((fun p : ConfigProd N × ConfigProd N ↦
        ‖gradient (prodEnergy E) p.1 - gradient (prodEnergy E) p.2‖ / ‖p.1 - p.2‖) ''
        (gradBall M αatomMax ×ˢ gradBall M αatomMax)) := rfl

/-- Nonnegativity of `gradLipschitzOnBall`. -/
theorem gradLipschitzOnBall_nonneg {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) :
    0 ≤ gradLipschitzOnBall E M αatomMax := by
  rw [gradLipschitzOnBall_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨p, _, rfl⟩; positivity

/-- Gradient Lipschitz inequality on `gradBall M αatomMax`. -/
theorem norm_gradient_sub_le_of_mem_gradBall {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hE : IsLocallyLipschitzGrad E) {M αatomMax : ℝ} {z₁ z₂ : ConfigProd N}
    (hz₁ : z₁ ∈ gradBall M αatomMax) (hz₂ : z₂ ∈ gradBall M αatomMax) :
    ‖gradient (prodEnergy E) z₁ - gradient (prodEnergy E) z₂‖ ≤
      gradLipschitzOnBall E M αatomMax * ‖z₁ - z₂‖ := by
  by_cases hne : ‖z₁ - z₂‖ = 0
  · have heq : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hne); subst heq; simp
  · have hpos : 0 < ‖z₁ - z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨K, hK_nn, hK⟩ := exists_lipschitzOn_of_locallyLipschitz_of_isCompact
      hE.2 (isCompact_gradBall M αatomMax)
    have hbdd : BddAbove ((fun p : ConfigProd N × ConfigProd N ↦
        ‖gradient (prodEnergy E) p.1 - gradient (prodEnergy E) p.2‖ / ‖p.1 - p.2‖) ''
        (gradBall M αatomMax ×ˢ gradBall M αatomMax)) := by
      refine ⟨K, ?_⟩; rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
      by_cases hp : ‖p.1 - p.2‖ = 0
      · have heq : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp); simp [heq, hK_nn]
      · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))]
        simpa only [dist_eq_norm] using hK p.1 hp₁ p.2 hp₂
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩)

/-- Local lattice energy Lipschitz constant $L_{\mathrm{latt}}$ over bounded atomic and lattice
norms. -/
def latticeEnergyLipschitzOnBall {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) : ℝ :=
  sSup ((fun t :
      Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
    |E t.1 t.2.1 - E t.1 t.2.2| / ‖t.2.1 - t.2.2‖) ''
    ({R : Matrix (Fin 3) (Fin N) ℝ | ‖R‖ ≤ (1 + αatomMax) * M} ×ˢ
      ({A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M} ×ˢ
        {A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M})))

theorem latticeEnergyLipschitzOnBall_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) :
    latticeEnergyLipschitzOnBall E M αatomMax =
      sSup ((fun t :
          Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        |E t.1 t.2.1 - E t.1 t.2.2| / ‖t.2.1 - t.2.2‖) ''
        ({R : Matrix (Fin 3) (Fin N) ℝ | ‖R‖ ≤ (1 + αatomMax) * M} ×ˢ
          ({A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M} ×ˢ
            {A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M}))) := rfl

/-- Nonnegativity of `latticeEnergyLipschitzOnBall`. -/
theorem latticeEnergyLipschitzOnBall_nonneg {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (M αatomMax : ℝ) :
    0 ≤ latticeEnergyLipschitzOnBall E M αatomMax := by
  rw [latticeEnergyLipschitzOnBall_def]
  refine Real.sSup_nonneg ?_; rintro _ ⟨t, _, rfl⟩; positivity

/-- Lattice energy Lipschitz inequality for `‖R‖ ≤ (1 + αatomMax) * M` and
`‖A₁‖, ‖A₂‖ ≤ 3 * M`. -/
theorem abs_energy_sub_le_of_norm_le {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hE : IsLocallyLipschitzGrad E) {M αatomMax : ℝ} {R : Matrix (Fin 3) (Fin N) ℝ}
    {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ} (hR : ‖R‖ ≤ (1 + αatomMax) * M)
    (hA₁ : ‖A₁‖ ≤ 3 * M) (hA₂ : ‖A₂‖ ≤ 3 * M) :
    |E R A₁ - E R A₂| ≤ latticeEnergyLipschitzOnBall E M αatomMax * ‖A₁ - A₂‖ := by
  by_cases hne : ‖A₁ - A₂‖ = 0
  · have heq : A₁ = A₂ := sub_eq_zero.mp (norm_eq_zero.mp hne); subst heq; simp
  · have hpos : 0 < ‖A₁ - A₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    let B : Set (ConfigProd N) :=
      {z | ‖(WithLp.ofLp z).1‖ ≤ (1 + αatomMax) * M ∧ ‖(WithLp.ofLp z).2‖ ≤ 3 * M}
    obtain ⟨K, hK_nn, hK⟩ := exists_bound_norm_on_compact
      (isCompact_prod_norm_box ((1 + αatomMax) * M) (3 * M)) hE.2.continuous.continuousOn
    have hmvt : ∀ z₁ ∈ B, ∀ z₂ ∈ B, |prodEnergy E z₁ - prodEnergy E z₂| ≤ K * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      simpa only [Real.norm_eq_abs, dist_eq_norm] using
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ (hasGradientAt_iff_hasFDerivAt.mp (hE.1 z).hasGradientAt).hasFDerivWithinAt)
          (fun z hz ↦ by rw [LinearIsometryEquiv.norm_map]; exact hK z hz)
          (convex_prod_norm_box _ _) hz₂ hz₁
    have hbdd : BddAbove ((fun t :
        Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        |E t.1 t.2.1 - E t.1 t.2.2| / ‖t.2.1 - t.2.2‖) ''
        ({R : Matrix (Fin 3) (Fin N) ℝ | ‖R‖ ≤ (1 + αatomMax) * M} ×ˢ
          ({A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M} ×ˢ
            {A : Matrix (Fin 3) (Fin 3) ℝ | ‖A‖ ≤ 3 * M}))) := by
      refine ⟨K, ?_⟩; rintro _ ⟨t, ⟨htR, htA₁, htA₂⟩, rfl⟩
      by_cases ht : ‖t.2.1 - t.2.2‖ = 0
      · have heq : t.2.1 = t.2.2 := sub_eq_zero.mp (norm_eq_zero.mp ht); simp [heq, hK_nn]
      · have hdiff_norm : ‖prodConfig t.1 t.2.1 - prodConfig t.1 t.2.2‖ = ‖t.2.1 - t.2.2‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖t.1 - t.1‖ ^ 2 + ‖t.2.1 - t.2.2‖ ^ 2 = ‖t.2.1 - t.2.2‖ ^ 2; simp)
        have hineq := hmvt (prodConfig t.1 t.2.1) ⟨htR, htA₁⟩ (prodConfig t.1 t.2.2) ⟨htR, htA₂⟩
        rw [prodEnergy_apply, prodEnergy_apply, hdiff_norm] at hineq
        exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht))).mpr hineq
    exact (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨(R, A₁, A₂), ⟨hR, hA₁, hA₂⟩, rfl⟩)

/-- Volume-scaling quadratic error constant $\bar M = \frac{48}{7} M^3 L_{\mathrm{latt}}$. -/
def scalingErrorConst (M Llatt : ℝ) : ℝ := (48 / 7) * M ^ 3 * Llatt

theorem scalingErrorConst_def (M Llatt : ℝ) :
    scalingErrorConst M Llatt = (48 / 7) * M ^ 3 * Llatt := rfl

theorem scalingErrorConst_nonneg {M Llatt : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ Llatt) :
    0 ≤ scalingErrorConst M Llatt := by rw [scalingErrorConst_def]; positivity

/-- Unclipped integer ceiling formula $\bar\ell$ from the paper. -/
def rawBacktrackingBound (Lgrad M Llatt αatomMax αlattMax δatom δlatt η : ℝ) : ℤ :=
  Int.ceil (max (Real.log (Lgrad * αatomMax / (2 * (1 - η))) / Real.log (1 / δatom))
    (max (Real.log ((Lgrad + 2 * scalingErrorConst M Llatt) * αlattMax / (2 * (1 - η))) /
        Real.log (1 / δlatt))
      (Real.log (2 * M * αlattMax) / Real.log (1 / δlatt))))

theorem rawBacktrackingBound_def (Lgrad M Llatt αatomMax αlattMax δatom δlatt η : ℝ) :
    rawBacktrackingBound Lgrad M Llatt αatomMax αlattMax δatom δlatt η =
      Int.ceil (max (Real.log (Lgrad * αatomMax / (2 * (1 - η))) / Real.log (1 / δatom))
        (max (Real.log ((Lgrad + 2 * scalingErrorConst M Llatt) * αlattMax / (2 * (1 - η))) /
            Real.log (1 / δlatt))
          (Real.log (2 * M * αlattMax) / Real.log (1 / δlatt)))) := rfl

/-- Repaired nonnegative backtracking iteration bound $\bar\ell \in \mathbb{N}$ using `Nat.ceil`
and `max 1 ...` inside each logarithm. -/
def backtrackingBound (Lgrad M Llatt αatomMax αlattMax δatom δlatt η : ℝ) : ℕ :=
  Nat.ceil (max (Real.log (max 1 (Lgrad * αatomMax / (2 * (1 - η)))) / Real.log (1 / δatom))
    (max (Real.log (max 1 ((Lgrad + 2 * scalingErrorConst M Llatt) * αlattMax / (2 * (1 - η)))) /
        Real.log (1 / δlatt))
      (Real.log (max 1 (2 * M * αlattMax)) / Real.log (1 / δlatt))))

theorem backtrackingBound_def (Lgrad M Llatt αatomMax αlattMax δatom δlatt η : ℝ) :
    backtrackingBound Lgrad M Llatt αatomMax αlattMax δatom δlatt η =
      Nat.ceil (max (Real.log (max 1 (Lgrad * αatomMax / (2 * (1 - η)))) / Real.log (1 / δatom))
        (max
          (Real.log (max 1 ((Lgrad + 2 * scalingErrorConst M Llatt) * αlattMax / (2 * (1 - η)))) /
            Real.log (1 / δlatt))
          (Real.log (max 1 (2 * M * αlattMax)) / Real.log (1 / δlatt)))) := rfl

private lemma mul_pow_le_one_of_nat_ceil_le {C δ : ℝ} {ℓ : ℕ} (hδ : δ ∈ Set.Ioo 0 1)
    (hℓ : Nat.ceil (Real.log (max 1 C) / Real.log (1 / δ)) ≤ ℓ) : C * δ ^ ℓ ≤ 1 := by
  have hlog_le : Real.log (max 1 C) ≤ Real.log ((1 / δ) ^ ℓ) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos (one_lt_one_div hδ.1 hδ.2))).mp (Nat.ceil_le.mp hℓ)
  have hC_le : C ≤ (1 / δ) ^ ℓ :=
    (le_max_right 1 C).trans ((Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))
      (pow_pos (one_div_pos.mpr hδ.1) ℓ)).mp hlog_le)
  calc C * δ ^ ℓ ≤ (1 / δ) ^ ℓ * δ ^ ℓ := mul_le_mul_of_nonneg_right hC_le (pow_pos hδ.1 ℓ).le
    _ = ((1 / δ) * δ) ^ ℓ := (mul_pow _ _ _).symm
    _ = 1 := by rw [one_div_mul_cancel hδ.1.ne', one_pow]

/-- Exact step-size and Lipschitz-product inequalities satisfied for any `ℓ ≥ backtrackingBound`. -/
theorem backtrackingBound_le_spec
    {Lgrad M Llatt αatomMax αlattMax δatom δlatt η : ℝ} {ℓ : ℕ}
    (hM : 0 < M) (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hη : η ∈ Set.Ioo 0 1)
    (hℓ : backtrackingBound Lgrad M Llatt αatomMax αlattMax δatom δlatt η ≤ ℓ) :
    let Mbar := scalingErrorConst M Llatt
    αlattMax * δlatt ^ ℓ ≤ 1 / (2 * M) ∧
      Lgrad * (αatomMax * δatom ^ ℓ) ≤ 2 * (1 - η) ∧
      (Lgrad + 2 * Mbar) * (αlattMax * δlatt ^ ℓ) ≤ 2 * (1 - η) := by
  intro Mbar; rw [backtrackingBound_def] at hℓ
  have h1 : αlattMax * δlatt ^ ℓ ≤ 1 / (2 * M) := by
    rw [le_div_iff₀' (by positivity)]
    linarith [mul_pow_le_one_of_nat_ceil_le hδlatt
      ((Nat.ceil_mono ((le_max_right _ _).trans (le_max_right _ _))).trans hℓ)]
  have h1η : 0 < 2 * (1 - η) := by linarith [hη.2]
  have hdiv2 := mul_pow_le_one_of_nat_ceil_le hδatom ((Nat.ceil_mono (le_max_left _ _)).trans hℓ)
  rw [div_mul_eq_mul_div] at hdiv2
  have h2 : Lgrad * (αatomMax * δatom ^ ℓ) ≤ 2 * (1 - η) := by
    rw [← mul_assoc]; exact (div_le_one h1η).mp hdiv2
  have hdiv3 := mul_pow_le_one_of_nat_ceil_le hδlatt
    ((Nat.ceil_mono ((le_max_left _ _).trans (le_max_right _ _))).trans hℓ)
  rw [div_mul_eq_mul_div] at hdiv3
  have h3 : (Lgrad + 2 * Mbar) * (αlattMax * δlatt ^ ℓ) ≤ 2 * (1 - η) := by
    rw [← mul_assoc]; exact (div_le_one h1η).mp hdiv3
  exact ⟨h1, h2, h3⟩

end LipschitzAndBacktrackingConstants

end Papers.arxiv_2405_02934
