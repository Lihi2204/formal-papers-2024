/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_03086.GKSIsomorphism

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2408_03086.ChoiIsomorphism

/-!
# Time-Dependent GKS Isomorphism and the GKS Differential Equation

Formalization of Subsection 6.1 of `GCI_8.tex`
(arXiv:2408.03086): the GKS representation of smooth time-dependent completely positive
trace-preserving evolutions, canonical operator and superoperator time derivatives, the time-local
generator $\mathcal{K}(t) = \mathcal{V}'(t)\mathcal{V}(t)^{-1}$ and the GKS equation, sharp
non-complete positivity of nonzero trace-annihilating superoperators with a smooth $N = 2$ unitary
evolution witness, operator and GKS-matrix characterizations of trace annihilation, the
Hilbert–Schmidt basis multiplication law (including disproof and repair of ),
and the state-independent linear differential equation for the GKS matrix $g(t)$.

## Main declarations

- **Time-dependent CPTP evolution**: `IsCompletelyPositive.isHermiticityPreserving`,
  `IsCompletelyPositive.isDensityOp_apply`,
  `isTracePreservingOp_iff_sum_gksMatrix_of_isHermiticityPreserving`,
  `evolution_gksMatrix_properties`.
- **Operator and superoperator time derivatives**: `HasOpDerivAt`, `HasOpDerivAt.unique`,
  `hasOpDerivAt_iff_opToMatrix`, `hasOpDerivAt_iff_toContinuousLinearMap`,
  `hasOpDerivAt_iff_hsBasis`, `HasOpDerivAt.trace`, `HasOpDerivAt.starOp`,
  `HasOpDerivAt.isSelfAdjoint`, `HasOpDerivAt.comp`, `HasSuperOpDerivAt`,
  `HasSuperOpDerivAt.unique`, `hasSuperOpDerivAt_iff_gksMatrix`,
  `hasOpDerivAt_evolution_eq_sum_gksMatrix`.
- **Time-local GKS generator and non-complete positivity**: `gksGeneratorOp`,
  `IsHermiticityPreserving.symm_of_linearEquiv`, `HasSuperOpDerivAt.isHermiticityPreserving`,
  `HasSuperOpDerivAt.isTraceAnnihilatingOp`, `gksGeneratorOp_mapsTo_tracelessHermitianSubspace`,
  `hasOpDerivAt_gks_equation`, `isCompletelyPositive_iff_eq_zero_of_isTraceAnnihilatingOp`,
  `exists_unitary_cptp_non_cp_gksGeneratorOp_witness`.
- **Trace-annihilation characterizations**: `trace_apply_eq_trace_sum_gksMatrix_mul`,
  `isTraceAnnihilatingOp_iff_sum_gksMatrix`, `isTraceAnnihilatingOp_iff_forall_isDensityOp`,
  `sum_gksMatrix_eq_zero_iff_forall_isDensityOp_image`, `trace_sum_smul_star_comp_eq_matrix_trace`,
  `trace_gksMatrix_eq_zero_of_isTraceAnnihilatingOp`,
  `exists_trace_gksMatrix_zero_not_isTraceAnnihilatingOp`.
- **Multiplication law and GKS matrix differential equation**:
  `comp_eq_sum_gksMultTensor`, `gksMultTensor_eq_iff`, `star_comp_star_eq_sum_gksMultTensor`,
  `star_comp_star_eq_printed_of_isSelfAdjoint`, `erratum_3a_multFastFast_counterexample`,
  `comp_apply_eq_fourfold_sum_gksMatrix`, `gksEvolutionTensor`,
  `comp_apply_eq_sum_gksEvolutionTensor`, `gksMatrix_comp`,
  `hasDerivAt_gksMatrix_eq_sum_gksEvolutionTensor`, `hasDerivAt_gksMatrix_gksGeneratorOp`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.1,
 (`evolution_gksMatrix_properties`),
(`hasSuperOpDerivAt_iff_gksMatrix`, `hasOpDerivAt_evolution_eq_sum_gksMatrix`),  and
 (`gksGeneratorOp`, `gksGeneratorOp_mapsTo_tracelessHermitianSubspace`,
`hasOpDerivAt_gks_equation`, `isCompletelyPositive_iff_eq_zero_of_isTraceAnnihilatingOp`,
`exists_unitary_cptp_non_cp_gksGeneratorOp_witness`),  and
(`trace_apply_eq_trace_sum_gksMatrix_mul`, `isTraceAnnihilatingOp_iff_sum_gksMatrix`,
`isTraceAnnihilatingOp_iff_forall_isDensityOp`,
`sum_gksMatrix_eq_zero_iff_forall_isDensityOp_image`),
(`trace_sum_smul_star_comp_eq_matrix_trace`, `trace_gksMatrix_eq_zero_of_isTraceAnnihilatingOp`,
`exists_trace_gksMatrix_zero_not_isTraceAnnihilatingOp`),
(`comp_apply_eq_fourfold_sum_gksMatrix`),  (`comp_eq_sum_gksMultTensor`,
`gksMultTensor_eq_iff`),  (`star_comp_star_eq_sum_gksMultTensor`,
`erratum_3a_multFastFast_counterexample`),
(`comp_apply_eq_sum_gksEvolutionTensor`), and  (`gksEvolutionTensor`,
`gksMatrix_comp`, `hasDerivAt_gksMatrix_eq_sum_gksEvolutionTensor`,
`hasDerivAt_gksMatrix_gksGeneratorOp`).

## Formalization notes

- Equation  in `GCI_8.tex` prints
  $F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu$, omitting the adjoint on
  $F_\mu$ on the right-hand side; `erratum_3a_multFastFast_counterexample` disproves the printed
  identity on `EuclideanSpace ℂ (Fin 2)` using `matrixUnitBasis`, while
  `star_comp_star_eq_sum_gksMultTensor` proves the repaired identity
  $F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu^*$ (which is what yields
  $F_\lambda \rho_0 F_\mu^*$ in  and ).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2408_03086

/-! ### 1. Time-dependent completely positive trace-preserving evolution -/

section TimeDependentEvolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every completely positive linear superoperator on $L(\mathcal{H})$ is
Hermiticity-preserving. -/
theorem IsCompletelyPositive.isHermiticityPreserving
    {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hℰ : IsCompletelyPositive ℰ) :
    IsHermiticityPreserving ℰ := by
  let e := stdOrthonormalBasis ℂ H
  have hF := isHSOrthonormalBasis_matrixUnitOp e
  exact (isHermiticityPreserving_iff_isHermitian_gksMatrix hF ℰ).mpr
    ((isCompletelyPositive_iff_posSemidef_gksMatrix hF ℰ).mp hℰ).isHermitian

/-- Every completely positive trace-preserving superoperator maps density operators
($\rho_0 \in \mathsf{B}_1^+(\mathcal{H})$) to density operators. -/
theorem IsCompletelyPositive.isDensityOp_apply
    {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hCP : IsCompletelyPositive ℰ)
    (hTP : IsTracePreservingOp ℰ) {ρ₀ : H →ₗ[ℂ] H} (hρ₀ : IsDensityOp ρ₀) :
    IsDensityOp (ℰ ρ₀) :=
  ⟨hCP.isPositive hρ₀.1, (hTP ρ₀).trans hρ₀.2⟩

/-- For a Hermiticity-preserving superoperator $\mathcal{E}$, trace preservation is equivalent to
$\sum_{\alpha,\beta} g^{\alpha\beta} F_\beta^* F_\alpha = 1$. -/
theorem isTracePreservingOp_iff_sum_gksMatrix_of_isHermiticityPreserving
    {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving ℰ) :
    IsTracePreservingOp ℰ ↔ ∑ a, ∑ b, gksMatrix F ℰ a b • (star (F b) ∘ₗ F a) = 1 := by
  have hHerm : (gksMatrix F ℰ).IsHermitian :=
    (isHermiticityPreserving_iff_isHermitian_gksMatrix hF ℰ).mp hHP
  rw [isTracePreservingOp_iff_gksMatrix hF ℰ]
  have hswap :
      (∑ a, ∑ b, star (gksMatrix F ℰ a b) • (star (F a) ∘ₗ F b)) =
        ∑ a, ∑ b, gksMatrix F ℰ a b • (star (F b) ∘ₗ F a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hab := congrArg (fun M : Matrix α α ℂ ↦ M b a) hHerm.eq
    simp only [Matrix.conjTranspose_apply] at hab
    rw [hab]
  rw [hswap]

/-- Time-dependent CPTP evolution in the GKS representation: if $\mathcal{V}(t)$ is completely
positive and trace-preserving at time $t$ (for example $t \in [0, T)$ or $t \in [0, \infty)$),
then its GKS matrix $g(t)$ in any Hilbert–Schmidt orthonormal basis $F$ is positive semidefinite
and Hermitian, $\mathcal{V}(t)$ is Hermiticity-preserving, $\sum_{\alpha,\beta} g^{\alpha\beta}(t)
F_\beta^* F_\alpha = 1$, $\mathcal{V}(t)\rho_0 = \sum_{\alpha,\beta} g^{\alpha\beta}(t) F_\alpha
\rho_0 F_\beta^*$, and $\mathcal{V}(t)$ preserves density operators. -/
theorem evolution_gksMatrix_properties {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ)
    (hCP : IsCompletelyPositive (𝒱 t)) (hTP : IsTracePreservingOp (𝒱 t)) :
    (gksMatrix F (𝒱 t)).PosSemidef ∧
      (gksMatrix F (𝒱 t)).IsHermitian ∧
      IsHermiticityPreserving (𝒱 t) ∧
      ∑ a, ∑ b, gksMatrix F (𝒱 t) a b • (star (F b) ∘ₗ F a) = 1 ∧
      (∀ ρ₀ : H →ₗ[ℂ] H,
        𝒱 t ρ₀ = ∑ a, ∑ b, gksMatrix F (𝒱 t) a b • (F a ∘ₗ ρ₀ ∘ₗ star (F b))) ∧
      (∀ ρ₀ : H →ₗ[ℂ] H, IsDensityOp ρ₀ → IsDensityOp (𝒱 t ρ₀)) := by
  have hpsd : (gksMatrix F (𝒱 t)).PosSemidef :=
    (isCompletelyPositive_iff_posSemidef_gksMatrix hF (𝒱 t)).mp hCP
  have hHP : IsHermiticityPreserving (𝒱 t) := hCP.isHermiticityPreserving
  exact ⟨hpsd, hpsd.isHermitian, hHP,
    (isTracePreservingOp_iff_sum_gksMatrix_of_isHermiticityPreserving hF hHP).mp hTP,
    eq_sum_gksMatrix hF (𝒱 t), fun _ hρ₀ ↦ hCP.isDensityOp_apply hTP hρ₀⟩

end TimeDependentEvolution

/-! ### 2. Time derivatives of operator and superoperator families -/

section OperatorAndSuperoperatorDerivatives
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Time differentiability of an operator-valued curve $\rho : \mathbb{R} \to L(\mathcal{H})$ at
$t \in \mathbb{R}$ with derivative $\rho' \in L(\mathcal{H})$, characterized canonically via every
Hilbert–Schmidt pairing $s \mapsto \langle X \mid \rho(s) \rangle$. -/
def HasOpDerivAt (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) : Prop :=
  ∀ X : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (ρ s)) (hsInner X ρ') t

theorem hasOpDerivAt_def (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt ρ ρ' t =
      ∀ X : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (ρ s)) (hsInner X ρ') t := by
  rfl

@[simp, grind =] theorem hasOpDerivAt_iff (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt ρ ρ' t ↔
      ∀ X : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (ρ s)) (hsInner X ρ') t := by
  rfl

/-- Uniqueness of the operator time derivative at $t$. -/
theorem HasOpDerivAt.unique {ρ : ℝ → H →ₗ[ℂ] H} {ρ₁' ρ₂' : H →ₗ[ℂ] H} {t : ℝ}
    (h₁ : HasOpDerivAt ρ ρ₁' t) (h₂ : HasOpDerivAt ρ ρ₂' t) : ρ₁' = ρ₂' := by
  rw [hasOpDerivAt_iff] at h₁ h₂
  exact hsInner_ext_left fun X ↦ (h₁ X).unique (h₂ X)

/-- `HasOpDerivAt` is equivalent to entrywise differentiability of `opToMatrix e (ρ ·)` in any
orthonormal basis $e$ of $\mathcal{H}$. -/
theorem hasOpDerivAt_iff_opToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt ρ ρ' t ↔
      ∀ i j : ι, HasDerivAt (fun s ↦ opToMatrix e (ρ s) i j) (opToMatrix e ρ' i j) t := by
  rw [hasOpDerivAt_iff]
  constructor
  · intro h i j
    simpa only [opToMatrix_apply, ← hsInner_matrixUnitOp_left] using h (matrixUnitOp e i j)
  · intro h X
    have hfun (Y : H →ₗ[ℂ] H) :
        hsInner X Y = ∑ i : ι, ∑ j : ι, star ⟪e i, X (e j)⟫_ℂ * opToMatrix e Y i j := by
      conv_lhs => rw [op_eq_sum_matrixUnitOp e X]
      simp only [hsInner_sum_left, hsInner_smul_left, hsInner_matrixUnitOp_left, opToMatrix_apply]
    simp_rw [hfun]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).const_mul _

/-- `HasOpDerivAt` is equivalent to normed-space differentiability of
`s ↦ LinearMap.toContinuousLinearMap (ρ s)` in `H →L[ℂ] H`. -/
theorem hasOpDerivAt_iff_toContinuousLinearMap (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt ρ ρ' t ↔
      HasDerivAt (fun s ↦ LinearMap.toContinuousLinearMap (ρ s))
        (LinearMap.toContinuousLinearMap ρ') t := by
  let e := stdOrthonormalBasis ℂ H
  rw [hasOpDerivAt_iff]
  constructor
  · intro h
    have hexp (Y : H →ₗ[ℂ] H) :
        LinearMap.toContinuousLinearMap Y =
          ∑ i, ∑ j, hsInner (matrixUnitOp e i j) Y •
            LinearMap.toContinuousLinearMap (matrixUnitOp e i j) := by
      conv_lhs => rw [op_eq_sum_matrixUnitOp e Y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hsInner_matrixUnitOp_left]
    have hfn : (fun s ↦ LinearMap.toContinuousLinearMap (ρ s)) =
        fun s ↦ ∑ i, ∑ j, hsInner (matrixUnitOp e i j) (ρ s) •
          LinearMap.toContinuousLinearMap (matrixUnitOp e i j) :=
      funext fun s ↦ hexp (ρ s)
    rw [hfn, hexp ρ']
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h (matrixUnitOp e i j)).smul_const _
  · intro h X
    have hexp (Y : H →ₗ[ℂ] H) :
        hsInner X Y = ∑ i, ⟪X (e i), LinearMap.toContinuousLinearMap Y (e i)⟫_ℂ := by
      simpa using hsInner_eq_sum_inner e X Y
    simp_rw [hexp]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have heval : HasDerivAt (fun s ↦ LinearMap.toContinuousLinearMap (ρ s) (e i))
        (LinearMap.toContinuousLinearMap ρ' (e i)) t :=
      ((ContinuousLinearMap.apply ℂ H (e i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    exact ((innerSL ℂ (X (e i))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t heval

/-- `HasOpDerivAt` is equivalent to differentiability of all coordinates in any Hilbert–Schmidt
orthonormal basis $F$. -/
theorem hasOpDerivAt_iff_hsBasis {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (ρ : ℝ → H →ₗ[ℂ] H) (ρ' : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt ρ ρ' t ↔
      ∀ a : α, HasDerivAt (fun s ↦ hsInner (F a) (ρ s)) (hsInner (F a) ρ') t := by
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  rw [hasOpDerivAt_iff]
  refine ⟨fun h a ↦ h (F a), fun h X ↦ ?_⟩
  have hexp (Y : H →ₗ[ℂ] H) : hsInner X Y = ∑ a, star (hsInner (F a) X) * hsInner (F a) Y := by
    conv_lhs => rw [← hs_sum_repr hF X]
    simp only [hsInner_sum_left, hsInner_smul_left]
  simp_rw [hexp]
  exact HasDerivAt.fun_sum fun a _ ↦ (h a).const_mul _

/-- Trace commutes with operator differentiation: $\frac{d}{dt}\mathrm{Tr}\,\rho(t) =
\mathrm{Tr}\,\rho'(t)$. -/
theorem HasOpDerivAt.trace {ρ : ℝ → H →ₗ[ℂ] H} {ρ' : H →ₗ[ℂ] H} {t : ℝ}
    (h : HasOpDerivAt ρ ρ' t) :
    HasDerivAt (fun s ↦ (ρ s).trace ℂ H) (ρ'.trace ℂ H) t := by
  rw [hasOpDerivAt_iff] at h
  simpa only [hsInner_one_left] using h 1

/-- Adjoint `star` commutes with operator differentiation. -/
theorem HasOpDerivAt.starOp {ρ : ℝ → H →ₗ[ℂ] H} {ρ' : H →ₗ[ℂ] H} {t : ℝ}
    (h : HasOpDerivAt ρ ρ' t) :
    HasOpDerivAt (fun s ↦ star (ρ s)) (star ρ') t := by
  let e := stdOrthonormalBasis ℂ H
  rw [hasOpDerivAt_iff_opToMatrix e] at h ⊢
  intro i j
  have hentry (Y : H →ₗ[ℂ] H) :
      opToMatrix e (star Y) i j = star (opToMatrix e Y j i) := by
    rw [map_star, Matrix.star_apply]
  simp_rw [hentry]
  exact (h j i).star

/-- If $\rho(s)$ is self-adjoint on a neighborhood of $t$, then its derivative $\rho'$ at $t$ is
self-adjoint. -/
theorem HasOpDerivAt.isSelfAdjoint {ρ : ℝ → H →ₗ[ℂ] H} {ρ' : H →ₗ[ℂ] H} {t : ℝ}
    (h : HasOpDerivAt ρ ρ' t) (hsa : ∀ᶠ s in nhds t, IsSelfAdjoint (ρ s)) :
    IsSelfAdjoint ρ' := by
  have hstar : HasOpDerivAt (fun s ↦ star (ρ s)) ρ' t := by
    rw [hasOpDerivAt_iff] at h ⊢
    intro X
    refine (h X).congr_of_eventuallyEq ?_
    filter_upwards [hsa] with s hs
    rw [hs.star_eq]
  exact h.starOp.unique hstar

/-- Scalar-function multiplication rule for `HasOpDerivAt` against a constant operator. -/
theorem HasOpDerivAt.smul_const {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (hc : HasDerivAt c c' t)
    (A : H →ₗ[ℂ] H) : HasOpDerivAt (fun s ↦ c s • A) (c' • A) t := by
  rw [hasOpDerivAt_iff]
  intro X
  simp_rw [hsInner_smul_right]
  exact hc.mul_const (hsInner X A)

/-- Addition rule for `HasOpDerivAt`. -/
theorem HasOpDerivAt.add {ρ₁ ρ₂ : ℝ → H →ₗ[ℂ] H} {ρ₁' ρ₂' : H →ₗ[ℂ] H} {t : ℝ}
    (h₁ : HasOpDerivAt ρ₁ ρ₁' t) (h₂ : HasOpDerivAt ρ₂ ρ₂' t) :
    HasOpDerivAt (fun s ↦ ρ₁ s + ρ₂ s) (ρ₁' + ρ₂') t := by
  rw [hasOpDerivAt_iff] at h₁ h₂ ⊢
  intro X
  simp_rw [hsInner_add_right]
  exact (h₁ X).add (h₂ X)

/-- Constant operator curve has zero time derivative. -/
theorem HasOpDerivAt.const (A : H →ₗ[ℂ] H) (t : ℝ) :
    HasOpDerivAt (fun _ ↦ A) 0 t := by
  rw [hasOpDerivAt_iff]
  intro X
  simpa only [hsInner_zero_right] using hasDerivAt_const t (hsInner X A)

/-- Subtraction rule for `HasOpDerivAt`. -/
theorem HasOpDerivAt.sub {ρ₁ ρ₂ : ℝ → H →ₗ[ℂ] H} {ρ₁' ρ₂' : H →ₗ[ℂ] H} {t : ℝ}
    (h₁ : HasOpDerivAt ρ₁ ρ₁' t) (h₂ : HasOpDerivAt ρ₂ ρ₂' t) :
    HasOpDerivAt (fun s ↦ ρ₁ s - ρ₂ s) (ρ₁' - ρ₂') t := by
  rw [hasOpDerivAt_iff] at h₁ h₂ ⊢
  intro X
  simp_rw [hsInner_sub_right]
  exact (h₁ X).sub (h₂ X)

/-- Constant complex scalar multiplication rule for `HasOpDerivAt`. -/
theorem HasOpDerivAt.const_smul (c : ℂ) {ρ : ℝ → H →ₗ[ℂ] H} {ρ' : H →ₗ[ℂ] H} {t : ℝ}
    (h : HasOpDerivAt ρ ρ' t) :
    HasOpDerivAt (fun s ↦ c • ρ s) (c • ρ') t := by
  rw [hasOpDerivAt_iff] at h ⊢
  intro X
  simp_rw [hsInner_smul_right]
  exact (h X).const_mul c

/-- Negation rule for `HasOpDerivAt`. -/
theorem HasOpDerivAt.neg {ρ : ℝ → H →ₗ[ℂ] H} {ρ' : H →ₗ[ℂ] H} {t : ℝ}
    (h : HasOpDerivAt ρ ρ' t) :
    HasOpDerivAt (fun s ↦ -ρ s) (-ρ') t := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℂ)

/-- Product rule for operator composition under `HasOpDerivAt`. -/
theorem HasOpDerivAt.comp {A B : ℝ → H →ₗ[ℂ] H} {A' B' : H →ₗ[ℂ] H} {t : ℝ}
    (hA : HasOpDerivAt A A' t) (hB : HasOpDerivAt B B' t) :
    HasOpDerivAt (fun s ↦ A s ∘ₗ B s) (A' ∘ₗ B t + A t ∘ₗ B') t := by
  let e := stdOrthonormalBasis ℂ H
  rw [hasOpDerivAt_iff_opToMatrix e] at hA hB ⊢
  intro i j
  have hfn (s : ℝ) : opToMatrix e (A s ∘ₗ B s) i j =
      ∑ k, opToMatrix e (A s) i k * opToMatrix e (B s) k j := by
    change opToMatrix e (A s * B s) i j = _
    rw [map_mul, Matrix.mul_apply]
  have hval : opToMatrix e (A' ∘ₗ B t + A t ∘ₗ B') i j =
      ∑ k, (opToMatrix e A' i k * opToMatrix e (B t) k j +
        opToMatrix e (A t) i k * opToMatrix e B' k j) := by
    change opToMatrix e (A' * B t + A t * B') i j = _
    rw [map_add, map_mul, map_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
  simp_rw [hfn, hval]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

/-- Finite sum rule for `HasOpDerivAt`. -/
theorem HasOpDerivAt.sum {ι : Type*} {u : Finset ι} {A : ι → ℝ → H →ₗ[ℂ] H}
    {A' : ι → H →ₗ[ℂ] H} {t : ℝ} (h : ∀ i ∈ u, HasOpDerivAt (A i) (A' i) t) :
    HasOpDerivAt (fun s ↦ ∑ i ∈ u, A i s) (∑ i ∈ u, A' i) t := by
  rw [hasOpDerivAt_iff]
  intro X
  simp_rw [hsInner_sum_right]
  exact HasDerivAt.fun_sum fun i hi ↦ (hasOpDerivAt_iff _ _ _).mp (h i hi) X

/-- Time differentiability of a superoperator family $\mathcal{V} : \mathbb{R} \to
L(L(\mathcal{H}))$ at $t \in \mathbb{R}$ with derivative $\mathcal{V}' \in L(L(\mathcal{H}))$. -/
def HasSuperOpDerivAt (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ) : Prop :=
  ∀ X Y : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (𝒱 s Y)) (hsInner X (𝒱' Y)) t

theorem hasSuperOpDerivAt_def (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ) :
    HasSuperOpDerivAt 𝒱 𝒱' t =
      ∀ X Y : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (𝒱 s Y)) (hsInner X (𝒱' Y)) t := by
  rfl

@[simp, grind =] theorem hasSuperOpDerivAt_iff (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ) :
    HasSuperOpDerivAt 𝒱 𝒱' t ↔
      ∀ X Y : H →ₗ[ℂ] H, HasDerivAt (fun s ↦ hsInner X (𝒱 s Y)) (hsInner X (𝒱' Y)) t := by
  rfl

/-- `HasSuperOpDerivAt` is equivalent to `HasOpDerivAt` of `s ↦ 𝒱 s ρ₀` for every fixed operator
`ρ₀`. -/
theorem hasSuperOpDerivAt_iff_forall_hasOpDerivAt
    (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ) :
    HasSuperOpDerivAt 𝒱 𝒱' t ↔ ∀ ρ₀ : H →ₗ[ℂ] H, HasOpDerivAt (fun s ↦ 𝒱 s ρ₀) (𝒱' ρ₀) t := by
  simp only [hasSuperOpDerivAt_iff, hasOpDerivAt_iff]
  exact forall_comm

/-- Pointwise evaluation of a differentiable superoperator family on a fixed initial operator. -/
theorem HasSuperOpDerivAt.apply {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ} (h : HasSuperOpDerivAt 𝒱 𝒱' t)
    (ρ₀ : H →ₗ[ℂ] H) : HasOpDerivAt (fun s ↦ 𝒱 s ρ₀) (𝒱' ρ₀) t :=
  (hasSuperOpDerivAt_iff_forall_hasOpDerivAt 𝒱 𝒱' t).mp h ρ₀

/-- Uniqueness of the superoperator time derivative at $t$. -/
theorem HasSuperOpDerivAt.unique {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱₁' 𝒱₂' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h₁ : HasSuperOpDerivAt 𝒱 𝒱₁' t) (h₂ : HasSuperOpDerivAt 𝒱 𝒱₂' t) : 𝒱₁' = 𝒱₂' :=
  LinearMap.ext fun Y ↦ (h₁.apply Y).unique (h₂.apply Y)

/-- Superoperator Hilbert–Schmidt pairing commutes with superoperator differentiation. -/
theorem HasSuperOpDerivAt.superHSInner {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ} (h : HasSuperOpDerivAt 𝒱 𝒱' t)
    (𝒢 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    HasDerivAt (fun s ↦ Papers.arxiv_2408_03086.superHSInner 𝒢 (𝒱 s))
      (Papers.arxiv_2408_03086.superHSInner 𝒢 𝒱') t := by
  rw [hasSuperOpDerivAt_iff] at h
  let e := stdOrthonormalBasis ℂ H
  let ι := Fin (Module.finrank ℂ H)
  have hB : IsHSOrthonormalBasis (fun p : ι × ι ↦ matrixUnitOp e p.1 p.2) :=
    isHSOrthonormalBasis_matrixUnitOp e
  simp_rw [superHSInner_eq_sum_hsInner hB]
  exact HasDerivAt.fun_sum fun (p : ι × ι) _ ↦
    h (𝒢 (matrixUnitOp e p.1 p.2)) (matrixUnitOp e p.1 p.2)

/-- `HasSuperOpDerivAt` is equivalent to entrywise differentiability of the GKS matrix
`s ↦ gksMatrix F (𝒱 s) a b` in any Hilbert–Schmidt orthonormal basis $F$. -/
theorem hasSuperOpDerivAt_iff_gksMatrix {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (t : ℝ) :
    HasSuperOpDerivAt 𝒱 𝒱' t ↔
      ∀ a b : α, HasDerivAt (fun s ↦ gksMatrix F (𝒱 s) a b) (gksMatrix F 𝒱' a b) t := by
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  constructor
  · intro h a b
    simpa only [gksMatrix_apply] using h.superHSInner (gksFamily F a b)
  · intro h
    rw [hasSuperOpDerivAt_iff]
    intro X Y
    have hexp (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
        hsInner X (ℰ Y) =
          ∑ a, ∑ b, gksMatrix F ℰ a b * hsInner X (F a ∘ₗ Y ∘ₗ star (F b)) := by
      conv_lhs => rw [eq_sum_gksMatrix hF ℰ Y]
      simp only [hsInner_sum_right, hsInner_smul_right]
    simp_rw [hexp]
    exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ (h a b).mul_const _

/-- Time derivative of the evolved operator $\rho(t) = \mathcal{V}(t)\rho_0$ in terms of the
entrywise time derivative of the GKS matrix:
$\frac{d}{dt}\rho(t) = \sum_{\alpha,\beta} \frac{d}{dt}g^{\alpha\beta}(t) F_\alpha \rho_0
F_\beta^*$. -/
theorem hasOpDerivAt_evolution_eq_sum_gksMatrix {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ} (h : HasSuperOpDerivAt 𝒱 𝒱' t) :
    (∀ a b : α, HasDerivAt (fun s ↦ gksMatrix F (𝒱 s) a b) (gksMatrix F 𝒱' a b) t) ∧
      ∀ ρ₀ : H →ₗ[ℂ] H,
        HasOpDerivAt (fun s ↦ 𝒱 s ρ₀)
          (∑ a, ∑ b, gksMatrix F 𝒱' a b • (F a ∘ₗ ρ₀ ∘ₗ star (F b))) t := by
  refine ⟨(hasSuperOpDerivAt_iff_gksMatrix hF 𝒱 𝒱' t).mp h, fun ρ₀ ↦ ?_⟩
  rw [← eq_sum_gksMatrix hF 𝒱' ρ₀]
  exact h.apply ρ₀

end OperatorAndSuperoperatorDerivatives

/-! ### 3. Time-local generator, GKS equation, and sharp non-complete positivity -/

section TimeLocalGKSGenerator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The time-local GKS generator superoperator
$\mathcal{K}(t) = \left(\frac{d}{dt}\mathcal{V}(t)\right) \mathcal{V}(t)^{-1}$ formed from a
superoperator derivative $\mathcal{V}'$ and an invertible evolution $\mathcal{V}_{\mathrm{equiv}}$.
-/
def gksGeneratorOp (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
  𝒱' ∘ₗ 𝒱_equiv.symm.toLinearMap

theorem gksGeneratorOp_def (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksGeneratorOp 𝒱' 𝒱_equiv = 𝒱' ∘ₗ 𝒱_equiv.symm.toLinearMap := by
  rfl

@[simp, grind =] theorem gksGeneratorOp_apply (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    gksGeneratorOp 𝒱' 𝒱_equiv X = 𝒱' (𝒱_equiv.symm X) := by
  rfl

/-- Right-composing `gksGeneratorOp 𝒱' 𝒱_equiv` with `𝒱_equiv` recovers `𝒱'`. -/
@[simp] theorem gksGeneratorOp_comp_self (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksGeneratorOp 𝒱' 𝒱_equiv ∘ₗ 𝒱_equiv.toLinearMap = 𝒱' := by
  ext X; simp

/-- Applying `gksGeneratorOp 𝒱' 𝒱_equiv` to `𝒱_equiv X` yields `𝒱' X`. -/
theorem gksGeneratorOp_apply_self (𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    gksGeneratorOp 𝒱' 𝒱_equiv (𝒱_equiv X) = 𝒱' X := by
  simp

variable [FiniteDimensional ℂ H]

/-- The inverse of a Hermiticity-preserving linear equivalence on $L(\mathcal{H})$ is
Hermiticity-preserving. -/
theorem IsHermiticityPreserving.symm_of_linearEquiv
    {ℰ_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hHP : IsHermiticityPreserving ℰ_equiv.toLinearMap) :
    IsHermiticityPreserving ℰ_equiv.symm.toLinearMap := by
  rw [isHermiticityPreserving_iff_map_star] at hHP ⊢
  intro Y
  apply ℰ_equiv.injective
  change ℰ_equiv.toLinearMap (ℰ_equiv.symm.toLinearMap (star Y)) =
    ℰ_equiv.toLinearMap (star (ℰ_equiv.symm.toLinearMap Y))
  rw [hHP, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma isHermiticityPreserving_comp {ℰ₂ ℰ₁ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (h₂ : IsHermiticityPreserving ℰ₂) (h₁ : IsHermiticityPreserving ℰ₁) :
    IsHermiticityPreserving (ℰ₂ ∘ₗ ℰ₁) :=
  fun X hX ↦ h₂ (ℰ₁ X) (h₁ X hX)

omit [FiniteDimensional ℂ H] in
private lemma isTraceAnnihilatingOp_comp_right {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (h𝒦 : IsTraceAnnihilatingOp 𝒦) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsTraceAnnihilatingOp (𝒦 ∘ₗ ℰ) :=
  fun X ↦ h𝒦 (ℰ X)

/-- If $\mathcal{V}(s)$ is Hermiticity-preserving on a neighborhood of $t$, then its derivative
$\mathcal{V}'$ at $t$ is Hermiticity-preserving. -/
theorem HasSuperOpDerivAt.isHermiticityPreserving
    {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hHP : ∀ᶠ s in nhds t, IsHermiticityPreserving (𝒱 s)) :
    IsHermiticityPreserving 𝒱' := by
  intro X hX
  refine (h.apply X).isSelfAdjoint ?_
  filter_upwards [hHP] with s hs using hs X hX

/-- If $\mathcal{V}(s)$ is trace-preserving on a neighborhood of $t$, then its derivative
$\mathcal{V}'$ at $t$ is trace-annihilating. -/
theorem HasSuperOpDerivAt.isTraceAnnihilatingOp
    {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hTP : ∀ᶠ s in nhds t, IsTracePreservingOp (𝒱 s)) :
    IsTraceAnnihilatingOp 𝒱' := by
  intro X
  have hconst : HasDerivAt (fun s ↦ (𝒱 s X).trace ℂ H) 0 t := by
    refine (hasDerivAt_const t (X.trace ℂ H)).congr_of_eventuallyEq ?_
    filter_upwards [hTP] with s hs using hs X
  exact ((h.apply X).trace).unique hconst

/-- Structural properties of the time-local generator $\mathcal{K}(t) = \mathcal{V}'(t)
\mathcal{V}(t)^{-1}$: if $\mathcal{V}$ is differentiable at $t$, invertible at $t$, and
Hermiticity- and trace-preserving near $t$, then $\mathcal{K}(t)$ is Hermiticity-preserving,
trace-annihilating, maps $\mathsf{B}(\mathcal{H})$ into $\mathsf{B}_0(\mathcal{H})$, and has a
Hermitian GKS matrix. -/
theorem gksGeneratorOp_mapsTo_tracelessHermitianSubspace {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hinv : 𝒱 t = 𝒱_equiv.toLinearMap)
    (hHP : ∀ᶠ s in nhds t, IsHermiticityPreserving (𝒱 s))
    (hTP : ∀ᶠ s in nhds t, IsTracePreservingOp (𝒱 s)) :
    IsHermiticityPreserving (gksGeneratorOp 𝒱' 𝒱_equiv) ∧
      IsTraceAnnihilatingOp (gksGeneratorOp 𝒱' 𝒱_equiv) ∧
      (∀ X ∈ hermitianSubspace H,
        gksGeneratorOp 𝒱' 𝒱_equiv X ∈ tracelessHermitianSubspace H) ∧
      (gksMatrix F (gksGeneratorOp 𝒱' 𝒱_equiv)).IsHermitian := by
  have hHP_t : IsHermiticityPreserving 𝒱_equiv.toLinearMap := hinv ▸ hHP.self_of_nhds
  have hK_HP : IsHermiticityPreserving (gksGeneratorOp 𝒱' 𝒱_equiv) :=
    isHermiticityPreserving_comp (h.isHermiticityPreserving hHP) hHP_t.symm_of_linearEquiv
  have hK_TA : IsTraceAnnihilatingOp (gksGeneratorOp 𝒱' 𝒱_equiv) :=
    isTraceAnnihilatingOp_comp_right (h.isTraceAnnihilatingOp hTP) 𝒱_equiv.symm.toLinearMap
  exact ⟨hK_HP, hK_TA, fun X hX ↦ ⟨hK_HP X hX, hK_TA X⟩,
    (isHermiticityPreserving_iff_isHermitian_gksMatrix hF _).mp hK_HP⟩

/-- The GKS equation for an invertible time-dependent CPTP evolution $\mathcal{V}$:
$\frac{d}{dt}\rho(t) = \mathcal{K}(t)\rho(t) = \sum_{\alpha,\beta} \mathsf{k}^{\alpha\beta}(t)
F_\alpha \rho(t) F_\beta^*$, where $\mathcal{K}(t) = \mathcal{V}'(t)\mathcal{V}(t)^{-1}$ maps
$\mathsf{B}(\mathcal{H})$ into $\mathsf{B}_0(\mathcal{H})$ and has Hermitian GKS matrix
$\mathsf{k}(t)$. -/
theorem hasOpDerivAt_gks_equation {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hinv : 𝒱 t = 𝒱_equiv.toLinearMap)
    (hcptp : ∀ᶠ s in nhds t, IsCompletelyPositive (𝒱 s) ∧ IsTracePreservingOp (𝒱 s)) :
    IsHermiticityPreserving (gksGeneratorOp 𝒱' 𝒱_equiv) ∧
      IsTraceAnnihilatingOp (gksGeneratorOp 𝒱' 𝒱_equiv) ∧
      (∀ X ∈ hermitianSubspace H,
        gksGeneratorOp 𝒱' 𝒱_equiv X ∈ tracelessHermitianSubspace H) ∧
      (gksMatrix F (gksGeneratorOp 𝒱' 𝒱_equiv)).IsHermitian ∧
      (∀ ρ₀ : H →ₗ[ℂ] H,
        HasOpDerivAt (fun s ↦ 𝒱 s ρ₀) (gksGeneratorOp 𝒱' 𝒱_equiv (𝒱 t ρ₀)) t) ∧
      (∀ ρ₀ : H →ₗ[ℂ] H,
        gksGeneratorOp 𝒱' 𝒱_equiv (𝒱 t ρ₀) =
          ∑ a, ∑ b, gksMatrix F (gksGeneratorOp 𝒱' 𝒱_equiv) a b •
            (F a ∘ₗ 𝒱 t ρ₀ ∘ₗ star (F b))) := by
  have hHP : ∀ᶠ s in nhds t, IsHermiticityPreserving (𝒱 s) := by
    filter_upwards [hcptp] with s hs using hs.1.isHermiticityPreserving
  have hTP : ∀ᶠ s in nhds t, IsTracePreservingOp (𝒱 s) := by
    filter_upwards [hcptp] with s hs using hs.2
  obtain ⟨hK_HP, hK_TA, hmaps, hHerm⟩ :=
    gksGeneratorOp_mapsTo_tracelessHermitianSubspace hF h hinv hHP hTP
  refine ⟨hK_HP, hK_TA, hmaps, hHerm, fun ρ₀ ↦ ?_, fun ρ₀ ↦ eq_sum_gksMatrix hF _ (𝒱 t ρ₀)⟩
  have happ : gksGeneratorOp 𝒱' 𝒱_equiv (𝒱 t ρ₀) = 𝒱' ρ₀ := by
    rw [hinv, LinearEquiv.coe_toLinearMap, gksGeneratorOp_apply_self]
  rw [happ]
  exact h.apply ρ₀

/-- Sharp non-complete positivity of trace-annihilating superoperators: a trace-annihilating
linear superoperator $\mathcal{K}$ on $L(\mathcal{H})$ is completely positive if and only if
$\mathcal{K} = 0$. -/
theorem isCompletelyPositive_iff_eq_zero_of_isTraceAnnihilatingOp
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hTA : IsTraceAnnihilatingOp 𝒦) :
    IsCompletelyPositive 𝒦 ↔ 𝒦 = 0 := by
  constructor
  · intro hCP
    obtain ⟨n, A, -, hAne, -, h𝒦⟩ := exists_orthogonal_kraus_of_isCompletelyPositive hCP
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext X; rw [h𝒦 X, krausSumOp_apply]; simp
    · let i₀ : Fin n := ⟨0, hn⟩
      have hterm (i : Fin n) : (A i ∘ₗ (1 : H →ₗ[ℂ] H) ∘ₗ star (A i)).trace ℂ H =
          hsInner (A i) (A i) := by
        rw [Module.End.one_eq_id, LinearMap.id_comp, hsInner_def]
        change (A i * star (A i)).trace ℂ H = (star (A i) * A i).trace ℂ H
        exact LinearMap.trace_mul_comm ℂ (A i) (star (A i))
      have htr : ∑ i : Fin n, hsInner (A i) (A i) = 0 := by
        have h1 := hTA 1
        rw [h𝒦 1, krausSumOp_apply, map_sum] at h1
        simpa only [hterm] using h1
      have hre : ∑ i : Fin n, (hsInner (A i) (A i)).re = 0 := by
        simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re htr
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hsInner_self_re_nonneg (A i)] at hre
      have hAi₀ : hsInner (A i₀) (A i₀) = 0 :=
        Complex.ext (hre i₀ (Finset.mem_univ i₀)) (hsInner_self_im (A i₀))
      exact False.elim (hAne i₀ ((hsInner_self_eq_zero_iff (A i₀)).mp hAi₀))
  · rintro rfl
    have h0 : (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) =
        krausSumOp (fun _ : Fin 0 ↦ (0 : H →ₗ[ℂ] H)) := by
      ext X v; simp
    rw [h0]
    exact isCompletelyPositive_krausSumOp _

private def rotGenN2 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  matrixUnitOp e₂ 0 1 - matrixUnitOp e₂ 1 0

private lemma star_rotGenN2 : star rotGenN2 = -rotGenN2 := by
  simp only [rotGenN2, star_sub, star_matrixUnitOp]
  abel

private lemma rotGenN2_comp_self :
    rotGenN2 ∘ₗ rotGenN2 = -(1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  change (matrixUnitOp e₂ 0 1 - matrixUnitOp e₂ 1 0) ∘ₗ
    (matrixUnitOp e₂ 0 1 - matrixUnitOp e₂ 1 0) = -1
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, matrixUnitOp_comp_matrixUnitOp_ite,
    Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
    sub_zero, zero_sub]
  have h1 : matrixUnitOp e₂ 0 0 + matrixUnitOp e₂ 1 1 =
      (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    simpa only [Fin.sum_univ_two, Fin.isValue] using sum_matrixUnitOp_diag e₂
  rw [← h1]
  abel

private lemma rotGenN2_apply_self (w : EuclideanSpace ℂ (Fin 2)) :
    rotGenN2 (rotGenN2 w) = -w := by
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, Module.End.one_eq_id,
    LinearMap.id_apply] using LinearMap.congr_fun rotGenN2_comp_self w

private def rotUnitaryN2 (t : ℝ) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • rotGenN2

private lemma star_rotUnitaryN2 (t : ℝ) : star (rotUnitaryN2 t) = rotUnitaryN2 (-t) := by
  simp only [rotUnitaryN2, star_add, star_smul, star_one, star_rotGenN2, Complex.star_def,
    Complex.conj_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, smul_neg]

private lemma rotUnitaryN2_neg_comp (t : ℝ) :
    rotUnitaryN2 (-t) ∘ₗ rotUnitaryN2 t = 1 := by
  have hcs : (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) = 1 := by
    norm_cast
    simpa only [sq] using Real.cos_sq_add_sin_sq t
  refine LinearMap.ext fun v ↦ ?_
  simp only [rotUnitaryN2, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.id_apply, map_add, map_smul, rotGenN2_apply_self, smul_neg]
  conv_rhs => rw [← one_smul ℂ v, ← hcs]
  module

private lemma rotUnitaryN2_comp_neg (t : ℝ) :
    rotUnitaryN2 t ∘ₗ rotUnitaryN2 (-t) = 1 := by
  simpa only [neg_neg] using rotUnitaryN2_neg_comp (-t)

/-- Concrete smooth $N = 2$ unitary-evolution witness: there exists a family of invertible CPTP
superoperators $\mathcal{V}(t)$ on `EuclideanSpace ℂ (Fin 2)` (differentiable at every
$t \in \mathbb{R}$) whose time-local generator $\mathcal{K}(t) = \mathcal{V}'(t)\mathcal{V}(t)^{-1}$
is nonzero, Hermiticity-preserving, and trace-annihilating, has a Hermitian GKS matrix in the Pauli
basis, and is neither completely positive nor positive semidefinite in its GKS matrix. -/
theorem exists_unitary_cptp_non_cp_gksGeneratorOp_witness :
    ∃ (𝒱 : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (𝒱' : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (𝒱_equiv : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      ∀ t : ℝ,
        IsCompletelyPositive (𝒱 t) ∧
        IsTracePreservingOp (𝒱 t) ∧
        𝒱 t = (𝒱_equiv t).toLinearMap ∧
        HasSuperOpDerivAt 𝒱 (𝒱' t) t ∧
        gksGeneratorOp (𝒱' t) (𝒱_equiv t) ≠ 0 ∧
        (gksMatrix pauliOpONB (gksGeneratorOp (𝒱' t) (𝒱_equiv t))).IsHermitian ∧
        ¬ IsCompletelyPositive (gksGeneratorOp (𝒱' t) (𝒱_equiv t)) ∧
        ¬ (gksMatrix pauliOpONB (gksGeneratorOp (𝒱' t) (𝒱_equiv t))).PosSemidef := by
  let 𝒱 : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun t ↦ krausSumOp (fun _ : Fin 1 ↦ rotUnitaryN2 t)
  let 𝒦 : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun X := rotGenN2 ∘ₗ X - X ∘ₗ rotGenN2
      map_add' _ _ := by simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
      map_smul' _ _ := by
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub] }
  let 𝒱_equiv : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := fun t ↦
    { toLinearMap := 𝒱 t
      invFun := 𝒱 (-t)
      left_inv X := by
        refine LinearMap.ext fun v ↦ ?_
        simp only [LinearMap.toFun_eq_coe, 𝒱, krausSumOp_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, star_rotUnitaryN2, neg_neg]
        have h1 : rotUnitaryN2 (-t) ∘ₗ rotUnitaryN2 t = 1 := rotUnitaryN2_neg_comp t
        have hv1 := LinearMap.congr_fun h1 v
        simp only [LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply] at hv1
        have hv2 := LinearMap.congr_fun h1 (X v)
        simp only [LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply] at hv2
        simpa only [LinearMap.comp_apply, hv1] using hv2
      right_inv X := by
        refine LinearMap.ext fun v ↦ ?_
        simp only [LinearMap.toFun_eq_coe, 𝒱, krausSumOp_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, star_rotUnitaryN2, neg_neg]
        have h1 : rotUnitaryN2 t ∘ₗ rotUnitaryN2 (-t) = 1 := rotUnitaryN2_comp_neg t
        have hv1 := LinearMap.congr_fun h1 v
        simp only [LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply] at hv1
        have hv2 := LinearMap.congr_fun h1 (X v)
        simp only [LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply] at hv2
        simpa only [LinearMap.comp_apply, hv1] using hv2 }
  refine ⟨𝒱, fun t ↦ 𝒦 ∘ₗ 𝒱 t, 𝒱_equiv, fun t ↦ ?_⟩
  have hCP : ∀ s : ℝ, IsCompletelyPositive (𝒱 s) := fun _ ↦ isCompletelyPositive_krausSumOp _
  have hTP : ∀ s : ℝ, IsTracePreservingOp (𝒱 s) := fun s ↦ by
    rw [isTracePreservingOp_krausSumOp_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_rotUnitaryN2,
      rotUnitaryN2_neg_comp]
  have hderiv : HasSuperOpDerivAt 𝒱 (𝒦 ∘ₗ 𝒱 t) t := by
    rw [hasSuperOpDerivAt_iff_forall_hasOpDerivAt]
    intro X
    have hexp (s : ℝ) :
        𝒱 s X =
          ((Real.cos s * Real.cos s : ℝ) : ℂ) • X +
            ((Real.sin s * Real.cos s : ℝ) : ℂ) • (rotGenN2 ∘ₗ X - X ∘ₗ rotGenN2) +
            ((-(Real.sin s * Real.sin s) : ℝ) : ℂ) • (rotGenN2 ∘ₗ X ∘ₗ rotGenN2) := by
      change krausSumOp (fun _ : Fin 1 ↦ rotUnitaryN2 s) X = _
      rw [krausSumOp_apply, Finset.univ_unique, Finset.sum_singleton, star_rotUnitaryN2]
      refine LinearMap.ext fun v ↦ ?_
      simp only [rotUnitaryN2, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, map_add, map_neg,
        map_smul, Complex.ofReal_mul]
      module
    have htarget :
        (𝒦 ∘ₗ 𝒱 t) X =
          ((-Real.sin t * Real.cos t + Real.cos t * -Real.sin t : ℝ) : ℂ) • X +
            ((Real.cos t * Real.cos t + Real.sin t * -Real.sin t : ℝ) : ℂ) •
              (rotGenN2 ∘ₗ X - X ∘ₗ rotGenN2) +
            ((-(Real.cos t * Real.sin t + Real.sin t * Real.cos t) : ℝ) : ℂ) •
              (rotGenN2 ∘ₗ X ∘ₗ rotGenN2) := by
      change rotGenN2 ∘ₗ 𝒱 t X - 𝒱 t X ∘ₗ rotGenN2 = _
      rw [hexp t]
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_add, map_sub, map_smul, rotGenN2_apply_self, map_neg,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      module
    have hc1 : HasDerivAt (fun s : ℝ ↦ ((Real.cos s * Real.cos s : ℝ) : ℂ))
        ((-Real.sin t * Real.cos t + Real.cos t * -Real.sin t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t))
    have hc2 : HasDerivAt (fun s : ℝ ↦ ((Real.sin s * Real.cos s : ℝ) : ℂ))
        ((Real.cos t * Real.cos t + Real.sin t * -Real.sin t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))
    have hc3 : HasDerivAt (fun s : ℝ ↦ ((-(Real.sin s * Real.sin s) : ℝ) : ℂ))
        ((-(Real.cos t * Real.sin t + Real.sin t * Real.cos t) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).neg)
    simp_rw [hexp]
    rw [htarget]
    exact ((HasOpDerivAt.smul_const hc1 X).add
      (HasOpDerivAt.smul_const hc2 (rotGenN2 ∘ₗ X - X ∘ₗ rotGenN2))).add
      (HasOpDerivAt.smul_const hc3 (rotGenN2 ∘ₗ X ∘ₗ rotGenN2))
  have hgen : gksGeneratorOp (𝒦 ∘ₗ 𝒱 t) (𝒱_equiv t) = 𝒦 := by
    ext X
    simp only [gksGeneratorOp_apply, LinearMap.comp_apply]
    have hinv : 𝒱 t ((𝒱_equiv t).symm X) = X := (𝒱_equiv t).apply_symm_apply X
    rw [hinv]
  have h𝒦_ne : 𝒦 ≠ 0 := by
    intro h0
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    have happ := LinearMap.congr_fun (LinearMap.congr_fun h0 (matrixUnitOp e₂ 0 0)) (e₂ 0)
    simp only [𝒦, rotGenN2, e₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, matrixUnitOp_apply,
      (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_ite, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, one_smul,
      zero_smul, zero_sub, inner_neg_right, neg_zero, sub_zero] at happ
    exact e₂.orthonormal.ne_zero 1 (neg_eq_zero.mp happ)
  have hcptp_nhds : ∀ᶠ s in nhds t, IsCompletelyPositive (𝒱 s) ∧ IsTracePreservingOp (𝒱 s) :=
    Filter.Eventually.of_forall fun s ↦ ⟨hCP s, hTP s⟩
  have hinv_t : 𝒱 t = (𝒱_equiv t).toLinearMap := rfl
  obtain ⟨-, hK_TA, -, hHerm, -, -⟩ :=
    hasOpDerivAt_gks_equation isHSOrthonormalBasis_pauliOpONB hderiv hinv_t hcptp_nhds
  have hnot_cp : ¬ IsCompletelyPositive (gksGeneratorOp (𝒦 ∘ₗ 𝒱 t) (𝒱_equiv t)) := by
    rw [isCompletelyPositive_iff_eq_zero_of_isTraceAnnihilatingOp hK_TA, hgen]
    exact h𝒦_ne
  refine ⟨hCP t, hTP t, rfl, hderiv, by rw [hgen]; exact h𝒦_ne, hHerm, hnot_cp, ?_⟩
  rwa [← isCompletelyPositive_iff_posSemidef_gksMatrix isHSOrthonormalBasis_pauliOpONB]

end TimeLocalGKSGenerator

/-! ### 4. Operator and GKS-matrix characterizations of trace annihilation -/

section TraceAnnihilationCharacterizations
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private lemma sum_comp_op {ι : Type*} (s : Finset ι) (f : ι → H →ₗ[ℂ] H) (g : H →ₗ[ℂ] H) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, (f i ∘ₗ g) :=
  LinearMap.ext fun v ↦ by simp [LinearMap.sum_apply]

/-- Trace of $\mathcal{K}(\rho)$ expressed via the GKS matrix of $\mathcal{K}$:
$\mathrm{Tr}(\mathcal{K}(\rho)) = \mathrm{Tr}\!\left(\left(\sum_{\alpha,\beta}
\mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha\right)\rho\right)$. -/
theorem trace_apply_eq_trace_sum_gksMatrix_mul {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    (𝒦 ρ).trace ℂ H =
      ((∑ a, ∑ b, gksMatrix F 𝒦 a b • (star (F b) ∘ₗ F a)) ∘ₗ ρ).trace ℂ H := by
  rw [eq_sum_gksMatrix hF 𝒦 ρ, sum_comp_op, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_comp_op, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [LinearMap.smul_comp, map_smul, map_smul]
  congr 1
  change (F a * (ρ * star (F b))).trace ℂ H = ((star (F b) * F a) * ρ).trace ℂ H
  rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (F a * ρ) (star (F b)), mul_assoc]

/-- Operator characterization of trace annihilation in the GKS representation: a linear
superoperator $\mathcal{K}$ is trace-annihilating if and only if
$\sum_{\alpha,\beta} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha = 0$. -/
theorem isTraceAnnihilatingOp_iff_sum_gksMatrix {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsTraceAnnihilatingOp 𝒦 ↔ ∑ a, ∑ b, gksMatrix F 𝒦 a b • (star (F b) ∘ₗ F a) = 0 := by
  let S : H →ₗ[ℂ] H := ∑ a, ∑ b, gksMatrix F 𝒦 a b • (star (F b) ∘ₗ F a)
  constructor
  · intro h
    have h0 : hsInner (star S) (star S) = 0 := by
      rw [hsInner_def, star_star, ← trace_apply_eq_trace_sum_gksMatrix_mul hF 𝒦 (star S)]
      exact h (star S)
    have hstar : star S = 0 := (hsInner_self_eq_zero_iff (star S)).mp h0
    simpa only [star_star, star_zero] using congrArg star hstar
  · intro hS
    rw [isTraceAnnihilatingOp_iff]
    intro ρ
    rw [trace_apply_eq_trace_sum_gksMatrix_mul hF 𝒦 ρ, show
      ∑ a, ∑ b, gksMatrix F 𝒦 a b • (star (F b) ∘ₗ F a) = 0 from hS,
      LinearMap.zero_comp, map_zero]

private lemma isDensityOp_smul_rankOne {v : H} {r : ℝ} (hr : 0 ≤ r)
    (htr : (r : ℂ) * ⟪v, v⟫_ℂ = 1) :
    IsDensityOp ((r : ℂ) • (InnerProductSpace.rankOne ℂ v v).toLinearMap) := by
  let T : H →ₗ[ℂ] H := (r : ℂ) • (InnerProductSpace.rankOne ℂ v v).toLinearMap
  have hT (x : H) : T x = (r : ℂ) • (⟪v, x⟫_ℂ • v) := rfl
  refine (isDensityOp_iff T).mpr ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · rw [hT x, hT y]
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_conj_symm]
    ring
  · rw [hT x]
    simp only [inner_smul_left, Complex.conj_ofReal]
    have hnorm : (starRingEnd ℂ) ⟪v, x⟫_ℂ * ⟪v, x⟫_ℂ = (Complex.normSq ⟪v, x⟫_ℂ : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hnorm, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_nonneg hr (Complex.normSq_nonneg _)
  · let e := stdOrthonormalBasis ℂ H
    rw [LinearMap.trace_eq_sum_inner _ e]
    have hsum : (∑ k, ⟪e k, T (e k)⟫_ℂ) = (r : ℂ) * ∑ k, ⟪v, e k⟫_ℂ * ⟪e k, v⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hT (e k), inner_smul_right, inner_smul_right]
    rw [hsum, e.sum_inner_mul_inner v v, htr]

/-- A complex-linear superoperator $\mathcal{K}$ on $L(\mathcal{H})$ is trace-annihilating if and
only if $\mathrm{Tr}(\mathcal{K}(\rho)) = 0$ for every density operator
$\rho \in \mathsf{B}_1^+(\mathcal{H})$. -/
theorem isTraceAnnihilatingOp_iff_forall_isDensityOp
    (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsTraceAnnihilatingOp 𝒦 ↔ ∀ ρ : H →ₗ[ℂ] H, IsDensityOp ρ → (𝒦 ρ).trace ℂ H = 0 := by
  refine ⟨fun h ρ _ ↦ h ρ, fun h ↦ ?_⟩
  rw [isTraceAnnihilatingOp_iff]
  let e := stdOrthonormalBasis ℂ H
  have hdiag (i : Fin (Module.finrank ℂ H)) : (𝒦 (matrixUnitOp e i i)).trace ℂ H = 0 := by
    have hd : IsDensityOp (((1 : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ (e i) (e i)).toLinearMap) :=
      isDensityOp_smul_rankOne zero_le_one (by simp)
    simpa only [Complex.ofReal_one, one_smul, ← matrixUnitOp_def] using h _ hd
  have hoff {i j : Fin (Module.finrank ℂ H)} (hij : i ≠ j) {c : ℂ} (hc : star c * c = 1) :
      star c * (𝒦 (matrixUnitOp e i j)).trace ℂ H +
        c * (𝒦 (matrixUnitOp e j i)).trace ℂ H = 0 := by
    let v : H := e i + c • e j
    have hvv : ⟪v, v⟫_ℂ = 2 := by
      have hc' : c * (starRingEnd ℂ) c = 1 := by
        rw [mul_comm]
        exact hc
      simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        e.inner_eq_ite, hij, hij.symm, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, hc']
      norm_num
    have hd : IsDensityOp (((2⁻¹ : ℝ) : ℂ) •
        (InnerProductSpace.rankOne ℂ v v).toLinearMap) :=
      isDensityOp_smul_rankOne (by positivity) (by rw [hvv]; push_cast; norm_num)
    have hrk : (InnerProductSpace.rankOne ℂ v v).toLinearMap =
        matrixUnitOp e i i + star c • matrixUnitOp e i j +
          c • matrixUnitOp e j i + (c * star c) • matrixUnitOp e j j := by
      ext w
      change ⟪e i + c • e j, w⟫_ℂ • (e i + c • e j) = _
      simp only [inner_add_left, inner_smul_left, Complex.star_def, LinearMap.add_apply,
        LinearMap.smul_apply, matrixUnitOp_apply, add_smul, smul_add, smul_smul]
      module
    have h0 := h _ hd
    have hcc : c * star c = 1 := by rwa [mul_comm]
    rw [hrk, hcc, one_smul, map_smul, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, map_add, map_add, map_add, map_smul, map_smul, hdiag i, hdiag j, add_zero,
      zero_add] at h0
    simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hunit (i j : Fin (Module.finrank ℂ H)) : (𝒦 (matrixUnitOp e i j)).trace ℂ H = 0 := by
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · have h1 := hoff hij (c := 1) (by simp)
      have hI := hoff hij (c := Complex.I) (by simp)
      simp only [star_one, one_mul, Complex.star_def, Complex.conj_I] at h1 hI
      have hlin : (2 : ℂ) * (𝒦 (matrixUnitOp e i j)).trace ℂ H =
          ((𝒦 (matrixUnitOp e i j)).trace ℂ H + (𝒦 (matrixUnitOp e j i)).trace ℂ H) +
            Complex.I * (-Complex.I * (𝒦 (matrixUnitOp e i j)).trace ℂ H +
              Complex.I * (𝒦 (matrixUnitOp e j i)).trace ℂ H) := by
        calc
          (2 : ℂ) * (𝒦 (matrixUnitOp e i j)).trace ℂ H
            = (1 - Complex.I ^ 2) * (𝒦 (matrixUnitOp e i j)).trace ℂ H +
                (1 + Complex.I ^ 2) * (𝒦 (matrixUnitOp e j i)).trace ℂ H := by
                rw [Complex.I_sq]; ring
          _ = _ := by ring
      rw [h1, hI, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left two_ne_zero
  intro X
  conv_lhs => rw [op_eq_sum_matrixUnitOp e X]
  simp only [map_sum, map_smul, hunit, smul_zero, Finset.sum_const_zero]

/-- Vanishing of $\mathrm{Tr}(\mathcal{K}(\mathcal{V}(t)\rho_0))$ across all initial density
operators $\rho_0 \in \mathsf{B}_1^+(\mathcal{H})$ for an invertible evolution $\mathcal{V}(t)$ is
equivalent to $\sum_{\alpha,\beta} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha = 0$. -/
theorem sum_gksMatrix_eq_zero_iff_forall_isDensityOp_image {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)) :
    (∀ ρ₀ : H →ₗ[ℂ] H, IsDensityOp ρ₀ → (𝒦 (𝒱_equiv ρ₀)).trace ℂ H = 0) ↔
      ∑ a, ∑ b, gksMatrix F 𝒦 a b • (star (F b) ∘ₗ F a) = 0 := by
  have hcomp :
      (∀ ρ₀ : H →ₗ[ℂ] H, IsDensityOp ρ₀ → (𝒦 (𝒱_equiv ρ₀)).trace ℂ H = 0) ↔
        IsTraceAnnihilatingOp (𝒦 ∘ₗ 𝒱_equiv.toLinearMap) :=
    (isTraceAnnihilatingOp_iff_forall_isDensityOp (𝒦 ∘ₗ 𝒱_equiv.toLinearMap)).symm
  have hsurj : IsTraceAnnihilatingOp (𝒦 ∘ₗ 𝒱_equiv.toLinearMap) ↔ IsTraceAnnihilatingOp 𝒦 :=
    ⟨fun h X ↦ by simpa using h (𝒱_equiv.symm X), fun h X ↦ h (𝒱_equiv X)⟩
  exact hcomp.trans (hsurj.trans (isTraceAnnihilatingOp_iff_sum_gksMatrix hF 𝒦))

/-- For any Hilbert–Schmidt orthonormal family $F$ and matrix $\mathsf{k}$,
$\mathrm{Tr}\!\left(\sum_{\alpha,\beta} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha\right) =
\mathrm{Tr}\,\mathsf{k}$. -/
theorem trace_sum_smul_star_comp_eq_matrix_trace {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormal F) (k : Matrix α α ℂ) :
    (∑ a, ∑ b, k a b • (star (F b) ∘ₗ F a)).trace ℂ H = k.trace := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, ← hsInner_def,
    (isHSOrthonormal_iff_ite F).mp hF, Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Every trace-annihilating linear superoperator $\mathcal{K}$ has a trace-zero GKS matrix:
$\mathrm{Tr}\,\mathsf{k} = 0$. -/
theorem trace_gksMatrix_eq_zero_of_isTraceAnnihilatingOp {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hTA : IsTraceAnnihilatingOp 𝒦) :
    (gksMatrix F 𝒦).trace = 0 := by
  rw [← trace_sum_smul_star_comp_eq_matrix_trace hF.1 (gksMatrix F 𝒦),
    (isTraceAnnihilatingOp_iff_sum_gksMatrix hF 𝒦).mp hTA, map_zero]

/-- Sharpness witness for `trace_gksMatrix_eq_zero_of_isTraceAnnihilatingOp`: on
`EuclideanSpace ℂ (Fin 2)` with `matrixUnitBasis`, there exists a Hermiticity-preserving
superoperator $\mathcal{K}$ with $\mathrm{Tr}\,\mathsf{k} = 0$ that is not trace-annihilating. -/
theorem exists_trace_gksMatrix_zero_not_isTraceAnnihilatingOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    let F := matrixUnitBasis e₂
    ∃ 𝒦 : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsHermiticityPreserving 𝒦 ∧
        (gksMatrix F 𝒦).trace = 0 ∧
        ¬ IsTraceAnnihilatingOp 𝒦 := by
  intro e₂ F
  have hF : IsHSOrthonormalBasis F := isHSOrthonormalBasis_matrixUnitBasis e₂
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦, 𝒦 = gksFamily F (0, 0) (0, 0) - gksFamily F (1, 1) (1, 1) := ⟨_, rfl⟩
  have hon := (isSuperHSOrthonormal_iff_ite _).mp (isSuperHSOrthonormalBasis_gksFamily hF).1
  have hgks (a b : Fin 2 × Fin 2) :
      gksMatrix F 𝒦 a b =
        (if a = (0, 0) ∧ b = (0, 0) then 1 else 0) -
          (if a = (1, 1) ∧ b = (1, 1) then 1 else 0) := by
    rw [gksMatrix_apply, h𝒦, sub_eq_add_neg, ← neg_one_smul ℂ, superHSInner_add_right,
      superHSInner_smul_right, hon (a, b) ((0, 0), (0, 0)), hon (a, b) ((1, 1), (1, 1))]
    simp only [Prod.mk.injEq, neg_one_mul, ← sub_eq_add_neg]
  have hHerm : (gksMatrix F 𝒦).IsHermitian := by
    ext a b
    rw [Matrix.conjTranspose_apply, hgks b a, hgks a b, star_sub]
    by_cases ha0 : a = (0, 0) <;> by_cases hb0 : b = (0, 0) <;>
      by_cases ha1 : a = (1, 1) <;> by_cases hb1 : b = (1, 1) <;>
      simp [ha0, hb0, ha1, hb1]
  refine ⟨𝒦, (isHermiticityPreserving_iff_isHermitian_gksMatrix hF 𝒦).mpr hHerm, ?_, ?_⟩
  · rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hgks, and_self]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  · intro hTA
    have h00 := hTA (matrixUnitOp e₂ 0 0)
    have hF_def : F = matrixUnitBasis e₂ := rfl
    have hval : 𝒦 (matrixUnitOp e₂ 0 0) = matrixUnitOp e₂ 0 0 := by
      rw [h𝒦, LinearMap.sub_apply, gksFamily_apply, gksFamily_apply, hF_def,
        matrixUnitBasis_def, matrixUnitBasis_def, star_matrixUnitOp, star_matrixUnitOp,
        matrixUnitOp_comp_matrixUnitOp_ite, matrixUnitOp_comp_matrixUnitOp_ite]
      simp only [Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, LinearMap.comp_zero,
        sub_zero, matrixUnitOp_comp_matrixUnitOp_ite]
    rw [hval, ← hsInner_one_left, ← hsInner_conj_symm, hsInner_matrixUnitOp_left,
      Module.End.one_eq_id, LinearMap.id_apply, e₂.inner_eq_ite] at h00
    simp only [↓reduceIte, star_one] at h00
    exact one_ne_zero h00

end TraceAnnihilationCharacterizations

/-! ### 5. Basis multiplication law and the GKS matrix ODE -/

section MultiplicationLawAndGKSMatrixODE
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Multiplication law in a Hilbert–Schmidt orthonormal basis $F$:
$F_\gamma F_\alpha = \sum_\lambda \Pi^\lambda_{\gamma\alpha} F_\lambda$. -/
theorem comp_eq_sum_gksMultTensor {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (γ a : α) :
    F γ ∘ₗ F a = ∑ lam, gksMultTensor F lam γ a • F lam := by
  simpa only [gksMultTensor_def] using (hs_sum_repr hF (F γ ∘ₗ F a)).symm

/-- Uniqueness characterization of the multiplication structure constants `gksMultTensor F` in a
Hilbert–Schmidt orthonormal basis. -/
theorem gksMultTensor_eq_iff {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (P : α → α → α → ℂ) :
    P = gksMultTensor F ↔ ∀ γ a, F γ ∘ₗ F a = ∑ lam, P lam γ a • F lam := by
  constructor
  · rintro rfl γ a
    exact comp_eq_sum_gksMultTensor hF γ a
  · intro h
    ext lam γ a
    rw [gksMultTensor_def]
    exact hs_sum_repr_unique hF (h γ a) lam

/-- Repaired adjoint multiplication law in a Hilbert–Schmidt orthonormal basis $F$:
$F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu^*$. -/
theorem star_comp_star_eq_sum_gksMultTensor {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (β δ : α) :
    star (F β) ∘ₗ star (F δ) = ∑ μ, star (gksMultTensor F μ δ β) • star (F μ) := by
  have hmul : star (F β) ∘ₗ star (F δ) = star (F δ ∘ₗ F β) :=
    (star_mul (F δ) (F β)).symm
  rw [hmul, comp_eq_sum_gksMultTensor hF δ β, star_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ star_smul _ _

/-- When every basis element $F_\mu$ is self-adjoint (such as the Pauli basis `pauliOpONB`),
$F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu$. -/
theorem star_comp_star_eq_printed_of_isSelfAdjoint {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (hSA : ∀ μ, IsSelfAdjoint (F μ)) (β δ : α) :
    star (F β) ∘ₗ star (F δ) = ∑ μ, star (gksMultTensor F μ δ β) • F μ := by
  rw [star_comp_star_eq_sum_gksMultTensor hF β δ]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [(hSA μ).star_eq]

/-- Counterexample for : on `EuclideanSpace ℂ (Fin 2)` with the canonical
matrix-unit Hilbert–Schmidt orthonormal basis `F = matrixUnitBasis e₂`, the printed identity
$F_\beta^* F_\delta^* = \sum_\mu \overline{\Pi^\mu_{\delta\beta}} F_\mu$ (omitting the adjoint on
$F_\mu$) fails for $\beta = (1, 0)$ and $\delta = (0, 0)$. -/
theorem erratum_3a_multFastFast_counterexample :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    let F := matrixUnitBasis e₂
    IsHSOrthonormalBasis F ∧
      star (F (1, 0)) ∘ₗ star (F (0, 0)) = matrixUnitOp e₂ 1 0 ∧
      (∑ μ, star (gksMultTensor F μ (0, 0) (1, 0)) • F μ) = matrixUnitOp e₂ 0 1 ∧
      star (F (1, 0)) ∘ₗ star (F (0, 0)) ≠
        ∑ μ, star (gksMultTensor F μ (0, 0) (1, 0)) • F μ := by
  intro e₂ F
  have hF : IsHSOrthonormalBasis F := isHSOrthonormalBasis_matrixUnitBasis e₂
  have hlhs : star (F (1, 0)) ∘ₗ star (F (0, 0)) = matrixUnitOp e₂ 1 0 := by
    simp [F, matrixUnitBasis_def, star_matrixUnitOp, matrixUnitOp_comp_matrixUnitOp_ite]
  have hprod : F (0, 0) ∘ₗ F (1, 0) = F (1, 0) := by
    simp [F, matrixUnitBasis_def, matrixUnitOp_comp_matrixUnitOp_ite]
  have hrhs : (∑ μ, star (gksMultTensor F μ (0, 0) (1, 0)) • F μ) = matrixUnitOp e₂ 0 1 := by
    have hcoeff (μ : Fin 2 × Fin 2) :
        star (gksMultTensor F μ (0, 0) (1, 0)) = if μ = (1, 0) then 1 else 0 := by
      rw [gksMultTensor_def, hprod, (isHSOrthonormal_iff_ite F).mp hF.1]
      by_cases hμ : μ = (1, 0) <;> simp [hμ]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single (1, 0)]
    · simp [F, matrixUnitBasis_def]
    · intro μ _ hμ; simp [hμ]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (1, 0)))
  refine ⟨hF, hlhs, hrhs, fun heq ↦ ?_⟩
  rw [hlhs, hrhs] at heq
  have hv := LinearMap.congr_fun heq (e₂ 0)
  simp only [matrixUnitOp_apply, e₂.inner_eq_ite, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, one_smul, zero_smul] at hv
  exact e₂.orthonormal.ne_zero 1 hv

/-- Four-fold GKS expansion of a composite superoperator action $(\mathcal{K} \circ \mathcal{E})
(\rho_0) = \sum_{\gamma,\delta,\alpha,\beta} \mathsf{k}^{\gamma\delta} g^{\alpha\beta}
F_\gamma F_\alpha \rho_0 F_\beta^* F_\delta^*$. -/
theorem comp_apply_eq_fourfold_sum_gksMatrix {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒦 ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (ρ₀ : H →ₗ[ℂ] H) :
    (𝒦 ∘ₗ ℰ) ρ₀ =
      ∑ γ, ∑ δ, ∑ a, ∑ b,
        (gksMatrix F 𝒦 γ δ * gksMatrix F ℰ a b) •
          (F γ ∘ₗ F a ∘ₗ ρ₀ ∘ₗ star (F b) ∘ₗ star (F δ)) := by
  rw [LinearMap.comp_apply, eq_sum_gksMatrix hF 𝒦 (ℰ ρ₀)]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [eq_sum_gksMatrix hF ℰ ρ₀]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]

/-- The GKS evolution tensor
$A^{\lambda\mu}_{\alpha\beta}(\mathsf{k}) = \sum_{\gamma,\delta} \mathsf{k}^{\gamma\delta}
\Pi^\lambda_{\gamma\alpha} \overline{\Pi^\mu_{\delta\beta}}$ governing superoperator composition
and the GKS matrix differential equation. -/
def gksEvolutionTensor {α : Type*} [Fintype α] (F : α → H →ₗ[ℂ] H) (kMat : Matrix α α ℂ)
    (lam μ a b : α) : ℂ :=
  ∑ γ, ∑ δ, kMat γ δ * gksMultTensor F lam γ a * star (gksMultTensor F μ δ b)

theorem gksEvolutionTensor_def {α : Type*} [Fintype α] (F : α → H →ₗ[ℂ] H) (kMat : Matrix α α ℂ)
    (lam μ a b : α) :
    gksEvolutionTensor F kMat lam μ a b =
      ∑ γ, ∑ δ, kMat γ δ * gksMultTensor F lam γ a * star (gksMultTensor F μ δ b) := by
  rfl

@[simp, grind =] theorem gksEvolutionTensor_apply {α : Type*} [Fintype α] (F : α → H →ₗ[ℂ] H)
    (kMat : Matrix α α ℂ) (lam μ a b : α) :
    gksEvolutionTensor F kMat lam μ a b =
      ∑ γ, ∑ δ, kMat γ δ * gksMultTensor F lam γ a * star (gksMultTensor F μ δ b) := by
  rfl

private lemma sandwich_comp_eq_sum_gksMultTensor {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (γ δ a b : α) (ρ₀ : H →ₗ[ℂ] H) :
    F γ ∘ₗ F a ∘ₗ ρ₀ ∘ₗ star (F b) ∘ₗ star (F δ) =
      ∑ lam, ∑ μ,
        (gksMultTensor F lam γ a * star (gksMultTensor F μ δ b)) •
          (F lam ∘ₗ ρ₀ ∘ₗ star (F μ)) := by
  have hassoc : F γ ∘ₗ F a ∘ₗ ρ₀ ∘ₗ star (F b) ∘ₗ star (F δ) =
      (F γ ∘ₗ F a) ∘ₗ ρ₀ ∘ₗ (star (F b) ∘ₗ star (F δ)) := by
    ext v; rfl
  rw [hassoc, comp_eq_sum_gksMultTensor hF γ a, star_comp_star_eq_sum_gksMultTensor hF b δ]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_comm]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] in
private lemma sum6_reorder {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → α → α → α → α → α → M) :
    (∑ γ, ∑ δ, ∑ a, ∑ b, ∑ lam, ∑ μ, f γ δ a b lam μ) =
      ∑ lam, ∑ μ, ∑ a, ∑ b, ∑ γ, ∑ δ, f γ δ a b lam μ := by
  let e : (α × α) × (α × α) × (α × α) ≃ (α × α) × (α × α) × (α × α) :=
    { toFun p := (p.2.2, p.2.1, p.1)
      invFun p := (p.2.2, p.2.1, p.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv e
      (fun p : (α × α) × (α × α) × (α × α) ↦ f p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (fun p : (α × α) × (α × α) × (α × α) ↦ f p.2.2.1 p.2.2.2 p.2.1.1 p.2.1.2 p.1.1 p.1.2)
      fun _ ↦ rfl)

/-- Expansion of $(\mathcal{K} \circ \mathcal{E})(\rho_0)$ in the GKS basis with contracted
structure-constant coefficients $\hat{\mathsf{k}}^{\lambda\mu} = \sum_{\alpha,\beta}
A^{\lambda\mu}_{\alpha\beta}(\mathsf{k}) g^{\alpha\beta}$. -/
theorem comp_apply_eq_sum_gksEvolutionTensor {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒦 ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (ρ₀ : H →ₗ[ℂ] H) :
    (𝒦 ∘ₗ ℰ) ρ₀ =
      ∑ lam, ∑ μ,
        (∑ a, ∑ b, gksEvolutionTensor F (gksMatrix F 𝒦) lam μ a b * gksMatrix F ℰ a b) •
          (F lam ∘ₗ ρ₀ ∘ₗ star (F μ)) := by
  rw [comp_apply_eq_fourfold_sum_gksMatrix hF 𝒦 ℰ ρ₀]
  simp_rw [sandwich_comp_eq_sum_gksMultTensor hF, Finset.smul_sum, smul_smul]
  rw [sum6_reorder]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [gksEvolutionTensor_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  ring

/-- GKS matrix of a superoperator composition $\mathcal{K} \circ \mathcal{E}$ expressed via
`gksEvolutionTensor`:
$(G(\mathcal{K} \circ \mathcal{E}))_{\lambda\mu} = \sum_{\alpha,\beta}
A^{\lambda\mu}_{\alpha\beta}(G(\mathcal{K}))\, (G(\mathcal{E}))_{\alpha\beta}$. -/
theorem gksMatrix_comp {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (𝒦 ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (lam μ : α) :
    gksMatrix F (𝒦 ∘ₗ ℰ) lam μ =
      ∑ a, ∑ b, gksEvolutionTensor F (gksMatrix F 𝒦) lam μ a b * gksMatrix F ℰ a b := by
  let M : Matrix α α ℂ := Matrix.of fun l m ↦
    ∑ a, ∑ b, gksEvolutionTensor F (gksMatrix F 𝒦) l m a b * gksMatrix F ℰ a b
  have hM : gksMatrix F (𝒦 ∘ₗ ℰ) = M :=
    (gksMatrix_eq_iff hF (𝒦 ∘ₗ ℰ) M).mpr fun ρ₀ ↦ comp_apply_eq_sum_gksEvolutionTensor hF 𝒦 ℰ ρ₀
  exact congrArg (fun N : Matrix α α ℂ ↦ N lam μ) hM

/-- State-independent linear differential equation for the GKS matrix $g(t)$ of $\mathcal{V}(t)$
whenever $\mathcal{V}'(t) = \mathcal{K} \circ \mathcal{V}(t)$:
$\frac{d}{dt} g^{\lambda\mu}(t) = \sum_{\alpha,\beta} A^{\lambda\mu}_{\alpha\beta}(\mathsf{k})\,
g^{\alpha\beta}(t)$. -/
theorem hasDerivAt_gksMatrix_eq_sum_gksEvolutionTensor {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱' 𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hK : 𝒱' = 𝒦 ∘ₗ 𝒱 t) (lam μ : α) :
    HasDerivAt (fun s ↦ gksMatrix F (𝒱 s) lam μ)
      (∑ a, ∑ b, gksEvolutionTensor F (gksMatrix F 𝒦) lam μ a b * gksMatrix F (𝒱 t) a b) t := by
  have hd := (hasSuperOpDerivAt_iff_gksMatrix hF 𝒱 𝒱' t).mp h lam μ
  rwa [hK, gksMatrix_comp hF 𝒦 (𝒱 t) lam μ] at hd

/-- State-independent differential equation for the GKS matrix $g(t)$ of an invertible evolution
$\mathcal{V}$ in terms of the GKS matrix $\mathsf{k}(t)$ of its time-local generator
$\mathcal{K}(t) = \mathcal{V}'(t)\mathcal{V}(t)^{-1}$, governing the evolution for every initial
operator $\rho_0$. -/
theorem hasDerivAt_gksMatrix_gksGeneratorOp {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱_equiv : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) (hinv : 𝒱 t = 𝒱_equiv.toLinearMap) (lam μ : α) :
    HasDerivAt (fun s ↦ gksMatrix F (𝒱 s) lam μ)
      (∑ a, ∑ b,
        gksEvolutionTensor F (gksMatrix F (gksGeneratorOp 𝒱' 𝒱_equiv)) lam μ a b *
          gksMatrix F (𝒱 t) a b) t := by
  refine hasDerivAt_gksMatrix_eq_sum_gksEvolutionTensor hF h ?_ lam μ
  rw [hinv, gksGeneratorOp_comp_self]

end MultiplicationLawAndGKSMatrixODE

end Papers.arxiv_2408_03086
