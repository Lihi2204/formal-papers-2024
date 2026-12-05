module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_17334.Model
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Riesz Representer, Efficient Score, Nuisance Variance Problem, and Plug-In Information

Formalizes Section 2.2 of Medovikov, Panchenko, and Prokhorov (`arXiv:2401.17334v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2401.17334».linearParamFunctional`,
  `Papers.«arxiv-2401.17334».hasDerivAt_linearParamFunctional`: linear marginal functional `λ' β`
  and its directional derivative.
* `Papers.«arxiv-2401.17334».efficientScoreVec`,
  `Papers.«arxiv-2401.17334».efficientFisherInfo`,
  `Papers.«arxiv-2401.17334».assumptionA3_iff_efficientFisherInfo_posDef`: efficient score vector
  (`S_β`), efficient Fisher information matrix (`E[S_β S_β']`), PSD/Loewner bounds, and A3.
* `Papers.«arxiv-2401.17334».combinedScoreLp`,
  `Papers.«arxiv-2401.17334».sInf_copulaTangentDensity_variance_eq`: Hilbert-projection
  characterization of the componentwise nuisance variance minimization problem.
* `Papers.«arxiv-2401.17334».rieszScoreRep_eq_combinedScoreLp`,
  `Papers.«arxiv-2401.17334».forall_linearParamFunctional_bdd_iff_assumptionA3`,
  `Papers.«arxiv-2401.17334».sSup_sq_linearParamFunctional_div_fisherNorm_sq`: explicit Riesz
  representer formula, boundedness equivalence with Assumption A3, and supremum identity.
* `Papers.«arxiv-2401.17334».empPlugInScore`, `Papers.«arxiv-2401.17334».empNuisanceVarObj`,
  `Papers.«arxiv-2401.17334».empEfficientInfoMatrix`,
  `Papers.«arxiv-2401.17334».posSemidef_empEfficientInfoMatrix`: plug-in estimators and PSD check.

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section 2.2, lines 369–472, 518–529):
  `\label{eq:variance_problem}` (`sInf_copulaTangentDensity_variance_eq`), `\label{eq:sup}`
  (`sSup_sq_linearParamFunctional_div_fisherNorm_sq`), `\label{eq:score}` (`efficientScoreVec`,
  `efficientFisherInfo`), `\label{eq:representer_nu}` (`rieszScoreRep_eq_combinedScoreLp`), and
  `\label{eq:asvar}` (`empPlugInScore`, `empNuisanceVarObj`, `empEfficientInfoMatrix`).
  See `README.md#formalization-notes` and `SourceErrata` for the marginal-slice vs. scalar
  zero-mean constraint in `\label{eq:variance_problem}`, `\label{eq:score}`, and `\label{eq:asvar}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology InnerProductSpace

private lemma inner_toEuclideanLin_eq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v w : EuclideanSpace ℝ (Fin p)) :
    ⟪v, A.toEuclideanLin w⟫_ℝ = ∑ q : Fin p, ∑ r : Fin p, v.ofLp q * A q r * w.ofLp r := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma toEuclideanLin_pos_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hvo : v.ofLp ≠ 0 := fun h ↦ hv (by ext i; exact congrFun h i)
  have hpos := hA.dotProduct_mulVec_pos hvo
  rwa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]

/-! ### 1. Linear Marginal Parameter Functional -/

section LinearFunctional
/-- The linear functional `ρ(β) = ⟪lam, β⟫_ℝ` on marginal parameters. -/
def linearParamFunctional {p : ℕ} (lam β : EuclideanSpace ℝ (Fin p)) : ℝ := ⟪lam, β⟫_ℝ
theorem linearParamFunctional_def {p : ℕ} (lam : EuclideanSpace ℝ (Fin p)) :
    linearParamFunctional lam = fun β ↦ ⟪lam, β⟫_ℝ := (rfl)
@[simp, grind =]
theorem linearParamFunctional_apply {p : ℕ} (lam β : EuclideanSpace ℝ (Fin p)) :
    linearParamFunctional lam β = ⟪lam, β⟫_ℝ := (rfl)

/-- Directional derivative `d/dt ρ(β₀ + t ν_β)|_{t=0} = ρ(ν_β)`. -/
theorem hasDerivAt_linearParamFunctional {p : ℕ} (lam β₀ ν_β : EuclideanSpace ℝ (Fin p)) :
    HasDerivAt (fun t : ℝ ↦ linearParamFunctional lam (β₀ + t • ν_β))
      (linearParamFunctional lam ν_β) 0 := by
  rw [show (fun t : ℝ ↦ linearParamFunctional lam (β₀ + t • ν_β)) =
      fun t : ℝ ↦ linearParamFunctional lam β₀ + t * linearParamFunctional lam ν_β from
    funext fun t ↦ by simp [inner_add_right, real_inner_smul_right]]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (linearParamFunctional lam ν_β)).const_add
    (linearParamFunctional lam β₀)
end LinearFunctional

/-! ### 2. Efficient Score Vector and Efficient Fisher Information -/

section EfficientScoreAndInfo
variable {m p : ℕ}

section
variable (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
  (c₀ : (Fin m → ℝ) → ℝ)
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

/-- Semiparametric efficient score vector `S_β` projecting `targetScoreLp` onto
`(copulaNuisanceSpace)ᗮ`. -/
def efficientScoreVec : Fin p → Lp ℝ 2 (jointMeasure f β₀ c₀) :=
  MeasureTheory.efficientScore (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)
theorem efficientScoreVec_def :
    efficientScoreVec f β₀ c₀ hf_mem = MeasureTheory.efficientScore
      (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) := (rfl)
@[simp, grind =]
theorem efficientScoreVec_apply (q : Fin p) :
    efficientScoreVec f β₀ c₀ hf_mem q = targetScoreLp f β₀ c₀ hf_mem q -
      (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q) := (rfl)

/-- Every coordinate of `efficientScoreVec` lies in `(copulaNuisanceSpace f β₀ c₀)ᗮ`. -/
theorem efficientScoreVec_mem_orthogonal (q : Fin p) :
    efficientScoreVec f β₀ c₀ hf_mem q ∈ (copulaNuisanceSpace f β₀ c₀)ᗮ := by
  rw [efficientScoreVec_def]; exact MeasureTheory.efficientScore_mem_orthogonal _ _ q

/-- Semiparametric efficient Fisher information matrix `E[S_β S_β']`. -/
def efficientFisherInfo : Matrix (Fin p) (Fin p) ℝ :=
  MeasureTheory.efficientInfoMatrix (jointMeasure f β₀ c₀)
    (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)
theorem efficientFisherInfo_def :
    efficientFisherInfo f β₀ c₀ hf_mem = MeasureTheory.efficientInfoMatrix
      (jointMeasure f β₀ c₀) (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) := (rfl)
@[simp, grind =]
theorem efficientFisherInfo_apply (i j : Fin p) :
    efficientFisherInfo f β₀ c₀ hf_mem i j =
      ⟪efficientScoreVec f β₀ c₀ hf_mem i, efficientScoreVec f β₀ c₀ hf_mem j⟫_ℝ := (rfl)

/-- Integral representation of entries of `efficientFisherInfo`. -/
theorem efficientFisherInfo_eq_integral (i j : Fin p) :
    efficientFisherInfo f β₀ c₀ hf_mem i j = ∫ y, efficientScoreVec f β₀ c₀ hf_mem i y *
      efficientScoreVec f β₀ c₀ hf_mem j y ∂jointMeasure f β₀ c₀ := by
  rw [efficientFisherInfo_apply, ← fisherInner_apply f β₀ c₀, fisherInner_eq_integral]

/-- `efficientFisherInfo` is positive semidefinite. -/
theorem posSemidef_efficientFisherInfo : (efficientFisherInfo f β₀ c₀ hf_mem).PosSemidef := by
  rw [efficientFisherInfo_def, MeasureTheory.efficientInfoMatrix_def]
  exact MeasureTheory.posSemidef_l2CovMatrix _ _

/-- `efficientFisherInfo` is symmetric. -/
theorem isSymm_efficientFisherInfo : (efficientFisherInfo f β₀ c₀ hf_mem).IsSymm :=
  (posSemidef_efficientFisherInfo f β₀ c₀ hf_mem).isHermitian

/-- Loewner dominance of the parametric Fisher information matrix over `efficientFisherInfo`. -/
theorem posSemidef_parametricInfo_sub_efficientFisherInfo :
    (MeasureTheory.l2CovMatrix (jointMeasure f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) -
      efficientFisherInfo f β₀ c₀ hf_mem).PosSemidef := by
  rw [efficientFisherInfo_def]
  exact MeasureTheory.posSemidef_l2CovMatrix_sub_efficientInfoMatrix _ _ _
end

/-- Under Assumptions A1–A2 (`m ≥ 1`), each `efficientScoreVec` coordinate lies in `zeroMeanL2`. -/
theorem efficientScoreVec_mem_zeroMeanL2 [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    [IsFiniteMeasure (jointMeasure f β₀ c₀)] (q : Fin p) :
    efficientScoreVec f β₀ c₀ hf_mem q ∈ MeasureTheory.zeroMeanL2 (jointMeasure f β₀ c₀) := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  obtain ⟨_, hc₀_hold, _⟩ := assumptionA2_iff.mp hA2
  rw [efficientScoreVec_def]
  exact MeasureTheory.efficientScore_mem_zeroMeanL2
    (copulaNuisanceSpace_le_zeroMeanL2 hf_marg hc₀_cop hc₀_hold.ae_pos)
    (targetScoreLp_mem_zeroMeanL2 hA1 hA2 hf_mem) q

/-- Under Assumptions A1–A2 (`m ≥ 1`), each `efficientScoreVec` coordinate has mean zero. -/
theorem integral_efficientScoreVec_eq_zero [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (q : Fin p) :
    ∫ y, efficientScoreVec f β₀ c₀ hf_mem q y ∂jointMeasure f β₀ c₀ = 0 := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop
  exact MeasureTheory.mem_zeroMeanL2_iff.mp (efficientScoreVec_mem_zeroMeanL2 hA1 hA2 hf_mem q)

/-- Assumption A3 holds iff `efficientFisherInfo` is strictly positive definite. -/
theorem assumptionA3_iff_efficientFisherInfo_posDef {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)} :
    AssumptionA3 f β₀ c₀ hf_mem ↔ (efficientFisherInfo f β₀ c₀ hf_mem).PosDef := by
  rw [assumptionA3_iff, efficientFisherInfo_def]
end EfficientScoreAndInfo

/-! ### 3. Tangent Decomposition and Nuisance Variance Problem -/

section TangentAndVarianceProblem
variable {m p : ℕ}

section
variable (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
  (c₀ : (Fin m → ℝ) → ℝ)
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

/-- Score-space embedding `∑ q, ν_β[q] • targetScoreLp q + ξ_γ` of `(ν_β, ξ_γ)`. -/
def combinedScoreLp (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    Lp ℝ 2 (jointMeasure f β₀ c₀) :=
  (∑ q : Fin p, ν_β.ofLp q • targetScoreLp f β₀ c₀ hf_mem q) + ξ_γ
theorem combinedScoreLp_def :
    combinedScoreLp f β₀ c₀ hf_mem = fun ν_β ξ_γ ↦
      (∑ q : Fin p, ν_β.ofLp q • targetScoreLp f β₀ c₀ hf_mem q) + ξ_γ := (rfl)
@[simp, grind =]
theorem combinedScoreLp_apply (ν_β : EuclideanSpace ℝ (Fin p))
    (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ =
      (∑ q : Fin p, ν_β.ofLp q • targetScoreLp f β₀ c₀ hf_mem q) + ξ_γ := (rfl)

/-- Closedness of the algebraic sum `span(range targetScoreLp) ⊔ copulaNuisanceSpace`. -/
theorem fisherTangentSpace_eq_sup : fisherTangentSpace f β₀ c₀ hf_mem =
    Submodule.span ℝ (Set.range (targetScoreLp f β₀ c₀ hf_mem)) ⊔
      copulaNuisanceSpace f β₀ c₀ := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range (targetScoreLp f β₀ c₀ hf_mem))
  have hclosed := Submodule.isClosed_sup_finiteDimensional (copulaNuisanceSpace f β₀ c₀)
    (Submodule.span ℝ (Set.range (targetScoreLp f β₀ c₀ hf_mem)))
    (isClosed_copulaNuisanceSpace f β₀ c₀)
  rw [fisherTangentSpace_def, sup_comm]; exact hclosed.submodule_topologicalClosure_eq
end

/-- Any `L²`-integrable `copulaScoreFun` of a copula tangent density lies in
`copulaNuisanceSpace`. -/
theorem mem_copulaNuisanceSpace_of_isCopulaTangentDensity
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
    {c₀ : (Fin m → ℝ) → ℝ} {g : (Fin m → ℝ) → ℝ} (hg : IsCopulaTangentDensity m g)
    (hm : MemLp (copulaScoreFun f β₀ c₀ g) 2 (jointMeasure f β₀ c₀)) :
    hm.toLp (copulaScoreFun f β₀ c₀ g) ∈ copulaNuisanceSpace f β₀ c₀ := by
  rw [copulaNuisanceSpace_def]
  exact Submodule.le_topologicalClosure _ (mem_copulaTangentSubmodule_iff.mpr ⟨g, hg, hm, rfl⟩)

section
variable {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
  {c₀ : (Fin m → ℝ) → ℝ}
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

private def nuisanceProjNeg (ν : EuclideanSpace ℝ (Fin p)) : Lp ℝ 2 (jointMeasure f β₀ c₀) :=
  - ∑ q : Fin p, ν.ofLp q •
    (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q)
private lemma nuisanceProjNeg_mem (ν : EuclideanSpace ℝ (Fin p)) :
    nuisanceProjNeg hf_mem ν ∈ copulaNuisanceSpace f β₀ c₀ :=
  (copulaNuisanceSpace f β₀ c₀).neg_mem (Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
private lemma inner_sum_efficientScoreVec (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪∑ q : Fin p, u.ofLp q • efficientScoreVec f β₀ c₀ hf_mem q,
      ∑ r : Fin p, v.ofLp r • efficientScoreVec f β₀ c₀ hf_mem r⟫_ℝ =
      ⟪u, (efficientFisherInfo f β₀ c₀ hf_mem).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    ← efficientFisherInfo_apply f β₀ c₀ hf_mem]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
private lemma combinedScoreLp_eq_add_proj (ν_β : EuclideanSpace ℝ (Fin p))
    (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ =
      (∑ q : Fin p, ν_β.ofLp q • efficientScoreVec f β₀ c₀ hf_mem q) +
        ((∑ q : Fin p, ν_β.ofLp q • (copulaNuisanceSpace f β₀ c₀).starProjection
          (targetScoreLp f β₀ c₀ hf_mem q)) + ξ_γ) := by
  rw [combinedScoreLp_apply, ← add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [← smul_add, efficientScoreVec_apply, sub_add_cancel]

/-- Almost-everywhere identification of `combinedScoreLp ν_β (hm.toLp (copulaScoreFun g))` with
`directionalScoreFun f β₀ c₀ ν_β g`. -/
theorem combinedScoreLp_ae_eq_directionalScoreFun
    (ν_β : EuclideanSpace ℝ (Fin p)) {g : (Fin m → ℝ) → ℝ}
    (hm : MemLp (copulaScoreFun f β₀ c₀ g) 2 (jointMeasure f β₀ c₀)) :
    combinedScoreLp f β₀ c₀ hf_mem ν_β (hm.toLp (copulaScoreFun f β₀ c₀ g)) =ᵐ[jointMeasure f β₀ c₀]
      directionalScoreFun f β₀ c₀ ν_β g := by
  let P₀ := jointMeasure f β₀ c₀; let s_t := targetScoreLp f β₀ c₀ hf_mem
  have hsum_ae : (∑ q : Fin p, ν_β.ofLp q • s_t q : Lp ℝ 2 P₀) =ᵐ[P₀]
      fun y ↦ ∑ q : Fin p, ν_β.ofLp q * componentScoreFun f β₀ c₀ q y := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P₀] with y hy; simpa using hy
    | insert q s hqs ih =>
      filter_upwards [Lp.coeFn_add (ν_β.ofLp q • s_t q) (∑ r ∈ s, ν_β.ofLp r • s_t r),
        Lp.coeFn_smul (ν_β.ofLp q) (s_t q), targetScoreLp_coeFn f β₀ c₀ hf_mem q, ih] with
        y ha hs hq hih
      simp_rw [Finset.sum_insert hqs]; rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hq,
        hih]
  filter_upwards [Lp.coeFn_add (∑ q : Fin p, ν_β.ofLp q • s_t q)
      (hm.toLp (copulaScoreFun f β₀ c₀ g)), hsum_ae, hm.coeFn_toLp] with y ha hsum hg
  rw [combinedScoreLp_apply, ha, Pi.add_apply, hsum, hg,
    ← parametricScoreFun_eq_sum_componentScoreFun, directionalScoreFun_apply]

/-- When `ξ_γ ∈ copulaNuisanceSpace`, `combinedScoreLp ν_β ξ_γ` lies in `fisherTangentSpace`. -/
theorem combinedScoreLp_mem_fisherTangentSpace
    (ν_β : EuclideanSpace ℝ (Fin p)) {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)}
    (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) :
    combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ∈ fisherTangentSpace f β₀ c₀ hf_mem := by
  rw [combinedScoreLp_apply, fisherTangentSpace_eq_sup]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))) (Submodule.mem_sup_right hξ)

/-- Orthogonal Pythagorean decomposition of the squared Fisher norm of `combinedScoreLp`. -/
theorem fisherNorm_combinedScoreLp_sq (ν_β : EuclideanSpace ℝ (Fin p))
    {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)} (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) :
    fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) ^ 2 =
      ⟪ν_β, (efficientFisherInfo f β₀ c₀ hf_mem).toEuclideanLin ν_β⟫_ℝ +
        ‖(∑ q : Fin p, ν_β.ofLp q • (copulaNuisanceSpace f β₀ c₀).starProjection
          (targetScoreLp f β₀ c₀ hf_mem q)) + ξ_γ‖ ^ 2 := by
  rw [fisherNorm_apply, combinedScoreLp_eq_add_proj, norm_add_sq_real,
    Submodule.inner_left_of_mem_orthogonal (Submodule.add_mem _ (Submodule.sum_mem _ fun _ _ ↦
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) hξ)
      (Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (efficientScoreVec_mem_orthogonal f β₀ c₀ hf_mem q)),
    mul_zero, add_zero, ← real_inner_self_eq_norm_sq, inner_sum_efficientScoreVec]

private lemma fisherNorm_targetScoreLp_add_sq (q : Fin p) {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)}
    (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) :
    fisherNorm f β₀ c₀ (targetScoreLp f β₀ c₀ hf_mem q + ξ_γ) ^ 2 =
      efficientFisherInfo f β₀ c₀ hf_mem q q + ‖(copulaNuisanceSpace f β₀ c₀).starProjection
        (targetScoreLp f β₀ c₀ hf_mem q) + ξ_γ‖ ^ 2 := by
  let e_q : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single q (1 : ℝ)
  have hsingle : ∀ g : Fin p → Lp ℝ 2 (jointMeasure f β₀ c₀),
      (∑ r : Fin p, e_q.ofLp r • g r) = g q := fun g ↦ by simp [e_q]
  have hquad : ⟪e_q, (efficientFisherInfo f β₀ c₀ hf_mem).toEuclideanLin e_q⟫_ℝ =
      efficientFisherInfo f β₀ c₀ hf_mem q q := by rw [inner_toEuclideanLin_eq]; simp [e_q]
  have hpyth := fisherNorm_combinedScoreLp_sq hf_mem e_q hξ
  rwa [combinedScoreLp_apply, hsingle, hsingle, hquad] at hpyth
private lemma fisherNorm_nuisanceProjNeg_sq (ν : EuclideanSpace ℝ (Fin p)) :
    fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν (nuisanceProjNeg hf_mem ν)) ^ 2 =
      ⟪ν, (efficientFisherInfo f β₀ c₀ hf_mem).toEuclideanLin ν⟫_ℝ := by
  rw [fisherNorm_combinedScoreLp_sq hf_mem ν (nuisanceProjNeg_mem hf_mem ν)]; simp [nuisanceProjNeg]
end

section
variable (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
  (c₀ : (Fin m → ℝ) → ℝ)
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

/-- Hilbert projection characterization of componentwise nuisance variance minimization. -/
theorem inf_fisherNorm_sq_copulaNuisanceSpace (q : Fin p)
    {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)} (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) :
    efficientFisherInfo f β₀ c₀ hf_mem q q ≤
        fisherNorm f β₀ c₀ (targetScoreLp f β₀ c₀ hf_mem q + ξ_γ) ^ 2 ∧
      (fisherNorm f β₀ c₀ (targetScoreLp f β₀ c₀ hf_mem q + ξ_γ) ^ 2 =
          efficientFisherInfo f β₀ c₀ hf_mem q q ↔
        ξ_γ = - (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q)) := by
  have hpyth := fisherNorm_targetScoreLp_add_sq hf_mem q hξ
  let rem := (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q) + ξ_γ
  refine ⟨by rw [hpyth]; linarith [sq_nonneg ‖rem‖], ⟨fun heq ↦ ?_, fun hxi ↦ ?_⟩⟩
  · exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (by nlinarith [hpyth] : ‖rem‖ = 0))
  · rw [hpyth, hxi, add_neg_cancel, norm_zero, sq, mul_zero, add_zero]

/-- Raw function-space infimum formulation of nuisance variance minimization. -/
theorem sInf_copulaTangentDensity_variance_eq (q : Fin p) :
    sInf {v : ℝ | ∃ (g : (Fin m → ℝ) → ℝ), IsCopulaTangentDensity m g ∧
        MemLp (copulaScoreFun f β₀ c₀ g) 2 (jointMeasure f β₀ c₀) ∧
        v = ∫ y, (componentScoreFun f β₀ c₀ q y + copulaScoreFun f β₀ c₀ g y) ^ 2
          ∂jointMeasure f β₀ c₀} =
      efficientFisherInfo f β₀ c₀ hf_mem q q := by
  let P₀ := jointMeasure f β₀ c₀; let W := copulaNuisanceSpace f β₀ c₀
  let s_q := targetScoreLp f β₀ c₀ hf_mem q
  have hval_eq : ∀ (g : (Fin m → ℝ) → ℝ) (hm : MemLp (copulaScoreFun f β₀ c₀ g) 2 P₀),
      ∫ y, (componentScoreFun f β₀ c₀ q y + copulaScoreFun f β₀ c₀ g y) ^ 2 ∂P₀ =
        fisherNorm f β₀ c₀ (s_q + hm.toLp (copulaScoreFun f β₀ c₀ g)) ^ 2 := fun g hm ↦ by
    rw [fisherNorm_sq_eq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add s_q (hm.toLp (copulaScoreFun f β₀ c₀ g)),
      targetScoreLp_coeFn f β₀ c₀ hf_mem q, hm.coeFn_toLp] with y ha hq hg
    rw [ha, Pi.add_apply, hq, hg]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 0, isCopulaTangentDensity_zero m,
      by rw [show copulaScoreFun f β₀ c₀ 0 = 0 from funext fun _ ↦ by simp]; exact MemLp.zero,
      rfl⟩ (fun v ⟨g, hg, hm, hv⟩ ↦ by
    rw [hv, hval_eq g hm]
    exact (inf_fisherNorm_sq_copulaNuisanceSpace f β₀ c₀ hf_mem q
      (mem_copulaNuisanceSpace_of_isCopulaTangentDensity hg hm)).1) fun b hb ↦ ?_
  have hξ_mem : - W.starProjection s_q ∈ (copulaTangentSubmodule f β₀ c₀).topologicalClosure :=
    (copulaNuisanceSpace_def f β₀ c₀).symm ▸ W.neg_mem (Submodule.starProjection_apply_mem _ _)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hξ_mem
  obtain ⟨_, hξ_sub, hdist⟩ := Metric.mem_closure_iff.mp hξ_mem
    (Real.sqrt (b - efficientFisherInfo f β₀ c₀ hf_mem q q)) (Real.sqrt_pos.mpr (sub_pos.mpr hb))
  obtain ⟨g, hg, hm, rfl⟩ := mem_copulaTangentSubmodule_iff.mp hξ_sub
  rw [dist_eq_norm, norm_sub_rev, sub_neg_eq_add, add_comm] at hdist
  refine ⟨_, ⟨g, hg, hm, rfl⟩, ?_⟩
  rw [hval_eq g hm, fisherNorm_targetScoreLp_add_sq hf_mem q
    (mem_copulaNuisanceSpace_of_isCopulaTangentDensity hg hm)]
  nlinarith [norm_nonneg (W.starProjection s_q + hm.toLp (copulaScoreFun f β₀ c₀ g)),
    Real.sq_sqrt (sub_nonneg.mpr hb.le)]
end

end TangentAndVarianceProblem

/-! ### 4. Riesz Representer, Boundedness Equivalence, and Supremum Identity -/

section RieszRepresenterAndSup
variable {m p : ℕ}

section
variable (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
  (c₀ : (Fin m → ℝ) → ℝ)
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

/-- Explicit expansion of `rieszScoreRep` in the efficient score basis `efficientScoreVec`. -/
theorem rieszScoreRep_eq_sum_efficientScoreVec (lam : EuclideanSpace ℝ (Fin p)) :
    rieszScoreRep f β₀ c₀ hf_mem lam =
      ∑ r : Fin p, ((efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam).ofLp r •
        efficientScoreVec f β₀ c₀ hf_mem r := by
  have hsymm : ((efficientFisherInfo f β₀ c₀ hf_mem)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_efficientFisherInfo f β₀ c₀ hf_mem).eq]
  rw [rieszScoreRep_apply]; simp_rw [MeasureTheory.partitionedCanonicalGradient_apply,
    ← efficientFisherInfo_def, ← efficientScoreVec_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hqr : (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ r q =
      (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ q r := congrFun (congrFun hsymm.eq q) r
  rw [hqr, mul_comm]

/-- Representation of `rieszScoreRep` in `combinedScoreLp` form `(I, g*')' (E S_β S_β')⁻¹ λ`. -/
theorem rieszScoreRep_eq_combinedScoreLp (lam : EuclideanSpace ℝ (Fin p)) :
    rieszScoreRep f β₀ c₀ hf_mem lam =
      combinedScoreLp f β₀ c₀ hf_mem
        ((efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam)
        (- ∑ q : Fin p, ((efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam).ofLp q •
          (copulaNuisanceSpace f β₀ c₀).starProjection (targetScoreLp f β₀ c₀ hf_mem q)) := by
  rw [rieszScoreRep_eq_sum_efficientScoreVec, combinedScoreLp_apply]
  simp_rw [efficientScoreVec_apply, smul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
end

section
variable {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
  {c₀ : (Fin m → ℝ) → ℝ}
  {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}

/-- Reproducing identity `⟪combinedScoreLp ν_β ξ_γ, rieszScoreRep lam⟫_ℝ = ⟪lam, ν_β⟫_ℝ`. -/
theorem fisherInner_combinedScoreLp_rieszScoreRep
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam ν_β : EuclideanSpace ℝ (Fin p))
    {ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)} (hξ : ξ_γ ∈ copulaNuisanceSpace f β₀ c₀) :
    fisherInner f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ)
      (rieszScoreRep f β₀ c₀ hf_mem lam) = linearParamFunctional lam ν_β := by
  let ν_star := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam
  have hrep_orth : rieszScoreRep f β₀ c₀ hf_mem lam ∈ (copulaNuisanceSpace f β₀ c₀)ᗮ := by
    rw [rieszScoreRep_eq_sum_efficientScoreVec]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (efficientScoreVec_mem_orthogonal f β₀ c₀ hf_mem r)
  have hinv_act : (efficientFisherInfo f β₀ c₀ hf_mem).toEuclideanLin ν_star = lam := by
    simpa only [ν_star, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).det_pos.ne' lam
  rw [fisherInner_apply, combinedScoreLp_eq_add_proj, inner_add_left,
    Submodule.inner_right_of_mem_orthogonal (Submodule.add_mem _ (Submodule.sum_mem _ fun _ _ ↦
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) hξ) hrep_orth,
    add_zero, rieszScoreRep_eq_sum_efficientScoreVec, inner_sum_efficientScoreVec hf_mem ν_β ν_star,
    hinv_act, real_inner_comm, linearParamFunctional_apply]

/-- Squared Fisher norm of `rieszScoreRep lam` under Assumption A3. -/
theorem fisherNorm_rieszScoreRep_sq
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam : EuclideanSpace ℝ (Fin p)) :
    fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 =
      ⟪lam, (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam⟫_ℝ := by
  let ν_star := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam
  rw [fisherNorm_apply, ← real_inner_self_eq_norm_sq, ← fisherInner_apply f β₀ c₀]
  nth_rw 1 [rieszScoreRep_eq_combinedScoreLp f β₀ c₀ hf_mem lam]
  exact fisherInner_combinedScoreLp_rieszScoreRep hA3 lam ν_star (nuisanceProjNeg_mem hf_mem ν_star)

/-- Uniqueness of the Riesz representer in `fisherTangentSpace`. -/
theorem eq_rieszScoreRep_of_forall_fisherInner
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam : EuclideanSpace ℝ (Fin p))
    {η : Lp ℝ 2 (jointMeasure f β₀ c₀)} (hη : η ∈ fisherTangentSpace f β₀ c₀ hf_mem)
    (h_eq : ∀ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
      ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ →
      fisherInner f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) η =
        linearParamFunctional lam ν_β) :
    η = rieszScoreRep f β₀ c₀ hf_mem lam := by
  obtain ⟨u, hu, ξ_γ, hξ, huξ⟩ := Submodule.mem_sup.mp
    ((fisherTangentSpace_eq_sup f β₀ c₀ hf_mem) ▸ (fisherTangentSpace f β₀ c₀ hf_mem).sub_mem hη
      (rieszScoreRep_mem_fisherTangentSpace f β₀ c₀ hf_mem lam))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hδ_eq : combinedScoreLp f β₀ c₀ hf_mem (WithLp.toLp 2 c) ξ_γ =
      η - rieszScoreRep f β₀ c₀ hf_mem lam := by rw [combinedScoreLp_apply]; simpa [hc] using huξ
  refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
  nth_rw 1 [← hδ_eq]
  rw [inner_sub_right, ← fisherInner_apply f β₀ c₀, ← fisherInner_apply f β₀ c₀,
    h_eq (WithLp.toLp 2 c) ξ_γ hξ, fisherInner_combinedScoreLp_rieszScoreRep hA3 lam _ hξ, sub_self]
end

/-- Direct estimator-difference reproducing identity along `β₁ - β₀` and `c₁ - c₀`. -/
theorem fisherInner_copulaDiff_rieszScoreRep
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
    {c₀ c₁ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem)
    (hc₀ : ProbabilityTheory.IsMultivariateCopulaDensity m c₀)
    (hc₁ : ProbabilityTheory.IsMultivariateCopulaDensity m c₁)
    (hm : MemLp (copulaScoreFun f β₀ c₀ (fun u ↦ c₁ u - c₀ u)) 2 (jointMeasure f β₀ c₀))
    (β₁ lam : EuclideanSpace ℝ (Fin p)) :
    fisherInner f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem (β₁ - β₀)
      (hm.toLp (copulaScoreFun f β₀ c₀ (fun u ↦ c₁ u - c₀ u))))
      (rieszScoreRep f β₀ c₀ hf_mem lam) = ⟪lam, β₁ - β₀⟫_ℝ := by
  simpa [linearParamFunctional_apply] using fisherInner_combinedScoreLp_rieszScoreRep hA3 lam
    (β₁ - β₀) (mem_copulaNuisanceSpace_of_isCopulaTangentDensity
      (isCopulaTangentDensity_sub hc₁ hc₀) hm)

/-- Boundedness of every linear marginal functional with respect to the Fisher norm holds iff
Assumption A3 holds. -/
theorem forall_linearParamFunctional_bdd_iff_assumptionA3
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    (∀ lam : EuclideanSpace ℝ (Fin p), ∃ C ≥ (0 : ℝ),
      ∀ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
        ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ →
        |linearParamFunctional lam ν_β| ≤
          C * fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ)) ↔
      AssumptionA3 f β₀ c₀ hf_mem := by
  refine ⟨fun hbdd ↦ ?_, fun hA3 lam ↦ ⟨fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam),
      by rw [fisherNorm_apply]; exact norm_nonneg _, fun ν_β ξ_γ hξ ↦ ?_⟩⟩
  · rw [assumptionA3_iff_efficientFisherInfo_posDef]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isSymm_efficientFisherInfo f β₀ c₀ hf_mem) fun x hx ↦ ?_
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hnorm_sq : fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem v
          (nuisanceProjNeg hf_mem v)) ^ 2 =
        dotProduct (star x) ((efficientFisherInfo f β₀ c₀ hf_mem).mulVec x) := by
      rw [fisherNorm_nuisanceProjNeg_sq hf_mem v, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.toLpLin_apply, dotProduct_comm]
    refine lt_of_le_of_ne (hnorm_sq ▸ sq_nonneg _) fun hzero ↦ ?_
    obtain ⟨C, _, hC⟩ := hbdd v
    have hle := hC v (nuisanceProjNeg hf_mem v) (nuisanceProjNeg_mem hf_mem v)
    rw [sq_eq_zero_iff.mp (hnorm_sq.trans hzero.symm), mul_zero, linearParamFunctional_apply,
      real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hle
    exact hx (congrArg (fun u : EuclideanSpace ℝ (Fin p) ↦ u.ofLp)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))))
  · rw [← fisherInner_combinedScoreLp_rieszScoreRep hA3 lam ν_β hξ, fisherInner_apply,
      fisherNorm_apply, fisherNorm_apply, mul_comm]; exact abs_real_inner_le_norm _ _

/-- Supremum characterization `sup_{ν ≠ 0} (lam' ν_β)^2 / ‖ν‖^2 = lam' (E[S_β S_β'])⁻¹ lam`. -/
theorem sSup_sq_linearParamFunctional_div_fisherNorm_sq [NeZero p]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
    {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam : EuclideanSpace ℝ (Fin p)) :
    sSup {r : ℝ | ∃ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
        ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ ∧
        combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ≠ 0 ∧
        r = (linearParamFunctional lam ν_β) ^ 2 /
          (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ)) ^ 2} =
      ⟪lam, (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam⟫_ℝ := by
  let S : Set ℝ :=
    {r : ℝ | ∃ (ν_β : EuclideanSpace ℝ (Fin p)) (ξ_γ : Lp ℝ 2 (jointMeasure f β₀ c₀)),
      ξ_γ ∈ copulaNuisanceSpace f β₀ c₀ ∧ combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ ≠ 0 ∧
      r = (linearParamFunctional lam ν_β) ^ 2 /
        (fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ)) ^ 2}
  let B : ℝ := ⟪lam, (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam⟫_ℝ
  have hB_sq : B = fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 :=
    (fisherNorm_rieszScoreRep_sq hA3 lam).symm
  have hub : ∀ r ∈ S, r ≤ B := by
    rintro r ⟨ν_β, ξ_γ, hξ, hne, rfl⟩
    rw [div_le_iff₀ (by rw [fisherNorm_apply]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)), hB_sq]
    have hcs : |linearParamFunctional lam ν_β| ≤
        fisherNorm f β₀ c₀ (combinedScoreLp f β₀ c₀ hf_mem ν_β ξ_γ) *
          fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) := by
      rw [← fisherInner_combinedScoreLp_rieszScoreRep hA3 lam ν_β hξ, fisherInner_apply,
        fisherNorm_apply, fisherNorm_apply]; exact abs_real_inner_le_norm _ _
    simpa [sq_abs, mul_pow, mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hB_mem : B ∈ S := by
    by_cases hlam : lam = 0
    · subst hlam
      let ν_β : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, NeZero.pos p⟩ 1
      refine ⟨ν_β, nuisanceProjNeg hf_mem ν_β, nuisanceProjNeg_mem hf_mem ν_β, fun hz ↦ ?_,
        by simp [B]⟩
      have hpos := toEuclideanLin_pos_of_posDef (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3)
        (v := ν_β) (fun h ↦ by
          simpa [ν_β] using congrArg (fun u : EuclideanSpace ℝ (Fin p) ↦
            u.ofLp ⟨0, NeZero.pos p⟩) h)
      rw [← fisherNorm_nuisanceProjNeg_sq hf_mem ν_β, hz, fisherNorm_apply, norm_zero] at hpos
      norm_num at hpos
    · have hB_pos : 0 < B :=
        toEuclideanLin_pos_of_posDef (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).inv hlam
      let ν_star := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.toEuclideanLin lam
      have hrep : rieszScoreRep f β₀ c₀ hf_mem lam =
          combinedScoreLp f β₀ c₀ hf_mem ν_star (nuisanceProjNeg hf_mem ν_star) :=
        rieszScoreRep_eq_combinedScoreLp f β₀ c₀ hf_mem lam
      refine ⟨ν_star, nuisanceProjNeg hf_mem ν_star, nuisanceProjNeg_mem hf_mem ν_star,
        fun hz ↦ by
          rw [hB_sq, hrep, hz, fisherNorm_apply, norm_zero, zero_pow two_ne_zero] at hB_pos
          exact lt_irrefl 0 hB_pos, ?_⟩
      rw [← fisherInner_combinedScoreLp_rieszScoreRep hA3 lam ν_star
        (nuisanceProjNeg_mem hf_mem ν_star), ← hrep, fisherInner_apply,
        real_inner_self_eq_norm_sq, ← fisherNorm_apply, ← hB_sq, sq,
        mul_div_cancel_right₀ _ hB_pos.ne']
  exact le_antisymm (csSup_le ⟨B, hB_mem⟩ hub) (le_csSup ⟨B, hub⟩ hB_mem)
end RieszRepresenterAndSup

/-! ### 5. Plug-In Variance and Efficient Information Estimator -/

section PlugInEstimator
variable {m p : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (N : ℕ)
  (Y : Fin N → Fin m → ℝ) (βHat : EuclideanSpace ℝ (Fin p)) (cHat : (Fin m → ℝ) → ℝ)
  (gHat : Fin p → (Fin m → ℝ) → ℝ)

/-- Plug-in efficient score component at estimated `(βHat, cHat, gHat)`. -/
def empPlugInScore (q : Fin p) (y : Fin m → ℝ) : ℝ :=
  componentScoreFun f βHat cHat q y + copulaScoreFun f βHat cHat (gHat q) y
theorem empPlugInScore_def (q : Fin p) : empPlugInScore f βHat cHat gHat q = fun y ↦
    componentScoreFun f βHat cHat q y + copulaScoreFun f βHat cHat (gHat q) y := (rfl)
@[simp, grind =]
theorem empPlugInScore_apply (q : Fin p) (y : Fin m → ℝ) : empPlugInScore f βHat cHat gHat q y =
    componentScoreFun f βHat cHat q y + copulaScoreFun f βHat cHat (gHat q) y := (rfl)

/-- Empirical least-squares objective for estimating the `q`-th nuisance projection `g*_q`. -/
def empNuisanceVarObj (q : Fin p) (g : (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin N, (componentScoreFun f βHat cHat q (Y i) + copulaScoreFun f βHat cHat g (Y i)) ^ 2
theorem empNuisanceVarObj_def (q : Fin p) :
    empNuisanceVarObj f N Y βHat cHat q = fun g ↦ ∑ i : Fin N,
      (componentScoreFun f βHat cHat q (Y i) + copulaScoreFun f βHat cHat g (Y i)) ^ 2 := (rfl)
@[simp, grind =]
theorem empNuisanceVarObj_apply (q : Fin p) (g : (Fin m → ℝ) → ℝ) :
    empNuisanceVarObj f N Y βHat cHat q g = ∑ i : Fin N,
      (componentScoreFun f βHat cHat q (Y i) + copulaScoreFun f βHat cHat g (Y i)) ^ 2 := (rfl)

/-- Nonnegativity of `empNuisanceVarObj`. -/
theorem empNuisanceVarObj_nonneg (q : Fin p) (g : (Fin m → ℝ) → ℝ) :
    0 ≤ empNuisanceVarObj f N Y βHat cHat q g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Plug-in sample average estimator of the efficient Fisher information matrix `E[S_β S_β']`. -/
def empEfficientInfoMatrix : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun q r : Fin p ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
    empPlugInScore f βHat cHat gHat q (Y i) * empPlugInScore f βHat cHat gHat r (Y i)
theorem empEfficientInfoMatrix_def :
    empEfficientInfoMatrix f N Y βHat cHat gHat = Matrix.of fun q r : Fin p ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, empPlugInScore f βHat cHat gHat q (Y i) *
        empPlugInScore f βHat cHat gHat r (Y i) := (rfl)
@[simp, grind =]
theorem empEfficientInfoMatrix_apply (q r : Fin p) :
    empEfficientInfoMatrix f N Y βHat cHat gHat q r = (N : ℝ)⁻¹ * ∑ i : Fin N,
      empPlugInScore f βHat cHat gHat q (Y i) * empPlugInScore f βHat cHat gHat r (Y i) := (rfl)

/-- Symmetry of `empEfficientInfoMatrix`. -/
theorem isSymm_empEfficientInfoMatrix : (empEfficientInfoMatrix f N Y βHat cHat gHat).IsSymm := by
  ext q r; simp only [Matrix.transpose_apply, empEfficientInfoMatrix_apply, mul_comm]

/-- Positive semidefiniteness of `empEfficientInfoMatrix`. -/
theorem posSemidef_empEfficientInfoMatrix :
    (empEfficientInfoMatrix f N Y βHat cHat gHat).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_empEfficientInfoMatrix f N Y βHat cHat gHat) fun x ↦ ?_
  let s := empPlugInScore f βHat cHat gHat
  let t : Fin p → Fin p → Fin N → ℝ := fun q r i ↦ (N : ℝ)⁻¹ * ((x q * s q (Y i)) *
    (x r * s r (Y i)))
  have hform : dotProduct (star x) ((empEfficientInfoMatrix f N Y βHat cHat gHat).mulVec x) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (∑ q : Fin p, x q * s q (Y i)) ^ 2 := calc
    _ = ∑ q : Fin p, ∑ r : Fin p, ∑ i : Fin N, t q r i := by
        simp only [dotProduct, Matrix.mulVec, empEfficientInfoMatrix_apply, star_trivial,
          Finset.mul_sum, Finset.sum_mul, t, s]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin N, ∑ q : Fin p, ∑ r : Fin p, t q r i :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum, t]
  rw [hform]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end PlugInEstimator

end Papers.arxiv_2401_17334

end
