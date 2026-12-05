module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.LinearProcessCLT
public import Papers.arxiv_2410_10502.InterventionalStability

import Mathlib.Probability.Independence.Process.Basic

/-!
# VAR-to-SCM Equivalence: Structural Maps, Graph Inclusion, and Observational Limit

Formalizes Sections 2.1, 3.1–3.2, and 4.1 (Theorem `\label{thm:var_to_scm}`, items 1–2, plus
transient coupling helper) of `arXiv:2410.10502v1`:

1. **Hard vs. soft SCM interventions and linear forcing SCMs**:
   `CausalEquations.IsHardIntervention`, `CausalEquations.IsSoftIntervention`,
   `LinearSCM.additiveIntervention`, `ForcingIntervention.toIntervenedCausalEquations`,
   `ForcingIntervention.toIntervenedSCM`, and exact Gaussian law of a forced linear SCM.
2. **Janzing (2018) cross-sectional independence example (`03-model.tex`, §3.2)**: `janzingVAR`,
   showing cross-sectional independence `IndepFun (X t · 0) (X t · 1) P` despite causal edge
   `0 → 1`.
3. **VAR-to-SCM equivalence (`\label{thm:var_to_scm}`, `04-interventions.tex`, lines 14–44)**:
   - `VectorAR.varSCM`: induced linear SCM `X̃ = (∑ A_k) X̃ + ν + ũ`,
   - Graph inclusion `varSCM_causalGraph_le` and non-cancellation equality
     `varSCM_causalGraph_eq_of_no_cancel`,
   - Observational equilibrium and expectation correspondences `thm_var_to_scm_observational`
     and `thm_var_to_scm_expectations`,
   - Transient `L²` coupling lemma `tendsto_eLpNorm_tTransform_sub_of_eventually_var`.

## Source correspondence

- `Sections/02-preliminaries.tex`: Section 2.1 (lines 30–38).
- `Sections/03-model.tex`: Section 3.2 (lines 55, 66).
- `Sections/04-interventions.tex`: Theorem `\label{thm:var_to_scm}`
  (lines 14–44).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

lemma covMatrix_map_toEuclideanLin {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (huL2 : MemLp u 2 P)
    (hcov : TauCeti.covMatrix (P.map u) = covU) (A : Matrix ι ι ℝ) :
    TauCeti.covMatrix (P.map fun ω ↦ A.toEuclideanLin (u ω)) = A * covU * Aᵀ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hLu : MemLp (fun ω ↦ A.toEuclideanLin (u ω)) 2 P := L.comp_memLp' huL2
  have hmem_c (c : ι) : MemLp (fun ω ↦ u ω c) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' huL2
  ext a b
  rw [ProbabilityTheory.covMatrix_map_apply hLu a b]
  have hlin (i : ι) :
      (fun ω ↦ (A.toEuclideanLin (u ω)) i) = ∑ c : ι, fun ω ↦ A i c * u ω c := by
    ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin a, hlin b,
    ProbabilityTheory.covariance_sum_sum (fun c ↦ (hmem_c c).const_mul (A a c))
      (fun d ↦ (hmem_c d).const_mul (A b d))]
  simp_rw [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right,
    ← ProbabilityTheory.covMatrix_map_apply huL2, hcov]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

lemma isIIDWhiteNoise_map_toEuclideanLin {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsIIDWhiteNoise u covU P) (A : Matrix ι ι ℝ) :
    IsIIDWhiteNoise (fun t ω ↦ A.toEuclideanLin (u t ω)) (A * covU * Aᵀ) P := by
  rcases hu with ⟨hind, hident, hL2, hmean0, hcov0⟩
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ A.toEuclideanLin z) := L.continuous.measurable
  refine ⟨hind.comp (fun _ ↦ A.toEuclideanLin) (fun _ ↦ hm),
    fun t ↦ (hident t).comp hm, L.comp_memLp' hL2, ?_, ?_⟩
  · change ∫ ω, L (u 0 ω) ∂P = 0
    rw [L.integral_comp_comm (hL2.integrable one_le_two), hmean0, map_zero]
  · exact covMatrix_map_toEuclideanLin hL2 hcov0 A

/-! ### 1. Hard vs. Soft SCM Interventions and Linear Forcing SCMs -/

section SCMInterventions

/-- Hard `do`-intervention on a `CausalEquations` model at coordinate `i₀`
(`02-preliminaries.tex`, line 34). -/
def CausalEquations.IsHardIntervention {ι κ : Type*} [DecidableEq ι]
    (M M_I : CausalEquations ι κ) (i₀ : ι) (α : ℝ) : Prop :=
  M_I = M.doSingle i₀ α

/-- `M.doSingle i₀ α` is a hard intervention on `M`. -/
lemma CausalEquations.doSingle_isHardIntervention {ι κ : Type*} [DecidableEq ι]
    (M : CausalEquations ι κ) (i₀ : ι) (α : ℝ) :
    M.IsHardIntervention (M.doSingle i₀ α) i₀ α := rfl

/-- Soft intervention (`02-preliminaries.tex`, lines 30–38): at least one mechanism changes,
endogenous and exogenous parent sets satisfy `M_I.PA^(i) ⊆ M.PA^(i)` and `M_I.E^(i) ⊆ M.E^(i)`,
and every modified mechanism retains at least one original endogenous or exogenous input. -/
def CausalEquations.IsSoftIntervention {ι κ : Type*} (M M_I : CausalEquations ι κ) : Prop :=
  (∃ i : ι, M_I.mech i ≠ M.mech i) ∧
    (∀ i j : ι, M_I.IsMinimalParent j i → M.IsMinimalParent j i) ∧
    (∀ (i : ι) (k : κ), M_I.IsMinimalExogParent k i → M.IsMinimalExogParent k i) ∧
    (∀ i : ι, M_I.mech i ≠ M.mech i →
      (∃ j : ι, M_I.IsMinimalParent j i ∧ M.IsMinimalParent j i) ∨
        (∃ k : κ, M_I.IsMinimalExogParent k i ∧ M.IsMinimalExogParent k i))

/-- A hard `do`-intervention `M_I = M.doSingle i₀ α` is never a soft intervention. -/
theorem CausalEquations.not_isSoftIntervention_of_isHardIntervention {ι κ : Type*} [DecidableEq ι]
    {M M_I : CausalEquations ι κ} {i₀ : ι} {α : ℝ} (h : M.IsHardIntervention M_I i₀ α) :
    ¬ M.IsSoftIntervention M_I := by
  subst h
  rintro ⟨⟨i, hi⟩, -, -, hret⟩
  have hi0 : i = i₀ := by
    by_contra hne
    exact hi (funext fun x ↦ funext fun e ↦ M.doSingle_mech_of_ne hne α x e)
  subst hi0
  rcases hret i hi with ⟨j, hj, -⟩ | ⟨k, hk, -⟩
  · exact M.not_doSingle_causalGraph_adj i α j hj
  · exact M.not_doSingle_isMinimalExogParent i α k hk

/-- Additive shift intervention on a `LinearSCM` (`B-svar-properties.tex`, lines 133–141). -/
def LinearSCM.additiveIntervention {ι : Type*} (M : LinearSCM ι) (F : EuclideanSpace ℝ ι) :
    LinearSCM ι where
  coef := M.coef
  shift := M.shift + F

/-- Every nontrivial (`F ≠ 0`) additive intervention on a `LinearSCM` is a soft intervention. -/
theorem LinearSCM.additiveIntervention_isSoftIntervention {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : LinearSCM ι) {F : EuclideanSpace ℝ ι} (hF : F ≠ 0) :
    M.toCausalEquations.IsSoftIntervention (M.additiveIntervention F).toCausalEquations := by
  have hi : ∃ i : ι, F i ≠ 0 := by
    by_contra h; apply hF; ext i; exact not_ne_iff.1 (not_exists.1 h i)
  rcases hi with ⟨i₀, hi₀⟩
  refine ⟨⟨i₀, fun heq ↦ ?_⟩, fun i j hij ↦ ?_, fun i k hik ↦ ?_, fun i _ ↦ ?_⟩
  · have hval := congrArg (fun f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ ↦ f 0 0) heq
    simp only [LinearSCM.toCausalEquations_mech, LinearSCM.additiveIntervention, map_zero,
      PiLp.add_apply, PiLp.zero_apply] at hval
    exact hi₀ (by linarith)
  · rw [← CausalEquations.causalGraph_adj, LinearSCM.causalGraph_adj_iff] at hij ⊢
    exact hij
  · rw [LinearSCM.isMinimalExogParent_iff] at hik ⊢
    exact hik
  · exact Or.inr ⟨i, (LinearSCM.isMinimalExogParent_iff _ i i).2 rfl,
      (LinearSCM.isMinimalExogParent_iff _ i i).2 rfl⟩

@[simp] lemma LinearSCM.additiveIntervention_coef {ι : Type*} (M : LinearSCM ι)
    (F : EuclideanSpace ℝ ι) : (M.additiveIntervention F).coef = M.coef := rfl

@[simp] lemma LinearSCM.additiveIntervention_shift {ι : Type*} (M : LinearSCM ι)
    (F : EuclideanSpace ℝ ι) : (M.additiveIntervention F).shift = M.shift + F := rfl

/-- Raw causal equations induced by applying a forcing intervention `I` directly to a `LinearSCM`
(`B-svar-properties.tex`, line 160). -/
def ForcingIntervention.toIntervenedCausalEquations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) : CausalEquations ι ι where
  mech i x u := (M.coef.toEuclideanLin x + M.shift + u + I.force ⊙ (I.target - x)) i

lemma ForcingIntervention.toIntervenedCausalEquations_mech {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) (i : ι) (x u : EuclideanSpace ℝ ι) :
    (I.toIntervenedCausalEquations M).mech i x u =
      (M.coef.toEuclideanLin x + M.shift + u + I.force ⊙ (I.target - x)) i := rfl

/-- Equivalent rescaled `LinearSCM` associated with a forcing intervention on `M`. -/
def ForcingIntervention.toIntervenedSCM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) : LinearSCM ι where
  coef := I.diagScale⁻¹ * M.coef
  shift := I.diagScale⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target)

lemma ForcingIntervention.toIntervenedSCM_coef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) :
    (I.toIntervenedSCM M).coef = I.diagScale⁻¹ * M.coef := rfl

lemma ForcingIntervention.toIntervenedSCM_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) :
    (I.toIntervenedSCM M).shift =
      I.diagScale⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target) := rfl

lemma ForcingIntervention.diagScale_eq_one_add_diagonal {ι : Type*} [DecidableEq ι]
    (I : ForcingIntervention ι) :
    I.diagScale = 1 + Matrix.diagonal I.force.ofLp := by
  ext i j
  by_cases h : i = j <;> simp [ForcingIntervention.diagScale_apply, h]

lemma ForcingIntervention.diagScale_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (x : EuclideanSpace ℝ ι) :
    I.diagScale.toEuclideanLin x = x + I.force ⊙ x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ForcingIntervention.diagScale_apply,
    ite_mul, zero_mul, PiLp.add_apply, hadamard_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [add_mul]

lemma ForcingIntervention.one_sub_toIntervenedSCM_coef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) :
    1 - (I.toIntervenedSCM M).coef =
      I.diagScale⁻¹ * (1 - M.coef + Matrix.diagonal I.force.ofLp) := by
  have hinv : I.diagScale⁻¹ * I.diagScale = 1 :=
    Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  calc 1 - I.diagScale⁻¹ * M.coef
      = I.diagScale⁻¹ * I.diagScale - I.diagScale⁻¹ * M.coef := by rw [hinv]
    _ = I.diagScale⁻¹ * (I.diagScale - M.coef) := (Matrix.mul_sub _ _ _).symm
    _ = I.diagScale⁻¹ * (1 - M.coef + Matrix.diagonal I.force.ofLp) := by
        congr 1; rw [I.diagScale_eq_one_add_diagonal]; abel

lemma ForcingIntervention.toIntervenedCausalEquations_isSolution_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : ForcingIntervention ι) (M : LinearSCM ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X u : Ω → EuclideanSpace ℝ ι} :
    (I.toIntervenedCausalEquations M).IsSolution P X u ↔
      (I.toIntervenedSCM M).toCausalEquations.IsSolution P X
        fun ω ↦ I.diagScale⁻¹.toEuclideanLin (u ω) := by
  have hL : I.diagScale⁻¹ * I.diagScale = 1 :=
    Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  have hR : I.diagScale * I.diagScale⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ I.isUnit_det_diagScale
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  change X ω = M.coef.toEuclideanLin (X ω) + M.shift + u ω + I.force ⊙ (I.target - X ω) ↔
    X ω = (I.diagScale⁻¹ * M.coef).toEuclideanLin (X ω) +
      I.diagScale⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target) +
      I.diagScale⁻¹.toEuclideanLin (u ω)
  constructor
  · intro h
    have hD : I.diagScale.toEuclideanLin (X ω) =
        M.coef.toEuclideanLin (X ω) + (M.shift + I.force ⊙ I.target) + u ω := by
      rw [I.diagScale_toEuclideanLin]; nth_rw 1 [h]; rw [hadamard_sub_right]; abel
    calc X ω = (1 : Matrix ι ι ℝ).toEuclideanLin (X ω) := (toEuclideanLin_one_apply _).symm
      _ = (I.diagScale⁻¹ * I.diagScale).toEuclideanLin (X ω) := by rw [hL]
      _ = I.diagScale⁻¹.toEuclideanLin (I.diagScale.toEuclideanLin (X ω)) :=
          toEuclideanLin_mul_apply _ _ _
      _ = (I.diagScale⁻¹ * M.coef).toEuclideanLin (X ω) +
            I.diagScale⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target) +
            I.diagScale⁻¹.toEuclideanLin (u ω) := by
          rw [hD, map_add, map_add, toEuclideanLin_mul_apply]
  · intro h
    have hD : I.diagScale.toEuclideanLin (X ω) =
        M.coef.toEuclideanLin (X ω) + (M.shift + I.force ⊙ I.target) + u ω := by
      have hm := congrArg I.diagScale.toEuclideanLin h
      simp only [map_add, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hR,
        Matrix.one_mul, toEuclideanLin_one_apply] at hm
      exact hm
    rw [I.diagScale_toEuclideanLin] at hD
    rw [hadamard_sub_right]
    calc X ω = (X ω + I.force ⊙ X ω) - I.force ⊙ X ω := by abel
      _ = M.coef.toEuclideanLin (X ω) + (M.shift + I.force ⊙ I.target) + u ω -
            I.force ⊙ X ω := by rw [hD]
      _ = M.coef.toEuclideanLin (X ω) + M.shift + u ω +
            (I.force ⊙ I.target - I.force ⊙ X ω) := by abel

lemma mul_diagScale_inv_eq_inv_of_det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) {K : Matrix ι ι ℝ} (hK : IsUnit K.det) :
    IsUnit (I.diagScale⁻¹ * K).det ∧ (I.diagScale⁻¹ * K)⁻¹ * I.diagScale⁻¹ = K⁻¹ := by
  have hD : IsUnit I.diagScale.det := I.isUnit_det_diagScale
  have hDinv : IsUnit (I.diagScale⁻¹).det := Matrix.isUnit_nonsing_inv_det I.diagScale hD
  have hdet : IsUnit (I.diagScale⁻¹ * K).det := by rw [Matrix.det_mul]; exact hDinv.mul hK
  refine ⟨hdet, ?_⟩
  have hinv_eq : (I.diagScale⁻¹ * K)⁻¹ = K⁻¹ * I.diagScale :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_assoc I.diagScale⁻¹ K (K⁻¹ * I.diagScale),
        ← Matrix.mul_assoc K K⁻¹ I.diagScale, Matrix.mul_nonsing_inv K hK, Matrix.one_mul,
        Matrix.nonsing_inv_mul I.diagScale hD])
  rw [hinv_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv I.diagScale hD, Matrix.mul_one]

/-- Exact closed-form Gaussian solution of a forcing-intervened `LinearSCM`. -/
theorem ForcingIntervention.hasLaw_gaussian_toIntervenedCausalEquations {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : ForcingIntervention ι) (M : LinearSCM ι)
    (hK : IsUnit (1 - M.coef + Matrix.diagonal I.force.ofLp).det)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X u : Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hcov : covU.PosSemidef)
    (hu : HasLaw u (multivariateGaussian 0 covU) P)
    (hsol : (I.toIntervenedCausalEquations M).IsSolution P X u) :
    HasLaw X
      (multivariateGaussian
        ((1 - M.coef + Matrix.diagonal I.force.ofLp)⁻¹.toEuclideanLin
          (M.shift + I.force ⊙ I.target))
        ((1 - M.coef + Matrix.diagonal I.force.ofLp)⁻¹ * covU *
          ((1 - M.coef + Matrix.diagonal I.force.ofLp)⁻¹)ᵀ)) P := by
  let K := 1 - M.coef + Matrix.diagonal I.force.ofLp
  obtain ⟨hdet_sub, hinv_cancel⟩ := mul_diagScale_inv_eq_inv_of_det_isUnit I hK
  have hdet_scm : IsUnit (1 - (I.toIntervenedSCM M).coef).det := by
    rw [I.one_sub_toIntervenedSCM_coef]; exact hdet_sub
  have hm_inv : Measurable fun z : EuclideanSpace ℝ ι ↦ I.diagScale⁻¹.toEuclideanLin z :=
    I.diagScale⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hu_map : HasLaw (fun ω ↦ I.diagScale⁻¹.toEuclideanLin (u ω))
      (multivariateGaussian 0 (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ)) P := by
    refine ⟨hm_inv.comp_aemeasurable hu.aemeasurable, ?_⟩
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ ι) covU).map
        (fun x ↦ I.diagScale⁻¹.toEuclideanLin x) =
        multivariateGaussian 0 (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) := by
      simpa using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hcov I.diagScale⁻¹ 0
    have hcomp : P.map (fun ω ↦ I.diagScale⁻¹.toEuclideanLin (u ω)) =
        P.map ((fun z : EuclideanSpace ℝ ι ↦ I.diagScale⁻¹.toEuclideanLin z) ∘ u) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm_inv.aemeasurable hu.aemeasurable,
      hu.map_eq, hmap]
  have hcov_scaled : (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov.mul_mul_conjTranspose_same I.diagScale⁻¹
  have hsol_scm := (I.toIntervenedCausalEquations_isSolution_iff M).1 hsol
  have hlaw := (I.toIntervenedSCM M).hasLaw_gaussian_solution hdet_scm hcov_scaled hu_map hsol_scm
  have h1 : 1 - (I.toIntervenedSCM M).coef = I.diagScale⁻¹ * K :=
    I.one_sub_toIntervenedSCM_coef M
  have hsh : (I.toIntervenedSCM M).shift =
      I.diagScale⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target) := rfl
  have hmean : (1 - (I.toIntervenedSCM M).coef)⁻¹.toEuclideanLin (I.toIntervenedSCM M).shift =
      K⁻¹.toEuclideanLin (M.shift + I.force ⊙ I.target) := by
    rw [h1, hsh, ← toEuclideanLin_mul_apply, hinv_cancel]
  have hmat : (1 - (I.toIntervenedSCM M).coef)⁻¹ * (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) *
      ((1 - (I.toIntervenedSCM M).coef)⁻¹)ᵀ = K⁻¹ * covU * (K⁻¹)ᵀ := by
    rw [h1]
    calc (I.diagScale⁻¹ * K)⁻¹ * (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) *
          ((I.diagScale⁻¹ * K)⁻¹)ᵀ
        = ((I.diagScale⁻¹ * K)⁻¹ * I.diagScale⁻¹) * covU *
            (((I.diagScale⁻¹ * K)⁻¹ * I.diagScale⁻¹)ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K⁻¹ * covU * (K⁻¹)ᵀ := by rw [hinv_cancel]
  rwa [hmean, hmat] at hlaw

/-- Applying a forcing intervention to a `LinearSCM` (`I.toIntervenedSCM M`) preserves the exact
causal graph of `M` (`02-preliminaries.tex`, line 32). -/
theorem ForcingIntervention.toIntervenedSCM_causalGraph_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) (M : LinearSCM ι) :
    (I.toIntervenedSCM M).toCausalEquations.causalGraph = M.toCausalEquations.causalGraph := by
  ext i j
  simp only [LinearSCM.causalGraph_adj_iff, ForcingIntervention.toIntervenedSCM,
    I.diagScale_inv_eq, Matrix.diagonal_mul]
  exact mul_ne_zero_iff_left (inv_ne_zero (by linarith [I.force_nonneg j]))

/-- Any nontrivial forcing intervention (`I.toIntervenedSCM M ≠ M`) on a `LinearSCM` is a soft
intervention (`02-preliminaries.tex`, lines 30–38). -/
theorem ForcingIntervention.toIntervenedSCM_isSoftIntervention {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : ForcingIntervention ι) (M : LinearSCM ι)
    (hchg : I.toIntervenedSCM M ≠ M) :
    M.toCausalEquations.IsSoftIntervention (I.toIntervenedSCM M).toCausalEquations := by
  have hi : ∃ i : ι, (I.toIntervenedSCM M).toCausalEquations.mech i ≠
      M.toCausalEquations.mech i := by
    by_contra h; apply hchg
    have hmech : ∀ i, (I.toIntervenedSCM M).toCausalEquations.mech i = M.toCausalEquations.mech i :=
      fun i ↦ not_ne_iff.mp (not_exists.mp h i)
    ext i j
    · have h0 := congrArg (fun f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ ↦ f 0 0) (hmech i)
      have hj := congrArg
        (fun f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ ↦
          f (WithLp.toLp 2 (Pi.single j (1 : ℝ))) 0) (hmech i)
      simp only [LinearSCM.toCausalEquations_mech, PiLp.add_apply, PiLp.zero_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero,
        Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, zero_add, add_zero] at h0 hj
      linarith
    · have h0 := congrArg (fun f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ ↦ f 0 0) (hmech i)
      simpa [LinearSCM.toCausalEquations_mech] using h0
  refine ⟨hi, fun i j hij ↦ ?_, fun i k hik ↦ ?_, fun i _ ↦ ?_⟩
  · rw [← CausalEquations.causalGraph_adj, I.toIntervenedSCM_causalGraph_eq M] at hij
    exact hij
  · rw [LinearSCM.isMinimalExogParent_iff] at hik ⊢; exact hik
  · exact Or.inr ⟨i, (LinearSCM.isMinimalExogParent_iff _ i i).2 rfl,
      (LinearSCM.isMinimalExogParent_iff _ i i).2 rfl⟩

end SCMInterventions

/-! ### 2. Janzing (2018) Cross-Sectional Independence Example -/

section JanzingExample

/-- Bivariate `VAR(1)` from Section 3.2 (`03-model.tex`, line 55): `X_t = u_t^{(1)}`,
`Y_t = 0.5 X_{t-1} + u_t^{(2)}`. -/
def janzingVAR : VectorAR (Fin 2) 1 where
  intercept := 0
  lag _ := !![0, 0; (1 / 2 : ℝ), 0]

@[simp] lemma janzingVAR_lag (k : Fin 1) :
    janzingVAR.lag k = !![0, 0; (1 / 2 : ℝ), 0] := rfl

/-- `janzingVAR` is strictly lower triangular and hence stable. -/
theorem janzingVAR_isStable : janzingVAR.IsStable := by
  refine janzingVAR.isStable_of_strictLowerTriangular fun k i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all

/-- In `janzingVAR.causalGraph`, `0` causes `1` and `1` does not cause `0`. -/
theorem janzingVAR_causalGraph_adj :
    janzingVAR.causalGraph.Adj 0 1 ∧ ¬ janzingVAR.causalGraph.Adj 1 0 := by
  constructor
  · exact ⟨0, by norm_num [janzingVAR]⟩
  · rintro ⟨k, hk⟩; fin_cases k; simp [janzingVAR] at hk

/-- Despite `0 → 1`, cross-sectional coordinates `(X t · 0)` and `(X t · 1)` are independent at
every fixed time `t` whenever the innovation coordinates `(t, i) ↦ u t · i` are mutually
independent (`03-model.tex`, line 55). -/
theorem janzingVAR_crossSectional_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X u : ℤ → Ω → EuclideanSpace ℝ (Fin 2)}
    {covU : Matrix (Fin 2) (Fin 2) ℝ} (hu : IsVecWhiteNoise u covU P)
    (hu_ind : iIndepFun (fun p : ℤ × Fin 2 ↦ fun ω ↦ u p.1 ω p.2) P)
    (hX : janzingVAR.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C) (t : ℤ) :
    IndepFun (fun ω ↦ X t ω 0) (fun ω ↦ X t ω 1) P := by
  have hirf0 : janzingVAR.irf 0 = 1 := VectorAR.irf_zero _
  have hirf1 : janzingVAR.irf 1 = !![0, 0; (1 / 2 : ℝ), 0] := by
    rw [VectorAR.irf_succ]; simp [janzingVAR]
  have hirf_ge2 (l : ℕ) (hl : 2 ≤ l) : janzingVAR.irf l = 0 :=
    janzingVAR.irf_eq_zero_of_strictLowerTriangular
      (fun k i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (by simpa using by omega)
  have hae := janzingVAR_isStable.eq_woldSeries_of_isSolution hX hX_bound hu.exists_eLpNorm_le t
  have hae_sum := janzingVAR_isStable.ae_summable_woldSeries hu.exists_eLpNorm_le t
  have hae_coords :
      (fun ω ↦ X t ω 0) =ᵐ[P] (fun ω ↦ u t ω 0) ∧
      (fun ω ↦ X t ω 1) =ᵐ[P] (fun ω ↦ (1 / 2 : ℝ) * u (t - 1) ω 0 + u t ω 1) := by
    have hboth : ∀ᵐ ω ∂P,
        X t ω 0 = u t ω 0 ∧ X t ω 1 = (1 / 2 : ℝ) * u (t - 1) ω 0 + u t ω 1 := by
      filter_upwards [hae, hae_sum] with ω hω hsum
      have hts : (∑' l : ℕ, (janzingVAR.irf l).toEuclideanLin (u (t - (l : ℤ)) ω)) =
          (janzingVAR.irf 0).toEuclideanLin (u t ω) +
          (janzingVAR.irf 1).toEuclideanLin (u (t - 1) ω) := by
        rw [tsum_eq_sum (s := Finset.range 2) fun l hl ↦ by
          have hl2 : 2 ≤ l := by simp only [Finset.mem_range, not_lt] at hl; exact hl
          simp [hirf_ge2 l hl2]]
        simp [Finset.sum_range_succ]
      rw [hω, VectorAR.woldSeries_def, hts, hirf0, toEuclideanLin_one_apply, hirf1]
      constructor
      · simp [janzingVAR, VectorAR.woldMean_def, Matrix.toLpLin_apply, dotProduct]
      · simp [janzingVAR, VectorAR.woldMean_def, Matrix.toLpLin_apply, dotProduct]
        ring
    exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩
  let I : Set (ℤ × Fin 2) := {(t, 0)}
  let J : Set (ℤ × Fin 2) := {(t - 1, 0), (t, 1)}
  have hIJ : Disjoint I J := by
    rw [Set.disjoint_left]; rintro p hp hq
    simp only [I, Set.mem_singleton_iff] at hp
    simp only [J, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hp with rfl; rcases hq with h | h
    · have : t = t - 1 := congrArg Prod.fst h; omega
    · have : (0 : Fin 2) = 1 := congrArg Prod.snd h; contradiction
  have hm : ∀ p : ℤ × Fin 2, AEMeasurable (fun ω ↦ u p.1 ω p.2) P := fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) p.2).comp_memLp' (hu.1 p.1)).aestronglyMeasurable.aemeasurable
  have hind_set := hu_ind.indepFun_set₀ hIJ hm
  let φ : (I → ℝ) → ℝ := fun f ↦ f ⟨(t, 0), Set.mem_singleton _⟩
  let ψ : (J → ℝ) → ℝ := fun f ↦
    (1 / 2 : ℝ) * f ⟨(t - 1, 0), Set.mem_insert _ _⟩ +
      f ⟨(t, 1), Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ :=
    ((measurable_pi_apply _).const_mul _).add (measurable_pi_apply _)
  exact (hind_set.comp hφ hψ).congr hae_coords.1.symm hae_coords.2.symm

end JanzingExample

/-! ### 3. Theorem 1 (`thm:var_to_scm`): Core Map, Graph Inclusion, and Observational Limit -/

section TheoremOneCore

/-- Linear SCM induced by a `VAR(p)` model (`eq:var_to_scm`): `X̃ = (∑ A_k) X̃ + ν + ũ`. -/
def VectorAR.varSCM {ι : Type*} {p : ℕ} (V : VectorAR ι p) : LinearSCM ι where
  coef := V.lagSum
  shift := V.intercept

@[simp] lemma VectorAR.varSCM_coef {ι : Type*} {p : ℕ} (V : VectorAR ι p) :
    V.varSCM.coef = V.lagSum := rfl

@[simp] lemma VectorAR.varSCM_shift {ι : Type*} {p : ℕ} (V : VectorAR ι p) :
    V.varSCM.shift = V.intercept := rfl

lemma VectorAR.one_sub_varSCM_coef {ι : Type*} [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) : 1 - V.varSCM.coef = V.lagOne := rfl

/-- `thm:var_to_scm` item 1 (sharp inclusion `G_M ≤ G_D`): every edge in `(varSCM V)` is present
in `V.causalGraph`. -/
theorem varSCM_causalGraph_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p)
    {i j : ι} (h : V.varSCM.toCausalEquations.causalGraph.Adj i j) : V.causalGraph.Adj i j := by
  rw [LinearSCM.causalGraph_adj_iff, VectorAR.varSCM_coef, VectorAR.lagSum_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, hk⟩

/-- `thm:var_to_scm` item 1 (exact equality under non-cancellation across lags). -/
theorem varSCM_causalGraph_eq_of_no_cancel {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) (hno : ∀ i j : ι, (∃ k : Fin p, V.lag k j i ≠ 0) → V.lagSum j i ≠ 0) :
    V.varSCM.toCausalEquations.causalGraph = V.causalGraph := by
  ext i j
  rw [LinearSCM.causalGraph_adj_iff, VectorAR.causalGraph_adj, VectorAR.varSCM_coef]
  exact ⟨fun h ↦ varSCM_causalGraph_le V (by rwa [LinearSCM.causalGraph_adj_iff]), hno i j⟩

/-- `thm:var_to_scm` item 2 (observational equilibration): for any stable `VAR(p)` driven by i.i.d.
centered `L²` noise `u` with covariance `covU`, `tTransform V.woldMean X t` converges in
distribution to any solution `Xtilde` of `V.varSCM` driven by `utilde ~ N(0, covU)`. -/
theorem thm_var_to_scm_observational {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : VectorAR ι p} (hV : V.IsStable) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ t : ℤ, AEMeasurable (X t) P)
    {Xtilde utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    HasLaw Xtilde (multivariateGaussian V.woldMean (V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ)) P' ∧
      TendstoInDistribution (tTransform V.woldMean X) atTop Xtilde (fun _ ↦ P) P' := by
  have hcov : covU.PosSemidef := hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  have hlaw : HasLaw Xtilde
      (multivariateGaussian V.woldMean (V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ)) P' := by
    simpa [VectorAR.woldMean_def, VectorAR.lagOne_def, VectorAR.lagSum_def] using
      V.varSCM.hasLaw_gaussian_solution hV.isUnit_det_lagOne hcov hutilde hSCM
  exact ⟨hlaw, hV.tendstoInDistribution_tTransform hu hX hX_bound hX_meas hlaw⟩

/-- Expectation equivalence accompanying `thm_var_to_scm_observational` (`03-model.tex`,
line 66): `E[X̃] = E[Z_t] = E[X_t] = V.woldMean` for all `t`. -/
theorem thm_var_to_scm_expectations {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : VectorAR ι p} (hV : V.IsStable) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    {Xtilde utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    Integrable Xtilde P' ∧ ∫ ω, Xtilde ω ∂P' = V.woldMean ∧
      (∀ t : ℤ, Integrable (X t) P ∧ ∫ ω, X t ω ∂P = V.woldMean) ∧
      ∀ t : ℕ, ∫ ω, tTransform V.woldMean X t ω ∂P = V.woldMean := by
  obtain ⟨hXt_int, hXt_eq⟩ :=
    V.varSCM.integral_eq_of_hasLaw_gaussian hV.isUnit_det_lagOne hutilde hSCM
  have hXt_mean : ∫ ω, Xtilde ω ∂P' = V.woldMean := by
    simpa [VectorAR.woldMean_def, VectorAR.lagOne_def, VectorAR.lagSum_def] using hXt_eq
  have hu_wn := hu.isVecWhiteNoise
  have hX_prop (t : ℤ) : Integrable (X t) P ∧ ∫ ω, X t ω ∂P = V.woldMean := by
    have hae := hV.eq_woldSeries_of_isSolution hX hX_bound hu_wn.exists_eLpNorm_le t
    have hL1 := (hV.memLp_woldSeries hu_wn.exists_eLpNorm_le t).integrable one_le_two
    refine ⟨hL1.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    exact hV.integral_woldSeries_eq_woldMean hu_wn t
  refine ⟨hXt_int, hXt_mean, hX_prop, fun t ↦ ?_⟩
  exact integral_tTransform_eq V.woldMean X t
    (fun i _ ↦ (hX_prop i).1) (fun i _ ↦ (hX_prop i).2)

/-- Key transient `L²` coupling theorem: if two `L²`-bounded processes `X` and `Y` satisfy the
same stable `VAR(p)` equation for all `t ≥ t_I`, then `‖T(X)_t - T(Y)_t‖₂ → 0` as `t → ∞`. -/
theorem tendsto_eLpNorm_tTransform_sub_of_eventually_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ : EuclideanSpace ℝ ι)
    {X Y u : ℤ → Ω → EuclideanSpace ℝ ι} (t_I : ℤ)
    (hX_sol : ∀ t : ℤ, t_I ≤ t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hY_sol : ∀ t : ℤ, t_I ≤ t → ∀ᵐ ω ∂P,
      Y t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (Y (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hX_bound : ∃ CX : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal CX)
    (hY_bound : ∃ CY : ℝ, ∀ t : ℤ, eLpNorm (Y t) 2 P ≤ ENNReal.ofReal CY) :
    Tendsto (fun t : ℕ ↦ eLpNorm (fun ω ↦ tTransform μ X t ω - tTransform μ Y t ω) 2 P)
      atTop (𝓝 0) := by
  obtain ⟨CX, hCX⟩ := hX_bound
  obtain ⟨CY, hCY⟩ := hY_bound
  let CD : ℝ := max CX 0 + max CY 0
  have hCD0 : 0 ≤ CD := by dsimp [CD]; positivity
  let D : ℤ → Ω → EuclideanSpace ℝ ι := fun s ω ↦ X s ω - Y s ω
  have hD_bd (s : ℤ) : eLpNorm (D s) 2 P ≤ ENNReal.ofReal CD := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [ENNReal.ofReal_add (le_max_right CX 0) (le_max_right CY 0)]
    exact add_le_add ((hCX s).trans (ENNReal.ofReal_le_ofReal (le_max_left CX 0)))
      ((hCY s).trans (ENNReal.ofReal_le_ofReal (le_max_left CY 0)))
  let V₀ : VectorAR ι p := ⟨0, V.lag⟩
  have hV₀ : V₀.IsStable := (VectorAR.isStable_congr_lag rfl).mpr hV
  let u₀ : ℤ → Ω → EuclideanSpace ℝ ι := fun s ω ↦
    if t_I ≤ s then 0
    else D s ω - ∑ k : Fin p, (V.lag k).toEuclideanLin (D (s - ((k : ℕ) + 1 : ℤ)) ω)
  have hD_sol : V₀.IsSolution P D u₀ := fun s ↦ by
    by_cases hs : t_I ≤ s
    · filter_upwards [hX_sol s hs, hY_sol s hs] with ω hx hy
      simp only [V₀, u₀, hs, ↓reduceIte, zero_add, add_zero, D]
      rw [hx, hy]
      simp only [map_sub, Finset.sum_sub_distrib]
      abel
    · refine Eventually.of_forall fun ω ↦ ?_
      simp only [V₀, u₀, hs, ↓reduceIte, zero_add, D]; abel
  obtain ⟨K, ρ, hK0, hρ0, hρ1, hbd⟩ := hV₀.exists_irf_toEuclideanLin_opNorm_bound
  let L_lag : ℝ := ∑ k : Fin p, ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖
  have hD_post (m : ℕ) :
      eLpNorm (D (t_I + m)) 2 P ≤ ENNReal.ofReal ((p : ℝ) * K * L_lag * CD * ρ ^ (m + 1 - p)) := by
    let term : ℕ → Fin p → Ω → EuclideanSpace ℝ ι := fun l k ω ↦ if m + 1 ≤ l + (k : ℕ) + 1 then
      (V₀.irf l * V₀.lag k).toEuclideanLin (D ((t_I + m) - (l + (k : ℕ) + 1 : ℤ)) ω) else 0
    have hrem_ae : D (t_I + m) =ᵐ[P] ∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, term l k := by
      filter_upwards [hD_sol.eval_sub_woldTrunc (Nat.succ_pos m) (t_I + m)] with ω hω
      have hw0 : V₀.woldTrunc u₀ (m + 1) (t_I + m) ω = 0 := by
        simp only [VectorAR.woldTrunc_def, V₀, map_zero, Finset.sum_const_zero, zero_add]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlt : t_I ≤ (t_I + m) - (l : ℤ) := by
          have := Finset.mem_range.1 hl; omega
        simp [u₀, hlt]
      rw [hw0, sub_zero] at hω
      simpa only [Finset.sum_apply, Nat.succ_eq_add_one, term] using hω
    have hterm_le (l : ℕ) (k : Fin p) : eLpNorm (term l k) 2 P ≤
        ENNReal.ofReal (if m + 1 ≤ l + p then
          K * ρ ^ (m + 1 - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CD else 0) := by
      by_cases hcond : m + 1 ≤ l + (k : ℕ) + 1
      · have hcondp : m + 1 ≤ l + p := by omega
        have hnp : m + 1 - p ≤ l := by omega
        simp only [term, hcond, ↓reduceIte, hcondp]
        have hmeas : AEStronglyMeasurable (D ((t_I + m) - (l + (k : ℕ) + 1 : ℤ))) P :=
          aestronglyMeasurable_of_eLpNorm_ne_top ((hD_bd _).trans_lt ENNReal.ofReal_lt_top).ne
        have hcomp : (fun ω ↦ (V₀.irf l * V₀.lag k).toEuclideanLin
              (D ((t_I + m) - (l + (k : ℕ) + 1 : ℤ)) ω)) = fun ω ↦
            ((V₀.irf l).toEuclideanLin.toContinuousLinearMap.comp
              (V.lag k).toEuclideanLin.toContinuousLinearMap)
              (D ((t_I + m) - (l + (k : ℕ) + 1 : ℤ)) ω) :=
          funext fun ω ↦ toEuclideanLin_mul_apply _ _ _
        rw [hcomp]
        have hop := ContinuousLinearMap.opNorm_comp_le
          (V₀.irf l).toEuclideanLin.toContinuousLinearMap
          (V.lag k).toEuclideanLin.toContinuousLinearMap
        have h1 := (eLpNorm_clm_le _ _ hmeas).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (hop.trans (mul_le_mul_of_nonneg_right (hbd l) (norm_nonneg _)))) (hD_bd _))
        refine h1.trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : ρ ^ l ≤ ρ ^ (m + 1 - p) := pow_le_pow_of_le_one hρ0 hρ1.le hnp
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0) (norm_nonneg _)) hCD0
      · have hzero : term l k = 0 := funext fun ω ↦ by
          dsimp only [term]; rw [ite_eq_right hcond]; rfl
        rw [hzero, eLpNorm_zero]
        exact bot_le
    rw [eLpNorm_congr_ae hrem_ae]
    calc eLpNorm (∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, term l k) 2 P
        ≤ ∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, eLpNorm (term l k) 2 P :=
          (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun _ _ ↦ eLpNorm_sum_le one_le_two)
      _ ≤ ∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, ENNReal.ofReal (if m + 1 ≤ l + p then
            K * ρ ^ (m + 1 - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CD
            else 0) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_le l k
      _ = ENNReal.ofReal (∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, if m + 1 ≤ l + p then
            K * ρ ^ (m + 1 - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CD
            else 0) := by
          rw [Finset.sum_congr rfl fun l _ ↦
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity).symm,
            ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦
              Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity]
      _ ≤ ENNReal.ofReal ((p : ℝ) * K * L_lag * CD * ρ ^ (m + 1 - p)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsub : {l ∈ Finset.range (m + 1) | m + 1 ≤ l + p} ⊆
              Finset.Ico (m + 1 - p) (m + 1) := fun l hl ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
          have hcard : ({l ∈ Finset.range (m + 1) | m + 1 ≤ l + p}).card ≤ p :=
            (Finset.card_le_card hsub).trans (by simp; omega)
          calc (∑ l ∈ Finset.range (m + 1), ∑ k : Fin p, if m + 1 ≤ l + p then
                  K * ρ ^ (m + 1 - p) * ‖(V.lag k).toEuclideanLin.toContinuousLinearMap‖ * CD
                  else 0)
              = ∑ _l ∈ {l ∈ Finset.range (m + 1) | m + 1 ≤ l + p},
                  (K * ρ ^ (m + 1 - p) * L_lag * CD) := by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
                  split_ifs <;> simp [L_lag, Finset.mul_sum, Finset.sum_mul]
            _ ≤ (p : ℝ) * (K * ρ ^ (m + 1 - p) * L_lag * CD) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            _ = (p : ℝ) * K * L_lag * CD * ρ ^ (m + 1 - p) := by ring
  let g : ℕ → ℝ := fun m ↦ (p : ℝ) * K * L_lag * CD * ρ ^ (m + 1 - p)
  have hg_nn (m : ℕ) : 0 ≤ g m := by dsimp [g]; positivity
  have hg_sum : Summable g := by
    have hshift : Summable fun m : ℕ ↦ ((p : ℝ) * K * L_lag * CD * ρ) * ρ ^ m :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
    rw [← summable_nat_add_iff p]
    refine hshift.congr fun m ↦ ?_
    dsimp [g]; rw [show m + p + 1 - p = m + 1 by omega, pow_succ']; ring
  let B : ℝ := (t_I - 1).toNat * CD + ∑' m : ℕ, g m
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCD0) (tsum_nonneg hg_nn)
  have hsum_le (t : ℕ) :
      eLpNorm (fun ω ↦ tTransform μ X t ω - tTransform μ Y t ω) 2 P ≤
        ENNReal.ofReal ((√(t : ℝ))⁻¹ * B) := by
    have heq : (fun ω ↦ tTransform μ X t ω - tTransform μ Y t ω) =
        (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), D i := by
      refine funext fun ω ↦ ?_
      simp only [tTransform_apply, Pi.smul_apply, Finset.sum_apply, D]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact sub_sub_sub_cancel_right _ _ _
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (eLpNorm_sum_le one_le_two) bot_le).trans ?_
    let S₁ : Finset ℤ := (Finset.Icc (1 : ℤ) (t : ℤ)).filter (fun i ↦ i < t_I)
    let S₂ : Finset ℤ := (Finset.Icc (1 : ℤ) (t : ℤ)).filter (fun i ↦ t_I ≤ i)
    have hsplit : ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), eLpNorm (D i) 2 P =
        (∑ i ∈ S₁, eLpNorm (D i) 2 P) + ∑ i ∈ S₂, eLpNorm (D i) 2 P := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℤ) (t : ℤ)) (fun i ↦ i < t_I)]
      congr 2; ext i; simp [S₂, not_lt]
    have hS₁ : ∑ i ∈ S₁, eLpNorm (D i) 2 P ≤ ENNReal.ofReal ((t_I - 1).toNat * CD) := by
      have hsub : S₁ ⊆ Finset.Icc 1 (t_I - 1) := fun i hi ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        exact Finset.mem_Icc.2 ⟨hi.1.1, by omega⟩
      calc ∑ i ∈ S₁, eLpNorm (D i) 2 P
          ≤ ∑ _i ∈ S₁, ENNReal.ofReal CD := Finset.sum_le_sum fun i _ ↦ hD_bd i
        _ = ENNReal.ofReal ((S₁.card : ℝ) * CD) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((t_I - 1).toNat * CD) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hCD0)
            have hc : S₁.card ≤ (Finset.Icc 1 (t_I - 1)).card := Finset.card_le_card hsub
            rw [Int.card_Icc] at hc
            exact_mod_cast hc.trans_eq (by omega)
    have hS₂ : ∑ i ∈ S₂, eLpNorm (D i) 2 P ≤ ENNReal.ofReal (∑' m : ℕ, g m) := by
      let Mset : Finset ℕ := S₂.image fun i ↦ (i - t_I).toNat
      have hinj : ∀ i₁ ∈ S₂, ∀ i₂ ∈ S₂, (i₁ - t_I).toNat = (i₂ - t_I).toNat → i₁ = i₂ := by
        intro i₁ hi₁ i₂ hi₂ heq_nat
        have h1 := (Finset.mem_filter.1 hi₁).2
        have h2 := (Finset.mem_filter.1 hi₂).2
        omega
      calc ∑ i ∈ S₂, eLpNorm (D i) 2 P
          = ∑ m ∈ Mset, eLpNorm (D (t_I + m)) 2 P := by
            refine Eq.trans ?_ (Finset.sum_image hinj).symm
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hti : t_I ≤ i := (Finset.mem_filter.1 hi).2
            congr 2; omega
        _ ≤ ∑ m ∈ Mset, ENNReal.ofReal (g m) := Finset.sum_le_sum fun m _ ↦ hD_post m
        _ = ENNReal.ofReal (∑ m ∈ Mset, g m) :=
            (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hg_nn m).symm
        _ ≤ ENNReal.ofReal (∑' m : ℕ, g m) :=
            ENNReal.ofReal_le_ofReal (hg_sum.sum_le_tsum Mset fun m _ ↦ hg_nn m)
    rw [hsplit]
    have hadd := add_le_add hS₁ hS₂
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hCD0) (tsum_nonneg hg_nn)] at hadd
    exact (mul_le_mul_of_nonneg_left hadd bot_le).trans_eq
      (ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))).symm
  have hrhs : Tendsto (fun t : ℕ ↦ ENNReal.ofReal ((√(t : ℝ))⁻¹ * B)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hinv : Tendsto (fun t : ℕ ↦ (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [zero_mul] using hinv.mul_const B
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ bot_le) hsum_le

end TheoremOneCore

end Papers.arxiv_2410_10502
