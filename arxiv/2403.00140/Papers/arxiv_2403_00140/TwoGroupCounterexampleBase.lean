module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.AppendixTheorems
public import Papers.arxiv_2403_00140.SampleMoments

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Two-Group Product Model Builder and Joint Intended-Domain Witness

This module builds a concrete two-group grouped linear regression model on `(Fin 2 × ℝ) × ℝ`
together with compact box optimal-transport helpers and a joint intended-domain non-vacuity
witness for Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference
for linear regression between variables that are never jointly observed: application in in vivo
experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.twoGroupPrior`, `Papers.arxiv_2403_00140.twoGroupMeasure`,
  `Papers.arxiv_2403_00140.twoGroupX`, `Papers.arxiv_2403_00140.twoGroupG`,
  `Papers.arxiv_2403_00140.twoGroupEps`, `Papers.arxiv_2403_00140.twoGroupY`: unified
  two-group regression construction on `(Fin 2 × ℝ) × ℝ`.
- `Papers.arxiv_2403_00140.twoGroup_core_setup`,
  `Papers.arxiv_2403_00140.twoGroup_dirac_setup`,
  `Papers.arxiv_2403_00140.affineBox`, `Papers.arxiv_2403_00140.affineBoxOpt`,
  `Papers.arxiv_2403_00140.affineBox_ot_properties`: shared model and compact-box
  optimal-transport helpers used by hypothesis-sharpness counterexamples.
- `Papers.arxiv_2403_00140.exists_groupedLinearModel_joint_witness`: joint intended-domain
  witness satisfying all standing model, fourth-moment, full-rank, within-group non-degeneracy,
  compact interior parameter-set, and two-cohort sampling hypotheses.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section TwoGroupModelBuilder

/-- Fair two-group prior `(1 / 2) • δ₀ + (1 / 2) • δ₁` on `Fin 2`. -/
noncomputable def twoGroupPrior : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 1

lemma twoGroupPrior_def :
    twoGroupPrior = (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 1 := by rfl

instance instIsProbabilityMeasureTwoGroupPrior : IsProbabilityMeasure twoGroupPrior := by
  refine ⟨?_⟩
  rw [twoGroupPrior_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ENNReal.smul_def]
  rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by simp [one_div, ENNReal.coe_inv]]
  exact ENNReal.inv_two_add_inv_two

/-- Product measure `(twoGroupPrior.prod PX).prod Pε` on `(Fin 2 × ℝ) × ℝ`. -/
noncomputable def twoGroupMeasure (PX Pε : Measure ℝ) : Measure ((Fin 2 × ℝ) × ℝ) :=
  (twoGroupPrior.prod PX).prod Pε

lemma twoGroupMeasure_def (PX Pε : Measure ℝ) :
    twoGroupMeasure PX Pε = (twoGroupPrior.prod PX).prod Pε := by rfl

instance instIsProbabilityMeasureTwoGroupMeasure (PX Pε : Measure ℝ)
    [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε] :
    IsProbabilityMeasure (twoGroupMeasure PX Pε) := by
  rw [twoGroupMeasure_def]; infer_instance

/-- Covariate map `(g, x, e) ↦ ![μX g + x]` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def twoGroupX (μX : Fin 2 → ℝ) (ω : (Fin 2 × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ μX ω.1.1 + ω.1.2

lemma twoGroupX_def (μX : Fin 2 → ℝ) :
    twoGroupX μX = fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX ω.1.1 + ω.1.2 := by rfl

@[simp]
lemma twoGroupX_apply (μX : Fin 2 → ℝ) (ω : (Fin 2 × ℝ) × ℝ) (i : Fin 1) :
    twoGroupX μX ω i = μX ω.1.1 + ω.1.2 := by rfl

/-- Group indicator `G (g, x, e) = g`. -/
def twoGroupG (ω : (Fin 2 × ℝ) × ℝ) : Fin 2 := ω.1.1

lemma twoGroupG_def : twoGroupG = fun ω : (Fin 2 × ℝ) × ℝ ↦ ω.1.1 := by rfl

@[simp] lemma twoGroupG_apply (ω : (Fin 2 × ℝ) × ℝ) : twoGroupG ω = ω.1.1 := by rfl

/-- Noise coordinate `ε (g, x, e) = e`. -/
def twoGroupEps (ω : (Fin 2 × ℝ) × ℝ) : ℝ := ω.2

lemma twoGroupEps_def : twoGroupEps = fun ω : (Fin 2 × ℝ) × ℝ ↦ ω.2 := by rfl

@[simp] lemma twoGroupEps_apply (ω : (Fin 2 × ℝ) × ℝ) : twoGroupEps ω = ω.2 := by rfl

/-- Linear response `Y (g, x, e) = β₀ + β₁ * (μX g + x) + e`. -/
noncomputable def twoGroupY (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) (ω : (Fin 2 × ℝ) × ℝ) : ℝ :=
  β₀ + β₁ * (μX ω.1.1 + ω.1.2) + ω.2

lemma twoGroupY_def (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) :
    twoGroupY μX β₀ β₁ = fun ω ↦ β₀ + β₁ * (μX ω.1.1 + ω.1.2) + ω.2 := by rfl

@[simp]
lemma twoGroupY_apply (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) (ω : (Fin 2 × ℝ) × ℝ) :
    twoGroupY μX β₀ β₁ ω = β₀ + β₁ * (μX ω.1.1 + ω.1.2) + ω.2 := by rfl

lemma measurable_twoGroupG : Measurable twoGroupG := measurable_fst.comp measurable_fst

lemma measurable_twoGroupEps : Measurable twoGroupEps := measurable_snd

lemma measurable_twoGroupX (μX : Fin 2 → ℝ) : Measurable (twoGroupX μX) := by
  rw [twoGroupX_def]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦
    ((measurable_from_top.comp measurable_fst).comp measurable_fst).add
      (measurable_snd.comp measurable_fst))

lemma measurable_twoGroupY (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) :
    Measurable (twoGroupY μX β₀ β₁) := by
  rw [twoGroupY_def]
  exact (measurable_const.add ((((measurable_from_top.comp measurable_fst).comp
    measurable_fst).add (measurable_snd.comp measurable_fst)).const_mul β₁)).add measurable_snd

lemma twoGroupMeasure_map_eps (PX Pε : Measure ℝ) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure Pε] :
    (twoGroupMeasure PX Pε).map twoGroupEps = Pε := by
  rw [twoGroupMeasure_def, twoGroupEps_def]; exact Measure.snd_prod

lemma twoGroupMeasure_group_eq (PX Pε : Measure ℝ) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure Pε] (k : Fin 2) :
    twoGroupMeasure PX Pε (twoGroupG ⁻¹' {k}) = (1 / 2 : ℝ≥0∞) := by
  have hpre : twoGroupG ⁻¹' {k} = (({k} : Set (Fin 2)) ×ˢ Set.univ) ×ˢ Set.univ := by
    ext ω; simp [twoGroupG_apply]
  rw [twoGroupMeasure_def, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    measure_univ, mul_one, twoGroupPrior_def]
  fin_cases k <;> simp [ENNReal.smul_def]

lemma cond_twoGroupMeasure_group (PX Pε : Measure ℝ) [IsProbabilityMeasure PX]
    [IsProbabilityMeasure Pε] (k : Fin 2) :
    (twoGroupMeasure PX Pε)[|twoGroupG ⁻¹' {k}] = ((Measure.dirac k).prod PX).prod Pε := by
  have hpre : twoGroupG ⁻¹' {k} = (({k} : Set (Fin 2)) ×ˢ Set.univ) ×ˢ Set.univ := by
    ext ω; simp [twoGroupG_apply]
  have hval : twoGroupPrior {k} = (1 / 2 : ℝ≥0∞) := by
    rw [twoGroupPrior_def]; fin_cases k <;> simp [ENNReal.smul_def]
  rw [ProbabilityTheory.cond, twoGroupMeasure_group_eq PX Pε k, twoGroupMeasure_def, hpre,
    ← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_singleton, hval, Measure.prod_smul_left, Measure.prod_smul_left, smul_smul,
    one_div, inv_inv, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

lemma isGroupedLinearModel_twoGroup {PX Pε : Measure ℝ} [IsProbabilityMeasure PX]
    [IsProbabilityMeasure Pε] (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ)
    (hε_Lp : MemLp (id : ℝ → ℝ) 2 Pε) (hε_mean : ∫ x : ℝ, x ∂Pε = 0) :
    IsGroupedLinearModel (twoGroupMeasure PX Pε) (twoGroupX μX) (twoGroupY μX β₀ β₁)
      twoGroupG twoGroupEps (joinBeta β₀ (WithLp.toLp 2 ![β₁])) := by
  let P := twoGroupMeasure PX Pε
  rw [isGroupedLinearModel_iff]
  refine ⟨measurable_twoGroupX μX, measurable_twoGroupY μX β₀ β₁, measurable_twoGroupG,
    measurable_twoGroupEps, ?_, ?_, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id
      measurable_twoGroupEps.aemeasurable).mp ((twoGroupMeasure_map_eps PX Pε).symm ▸ hε_Lp)
  · exact (integral_map measurable_twoGroupEps.aemeasurable
      aestronglyMeasurable_id).symm.trans (by rw [twoGroupMeasure_map_eps]; exact hε_mean)
  · have hind0 : IndepFun (Prod.fst : (Fin 2 × ℝ) × ℝ → Fin 2 × ℝ) Prod.snd P := by
      rw [show P = (twoGroupPrior.prod PX).prod Pε from twoGroupMeasure_def PX Pε]
      exact indepFun_prod measurable_id measurable_id
    have hm : Measurable (fun p : Fin 2 × ℝ ↦
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ μX p.1 + p.2), p.1)) :=
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦
        (measurable_from_top.comp measurable_fst).add measurable_snd)).prodMk measurable_fst
    exact hind0.symm.comp measurable_id hm
  · intro k; rw [twoGroupMeasure_group_eq PX Pε k]; norm_num
  · intro ω
    simp only [twoGroupY_apply, joinBeta_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, slopeVec_apply, joinBeta_succ, twoGroupX_apply, twoGroupEps_apply,
      Matrix.cons_val_zero]
    ring

lemma memLp_twoGroupX {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) {p : ℝ≥0∞} (hX_Lp : MemLp (id : ℝ → ℝ) p PX) :
    MemLp (twoGroupX μX) p (twoGroupMeasure PX Pε) := by
  let P := twoGroupMeasure PX Pε
  have hg : ∀ g : Fin 2, |μX g| ≤ max |μX 0| |μX 1| := fun g ↦ by fin_cases g <;> simp
  have h1 : MemLp (fun ω : (Fin 2 × ℝ) × ℝ ↦ μX ω.1.1) p P :=
    MemLp.of_bound ((measurable_from_top.comp measurable_twoGroupG).aestronglyMeasurable)
      (max |μX 0| |μX 1|) (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hg ω.1.1)
  have hmap : P.map (Prod.snd ∘ Prod.fst) = PX := by
    rw [← Measure.map_map measurable_snd measurable_fst, show P.map Prod.fst =
      twoGroupPrior.prod PX from Measure.fst_prod]
    exact Measure.snd_prod
  have h2 : MemLp (fun ω : (Fin 2 × ℝ) × ℝ ↦ ω.1.2) p P :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_snd.comp measurable_fst).aemeasurable).mp (hmap.symm ▸ hX_Lp)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have heq : twoGroupX μX = fun ω ↦ e (μX ω.1.1 + ω.1.2) := by
    ext ω i; rw [Subsingleton.elim i 0]; simp [e, twoGroupX_apply]
  rw [heq]; exact e.comp_memLp' (h1.add h2)

lemma memLp_twoGroupY {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) {p : ℝ≥0∞}
    (hX_Lp : MemLp (id : ℝ → ℝ) p PX) (hε_Lp : MemLp (id : ℝ → ℝ) p Pε) :
    MemLp (twoGroupY μX β₀ β₁) p (twoGroupMeasure PX Pε) := by
  let P := twoGroupMeasure PX Pε
  have hε : MemLp twoGroupEps p P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_twoGroupEps.aemeasurable).mp
      ((twoGroupMeasure_map_eps PX Pε).symm ▸ hε_Lp)
  have heq : twoGroupY μX β₀ β₁ =
      fun ω ↦ β₀ + ⟪WithLp.toLp 2 ![β₁], twoGroupX μX ω⟫_ℝ + twoGroupEps ω := by
    ext ω; simp [twoGroupY_apply, PiLp.inner_apply]; ring
  rw [heq]
  exact ((memLp_const β₀).add
    ((innerSL ℝ (WithLp.toLp 2 ![β₁])).comp_memLp' (memLp_twoGroupX μX hX_Lp))).add hε

lemma var_twoGroupEps {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε] :
    Var[twoGroupEps; twoGroupMeasure PX Pε] = Var[id; Pε] := by
  rw [← variance_id_map measurable_twoGroupEps.aemeasurable, twoGroupMeasure_map_eps]

lemma cond_twoGroup_map_X {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (k : Fin 2) :
    ((twoGroupMeasure PX Pε)[|twoGroupG ⁻¹' {k}]).map (twoGroupX μX) =
      PX.map (fun x : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k + x) := by
  rw [cond_twoGroupMeasure_group PX Pε k]
  let Q := ((Measure.dirac k).prod PX).prod Pε
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k + x
  have hφ_m : Measurable φ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id)
  have hfst : Q.map (Prod.snd ∘ Prod.fst) = PX := by
    rw [← Measure.map_map measurable_snd measurable_fst, show Q.map Prod.fst =
      (Measure.dirac k).prod PX from Measure.fst_prod]
    exact Measure.snd_prod
  have hdir : Q.map twoGroupG = Measure.dirac k := by
    change Q.map (Prod.fst ∘ Prod.fst) = Measure.dirac k
    rw [← Measure.map_map measurable_fst measurable_fst, show Q.map Prod.fst =
      (Measure.dirac k).prod PX from Measure.fst_prod]
    exact Measure.fst_prod
  have hae : twoGroupX μX =ᵐ[Q] fun ω ↦ φ ω.1.2 := by
    have hg : ∀ᵐ ω ∂Q, twoGroupG ω = k := by
      rw [ae_iff, show {ω : (Fin 2 × ℝ) × ℝ | twoGroupG ω ≠ k} = twoGroupG ⁻¹' ({k}ᶜ) from rfl,
        ← Measure.map_apply measurable_twoGroupG (measurableSet_singleton k).compl, hdir]
      simp
    filter_upwards [hg] with ω hω
    ext i; simp only [twoGroupX_apply, φ, twoGroupG_apply] at hω ⊢; rw [hω]
  rw [Measure.map_congr hae]
  change Q.map (φ ∘ (Prod.snd ∘ Prod.fst)) = PX.map φ
  rw [← Measure.map_map hφ_m (measurable_snd.comp measurable_fst), hfst]

lemma condMeanX_twoGroup {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (hX_int : Integrable (id : ℝ → ℝ) PX) (hX_mean : ∫ x : ℝ, x ∂PX = 0)
    (k : Fin 2) :
    condMeanX (twoGroupMeasure PX Pε) (twoGroupX μX) twoGroupG k =
      WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k + x
  have hφ_m : Measurable φ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id)
  rw [condMeanX_apply]
  change ∫ ω, id (twoGroupX μX ω) ∂(twoGroupMeasure PX Pε)[|twoGroupG ⁻¹' {k}] = _
  rw [← integral_map (measurable_twoGroupX μX).aemeasurable aestronglyMeasurable_id,
    cond_twoGroup_map_X (PX := PX) (Pε := Pε) μX k,
    integral_map hφ_m.aemeasurable aestronglyMeasurable_id]
  ext i; rw [Subsingleton.elim i 0]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have hφ_int : Integrable φ PX := by
    rw [show φ = fun x ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) + e x from by
      ext x j; rw [Subsingleton.elim j 0]; simp [φ, e]]
    exact (integrable_const _).add (e.integrable_comp hX_int)
  dsimp only [id]
  rw [eval_integral_piLp hφ_int.eval_piLp 0]
  simp only [φ]
  rw [integral_add (integrable_const _) (show Integrable (fun x : ℝ ↦ x) PX from hX_int),
    integral_const, probReal_univ, one_smul, hX_mean, add_zero]

lemma condCovX_twoGroup {PX Pε : Measure ℝ} [IsProbabilityMeasure PX] [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (k : Fin 2) :
    condCovX (twoGroupMeasure PX Pε) (twoGroupX μX) twoGroupG k 0 0 = Var[id; PX] := by
  rw [condCovX_apply, cond_twoGroup_map_X (PX := PX) (Pε := Pε) μX k]
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k + x
  have hφ_m : Measurable φ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id)
  have hproj_m : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  rw [TauCeti.covMatrix_apply,
    covariance_map hproj_m.aestronglyMeasurable hproj_m.aestronglyMeasurable hφ_m.aemeasurable,
    covariance_self (hproj_m.comp hφ_m).aemeasurable]
  exact variance_const_add aestronglyMeasurable_id (μX k)

lemma integral_twoGroupX_zero_of_dirac {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) :
    ∫ ω, twoGroupX μX ω 0 ∂(twoGroupMeasure (Measure.dirac 0) Pε) =
      (1 / 2 : ℝ) * (μX 0 + μX 1) := by
  let P := twoGroupMeasure (Measure.dirac 0) Pε
  have hfst : P.map Prod.fst = twoGroupPrior.prod (Measure.dirac 0) := Measure.fst_prod
  have hmap0 : P.map (Prod.snd ∘ Prod.fst) = Measure.dirac 0 := by
    rw [← Measure.map_map measurable_snd measurable_fst, hfst]; exact Measure.snd_prod
  have hae : (fun ω : (Fin 2 × ℝ) × ℝ ↦ twoGroupX μX ω 0) =ᵐ[P] fun ω ↦ μX (twoGroupG ω) := by
    have h0 : ∀ᵐ ω ∂P, ω.1.2 = 0 := by
      rw [ae_iff, show {ω : (Fin 2 × ℝ) × ℝ | ω.1.2 ≠ 0} = (Prod.snd ∘ Prod.fst) ⁻¹' ({0}ᶜ) from
          rfl,
        ← Measure.map_apply (measurable_snd.comp measurable_fst) (measurableSet_singleton 0).compl,
        hmap0]
      simp
    filter_upwards [h0] with ω hω; simp [twoGroupX_apply, hω]
  have hmapG : P.map twoGroupG = twoGroupPrior := by
    change P.map (Prod.fst ∘ Prod.fst) = twoGroupPrior
    rw [← Measure.map_map measurable_fst measurable_fst, hfst]; exact Measure.fst_prod
  have hsm : StronglyMeasurable μX := measurable_from_top.stronglyMeasurable
  rw [integral_congr_ae hae,
    ← integral_map measurable_twoGroupG.aemeasurable measurable_from_top.aestronglyMeasurable,
    hmapG, twoGroupPrior_def, integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [ENNReal.smul_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [integral_dirac' _ _ hsm, integral_dirac' _ _ hsm]; ring

private lemma memLp_id_dirac_zero (p : ℝ≥0∞) : MemLp (id : ℝ → ℝ) p (Measure.dirac 0) :=
  MemLp.of_bound aestronglyMeasurable_id 0 (by rw [ae_iff]; simp)

lemma ae_Xs_eq_const_of_dirac_zero {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    {Pε : Measure ℝ} [IsProbabilityMeasure Pε] (μX : Fin 2 → ℝ) {β₀ β₁ : ℝ}
    {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample (twoGroupMeasure (Measure.dirac 0) Pε) Ps
      (twoGroupX μX) (twoGroupY μX β₀ β₁) twoGroupG Xs Ys) :
    ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := by
  have hs := isTwoCohortSample_def (twoGroupMeasure (Measure.dirac 0) Pε) Ps
    (twoGroupX μX) (twoGroupY μX β₀ β₁) twoGroupG Xs Ys ▸ hsamp
  refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ?_
  have hlaw := (hs.2.2.2.2.2.2.2.1 k i).map_eq
  rw [cond_twoGroup_map_X (PX := Measure.dirac 0) (Pε := Pε) μX k,
    Measure.map_dirac' (by fun_prop)] at hlaw
  simp only [add_zero] at hlaw
  rw [ae_iff, show {ω | Xs k i ω ≠ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k} =
      (Xs k i) ⁻¹' ({WithLp.toLp 2 fun _ : Fin 1 ↦ μX k}ᶜ) from rfl,
    ← Measure.map_apply (hs.1 k i) (measurableSet_singleton _).compl, hlaw]
  simp

lemma sampleGroupMeanX_const_fin_one {nx : Fin 2 → ℕ} {μX : Fin 2 → ℝ} {k : Fin 2}
    (hnk : 0 < nx k) :
    sampleGroupMeanX (fun k' (_ : Fin (nx k')) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k') k =
      WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := by
  ext i; rw [Subsingleton.elim i 0, sampleGroupMeanX_apply, PiLp.smul_apply, smul_eq_mul]
  simp [Nat.cast_ne_zero.mpr hnk.ne']

lemma sampleGroupCovX_const_fin_one {nx : Fin 2 → ℕ} (μX : Fin 2 → ℝ) (k : Fin 2) :
    sampleGroupCovX (fun k' (_ : Fin (nx k')) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k') k = 0 := by
  ext r c
  rw [Subsingleton.elim r 0, Subsingleton.elim c 0, sampleGroupCovX_apply]
  rcases Nat.eq_zero_or_pos (nx k) with hn0 | hnk
  · simp [hn0, sampleGroupMeanX_apply]
  · rw [sampleGroupMeanX_const_fin_one hnk]
    simp only [Matrix.zero_apply]
    change (nx k : ℝ)⁻¹ * (∑ i : Fin (nx k), μX k * μX k) - μX k * μX k = 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnk.ne'), one_mul, sub_self]

lemma hasFullDesignRank_twoGroup (μX : Fin 2 → ℝ) (hne : μX 0 ≠ μX 1) :
    HasFullDesignRank (fun k : Fin 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :
      EuclideanSpace ℝ (Fin 1))) := by
  rw [hasFullDesignRank_iff_injective]
  intro v w hvw
  have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.isValue, augDesignMatrix_apply_zero, augDesignMatrix_apply_succ, Fin.succ_zero_eq_one]
    at h0 h1
  have hv1 : v 1 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (v 1 - w 1) * (μX 0 - μX 1) = 0)).resolve_right (sub_ne_zero.mpr hne))
  have hv0 : v 0 = w 0 := by linarith [show v 1 * μX 0 = w 1 * μX 0 from by rw [hv1]]
  ext i; fin_cases i <;> assumption

lemma momentMap_fin_one_twoGroup {w : Fin 2 → ℝ} (hw : ∀ k, 0 < w k)
    {μX : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hne : μX 0 0 ≠ μX 1 0) (μY : Fin 2 → ℝ) :
    momentMap w μX μY =
      joinBeta ((μX 1 0 * μY 0 - μX 0 0 * μY 1) / (μX 1 0 - μX 0 0))
        (WithLp.toLp 2 ![(μY 1 - μY 0) / (μX 1 0 - μX 0 0)]) := by
  have hba : μX 1 0 - μX 0 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  let γ := joinBeta ((μX 1 0 * μY 0 - μX 0 0 * μY 1) / (μX 1 0 - μX 0 0))
    (WithLp.toLp 2 ![(μY 1 - μY 0) / (μX 1 0 - μX 0 0)])
  have hRank : HasFullDesignRank μX := by
    rw [show μX = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k 0 from
      funext fun k ↦ by ext i; rw [Subsingleton.elim i 0]]
    exact hasFullDesignRank_twoGroup (fun k ↦ μX k 0) hne
  have hk (k : Fin 2) : μY k - (γ 0 + ⟪slopeVec γ, μX k⟫_ℝ) = 0 := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    · simp only [γ, joinBeta_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, slopeVec_apply, joinBeta_succ, Matrix.cons_val_zero]
      field_simp [hba]; ring
  have hmin : IsMinOn (momentCriterion w μX μY) Set.univ γ := by
    rw [isMinOn_iff]
    intro γ' _
    rw [show momentCriterion w μX μY γ = 0 from (by
        rw [momentCriterion_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hk k, zero_pow two_ne_zero, mul_zero]),
      momentCriterion_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _)
  exact ((isMinOn_momentCriterion_iff hw hRank μY γ).mp hmin).symm

end TwoGroupModelBuilder

section DiracTwoGroupHelpers

lemma quadFormSymm_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    quadFormSymm A v = (v 0) ^ 2 * A 0 0 := by
  rw [quadFormSymm_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
  change (A.toEuclideanLin v) 0 * v 0 = (v 0) ^ 2 * A 0 0
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) A v, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_one]
  ring

lemma rademacher_memLp (p : ℝ≥0∞) :
    MemLp (id : ℝ → ℝ) p TauCeti.Probability.rademacherMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id] with x hx
  rcases hx with rfl | rfl <;> norm_num

lemma condMeanX_dirac_zero {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (k : Fin 2) :
    condMeanX (twoGroupMeasure (Measure.dirac 0) Pε) (twoGroupX μX) twoGroupG k =
      WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
  condMeanX_twoGroup μX ((memLp_id_dirac_zero 2).integrable one_le_two) (by simp) k

lemma condCovX_dirac_zero {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (k : Fin 2) :
    condCovX (twoGroupMeasure (Measure.dirac 0) Pε) (twoGroupX μX) twoGroupG k = 0 := by
  ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0, condCovX_twoGroup, variance_dirac]; rfl

lemma condVarY_dirac_zero {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) (hε_Lp : MemLp (id : ℝ → ℝ) 2 Pε)
    (hε_mean : ∫ x : ℝ, x ∂Pε = 0) (k : Fin 2) :
    condVarY (twoGroupMeasure (Measure.dirac 0) Pε) (twoGroupY μX β₀ β₁) twoGroupG k =
      Var[id; Pε] := by
  have hm := isGroupedLinearModel_twoGroup (PX := Measure.dirac 0) μX β₀ β₁ hε_Lp hε_mean
  have hX := memLp_twoGroupX (Pε := Pε) μX (memLp_id_dirac_zero 2)
  rw [condVarY_eq hm hX k, condCovX_dirac_zero, quadFormSymm_apply]; simp [var_twoGroupEps]

lemma twoGroup_cond_map_Y_dirac_zero {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (β₀ β₁ : ℝ) (k : Fin 2) :
    ((twoGroupMeasure (Measure.dirac 0) Pε)[|twoGroupG ⁻¹' {k}]).map
        (twoGroupY μX β₀ β₁) =
      Pε.map (fun e : ℝ ↦ (β₀ + β₁ * μX k) + e) := by
  rw [cond_twoGroupMeasure_group]
  let Q := ((Measure.dirac k).prod (Measure.dirac (0 : ℝ))).prod Pε
  have hfst : Q.map Prod.fst = (Measure.dirac k).prod (Measure.dirac (0 : ℝ)) := Measure.fst_prod
  have hae1 : ∀ᵐ ω ∂Q, ω.1 = (k, (0 : ℝ)) := by
    rw [ae_iff, show {ω : (Fin 2 × ℝ) × ℝ | ω.1 ≠ (k, (0 : ℝ))} = Prod.fst ⁻¹' ({(k, 0)}ᶜ) from
        by ext ω; simp,
      ← Measure.map_apply measurable_fst (measurableSet_singleton _).compl, hfst,
      Measure.dirac_prod_dirac]
    simp
  have hae : twoGroupY μX β₀ β₁ =ᵐ[Q] fun ω ↦ (β₀ + β₁ * μX k) + ω.2 := by
    filter_upwards [hae1] with ω hω; simp [twoGroupY_apply, hω]
  rw [Measure.map_congr hae]
  change Q.map ((fun e : ℝ ↦ (β₀ + β₁ * μX k) + e) ∘ Prod.snd) = _
  have hsnd : Q.map Prod.snd = Pε := Measure.snd_prod
  rw [← Measure.map_map (by fun_prop) measurable_snd, hsnd]

lemma ae_sampleGroupMeanX_and_covX_dirac_zero {Ωs : Type*} [MeasurableSpace Ωs]
    {Ps : Measure Ωs} {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) {β₀ β₁ : ℝ}
    {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample (twoGroupMeasure (Measure.dirac 0) Pε) Ps
      (twoGroupX μX) (twoGroupY μX β₀ β₁) twoGroupG Xs Ys) :
    ∀ᵐ ω ∂Ps, ∀ nx : Fin 2 → ℕ, (∀ k, 0 < nx k) →
      sampleGroupMeanX (prefixX Xs nx ω) = (fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
      sampleGroupCovX (prefixX Xs nx ω) = 0 := by
  filter_upwards [ae_Xs_eq_const_of_dirac_zero μX hsamp] with ω hω nx hnx
  have hpre : prefixX Xs nx ω = fun k (_ : Fin (nx k)) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := by
    ext k i j; rw [prefixX_apply, hω k i.1]
  rw [hpre]
  exact ⟨funext fun k ↦ sampleGroupMeanX_const_fin_one (hnx k),
    funext fun k ↦ sampleGroupCovX_const_fin_one μX k⟩

lemma twoGroup_core_setup {PX Pε : Measure ℝ} [IsProbabilityMeasure PX]
    [IsProbabilityMeasure Pε] (μX : Fin 2 → ℝ) (hne : μX 0 ≠ μX 1) (β₀ β₁ : ℝ)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hX_Lp : MemLp (id : ℝ → ℝ) p PX)
    (hε_Lp : MemLp (id : ℝ → ℝ) p Pε)
    (hX_mean : ∫ x : ℝ, x ∂PX = 0) (hε_mean : ∫ x : ℝ, x ∂Pε = 0) :
    let P := twoGroupMeasure PX Pε
    let X := twoGroupX μX
    let Y := twoGroupY μX β₀ β₁
    let β := joinBeta β₀ (WithLp.toLp 2 ![β₁])
    IsGroupedLinearModel P X Y twoGroupG twoGroupEps β ∧
    MemLp X p P ∧ MemLp Y p P ∧ Var[twoGroupEps; P] = Var[id; Pε] ∧
    condMeanX P X twoGroupG = (fun k : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
    HasFullDesignRank (condMeanX P X twoGroupG) ∧
    (∀ k : Fin 2, condCovX P X twoGroupG k 0 0 = Var[id; PX]) := by
  have hm := isGroupedLinearModel_twoGroup (PX := PX) μX β₀ β₁ (hε_Lp.mono_exponent hp) hε_mean
  have hmeanX : condMeanX (twoGroupMeasure PX Pε) (twoGroupX μX) twoGroupG =
      fun k : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
    funext fun k ↦ condMeanX_twoGroup μX (hX_Lp.integrable (one_le_two.trans hp)) hX_mean k
  exact ⟨hm, memLp_twoGroupX μX hX_Lp, memLp_twoGroupY μX β₀ β₁ hX_Lp hε_Lp, var_twoGroupEps,
    hmeanX, hmeanX ▸ hasFullDesignRank_twoGroup μX hne, fun k ↦ condCovX_twoGroup μX k⟩

lemma twoGroup_dirac_setup {Pε : Measure ℝ} [IsProbabilityMeasure Pε]
    (μX : Fin 2 → ℝ) (hne : μX 0 ≠ μX 1) (β₀ β₁ : ℝ) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hε_Lp : MemLp (id : ℝ → ℝ) p Pε) (hε_mean : ∫ x : ℝ, x ∂Pε = 0) :
    let P := twoGroupMeasure (Measure.dirac 0) Pε
    let X := twoGroupX μX
    let Y := twoGroupY μX β₀ β₁
    let β := joinBeta β₀ (WithLp.toLp 2 ![β₁])
    IsGroupedLinearModel P X Y twoGroupG twoGroupEps β ∧
    MemLp X p P ∧ MemLp Y p P ∧ Var[twoGroupEps; P] = Var[id; Pε] ∧
    condMeanX P X twoGroupG = (fun k : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
    HasFullDesignRank (condMeanX P X twoGroupG) ∧
    (∀ k : Fin 2, condMeanY P Y twoGroupG k = β₀ + β₁ * μX k) ∧
    (∀ k : Fin 2, condVarY P Y twoGroupG k = Var[id; Pε]) ∧
    (∀ k : Fin 2, condCovX P X twoGroupG k = 0) := by
  obtain ⟨hm, hXp, hYp, hv, hmX, hr, _⟩ := twoGroup_core_setup μX hne β₀ β₁ hp
    (memLp_id_dirac_zero p) hε_Lp (by simp) hε_mean
  refine ⟨hm, hXp, hYp, hv, hmX, hr, fun k ↦ ?_,
    fun k ↦ condVarY_dirac_zero μX β₀ β₁ (hε_Lp.mono_exponent hp) hε_mean k,
    fun k ↦ condCovX_dirac_zero μX k⟩
  rw [condMeanY_eq hm (hXp.integrable (one_le_two.trans hp)) k, hmX]
  simp [PiLp.inner_apply, joinBeta_zero]; ring

lemma uniformGroupWeights_two_isProb : IsProbabilityWeights (uniformGroupWeights 2) :=
  isProbabilityWeights_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩

end DiracTwoGroupHelpers

section JointWitness

/-- **Joint intended-domain non-vacuity witness**: there exist a population probability space,
a two-cohort sampling space, a grouped linear regression model (`d = 1, K = 2`) with non-degenerate
within-group covariate variances (`condCovX k 0 0 = 1 > 0`), positive residual variance
(`Var[ε; P] = 1`), fourth moments `MemLp X 4 P` and `MemLp Y 4 P`, full design rank, a
non-degenerate conditional fourth-moment variation witness
`∃ k₀, 0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]]`, and a compact feasible
parameter set `Θ` containing the true parameter vector in its interior. -/
theorem exists_groupedLinearModel_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2))
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 4 P ∧ MemLp Y 4 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      (∀ k : Fin 2, 0 < condCovX P X G k 0 0) ∧
      (∃ k₀ : Fin 2, 0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]]) ∧
      IsCompact Θ ∧ 0 ∉ Θ ∧ Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} ∧
      joinParam β (Var[ε; P]) ∈ interior Θ ∧
      IsTwoCohortSample P Ps X Y G Xs Ys := by
  let PX : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure PX PX; let X := twoGroupX μX; let Y := twoGroupY μX 1 2
  let β := joinBeta 1 (WithLp.toLp 2 ![2])
  obtain ⟨hmodel, hX4, hY4, hvar_eq, hmX, hRank, hcov_eq⟩ := twoGroup_core_setup μX (by simp [μX])
    1 2 (by norm_num) (rademacher_memLp 4) (rademacher_memLp 4)
    TauCeti.Probability.integral_id_rademacherMeasure
    TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : Var[twoGroupEps; P] = 1 :=
    hvar_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hSq_zero : 0 < Var[fun ω ↦ (Y ω - condMeanY P Y twoGroupG 0) ^ 2;
      P[|twoGroupG ⁻¹' {0}]] := by
    let Q := P[|twoGroupG ⁻¹' {0}]
    have : IsProbabilityMeasure Q := isProbabilityMeasure_cond_group hmodel 0
    have hQ_eq : Q = ((Measure.dirac (0 : Fin 2)).prod PX).prod PX :=
      cond_twoGroupMeasure_group PX PX 0
    have hμY0 : condMeanY P Y twoGroupG 0 = 1 := by
      rw [condMeanY_eq hmodel (hX4.integrable (by norm_num)) 0, hmX]
      simp [μX, PiLp.inner_apply, joinBeta_zero]
    have hae_g : ∀ᵐ ω ∂Q, twoGroupG ω = 0 := by
      have hmapG : Q.map twoGroupG = Measure.dirac 0 := by
        change Q.map (Prod.fst ∘ Prod.fst) = Measure.dirac 0
        rw [hQ_eq, ← Measure.map_map measurable_fst measurable_fst]
        change (((Measure.dirac (0 : Fin 2)).prod PX).prod PX).fst.fst = Measure.dirac 0
        rw [Measure.fst_prod, Measure.fst_prod]
      rw [ae_iff, show {ω | twoGroupG ω ≠ 0} = twoGroupG ⁻¹' ({0}ᶜ) from rfl,
        ← Measure.map_apply measurable_twoGroupG (measurableSet_singleton 0).compl, hmapG]
      simp
    have hae_x : ∀ᵐ ω ∂Q, ω.1.2 = 1 ∨ ω.1.2 = -1 := by
      have hmapX : Q.map (Prod.snd ∘ Prod.fst) = PX := by
        rw [hQ_eq, ← Measure.map_map measurable_snd measurable_fst]
        change (((Measure.dirac (0 : Fin 2)).prod PX).prod PX).fst.snd = PX
        rw [Measure.fst_prod, Measure.snd_prod]
      exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmapX
    have hae_e : ∀ᵐ ω ∂Q, ω.2 = 1 ∨ ω.2 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (by rw [hQ_eq]; exact Measure.snd_prod)
    let f : (Fin 2 × ℝ) × ℝ → ℝ := fun ω ↦ (Y ω - condMeanY P Y twoGroupG 0) ^ 2
    have hf_meas : Measurable f := ((measurable_twoGroupY μX 1 2).sub_const _).pow_const 2
    have hf_ae : f =ᵐ[Q] fun ω ↦ 5 + 4 * (ω.1.2 * ω.2) := by
      filter_upwards [hae_g, hae_x, hae_e] with ω hg hx he
      change (twoGroupY μX 1 2 ω - condMeanY P Y twoGroupG 0) ^ 2 = 5 + 4 * (ω.1.2 * ω.2)
      rw [twoGroupY_apply, show ω.1.1 = twoGroupG ω from rfl, hg, hμY0]
      simp only [μX, Matrix.cons_val_zero]
      rcases hx with hx1 | hx1 <;> rcases he with he1 | he1 <;> rw [hx1, he1] <;> norm_num
    have hcross_int : Integrable (fun ω : (Fin 2 × ℝ) × ℝ ↦ 4 * (ω.1.2 * ω.2)) Q := by
      refine Integrable.of_bound
        ((((measurable_snd.comp measurable_fst).mul measurable_snd).const_mul
          4).aestronglyMeasurable) 4 ?_
      filter_upwards [hae_x, hae_e] with ω hx he
      rcases hx with hx1 | hx1 <;> rcases he with he1 | he1 <;> rw [hx1, he1] <;> norm_num
    have hcross_mean : ∫ ω : (Fin 2 × ℝ) × ℝ, 4 * (ω.1.2 * ω.2) ∂Q = 0 := by
      rw [integral_const_mul, hQ_eq,
        MeasureTheory.integral_prod_mul (f := fun p : Fin 2 × ℝ ↦ p.2) (g := fun e : ℝ ↦ e),
        TauCeti.Probability.integral_id_rademacherMeasure, mul_zero, mul_zero]
    have hf_mean : Q[f] = 5 := by
      rw [integral_congr_ae hf_ae, integral_add (integrable_const _) hcross_int, integral_const,
        probReal_univ, one_smul, hcross_mean, add_zero]
    have hvar_eq16 : Var[f; Q] = 16 := by
      rw [ProbabilityTheory.variance_eq_integral hf_meas.aemeasurable]
      have hsq_ae : (fun ω ↦ (f ω - Q[f]) ^ 2) =ᵐ[Q] fun _ ↦ (16 : ℝ) := by
        filter_upwards [hf_ae, hae_x, hae_e] with ω hω hx he
        rw [hω, hf_mean]
        rcases hx with hx1 | hx1 <;> rcases he with he1 | he1 <;> rw [hx1, he1] <;> norm_num
      rw [integral_congr_ae hsq_ae, integral_const, probReal_univ, one_smul]
    have hvar_pos : 0 < Var[f; Q] := by rw [hvar_eq16]; norm_num
    exact hvar_pos
  let θ₀ := joinParam β (Var[twoGroupEps; P])
  let Θ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall θ₀ (1 / 2)
  have h0_not : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Θ := fun hmem ↦ by
    rw [Metric.mem_closedBall, dist_comm, dist_zero_right] at hmem
    have h0 : |θ₀ 0| ≤ ‖θ₀‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le θ₀ 0
    have hval : θ₀ 0 = 1 := by
      change joinParam β (Var[twoGroupEps; P]) (0 : Fin 2).castSucc = 1
      rw [joinParam_castSucc, joinBeta_zero]
    rw [hval] at h0; norm_num at h0; linarith
  have hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h2 : |θ (Fin.last 2) - θ₀ (Fin.last 2)| ≤ ‖θ - θ₀‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ - θ₀) (Fin.last 2)
    have hσ0 : θ₀ (Fin.last 2) = 1 := by
      change joinParam β (Var[twoGroupEps; P]) (Fin.last 2) = 1; rw [joinParam_last, hvar1]
    have hle : |θ (Fin.last 2) - 1| ≤ 1 / 2 := by
      have h2' := h2.trans hθ
      rwa [hσ0] at h2'
    rw [Set.mem_ofPred_eq, paramSigmaSq_apply]; linarith [(abs_le.mp hle).1]
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ := exists_isTwoCohortSample P X Y twoGroupG
    twoGroupEps β hmodel
  exact ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, Xs, Ys, Θ, hmodel, hX4, hY4, hvar1 ▸ zero_lt_one, hRank,
    fun k ↦ (hcov_eq k).symm ▸ TauCeti.Probability.variance_id_rademacherMeasure ▸ zero_lt_one,
    ⟨0, hSq_zero⟩, isCompact_closedBall θ₀ (1 / 2), h0_not, hΘ_sub,
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num)), hsamp⟩

end JointWitness

section AffineBoxOTHelpers

private noncomputable def affineBoxCLE : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun θ := (θ 0, θ 0 + θ 1, θ (Fin.last 2))
  invFun p := WithLp.toLp 2 ![p.1, p.2.1 - p.1, p.2.2]
  left_inv θ := by ext i; fin_cases i <;> simp [Fin.last]
  right_inv p := by simp [Fin.last]
  map_add' x y := by simp only [PiLp.add_apply, Prod.mk_add_mk]; ext <;> ring
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_mk, RingHom.id_apply]; ext <;> ring
  continuous_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 2)).continuous)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> fun_prop)

/-- Compact box in the `(θ₀, θ₀ + θ₁, θ₂)` reparametrization of `EuclideanSpace ℝ (Fin 3)`. -/
def affineBox (uLo uHi vLo vHi wLo wHi : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 ∈ Set.Icc uLo uHi ∧ θ 0 + θ 1 ∈ Set.Icc vLo vHi ∧ θ (Fin.last 2) ∈ Set.Icc wLo wHi}

lemma affineBox_def (uLo uHi vLo vHi wLo wHi : ℝ) :
    affineBox uLo uHi vLo vHi wLo wHi =
      {θ | θ 0 ∈ Set.Icc uLo uHi ∧ θ 0 + θ 1 ∈ Set.Icc vLo vHi ∧
        θ (Fin.last 2) ∈ Set.Icc wLo wHi} := by rfl

@[simp]
lemma mem_affineBox_iff {uLo uHi vLo vHi wLo wHi : ℝ} {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ affineBox uLo uHi vLo vHi wLo wHi ↔
      θ 0 ∈ Set.Icc uLo uHi ∧ θ 0 + θ 1 ∈ Set.Icc vLo vHi ∧
        θ (Fin.last 2) ∈ Set.Icc wLo wHi := by rfl

lemma isCompact_affineBox (uLo uHi vLo vHi wLo wHi : ℝ) :
    IsCompact (affineBox uLo uHi vLo vHi wLo wHi) := by
  rw [show affineBox uLo uHi vLo vHi wLo wHi =
      affineBoxCLE ⁻¹' (Set.Icc uLo uHi ×ˢ (Set.Icc vLo vHi ×ˢ Set.Icc wLo wHi)) from by
    ext θ; simp [affineBox, affineBoxCLE]; tauto]
  exact affineBoxCLE.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

lemma mem_interior_affineBox {uLo uHi vLo vHi wLo wHi : ℝ} {θ : EuclideanSpace ℝ (Fin 3)}
    (hu : θ 0 ∈ Set.Ioo uLo uHi) (hv : θ 0 + θ 1 ∈ Set.Ioo vLo vHi)
    (hw : θ (Fin.last 2) ∈ Set.Ioo wLo wHi) :
    θ ∈ interior (affineBox uLo uHi vLo vHi wLo wHi) := by
  refine interior_maximal (fun x hx ↦ ?_)
    ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage affineBoxCLE.continuous) ⟨hu, hv, hw⟩
  simp only [Set.mem_preimage, Set.mem_prod, affineBoxCLE] at hx
  exact ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2.1,
    Set.Ioo_subset_Icc_self hx.2.2⟩

/-- Explicit clamped optimal-transport minimizer over `affineBox` when `sampleGroupCovX = 0`. -/
noncomputable def affineBoxOpt (uLo uHi vLo vHi wLo wHi : ℝ)
    (μY σY : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let u := max uLo (min uHi (μY 0)); let v := max vLo (min vHi (μY 1))
  WithLp.toLp 2 ![u, v - u, max wLo (min wHi (((σY 0 + σY 1) / 2) ^ 2))]

/-- Defining formula for `affineBoxOpt`. -/
lemma affineBoxOpt_def (uLo uHi vLo vHi wLo wHi : ℝ) (μY σY : Fin 2 → ℝ) :
    affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY =
      let u := max uLo (min uHi (μY 0)); let v := max vLo (min vHi (μY 1))
      WithLp.toLp 2 ![u, v - u, max wLo (min wHi (((σY 0 + σY 1) / 2) ^ 2))] := by rfl

/-- Zero-coordinate projection of `affineBoxOpt`. -/
@[simp]
lemma affineBoxOpt_zero (uLo uHi vLo vHi wLo wHi : ℝ) (μY σY : Fin 2 → ℝ) :
    affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY 0 = max uLo (min uHi (μY 0)) := by
  simp [affineBoxOpt]

/-- Sum of the first two coordinates of `affineBoxOpt`. -/
lemma affineBoxOpt_zero_add_one (uLo uHi vLo vHi wLo wHi : ℝ) (μY σY : Fin 2 → ℝ) :
    affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY 0 +
        affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY 1 =
      max vLo (min vHi (μY 1)) := by
  simp [affineBoxOpt]

/-- Variance-coordinate projection of `affineBoxOpt`. -/
@[simp]
lemma affineBoxOpt_last (uLo uHi vLo vHi wLo wHi : ℝ) (μY σY : Fin 2 → ℝ) :
    affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY (Fin.last 2) =
      max wLo (min wHi (((σY 0 + σY 1) / 2) ^ 2)) := by
  simp [affineBoxOpt, Fin.last]

lemma otLoss_fin_one_zero_cov (μY σY : Fin 2 → ℝ) {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : 0 ≤ paramSigmaSq θ) :
    otLoss (uniformGroupWeights 2) (fun k : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (![0, 1] k))
        μY σY 0 θ =
      (1 / 2 : ℝ) * (θ 0 - μY 0) ^ 2 + (1 / 2 : ℝ) * (θ 0 + θ 1 - μY 1) ^ 2 +
        (√(θ (Fin.last 2)) - (σY 0 + σY 1) / 2) ^ 2 + (1 / 4 : ℝ) * (σY 0 - σY 1) ^ 2 := by
  rw [otLoss_apply, Fin.sum_univ_two]
  simp only [uniformGroupWeights_apply, Nat.cast_ofNat, Pi.zero_apply, quadFormSymm_fin_one,
    Matrix.zero_apply, mul_zero, zero_add, paramBeta_apply, paramSigmaSq_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, slopeVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one]
  have hsq : √(θ (Fin.last 2)) ^ 2 = θ (Fin.last 2) :=
    Real.sq_sqrt (by simpa [paramSigmaSq_apply] using hθ)
  linarith [show (1 / 2 : ℝ) * ((μY 0 - θ 0) ^ 2 + (σY 0 - √(θ (Fin.last 2))) ^ 2) +
      (1 / 2 : ℝ) * ((μY 1 - θ 0 - θ 1) ^ 2 + (σY 1 - √(θ (Fin.last 2))) ^ 2) =
      (1 / 2 : ℝ) * (θ 0 - μY 0) ^ 2 + (1 / 2 : ℝ) * (θ 0 + θ 1 - μY 1) ^ 2 +
        (√(θ (Fin.last 2)) - (σY 0 + σY 1) / 2) ^ 2 + (1 / 4 : ℝ) * (σY 0 - σY 1) ^ 2 by ring]

private lemma clamp_sq_le {a b x y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (max a (min b x) - x) ^ 2 ≤ (y - x) ^ 2 := by
  rcases le_total x a with hxa | hax
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa]; nlinarith [hy.1]
  · rcases le_total x b with hxb | hbx
    · rw [min_eq_right hxb, max_eq_right hax, sub_self, zero_pow two_ne_zero]; positivity
    · rw [min_eq_left hbx, max_eq_right hab]; nlinarith [hy.2]

private lemma clamp_sqrt_sq_le_and_eq {a b s y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (hy : y ∈ Set.Icc a b) :
    (√(max a (min b (s ^ 2))) - s) ^ 2 ≤ (√y - s) ^ 2 ∧
      ((√y - s) ^ 2 ≤ (√(max a (min b (s ^ 2))) - s) ^ 2 → y = max a (min b (s ^ 2))) := by
  have hysq : √y ^ 2 = y := Real.sq_sqrt (ha.trans hy.1)
  have hasq : √a ^ 2 = a := Real.sq_sqrt ha
  have hbsq : √b ^ 2 = b := Real.sq_sqrt (ha.trans hab)
  rcases lt_or_ge (s ^ 2) a with hsa | has
  · rw [min_eq_right (hsa.le.trans hab), max_eq_left hsa.le]
    have hs_lt : s < √a := by nlinarith [Real.sqrt_nonneg a]
    have ha_le_y : √a ≤ √y := Real.sqrt_le_sqrt hy.1
    refine ⟨by nlinarith, fun hle ↦ by rw [← hysq, show √y = √a by nlinarith, hasq]⟩
  · rcases le_or_gt (s ^ 2) b with hsb | hbs
    · rw [min_eq_right hsb, max_eq_right has, Real.sqrt_sq hs, sub_self, zero_pow two_ne_zero]
      exact ⟨sq_nonneg _, fun hle ↦ by
        rw [← hysq, sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))]⟩
    · rw [min_eq_left hbs.le, max_eq_right hab]
      have hb_lt : √b < s := by nlinarith [Real.sqrt_nonneg b]
      have hy_le_b : √y ≤ √b := Real.sqrt_le_sqrt hy.2
      refine ⟨by nlinarith, fun hle ↦ by rw [← hysq, show √y = √b by nlinarith, hbsq]⟩

lemma affineBox_ot_properties {uLo uHi vLo vHi wLo wHi : ℝ}
    (hu : uLo ≤ uHi) (hv : vLo ≤ vHi) (hw0 : 0 ≤ wLo) (hw : wLo ≤ wHi)
    {nx ny : Fin 2 → ℕ} {xSample : (k : Fin 2) → Fin (nx k) → EuclideanSpace ℝ (Fin 1)}
    {ySample : (k : Fin 2) → Fin (ny k) → ℝ}
    (hx : sampleGroupMeanX xSample = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ![0, 1] k)
    (hGx : sampleGroupCovX xSample = 0) :
    IsOtEstimator (affineBox uLo uHi vLo vHi wLo wHi) (uniformGroupWeights 2) xSample ySample
        (affineBoxOpt uLo uHi vLo vHi wLo wHi (sampleGroupMeanY ySample)
          (sampleGroupStdY ySample)) ∧
      ∀ θ, IsOtEstimator (affineBox uLo uHi vLo vHi wLo wHi) (uniformGroupWeights 2) xSample
          ySample θ →
        θ (Fin.last 2) = max wLo (min wHi (((sampleGroupStdY ySample 0 +
          sampleGroupStdY ySample 1) / 2) ^ 2)) := by
  let μY := sampleGroupMeanY ySample; let σY := sampleGroupStdY ySample
  let θOpt := affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY
  have hs_nn : 0 ≤ (σY 0 + σY 1) / 2 := by
    have hs (k : Fin 2) : 0 ≤ σY k := by dsimp [σY]; rw [sampleGroupStdY_apply]; positivity
    linarith [hs 0, hs 1]
  have h01 : θOpt 0 + θOpt 1 = max vLo (min vHi (μY 1)) := by simp [θOpt, affineBoxOpt]
  have h2 : θOpt (Fin.last 2) = max wLo (min wHi (((σY 0 + σY 1) / 2) ^ 2)) := by
    simp [θOpt, affineBoxOpt, Fin.last]
  have hopt_mem : θOpt ∈ affineBox uLo uHi vLo vHi wLo wHi :=
    ⟨by simp [θOpt, affineBoxOpt, hu], by rw [h01]; simp [hv], by rw [h2]; simp [hw]⟩
  have hloss (θ : EuclideanSpace ℝ (Fin 3)) (hθ : θ ∈ affineBox uLo uHi vLo vHi wLo wHi) :
      otEmpiricalLoss (uniformGroupWeights 2) xSample ySample θ =
        (1 / 2 : ℝ) * (θ 0 - μY 0) ^ 2 + (1 / 2 : ℝ) * (θ 0 + θ 1 - μY 1) ^ 2 +
          (√(θ (Fin.last 2)) - (σY 0 + σY 1) / 2) ^ 2 + (1 / 4 : ℝ) * (σY 0 - σY 1) ^ 2 := by
    rw [otEmpiricalLoss_apply, hx, hGx]
    exact otLoss_fin_one_zero_cov μY σY (by rw [paramSigmaSq_apply]; exact hw0.trans hθ.2.2.1)
  have huv_le (θ : EuclideanSpace ℝ (Fin 3)) (hθ : θ ∈ affineBox uLo uHi vLo vHi wLo wHi) :
      (θOpt 0 - μY 0) ^ 2 ≤ (θ 0 - μY 0) ^ 2 ∧
        (θOpt 0 + θOpt 1 - μY 1) ^ 2 ≤ (θ 0 + θ 1 - μY 1) ^ 2 :=
    ⟨by simpa [θOpt, affineBoxOpt] using clamp_sq_le hu hθ.1,
      by rw [h01]; exact clamp_sq_le hv hθ.2.1⟩
  refine ⟨isOtEstimator_iff.mpr ⟨hopt_mem, fun θ hθ ↦ ?_⟩, fun θ hθ ↦ ?_⟩
  · rw [hloss θOpt hopt_mem, hloss θ hθ]
    have ⟨hu_le, hv_le⟩ := huv_le θ hθ
    have hw_le := h2 ▸ (clamp_sqrt_sq_le_and_eq hw0 hw hs_nn hθ.2.2).1
    linarith
  · obtain ⟨hθ_mem, hθ_min⟩ := isOtEstimator_iff.mp hθ
    have hle := hθ_min θOpt hopt_mem
    rw [hloss θ hθ_mem, hloss θOpt hopt_mem] at hle
    have ⟨hu_le, hv_le⟩ := huv_le θ hθ_mem
    exact (clamp_sqrt_sq_le_and_eq hw0 hw hs_nn hθ_mem.2.2).2 (by rw [← h2]; linarith)

lemma measurable_affineBoxOpt {Ωs : Type*} [MeasurableSpace Ωs]
    (uLo uHi vLo vHi wLo wHi : ℝ)
    {Ys : Fin 2 → ℕ → Ωs → ℝ} (hY : ∀ k i, Measurable (Ys k i)) (ny : Fin 2 → ℕ) :
    Measurable (fun ω ↦ affineBoxOpt uLo uHi vLo vHi wLo wHi
      (sampleGroupMeanY (prefixY Ys ny ω)) (sampleGroupStdY (prefixY Ys ny ω))) := by
  have hμY := measurable_sampleGroupMeanY_prefix hY ny
  have hσY := measurable_sampleGroupStdY_prefix hY ny
  have hu : Measurable fun ω ↦ max uLo (min uHi (sampleGroupMeanY (prefixY Ys ny ω) 0)) :=
    measurable_const.max (measurable_const.min ((measurable_pi_apply 0).comp hμY))
  have hv : Measurable fun ω ↦ max vLo (min vHi (sampleGroupMeanY (prefixY Ys ny ω) 1)) :=
    measurable_const.max (measurable_const.min ((measurable_pi_apply 1).comp hμY))
  have hs (k : Fin 2) := (measurable_pi_apply k).comp hσY
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hu
  · exact hv.sub hu
  · exact measurable_const.max (measurable_const.min
      ((((hs 0).add (hs 1)).div_const 2).pow_const 2))

end AffineBoxOTHelpers

end Papers.arxiv_2403_00140
