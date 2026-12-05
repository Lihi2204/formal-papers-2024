module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.RadonNikodym
public import Papers.arxiv_2406_07035.RadonNikodym

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Conditional Random-Center Radon–Nikodym Theorem for Dependent Potentials

Formalizes Remark 1 of Section 2 in `arXiv:2406.07035v1` (`random_center_for_random_operator.tex`,
lines 202–207) under standard Lean axioms, removing the independence assumption on `(v_x)_{x ∈ Λ}`:

- **Conditional disintegration**: `splitPotentialLaw`, `deletedMarginalLaw`, and the regular
  conditional kernel `condSiteKernel P x` of `v_x` given `(v_y)_{y ≠ x}` for any finite joint
  potential law `P` on `Λ → ℝ` (recovering `deletedLaw ρ x` and `ρ x` a.e. when
  `P = Measure.pi ρ`).
- **Jointly measurable conditional Lebesgue density**: `condRnWeight P`, agreeing `volume`-a.e.
  with `(condSiteKernel P x w).rnDeriv volume` (`condRnWeight_ae_eq_rnDeriv`).
- **Dependent random-center laws & Radon–Nikodym theorem**: `mu1Joint`, `mu2Joint` (specializing
  to `mu1` and `mu2` on product laws), `lintegral_mu1Joint_eq_lintegral_mu2Joint_condRnWeight`,
  `lintegral_mu1Joint_eq_lintegral_mu2Joint_condSiteKernel`, `mu1Joint_eq_withDensity_mu2Joint`,
  and `rnDeriv_mu1Joint_mu2Joint`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2406_07035

open Filter MeasureTheory ProbabilityTheory Matrix

private noncomputable def unitIntervalPiece (k : ℤ) : Measure ℝ :=
  volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))

private instance instIsProbabilityMeasureUnitIntervalPiece (k : ℤ) :
    IsProbabilityMeasure (unitIntervalPiece k) := by
  rw [isProbabilityMeasure_iff, unitIntervalPiece, Measure.restrict_apply_univ,
    Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]

private noncomputable def kernelLebRnDeriv {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) (a : α) (t : ℝ) : ℝ≥0∞ :=
  Kernel.rnDeriv κ (Kernel.const α (unitIntervalPiece ⌊t⌋)) a t

private lemma measurable_kernelLebRnDeriv {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) :
    Measurable (fun p : α × ℝ ↦ kernelLebRnDeriv κ p.1 p.2) := by
  intro W hW
  have heq : (fun p : α × ℝ ↦ kernelLebRnDeriv κ p.1 p.2) ⁻¹' W =
      ⋃ k : ℤ, (Prod.snd ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1)) ∩
        ((fun p : α × ℝ ↦
          Kernel.rnDeriv κ (Kernel.const α (unitIntervalPiece k)) p.1 p.2) ⁻¹' W) := by
    ext ⟨a, t⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun ht ↦ ⟨⌊t⌋, ⟨Int.floor_le t, Int.lt_floor_add_one t⟩, ht⟩, ?_⟩
    rintro ⟨k, hk, hmem⟩
    rwa [kernelLebRnDeriv, Int.floor_eq_iff.mpr hk]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (measurableSet_Ico.preimage measurable_snd).inter
    (hW.preimage (Kernel.measurable_rnDeriv _ _))

private lemma kernelLebRnDeriv_ae_eq_rnDeriv {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ)
    [IsFiniteKernel κ] (a : α) :
    kernelLebRnDeriv κ a =ᵐ[volume] (κ a).rnDeriv volume := by
  have hpiece : ∀ k : ℤ,
      volume ({t : ℝ | kernelLebRnDeriv κ a t ≠ (κ a).rnDeriv volume t} ∩
        Set.Ico (k : ℝ) ((k : ℝ) + 1)) = 0 := fun k ↦ by
    let I : Set ℝ := Set.Ico (k : ℝ) ((k : ℝ) + 1)
    have h1 : kernelLebRnDeriv κ a =ᵐ[unitIntervalPiece k]
        Kernel.rnDeriv κ (Kernel.const α (unitIntervalPiece k)) a := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      simp [kernelLebRnDeriv, Int.floor_eq_iff.mpr ht]
    have h2 : Kernel.rnDeriv κ (Kernel.const α (unitIntervalPiece k)) a =ᵐ[unitIntervalPiece k]
        (κ a).rnDeriv (unitIntervalPiece k) := by
      simpa only [Kernel.const_apply] using
        (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ)
          (η := Kernel.const α (unitIntervalPiece k)) (a := a))
    have hms : unitIntervalPiece k ⟂ₘ volume.restrict Iᶜ :=
      ⟨Iᶜ, measurableSet_Ico.compl,
        by simp [unitIntervalPiece, I, Measure.restrict_apply measurableSet_Ico.compl],
        by simp [I, Measure.restrict_apply measurableSet_Ico]⟩
    have h3 : (κ a).rnDeriv (unitIntervalPiece k) =ᵐ[unitIntervalPiece k]
        (κ a).rnDeriv volume := by
      have hadd := (Measure.rnDeriv_add_right_of_mutuallySingular (μ := κ a) hms).symm
      simpa only [unitIntervalPiece, I, Measure.restrict_add_restrict_compl measurableSet_Ico]
        using hadd
    have hae : volume.restrict I
        {t : ℝ | ¬ kernelLebRnDeriv κ a t = (κ a).rnDeriv volume t} = 0 :=
      ae_iff.mp (h1.trans (h2.trans h3))
    rwa [Measure.restrict_apply' measurableSet_Ico] at hae
  change ∀ᵐ t ∂volume, kernelLebRnDeriv κ a t = (κ a).rnDeriv volume t
  rw [ae_iff]
  have hcov : {t : ℝ | ¬ kernelLebRnDeriv κ a t = (κ a).rnDeriv volume t} =
      ⋃ k : ℤ, {t : ℝ | kernelLebRnDeriv κ a t ≠ (κ a).rnDeriv volume t} ∩
        Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, ne_eq]
    exact ⟨fun ht ↦ ⟨⌊t⌋, ht, Int.floor_le t, Int.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hcov]
  exact measure_iUnion_null hpiece

section DependentPotentials

variable {Λ : Type*} [DecidableEq Λ]

/-- Pushforward of a general potential law `P` on `Λ → ℝ` to `DeletedPotential Λ x × ℝ`. -/
noncomputable def splitPotentialLaw (P : Measure (Λ → ℝ)) (x : Λ) :
    Measure (DeletedPotential Λ x × ℝ) :=
  P.map (measurableEquivExtendPotential x).symm

theorem splitPotentialLaw_def (P : Measure (Λ → ℝ)) (x : Λ) :
    splitPotentialLaw P x = P.map (measurableEquivExtendPotential x).symm := by rfl

instance instIsFiniteMeasureSplitPotentialLaw (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ) :
    IsFiniteMeasure (splitPotentialLaw P x) := by
  rw [splitPotentialLaw_def]; infer_instance

instance instIsProbabilityMeasureSplitPotentialLaw (P : Measure (Λ → ℝ)) [IsProbabilityMeasure P]
    (x : Λ) : IsProbabilityMeasure (splitPotentialLaw P x) := by
  rw [splitPotentialLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurableEquivExtendPotential x).symm.measurable.aemeasurable).mpr inferInstance

/-- Marginal law of `(v_y)_{y ≠ x}` on `DeletedPotential Λ x` under a joint potential law `P`. -/
noncomputable def deletedMarginalLaw (P : Measure (Λ → ℝ)) (x : Λ) :
    Measure (DeletedPotential Λ x) :=
  (splitPotentialLaw P x).fst

theorem deletedMarginalLaw_def (P : Measure (Λ → ℝ)) (x : Λ) :
    deletedMarginalLaw P x = (splitPotentialLaw P x).fst := by rfl

instance instIsFiniteMeasureDeletedMarginalLaw (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ) :
    IsFiniteMeasure (deletedMarginalLaw P x) := by
  rw [deletedMarginalLaw_def]; infer_instance

instance instIsProbabilityMeasureDeletedMarginalLaw (P : Measure (Λ → ℝ)) [IsProbabilityMeasure P]
    (x : Λ) : IsProbabilityMeasure (deletedMarginalLaw P x) := by
  rw [deletedMarginalLaw_def]; infer_instance

/-- Regular conditional law of `v_x` given `(v_y)_{y ≠ x}` under a finite potential law `P`. -/
noncomputable def condSiteKernel (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ) :
    Kernel (DeletedPotential Λ x) ℝ :=
  (splitPotentialLaw P x).condKernel

theorem condSiteKernel_def (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ) :
    condSiteKernel P x = (splitPotentialLaw P x).condKernel := by rfl

instance instIsMarkovKernelCondSiteKernel (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ) :
    IsMarkovKernel (condSiteKernel P x) := by
  rw [condSiteKernel_def]; infer_instance

private lemma map_measurableEquivExtendPotential_splitPotentialLaw (P : Measure (Λ → ℝ)) (x : Λ) :
    (splitPotentialLaw P x).map (measurableEquivExtendPotential x) = P := by
  rw [splitPotentialLaw_def, Measure.map_map (measurableEquivExtendPotential x).measurable
    (measurableEquivExtendPotential x).symm.measurable]
  have hid : (measurableEquivExtendPotential x) ∘ (measurableEquivExtendPotential x).symm = id :=
    funext (measurableEquivExtendPotential x).apply_symm_apply
  rw [hid, Measure.map_id]

private lemma lintegral_eq_lintegral_condSiteKernel (P : Measure (Λ → ℝ)) [IsFiniteMeasure P]
    (x : Λ) {f : (Λ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂P =
      ∫⁻ w, ∫⁻ t, f (extendPotential w t) ∂condSiteKernel P x w ∂deletedMarginalLaw P x := by
  have hfm : Measurable (fun p : DeletedPotential Λ x × ℝ ↦
      f (measurableEquivExtendPotential x p)) :=
    hf.comp (measurableEquivExtendPotential x).measurable
  conv_lhs => rw [← map_measurableEquivExtendPotential_splitPotentialLaw P x]
  rw [lintegral_map hf (measurableEquivExtendPotential x).measurable,
    ← (splitPotentialLaw P x).disintegrate (splitPotentialLaw P x).condKernel,
    Measure.lintegral_compProd hfm]
  simp only [measurableEquivExtendPotential_apply, deletedMarginalLaw_def, condSiteKernel_def]

private lemma ae_iff_ae_condSiteKernel (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ)
    {Q : (Λ → ℝ) → Prop} (hQ : MeasurableSet {v : Λ → ℝ | Q v}) :
    (∀ᵐ v ∂P, Q v) ↔
      ∀ᵐ w ∂deletedMarginalLaw P x, ∀ᵐ t ∂condSiteKernel P x w, Q (extendPotential w t) := by
  conv_lhs => rw [← map_measurableEquivExtendPotential_splitPotentialLaw P x]
  rw [ae_map_iff (measurableEquivExtendPotential x).measurable.aemeasurable hQ,
    ← (splitPotentialLaw P x).disintegrate (splitPotentialLaw P x).condKernel,
    ← deletedMarginalLaw_def, ← condSiteKernel_def]
  exact (Measure.ae_compProd_iff (μ := deletedMarginalLaw P x) (κ := condSiteKernel P x)
    (hQ.preimage (measurableEquivExtendPotential x).measurable)).trans
    (by simp only [Set.mem_ofPred_eq, measurableEquivExtendPotential_apply])

variable [Fintype Λ]

/-- Conditional Lebesgue density weight `(dP(v_{x*} | (v_y)_{y ≠ x*}) / dv_{x*})(v_{x*})` on
`Omega Λ` for a general finite potential law `P`. -/
noncomputable def condRnWeight (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (ω : Omega Λ) : ℝ≥0∞ :=
  kernelLebRnDeriv (condSiteKernel P ω.2.2.2) (fun y ↦ ω.1 y.1) (ω.1 ω.2.2.2)

theorem condRnWeight_def (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (ω : Omega Λ) :
    condRnWeight P ω = Kernel.rnDeriv (condSiteKernel P ω.2.2.2)
      (Kernel.const (DeletedPotential Λ ω.2.2.2)
        (volume.restrict (Set.Ico (⌊ω.1 ω.2.2.2⌋ : ℝ) ((⌊ω.1 ω.2.2.2⌋ : ℝ) + 1))))
      (fun y ↦ ω.1 y.1) (ω.1 ω.2.2.2) := by rfl

@[simp, grind =] theorem condRnWeight_mk (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (v : Λ → ℝ)
    (lam : Set.Icc (0 : ℝ) 1) (φ : UnitSphere Λ) (xStar : Λ) :
    condRnWeight P (v, lam, φ, xStar) = Kernel.rnDeriv (condSiteKernel P xStar)
      (Kernel.const (DeletedPotential Λ xStar)
        (volume.restrict (Set.Ico (⌊v xStar⌋ : ℝ) ((⌊v xStar⌋ : ℝ) + 1))))
      (fun y ↦ v y.1) (v xStar) := by rfl

private lemma condRnWeight_eq_kernelLebRnDeriv (P : Measure (Λ → ℝ)) [IsFiniteMeasure P]
    (ω : Omega Λ) :
    condRnWeight P ω =
      kernelLebRnDeriv (condSiteKernel P ω.2.2.2) (fun y ↦ ω.1 y.1) (ω.1 ω.2.2.2) := by rfl

@[fun_prop] theorem measurable_condRnWeight [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]
    (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] : Measurable (condRnWeight P) := by
  rw [funext (condRnWeight_eq_kernelLebRnDeriv P)]
  have heval : Measurable (fun q : (Λ → ℝ) × Λ ↦
      kernelLebRnDeriv (condSiteKernel P q.2) (fun y ↦ q.1 y.1) (q.1 q.2)) :=
    measurable_from_prod_countable_left fun x ↦
      (measurable_kernelLebRnDeriv (condSiteKernel P x)).comp
        ((measurable_pi_iff.mpr fun y ↦ measurable_pi_apply y.1).prodMk (measurable_pi_apply x))
  exact heval.comp
    (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- For every site `x` and off-site configuration `w`,
`t ↦ condRnWeight P (extendPotential w t, …)` agrees `volume`-a.e. with
`(condSiteKernel P x w).rnDeriv volume`. -/
theorem condRnWeight_ae_eq_rnDeriv (P : Measure (Λ → ℝ)) [IsFiniteMeasure P] (x : Λ)
    (w : DeletedPotential Λ x) (lam : Set.Icc (0 : ℝ) 1) (φ : UnitSphere Λ) :
    (fun t : ℝ ↦ condRnWeight P (extendPotential w t, lam, φ, x)) =ᵐ[volume]
      (condSiteKernel P x w).rnDeriv volume := by
  have heq : (fun t : ℝ ↦ condRnWeight P (extendPotential w t, lam, φ, x)) =
      kernelLebRnDeriv (condSiteKernel P x) w := by
    funext t
    rw [condRnWeight_eq_kernelLebRnDeriv]
    simp only [extendPotential_self]
    congr 1; funext y; exact extendPotential_ne w t y.2
  rw [heq]
  exact kernelLebRnDeriv_ae_eq_rnDeriv (condSiteKernel P x) w

@[simp] theorem deletedMarginalLaw_pi (ρ : Λ → Measure ℝ) [∀ y, IsProbabilityMeasure (ρ y)]
    (x : Λ) : deletedMarginalLaw (Measure.pi ρ) x = deletedLaw ρ x := by
  have hmp : MeasurePreserving (measurableEquivExtendPotential x)
      ((deletedLaw ρ x).prod (ρ x)) (Measure.pi ρ) := by
    rw [funext (measurableEquivExtendPotential_apply x)]
    exact measurePreserving_extendPotential ρ x
  have heq : splitPotentialLaw (Measure.pi ρ) x = (deletedLaw ρ x).prod (ρ x) := by
    rw [splitPotentialLaw_def]; exact (hmp.symm (measurableEquivExtendPotential x)).map_eq
  rw [deletedMarginalLaw_def, heq, Measure.fst_prod]

/-- Under a product potential law `Measure.pi ρ`, the regular conditional kernel
`condSiteKernel (Measure.pi ρ) x` equals the single-site marginal `ρ x` almost everywhere under
`deletedLaw ρ x`. -/
theorem condSiteKernel_pi_ae (ρ : Λ → Measure ℝ) [∀ y, IsProbabilityMeasure (ρ y)] (x : Λ) :
    ∀ᵐ w ∂deletedLaw ρ x, condSiteKernel (Measure.pi ρ) x w = ρ x := by
  have hmp : MeasurePreserving (measurableEquivExtendPotential x)
      ((deletedLaw ρ x).prod (ρ x)) (Measure.pi ρ) := by
    rw [funext (measurableEquivExtendPotential_apply x)]
    exact measurePreserving_extendPotential ρ x
  have hsplit : splitPotentialLaw (Measure.pi ρ) x = (deletedLaw ρ x).prod (ρ x) := by
    rw [splitPotentialLaw_def]; exact (hmp.symm (measurableEquivExtendPotential x)).map_eq
  have hcomp : splitPotentialLaw (Measure.pi ρ) x =
      (splitPotentialLaw (Measure.pi ρ) x).fst ⊗ₘ Kernel.const (DeletedPotential Λ x) (ρ x) := by
    rw [hsplit, Measure.fst_prod, Measure.compProd_const]
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (Kernel.const (DeletedPotential Λ x) (ρ x)) hcomp
  rw [← deletedMarginalLaw_def, deletedMarginalLaw_pi] at hae
  filter_upwards [hae] with w hw
  simpa only [condSiteKernel_def, Kernel.const_apply] using hw.symm

section JointLaws
variable [MeasurableSpace Λ]

private lemma lintegral_finset_sum_measure_local {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ a, f a ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, lintegral_add_measure, ih, Finset.sum_insert hj]

omit [DecidableEq Λ] in
private lemma measurable_omegaPhaseFlip :
    Measurable (fun ω : Omega Λ ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)) :=
  measurable_fst.prodMk <| (measurable_fst.comp measurable_snd).prodMk <|
    (continuous_neg.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))

private noncomputable abbrev mu2JointBranch (T : Matrix Λ Λ ℝ) (xStar : Λ)
    (p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1) : Omega Λ :=
  let B := zeroedMatrix T (extendPotential p.1 0) xStar
  (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
    p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar)

private lemma measurable_mu2JointBranch (T : Matrix Λ Λ ℝ) (xStar : Λ) :
    Measurable (mu2JointBranch T xStar) := by
  let dom := DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1
  have hB : Measurable (fun p : dom ↦ zeroedMatrix T (extendPotential p.1 0) xStar) :=
    (measurable_zeroedMatrix T xStar).comp
      ((measurable_extendPotential xStar).comp
        (measurable_fst.prodMk (measurable_const : Measurable fun _ : dom ↦ (0 : ℝ))))
  have hz : Measurable (fun p : dom ↦ (p.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
  have hx : Measurable (fun _ : dom ↦ xStar) := measurable_const
  exact ((measurable_extendPotential xStar).comp
    (measurable_fst.prodMk ((Matrix.measurable_secularCoupling xStar).comp (hB.prodMk hz)))).prodMk
    (measurable_snd.prodMk (((Matrix.measurable_resolventUnitVec xStar).comp (hB.prodMk hz)).prodMk
      hx))

private noncomputable def mu2JointDet (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) :
    Measure (Omega Λ) :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ xStar : Λ,
    ((deletedMarginalLaw P xStar).prod (volume : Measure unitInterval)).map
      (mu2JointBranch T xStar)

/-- Phase-symmetrized resolvent construction law `μ₂` driven by the deleted-site marginals of a
joint potential law `P`. -/
noncomputable def mu2Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) : Measure (Omega Λ) :=
  (2 : ℝ≥0∞)⁻¹ •
    (mu2JointDet T P + (mu2JointDet T P).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)))

theorem mu2Joint_def (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) :
    mu2Joint T P = (2 : ℝ≥0∞)⁻¹ •
      ((Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ xStar : Λ,
        ((deletedMarginalLaw P xStar).prod (volume : Measure unitInterval)).map
          (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
            let B := zeroedMatrix T (extendPotential p.1 0) xStar
            (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
              p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar)) +
      ((Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ xStar : Λ,
        ((deletedMarginalLaw P xStar).prod (volume : Measure unitInterval)).map
          (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
            let B := zeroedMatrix T (extendPotential p.1 0) xStar
            (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
              p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar))).map
        (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2))) := by rfl

@[simp] theorem mu2Joint_pi (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ y, IsProbabilityMeasure (ρ y)] :
    mu2Joint T (Measure.pi ρ) = mu2 T ρ := by
  rw [mu2Joint_def, mu2_def, mu2Det_def]
  simp only [deletedMarginalLaw_pi]

private lemma lintegral_mu2JointDet (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu2JointDet T P = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ xStar : Λ, ∫⁻ w, ∫⁻ lam,
      f (extendPotential w
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
        lam,
        Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
        xStar) ∂(volume : Measure unitInterval) ∂deletedMarginalLaw P xStar := by
  rw [mu2JointDet, lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure_local]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  have hcomp : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
      f (mu2JointBranch T xStar p)) := hf.comp (measurable_mu2JointBranch T xStar)
  rw [lintegral_map hf (measurable_mu2JointBranch T xStar), lintegral_prod _ hcomp.aemeasurable]

/-- Lebesgue integral expansion of `mu2Joint T P`. -/
theorem lintegral_mu2Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu2Joint T P = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ xStar : Λ, ∫⁻ w, ∫⁻ lam,
      (2 : ℝ≥0∞)⁻¹ *
        (f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar) +
          f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar)) ∂(volume : Measure unitInterval) ∂deletedMarginalLaw P xStar := by
  rw [mu2Joint, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_map hf measurable_omegaPhaseFlip, lintegral_mu2JointDet T P hf]
  have hflip := lintegral_mu2JointDet T P (hf.comp measurable_omegaPhaseFlip)
  simp only [Function.comp_apply] at hflip
  rw [hflip, ← mul_add, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  have hm₁ : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
      f (mu2JointBranch T xStar p)) := hf.comp (measurable_mu2JointBranch T xStar)
  rw [← lintegral_add_left hm₁.lintegral_prod_right', ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun w ↦ ?_
  have hw₁ : Measurable (fun lam : Set.Icc (0 : ℝ) 1 ↦ f (mu2JointBranch T xStar (w, lam))) :=
    hm₁.comp ((measurable_const (a := w)).prodMk measurable_id)
  rw [← lintegral_add_left hw₁, ← lintegral_const_mul' _ _ (by norm_num)]

variable [Nonempty Λ]

instance instIsFiniteMeasureMu2Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    [IsFiniteMeasure P] : IsFiniteMeasure (mu2Joint T P) := by
  rw [isFiniteMeasure_iff, ← lintegral_one, lintegral_mu2Joint T P measurable_const]
  have h2 : (2 : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0∞) + 1) = 1 := by
    rw [← two_mul, mul_one]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [h2, lintegral_const, measure_univ, mul_one, one_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (ENNReal.sum_lt_top.mpr fun xStar _ ↦ measure_lt_top (deletedMarginalLaw P xStar) Set.univ)

private noncomputable abbrev mu1JointBranch (T : Matrix Λ Λ ℝ) (i : Fin (Fintype.card Λ))
    (xStar : Λ) (v : Λ → ℝ) : Omega Λ :=
  (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
    Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)

private lemma measurable_mu1JointBranch (T : Matrix Λ Λ ℝ) (i : Fin (Fintype.card Λ))
    (xStar : Λ) : Measurable (mu1JointBranch T i xStar) :=
  measurable_id.prodMk <| (measurable_clampUnit.comp
    ((Matrix.measurable_symmEigenvalueInc i).comp (measurable_randomMatrix T))).prodMk <|
      (((Matrix.measurable_symmUnitEigenvector i).comp (measurable_randomMatrix T)).prodMk
        (measurable_const : Measurable fun _ : Λ → ℝ ↦ xStar))

omit [MeasurableSpace Λ] in
private lemma measurable_mu1JointWeight (T : Matrix Λ Λ ℝ) (i : Fin (Fintype.card Λ))
    (xStar : Λ) :
    Measurable (fun v : Λ → ℝ ↦ ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
  ENNReal.measurable_ofReal.comp <| (continuous_pow 2).measurable.comp <|
    (((PiLp.continuous_apply 2 _ xStar).comp continuous_subtype_val).measurable.comp
      ((Matrix.measurable_symmUnitEigenvector i).comp (measurable_randomMatrix T)))

private noncomputable def mu1JointDet (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) :
    Measure (Omega Λ) :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
    (P.withDensity fun v ↦ ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)).map
      (mu1JointBranch T i xStar)

/-- Phase-symmetrized random-center law `μ₁` driven by an arbitrary joint potential law `P`. -/
noncomputable def mu1Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) : Measure (Omega Λ) :=
  (2 : ℝ≥0∞)⁻¹ •
    (mu1JointDet T P + (mu1JointDet T P).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)))

theorem mu1Joint_def (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ)) :
    mu1Joint T P = (2 : ℝ≥0∞)⁻¹ •
      ((Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
        (P.withDensity fun v ↦ ENNReal.ofReal
          (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)).map
          (fun v ↦ (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)) +
      ((Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
        (P.withDensity fun v ↦ ENNReal.ofReal
          (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)).map
          (fun v ↦ (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar))).map
        (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2))) := by rfl

@[simp] theorem mu1Joint_pi (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    mu1Joint T (Measure.pi ρ) = mu1 T ρ := by
  rw [mu1Joint_def, mu1_def, mu1Det_def]

private lemma lintegral_mu1JointDet (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1JointDet T P = (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∫⁻ v, ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
        f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
          Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar) * ENNReal.ofReal
            (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)
        ∂P := by
  rw [mu1JointDet, lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure_local]
  have hm : ∀ i xStar, Measurable (fun v : Λ → ℝ ↦ f (mu1JointBranch T i xStar v) *
      ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
    fun i xStar ↦ (hf.comp (measurable_mu1JointBranch T i xStar)).mul
      (measurable_mu1JointWeight T i xStar)
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  rw [lintegral_finset_sum_measurable _ _ fun i _ ↦
    Finset.measurable_sum _ fun xStar _ ↦ hm i xStar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finset_sum_measure_local,
    lintegral_finset_sum_measurable _ _ fun xStar _ ↦ hm i xStar]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  have hfb : Measurable (fun v : Λ → ℝ ↦ f (mu1JointBranch T i xStar v)) :=
    hf.comp (measurable_mu1JointBranch T i xStar)
  rw [lintegral_map hf (measurable_mu1JointBranch T i xStar),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_mu1JointWeight T i xStar) hfb]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- Lebesgue integral expansion of `mu1Joint T P`. -/
theorem lintegral_mu1Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1Joint T P = (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∫⁻ v, ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ, (2 : ℝ≥0∞)⁻¹ *
        (f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar) +
          f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            -Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)) * ENNReal.ofReal
          (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)
        ∂P := by
  rw [mu1Joint, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_map hf measurable_omegaPhaseFlip, lintegral_mu1JointDet T P hf]
  have hflip := lintegral_mu1JointDet T P (hf.comp measurable_omegaPhaseFlip)
  simp only [Function.comp_apply] at hflip
  rw [hflip, ← mul_add, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  have hm1 : Measurable (fun v : Λ → ℝ ↦ ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
      f (mu1JointBranch T i xStar v) * ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun xStar _ ↦
      (hf.comp (measurable_mu1JointBranch T i xStar)).mul (measurable_mu1JointWeight T i xStar)
  rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [add_mul, mul_assoc]

instance instIsProbabilityMeasureMu1Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (mu1Joint T P) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one, lintegral_mu1Joint T P measurable_const]
  have h2 : (2 : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0∞) + 1) = 1 := by
    rw [← two_mul, mul_one]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hsum : ∀ v : Λ → ℝ, (∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ, (2 : ℝ≥0∞)⁻¹ *
      ((1 : ℝ≥0∞) + 1) * ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) =
      (Fintype.card Λ : ℝ≥0∞) := fun v ↦ by
    have hi : ∀ i : Fin (Fintype.card Λ), (∑ xStar : Λ, ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) =
        1 := fun i ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
        Matrix.sum_sq_symmUnitEigenvector, ENNReal.ofReal_one]
    simp [h2, hi]
  simp only [hsum, lintegral_const, measure_univ, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureMu2Joint (T : Matrix Λ Λ ℝ) (P : Measure (Λ → ℝ))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (mu2Joint T P) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one, lintegral_mu2Joint T P measurable_const]
  have h2 : (2 : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0∞) + 1) = 1 := by
    rw [← two_mul, mul_one]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [h2, lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Dependent-potential expectation identity in terms of the conditional single-site Lebesgue
density `(condSiteKernel P xStar w).rnDeriv volume`. -/
theorem lintegral_mu1Joint_eq_lintegral_mu2Joint_condSiteKernel {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {P : Measure (Λ → ℝ)} [IsFiniteMeasure P]
    (hac : ∀ x, ∀ᵐ w ∂deletedMarginalLaw P x, condSiteKernel P x w ≪ volume)
    (hspec : ∀ᵐ v ∂P, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂P, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1Joint T P = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ xStar : Λ, ∫⁻ w, ∫⁻ lam,
      (2 : ℝ≥0∞)⁻¹ *
        (f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar) +
          f (extendPotential w (Matrix.secularCoupling
              (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
            lam,
            -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
            xStar)) *
        (condSiteKernel P xStar w).rnDeriv volume
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ))
      ∂(volume : Measure unitInterval) ∂deletedMarginalLaw P xStar := by
  rw [lintegral_mu1Joint T P hf]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  rw [lintegral_congr fun _ ↦ Finset.sum_comm,
    lintegral_finset_sum_measurable _ _ fun xStar _ ↦ Finset.measurable_sum _ fun i _ ↦
      measurable_symmPairIntegrand T hf i xStar]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  rw [lintegral_eq_lintegral_condSiteKernel P xStar
    (Finset.measurable_sum _ fun i _ ↦ measurable_symmPairIntegrand T hf i xStar)]
  have hspec_x :=
    (ae_iff_ae_condSiteKernel P xStar (measurableSet_spectrum_subset_Icc hT)).mp hspec
  have hsimp_x :=
    (ae_iff_ae_condSiteKernel P xStar (measurableSet_strictMono_symmEigenvalueInc T)).mp hsimple
  refine lintegral_congr_ae ?_
  filter_upwards [hac xStar, hspec_x, hsimp_x] with w hw_ac hw_spec hw_simp
  exact lintegral_modes_eq_lintegral_unitInterval hT xStar w hw_ac hw_spec hw_simp hf

variable [DiscreteMeasurableSpace Λ]

/-- Dependent-potential nonnegative test-function identity:
`∫⁻ ω, f ω ∂mu1Joint T P = ∫⁻ ω, f ω * condRnWeight P ω ∂mu2Joint T P`. -/
theorem lintegral_mu1Joint_eq_lintegral_mu2Joint_condRnWeight {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {P : Measure (Λ → ℝ)} [IsFiniteMeasure P]
    (hac : ∀ x, ∀ᵐ w ∂deletedMarginalLaw P x, condSiteKernel P x w ≪ volume)
    (hspec : ∀ᵐ v ∂P, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂P, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1Joint T P = ∫⁻ ω, f ω * condRnWeight P ω ∂mu2Joint T P := by
  have hfm : Measurable (fun ω ↦ f ω * condRnWeight P ω) := hf.mul (measurable_condRnWeight P)
  rw [lintegral_mu1Joint_eq_lintegral_mu2Joint_condSiteKernel hT hac hspec hsimple hf,
    lintegral_mu2Joint T P hfm]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  refine lintegral_congr fun w ↦ ?_
  let B := zeroedMatrix T (extendPotential w 0) xStar
  have hB : B.IsSymm := isSymm_zeroedMatrix hT (extendPotential w 0) xStar
  have hdens_ae : ∀ᵐ z ∂volume,
      (condSiteKernel P xStar w).rnDeriv volume (Matrix.secularCoupling B xStar z) =
        kernelLebRnDeriv (condSiteKernel P xStar) w (Matrix.secularCoupling B xStar z) := by
    have h0 : volume {t : ℝ | ¬ (condSiteKernel P xStar w).rnDeriv volume t =
        kernelLebRnDeriv (condSiteKernel P xStar) w t} = 0 :=
      ae_iff.mp (kernelLebRnDeriv_ae_eq_rnDeriv (condSiteKernel P xStar) w).symm
    exact ae_iff.mpr (hB.volume_preimage_secularCoupling_eq_zero xStar h0)
  have hae_u : ∀ᵐ lam : Set.Icc (0 : ℝ) 1 ∂(volume : Measure unitInterval),
      (condSiteKernel P xStar w).rnDeriv volume (Matrix.secularCoupling B xStar (lam : ℝ)) =
        kernelLebRnDeriv (condSiteKernel P xStar) w
          (Matrix.secularCoupling B xStar (lam : ℝ)) := by
    rw [ae_iff, unitInterval.volume_apply]
    exact measure_mono_null (by rintro z ⟨lam, hlam, rfl⟩; exact hlam) (ae_iff.mp hdens_ae)
  refine lintegral_congr_ae ?_
  filter_upwards [hae_u] with lam hz_eq
  have hcw : ∀ φ : UnitSphere Λ,
      condRnWeight P (extendPotential w (Matrix.secularCoupling B xStar (lam : ℝ)),
        lam, φ, xStar) =
      kernelLebRnDeriv (condSiteKernel P xStar) w
        (Matrix.secularCoupling B xStar (lam : ℝ)) := fun φ ↦ by
    rw [condRnWeight_eq_kernelLebRnDeriv]
    simp only [extendPotential_self]
    congr 1; funext y; exact extendPotential_ne w _ y.2
  simp only [B, hz_eq, hcw, add_mul, mul_assoc]

/-- Measure-density identity `mu1Joint T P = (mu2Joint T P).withDensity (condRnWeight P)` for
general dependent potentials with a.e. absolutely continuous conditional single-site laws. -/
theorem mu1Joint_eq_withDensity_mu2Joint {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {P : Measure (Λ → ℝ)} [IsFiniteMeasure P]
    (hac : ∀ x, ∀ᵐ w ∂deletedMarginalLaw P x, condSiteKernel P x w ≪ volume)
    (hspec : ∀ᵐ v ∂P, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂P, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    mu1Joint T P = (mu2Joint T P).withDensity (condRnWeight P) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs,
    lintegral_mu1Joint_eq_lintegral_mu2Joint_condRnWeight hT hac hspec hsimple
      (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

/-- Conditional Radon–Nikodym theorem for dependent potentials:
`(dμ₁ / dμ₂)(V, λ, φ, x*) = condRnWeight P (V, λ, φ, x*)` a.e. under `mu2Joint T P`. -/
theorem rnDeriv_mu1Joint_mu2Joint {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {P : Measure (Λ → ℝ)} [IsFiniteMeasure P]
    (hac : ∀ x, ∀ᵐ w ∂deletedMarginalLaw P x, condSiteKernel P x w ≪ volume)
    (hspec : ∀ᵐ v ∂P, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂P, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    (mu1Joint T P).rnDeriv (mu2Joint T P) =ᵐ[mu2Joint T P] condRnWeight P := by
  rw [mu1Joint_eq_withDensity_mu2Joint hT hac hspec hsimple]
  exact Measure.rnDeriv_withDensity (mu2Joint T P) (measurable_condRnWeight P)

end JointLaws
end DependentPotentials

end Papers.arxiv_2406_07035
