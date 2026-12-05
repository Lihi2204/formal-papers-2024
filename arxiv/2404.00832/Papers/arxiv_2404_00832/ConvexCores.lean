module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v1), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Papers.arxiv_2404_00832.FaceGenerated
public import Papers.arxiv_2404_00832.NovelFaces
public import Papers.arxiv_2404_00832.ProbabilityMeasures
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Tactic.Linarith

/-!
# Convex Cores of Borel Probability Measures on Euclidean Space

This module formalizes Section 10 (`\label{sec:example-convex-cores}`) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v1`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2404.00832».convexCore`: the convex core $\mathrm{cc}(\mu)$ of a Borel
  probability measure $\mu$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2404.00832».HasMean` and `Papers.«arxiv-2404.00832».probMean`: integrability and
  mean $m(\mu) = \int x\,d\mu(x)$.
- `Papers.«arxiv-2404.00832».convexCore_eq_image_probMean` and
  `Papers.«arxiv-2404.00832».exists_bounded_rnDeriv_probMean_eq`
  (Theorem (Csiszár and Matúš), `\label{thm:csiszar-matus}`): $\mathrm{cc}(\mu)$ is the image
  under $m$ of all probability measures $\nu \ll \mu$ having a mean, and every point in
  $\mathrm{cc}(\mu)$ is the mean of a probability measure $\nu \ll \mu$ with $\mu$-a.e. bounded
  Radon–Nikodym derivative.
- `Papers.«arxiv-2404.00832».convexCore_eq_probMean_faceGen` and
  `Papers.«arxiv-2404.00832».rai_convexCore_eq` (Corollary `\label{cor:csiszar-matus}`):
  $\mathrm{cc}(\mu) = m(F_{\mathcal{P}}(\mu))$ and $\mathrm{rai}(\mathrm{cc}(\mu)) =
  m(\mathrm{rai}(F_{\mathcal{P}}(\mu)))$ together with the two-sided Radon–Nikodym
  characterization.
-/

public section

noncomputable section

open Set MeasureTheory AffineSubspace Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2404_00832

section ConvexCores

/-! ### Convex core and mean of a probability measure -/

/-- The *convex core* $\mathrm{cc}(\mu)$ of a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)`, defined as the intersection of all measurable convex subsets of
full `μ`-measure. -/
@[expose] def convexCore {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ (C : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet C) (_ : Convex ℝ C)
    (_ : (μ : Measure (EuclideanSpace ℝ (Fin d))).real C = 1), C

theorem convexCore_def {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    convexCore μ = ⋂ (C : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet C)
      (_ : Convex ℝ C) (_ : (μ : Measure (EuclideanSpace ℝ (Fin d))).real C = 1), C := rfl

@[simp]
theorem mem_convexCore_iff {d : ℕ} {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ convexCore μ ↔
      ∀ (C : Set (EuclideanSpace ℝ (Fin d))),
        MeasurableSet C → Convex ℝ C →
        (μ : Measure (EuclideanSpace ℝ (Fin d))).real C = 1 → x ∈ C := by
  simp [convexCore_def]

/-- The convex core of any probability measure on `EuclideanSpace ℝ (Fin d)` is convex. -/
theorem convex_convexCore {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (convexCore μ) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun hC ↦ convex_iInter fun _ ↦ hC

/-- A Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)` *has a mean* if the identity
function is Bochner-integrable with respect to `μ`. -/
@[expose] def HasMean {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  Integrable id (μ : Measure (EuclideanSpace ℝ (Fin d)))

theorem hasMean_def {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    HasMean μ ↔ Integrable id (μ : Measure (EuclideanSpace ℝ (Fin d))) := Iff.rfl

/-- The *mean* $m(\mu) = \int x\,d\mu(x)$ of a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def probMean {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))

theorem probMean_def {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    probMean μ = ∫ x, x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := rfl

/-- The mean is affine under convex combinations of probability measures with means. -/
theorem probMean_convexCombo {d : ℕ}
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasMean μ) (hν : HasMean ν) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    HasMean (⟨a.toNNReal • (μ : Measure (EuclideanSpace ℝ (Fin d))) +
          b.toNNReal • (ν : Measure (EuclideanSpace ℝ (Fin d))),
        isProbabilityMeasure_convexCombo μ ν ha hb hab⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∧
      probMean (⟨a.toNNReal • (μ : Measure (EuclideanSpace ℝ (Fin d))) +
            b.toNNReal • (ν : Measure (EuclideanSpace ℝ (Fin d))),
          isProbabilityMeasure_convexCombo μ ν ha hb hab⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
        a • probMean μ + b • probMean ν := by
  have h1 : Integrable (fun x ↦ x) (a.toNNReal • (μ : Measure (EuclideanSpace ℝ (Fin d)))) :=
    hμ.smul_measure ENNReal.coe_ne_top
  have h2 : Integrable (fun x ↦ x) (b.toNNReal • (ν : Measure (EuclideanSpace ℝ (Fin d)))) :=
    hν.smul_measure ENNReal.coe_ne_top
  refine ⟨h1.add_measure h2, ?_⟩
  change ∫ x, x ∂(a.toNNReal • (μ : Measure (EuclideanSpace ℝ (Fin d))) +
      b.toNNReal • (ν : Measure (EuclideanSpace ℝ (Fin d)))) =
    a • ∫ x, x ∂(μ : Measure _) + b • ∫ x, x ∂(ν : Measure _)
  rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

/-! ### Measure-theoretic and Hahn–Banach helpers -/

private abbrev HasBoundedRnDeriv {d : ℕ}
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  (ν : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
      (μ : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∃ c : ℝ, ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))),
      ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv
        (μ : Measure (EuclideanSpace ℝ (Fin d))) x).toReal ≤ c

private lemma measure_compl_eq_zero_of_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {S : Set Ω} (hSm : MeasurableSet S)
    (hS1 : (μ : Measure Ω).real S = 1) : (μ : Measure Ω) Sᶜ = 0 := by
  have hS : (μ : Measure Ω) S = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← measureReal_def, hS1, ENNReal.ofReal_one]
  have huniv := measure_add_measure_compl hSm (μ := (μ : Measure Ω))
  rw [hS, measure_univ] at huniv
  exact WithTop.add_left_cancel ENNReal.one_ne_top (huniv.trans (add_zero 1).symm)

private lemma measureReal_eq_one_of_measure_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) {S : Set Ω} (hSm : MeasurableSet S)
    (hSc : (μ : Measure Ω) Sᶜ = 0) : (μ : Measure Ω).real S = 1 := by
  have huniv := measure_add_measure_compl hSm (μ := (μ : Measure Ω))
  rw [hSc, add_zero, measure_univ] at huniv
  simp [measureReal_def, huniv]

private lemma hasMean_of_hasBoundedRnDeriv {d : ℕ}
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ)
    (hbd : HasBoundedRnDeriv μ ν) : HasMean ν := by
  obtain ⟨hνμ, c, hc⟩ := hbd
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hdens : (μ : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv (μ : Measure (EuclideanSpace ℝ (Fin d)))) =
      (ν : Measure (EuclideanSpace ℝ (Fin d))) :=
    Measure.withDensity_rnDeriv_eq (ν : Measure (EuclideanSpace ℝ (Fin d)))
      (μ : Measure (EuclideanSpace ℝ (Fin d))) hνμ
  rw [← hdens, lintegral_withDensity_eq_lintegral_mul₀
    (Measure.measurable_rnDeriv _ _).aemeasurable measurable_id.eNorm.aemeasurable]
  have hle : ∫⁻ x, ((ν : Measure _).rnDeriv (μ : Measure _) x) * ‖id x‖ₑ
      ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ∫⁻ x, ENNReal.ofReal (max c 0) * ‖id x‖ₑ
        ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hc, Measure.rnDeriv_lt_top (ν : Measure _)
      (μ : Measure (EuclideanSpace ℝ (Fin d)))] with x hxc hxtop
    have h1 : (ν : Measure _).rnDeriv (μ : Measure _) x ≤ ENNReal.ofReal (max c 0) := by
      rw [← ENNReal.ofReal_toReal hxtop.ne]
      exact ENNReal.ofReal_le_ofReal (hxc.trans (le_max_left c 0))
    exact mul_le_mul_of_nonneg_right h1 zero_le
  refine hle.trans_lt ?_
  rw [lintegral_const_mul _ measurable_id.eNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2

private lemma convex_hyperplane_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | f x = c} := by
  intro x hx y hy a b _ _ hab
  change f (a • x + b • y) = c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]

private lemma convex_halfSpace_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | f x < c} := by
  intro x hx y hy a b ha hb hab
  change f (a • x + b • y) < c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hx
    · have h1 : a * f x < a * c := mul_lt_mul_of_pos_left hx hapos
      have h2 : b * f y < b * c := mul_lt_mul_of_pos_left hy hbpos
      have h3 : a * c + b * c = c := by linear_combination c * hab
      linarith

private lemma exists_dual_separating_point_notMem_convex {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {a : EuclideanSpace ℝ (Fin d)} (haL : a ∈ (affineSpan ℝ K : Set _)) (haK : a ∉ K) :
    ∃ (f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (w₁ : (affineSpan ℝ K).direction),
      (∀ y ∈ K, f a ≤ f y) ∧ 0 < f (w₁ : EuclideanSpace ℝ (Fin d)) := by
  let L := affineSpan ℝ K
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := L.direction
  let toW : L → W := fun y ↦ ⟨(y : _) - a, AffineSubspace.vsub_mem_direction y.2 haL⟩
  let ofW : W → L := fun w ↦ ⟨a + (w : _), by
    simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction w.2 haL⟩
  have h_left : Function.LeftInverse ofW toW := fun y ↦ Subtype.ext (by simp [toW, ofW])
  have h_right : Function.RightInverse ofW toW := fun w ↦ Subtype.ext (by simp [toW, ofW])
  have h_cont_ofW : Continuous ofW :=
    Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  let K_sub : Set L := (↑) ⁻¹' K
  let K₀ : Set W := ofW ⁻¹' K_sub
  have hK₀_conv : Convex ℝ K₀ := by
    intro u hu v hv t₁ t₂ ht₁ ht₂ ht12
    change a + (t₁ • (u : EuclideanSpace ℝ (Fin d)) + t₂ • (v : EuclideanSpace ℝ (Fin d))) ∈ K
    have hcomb : a + (t₁ • (u : EuclideanSpace ℝ (Fin d)) + t₂ • (v : EuclideanSpace ℝ (Fin d))) =
        t₁ • (a + (u : EuclideanSpace ℝ (Fin d))) + t₂ • (a + (v : EuclideanSpace ℝ (Fin d))) := by
      have ht1' : t₁ = 1 - t₂ := by linarith
      simp only [ht1', sub_smul, one_smul, smul_add]
      abel
    rw [hcomb]
    exact hK_conv hu hv ht₁ ht₂ ht12
  have hK_int_ne : (interior K_sub).Nonempty := by
    obtain ⟨_, ⟨y, hyK, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hK_conv hK_ne
    exact ⟨y, hyK⟩
  have hK₀_int_ne : (interior K₀).Nonempty := by
    obtain ⟨y, hy⟩ := hK_int_ne
    refine ⟨toW y, ?_⟩
    have hsub : ofW ⁻¹' interior K_sub ⊆ interior K₀ :=
      interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage h_cont_ofW)
    exact hsub (by simpa [h_left y] using hy)
  have h0_notMem : (0 : W) ∉ interior K₀ := by
    intro h0
    have hmem : (0 : W) ∈ K₀ := interior_subset h0
    change a + (0 : EuclideanSpace ℝ (Fin d)) ∈ K at hmem
    rw [add_zero] at hmem
    exact haK hmem
  obtain ⟨g, hg⟩ :=
    geometric_hahn_banach_point_open hK₀_conv.interior isOpen_interior h0_notMem
  rw [map_zero] at hg
  have hg_nonneg : ∀ w ∈ K₀, 0 ≤ g w := by
    intro w hw
    have hcl : w ∈ closure (interior K₀) := by
      rw [hK₀_conv.closure_interior_eq_closure_of_nonempty_interior hK₀_int_ne]
      exact subset_closure hw
    exact closure_minimal (fun z hz ↦ le_of_lt (hg z hz))
      (isClosed_Ici.preimage g.continuous) hcl
  obtain ⟨f, hf_ext⟩ := StrongDual.exists_extension W g
  obtain ⟨w₁, hw₁⟩ := hK₀_int_ne
  refine ⟨f, w₁, fun y hyK ↦ ?_, ?_⟩
  · have hyL : y ∈ (L : Set (EuclideanSpace ℝ (Fin d))) := subset_affineSpan ℝ K hyK
    let w : W := ⟨y - a, AffineSubspace.vsub_mem_direction hyL haL⟩
    have hwK₀ : w ∈ K₀ := by
      change a + (y - a) ∈ K
      rwa [add_sub_cancel]
    have h0le : 0 ≤ f (w : EuclideanSpace ℝ (Fin d)) := by
      rw [hf_ext w]
      exact hg_nonneg w hwK₀
    simp only [w, map_sub] at h0le
    linarith
  · rw [hf_ext w₁]
    exact hg w₁ hw₁

private lemma integral_mem_of_convex_measureReal_eq_one :
    ∀ (k d : ℕ) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (_ : HasMean ν)
      (C : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet C) (_ : Convex ℝ C)
      (_ : (ν : Measure (EuclideanSpace ℝ (Fin d))).real C = 1)
      (_ : Module.finrank ℝ (affineSpan ℝ C).direction ≤ k),
      probMean ν ∈ C
  | k, d, ν, hν, C, hCm, hC, hC1, hk => by
    have hCne : C.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hC1
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := affineSpan ℝ C
    have hνCc : (ν : Measure _) Cᶜ = 0 := measure_compl_eq_zero_of_measureReal_eq_one ν hCm hC1
    have hint_f : ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin d)),
        Integrable (fun x ↦ f x) (ν : Measure _) := fun f ↦ f.integrable_comp hν
    have hmeanS : probMean ν ∈ (S : Set (EuclideanSpace ℝ (Fin d))) := by
      by_contra hnotS
      obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
        geometric_hahn_banach_point_closed S.convex S.isClosed_of_finiteDimensional hnotS
      have hae : ∀ᵐ x ∂(ν : Measure _), u ≤ f x := by
        rw [ae_iff]
        exact measure_mono_null
          (show {x | ¬u ≤ f x} ⊆ Cᶜ from
            fun x hx hxC ↦ hx (le_of_lt (hfu_gt x (subset_affineSpan ℝ C hxC))))
          hνCc
      have hmono := integral_mono_ae (integrable_const u) (hint_f f) hae
      have hcomm : ∫ x, f x ∂(ν : Measure _) = f (probMean ν) :=
        ContinuousLinearMap.integral_comp_comm f hν
      rw [integral_const, hcomm] at hmono
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
      linarith
    by_cases hmemC : probMean ν ∈ C
    · exact hmemC
    · exfalso
      obtain ⟨f, w₁, hf_ge, hw₁_pos⟩ :=
        exists_dual_separating_point_notMem_convex hC hCne hmeanS hmemC
      have hae_nonneg : ∀ᵐ x ∂(ν : Measure _), 0 ≤ f x - f (probMean ν) := by
        rw [ae_iff]
        exact measure_mono_null
          (show {x | ¬0 ≤ f x - f (probMean ν)} ⊆ Cᶜ from
            fun x hx hxC ↦ hx (sub_nonneg.mpr (hf_ge x hxC))) hνCc
      have hint_diff : Integrable (fun x ↦ f x - f (probMean ν)) (ν : Measure _) :=
        (hint_f f).sub (integrable_const _)
      have hint_zero : ∫ x, (f x - f (probMean ν)) ∂(ν : Measure _) = 0 := by
        have hcomm : ∫ x, f x ∂(ν : Measure _) = f (probMean ν) :=
          ContinuousLinearMap.integral_comp_comm f hν
        rw [integral_sub (hint_f f) (integrable_const _), hcomm, integral_const]
        simp
      have hae_eq : ∀ᵐ x ∂(ν : Measure _), f x = f (probMean ν) := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_diff).mp hint_zero]
          with x hx
        exact sub_eq_zero.mp hx
      let H : Set (EuclideanSpace ℝ (Fin d)) := {x | f x = f (probMean ν)}
      have hHm : MeasurableSet H := (isClosed_eq f.continuous continuous_const).measurableSet
      let C' : Set (EuclideanSpace ℝ (Fin d)) := C ∩ H
      have hC'1 : (ν : Measure _).real C' = 1 := by
        refine measureReal_eq_one_of_measure_compl_eq_zero ν (hCm.inter hHm) ?_
        rw [Set.compl_inter]
        exact measure_union_null hνCc (ae_iff.mp hae_eq)
      have hdir_lt : (affineSpan ℝ C').direction < S.direction := by
        refine lt_of_le_of_ne (AffineSubspace.direction_le (affineSpan_mono ℝ inter_subset_left))
          fun heq ↦ ?_
        have hw₁_dir : (w₁ : EuclideanSpace ℝ (Fin d)) ∈ (affineSpan ℝ C').direction := by
          rw [heq]
          exact w₁.2
        have hker : (affineSpan ℝ C').direction ≤ LinearMap.ker f.toLinearMap := by
          rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change f (x - y) = 0
          rw [map_sub]
          exact sub_eq_zero.mpr (hx.2.trans hy.2.symm)
        have hf_zero : f (w₁ : EuclideanSpace ℝ (Fin d)) = 0 := hker hw₁_dir
        linarith
      have hfin := Submodule.finrank_lt_finrank_of_lt hdir_lt
      obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero
        (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hfin))
      rw [hk_eq] at hfin
      have hk_lt : k' < k := Nat.lt_of_succ_le (hk_eq ▸ hk)
      have hk' : Module.finrank ℝ (affineSpan ℝ C').direction ≤ k' := Nat.lt_succ_iff.mp hfin
      exact hmemC (integral_mem_of_convex_measureReal_eq_one k' d ν hν C'
        (hCm.inter hHm) (hC.inter (convex_hyperplane_eq f.toLinearMap _)) hC'1 hk').1
termination_by k => k

/-! ### Conditional probability measures and bounded Radon–Nikodym sets -/

private lemma self_hasBoundedRnDeriv {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : HasBoundedRnDeriv μ μ := by
  refine ⟨Measure.AbsolutelyContinuous.rfl, 1, ?_⟩
  filter_upwards [Measure.rnDeriv_self (μ : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
  simp [hx]

private lemma convex_image_probMean_hasBoundedRnDeriv {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    Convex ℝ (probMean '' {ν | HasBoundedRnDeriv μ ν}) := by
  rintro _ ⟨ν₁, hbd₁, rfl⟩ _ ⟨ν₂, hbd₂, rfl⟩ a b ha hb hab
  obtain ⟨_, hη_mean⟩ := probMean_convexCombo ν₁ ν₂
    (hasMean_of_hasBoundedRnDeriv hμ hbd₁) (hasMean_of_hasBoundedRnDeriv hμ hbd₂) ha hb hab
  let η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨a.toNNReal • (ν₁ : Measure _) + b.toNNReal • (ν₂ : Measure _),
      isProbabilityMeasure_convexCombo ν₁ ν₂ ha hb hab⟩
  refine ⟨η, ?_, hη_mean⟩
  obtain ⟨hν₁μ, c₁, hc₁⟩ := hbd₁
  obtain ⟨hν₂μ, c₂, hc₂⟩ := hbd₂
  obtain ⟨d₁, _, hle₁⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ ν₁).mpr
    ⟨hν₁μ, max c₁ 1, le_max_right _ _, hc₁.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
  obtain ⟨d₂, _, hle₂⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ ν₂).mpr
    ⟨hν₂μ, max c₂ 1, le_max_right _ _, hc₂.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
  obtain ⟨hημ, d', _, hd'⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ η).mp
    ⟨max (a * d₁ + b * d₂) 1, le_max_right _ _, fun A hA ↦ by
      have hcomb := congrArg (fun s : SignedMeasure _ ↦ s A)
        (probToSignedMeasure_convexCombo ν₁ ν₂ ha hb hab)
      change (a • probToSignedMeasure ν₁ + b • probToSignedMeasure ν₂) A =
        (probToSignedMeasure η) A at hcomb
      simp only [_root_.add_apply, _root_.smul_apply, probToSignedMeasure_apply _ hA,
        smul_eq_mul] at hcomb
      rw [← hcomb]
      calc
        a * (ν₁ : Measure _).real A + b * (ν₂ : Measure _).real A
          ≤ a * (d₁ * (μ : Measure _).real A) + b * (d₂ * (μ : Measure _).real A) :=
            add_le_add (mul_le_mul_of_nonneg_left (hle₁ A hA) ha)
              (mul_le_mul_of_nonneg_left (hle₂ A hA) hb)
        _ = (a * d₁ + b * d₂) * (μ : Measure _).real A := by ring
        _ ≤ max (a * d₁ + b * d₂) 1 * (μ : Measure _).real A :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg⟩
  exact ⟨hημ, d', hd'⟩

private def condProb {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_pos : 0 < (μ : Measure (EuclideanSpace ℝ (Fin d))).real S) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  let r : ℝ := ((μ : Measure (EuclideanSpace ℝ (Fin d))).real S)⁻¹
  ⟨r.toNNReal • (μ : Measure (EuclideanSpace ℝ (Fin d))).restrict S, ⟨by
    have hr : 0 < r := inv_pos.mpr hS_pos
    simp only [_root_.smul_apply, Measure.restrict_apply_univ, ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ S), ← measureReal_def,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hr.le, ← ENNReal.ofReal_mul hr.le,
      inv_mul_cancel₀ hS_pos.ne', ENNReal.ofReal_one]⟩⟩

private lemma condProb_hasBoundedRnDeriv {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_pos : 0 < (μ : Measure (EuclideanSpace ℝ (Fin d))).real S) :
    HasBoundedRnDeriv μ (condProb μ hS_pos) := by
  let r : ℝ := ((μ : Measure (EuclideanSpace ℝ (Fin d))).real S)⁻¹
  have hr : 0 < r := inv_pos.mpr hS_pos
  obtain ⟨hac, c, _, hc⟩ :=
    (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ (condProb μ hS_pos)).mp
    ⟨max r 1, le_max_right _ _, fun A hA ↦ by
      have hreal : (condProb μ hS_pos : Measure _).real A =
          r * (μ : Measure _).real (A ∩ S) := by
        simp only [condProb, ProbabilityMeasure.coe_mk, measureReal_def, _root_.smul_apply,
          ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
          Measure.restrict_apply hA]
        rw [Real.coe_toNNReal (((μ : Measure _) S).toReal⁻¹)
          (inv_nonneg.mpr ENNReal.toReal_nonneg)]
        rfl
      rw [hreal]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg).trans
        (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (measure_ne_top _ A) (measure_mono inter_subset_left))
          (le_trans hr.le (le_max_left _ _)))⟩
  exact ⟨hac, c, hc⟩

private lemma condProb_measureReal_eq_one {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S)
    (hS_pos : 0 < (μ : Measure (EuclideanSpace ℝ (Fin d))).real S) :
    (condProb μ hS_pos : Measure (EuclideanSpace ℝ (Fin d))).real S = 1 := by
  let r : ℝ := ((μ : Measure (EuclideanSpace ℝ (Fin d))).real S)⁻¹
  have hr : 0 < r := inv_pos.mpr hS_pos
  have hreal : (condProb μ hS_pos : Measure _).real S = r * (μ : Measure _).real (S ∩ S) := by
    simp only [condProb, ProbabilityMeasure.coe_mk, measureReal_def, _root_.smul_apply,
      ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Measure.restrict_apply hSm]
    rw [Real.coe_toNNReal (((μ : Measure _) S).toReal⁻¹)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    rfl
  rw [hreal, inter_self]
  exact inv_mul_cancel₀ hS_pos.ne'

private lemma halfSpace_lt_measure_eq_zero {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ)
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (hfc : ∀ y ∈ probMean '' {ν | HasBoundedRnDeriv μ ν}, c ≤ f y) :
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {x | f x < c} = 0 := by
  by_contra hne0
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | f x < c}
  have hHm : MeasurableSet H := (isOpen_lt f.continuous continuous_const).measurableSet
  have hH_pos : 0 < (μ : Measure _).real H := ENNReal.toReal_pos hne0 (measure_ne_top _ H)
  let ν := condProb μ hH_pos
  have hbd := condProb_hasBoundedRnDeriv μ hH_pos
  have hν_mean : HasMean ν := hasMean_of_hasBoundedRnDeriv hμ hbd
  have hle : c ≤ f (probMean ν) := hfc _ ⟨ν, hbd, rfl⟩
  have hνHc : (ν : Measure _) Hᶜ = 0 :=
    measure_compl_eq_zero_of_measureReal_eq_one ν hHm (condProb_measureReal_eq_one μ hHm hH_pos)
  have hae_nonneg : ∀ᵐ x ∂(ν : Measure _), 0 ≤ c - f x := by
    rw [ae_iff]
    exact measure_mono_null
      (show {x | ¬0 ≤ c - f x} ⊆ Hᶜ from fun x hx hxH ↦ hx (sub_nonneg.mpr (le_of_lt hxH)))
      hνHc
  have hint_f : Integrable (fun x ↦ f x) (ν : Measure _) := f.integrable_comp hν_mean
  have hint_diff : Integrable (fun x ↦ c - f x) (ν : Measure _) :=
    (integrable_const c).sub hint_f
  have hint_eq : ∫ x, (c - f x) ∂(ν : Measure _) = c - f (probMean ν) := by
    have hcomm : ∫ x, f x ∂(ν : Measure _) = f (probMean ν) :=
      ContinuousLinearMap.integral_comp_comm f hν_mean
    rw [integral_sub (integrable_const c) hint_f, integral_const, hcomm]
    simp
  have hae_zero : ∀ᵐ x ∂(ν : Measure _), f x = c := by
    have h0 : ∫ x, (c - f x) ∂(ν : Measure _) = 0 :=
      le_antisymm (by linarith) (integral_nonneg_of_ae hae_nonneg)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_diff).mp h0] with x hx
    exact (sub_eq_zero.mp hx).symm
  have hνH : (ν : Measure _) H = 0 :=
    measure_mono_null (show H ⊆ {x | ¬f x = c} from fun x hx hx0 ↦ ne_of_lt hx hx0)
      (ae_iff.mp hae_zero)
  have hνH1 : (ν : Measure _).real H = 1 := condProb_measureReal_eq_one μ hHm hH_pos
  simp [measureReal_def, hνH] at hνH1

private lemma affineSpan_image_probMean_measureReal_eq_one {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    (μ : Measure (EuclideanSpace ℝ (Fin d))).real
      (affineSpan ℝ (probMean '' {ν | HasBoundedRnDeriv μ ν}) :
        Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  let K := probMean '' {ν | HasBoundedRnDeriv μ ν}
  let L := affineSpan ℝ K
  refine measureReal_eq_one_of_measure_compl_eq_zero μ
    L.isClosed_of_finiteDimensional.measurableSet ?_
  let p : EuclideanSpace ℝ (Fin d) := probMean μ
  have hpL : p ∈ (L : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_affineSpan ℝ K ⟨μ, self_hasBoundedRnDeriv μ, rfl⟩
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := L.direction
  let b := Module.finBasis ℝ Vᗮ
  have hcompl_eq : (L : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
      ⋃ i, ({x | ⟪(b i : EuclideanSpace ℝ (Fin d)), p⟫_ℝ <
          ⟪(b i : EuclideanSpace ℝ (Fin d)), x⟫_ℝ} ∪
        {x | ⟪(b i : EuclideanSpace ℝ (Fin d)), x⟫_ℝ <
          ⟪(b i : EuclideanSpace ℝ (Fin d)), p⟫_ℝ}) := by
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_union, mem_ofPred_eq]
    constructor
    · intro hxL
      have hxV : x - p ∉ V := fun h ↦ hxL (by
        simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction h hpL)
      rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal] at hxV
      push Not at hxV
      obtain ⟨w, hw, hne⟩ := hxV
      have hbi : ∃ i, ⟪(b i : EuclideanSpace ℝ (Fin d)), x - p⟫_ℝ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hwval : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : EuclideanSpace ℝ (Fin d)) := by
          have hsum := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
          rw [Submodule.coe_sum] at hsum
          exact hsum
        apply hne
        rw [hwval, sum_inner]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hall i, mul_zero]
      obtain ⟨i, hi⟩ := hbi
      rw [inner_sub_right, sub_ne_zero] at hi
      exact ⟨i, lt_or_gt_of_ne hi.symm⟩
    · rintro ⟨i, hi⟩ hxL
      have hxV : x - p ∈ V := AffineSubspace.vsub_mem_direction hxL hpL
      have horth := Submodule.inner_right_of_mem_orthogonal hxV (b i).2
      rw [inner_sub_left, sub_eq_zero, real_inner_comm (b i : EuclideanSpace ℝ (Fin d)) x,
        real_inner_comm (b i : EuclideanSpace ℝ (Fin d)) p] at horth
      rcases hi with h | h <;> linarith
  rw [hcompl_eq, measure_iUnion_null_iff]
  intro i
  have horth_eq : ∀ y ∈ K,
      ⟪(b i : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = ⟪(b i : EuclideanSpace ℝ (Fin d)), p⟫_ℝ := by
    intro y hy
    have horth := Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hy) hpL) (b i).2
    rw [vsub_eq_sub, inner_sub_left, sub_eq_zero,
      real_inner_comm (b i : EuclideanSpace ℝ (Fin d)) y,
      real_inner_comm (b i : EuclideanSpace ℝ (Fin d)) p] at horth
    exact horth
  refine measure_union_null ?_ ?_
  · have hpos := halfSpace_lt_measure_eq_zero hμ (-innerSL ℝ (b i : EuclideanSpace ℝ (Fin d)))
      (-⟪(b i : EuclideanSpace ℝ (Fin d)), p⟫_ℝ) (fun y hy ↦ by simp [horth_eq y hy])
    convert hpos using 2
    ext x
    simp
  · exact halfSpace_lt_measure_eq_zero hμ (innerSL ℝ (b i : EuclideanSpace ℝ (Fin d)))
      ⟪(b i : EuclideanSpace ℝ (Fin d)), p⟫_ℝ (fun y hy ↦ by simp [horth_eq y hy])

private lemma notMem_convexCore_of_notMem_image_hasBoundedRnDeriv :
    ∀ (k d : ℕ) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (_ : HasMean μ)
      (a : EuclideanSpace ℝ (Fin d)) (_ : a ∉ probMean '' {ν | HasBoundedRnDeriv μ ν})
      (_ : Module.finrank ℝ (affineSpan ℝ (probMean '' {ν | HasBoundedRnDeriv μ ν})).direction ≤ k),
      a ∉ convexCore μ
  | k, d, μ, hμ, a, haK, hk, hacore => by
    let K := probMean '' {ν | HasBoundedRnDeriv μ ν}
    let L := affineSpan ℝ K
    have hK_conv : Convex ℝ K := convex_image_probMean_hasBoundedRnDeriv hμ
    have hK_ne : K.Nonempty := ⟨probMean μ, μ, self_hasBoundedRnDeriv μ, rfl⟩
    by_cases haL : a ∈ (L : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨f, w₁, hf_ge, hw₁_pos⟩ :=
        exists_dual_separating_point_notMem_convex hK_conv hK_ne haL haK
      have hlt_null : (μ : Measure _) {x | f x < f a} = 0 :=
        halfSpace_lt_measure_eq_zero hμ f (f a) hf_ge
      let Heq : Set (EuclideanSpace ℝ (Fin d)) := {x | f x = f a}
      let Hgt : Set (EuclideanSpace ℝ (Fin d)) := {x | f a < f x}
      have hHeqm : MeasurableSet Heq := (isClosed_eq f.continuous continuous_const).measurableSet
      have hHgtm : MeasurableSet Hgt := (isOpen_lt continuous_const f.continuous).measurableSet
      have hHgt_conv : Convex ℝ Hgt := by
        simpa [Hgt] using convex_halfSpace_lt (-f.toLinearMap) (-f a)
      by_cases hHeq0 : (μ : Measure _) Heq = 0
      · have hHgt1 : (μ : Measure _).real Hgt = 1 := by
          refine measureReal_eq_one_of_measure_compl_eq_zero μ hHgtm ?_
          have hsub : Hgtᶜ ⊆ {x | f x < f a} ∪ Heq := by
            intro x hx
            rcases lt_trichotomy (f x) (f a) with hlt | heq | hgt
            · exact Or.inl hlt
            · exact Or.inr heq
            · exact False.elim (hx hgt)
          exact measure_mono_null hsub (measure_union_null hlt_null hHeq0)
        exact lt_irrefl (f a) (mem_convexCore_iff.mp hacore Hgt hHgtm hHgt_conv hHgt1)
      · have hHeq_pos : 0 < (μ : Measure _).real Heq :=
          ENNReal.toReal_pos hHeq0 (measure_ne_top _ Heq)
        let μ₀ := condProb μ hHeq_pos
        have hbd₀ := condProb_hasBoundedRnDeriv μ hHeq_pos
        have hμ₀_mean : HasMean μ₀ := hasMean_of_hasBoundedRnDeriv hμ hbd₀
        let K₀' := probMean '' {ν | HasBoundedRnDeriv μ₀ ν}
        have hK₀'_sub_K : K₀' ⊆ K := by
          rintro _ ⟨ν₀, ⟨hν₀μ₀, d₀, hd₀⟩, rfl⟩
          obtain ⟨hμ₀μ, c₀, hc₀⟩ := hbd₀
          obtain ⟨e₀, _, hdom₀⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ₀ ν₀).mpr
            ⟨hν₀μ₀, max d₀ 1, le_max_right _ _, hd₀.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
          obtain ⟨e₁, _, hdom₁⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ μ₀).mpr
            ⟨hμ₀μ, max c₀ 1, le_max_right _ _, hc₀.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
          obtain ⟨hν₀μ, e', _, he'⟩ :=
            (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ ν₀).mp
              ⟨max (e₀ * e₁) 1, le_max_right _ _, fun A hA ↦ by
                calc
                  (ν₀ : Measure _).real A ≤ e₀ * (μ₀ : Measure _).real A := hdom₀ A hA
                  _ ≤ e₀ * (e₁ * (μ : Measure _).real A) :=
                      mul_le_mul_of_nonneg_left (hdom₁ A hA) (by linarith)
                  _ = (e₀ * e₁) * (μ : Measure _).real A := by ring
                  _ ≤ max (e₀ * e₁) 1 * (μ : Measure _).real A :=
                      mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg⟩
          exact ⟨ν₀, ⟨hν₀μ, e', he'⟩, rfl⟩
        have hK₀'_sub_Heq : K₀' ⊆ Heq := by
          rintro _ ⟨ν₀, hbd_ν₀, rfl⟩
          have hν₀Heq1 : (ν₀ : Measure _).real Heq = 1 :=
            measureReal_eq_one_of_measure_compl_eq_zero ν₀ hHeqm
              (hbd_ν₀.1 (measure_compl_eq_zero_of_measureReal_eq_one μ₀ hHeqm
                (condProb_measureReal_eq_one μ hHeqm hHeq_pos)))
          exact integral_mem_of_convex_measureReal_eq_one d d ν₀
            (hasMean_of_hasBoundedRnDeriv hμ₀_mean hbd_ν₀)
            Heq hHeqm (convex_hyperplane_eq f.toLinearMap _) hν₀Heq1
            ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin))
        have hdir_lt : (affineSpan ℝ K₀').direction < L.direction := by
          refine lt_of_le_of_ne (AffineSubspace.direction_le (affineSpan_mono ℝ hK₀'_sub_K)) ?_
          intro heq
          have hw₁_dir : (w₁ : EuclideanSpace ℝ (Fin d)) ∈ (affineSpan ℝ K₀').direction := by
            rw [heq]
            exact w₁.2
          have hker : (affineSpan ℝ K₀').direction ≤ LinearMap.ker f.toLinearMap := by
            rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker]
            change f (x - y) = 0
            rw [map_sub]
            exact sub_eq_zero.mpr ((hK₀'_sub_Heq hx).trans (hK₀'_sub_Heq hy).symm)
          have hf_zero : f (w₁ : EuclideanSpace ℝ (Fin d)) = 0 := hker hw₁_dir
          linarith
        have hfin := Submodule.finrank_lt_finrank_of_lt hdir_lt
        obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero
          (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hfin))
        rw [hk_eq] at hfin
        have hkL : Module.finrank ℝ L.direction ≤ k := hk
        have hk_lt : k' < k := Nat.lt_of_succ_le (hk_eq ▸ hkL)
        have hk' : Module.finrank ℝ (affineSpan ℝ K₀').direction ≤ k' := Nat.lt_succ_iff.mp hfin
        have ha_not_core₀ : a ∉ convexCore μ₀ :=
          notMem_convexCore_of_notMem_image_hasBoundedRnDeriv k' d μ₀ hμ₀_mean a
            (fun h ↦ haK (hK₀'_sub_K h)) hk'
        rw [mem_convexCore_iff] at ha_not_core₀
        push Not at ha_not_core₀
        obtain ⟨C₀, hC₀m, hC₀_conv, hC₀1, haC₀⟩ := ha_not_core₀
        let C : Set (EuclideanSpace ℝ (Fin d)) := Hgt ∪ (C₀ ∩ Heq)
        have hCm : MeasurableSet C := hHgtm.union (hC₀m.inter hHeqm)
        have hC_conv : Convex ℝ C := by
          intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
          rcases hx with hxgt | ⟨hx₀, hxeq⟩ <;> rcases hy with hygt | ⟨hy₀, hyeq⟩
          · exact Or.inl (hHgt_conv hxgt hygt ht₁ ht₂ ht12)
          · rcases eq_or_lt_of_le ht₁ with rfl | ht₁pos
            · have ht₂1 : t₂ = 1 := by linarith
              rw [ht₂1, zero_smul, one_smul, zero_add]
              exact Or.inr ⟨hy₀, hyeq⟩
            · refine Or.inl ?_
              change f a < f (t₁ • x + t₂ • y)
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyeq]
              have h1 : t₁ * f a < t₁ * f x := mul_lt_mul_of_pos_left hxgt ht₁pos
              have h2 : t₁ * f a + t₂ * f a = f a := by linear_combination f a * ht12
              linarith
          · rcases eq_or_lt_of_le ht₂ with rfl | ht₂pos
            · have ht₁1 : t₁ = 1 := by linarith
              rw [ht₁1, one_smul, zero_smul, add_zero]
              exact Or.inr ⟨hx₀, hxeq⟩
            · refine Or.inl ?_
              change f a < f (t₁ • x + t₂ • y)
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxeq]
              have h1 : t₂ * f a < t₂ * f y := mul_lt_mul_of_pos_left hygt ht₂pos
              have h2 : t₁ * f a + t₂ * f a = f a := by linear_combination f a * ht12
              linarith
          · exact Or.inr ⟨hC₀_conv hx₀ hy₀ ht₁ ht₂ ht12,
              convex_hyperplane_eq f.toLinearMap _ hxeq hyeq ht₁ ht₂ ht12⟩
        have hC1 : (μ : Measure _).real C = 1 := by
          refine measureReal_eq_one_of_measure_compl_eq_zero μ hCm ?_
          have hC₀c : (μ₀ : Measure _) C₀ᶜ = 0 :=
            measure_compl_eq_zero_of_measureReal_eq_one μ₀ hC₀m hC₀1
          have hC₀c_inter : (μ : Measure _) (C₀ᶜ ∩ Heq) = 0 := by
            let r : ℝ := ((μ : Measure _).real Heq)⁻¹
            have hr : 0 < r := inv_pos.mpr hHeq_pos
            have hμ₀_eq : (μ₀ : Measure _) C₀ᶜ =
                (r.toNNReal : ℝ≥0∞) * (μ : Measure _) (C₀ᶜ ∩ Heq) := by
              simp only [μ₀, condProb, ProbabilityMeasure.coe_mk, _root_.smul_apply,
                ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hC₀m.compl]
              rfl
            rw [hC₀c] at hμ₀_eq
            have hr0 : (r.toNNReal : ℝ≥0∞) ≠ 0 := by
              simp [Real.toNNReal_eq_zero, not_le.mpr hr]
            exact (mul_eq_zero.mp hμ₀_eq.symm).resolve_left hr0
          have hsub : Cᶜ ⊆ {x | f x < f a} ∪ (C₀ᶜ ∩ Heq) := by
            intro x hx
            simp only [C, mem_compl_iff, mem_union, mem_inter_iff, Hgt, Heq, mem_ofPred_eq,
              not_or, not_and] at hx
            rcases lt_trichotomy (f x) (f a) with hlt | heq | hgt
            · exact Or.inl hlt
            · exact Or.inr ⟨fun hxC₀ ↦ hx.2 hxC₀ heq, heq⟩
            · exact False.elim (hx.1 hgt)
          exact measure_mono_null hsub (measure_union_null hlt_null hC₀c_inter)
        have haC : a ∉ C := by
          rintro (hagt | ⟨ha₀, _⟩)
          · exact lt_irrefl (f a) hagt
          · exact haC₀ ha₀
        exact haC (mem_convexCore_iff.mp hacore C hCm hC_conv hC1)
    · have hL1 : (μ : Measure _).real (L : Set (EuclideanSpace ℝ (Fin d))) = 1 :=
        affineSpan_image_probMean_measureReal_eq_one hμ
      exact haL (mem_convexCore_iff.mp hacore (L : Set _)
        L.isClosed_of_finiteDimensional.measurableSet L.convex hL1)
termination_by k => k

/-! ### Main theorems of Section 10 -/

/-- **Theorem (Csiszár and Matúš, part 1)**: for a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` with a mean, the convex core `convexCore μ` equals the image
under `probMean` of all probability measures `ν ≪ μ` having a mean. -/
theorem convexCore_eq_image_probMean {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    convexCore μ =
      probMean '' {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        (ν : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
          (μ : Measure (EuclideanSpace ℝ (Fin d))) ∧ HasMean ν} := by
  apply Subset.antisymm
  · intro a ha
    by_contra ha_not
    have ha_not_bd : a ∉ probMean '' {ν | HasBoundedRnDeriv μ ν} := by
      rintro ⟨ν, hbd, rfl⟩
      exact ha_not ⟨ν, ⟨hbd.1, hasMean_of_hasBoundedRnDeriv hμ hbd⟩, rfl⟩
    exact notMem_convexCore_of_notMem_image_hasBoundedRnDeriv d d μ hμ a ha_not_bd
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin)) ha
  · rintro _ ⟨ν, ⟨hνμ, hν_mean⟩, rfl⟩
    rw [mem_convexCore_iff]
    intro C hCm hC hC1
    have hνC1 : (ν : Measure _).real C = 1 :=
      measureReal_eq_one_of_measure_compl_eq_zero ν hCm
        (hνμ (measure_compl_eq_zero_of_measureReal_eq_one μ hCm hC1))
    exact integral_mem_of_convex_measureReal_eq_one d d ν hν_mean C hCm hC hνC1
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin))

/-- **Theorem (Csiszár and Matúš, part 2)**: every point `a ∈ convexCore μ` is the mean of
some Borel probability measure `ν ≪ μ` whose Radon–Nikodym derivative `dν/dμ` is `μ`-almost
everywhere bounded. -/
theorem exists_bounded_rnDeriv_probMean_eq {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ convexCore μ) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (ν : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
        (μ : Measure (EuclideanSpace ℝ (Fin d))) ∧
      HasMean ν ∧
      probMean ν = a ∧
      ∃ c : ℝ, ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))),
        ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv
          (μ : Measure (EuclideanSpace ℝ (Fin d))) x).toReal ≤ c := by
  have ha_mem : a ∈ probMean '' {ν | HasBoundedRnDeriv μ ν} := by
    by_contra ha_not
    exact notMem_convexCore_of_notMem_image_hasBoundedRnDeriv d d μ hμ a ha_not
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin)) ha
  obtain ⟨ν, hbd, rfl⟩ := ha_mem
  exact ⟨ν, hbd.1, hasMean_of_hasBoundedRnDeriv hμ hbd, rfl, hbd.2⟩

/-- **Corollary (part 1)**: for a Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)`
with a mean, `convexCore μ` equals `probMean '' {ν | ν ∈ faceGen (probSpace _) μ}`. -/
theorem convexCore_eq_probMean_faceGen {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    convexCore μ =
      probMean '' {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        probToSignedMeasure ν ∈
          faceGen (probSpace (EuclideanSpace ℝ (Fin d))) (probToSignedMeasure μ)} := by
  have hset : {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
      probToSignedMeasure ν ∈
        faceGen (probSpace (EuclideanSpace ℝ (Fin d))) (probToSignedMeasure μ)} =
      {ν | HasBoundedRnDeriv μ ν} := by
    ext ν
    simp only [mem_ofPred_eq, mem_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv]
    refine ⟨fun ⟨hνμ, c, _, hc⟩ ↦ ⟨hνμ, c, hc⟩, fun ⟨hνμ, c, hc⟩ ↦ ?_⟩
    exact ⟨hνμ, max c 1, le_max_right _ _, hc.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
  rw [hset]
  apply Subset.antisymm
  · intro a ha
    obtain ⟨ν, hνμ, _, rfl, c, hc⟩ := exists_bounded_rnDeriv_probMean_eq hμ ha
    exact ⟨ν, ⟨hνμ, c, hc⟩, rfl⟩
  · rintro _ ⟨ν, hbd, rfl⟩
    rw [convexCore_eq_image_probMean hμ]
    exact ⟨ν, ⟨hbd.1, hasMean_of_hasBoundedRnDeriv hμ hbd⟩, rfl⟩

private lemma exists_affineMap_probMean_on_hasBoundedRnDeriv {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    ∃ α : SignedMeasure (EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        HasBoundedRnDeriv μ ν → α (probToSignedMeasure ν) = probMean ν := by
  let B : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { carrier := {g | Measurable g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C}
      zero_mem' := ⟨measurable_zero, 0, fun _ ↦ by simp⟩
      add_mem' := fun {f g} ⟨hfm, Cf, hCf⟩ ⟨hgm, Cg, hCg⟩ ↦
        ⟨hfm.add hgm, Cf + Cg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
      smul_mem' := fun r {f} ⟨hfm, Cf, hCf⟩ ↦
        ⟨hfm.const_smul r, |r| * Cf, fun x ↦ by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg r)⟩ }
  have hint_fn : ∀ f : B, Integrable f.1 (μ : Measure _) := by
    rintro ⟨f, hfm, C, hC⟩
    refine (integrable_const (max C 0)).mono' hfm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (hC x).trans (le_max_left C 0)
  have hint_mul : ∀ f : B, Integrable (fun x ↦ f.1 x • x) (μ : Measure _) := by
    rintro ⟨f, hfm, C, hC⟩
    refine (hμ.norm.const_mul (max C 0)).mono'
      (hfm.aestronglyMeasurable.smul measurable_id.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, Real.norm_eq_abs, id_eq]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg x)
  let T : B →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun f ↦ ∫ x, f.1 x • x ∂(μ : Measure _)
      map_add' := fun f g ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        exact integral_add (hint_mul f) (hint_mul g)
      map_smul' := fun r f ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul r (fun x ↦ f.1 x • x) }
  let J : B →ₗ[ℝ] SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun f ↦ (μ : Measure _).withDensityᵥ f.1
      map_add' := fun f g ↦ by
        simp only [Submodule.coe_add]
        exact withDensityᵥ_add (hint_fn f) (hint_fn g)
      map_smul' := fun r f ↦ by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact withDensityᵥ_smul f.1 r }
  have hker : LinearMap.ker J ≤ LinearMap.ker T := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have hae : f.1 =ᵐ[(μ : Measure _)] (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (hint_fn f).ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ ↦ by
        have hA0 := congrArg (fun s : SignedMeasure _ ↦ s A) hf
        dsimp only [J, LinearMap.coe_mk, AddHom.coe_mk] at hA0
        rw [withDensityᵥ_apply (hint_fn f) hA] at hA0
        exact hA0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  let φ : LinearMap.range J →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((LinearMap.ker J).liftQ T hker).comp J.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := φ.exists_extend
  refine ⟨ψ.toAffineMap, fun ν ⟨hνμ, c, hc⟩ ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ min (((ν : Measure _).rnDeriv (μ : Measure _) x).toReal) (max c 0)
  have hg_meas : Measurable g :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hg_bdd : ∀ x, |g x| ≤ max c 0 := fun x ↦ by
    have h0 : 0 ≤ g x := le_min ENNReal.toReal_nonneg (le_max_right c 0)
    rw [abs_of_nonneg h0]
    exact min_le_right _ _
  let f : B := ⟨g, hg_meas, max c 0, hg_bdd⟩
  have hae_g : g =ᵐ[(μ : Measure _)]
      fun x ↦ ((ν : Measure _).rnDeriv (μ : Measure _) x).toReal := by
    filter_upwards [hc] with x hx
    exact min_eq_left (hx.trans (le_max_left c 0))
  have hJf : J f = probToSignedMeasure ν := by
    ext A hA
    dsimp only [J, LinearMap.coe_mk, AddHom.coe_mk]
    rw [withDensityᵥ_apply (hint_fn f) hA, probToSignedMeasure_apply ν hA,
      ← Measure.setIntegral_toReal_rnDeriv hνμ A]
    refine setIntegral_congr_ae hA ?_
    filter_upwards [hae_g] with x hx _
    exact hx
  have hψJf : ψ (J f) = T f := by
    have h1 : ψ (J f) = φ ⟨J f, LinearMap.mem_range_self J f⟩ :=
      DFunLike.congr_fun hψ ⟨J f, LinearMap.mem_range_self J f⟩
    rw [h1]
    dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  change ψ (probToSignedMeasure ν) = probMean ν
  rw [← hJf, hψJf]
  change ∫ x, g x • x ∂(μ : Measure _) = ∫ x, x ∂(ν : Measure _)
  have hae_smul : (fun x ↦ g x • x) =ᵐ[(μ : Measure _)]
      fun x ↦ ((ν : Measure _).rnDeriv (μ : Measure _) x).toReal • x := by
    filter_upwards [hae_g] with x hx
    simp [hx]
  have hdens : (μ : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv (μ : Measure (EuclideanSpace ℝ (Fin d)))) =
      (ν : Measure (EuclideanSpace ℝ (Fin d))) :=
    Measure.withDensity_rnDeriv_eq (ν : Measure (EuclideanSpace ℝ (Fin d)))
      (μ : Measure (EuclideanSpace ℝ (Fin d))) hνμ
  rw [integral_congr_ae hae_smul,
    ← integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _), hdens]

/-- **Corollary (parts 2 and 3)**: for a Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` with a mean, the relative algebraic interior `rai (convexCore μ)`
equals the `probMean`-image of `rai (faceGen (probSpace _) μ)`, and equivalently the
`probMean`-image of all probability measures `ν` mutually absolutely continuous with `μ`
whose Radon–Nikodym derivative satisfies `1 / c ≤ dν/dμ ≤ c` `μ`-almost everywhere for some
`c > 1`. -/
theorem rai_convexCore_eq {d : ℕ}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} (hμ : HasMean μ) :
    rai (convexCore μ) =
      probMean '' {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        probToSignedMeasure ν ∈
          rai (faceGen (probSpace (EuclideanSpace ℝ (Fin d))) (probToSignedMeasure μ))} ∧
    rai (convexCore μ) =
      probMean '' {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        (ν : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
          (μ : Measure (EuclideanSpace ℝ (Fin d))) ∧
        (μ : Measure (EuclideanSpace ℝ (Fin d))).AbsolutelyContinuous
          (ν : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ∃ c : ℝ, 1 < c ∧ ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))),
          1 / c ≤ ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv
            (μ : Measure (EuclideanSpace ℝ (Fin d))) x).toReal ∧
          ((ν : Measure (EuclideanSpace ℝ (Fin d))).rnDeriv
            (μ : Measure (EuclideanSpace ℝ (Fin d))) x).toReal ≤ c} := by
  let F := faceGen (probSpace (EuclideanSpace ℝ (Fin d))) (probToSignedMeasure μ)
  have hF_conv : Convex ℝ F :=
    convex_faceGen (convex_probSpace _) (probToSignedMeasure_mem_probSpace μ)
  have hF_rai_ne : (rai F).Nonempty :=
    ⟨probToSignedMeasure μ,
      mem_rai_faceGen (convex_probSpace _) (probToSignedMeasure_mem_probSpace μ)⟩
  obtain ⟨α, hα⟩ := exists_affineMap_probMean_on_hasBoundedRnDeriv hμ
  have h_mem_F_iff : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      probToSignedMeasure ν ∈ F ↔ HasBoundedRnDeriv μ ν := by
    intro ν
    rw [mem_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv]
    refine ⟨fun ⟨hνμ, c, _, hc⟩ ↦ ⟨hνμ, c, hc⟩, fun ⟨hνμ, c, hc⟩ ↦ ?_⟩
    exact ⟨hνμ, max c 1, le_max_right _ _, hc.mono fun _ h ↦ h.trans (le_max_left _ _)⟩
  have hαF : α '' F = convexCore μ := by
    rw [convexCore_eq_probMean_faceGen hμ]
    ext y
    constructor
    · rintro ⟨s, hsF, rfl⟩
      obtain ⟨ν, rfl⟩ :=
        faceGen_subset (convex_probSpace _) (probToSignedMeasure_mem_probSpace μ) hsF
      exact ⟨ν, hsF, (hα ν ((h_mem_F_iff ν).mp hsF)).symm⟩
    · rintro ⟨ν, hνF, rfl⟩
      exact ⟨probToSignedMeasure ν, hνF, hα ν ((h_mem_F_iff ν).mp hνF)⟩
  have hpart1 : rai (convexCore μ) =
      probMean '' {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) |
        probToSignedMeasure ν ∈ rai F} := by
    rw [← hαF, rai_affineMap_image hF_conv hF_rai_ne α]
    ext y
    constructor
    · rintro ⟨s, hsrai, rfl⟩
      have hsF : s ∈ F := rai_subset F hsrai
      obtain ⟨ν, rfl⟩ :=
        faceGen_subset (convex_probSpace _) (probToSignedMeasure_mem_probSpace μ) hsF
      exact ⟨ν, hsrai, (hα ν ((h_mem_F_iff ν).mp hsF)).symm⟩
    · rintro ⟨ν, hνrai, rfl⟩
      have hνF : probToSignedMeasure ν ∈ F := rai_subset F hνrai
      exact ⟨probToSignedMeasure ν, hνrai, hα ν ((h_mem_F_iff ν).mp hνF)⟩
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  congr 1
  ext ν
  simp only [mem_ofPred_eq]
  constructor
  · intro hrai
    obtain ⟨hνμ, hμν, _, _⟩ := (mem_rai_faceGen_probSpace_iff_equiv_rnDeriv μ ν).mp hrai
    obtain ⟨_, c, hc1, hae⟩ :=
      (mem_rai_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv_between μ ν).mp hrai
    refine ⟨hνμ, hμν, c + 1, by linarith, ?_⟩
    have hcpos : 0 < c := by linarith
    filter_upwards [hae] with x ⟨hlow, hhigh⟩
    exact ⟨(one_div_le_one_div_of_le hcpos (by linarith)).trans hlow, hhigh.trans (by linarith)⟩
  · rintro ⟨hνμ, _, c, hc1, hae⟩
    exact (mem_rai_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv_between μ ν).mpr
      ⟨hνμ, c, hc1.le, hae⟩

end ConvexCores

end Papers.arxiv_2404_00832
