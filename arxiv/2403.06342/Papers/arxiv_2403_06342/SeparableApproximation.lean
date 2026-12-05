module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun,
   Eunbyung Park, Youngjoon Hong, "Separable Physics-Informed Neural Networks for Solving the
   BGK Model of the Boltzmann Equation", arXiv:2403.06342, https://arxiv.org/abs/2403.06342,
   DOI: https://doi.org/10.1137/24m1668809. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Monoid

/-!
# Separable PINN Universal Approximation and Arbitrary-Depth Extension

Formalization of Section 3.1.1 (`\label{thm:uat_spinn}`, Remark 1) of Oh–Cho–Yun–Park–Hong
(2025, `arXiv:2403.06342`) on `NeuralNetwork.SeparableANN` and `NeuralNetwork.ANN` under standard
Lean axioms: product Euclidean equivalence (`euclidProdEquiv`, `spinnProdEval`), `L²(X × Y)`
universal approximation (`spinn_universal_approx_compact_prod`, `spinn_universal_approx_L2_prod`,
`spinn_universal_approx_L2`), and arbitrary depth `L ≥ 2` extension (`sigmoidIdentityLayer`,
`iterateCompIdentity`, `exists_ann_depth_sigmoid_approx_compact`,
`exists_separableANN_depth_sigmoid_approx_compact`, `spinn_depth_universal_approx_L2_prod`).
-/

public section

open MeasureTheory NeuralNetwork
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_06342

/-! ### 1. Product Euclidean Space Equivalence & SPINN Evaluation -/

section ProductEuclidean

private lemma continuous_euclidProd_toFun (d₁ d₂ : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi <| Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_))
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · simp only [Fin.append_right]
    exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

private lemma continuous_euclidProd_invFun (d₁ d₂ : ℕ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦
      (WithLp.toLp 2 (fun i : Fin d₁ ↦ z.ofLp (Fin.castAdd d₂ i)),
        WithLp.toLp 2 (fun k : Fin d₂ ↦ z.ofLp (Fin.natAdd d₁ k)))) :=
  ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd d₂ i)).comp (PiLp.continuous_ofLp 2 _)).prodMk
    ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
      (continuous_apply (Fin.natAdd d₁ k)).comp (PiLp.continuous_ofLp 2 _))

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)`
with `EuclideanSpace ℝ (Fin (d₁ + d₂))` via concatenation of coordinates. -/
noncomputable def euclidProdEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃ᵐ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  invFun z :=
    (WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd d₂ i)),
      WithLp.toLp 2 (fun k ↦ z.ofLp (Fin.natAdd d₁ k)))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv z := by
    ext m
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) m <;> simp [Fin.append_left, Fin.append_right]
  measurable_toFun := (continuous_euclidProd_toFun d₁ d₂).measurable
  measurable_invFun := (continuous_euclidProd_invFun d₁ d₂).measurable

lemma euclidProdEquiv_def (d₁ d₂ : ℕ) :
    (euclidProdEquiv d₁ d₂ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
      EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      fun p ↦ WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp) := by rfl

@[simp, grind =] lemma euclidProdEquiv_apply (d₁ d₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :
    euclidProdEquiv d₁ d₂ p = WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp) := by rfl

@[simp, grind =] lemma euclidProdEquiv_symm_apply (d₁ d₂ : ℕ)
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (euclidProdEquiv d₁ d₂).symm z =
      (WithLp.toLp 2 (fun i ↦ z.ofLp (Fin.castAdd d₂ i)),
        WithLp.toLp 2 (fun k ↦ z.ofLp (Fin.natAdd d₁ k))) := by rfl

/-- The forward coordinate-concatenation map `euclidProdEquiv d₁ d₂` is continuous. -/
theorem continuous_euclidProdEquiv (d₁ d₂ : ℕ) : Continuous (euclidProdEquiv d₁ d₂) := by
  rw [euclidProdEquiv_def]; exact continuous_euclidProd_toFun d₁ d₂

/-- The inverse coordinate-splitting map `(euclidProdEquiv d₁ d₂).symm` is continuous. -/
theorem continuous_euclidProdEquiv_symm (d₁ d₂ : ℕ) :
    Continuous (euclidProdEquiv d₁ d₂).symm :=
  continuous_euclidProd_invFun d₁ d₂

/-- Topological homeomorphism between `EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)`
and `EuclideanSpace ℝ (Fin (d₁ + d₂))` corresponding to `euclidProdEquiv`. -/
noncomputable def euclidProdHomeomorph (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) where
  toEquiv := (euclidProdEquiv d₁ d₂).toEquiv
  continuous_toFun := continuous_euclidProdEquiv d₁ d₂
  continuous_invFun := continuous_euclidProdEquiv_symm d₁ d₂

lemma euclidProdHomeomorph_def (d₁ d₂ : ℕ) :
    (euclidProdHomeomorph d₁ d₂ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
      EuclideanSpace ℝ (Fin (d₁ + d₂))) = euclidProdEquiv d₁ d₂ := by rfl

@[simp, grind =] lemma euclidProdHomeomorph_apply (d₁ d₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :
    euclidProdHomeomorph d₁ d₂ p = euclidProdEquiv d₁ d₂ p := by rfl

@[simp, grind =] lemma euclidProdHomeomorph_symm_apply (d₁ d₂ : ℕ)
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (euclidProdHomeomorph d₁ d₂).symm z = (euclidProdEquiv d₁ d₂).symm z := by rfl

/-- The coordinate-concatenation equivalence `euclidProdEquiv d₁ d₂` preserves Lebesgue volume. -/
theorem volume_preserving_euclidProdEquiv (d₁ d₂ : ℕ) :
    MeasurePreserving (euclidProdEquiv d₁ d₂) volume volume := by
  have hcomp := (PiLp.volume_preserving_toLp (Fin (d₁ + d₂))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (d₁ + d₂) ↦ ℝ) finSumFinEquiv).comp
      ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d₁ ⊕ Fin d₂ ↦ ℝ)).comp
        ((PiLp.volume_preserving_ofLp (Fin d₁)).prod (PiLp.volume_preserving_ofLp (Fin d₂)))))
  convert hcomp using 1
  ext ⟨x, y⟩ m
  simp only [Function.comp_apply, euclidProdEquiv_apply, WithLp.ofLp_toLp,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) m
  · simp [Fin.append_left, MeasurableEquiv.sumPiEquivProdPi]
  · simp [Fin.append_right, MeasurableEquiv.sumPiEquivProdPi]

/-- The inverse coordinate-splitting equivalence `(euclidProdEquiv d₁ d₂).symm` preserves
Lebesgue volume. -/
theorem volume_preserving_euclidProdEquiv_symm (d₁ d₂ : ℕ) :
    MeasurePreserving (euclidProdEquiv d₁ d₂).symm volume volume :=
  (volume_preserving_euclidProdEquiv d₁ d₂).symm

/-- Evaluate a `(d₁ + d₂)`-dimensional separable network `S` on the product Euclidean space
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)`. -/
noncomputable def spinnProdEval {d₁ d₂ r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d₁ + d₂) r)
    (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  S.evalEuclid a (euclidProdEquiv d₁ d₂ p)

lemma spinnProdEval_def {d₁ d₂ r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d₁ + d₂) r) :
    spinnProdEval a S = fun p ↦ S.evalEuclid a (euclidProdEquiv d₁ d₂ p) := by rfl

@[simp, grind =] lemma spinnProdEval_apply {d₁ d₂ r : ℕ} (a : ℝ → ℝ)
    (S : SeparableANN (d₁ + d₂) r) (p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :
    spinnProdEval a S p = S.evalEuclid a (euclidProdEquiv d₁ d₂ p) := by rfl

/-- Tensor-product factorization of `spinnProdEval a S (x, y)` into products over `Fin d₁`
and `Fin d₂`. -/
theorem spinnProdEval_eq_sum_prod {d₁ d₂ r : ℕ} (a : ℝ → ℝ) (S : SeparableANN (d₁ + d₂) r)
    (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    spinnProdEval a S (x, y) =
      ∑ j : Fin r, (∏ i : Fin d₁, S.coordEval a (Fin.castAdd d₂ i) j (x i)) *
        (∏ k : Fin d₂, S.coordEval a (Fin.natAdd d₁ k) j (y k)) := by
  simp only [spinnProdEval_apply, SeparableANN.evalEuclid_apply, SeparableANN.eval_def,
    euclidProdEquiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]

/-- If the activation `a` is continuous, then `spinnProdEval a S` is continuous. -/
theorem continuous_spinnProdEval {d₁ d₂ r : ℕ} {a : ℝ → ℝ} (ha : Continuous a)
    (S : SeparableANN (d₁ + d₂) r) : Continuous (spinnProdEval a S) := by
  rw [spinnProdEval_def, show S.evalEuclid a = S.eval a ∘ WithLp.ofLp from
    funext (SeparableANN.evalEuclid_def a S), show S.eval a = _ from
    funext (SeparableANN.eval_def a S)]
  refine (continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetProd Finset.univ fun i _ ↦
    ((continuous_apply j).comp ((S.body i).continuous_realizeAt ha (S.body_inDim i)
      (S.body_outDim i))).comp (continuous_pi fun _ ↦ continuous_apply i)).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_euclidProdEquiv d₁ d₂))

/-- If the activation `a` is `ContDiff ℝ k`, then `spinnProdEval a S` is `ContDiff ℝ k`. -/
theorem contDiff_spinnProdEval {d₁ d₂ r : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (S : SeparableANN (d₁ + d₂) r) :
    ContDiff ℝ k (spinnProdEval a S) := by
  rw [spinnProdEval_def]
  refine (S.contDiff_evalEuclid ha).comp ((PiLp.contDiff_toLp (p := 2)).comp
    (contDiff_pi.mpr <| Fin.addCases (fun i ↦ ?_) (fun k' ↦ ?_)))
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ (fun _ : Fin d₁ ↦ ℝ) i).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ : Fin d₂ ↦ ℝ) k').comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)

end ProductEuclidean

/-! ### 2. SPINN Universal Approximation on `X × Y` -/

section UniversalApprox

/-- **SPINN Uniform Approximation on Product Compact Sets**: for `0 < d₁ + d₂`, compact sets
`X ⊆ ℝ^{d₁}` and `Y ⊆ ℝ^{d₂}`, and a continuous function `φ` on `X ×ˢ Y`, there exists a
depth-2 separable neural network approximating `φ` uniformly within `ε` on `X ×ˢ Y`. -/
theorem spinn_universal_approx_compact_prod {d₁ d₂ : ℕ} (hd : 0 < d₁ + d₂)
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {φ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hφ : ContinuousOn φ (X ×ˢ Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
      (∀ i, (S.body i).length = 2) ∧
      ∀ p ∈ X ×ˢ Y, |spinnProdEval Real.sigmoid S p - φ p| < ε := by
  let K : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) := euclidProdEquiv d₁ d₂ '' (X ×ˢ Y)
  have hK : IsCompact K := (hX.prod hY).image (continuous_euclidProdEquiv d₁ d₂)
  let ψ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ := fun z ↦ φ ((euclidProdEquiv d₁ d₂).symm z)
  have hψ : ContinuousOn ψ K := hφ.comp (continuous_euclidProdEquiv_symm d₁ d₂).continuousOn
    fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ by simpa using hp
  obtain ⟨r, S, hlen, happrox⟩ := exists_separableANN_sigmoid_approx_compact hd hK hψ hε
  refine ⟨r, S, hlen, fun p hp ↦ ?_⟩
  have hz := happrox (euclidProdEquiv d₁ d₂ p) ⟨p, hp, rfl⟩
  simpa [spinnProdEval_apply, ψ] using hz

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x)),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by positivity),
    Real.sqrt_eq_rpow]

private lemma spinn_L2_approx_of_compact_approx {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {φ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (X ×ˢ Y))) {ε : ℝ} (hε : 0 < ε)
    (P : ∀ {r : ℕ}, SeparableANN (d₁ + d₂) r → Prop)
    (hcomp : ∀ (K : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))))
      (ψ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ), IsCompact K → ContinuousOn ψ K →
      ∀ η > 0, ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
        P S ∧ ∀ z ∈ K, |S.evalEuclid Real.sigmoid z - ψ z| < η) :
    ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
      P S ∧
      eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (X ×ˢ Y)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in X ×ˢ Y, (φ p - spinnProdEval Real.sigmoid S p) ^ 2) < ε := by
  let μ : Measure (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :=
    volume.restrict (X ×ˢ Y)
  have hXY : IsCompact (X ×ˢ Y) := hX.prod hY
  have hmeas : MeasurableSet (X ×ˢ Y) := hXY.isClosed.measurableSet
  have hvol_lt_top : volume (X ×ˢ Y) < ∞ := hXY.measure_lt_top
  obtain ⟨g, hg_close, _⟩ := ((memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr
    hφ).exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by linarith)).ne'
  have hg_close_restrict : eLpNorm (fun p ↦ φ p - g p) 2 μ ≤ ENNReal.ofReal (ε / 4) := by
    have hae : (fun p ↦ φ p - g p) =ᵐ[μ] ((X ×ˢ Y).indicator φ - (g : _ → ℝ)) := by
      filter_upwards [ae_restrict_mem hmeas] with p hp; simp [Set.indicator_of_mem hp]
    rw [eLpNorm_congr_ae hae]; exact (eLpNorm_restrict_le _ 2 volume (X ×ˢ Y)).trans hg_close
  let M : ℝ := ((volume (X ×ˢ Y)) ^ (1 / (2 : ℝ))).toReal
  have hM_eq : ENNReal.ofReal M = (volume (X ×ˢ Y)) ^ (1 / (2 : ℝ)) :=
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvol_lt_top.ne).ne
  let η : ℝ := (ε / 4) / (M + 1)
  let ψ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℝ := fun z ↦ g ((euclidProdEquiv d₁ d₂).symm z)
  obtain ⟨r, S, hPS, hunifK⟩ := hcomp (euclidProdEquiv d₁ d₂ '' (X ×ˢ Y)) ψ
    (hXY.image (continuous_euclidProdEquiv d₁ d₂)) (g.continuous.continuousOn.comp
      (continuous_euclidProdEquiv_symm d₁ d₂).continuousOn fun _ _ ↦ Set.mem_univ _)
    η (by positivity)
  refine ⟨r, S, hPS, ?_⟩
  have hS_cont : Continuous (spinnProdEval Real.sigmoid S) :=
    continuous_spinnProdEval (contDiff_sigmoid' (k := 1)).continuous S
  have hS_close : eLpNorm (fun p ↦ g p - spinnProdEval Real.sigmoid S p) 2 μ ≤
      ENNReal.ofReal (ε / 4) := by
    have hae : ∀ᵐ p ∂μ, ‖g p - spinnProdEval Real.sigmoid S p‖ ≤ η :=
      ae_restrict_of_forall_mem hmeas fun p hp ↦ by
        simpa [Real.norm_eq_abs, abs_sub_comm, spinnProdEval_apply, ψ] using
          (hunifK (euclidProdEquiv d₁ d₂ p) ⟨p, hp, rfl⟩).le
    have hb := eLpNorm_le_of_ae_bound (p := 2) (g.continuous.sub hS_cont).aestronglyMeasurable hae
    simp only [μ, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ← one_div] at hb
    refine hb.trans ?_; rw [← hM_eq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hdiv : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [show M * η = (ε / 4) * (M / (M + 1)) from by dsimp [η]; ring]
  have htri : eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 μ ≤
      ENNReal.ofReal (ε / 2) := by
    rw [show (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) =
      (fun p ↦ φ p - g p) + (fun p ↦ g p - spinnProdEval Real.sigmoid S p) from by ext; simp]
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add hg_close_restrict hS_close).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hlt : eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 μ < ENNReal.ofReal ε :=
    htri.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
  refine ⟨hlt, ?_⟩
  have hdiff_mem : MemLp (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 μ :=
    hlt.trans ENNReal.ofReal_lt_top
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hdiff_mem, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt

/-- **SPINN `L²(X × Y)` Universal Approximation (general product dimensions)**: for `0 < d₁ +
d₂`, compact sets `X ⊆ ℝ^{d₁}` and `Y ⊆ ℝ^{d₂}`, and
`φ ∈ L²(X × Y)`, every `ε > 0` admits a rank-`r` depth-2 separable neural network `S`
approximating `φ` within `ε` in `L²(X × Y)`. -/
theorem spinn_universal_approx_L2_prod {d₁ d₂ : ℕ} (hd : 0 < d₁ + d₂)
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {φ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (X ×ˢ Y))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
      (∀ i, (S.body i).length = 2) ∧
      eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (X ×ˢ Y)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in X ×ˢ Y, (φ p - spinnProdEval Real.sigmoid S p) ^ 2) < ε :=
  spinn_L2_approx_of_compact_approx hX hY hφ hε (fun S ↦ ∀ i, (S.body i).length = 2)
    fun _ _ hK hψ _ hη ↦ exists_separableANN_sigmoid_approx_compact hd hK hψ hη

/-- **SPINN `L²(X × Y)` Universal Approximation (equal dimensions `X, Y ⊆ ℝ^d`)**: for `0 < d`,
compact sets `X, Y ⊆ EuclideanSpace ℝ (Fin d)`, and
`φ ∈ L²(X × Y)`, every `ε > 0` admits a rank-`r` depth-2 separable neural network
`S : SeparableANN (d + d) r` approximating `φ` within `ε` in `L²(X × Y)`. -/
theorem spinn_universal_approx_L2 {d : ℕ} (hd : 0 < d)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X) (hY : IsCompact Y)
    {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (X ×ˢ Y))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d + d) r),
      (∀ i, (S.body i).length = 2) ∧
      eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (X ×ˢ Y)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in X ×ˢ Y, (φ p - spinnProdEval Real.sigmoid S p) ^ 2) < ε :=
  spinn_universal_approx_L2_prod (Nat.add_pos_left hd d) hX hY hφ hε

end UniversalApprox

/-! ### 3. Arbitrary Bounded Depth `L ≥ 2` Extension (Remark 1) -/

section ArbitraryDepth

/-- Depth-2 network `B ∘ σ ∘ A` on `Fin k → ℝ` approximating the identity as `h → 0⁺`,
with `A z = h • z` and `B y = (4 / h) • (y - 1/2)`. -/
noncomputable def sigmoidIdentityLayer {k : ℕ} (h : ℝ) : ANN :=
  ⟨k, k, ANNChain.cons ⟨h • (1 : Matrix (Fin k) (Fin k) ℝ), 0⟩
    (ANNChain.single ⟨(4 / h) • (1 : Matrix (Fin k) (Fin k) ℝ), fun _ ↦ -(2 / h)⟩)⟩

lemma sigmoidIdentityLayer_def {k : ℕ} (h : ℝ) :
    sigmoidIdentityLayer (k := k) h =
      ⟨k, k, ANNChain.cons ⟨h • (1 : Matrix (Fin k) (Fin k) ℝ), 0⟩
        (ANNChain.single ⟨(4 / h) • (1 : Matrix (Fin k) (Fin k) ℝ), fun _ ↦ -(2 / h)⟩)⟩ := by
  rfl

@[simp, grind =] lemma inDim_sigmoidIdentityLayer {k : ℕ} (h : ℝ) :
    (sigmoidIdentityLayer (k := k) h).inDim = k := by rfl

@[simp, grind =] lemma outDim_sigmoidIdentityLayer {k : ℕ} (h : ℝ) :
    (sigmoidIdentityLayer (k := k) h).outDim = k := by rfl

@[simp, grind =] lemma length_sigmoidIdentityLayer {k : ℕ} (h : ℝ) :
    (sigmoidIdentityLayer (k := k) h).length = 2 := by rfl

@[grind =]
lemma realize_sigmoidIdentityLayer {k : ℕ} (h : ℝ) (a : ℝ → ℝ) (z : Fin k → ℝ) (i : Fin k) :
    (sigmoidIdentityLayer h).realizeAt a (inDim_sigmoidIdentityLayer h)
      (outDim_sigmoidIdentityLayer h) z i = (4 / h) * (a (h * z i) - 1 / 2) := by
  simp only [ANN.realizeAt_apply, sigmoidIdentityLayer_def, ANN.realize_mk,
    ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.zero_apply, add_zero, Pi.smul_apply,
    smul_eq_mul, multidimAct_apply, castVec_apply, Fin.cast_eq_self]
  ring

/-- The depth-2 layer `sigmoidIdentityLayer h` approximates the identity uniformly on any
compact subset `K ⊆ Fin k → ℝ` as `h → 0⁺`. -/
theorem exists_sigmoidIdentityLayer_approx_compact {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ z ∈ K,
      ‖(sigmoidIdentityLayer h).realizeAt Real.sigmoid (inDim_sigmoidIdentityLayer h)
        (outDim_sigmoidIdentityLayer h) z - z‖ < δ := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let η : ℝ := δ / (8 * M)
  have hderiv : HasDerivAt Real.sigmoid (1 / 4) 0 := by
    have hd := Real.hasDerivAt_sigmoid 0
    rwa [Real.sigmoid_zero, show (2⁻¹ : ℝ) * (1 - 2⁻¹) = 1 / 4 by norm_num] at hd
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hderiv).bound (show 0 < η by positivity))
  let h : ℝ := min 1 (r / (2 * M))
  have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
  refine ⟨h, hh_pos, fun z hz ↦ ?_⟩
  refine ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_).trans_lt (half_lt_self hδ)
  have hzi : |z i| ≤ M := (norm_le_pi_norm z i).trans ((hB z hz).trans (le_max_left B 1))
  have harg : dist (h * z i) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hh_pos]
    have : h * |z i| ≤ (r / (2 * M)) * M :=
      mul_le_mul (min_le_right _ _) hzi (abs_nonneg _) (by positivity)
    linarith [show (r / (2 * M)) * M = r / 2 from by field_simp [hM.ne'], half_lt_self hr]
  have hrem := hbound harg
  simp only [sub_zero, Real.sigmoid_zero, smul_eq_mul, Real.norm_eq_abs] at hrem
  have hdiff : (sigmoidIdentityLayer h).realizeAt Real.sigmoid (inDim_sigmoidIdentityLayer h)
      (outDim_sigmoidIdentityLayer h) z i - z i =
      (4 / h) * (Real.sigmoid (h * z i) - 2⁻¹ - (h * z i) * (1 / 4)) := by
    rw [realize_sigmoidIdentityLayer]; field_simp [hh_pos.ne']
  rw [Real.norm_eq_abs]; dsimp only [Pi.sub_apply]
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  have h1 : (4 / h) * |Real.sigmoid (h * z i) - 2⁻¹ - (h * z i) * (1 / 4)| ≤ 4 * η * |z i| :=
    (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by
      rw [abs_mul, abs_of_pos hh_pos]; field_simp [hh_pos.ne'])
  have h2 : 4 * η * |z i| ≤ 4 * η * M := mul_le_mul_of_nonneg_left hzi (by positivity)
  linarith [show 4 * η * M = δ / 2 from by dsimp [η]; field_simp [hM.ne']; ring]

/-- Compose `m` copies of `sigmoidIdentityLayer h` onto the output of `Φ : ANN` using
`NeuralNetwork.ANN.comp`, preserving `inDim` and `outDim` while adding `m` to `length`. -/
noncomputable def iterateCompIdentity (Φ : ANN) : ℕ → ℝ → ANN
  | 0, _ => Φ
  | m + 1, h =>
    let prev := iterateCompIdentity Φ m h
    if hp : prev.outDim = Φ.outDim then
      (sigmoidIdentityLayer (k := Φ.outDim) h).comp prev hp.symm
    else prev

@[simp, grind =] lemma iterateCompIdentity_zero (Φ : ANN) (h : ℝ) :
    iterateCompIdentity Φ 0 h = Φ := by rfl

@[simp, grind =] lemma outDim_iterateCompIdentity (Φ : ANN) (m : ℕ) (h : ℝ) :
    (iterateCompIdentity Φ m h).outDim = Φ.outDim := by
  induction m with | zero => rfl | succ _ _ => simp only [iterateCompIdentity]; split_ifs; rfl

lemma iterateCompIdentity_succ (Φ : ANN) (m : ℕ) (h : ℝ) :
    iterateCompIdentity Φ (m + 1) h =
      (sigmoidIdentityLayer (k := Φ.outDim) h).comp (iterateCompIdentity Φ m h)
        ((inDim_sigmoidIdentityLayer h).trans (outDim_iterateCompIdentity Φ m h).symm) := by
  simp only [iterateCompIdentity]
  split_ifs with hp
  · rfl
  · exact absurd (outDim_iterateCompIdentity Φ m h) hp

@[simp, grind =] lemma inDim_iterateCompIdentity (Φ : ANN) (m : ℕ) (h : ℝ) :
    (iterateCompIdentity Φ m h).inDim = Φ.inDim := by
  induction m with | zero => rfl | succ m ih => rw [iterateCompIdentity_succ, ANN.inDim_comp, ih]

@[simp, grind =] lemma length_iterateCompIdentity (Φ : ANN) (m : ℕ) (h : ℝ) :
    (iterateCompIdentity Φ m h).length = Φ.length + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterateCompIdentity_succ, ANN.length_comp, length_sigmoidIdentityLayer, ih]
    have h1 := Φ.one_le_length; omega

private lemma realizeAt_congr {Φ₁ Φ₂ : ANN} (hΦ : Φ₁ = Φ₂) (a : ℝ → ℝ) {m n : ℕ}
    (hin₁ : Φ₁.inDim = m) (hout₁ : Φ₁.outDim = n)
    (hin₂ : Φ₂.inDim = m) (hout₂ : Φ₂.outDim = n) (x : Fin m → ℝ) :
    Φ₁.realizeAt a hin₁ hout₁ x = Φ₂.realizeAt a hin₂ hout₂ x := by
  subst hΦ; rfl

lemma realizeAt_iterateCompIdentity (Φ : ANN) (m : ℕ) (h : ℝ) (a : ℝ → ℝ)
    {d₀ d₁ : ℕ} (hin : Φ.inDim = d₀) (hout : Φ.outDim = d₁) (x : Fin d₀ → ℝ) :
    (iterateCompIdentity Φ m h).realizeAt a
        ((inDim_iterateCompIdentity Φ m h).trans hin)
        ((outDim_iterateCompIdentity Φ m h).trans hout) x =
      castVec hout.symm
        (((sigmoidIdentityLayer (k := Φ.outDim) h).realizeAt a
          (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h))^[m]
          (Φ.realize a (castVec hin x))) := by
  subst hout; rw [castVec_rfl]
  induction m with
  | zero => rfl
  | succ m ih =>
    have hcongr := realizeAt_congr (iterateCompIdentity_succ Φ m h) a
      ((inDim_iterateCompIdentity Φ (m + 1) h).trans hin) (outDim_iterateCompIdentity Φ (m + 1) h)
      ((inDim_iterateCompIdentity Φ m h).trans hin) (outDim_sigmoidIdentityLayer h) x
    have hstep := ANN.realizeAt_comp (sigmoidIdentityLayer (k := Φ.outDim) h)
      (iterateCompIdentity Φ m h)
      ((inDim_sigmoidIdentityLayer h).trans (outDim_iterateCompIdentity Φ m h).symm) a
      ((inDim_iterateCompIdentity Φ m h).trans hin) (outDim_iterateCompIdentity Φ m h)
      (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h) (x := x)
    rw [hcongr, hstep, ih, Function.iterate_succ_apply']

private lemma exists_iterateCompIdentity_approx_compact (Φ : ANN) (m : ℕ)
    {K : Set (Fin Φ.inDim → ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ x ∈ K,
      ‖((sigmoidIdentityLayer (k := Φ.outDim) h).realizeAt Real.sigmoid
          (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h))^[m]
          (Φ.realize Real.sigmoid x) -
        Φ.realize Real.sigmoid x‖ < δ := by
  obtain ⟨R, hR⟩ := (hK.image (Φ.continuous_realize
    (contDiff_sigmoid' (k := 1)).continuous)).isBounded.exists_norm_le
  let M : ℝ := max R 0 + δ
  let η : ℝ := δ / (m + 1 : ℝ)
  obtain ⟨h, hh_pos, hstep⟩ := exists_sigmoidIdentityLayer_approx_compact
    (isCompact_closedBall (0 : Fin Φ.outDim → ℝ) M) (show 0 < η by positivity)
  refine ⟨h, hh_pos, fun x hx ↦ ?_⟩
  let g := (sigmoidIdentityLayer (k := Φ.outDim) h).realizeAt Real.sigmoid
    (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h)
  have hm_eq : (m : ℝ) * η = δ * ((m : ℝ) / ((m : ℝ) + 1)) := by dsimp [η]; ring
  have hm_lt : (m : ℝ) * η < δ := by
    rw [hm_eq]
    simpa using mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hδ
  have hind : ∀ j ≤ m, ‖g^[j] (Φ.realize Real.sigmoid x) - Φ.realize Real.sigmoid x‖ ≤ j * η := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ihj := ih (Nat.le_of_succ_le hj)
      have hmemB : g^[j] (Φ.realize Real.sigmoid x) ∈ Metric.closedBall 0 M := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy := (hR _ ⟨x, hx, rfl⟩).trans (le_max_left R 0)
        have h1 : ‖g^[j] (Φ.realize Real.sigmoid x)‖ ≤ j * η + max R 0 :=
          (norm_le_norm_sub_add _ _).trans (add_le_add ihj hy)
        have h2 : (j : ℝ) * η ≤ m * η := by gcongr; exact_mod_cast Nat.le_of_succ_le hj
        linarith
      rw [Function.iterate_succ_apply']
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add (hstep _ hmemB).le ihj).trans_eq (by push_cast; ring))
  exact (hind m le_rfl).trans_lt hm_lt

/-- **Arbitrary-Depth FNN Uniform Approximation (`L ≥ 2`)**: for every `L ≥ 2`, compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, continuous `f` on `K`, and `ε > 0`, there exists an `ANN` `Φ`
with `Φ.inDim = d`, `Φ.outDim = 1`, and `Φ.length = L` approximating `f` uniformly within `ε`
on `K`. -/
theorem exists_ann_depth_sigmoid_approx_compact {d L : ℕ} (hL : 2 ≤ L)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = L ∧
      ∀ x ∈ K, |Φ.realizeEuclidScalar Real.sigmoid hin hout x - f x| < ε := by
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox0⟩ :=
    exists_singleHiddenLayer_sigmoid_approx_compact hK hf (half_pos hε)
  let Φ₀ : ANN := ANN.singleHiddenLayer W₁ b₁ w₂ b₂
  obtain ⟨h, _, hcomp⟩ := exists_iterateCompIdentity_approx_compact Φ₀ (L - 2)
    (hK.image (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))) (half_pos hε)
  let Φ : ANN := iterateCompIdentity Φ₀ (L - 2) h
  have hin₀ : Φ₀.inDim = d := ANN.inDim_singleHiddenLayer W₁ b₁ w₂ b₂
  have hout₀ : Φ₀.outDim = 1 := ANN.outDim_singleHiddenLayer W₁ b₁ w₂ b₂
  refine ⟨Φ, (inDim_iterateCompIdentity _ _ _).trans hin₀,
    (outDim_iterateCompIdentity _ _ _).trans hout₀,
    by simp only [Φ, length_iterateCompIdentity, Φ₀, ANN.length_singleHiddenLayer]; omega,
    fun x hx ↦ ?_⟩
  have hreal : Φ.realizeEuclidScalar Real.sigmoid ((inDim_iterateCompIdentity _ _ _).trans hin₀)
      ((outDim_iterateCompIdentity _ _ _).trans hout₀) x =
      (((sigmoidIdentityLayer (k := Φ₀.outDim) h).realizeAt Real.sigmoid
        (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h))^[L - 2]
        (Φ₀.realize Real.sigmoid (castVec hin₀ x.ofLp))) ((0 : Fin 1).cast hout₀.symm) := by
    have h1 := congrFun
      (realizeAt_iterateCompIdentity Φ₀ (L - 2) h Real.sigmoid hin₀ hout₀ x.ofLp) 0
    rw [ANN.realizeEuclidScalar_apply]; dsimp only [Φ]; rw [h1, castVec_apply]
  have h0 : (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x =
      Φ₀.realize Real.sigmoid (castVec hin₀ x.ofLp) ((0 : Fin 1).cast hout₀.symm) := by
    rw [ANN.realizeEuclidScalar_singleHiddenLayer, show castVec hin₀ x.ofLp = x.ofLp from rfl,
      show ((0 : Fin 1).cast hout₀.symm) = 0 from rfl]
    exact (ANN.realize_singleHiddenLayer W₁ b₁ w₂ b₂ Real.sigmoid x.ofLp).symm
  have h1 : |Φ.realizeEuclidScalar Real.sigmoid ((inDim_iterateCompIdentity _ _ _).trans hin₀)
      ((outDim_iterateCompIdentity _ _ _).trans hout₀) x -
      (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x| <
      ε / 2 := by
    rw [hreal, h0]; exact (norm_le_pi_norm _ _).trans_lt (hcomp x.ofLp ⟨x, hx, rfl⟩)
  exact (abs_sub_le _ _ _).trans_lt (by linarith [happrox0 x hx])

private lemma abs_prod_sub_prod_le' {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {C η : ℝ}
    (hC : 1 ≤ C) (hη : 0 ≤ η) (ha : ∀ i ∈ s, |a i| ≤ C) (hb : ∀ i ∈ s, |b i| ≤ C)
    (hab : ∀ i ∈ s, |a i - b i| ≤ η) :
    |∏ i ∈ s, a i| ≤ C ^ s.card ∧
      |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * C ^ s.card * η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    simp only [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have hC0 : 0 ≤ C := by linarith
    obtain ⟨hpa, hih⟩ := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · rw [abs_mul, mul_comm]
      exact mul_le_mul hpa (ha i₀ (Finset.mem_insert_self i₀ s)) (abs_nonneg _) (pow_nonneg hC0 _)
    · have h1 : |(a i₀ - b i₀) * ∏ i ∈ s, a i| ≤ C ^ s.card * C * η := by
        rw [abs_mul]
        have := mul_le_mul (hab i₀ (Finset.mem_insert_self i₀ s)) hpa (abs_nonneg _) hη
        have : C ^ s.card * 1 * η ≤ C ^ s.card * C * η := by gcongr
        linarith
      have h2 : |b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| ≤
          (s.card : ℝ) * (C ^ s.card * C) * η := by
        rw [abs_mul]
        exact (mul_le_mul (hb i₀ (Finset.mem_insert_self i₀ s)) hih
          (abs_nonneg _) hC0).trans_eq (by ring)
      rw [show a i₀ * (∏ i ∈ s, a i) - b i₀ * (∏ i ∈ s, b i) =
        (a i₀ - b i₀) * (∏ i ∈ s, a i) + b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) from by ring]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Arbitrary-Depth SPINN Uniform Approximation (`L ≥ 2`)**: for `0 < d`, every `L ≥ 2`,
compact `K ⊆ EuclideanSpace ℝ (Fin d)`, continuous `f` on `K`, and `ε > 0`, there exists a
rank-`r` separable neural network `S` whose univariate body networks all have depth `L`
approximating `f` uniformly within `ε` on `K`. -/
theorem exists_separableANN_depth_sigmoid_approx_compact {d L : ℕ} (hd : 0 < d) (hL : 2 ≤ L)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN d r),
      (∀ i, (S.body i).length = L) ∧
      ∀ x ∈ K, |S.evalEuclid Real.sigmoid x - f x| < ε := by
  obtain ⟨r, S₀, hlen₀, happrox0⟩ :=
    exists_separableANN_sigmoid_approx_compact hd hK hf (half_pos hε)
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, ⟨fun i ↦ iterateCompIdentity (S₀.body i) (L - 2) 1,
        fun i ↦ by rw [inDim_iterateCompIdentity, S₀.body_inDim i],
        fun i ↦ by rw [outDim_iterateCompIdentity, S₀.body_outDim i]⟩,
      fun i ↦ by rw [length_iterateCompIdentity, hlen₀ i]; omega, fun x hx ↦ ?_⟩
    simpa [SeparableANN.evalEuclid_apply, SeparableANN.eval_zero_rank] using
      (happrox0 x hx).trans (half_lt_self hε)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  let Ki : Fin d → Set (Fin 1 → ℝ) := fun i ↦
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (fun _ : Fin 1 ↦ x.ofLp i)) '' K
  have hKi : ∀ i, IsCompact (Ki i) := fun i ↦
    hK.image (continuous_pi fun _ ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hcoord_bdd : ∀ (i : Fin d) (j : Fin r), ∃ Bi : ℝ, ∀ t ∈ Ki i,
      |(S₀.body i).realize Real.sigmoid (castVec (S₀.body_inDim i) t)
        (j.cast (S₀.body_outDim i).symm)| ≤ Bi := fun i j ↦ by
    obtain ⟨Bi, hBi⟩ := ((hKi i).image (((continuous_apply _).comp ((S₀.body i).continuous_realize
      (contDiff_sigmoid' (k := 1)).continuous)).comp
      (continuous_castVec (S₀.body_inDim i)))).isBounded.exists_norm_le
    exact ⟨Bi, fun t ht ↦ by simpa [Real.norm_eq_abs] using hBi _ ⟨t, ht, rfl⟩⟩
  choose B hB using hcoord_bdd
  let C : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin r, max (B i j) 0
  have hC1 : 1 ≤ C := by
    have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin r, max (B i j) 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    dsimp [C]; linarith
  let η : ℝ := min 1 ((ε / 2) / (2 * (r : ℝ) * (d : ℝ) * C ^ d))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hbody_all : ∀ i : Fin d, ∃ h : ℝ, 0 < h ∧ ∀ t ∈ Ki i,
      ‖((sigmoidIdentityLayer (k := (S₀.body i).outDim) h).realizeAt Real.sigmoid
          (inDim_sigmoidIdentityLayer h) (outDim_sigmoidIdentityLayer h))^[L - 2]
          ((S₀.body i).realize Real.sigmoid (castVec (S₀.body_inDim i) t)) -
        (S₀.body i).realize Real.sigmoid (castVec (S₀.body_inDim i) t)‖ < η := fun i ↦ by
    obtain ⟨h, hh_pos, hh⟩ := exists_iterateCompIdentity_approx_compact (S₀.body i) (L - 2)
      ((hKi i).image (continuous_castVec (S₀.body_inDim i))) hη_pos
    exact ⟨h, hh_pos, fun t ht ↦ hh _ ⟨t, ht, rfl⟩⟩
  choose h _ hh_approx using hbody_all
  let S : SeparableANN d r :=
    { body := fun i ↦ iterateCompIdentity (S₀.body i) (L - 2) (h i)
      body_inDim := fun i ↦ by rw [inDim_iterateCompIdentity, S₀.body_inDim i]
      body_outDim := fun i ↦ by rw [outDim_iterateCompIdentity, S₀.body_outDim i] }
  refine ⟨r, S, fun i ↦ by rw [length_iterateCompIdentity, hlen₀ i]; omega, fun x hx ↦ ?_⟩
  have hcoord_err : ∀ i j, |S.coordEval Real.sigmoid i j (x.ofLp i) -
      S₀.coordEval Real.sigmoid i j (x.ofLp i)| ≤ η := fun i j ↦ by
    rw [SeparableANN.coordEval_def, SeparableANN.coordEval_def]
    have hr_eq := realizeAt_iterateCompIdentity (S₀.body i) (L - 2) (h i) Real.sigmoid
      (S₀.body_inDim i) (S₀.body_outDim i) (fun _ ↦ x.ofLp i)
    have hc := realizeAt_congr (rfl : S.body i = iterateCompIdentity (S₀.body i) (L - 2) (h i))
      Real.sigmoid (S.body_inDim i) (S.body_outDim i)
      ((inDim_iterateCompIdentity _ _ _).trans (S₀.body_inDim i))
      ((outDim_iterateCompIdentity _ _ _).trans (S₀.body_outDim i)) (fun _ ↦ x.ofLp i)
    rw [hc, hr_eq, castVec_apply, ANN.realizeAt_apply]
    exact ((norm_le_pi_norm _ _).trans_lt (hh_approx i _ ⟨x, hx, rfl⟩)).le
  have hcoord0_le : ∀ i j, |S₀.coordEval Real.sigmoid i j (x.ofLp i)| ≤ C - 1 := fun i j ↦ by
    rw [SeparableANN.coordEval_def, ANN.realizeAt_apply]
    have h1 : max (B i j) 0 ≤ ∑ j' : Fin r, max (B i j') 0 :=
      Finset.single_le_sum (fun j' _ ↦ le_max_right (B i j') 0) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin r, max (B i j') 0 ≤ ∑ i' : Fin d, ∑ j' : Fin r, max (B i' j') 0 :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ le_max_right (B i' j') 0)
        (Finset.mem_univ i)
    have hCsub : ∑ i' : Fin d, ∑ j' : Fin r, max (B i' j') 0 = C - 1 := by dsimp [C]; ring
    exact (hB i j (fun _ ↦ x.ofLp i) ⟨x, hx, rfl⟩).trans
      ((le_max_left _ _).trans (h1.trans (h2.trans hCsub.le)))
  have hcoord_le : ∀ i j, |S.coordEval Real.sigmoid i j (x.ofLp i)| ≤ C := fun i j ↦ by
    have h1 : η ≤ 1 := min_le_left _ _
    have hadd := abs_add_le (S.coordEval Real.sigmoid i j (x.ofLp i) -
      S₀.coordEval Real.sigmoid i j (x.ofLp i)) (S₀.coordEval Real.sigmoid i j (x.ofLp i))
    rw [sub_add_cancel] at hadd; linarith [hcoord_err i j, hcoord0_le i j]
  have hsum_err : |S.evalEuclid Real.sigmoid x - S₀.evalEuclid Real.sigmoid x| < ε / 2 := by
    simp only [SeparableANN.evalEuclid_apply, SeparableANN.eval_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin r, |(∏ i : Fin d, S.coordEval Real.sigmoid i j (x.ofLp i)) -
        ∏ i : Fin d, S₀.coordEval Real.sigmoid i j (x.ofLp i)| ≤ (d : ℝ) * C ^ d * η := fun j ↦ by
      simpa using (abs_prod_sub_prod_le' Finset.univ hC1 hη_pos.le (fun i _ ↦ hcoord_le i j)
        (fun i _ ↦ (hcoord0_le i j).trans (by linarith)) (fun i _ ↦ hcoord_err i j)).2
    have hne : (r : ℝ) * ((d : ℝ) * C ^ d) ≠ 0 := by positivity
    calc |∑ j : Fin r, ((∏ i : Fin d, S.coordEval Real.sigmoid i j (x.ofLp i)) -
          ∏ i : Fin d, S₀.coordEval Real.sigmoid i j (x.ofLp i))|
        ≤ ∑ j : Fin r, ((d : ℝ) * C ^ d * η) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = (r : ℝ) * ((d : ℝ) * C ^ d) * η := by simp [mul_assoc]
      _ ≤ (r : ℝ) * ((d : ℝ) * C ^ d) * ((ε / 2) / (2 * (r : ℝ) * (d : ℝ) * C ^ d)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (ε / 2) / 2 := by field_simp [hne]
      _ < ε / 2 := half_lt_self (half_pos hε)
  exact (abs_sub_le _ _ _).trans_lt (by linarith [happrox0 x hx])

/-- **Arbitrary-Depth SPINN `L²(X × Y)` Approximation (`L ≥ 2`)**: for `0 < d₁ + d₂`, every
`L ≥ 2`, compact `X ⊆ ℝ^{d₁}` and `Y ⊆ ℝ^{d₂}`, and `φ ∈ L²(X × Y)`, every `ε > 0` admits a
rank-`r` separable neural network `S` whose univariate body networks all have depth `L`
approximating `φ` within `ε` in `L²(X × Y)`. -/
theorem spinn_depth_universal_approx_L2_prod {d₁ d₂ L : ℕ} (hd : 0 < d₁ + d₂) (hL : 2 ≤ L)
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {φ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (X ×ˢ Y))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
      (∀ i, (S.body i).length = L) ∧
      eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2 (volume.restrict (X ×ˢ Y)) <
        ENNReal.ofReal ε ∧
      Real.sqrt (∫ p in X ×ˢ Y, (φ p - spinnProdEval Real.sigmoid S p) ^ 2) < ε :=
  spinn_L2_approx_of_compact_approx hX hY hφ hε (fun S ↦ ∀ i, (S.body i).length = L)
    fun _ _ hK hψ _ hη ↦ exists_separableANN_depth_sigmoid_approx_compact hd hL hK hψ hη

end ArbitraryDepth

end Papers.arxiv_2403_06342
