module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxHyperplanes
public import Papers.arxiv_2410_09214.TraceLocalization
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Construction of the Representing Divergence-Measure Field from a Cauchy Flux

This module formalizes Section 8.1, Theorem 8.1 (`\label{thm:flux_construct}`, lines 3533–3563)
of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended Divergence-Measure Fields,
the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Coordinate assembly of vector measures**:
  `vectorMeasureOfCoords`, `coordSignedMeasure_vectorMeasureOfCoords`,
  `vectorMeasureOfCoords_coordSignedMeasure`, `variation_coordSignedMeasure_le`,
  `variation_vectorMeasureOfCoords_le_sum`, `integral_innerSL_eq_sum_coordSignedMeasure`.
- **Signed-measure Jordan Fubini helpers**:
  `integral_mulRR_eq_sub_jordan`, `integral_integral_mulRR_swap`, `integral_sub_left_volume`.
- **Theorem 8.1 (`\label{thm:flux_construct}`, `\label{eq:flux_general_integral}`,
  `\label{eq:Fj_eta_bound}`, lines 3533–3563)**:
  `hyperplaneFluxSliceMeasure`, `constructedFluxCoordMeasure`, `constructedFluxField`,
  `constructedFluxCoordMeasure_apply`, `constructedFluxField_ofLp_apply`,
  `abs_constructedFluxCoordMeasure_apply_le`, `variation_constructedFluxCoordMeasure_le`,
  `isConcentratedOn_constructedFluxField`, `variation_constructedFluxField_le`,
  `exists_representing_vectorMeasure_of_isCauchyFlux`, `integral_constructedFluxCoordMeasure_eq`.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Coordinate assembly and bilinear integral decomposition of vector measures -/

section CoordVectorMeasure

variable {X : Type*} [MeasurableSpace X] {m n : ℕ}

/-- Canonical embedding `r ↦ r • e_j` of `ℝ` into the `j`-th coordinate axis of `ℝ^m`. -/
noncomputable def singleSmulCLM (j : Fin m) : ℝ →L[ℝ] Euc (Fin m) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))

private lemma vectorMeasure_finset_sum_apply' {V ι : Type*} [NormedAddCommGroup V]
    (s : Finset ι) (f : ι → VectorMeasure X V) (A : Set X) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]

/-- Assemble an $\mathbb{R}^m$-valued vector measure from its $m$ coordinate signed measures. -/
noncomputable def vectorMeasureOfCoords (F : Fin m → SignedMeasure X) :
    VectorMeasure X (Euc (Fin m)) :=
  ∑ j : Fin m, (F j).mapRange (singleSmulCLM j).toAddMonoidHom (singleSmulCLM j).continuous

theorem vectorMeasureOfCoords_def (F : Fin m → SignedMeasure X) :
    vectorMeasureOfCoords F = ∑ j : Fin m,
      (F j).mapRange (singleSmulCLM j).toAddMonoidHom (singleSmulCLM j).continuous := (rfl)

@[simp]
theorem vectorMeasureOfCoords_ofLp_apply (F : Fin m → SignedMeasure X) (A : Set X) (j : Fin m) :
    (vectorMeasureOfCoords F A).ofLp j = F j A := by
  rw [vectorMeasureOfCoords_def, vectorMeasure_finset_sum_apply', WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_eq_single j]
  · simp [singleSmulCLM, EuclideanSpace.single]
  · intro i _ hij; simp [singleSmulCLM, EuclideanSpace.single, hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

@[simp]
theorem coordSignedMeasure_vectorMeasureOfCoords (F : Fin m → SignedMeasure X) (j : Fin m) :
    coordSignedMeasure (vectorMeasureOfCoords F) j = F j := by
  ext A _; rw [coordSignedMeasure_apply]; exact vectorMeasureOfCoords_ofLp_apply F A j

@[simp]
theorem vectorMeasureOfCoords_coordSignedMeasure (v : VectorMeasure X (Euc (Fin m))) :
    vectorMeasureOfCoords (coordSignedMeasure v) = v := by
  ext A _ j; simp

theorem variation_coordSignedMeasure_le (v : VectorMeasure X (Euc (Fin m))) (j : Fin m) :
    (coordSignedMeasure v j).variation ≤ v.variation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_
  calc ‖coordSignedMeasure v j E‖ₑ
      = ENNReal.ofReal ‖(v E).ofLp j‖ := by rw [coordSignedMeasure_apply, ← ofReal_norm]
    _ ≤ ENNReal.ofReal ‖v E‖ := ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (v E) j)
    _ = ‖v E‖ₑ := ofReal_norm _
    _ ≤ v.variation E := v.eNorm_measure_le_variation E

theorem variation_vectorMeasureOfCoords_le_sum (F : Fin m → SignedMeasure X) :
    (vectorMeasureOfCoords F).variation ≤ ∑ j : Fin m, (F j).variation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_
  have hdecomp : vectorMeasureOfCoords F E =
      ∑ j : Fin m, (F j E) • EuclideanSpace.single j (1 : ℝ) :=
    PiLp.ext fun j ↦ by simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖vectorMeasureOfCoords F E‖ₑ
      = ENNReal.ofReal ‖vectorMeasureOfCoords F E‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑ j : Fin m, ‖F j E‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hdecomp]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
    _ = ∑ j : Fin m, ‖F j E‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ ofReal_norm _
    _ ≤ ∑ j : Fin m, (F j).variation E :=
        Finset.sum_le_sum fun j _ ↦ (F j).eNorm_measure_le_variation E
    _ = (∑ j : Fin m, (F j).variation) E := by simp

theorem isConcentratedOn_vectorMeasureOfCoords {F : Fin n → SignM n} {E : Set (Euc (Fin n))}
    (hF : ∀ j, IsConcentratedOn (F j) E) :
    IsConcentratedOn (vectorMeasureOfCoords F) E := by
  rw [isConcentratedOn_iff]
  refine nonpos_iff_eq_zero.mp ((variation_vectorMeasureOfCoords_le_sum F Eᶜ).trans_eq ?_)
  simp [fun j ↦ isConcentratedOn_iff.mp (hF j)]

/-- Coordinate decomposition of $\int \mathbf{g} \cdot \mathrm{d}\mathbf{v}$ into scalar integrals
against `coordSignedMeasure v j`. -/
theorem integral_innerSL_eq_sum_coordSignedMeasure (v : VectorMeasure X (Euc (Fin m)))
    {g : X → Euc (Fin m)} (hg : v.Integrable g) :
    ∫ᵛ x, g x ∂[innerSL ℝ; v] =
      ∑ j : Fin m, ∫ᵛ x, (g x).ofLp j ∂[mulRR; coordSignedMeasure v j] := by
  have hg_eq : g = fun x ↦ ∑ j : Fin m, singleSmulCLM j ((g x).ofLp j) := by
    ext x i
    simp [WithLp.ofLp_sum, Finset.sum_apply, singleSmulCLM, EuclideanSpace.single, Pi.single_apply]
  let projCLM (j : Fin m) : Euc (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hgj (j : Fin m) : v.Integrable (fun x ↦ (g x).ofLp j) :=
    (projCLM j).integrable_comp (μ := v.variation) hg
  have hgj_smul (j : Fin m) : v.Integrable (fun x ↦ singleSmulCLM j ((g x).ofLp j)) :=
    (singleSmulCLM j).integrable_comp (μ := v.variation) (hgj j)
  conv_lhs => rw [hg_eq]
  rw [VectorMeasure.integral_finsetSum Finset.univ fun j _ ↦ hgj_smul j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL v (hgj j) (singleSmulCLM j)
    (projCLM j) (ContinuousLinearMap.id ℝ ℝ) (B := innerSL ℝ) (B' := mulRR)
    fun r y ↦ by
      change inner ℝ (singleSmulCLM j r) y = r * y.ofLp j
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [singleSmulCLM, EuclideanSpace.single, mul_comm]
      · intro i _ hij; simp [singleSmulCLM, EuclideanSpace.single, hij]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hmap : VectorMeasure.mapRangeL (projCLM j) v = coordSignedMeasure v j := by
    ext s _; simp [projCLM, coordSignedMeasure_apply]
  simpa [hmap] using hnat

end CoordVectorMeasure

/-! ### 2. Signed-measure Jordan Fubini helpers -/

section JordanFubini

private lemma mulRR_eq_lsmul_flip : mulRR = (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
  ext; simp

theorem integral_mulRR_eq_sub_jordan {α : Type*} [MeasurableSpace α] (s : SignedMeasure α)
    {f : α → ℝ} (hf : s.Integrable f) :
    ∫ᵛ x, f x ∂[mulRR; s] =
      ∫ x, f x ∂s.toJordanDecomposition.posPart -
        ∫ x, f x ∂s.toJordanDecomposition.negPart := by
  have hpos_le : s.toJordanDecomposition.posPart ≤ s.variation := by
    rw [← s.totalVariation_eq_variation, SignedMeasure.totalVariation]
    exact Measure.le_intro fun _ _ _ ↦ le_self_add
  have hneg_le : s.toJordanDecomposition.negPart ≤ s.variation := by
    rw [← s.totalVariation_eq_variation, SignedMeasure.totalVariation]
    exact Measure.le_intro fun _ _ _ ↦ le_add_self
  have hf_pos : s.toJordanDecomposition.posPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact hf.mono_measure hpos_le
  have hf_neg : s.toJordanDecomposition.negPart.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact hf.mono_measure hneg_le
  conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure hf_pos hf_neg, mulRR_eq_lsmul_flip,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

theorem integral_integral_mulRR_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [SFinite μ₁] (s : SignedMeasure β) {K : α → β → ℝ}
    (hK : Integrable (uncurry K) (μ₁.prod s.variation)) :
    (∫ a, (∫ᵛ b, K a b ∂[mulRR; s]) ∂μ₁) =
      ∫ᵛ b, (∫ a, K a b ∂μ₁) ∂[mulRR; s] := by
  have hpos_le : s.toJordanDecomposition.posPart ≤ s.variation := by
    rw [← s.totalVariation_eq_variation, SignedMeasure.totalVariation]
    exact Measure.le_intro fun _ _ _ ↦ le_self_add
  have hneg_le : s.toJordanDecomposition.negPart ≤ s.variation := by
    rw [← s.totalVariation_eq_variation, SignedMeasure.totalVariation]
    exact Measure.le_intro fun _ _ _ ↦ le_add_self
  have hK_pos : Integrable (uncurry K) (μ₁.prod s.toJordanDecomposition.posPart) :=
    hK.mono_measure (Measure.prod_mono le_rfl hpos_le)
  have hK_neg : Integrable (uncurry K) (μ₁.prod s.toJordanDecomposition.negPart) :=
    hK.mono_measure (Measure.prod_mono le_rfl hneg_le)
  have hae_b : ∀ᵐ a ∂μ₁, s.Integrable (K a) := by simpa [uncurry] using hK.prod_right_ae
  have hint_b : s.Integrable (fun b ↦ ∫ a, K a b ∂μ₁) := by
    simpa [uncurry] using hK.integral_prod_right
  have hlhs_congr : (fun a ↦ ∫ᵛ b, K a b ∂[mulRR; s]) =ᵐ[μ₁]
      fun a ↦ (∫ b, K a b ∂s.toJordanDecomposition.posPart) -
        (∫ b, K a b ∂s.toJordanDecomposition.negPart) :=
    hae_b.mono fun a ha ↦ integral_mulRR_eq_sub_jordan s ha
  have hpos_left : Integrable (fun a ↦ ∫ b, K a b ∂s.toJordanDecomposition.posPart) μ₁ := by
    simpa [uncurry] using hK_pos.integral_prod_left
  have hneg_left : Integrable (fun a ↦ ∫ b, K a b ∂s.toJordanDecomposition.negPart) μ₁ := by
    simpa [uncurry] using hK_neg.integral_prod_left
  rw [integral_congr_ae hlhs_congr, integral_sub hpos_left hneg_left,
    integral_integral_swap hK_pos, integral_integral_swap hK_neg,
    integral_mulRR_eq_sub_jordan s hint_b]

theorem integral_sub_left_volume {G : Type*} [NormedAddCommGroup G] [MeasureSpace G]
    [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsAddHaarMeasure (volume : Measure G)] (x : G) (f : G → ℝ) :
    (∫ y : G, f (x - y) ∂volume) = ∫ z : G, f z ∂volume := by
  simpa [Homeomorph.subLeft_apply] using
    (volume.measurePreserving_sub_left x).integral_comp
      (Homeomorph.subLeft x).measurableEmbedding f

end JordanFubini

/-! ### 3. Theorem 8.1: Construction of the representing vector measure -/

section FluxFieldConstruction

variable {n : ℕ}

/-- Slice signed measure $\tau_{j,t} = \mathbf{1}_{\mathbb{R} \setminus \mathcal{K}_j}(t)\,
\mathcal{F}_{H_{j,+}^t}$ concentrated on $\Omega \cap \partial H_{j,+}^t$. -/
noncomputable def hyperplaneFluxSliceMeasure (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (t : ℝ) : SignM n := by
  classical
  exact if t ∈ badHyperplaneSetK Ω σ μ j then 0
    else extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)

theorem hyperplaneFluxSliceMeasure_def (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (t : ℝ) :
    hyperplaneFluxSliceMeasure Ω σ μ ℱ j t = (by
      classical
      exact if t ∈ badHyperplaneSetK Ω σ μ j then 0
        else extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)) := (rfl)

theorem isConcentratedOn_hyperplaneFluxSliceMeasure (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (t : ℝ) :
    IsConcentratedOn (hyperplaneFluxSliceMeasure Ω σ μ ℱ j t) (Ω ∩ coordHyperplane j t) := by
  classical
  rw [hyperplaneFluxSliceMeasure_def]
  split_ifs
  · exact isConcentratedOn_zero _
  · simp

theorem hyperplaneFluxSliceMeasure_apply_eq_map (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (t : ℝ) {S : Set (Euc (Fin n))} (hS : MeasurableSet S) :
    hyperplaneFluxSliceMeasure Ω σ μ ℱ j t S = hyperplaneFluxMap Ω σ μ ℱ j S t := by
  classical
  by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
  · simp [hyperplaneFluxSliceMeasure_def, ht]
  · rw [hyperplaneFluxSliceMeasure_def, ite_eq_right ht, hyperplaneFluxMap_of_notMem ht]
    have hH := measurableSet_coordHyperplane j t
    have hconc0 : IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t))
        (Ω ∩ coordHyperplane j t) := by
      simp
    have hconc : IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t))
        (coordHyperplane j t) :=
      hconc0.mono inter_subset_right
    have h0 : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S \ coordHyperplane j t) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hH.compl).mp (isConcentratedOn_iff.mp hconc) _
        (fun _ hx ↦ hx.2) (hS.diff hH)
    conv_lhs => rw [← Set.inter_union_sdiff S (coordHyperplane j t)]
    rw [(extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)).of_union
      (disjoint_sdiff_self_right.mono_left inter_subset_right) (hS.inter hH) (hS.diff hH),
      h0, add_zero]

theorem variation_hyperplaneFluxSliceMeasure_le {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (t : ℝ) :
    (hyperplaneFluxSliceMeasure Ω σ μ ℱ j t).variation ≤ hyperplaneCollarLimit Ω μ j t := by
  classical
  rw [hyperplaneFluxSliceMeasure_def]
  split_ifs with ht
  · rw [VectorMeasure.variation_zero]; exact Measure.zero_le _
  · have ht_mu : t ∉ badHyperplaneSetMu Ω μ j := fun hm ↦
      ht (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ j (Or.inl hm))
    exact variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ ht_mu

private noncomputable def constructedFluxCoordMeasureAux {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) : SignM n := by
  let _ := hℱ.isFiniteMeasure_mu
  classical
  let I : Set (Euc (Fin n)) → ℝ := fun B ↦
    if MeasurableSet B then ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j B t ∂volume else 0
  have hadd {A B : Set (Euc (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hdisj : Disjoint A B) :
      ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j (A ∪ B) t ∂volume =
        (∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j A t ∂volume) +
          (∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j B t ∂volume) := by
    have hpt (t : ℝ) : hyperplaneFluxMap Ω σ μ ℱ j (A ∪ B) t =
        hyperplaneFluxMap Ω σ μ ℱ j A t + hyperplaneFluxMap Ω σ μ ℱ j B t := by
      rw [← hyperplaneFluxSliceMeasure_apply_eq_map Ω σ μ ℱ j t (hA.union hB),
        ← hyperplaneFluxSliceMeasure_apply_eq_map Ω σ μ ℱ j t hA,
        ← hyperplaneFluxSliceMeasure_apply_eq_map Ω σ μ ℱ j t hB]
      exact (hyperplaneFluxSliceMeasure Ω σ μ ℱ j t).of_union hdisj hA hB
    simp_rw [hpt]
    exact integral_add (integrable_hyperplaneFluxMap hℱ j hA)
      (integrable_hyperplaneFluxMap hℱ j hB)
  have hbound {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
      |∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j B t ∂volume| ≤ (μ B).toReal :=
    abs_integral_le_integral_abs.trans (integral_abs_hyperplaneFluxMap_le hℱ j hB)
  refine
    { measureOf' := I
      empty' := by simp [I, hyperplaneFluxMap_def]
      not_measurable' := fun B hB ↦ by simp [I, hB]
      m_iUnion' := fun f hf hdisj ↦ ?_ }
  have hfin_sum (u : Finset ℕ) :
      ∑ k ∈ u, ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j (f k) t ∂volume =
        ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j (⋃ k ∈ u, f k) t ∂volume := by
    induction u using Finset.induction_on with
    | empty => simp [hyperplaneFluxMap_def]
    | insert a u hau ih =>
      rw [Finset.sum_insert hau, ih]
      have hd : Disjoint (f a) (⋃ k ∈ u, f k) :=
        disjoint_iUnion₂_right.mpr fun k hk ↦ hdisj (fun h ↦ hau (h ▸ hk))
      rw [← hadd (hf a) (u.measurableSet_biUnion fun k _ ↦ hf k) hd]
      congr 1; ext x; simp
  have hsum_norm : Summable (fun k : ℕ ↦ ‖I (f k)‖) := by
    refine summable_of_sum_le (c := (μ univ).toReal) (fun _ ↦ norm_nonneg _) fun u ↦ ?_
    calc ∑ k ∈ u, ‖I (f k)‖
        ≤ ∑ k ∈ u, (μ (f k)).toReal := Finset.sum_le_sum fun k _ ↦ by
            simpa [I, hf k, Real.norm_eq_abs] using hbound (hf k)
      _ = (∑ k ∈ u, μ (f k)).toReal :=
            (ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ (f k)).symm
      _ = (μ (⋃ k ∈ u, f k)).toReal := by
            rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) fun k _ ↦ hf k]
      _ ≤ (μ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
  rw [(Summable.of_norm hsum_norm).hasSum_iff_tendsto_nat]
  have hS_m : MeasurableSet (⋃ k, f k) := MeasurableSet.iUnion hf
  let R : ℕ → Set (Euc (Fin n)) := fun M ↦ ⋃ k ≥ M, f k
  have hR_m (M : ℕ) : MeasurableSet (R M) :=
    MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hf k
  have hR_anti : Antitone R := fun _ _ hle ↦
    iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hle.trans hk) subset_rfl
  have hR_inter : (⋂ M, R M) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨k₀, -, hxk₀⟩ := mem_iUnion₂.mp (mem_iInter.mp hx 0)
    obtain ⟨k₁, hk₁, hxk₁⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (k₀ + 1))
    exact disjoint_left.mp (hdisj (by omega : k₀ ≠ k₁)) hxk₀ hxk₁
  have hR_tend : Tendsto (fun M ↦ (μ (R M)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun M ↦ (hR_m M).nullMeasurableSet) hR_anti
      ⟨0, measure_ne_top μ (R 0)⟩
    rw [hR_inter, measure_empty] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hR_tend
  have hsplit_M : (⋃ k, f k) = (⋃ k ∈ Finset.range M, f k) ∪ R M := by
    ext x; simp only [R, mem_iUnion, mem_union, Finset.mem_range]
    exact ⟨fun ⟨k, hxk⟩ ↦ (lt_or_ge k M).imp (fun h ↦ ⟨k, h, hxk⟩) (fun h ↦ ⟨k, h, hxk⟩),
      fun h ↦ h.elim (fun ⟨k, _, hxk⟩ ↦ ⟨k, hxk⟩) (fun ⟨k, _, hxk⟩ ↦ ⟨k, hxk⟩)⟩
  have hdisj_M : Disjoint (⋃ k ∈ Finset.range M, f k) (R M) :=
    disjoint_iUnion₂_left.mpr fun i hi ↦ disjoint_iUnion₂_right.mpr fun j hj ↦
      hdisj (by have := Finset.mem_range.mp hi; omega)
  have hdiff : (∑ k ∈ Finset.range M, I (f k)) - I (⋃ k, f k) =
      -∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j (R M) t ∂volume := by
    simp only [I, hf, ↓reduceIte, hS_m]
    rw [hfin_sum (Finset.range M), hsplit_M,
      hadd ((Finset.range M).measurableSet_biUnion fun k _ ↦ hf k) (hR_m M) hdisj_M]
    ring
  rw [hdiff, norm_neg, Real.norm_eq_abs]
  exact hbound (hR_m M)

/-- **$j$-th coordinate signed measure $F_j$ of the constructed field** (Theorem 8.1,
`\label{thm:flux_construct}`, `\label{eq:flux_general_integral}`), totalized to `0` outside
`IsCauchyFlux`. -/
noncomputable def constructedFluxCoordMeasure (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) : SignM n := by
  classical
  exact if h : IsCauchyFlux Ω σ μ ℱ then constructedFluxCoordMeasureAux h j else 0

theorem constructedFluxCoordMeasure_of_not_isCauchyFlux {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : ¬ IsCauchyFlux Ω σ μ ℱ) (j : Fin n) :
    constructedFluxCoordMeasure Ω σ μ ℱ j = 0 := by
  classical
  unfold constructedFluxCoordMeasure
  exact dite_eq_right hℱ

/-- **Vector measure $\mathbf{F} = (F_1, \dots, F_n)$ constructed from a Cauchy flux**
(Theorem 8.1, `\label{thm:flux_construct}`). -/
noncomputable def constructedFluxField (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : VecM n :=
  vectorMeasureOfCoords (constructedFluxCoordMeasure Ω σ μ ℱ)

theorem constructedFluxField_def (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) :
    constructedFluxField Ω σ μ ℱ =
      vectorMeasureOfCoords (constructedFluxCoordMeasure Ω σ μ ℱ) := (rfl)

@[simp]
theorem coordSignedMeasure_constructedFluxField (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (j : Fin n) :
    coordSignedMeasure (constructedFluxField Ω σ μ ℱ) j =
      constructedFluxCoordMeasure Ω σ μ ℱ j :=
  coordSignedMeasure_vectorMeasureOfCoords _ j

theorem constructedFluxCoordMeasure_apply_eq_integral_map {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    constructedFluxCoordMeasure Ω σ μ ℱ j S =
      ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j S t ∂volume := by
  classical
  unfold constructedFluxCoordMeasure
  rw [dite_eq_left hℱ]
  change (if MeasurableSet S then ∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j S t ∂volume else 0) = _
  rw [ite_eq_left hS]

/-- **Equation (8.2) (`\label{eq:flux_general_integral}`)**: evaluation of $F_j(S)$ by integrating
hyperplane slice fluxes over $t \in \mathbb{R}$. -/
theorem constructedFluxCoordMeasure_apply {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    constructedFluxCoordMeasure Ω σ μ ℱ j S =
      ∫ t : ℝ, extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t) ∂volume := by
  rw [constructedFluxCoordMeasure_apply_eq_integral_map hℱ j hS]
  exact integral_congr_ae (hyperplaneFluxMap_ae_eq hℱ j)

/-- Coordinate evaluation formula `\eqref{eq:flux_general_integral}` for `constructedFluxField`. -/
theorem constructedFluxField_ofLp_apply {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    (constructedFluxField Ω σ μ ℱ S).ofLp j =
      ∫ t : ℝ, extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t) ∂volume := by
  rw [constructedFluxField_def, vectorMeasureOfCoords_ofLp_apply,
    constructedFluxCoordMeasure_apply hℱ j hS]

/-- **Equation (8.3) (`\label{eq:Fj_eta_bound}`)**: $|F_j(S)| \le \mu(S)$ for all Borel $S$. -/
theorem abs_constructedFluxCoordMeasure_apply_le {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    |constructedFluxCoordMeasure Ω σ μ ℱ j S| ≤ (μ S).toReal := by
  rw [constructedFluxCoordMeasure_apply_eq_integral_map hℱ j hS]
  exact abs_integral_le_integral_abs.trans (integral_abs_hyperplaneFluxMap_le hℱ j hS)

/-- **Total-variation bound $|F_j| \le \mu$** (Theorem 8.1, `\label{thm:flux_construct}`). -/
theorem variation_constructedFluxCoordMeasure_le {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) :
    (constructedFluxCoordMeasure Ω σ μ ℱ j).variation ≤ μ := by
  let _ := hℱ.isFiniteMeasure_mu
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (abs_constructedFluxCoordMeasure_apply_le hℱ j hE)).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top μ E))

theorem isConcentratedOn_constructedFluxCoordMeasure (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (j : Fin n) :
    IsConcentratedOn (constructedFluxCoordMeasure Ω σ μ ℱ j) Ω := by
  classical
  by_cases hℱ : IsCauchyFlux Ω σ μ ℱ
  · rw [isConcentratedOn_iff]
    exact nonpos_iff_eq_zero.mp ((variation_constructedFluxCoordMeasure_le hℱ j Ωᶜ).trans_eq
      (isMeasureConcentratedOn_iff.mp hℱ.isMeasureConcentratedOn_mu))
  · rw [constructedFluxCoordMeasure_of_not_isCauchyFlux hℱ]; exact isConcentratedOn_zero Ω

theorem isConcentratedOn_constructedFluxField (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) :
    IsConcentratedOn (constructedFluxField Ω σ μ ℱ) Ω :=
  isConcentratedOn_vectorMeasureOfCoords (isConcentratedOn_constructedFluxCoordMeasure Ω σ μ ℱ)

theorem variation_constructedFluxField_le {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    (constructedFluxField Ω σ μ ℱ).variation ≤ n • μ := by
  refine (variation_vectorMeasureOfCoords_le_sum _).trans ?_
  calc ∑ j : Fin n, (constructedFluxCoordMeasure Ω σ μ ℱ j).variation
      ≤ ∑ _ : Fin n, μ := Finset.sum_le_sum fun j _ ↦ variation_constructedFluxCoordMeasure_le hℱ j
    _ = n • μ := by simp

/-- **Theorem 8.1 (`\label{thm:flux_construct}`)**: existence of $\mathbf{F} \in
\mathcal{M}(\Omega, \mathbb{R}^n)$ with $|F_j| \le \mu$ and integral formula
`\eqref{eq:flux_general_integral}`. -/
theorem exists_representing_vectorMeasure_of_isCauchyFlux {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    ∃ F : VecM n, IsConcentratedOn F Ω ∧
      (∀ j : Fin n, (coordSignedMeasure F j).variation ≤ μ) ∧
      ∀ (j : Fin n) (S : Set (Euc (Fin n))), MeasurableSet S →
        coordSignedMeasure F j S =
          ∫ t : ℝ, extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
            (S ∩ coordHyperplane j t) ∂volume :=
  ⟨constructedFluxField Ω σ μ ℱ, isConcentratedOn_constructedFluxField Ω σ μ ℱ,
    fun j ↦ by simpa using variation_constructedFluxCoordMeasure_le hℱ j,
    fun j S hS ↦ by simpa using constructedFluxCoordMeasure_apply hℱ j hS⟩

/-- Disintegration of scalar integrals against `constructedFluxCoordMeasure` into slice integrals
against `hyperplaneFluxSliceMeasure` (`main.tex` line 3597). -/
theorem integral_constructedFluxCoordMeasure_eq {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) {g : Euc (Fin n) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Integrable (fun t : ℝ ↦ ∫ᵛ y, g y ∂[mulRR; hyperplaneFluxSliceMeasure Ω σ μ ℱ j t]) volume ∧
      ∫ᵛ y, g y ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j] =
        ∫ t : ℝ, (∫ᵛ y, g y ∂[mulRR; hyperplaneFluxSliceMeasure Ω σ μ ℱ j t]) ∂volume := by
  let _ := hℱ.isFiniteMeasure_mu
  let τ : ℝ → SignM n := hyperplaneFluxSliceMeasure Ω σ μ ℱ j
  let F_j : SignM n := constructedFluxCoordMeasure Ω σ μ ℱ j
  have hH_int : Integrable (fun t : ℝ ↦ (hyperplaneCollarLimit Ω μ j t univ).toReal) volume :=
    integrable_hyperplaneCollarLimit_toReal hℱ.isOpen_domain hℱ.isMeasureConcentratedOn_mu j
      MeasurableSet.univ
  have hmul_norm : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
  have hτ_var_le (t : ℝ) : (τ t).variation.real univ ≤
      (hyperplaneCollarLimit Ω μ j t univ).toReal := by
    rw [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (variation_hyperplaneFluxSliceMeasure_le hℱ j t univ)
  have hind {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (c : ℝ) :
      Integrable (fun t : ℝ ↦ ∫ᵛ y, E.indicator (fun _ ↦ c) y ∂[mulRR; τ t]) volume ∧
        ∫ᵛ y, E.indicator (fun _ ↦ c) y ∂[mulRR; F_j] =
          ∫ t : ℝ, (∫ᵛ y, E.indicator (fun _ ↦ c) y ∂[mulRR; τ t]) ∂volume := by
    have hpt (t : ℝ) : ∫ᵛ y, E.indicator (fun _ ↦ c) y ∂[mulRR; τ t] =
        c * hyperplaneFluxMap Ω σ μ ℱ j E t := by
      rw [VectorMeasure.integral_indicator_const c hE, mul_apply',
        hyperplaneFluxSliceMeasure_apply_eq_map Ω σ μ ℱ j t hE]
    simp_rw [hpt]
    refine ⟨(integrable_hyperplaneFluxMap hℱ j hE).const_mul c, ?_⟩
    rw [VectorMeasure.integral_indicator_const c hE, mul_apply', integral_const_mul]
    congr 1
    exact constructedFluxCoordMeasure_apply_eq_integral_map hℱ j hE
  have hfin_sum (S : Finset ℤ) (E : ℤ → Set (Euc (Fin n)))
      (hEm : ∀ m ∈ S, MeasurableSet (E m)) (c : ℤ → ℝ) :
      (∀ v : SignM n, v.Integrable (fun y ↦ ∑ m ∈ S, (E m).indicator (fun _ ↦ c m) y)) ∧
        Integrable
          (fun t : ℝ ↦ ∫ᵛ y, (∑ m ∈ S, (E m).indicator (fun _ ↦ c m) y) ∂[mulRR; τ t]) volume ∧
        ∫ᵛ y, (∑ m ∈ S, (E m).indicator (fun _ ↦ c m) y) ∂[mulRR; F_j] =
          ∫ t : ℝ, (∫ᵛ y, (∑ m ∈ S, (E m).indicator (fun _ ↦ c m) y) ∂[mulRR; τ t]) ∂volume := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S haS ih =>
      have haE := hEm a (Finset.mem_insert_self a S)
      have hSE : ∀ m ∈ S, MeasurableSet (E m) := fun m hm ↦ hEm m (Finset.mem_insert_of_mem hm)
      obtain ⟨hint_vS, hint_S, heq_S⟩ := ih hSE
      obtain ⟨hint_a, heq_a⟩ := hind haE (c a)
      have hint_va (v : SignM n) : v.Integrable ((E a).indicator (fun _ ↦ c a)) :=
        (integrable_const (c a)).indicator haE
      have hint_vins (v : SignM n) :
          v.Integrable (fun y ↦ ∑ m ∈ insert a S, (E m).indicator (fun _ ↦ c m) y) := by
        simp_rw [Finset.sum_insert haS]
        exact (hint_va v).add (hint_vS v)
      have hsplit_τ (t : ℝ) :
          (∫ᵛ y, (∑ m ∈ insert a S, (E m).indicator (fun _ ↦ c m) y) ∂[mulRR; τ t]) =
            (∫ᵛ y, (E a).indicator (fun _ ↦ c a) y ∂[mulRR; τ t]) +
              (∫ᵛ y, (∑ m ∈ S, (E m).indicator (fun _ ↦ c m) y) ∂[mulRR; τ t]) := by
        simp_rw [Finset.sum_insert haS]
        exact VectorMeasure.integral_fun_add (hint_va (τ t)) (hint_vS (τ t))
      refine ⟨hint_vins, ?_, ?_⟩
      · simp_rw [hsplit_τ]; exact hint_a.add hint_S
      · simp_rw [hsplit_τ, Finset.sum_insert haS]
        rw [VectorMeasure.integral_fun_add (hint_va F_j) (hint_vS F_j), heq_a, heq_S,
          integral_add hint_a hint_S]
  let M : ℕ := Nat.ceil (max C 0) + 1
  have hM_ge (y : Euc (Fin n)) : |g y| ≤ (M : ℝ) := by
    calc |g y| ≤ max C 0 := (hC y).trans (le_max_left C 0)
      _ ≤ Nat.ceil (max C 0) := Nat.le_ceil _
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
  let Bnd : ℕ → ℤ := fun k ↦ ((k : ℤ) + 1) * (M : ℤ) + 1
  let s : ℕ → Euc (Fin n) → ℝ := fun k y ↦
    ∑ m ∈ Finset.Icc (-Bnd k) (Bnd k),
      ({z : Euc (Fin n) | ⌊((k : ℝ) + 1) * g z⌋ = m}).indicator
        (fun _ ↦ (m : ℝ) / ((k : ℝ) + 1)) y
  have hs_val (k : ℕ) (y : Euc (Fin n)) :
      s k y = (⌊((k : ℝ) + 1) * g y⌋ : ℝ) / ((k : ℝ) + 1) := by
    let m₀ : ℤ := ⌊((k : ℝ) + 1) * g y⌋
    have hgy_abs := abs_le.mp (hM_ge y)
    have hm₀_mem : m₀ ∈ Finset.Icc (-Bnd k) (Bnd k) := by
      rw [Finset.mem_Icc]
      have hlo : ((-Bnd k : ℤ) : ℝ) ≤ ((k : ℝ) + 1) * g y - 1 := by
        push_cast [Bnd]; nlinarith [hgy_abs.1]
      have hhi : ((k : ℝ) + 1) * g y ≤ (Bnd k : ℝ) := by
        push_cast [Bnd]; nlinarith [hgy_abs.2]
      exact ⟨Int.le_floor.mpr (by linarith [Int.sub_one_lt_floor (((k : ℝ) + 1) * g y)]),
        Int.floor_le_iff.mpr (by linarith)⟩
    dsimp [s]
    rw [Finset.sum_eq_single m₀]
    · simp [m₀]
    · intro m _ hm; simp [m₀, hm.symm]
    · exact fun h ↦ absurd hm₀_mem h
  have hs_err (k : ℕ) (y : Euc (Fin n)) : |s k y - g y| ≤ 1 / ((k : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hs_val k y, abs_le]
    have hfl1 := Int.floor_le (((k : ℝ) + 1) * g y)
    have hfl2 := Int.lt_floor_add_one (((k : ℝ) + 1) * g y)
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hk_pos]
      have h1 : (-(1 / ((k : ℝ) + 1)) + g y) * ((k : ℝ) + 1) = ((k : ℝ) + 1) * g y - 1 := by
        field_simp; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
      have h2 : (1 / ((k : ℝ) + 1) + g y) * ((k : ℝ) + 1) = ((k : ℝ) + 1) * g y + 1 := by
        field_simp; ring
      linarith
  have hs_bdd (k : ℕ) (y : Euc (Fin n)) : |s k y| ≤ (M : ℝ) + 1 := by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith [abs_sub_abs_le_abs_sub (s k y) (g y), hs_err k y, hM_ge y]
  have hs_meas_step (k : ℕ) :
      Integrable (fun t : ℝ ↦ ∫ᵛ y, s k y ∂[mulRR; τ t]) volume ∧
        ∫ᵛ y, s k y ∂[mulRR; F_j] = ∫ t : ℝ, (∫ᵛ y, s k y ∂[mulRR; τ t]) ∂volume := by
    exact (hfin_sum (Finset.Icc (-Bnd k) (Bnd k)) _
      (fun m _ ↦ (hg.const_mul ((k : ℝ) + 1)).floor (measurableSet_singleton m)) _).2
  have hτ_diff_le (k : ℕ) (t : ℝ) :
      |(∫ᵛ y, s k y ∂[mulRR; τ t]) - (∫ᵛ y, g y ∂[mulRR; τ t])| ≤
        (1 / ((k : ℝ) + 1)) * (hyperplaneCollarLimit Ω μ j t univ).toReal := by
    have hs_int : (τ t).Integrable (s k) := Integrable.of_bound
      ((Finset.measurable_sum _ fun m _ ↦ measurable_const.indicator
        ((hg.const_mul _).floor (measurableSet_singleton m))).aestronglyMeasurable) ((M : ℝ) + 1)
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hs_bdd k y))
    have hg_int : (τ t).Integrable g := Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hM_ge y))
    rw [← VectorMeasure.integral_fun_sub hs_int hg_int, ← Real.norm_eq_abs]
    calc ‖∫ᵛ y, (s k y - g y) ∂[mulRR; τ t]‖
        ≤ (1 / ((k : ℝ) + 1)) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (τ t).variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hs_err k y))
      _ ≤ (1 / ((k : ℝ) + 1)) * (hyperplaneCollarLimit Ω μ j t univ).toReal :=
          mul_le_mul (mul_le_of_le_one_right (by positivity) hmul_norm) (hτ_var_le t)
            measureReal_nonneg (by positivity)
  have hpt_lim (t : ℝ) : Tendsto (fun k ↦ ∫ᵛ y, s k y ∂[mulRR; τ t]) atTop
      (𝓝 (∫ᵛ y, g y ∂[mulRR; τ t])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (Real.norm_eq_abs _).trans_le (hτ_diff_le k t))
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _)
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ ∫ᵛ y, g y ∂[mulRR; τ t]) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hs_meas_step k).1.aestronglyMeasurable)
      (ae_of_all _ hpt_lim)
  have hτ_g_bound (t : ℝ) : ‖∫ᵛ y, g y ∂[mulRR; τ t]‖ ≤
      ((M : ℝ) + 1) * (hyperplaneCollarLimit Ω μ j t univ).toReal := by
    calc ‖∫ᵛ y, g y ∂[mulRR; τ t]‖
        ≤ (M : ℝ) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (τ t).variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hM_ge y))
      _ ≤ ((M : ℝ) + 1) * (hyperplaneCollarLimit Ω μ j t univ).toReal :=
          mul_le_mul ((mul_le_of_le_one_right (Nat.cast_nonneg M) hmul_norm).trans (by linarith))
            (hτ_var_le t) measureReal_nonneg (by positivity)
  have hint_g : Integrable (fun t : ℝ ↦ ∫ᵛ y, g y ∂[mulRR; τ t]) volume :=
    (hH_int.const_mul ((M : ℝ) + 1)).mono' haesm (ae_of_all _ hτ_g_bound)
  refine ⟨hint_g, ?_⟩
  have htend_rhs : Tendsto (fun k ↦ ∫ t : ℝ, (∫ᵛ y, s k y ∂[mulRR; τ t]) ∂volume) atTop
      (𝓝 (∫ t : ℝ, (∫ᵛ y, g y ∂[mulRR; τ t]) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ ((M : ℝ) + 1) * (hyperplaneCollarLimit Ω μ j t univ).toReal)
      (fun k ↦ (hs_meas_step k).1.aestronglyMeasurable) (hH_int.const_mul _)
      (fun k ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ hpt_lim)
    calc ‖∫ᵛ y, s k y ∂[mulRR; τ t]‖
        ≤ ((M : ℝ) + 1) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (τ t).variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hs_bdd k y))
      _ ≤ ((M : ℝ) + 1) * (hyperplaneCollarLimit Ω μ j t univ).toReal :=
          mul_le_mul (mul_le_of_le_one_right (by positivity) hmul_norm) (hτ_var_le t)
            measureReal_nonneg (by positivity)
  have htend_lhs : Tendsto (fun k ↦ ∫ᵛ y, s k y ∂[mulRR; F_j]) atTop
      (𝓝 (∫ᵛ y, g y ∂[mulRR; F_j])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by
        simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (F_j.variation.real univ))
    have hs_int : F_j.Integrable (s k) := Integrable.of_bound
      ((Finset.measurable_sum _ fun m _ ↦ measurable_const.indicator
        ((hg.const_mul _).floor (measurableSet_singleton m))).aestronglyMeasurable) ((M : ℝ) + 1)
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hs_bdd k y))
    have hg_int : F_j.Integrable g := Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hM_ge y))
    rw [← VectorMeasure.integral_fun_sub hs_int hg_int]
    exact (VectorMeasure.norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hs_err k y))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity) hmul_norm)
        measureReal_nonneg)
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' (Eventually.of_forall fun k ↦
    (hs_meas_step k).2.symm))

end FluxFieldConstruction

/-! ### 4. Coordinate-splitting homeomorphism, box tents, and finite-sum Bochner helpers -/

section RecoveryHelpers

variable {n : ℕ}

theorem scaledMollifier_props_aux {ρ : Euc (Fin n) → ℝ} (hρ : IsStandardMollifier ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (scaledMollifier ρ δ) ∧ (∀ x, 0 ≤ scaledMollifier ρ δ x) ∧
      tsupport (scaledMollifier ρ δ) ⊆ closedBall 0 δ ∧
      HasCompactSupport (scaledMollifier ρ δ) ∧ ∫ x, scaledMollifier ρ δ x = 1 := by
  rw [isStandardMollifier_def] at hρ
  have hcd : ContDiff ℝ ∞ (scaledMollifier ρ δ) := by
    have hfn : scaledMollifier ρ δ = fun x ↦ δ ^ (- (n : ℤ)) * ρ (δ⁻¹ • x) :=
      funext (scaledMollifier_def ρ δ)
    rw [hfn]
    exact contDiff_const.mul (hρ.1.comp (contDiff_id.const_smul δ⁻¹))
  have hnn (x : Euc (Fin n)) : 0 ≤ scaledMollifier ρ δ x := by
    rw [scaledMollifier_def]
    exact mul_nonneg (zpow_nonneg hδ.le _) (hρ.2.1 _)
  have hts : tsupport (scaledMollifier ρ δ) ⊆ closedBall 0 δ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt
    have h1 : 1 < ‖δ⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (lt_inv_mul_iff₀ hδ).mpr (by linarith)
    exact hx (by
      simp [scaledMollifier_def, image_eq_zero_of_notMem_tsupport fun hm ↦
        h1.not_ge (mem_closedBall_zero_iff.mp (hρ.2.2.1 hm))])
  have hcpt : HasCompactSupport (scaledMollifier ρ δ) :=
    (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport _) hts
  have hint : ∫ x, scaledMollifier ρ δ x = 1 := by
    simp only [scaledMollifier_def, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume ρ δ⁻¹ (hR := inv_nonneg.mpr hδ.le),
      finrank_euclideanSpace_fin, hρ.2.2.2, smul_eq_mul, mul_one, inv_pow, inv_inv, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hδ.ne')]
  exact ⟨hcd, hnn, hts, hcpt, hint⟩

private noncomputable def intervalTent (a b : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 (min (((k : ℝ) + 1) * (s - a)) (((k : ℝ) + 1) * (b - s))))

private lemma intervalTent_props {a b : ℝ} (_hab : a < b) (k : ℕ) :
    Continuous (intervalTent a b k) ∧
      (∀ s, 0 ≤ intervalTent a b k s ∧ intervalTent a b k s ≤ 1) ∧
      ∀ s₁ s₂, |intervalTent a b k s₁ - intervalTent a b k s₂| ≤ ((k : ℝ) + 1) * |s₁ - s₂| := by
  have hk0 : 0 ≤ (k : ℝ) + 1 := by positivity
  refine ⟨continuous_const.max (continuous_const.min
      ((continuous_const.mul (continuous_id.sub continuous_const)).min
        (continuous_const.mul (continuous_const.sub continuous_id)))),
    fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun s₁ s₂ ↦ ?_⟩
  dsimp only [intervalTent]
  refine (abs_max_sub_max_le 0 _ _).trans ((abs_min_sub_min_le 1 _ _).trans ?_)
  have h1 := le_abs_self (s₁ - s₂)
  have h2 := neg_le_abs (s₁ - s₂)
  rcases le_total (((k : ℝ) + 1) * (s₁ - a)) (((k : ℝ) + 1) * (b - s₁)) with ha | ha <;>
    rcases le_total (((k : ℝ) + 1) * (s₂ - a)) (((k : ℝ) + 1) * (b - s₂)) with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> nlinarith

private lemma tendsto_intervalTent {a b : ℝ} (_hab : a < b) (s : ℝ) :
    Tendsto (fun k ↦ intervalTent a b k s) atTop (𝓝 ((Ioo a b).indicator 1 s)) := by
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem hs, Pi.one_apply]
    have hd : 0 < min (s - a) (b - s) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / min (s - a) (b - s))
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hk1 : 1 ≤ ((k : ℝ) + 1) * min (s - a) (b - s) := by
      have : 1 / min (s - a) (b - s) ≤ (k : ℝ) + 1 :=
        hK.le.trans (by exact_mod_cast le_trans hk (Nat.le_succ k))
      rwa [div_le_iff₀ hd] at this
    have hmin_eq : min (((k : ℝ) + 1) * (s - a)) (((k : ℝ) + 1) * (b - s)) =
        ((k : ℝ) + 1) * min (s - a) (b - s) :=
      (mul_min_of_nonneg (s - a) (b - s) (by positivity : 0 ≤ (k : ℝ) + 1)).symm
    simp only [intervalTent, hmin_eq, min_eq_left hk1, max_eq_right zero_le_one]
  · rw [indicator_of_notMem hs]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
    have hle : min (((k : ℝ) + 1) * (s - a)) (((k : ℝ) + 1) * (b - s)) ≤ 0 := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
      rcases hs with hsa | hbs
      · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      · exact (min_le_right _ _).trans
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    simp only [intervalTent, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Product tent approximation $\prod_{i=1}^m \theta_{a'_i, b'_i, k}(u_i)$ converging pointwise
to the indicator of the open $m$-dimensional coordinate box $\prod_i (a'_i, b'_i)$. -/
noncomputable def boxTent {m : ℕ} (a' b' : Fin m → ℝ) (k : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, intervalTent (a' i) (b' i) k (u i)

theorem boxTent_props {m : ℕ} {a' b' : Fin m → ℝ} (hab' : ∀ i, a' i < b' i) (k : ℕ) :
    Continuous (boxTent a' b' k) ∧
      (∀ u, 0 ≤ boxTent a' b' k u ∧ boxTent a' b' k u ≤ 1) ∧
      (∀ u₁ u₂, |boxTent a' b' k u₁ - boxTent a' b' k u₂| ≤
        (m : ℝ) * ((k : ℝ) + 1) * ‖u₁ - u₂‖) ∧
      ∀ u, Tendsto (fun k ↦ boxTent a' b' k u) atTop
        (𝓝 ((univ.pi fun i ↦ Ioo (a' i) (b' i)).indicator 1 u)) := by
  have hp := fun i ↦ intervalTent_props (hab' i) k
  have hcont_s : ∀ s : Finset (Fin m),
      Continuous (fun u : Fin m → ℝ ↦ ∏ i ∈ s, intervalTent (a' i) (b' i) k (u i)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact continuous_const
    | insert i s his ih =>
      simp_rw [Finset.prod_insert his]
      exact ((hp i).1.comp (continuous_apply i)).mul ih
  have hprod_01 : ∀ s : Finset (Fin m), ∀ u : Fin m → ℝ,
      0 ≤ (∏ i ∈ s, intervalTent (a' i) (b' i) k (u i)) ∧
        (∏ i ∈ s, intervalTent (a' i) (b' i) k (u i)) ≤ 1 := fun s u ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his]
      exact ⟨mul_nonneg ((hp i).2.1 (u i)).1 ih.1,
        by nlinarith [((hp i).2.1 (u i)).1, ((hp i).2.1 (u i)).2, ih.1, ih.2]⟩
  refine ⟨hcont_s Finset.univ, fun u ↦ hprod_01 Finset.univ u, fun u₁ u₂ ↦ ?_, fun u ↦ ?_⟩
  · have hprod_diff : ∀ s : Finset (Fin m),
        |(∏ i ∈ s, intervalTent (a' i) (b' i) k (u₁ i)) -
          (∏ i ∈ s, intervalTent (a' i) (b' i) k (u₂ i))| ≤
          (s.card : ℝ) * ((k : ℝ) + 1) * ‖u₁ - u₂‖ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        simp only [Finset.prod_insert his, Finset.card_insert_of_notMem his, Nat.cast_add,
          Nat.cast_one]
        let A₁ := intervalTent (a' i) (b' i) k (u₁ i)
        let A₂ := intervalTent (a' i) (b' i) k (u₂ i)
        let P₁ := ∏ l ∈ s, intervalTent (a' l) (b' l) k (u₁ l)
        let P₂ := ∏ l ∈ s, intervalTent (a' l) (b' l) k (u₂ l)
        have hP₂_le : |P₂| ≤ 1 := by
          rw [abs_of_nonneg (hprod_01 s u₂).1]; exact (hprod_01 s u₂).2
        have hA₁_le : |A₁| ≤ 1 := by
          rw [abs_of_nonneg ((hp i).2.1 _).1]; exact ((hp i).2.1 _).2
        have hsplit : A₁ * P₁ - A₂ * P₂ = (A₁ - A₂) * P₂ + A₁ * (P₁ - P₂) := by ring
        have hA_diff : |A₁ - A₂| ≤ ((k : ℝ) + 1) * ‖u₁ - u₂‖ :=
          ((hp i).2.2 (u₁ i) (u₂ i)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u₁ - u₂) i) (by positivity))
        calc |A₁ * P₁ - A₂ * P₂|
            ≤ |(A₁ - A₂) * P₂| + |A₁ * (P₁ - P₂)| := hsplit ▸ abs_add_le _ _
          _ ≤ |A₁ - A₂| * 1 + 1 * |P₁ - P₂| := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hP₂_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hA₁_le (abs_nonneg _))
          _ ≤ ((k : ℝ) + 1) * ‖u₁ - u₂‖ + (s.card : ℝ) * ((k : ℝ) + 1) * ‖u₁ - u₂‖ := by
              linarith [ih]
          _ = ((s.card : ℝ) + 1) * ((k : ℝ) + 1) * ‖u₁ - u₂‖ := by ring
    simpa [boxTent] using hprod_diff Finset.univ
  · have ht : ∀ s : Finset (Fin m),
        Tendsto (fun k ↦ ∏ i ∈ s, intervalTent (a' i) (b' i) k (u i)) atTop
          (𝓝 (∏ i ∈ s, (Ioo (a' i) (b' i)).indicator 1 (u i))) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        simp_rw [Finset.prod_insert his]
        exact (tendsto_intervalTent (hab' i) (u i)).mul ih
    have hprod_ind : (∏ i : Fin m, (Ioo (a' i) (b' i)).indicator (1 : ℝ → ℝ) (u i)) =
        (univ.pi fun i ↦ Ioo (a' i) (b' i)).indicator (1 : (Fin m → ℝ) → ℝ) u := by
      by_cases hu : u ∈ univ.pi fun i ↦ Ioo (a' i) (b' i)
      · rw [indicator_of_mem hu, Pi.one_apply, Finset.prod_eq_one]
        intro i _; rw [indicator_of_mem (hu i (mem_univ i)), Pi.one_apply]
      · rw [indicator_of_notMem hu]
        simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hu
        obtain ⟨i₀, hi₀⟩ := hu
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)
    simpa [boxTent, hprod_ind] using ht Finset.univ

/-- Coordinate-splitting homeomorphism $\mathbb{R} \times \mathbb{R}^m \simeq \mathbb{R}^{m+1}$
inserting the scalar coordinate at index `j` and the remaining $m$ coordinates via `j.succAbove`. -/
noncomputable def coordSplitHomeomorph {m : ℕ} (j : Fin (m + 1)) :
    (ℝ × (Fin m → ℝ)) ≃ₜ Euc (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (j.insertNth p.1 p.2)
  invFun x := (x.ofLp j, fun i ↦ x.ofLp (j.succAbove i))
  left_inv := fun ⟨t, x'⟩ ↦ by
    ext <;> simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  right_inv x := by
    ext k; exact Fin.succAboveCases j (by simp) (fun i ↦ by simp) k
  continuous_toFun :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp <| continuous_pi fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Fin.insertNth_apply_same] using continuous_fst
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        simp_rw [Fin.insertNth_apply_succAbove]
        exact (continuous_apply i).comp continuous_snd
  continuous_invFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).prodMk <| continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove i)).continuous

theorem coordSplitHomeomorph_apply {m : ℕ} (j : Fin (m + 1)) (p : ℝ × (Fin m → ℝ)) :
    coordSplitHomeomorph j p = WithLp.toLp 2 (j.insertNth p.1 p.2) := (rfl)

theorem coordSplitHomeomorph_symm_apply {m : ℕ} (j : Fin (m + 1)) (x : Euc (Fin (m + 1))) :
    (coordSplitHomeomorph j).symm x = (x.ofLp j, fun i ↦ x.ofLp (j.succAbove i)) := (rfl)

theorem measurePreserving_coordSplitHomeomorph {m : ℕ} (j : Fin (m + 1)) :
    MeasurePreserving (coordSplitHomeomorph j) (volume.prod volume) volume := by
  have heq : (coordSplitHomeomorph j : ℝ × (Fin m → ℝ) → Euc (Fin (m + 1))) =
      (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Euc (Fin (m + 1))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm := by
    ext ⟨t, x'⟩ k
    exact Fin.succAboveCases j (by simp [coordSplitHomeomorph_apply])
      (fun i ↦ by simp [coordSplitHomeomorph_apply]) k
  rw [heq]
  exact (PiLp.volume_preserving_toLp (ι := Fin (m + 1))).comp
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm

theorem integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    obtain ⟨h_int, h_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert his]
    exact ⟨hi.add h_int, by rw [integral_add hi h_int, h_eq]⟩

theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  (integrable_and_integral_finset_sum_real s hf).1

theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_real s hf).2

end RecoveryHelpers

end Papers.arxiv_2410_09214
