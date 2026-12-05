module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.MeasureDivDecomp
public import Mathlib.Analysis.BoundedVariation

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Separation.CompletelyRegular
import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

/-!
# Smirnov Decompositions of Vector Fields: The Havin–Smirnov Approximation Theorem

Proof of Theorem 2.3 (Havin–Smirnov) of `arXiv:2405.13406`
(Alberto Rodríguez-Arenas and Jochen Wengenroth, *Smirnov-decompositions of vector fields*),
together with concrete joint non-vacuity witnesses for Theorems 2.1, 2.2, and 2.3, proved under
standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.havinSmirnov_approx`: Theorem 2.3 — if
  $M \subseteq \mathbb{R}^n$ is compact and every continuous rectifiable (bounded-variation)
  curve in $M$ is constant, then
  $\{(\psi|_M, \nabla \psi|_M) : \psi \in \mathscr{D}(\mathbb{R}^n)\}$ is dense in $C(M)^{n+1}$.
* `Papers.arxiv_2405_13406.havinSmirnov_of_isTotallyDisconnected`: specialization to compact
  totally disconnected sets $M \subseteq \mathbb{R}^n$.
* `Papers.arxiv_2405_13406.havinSmirnov_twoPoint_witness`: joint non-vacuity witness on a
  non-singleton compact subset of $\mathbb{R}^2$ with non-constant target data.
* `Papers.arxiv_2405_13406.nonzero_isDivFree_squareLoop_witness`: nonzero divergence-free charge
  in $\mathbb{R}^2$ and its Smirnov curve decomposition (Theorem 2.1 / Proposition 3.2).
* `Papers.arxiv_2405_13406.nonzero_hasSignedMeasureDiv_segment_witness`: nonzero non-closed
  charge in $\mathbb{R}^2$ with nonzero signed-measure divergence and its Theorem 2.2 decomposition.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 386–427): statement and proof of Theorem
  2.3 via Hahn–Banach, Riesz–Markov–Kakutani, and Theorem 2.2.

## Formalization Notes

None.
-/

public section

open scoped BoundedContinuousFunction Distributions ENNReal Filter InnerProductSpace
  MeasureTheory NNReal Topology
open Filter Function MeasureTheory Metric Set

namespace Papers.arxiv_2405_13406

/-! ### Local Helpers for Restrictions, Signed Measures, and Vector Measures -/

section Helpers

private lemma continuous_euclidGradient_test {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    Continuous (euclidGradient ψ) := by
  have heq : euclidGradient ψ = WithLp.toLp 2 ∘ fun x j ↦
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
    ext x j; simp
  rw [heq]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma continuous_euclidGradient_coord_test {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) (j : Fin n) :
    Continuous (fun x ↦ euclidGradient ψ x j) := by
  have heq : (fun x ↦ euclidGradient ψ x j) = coordCLM n j ∘ euclidGradient ψ := by
    ext x; simp
  rw [heq]
  exact (coordCLM n j).continuous.comp (continuous_euclidGradient_test ψ)

private lemma hasCompactSupport_euclidGradient_test {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    HasCompactSupport (euclidGradient ψ) := by
  refine ψ.hasCompactSupport.mono' fun x hx ↦ ?_
  by_contra hxψ
  exact hx (by
    ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp)

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private noncomputable def restrictToSet {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g) : C(M, ℝ) :=
  ⟨fun x ↦ g x.1, hg.comp continuous_subtype_val⟩

private noncomputable def restrictJet {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) :
    𝓓(RnOpen n, ℝ) →ₗ[ℝ] (C(M, ℝ) × (Fin n → C(M, ℝ))) where
  toFun ψ :=
    (restrictToSet M ψ ψ.continuous,
      fun j ↦ restrictToSet M (fun x ↦ euclidGradient ψ x j)
        (continuous_euclidGradient_coord_test ψ j))
  map_add' ψ₁ ψ₂ := by
    refine Prod.ext (by ext x; rfl) ?_
    ext j x
    simp only [restrictToSet, ContinuousMap.coe_mk, euclidGradient_apply]
    have h1 : DifferentiableAt ℝ (ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ) x.1 :=
      (ψ₁.contDiff.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ) x.1 :=
      (ψ₂.contDiff.differentiable (by simp)).differentiableAt
    change fderiv ℝ ((ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ) +
        (ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ)) x.1 _ = _
    rw [fderiv_add h1 h2]; rfl
  map_smul' c ψ := by
    refine Prod.ext (by ext x; rfl) ?_
    ext j x
    simp only [RingHom.id_apply, restrictToSet, ContinuousMap.coe_mk, euclidGradient_apply]
    have h1 : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x.1 :=
      (ψ.contDiff.differentiable (by simp)).differentiableAt
    change fderiv ℝ (c • (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) x.1 _ = _
    rw [fderiv_const_smul h1]; rfl

private lemma dual_prod_split {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : StrongDual ℝ (C(M, ℝ) × (Fin n → C(M, ℝ))))
    (g : C(M, ℝ)) (gVec : Fin n → C(M, ℝ)) :
    let Φ₀ : StrongDual ℝ C(M, ℝ) :=
      Φ.comp (ContinuousLinearMap.inl ℝ C(M, ℝ) (Fin n → C(M, ℝ)))
    let ΦVec : Fin n → StrongDual ℝ C(M, ℝ) := fun j ↦
      Φ.comp ((ContinuousLinearMap.inr ℝ C(M, ℝ) (Fin n → C(M, ℝ))).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C(M, ℝ)) j))
    Φ (g, gVec) = Φ₀ g + ∑ j : Fin n, ΦVec j (gVec j) := by
  intro Φ₀ ΦVec
  have hdecomp : (g, gVec) =
      ContinuousLinearMap.inl ℝ C(M, ℝ) (Fin n → C(M, ℝ)) g +
        ∑ j : Fin n, ContinuousLinearMap.inr ℝ C(M, ℝ) (Fin n → C(M, ℝ))
          (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C(M, ℝ)) j (gVec j)) := by
    refine Prod.ext ?_ (funext fun k ↦ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, ContinuousLinearMap.single_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum]
  rfl

private lemma signedIntegral_map_subtype {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (s : SignedMeasure M) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hhm : Measurable h) (hhb : Bornology.IsBounded (Set.range h)) :
    signedIntegral (s.map (Subtype.val : M → EuclideanSpace ℝ (Fin n))) h =
      signedIntegral s (fun y : M ↦ h y.1) := by
  let ι : M → EuclideanSpace ℝ (Fin n) := Subtype.val
  have hι_m : Measurable ι := continuous_subtype_val.measurable
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hdecomp : s.map ι = (p.map ι).toSignedMeasure - (q.map ι).toSignedMeasure := by
    ext A hA
    rw [VectorMeasure.map_apply _ hι_m hA, sub_apply,
      Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def, Measure.map_apply hι_m hA,
      measureReal_def, Measure.map_apply hι_m hA]
    exact SignedMeasure.apply_eq_posPart_real_sub_negPart_real s (hι_m hA)
  rw [signedIntegral_eq_sub_of_eq_sub _ (p.map ι) (q.map ι) hdecomp hhm hhb,
    integral_map hι_m.aemeasurable hhm.aestronglyMeasurable,
    integral_map hι_m.aemeasurable hhm.aestronglyMeasurable,
    signedIntegral_def]

private lemma signedMeasure_eq_zero_of_map_subtype_eq_zero {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hMm : MeasurableSet M)
    {s : SignedMeasure M}
    (hs : s.map (Subtype.val : M → EuclideanSpace ℝ (Fin n)) = 0) : s = 0 := by
  let ι : M → EuclideanSpace ℝ (Fin n) := Subtype.val
  have hemb : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hMm
  ext S hS
  have himg : MeasurableSet (ι '' S) := hemb.measurableSet_image.mpr hS
  have hpre : ι ⁻¹' (ι '' S) = S := Subtype.val_injective.preimage_image S
  have hval := congrArg (fun v : SignedMeasure (EuclideanSpace ℝ (Fin n)) ↦ v (ι '' S)) hs
  rw [VectorMeasure.map_apply _ continuous_subtype_val.measurable himg, hpre] at hval
  simpa using hval

private lemma finset_sum_vectorMeasure_apply {α V ι : Type*} [MeasurableSpace α]
    [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V]
    (s : Finset ι) (v : ι → VectorMeasure α V) (A : Set α) :
    (∑ i ∈ s, v i) A = ∑ i ∈ s, v i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma finset_sum_euclid_apply {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PiLp.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma charge_variation_compl_eq_zero_of_eq_zero_subset {n : ℕ}
    (μ : Charge n) {M : Set (EuclideanSpace ℝ (Fin n))} (hMm : MeasurableSet M)
    (hcompl : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ Mᶜ → μ A = 0) :
    μ.variation Mᶜ = 0 := by
  have hle : μ.variation ≤ μ.variation.restrict M := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
    have hsplit : E = (E ∩ M) ∪ (E \ M) := by ext x; by_cases hx : x ∈ M <;> simp
    have hdisj : Disjoint (E ∩ M) (E \ M) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
    have hμE : μ E = μ (E ∩ M) := by
      conv_lhs => rw [hsplit]
      rw [VectorMeasure.of_union hdisj (hE.inter hMm) (hE.diff hMm),
        hcompl (E \ M) (hE.diff hMm) (fun _ hx ↦ hx.2), add_zero]
    calc ‖μ E‖ₑ = ‖μ (E ∩ M)‖ₑ := by rw [hμE]
      _ ≤ μ.variation (E ∩ M) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_toReal (measure_ne_top μ.variation (E ∩ M)),
            ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal VectorMeasure.norm_measure_le_variation
      _ = (μ.variation.restrict M) E := (Measure.restrict_apply' (t := E) hMm).symm
  have h0 : μ.variation Mᶜ ≤ (μ.variation.restrict M) Mᶜ := hle Mᶜ
  rw [Measure.restrict_apply' hMm, compl_inter_self, measure_empty] at h0
  exact le_antisymm h0 bot_le

private lemma curveCharge_eq_zero_of_const_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace n ℓ)
    (hconst : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ t ∈ Icc (0 : ℝ) ℓ,
      curveExt hℓ γ s = curveExt hℓ γ t) :
    curveCharge hℓ γ = 0 := by
  ext A j
  by_cases hA : MeasurableSet A
  · rw [curveCharge_apply hℓ γ hA]
    have hconst_ext : ∀ t : ℝ, curveExt hℓ γ t = curveExt hℓ γ 0 := fun t ↦ by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ℓ := left_mem_Icc.mpr hℓ.le
      have hclamp : max 0 (min t ℓ) ∈ Icc (0 : ℝ) ℓ :=
        ⟨le_max_left 0 _, max_le hℓ.le (min_le_right t ℓ)⟩
      have heq_pt : curveExt hℓ γ t = curveExt hℓ γ (max 0 (min t ℓ)) := by
        rw [curveExt_of_mem_Icc hℓ γ hclamp, curveExt_def]
      exact heq_pt.trans (hconst _ hclamp 0 h0)
    have hderiv0 : ∀ t : ℝ, deriv (curveExt hℓ γ) t = 0 := fun t ↦ by
      have heq : curveExt hℓ γ = fun _ ↦ curveExt hℓ γ 0 := funext hconst_ext
      rw [heq, deriv_const]
    simp [hderiv0]
  · simp [VectorMeasure.not_measurable _ hA]

end Helpers

/-! ### Theorem 2.3: The Havin–Smirnov Approximation Theorem -/

section MainTheorem

/-- **Theorem 2.3 (Havin–Smirnov)** (`\label{ThHS}` of `arXiv:2405.13406`): If
$M \subseteq \mathbb{R}^n$ is compact and every continuous rectifiable (bounded-variation) curve
in $M$ is constant, then for every $f, f_1, \dots, f_n \in C(M)$ and every $\varepsilon > 0$,
there exists $\psi \in \mathscr{D}(\mathbb{R}^n)$ such that
$$\|f - \psi\|_M + \sum_{j=1}^n \|f_j - \partial_j \psi\|_M < \varepsilon.$$ -/
theorem havinSmirnov_approx {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hMc : IsCompact M)
    (hM_rect : ∀ (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      ContinuousOn γ (Icc a b) → BoundedVariationOn γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∈ M) → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ s = γ t)
    (f : C(M, ℝ)) (fVec : Fin n → C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(RnOpen n, ℝ),
      (⨆ x : M, |f x - ψ x.1|) +
        ∑ j : Fin n, (⨆ x : M, |fVec j x - euclidGradient ψ x.1 j|) < ε := by
  by_cases hMne : M.Nonempty
  · have : CompactSpace M := isCompact_iff_compactSpace.mp hMc
    have : Nonempty M := hMne.to_subtype
    let E := C(M, ℝ) × (Fin n → C(M, ℝ))
    let S : Submodule ℝ E := LinearMap.range (restrictJet M)
    let δ : ℝ := ε / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hmem_clos : (f, fVec) ∈ (S.topologicalClosure : Set E) := by
      by_contra hnotin
      have hSclosed : IsClosed (S.topologicalClosure : Set E) := by
        rw [Submodule.topologicalClosure_coe]; exact isClosed_closure
      obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
        S.topologicalClosure.convex hSclosed hnotin
      have hu : 0 < u := by simpa using hlt 0 S.topologicalClosure.zero_mem
      have hΦ_zero_on_S : ∀ ψ : 𝓓(RnOpen n, ℝ), Φ (restrictJet M ψ) = 0 := fun ψ ↦ by
        by_contra hne
        have hmem_scal : ((u + 1) / Φ (restrictJet M ψ)) • restrictJet M ψ ∈
            (S.topologicalClosure : Set E) :=
          S.topologicalClosure.smul_mem _ (S.le_topologicalClosure ⟨ψ, rfl⟩)
        have hlt_scal := hlt _ hmem_scal
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt_scal
        linarith
      let Φ₀ : StrongDual ℝ C(M, ℝ) :=
        Φ.comp (ContinuousLinearMap.inl ℝ C(M, ℝ) (Fin n → C(M, ℝ)))
      let ΦVec : Fin n → StrongDual ℝ C(M, ℝ) := fun j ↦
        Φ.comp ((ContinuousLinearMap.inr ℝ C(M, ℝ) (Fin n → C(M, ℝ))).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ C(M, ℝ)) j))
      let r₀ : RadonSignedMeasure M := signedRieszMarkovEquiv Φ₀
      let rVec : Fin n → RadonSignedMeasure M := fun j ↦ signedRieszMarkovEquiv (ΦVec j)
      have hr₀_eq : ∀ g : C(M, ℝ), Φ₀ g = signedIntegral r₀.toSignedMeasure g := fun g ↦ by
        rw [signedIntegral_def]
        exact signedRieszMarkovEquiv_apply_integral Φ₀ g
      have hrVec_eq : ∀ (j : Fin n) (g : C(M, ℝ)),
          ΦVec j g = signedIntegral (rVec j).toSignedMeasure g := fun j g ↦ by
        rw [signedIntegral_def]
        exact signedRieszMarkovEquiv_apply_integral (ΦVec j) g
      let ι : M → EuclideanSpace ℝ (Fin n) := Subtype.val
      let μ₀ : SignedMeasure (EuclideanSpace ℝ (Fin n)) := r₀.toSignedMeasure.map ι
      let μVec : Fin n → SignedMeasure (EuclideanSpace ℝ (Fin n)) :=
        fun j ↦ (rVec j).toSignedMeasure.map ι
      let μ : Charge n := ∑ j : Fin n,
        (μVec j).mapRange (singleCLM n j).toAddMonoidHom (singleCLM n j).continuous
      have hcoord : ∀ j : Fin n, coordSignedMeasure μ j = μVec j := fun j ↦ by
        ext A hA
        rw [coordSignedMeasure_apply, finset_sum_vectorMeasure_apply, finset_sum_euclid_apply]
        have hterm : ∀ k : Fin n,
            (((μVec k).mapRange (singleCLM n k).toAddMonoidHom
              (singleCLM n k).continuous) A) j = if k = j then μVec k A else 0 := fun k ↦ by
          rw [VectorMeasure.mapRange_apply _ (singleCLM n k).continuous]
          change (singleCLM n k (μVec k A)) j = _
          rw [singleCLM_apply]
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        simp_rw [hterm]
        simp
      have hdiv : HasSignedMeasureDiv μ μ₀ := by
        rw [hasSignedMeasureDiv_iff]
        intro ψ
        obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
        have hμ₀_ψ : signedIntegral μ₀ ψ = Φ₀ (restrictToSet M ψ ψ.continuous) := by
          rw [hr₀_eq]
          exact signedIntegral_map_subtype r₀.toSignedMeasure ψ.continuous.measurable
            (isBounded_of_norm_le Cψ hCψ)
        have hgrad_cont := continuous_euclidGradient_test ψ
        obtain ⟨Cg, hCg⟩ := hgrad_cont.bounded_above_of_compact_support
          (hasCompactSupport_euclidGradient_test ψ)
        have hμ_grad : chargePair μ (euclidGradient ψ) = ∑ j : Fin n,
            ΦVec j (restrictToSet M (fun x ↦ euclidGradient ψ x j)
              (continuous_euclidGradient_coord_test ψ j)) := by
          rw [chargePair_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcoord j, hrVec_eq j]
          have hm : Measurable (fun x ↦ euclidGradient ψ x j) :=
            (continuous_euclidGradient_coord_test ψ j).measurable
          have hb : Bornology.IsBounded (Set.range (fun x ↦ euclidGradient ψ x j)) :=
            isBounded_of_norm_le Cg fun x ↦ (PiLp.norm_apply_le _ j).trans (hCg x)
          exact signedIntegral_map_subtype (rVec j).toSignedMeasure hm hb
        have hsum0 : signedIntegral μ₀ ψ + chargePair μ (euclidGradient ψ) = 0 := by
          rw [hμ₀_ψ, hμ_grad, ← dual_prod_split Φ]
          exact hΦ_zero_on_S ψ
        linarith
      have hμ_compl0 : ∀ A : Set (EuclideanSpace ℝ (Fin n)),
          MeasurableSet A → A ⊆ Mᶜ → μ A = 0 := fun A hA hAM ↦ by
        rw [finset_sum_vectorMeasure_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hpre0 : ι ⁻¹' A = ∅ := by
          ext y
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          exact fun hyA ↦ (hAM hyA) y.2
        rw [VectorMeasure.mapRange_apply _ (singleCLM n j).continuous,
          VectorMeasure.map_apply _ continuous_subtype_val.measurable hA, hpre0,
          VectorMeasure.empty, map_zero]
      have hvar_compl0 : μ.variation Mᶜ = 0 :=
        charge_variation_compl_eq_zero_of_eq_zero_subset μ hMc.isClosed.measurableSet hμ_compl0
      have hsupp_sub : μ.variation.support ⊆ M := fun x hx ↦ by
        by_contra hxM
        exact (Measure.notMem_support_iff_exists.mpr
          ⟨Mᶜ, hMc.isClosed.isOpen_compl.mem_nhds hxM, hvar_compl0⟩) hx
      obtain ⟨ν, _, _, hvardec, hae⟩ :=
        exists_smirnov_decomp_of_hasSignedMeasureDiv zero_lt_one hdiv
      have hae_charge0 : ∀ᵐ γ ∂ν, curveCharge zero_lt_one γ = 0 := by
        filter_upwards [hae] with γ ⟨hγsupp, _⟩
        refine curveCharge_eq_zero_of_const_curveExt zero_lt_one γ fun s hs t ht ↦ ?_
        have hce_cont : ContinuousOn (curveExt zero_lt_one γ) (Icc 0 1) :=
          (curveExt_lipschitzWith zero_lt_one γ).continuous.continuousOn
        have hce_bv : BoundedVariationOn (curveExt zero_lt_one γ) (Icc 0 1) := by
          have hb := ((curveExt_lipschitzWith zero_lt_one γ).lipschitzOnWith
            (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval.boundedVariationOn
          rwa [uIcc_of_le zero_le_one] at hb
        have hce_inM : ∀ r ∈ Icc (0 : ℝ) 1, curveExt zero_lt_one γ r ∈ M := fun r hr ↦ by
          rw [curveExt_of_mem_Icc zero_lt_one γ hr]
          exact hsupp_sub (hγsupp ⟨r, hr⟩)
        exact hM_rect 0 1 (curveExt zero_lt_one γ) hce_cont hce_bv hce_inM s hs t ht
      have hvar_univ0 : μ.variation univ = 0 := by
        rw [(isVariationDecomp_iff zero_lt_one μ ν).mp hvardec univ MeasurableSet.univ]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hae_charge0] with γ hγ
        simp [hγ]
      have hμ0 : μ = 0 := by
        rw [← VectorMeasure.variation_eq_zero]
        ext E _
        exact le_antisymm ((measure_mono (subset_univ E)).trans hvar_univ0.le) bot_le
      have hrVec0 : ∀ j : Fin n, rVec j = 0 := fun j ↦ by
        have hμj0 : μVec j = 0 := by
          rw [← hcoord j, hμ0, coordSignedMeasure_zero]
        exact RadonSignedMeasure.ext
          (signedMeasure_eq_zero_of_map_subtype_eq_zero hMc.isClosed.measurableSet hμj0)
      have hμ₀_int0 : ∀ ψ : 𝓓(RnOpen n, ℝ), signedIntegral μ₀ ψ = 0 := fun ψ ↦ by
        rw [(hasSignedMeasureDiv_iff μ μ₀).mp hdiv ψ, hμ0, chargePair_zero_left, neg_zero]
      have hμ₀0 : μ₀ = 0 := by
        let p := μ₀.toJordanDecomposition.posPart
        let q := μ₀.toJordanDecomposition.negPart
        have hpq_eq : p = q := by
          refine measure_eq_of_integral_testFunction_eq p q fun ψ ↦ ?_
          have h0 := hμ₀_int0 ψ
          rw [signedIntegral_def, sub_eq_zero] at h0
          exact h0
        ext A hA
        rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real μ₀ hA]
        change p.real A - q.real A = 0
        rw [hpq_eq, sub_self]
      have hr₀0 : r₀ = 0 :=
        RadonSignedMeasure.ext
          (signedMeasure_eq_zero_of_map_subtype_eq_zero hMc.isClosed.measurableSet hμ₀0)
      have hΦ0 : Φ (f, fVec) = 0 := by
        rw [dual_prod_split Φ f fVec, hr₀_eq f, hr₀0]
        simp only [RadonSignedMeasure.toSignedMeasure_zero, signedIntegral_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hrVec_eq j, hrVec0 j, RadonSignedMeasure.toSignedMeasure_zero, signedIntegral_zero]
      linarith
    rw [Submodule.topologicalClosure_coe] at hmem_clos
    obtain ⟨a, haS, hadist⟩ := Metric.mem_closure_iff.mp hmem_clos δ hδ
    obtain ⟨ψ, rfl⟩ := haS
    refine ⟨ψ, ?_⟩
    have hnorm_lt : ‖(f, fVec) - restrictJet M ψ‖ < δ := by
      simpa [dist_eq_norm] using hadist
    have hbd0 : ⨆ x : M, |f x - ψ x.1| ≤ δ := by
      refine ciSup_le fun x ↦ ?_
      have hx : |f x - (restrictToSet M ψ ψ.continuous) x| ≤
          ‖f - restrictToSet M ψ ψ.continuous‖ :=
        ContinuousMap.norm_coe_le_norm (f - restrictToSet M ψ ψ.continuous) x
      have hprod : ‖f - restrictToSet M ψ ψ.continuous‖ ≤ ‖(f, fVec) - restrictJet M ψ‖ :=
        le_max_left _ _
      exact hx.trans (hprod.trans hnorm_lt.le)
    have hbdj : ∀ j : Fin n, ⨆ x : M, |fVec j x - euclidGradient ψ x.1 j| ≤ δ := fun j ↦ by
      refine ciSup_le fun x ↦ ?_
      have hx : |fVec j x -
            (restrictToSet M (fun y ↦ euclidGradient ψ y j)
              (continuous_euclidGradient_coord_test ψ j)) x| ≤
          ‖fVec j - restrictToSet M (fun y ↦ euclidGradient ψ y j)
            (continuous_euclidGradient_coord_test ψ j)‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
          (fVec j - restrictToSet M (fun y ↦ euclidGradient ψ y j)
            (continuous_euclidGradient_coord_test ψ j)) x
      have hpi : ‖fVec j - restrictToSet M (fun y ↦ euclidGradient ψ y j)
            (continuous_euclidGradient_coord_test ψ j)‖ ≤
          ‖fVec - (restrictJet M ψ).2‖ :=
        norm_le_pi_norm (fVec - (restrictJet M ψ).2) j
      have hprod : ‖fVec - (restrictJet M ψ).2‖ ≤ ‖(f, fVec) - restrictJet M ψ‖ :=
        le_max_right _ _
      exact hx.trans (hpi.trans (hprod.trans hnorm_lt.le))
    calc (⨆ x : M, |f x - ψ x.1|) +
          ∑ j : Fin n, (⨆ x : M, |fVec j x - euclidGradient ψ x.1 j|)
      _ ≤ δ + ∑ _j : Fin n, δ := add_le_add hbd0 (Finset.sum_le_sum fun j _ ↦ hbdj j)
      _ = ((n : ℝ) + 1) * δ := by simp; ring
      _ = ε / 2 := by simp [δ]; field_simp
      _ < ε := half_lt_self hε
  · rw [not_nonempty_iff_eq_empty] at hMne
    refine ⟨0, ?_⟩
    subst hMne
    simpa using hε

/-- Corollary of Theorem 2.3 for compact totally disconnected sets $M \subseteq
\mathbb{R}^n$ (such as Cantor sets or finite sets). -/
theorem havinSmirnov_of_isTotallyDisconnected {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hMc : IsCompact M) (hMtd : IsTotallyDisconnected M)
    (f : C(M, ℝ)) (fVec : Fin n → C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(RnOpen n, ℝ),
      (⨆ x : M, |f x - ψ x.1|) +
        ∑ j : Fin n, (⨆ x : M, |fVec j x - euclidGradient ψ x.1 j|) < ε := by
  refine havinSmirnov_approx hMc ?_ f fVec hε
  intro a b γ hγc _ hγM s hs t ht
  have hpre : IsPreconnected (γ '' Icc a b) :=
    isPreconnected_Icc.image γ hγc
  exact hMtd (γ '' Icc a b) (image_subset_iff.mpr hγM) hpre ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

end MainTheorem

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

private noncomputable def segCurve2 (p q : EuclideanSpace ℝ (Fin 2))
    (hpq : ‖q - p‖ ≤ 1) : CurveSpace 2 1 where
  val :=
    ⟨fun t ↦ p + (t.1 : ℝ) • (q - p),
      continuous_const.add (continuous_subtype_val.smul continuous_const)⟩
  property := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp only [NNReal.coe_one, one_mul, ContinuousMap.coe_mk, dist_eq_norm, Subtype.dist_eq]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hpq (abs_nonneg _)).trans_eq (mul_one _)

private lemma segCurve2_eval0 (p q : EuclideanSpace ℝ (Fin 2)) (hpq : ‖q - p‖ ≤ 1) :
    (segCurve2 p q hpq).1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p := by
  simp [segCurve2]

private lemma segCurve2_eval1 (p q : EuclideanSpace ℝ (Fin 2)) (hpq : ‖q - p‖ ≤ 1) :
    (segCurve2 p q hpq).1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = q := by
  simp [segCurve2]

private lemma segCurve2_charge_apply (p q : EuclideanSpace ℝ (Fin 2)) (hpq : ‖q - p‖ ≤ 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    curveCharge zero_lt_one (segCurve2 p q hpq) A =
      (volume.real (Icc (0 : ℝ) 1 ∩ curveExt zero_lt_one (segCurve2 p q hpq) ⁻¹' A)) •
        (q - p) := by
  rw [curveCharge_apply zero_lt_one (segCurve2 p q hpq) hA]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (curveExt zero_lt_one (segCurve2 p q hpq)) t = q - p := fun t ht ↦ by
    have hev : curveExt zero_lt_one (segCurve2 p q hpq) =ᶠ[𝓝 t] fun s ↦ p + s • (q - p) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [curveExt_of_mem_Icc zero_lt_one _ (Ioo_subset_Icc_self hs)]
      rfl
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ p + s • (q - p))
          ((0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • (q - p)) t :=
        (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const (q - p))
      simpa using h1
    exact hd.deriv
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ curveExt zero_lt_one (segCurve2 p q hpq) ⁻¹' A
  have hm : MeasurableSet S :=
    measurableSet_Icc.inter
      ((curveExt_lipschitzWith zero_lt_one (segCurve2 p q hpq)).continuous.measurable hA)
  have hae : ∀ᵐ t ∂volume, t ∈ S → deriv (curveExt zero_lt_one (segCurve2 p q hpq)) t = q - p := by
    have hdiff : volume (({0, 1} : Set ℝ)) = 0 :=
      Set.Finite.measure_zero (Set.toFinite ({0, 1} : Set ℝ)) volume
    filter_upwards [compl_mem_ae_iff.mpr hdiff] with t ht hmem
    refine hderiv t ?_
    rcases lt_or_eq_of_le hmem.1.1 with h0 | rfl
    · rcases lt_or_eq_of_le hmem.1.2 with h1 | rfl
      · exact ⟨h0, h1⟩
      · exact False.elim (ht (by simp))
    · exact False.elim (ht (by simp))
  change ∫ t in S, deriv (curveExt zero_lt_one (segCurve2 p q hpq)) t = volume.real S • (q - p)
  rw [setIntegral_congr_ae hm hae, setIntegral_const]
/-- Joint non-vacuity witness for **Theorem 2.3**: the non-singleton compact
set $M = \{0, e_1\} \subseteq \mathbb{R}^2$ has no non-constant rectifiable curves, carries
non-constant continuous data $(f, f_{\mathrm{vec}})$, and admits a smooth compactly supported
approximant $\psi \in \mathscr{D}(\mathbb{R}^2)$ within $1/4$. -/
theorem havinSmirnov_twoPoint_witness :
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {p, q}
    p ∈ M ∧ q ∈ M ∧ p ≠ q ∧
      ∃ (f : C(M, ℝ)) (fVec : Fin 2 → C(M, ℝ)) (ψ : 𝓓(RnOpen 2, ℝ)),
        f ⟨p, Or.inl rfl⟩ ≠ f ⟨q, Or.inr rfl⟩ ∧
        (⨆ x : M, |f x - ψ x.1|) +
          ∑ j : Fin 2, (⨆ x : M, |fVec j x - euclidGradient ψ x.1 j|) < (1 : ℝ) / 4 := by
  intro p q M
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [p, q] at this
  have hMc : IsCompact M := Set.Finite.isCompact (Set.toFinite M)
  have hMtd : IsTotallyDisconnected M :=
    Set.Countable.isTotallyDisconnected (Set.toFinite M).countable
  have hf_cont : Continuous (fun x : M ↦ x.1 0) := by
    have heq : (fun x : M ↦ x.1 0) = (coordCLM 2 0) ∘ Subtype.val := by ext x; simp
    rw [heq]
    exact (coordCLM 2 0).continuous.comp continuous_subtype_val
  let f : C(M, ℝ) := ⟨fun x ↦ x.1 0, hf_cont⟩
  let fVec : Fin 2 → C(M, ℝ) := fun _ ↦ 1
  obtain ⟨ψ, hψ⟩ :=
    havinSmirnov_of_isTotallyDisconnected hMc hMtd f fVec (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨Or.inl rfl, Or.inr rfl, hpq, f, fVec, ψ, ?_, hψ⟩
  simp [f, p, q]

/-- Joint non-vacuity witness for **Theorem 2.1** and **Proposition 3.2**: a closed square loop
of four length-$1/2$ segments in $\mathbb{R}^2$ defines a
nonzero divergence-free charge $\mu \neq 0$ admitting a Smirnov decomposition. -/
theorem nonzero_isDivFree_squareLoop_witness :
    ∃ μ : Charge 2,
      IsDivFree μ ∧ μ ≠ 0 ∧ 0 < totalVar μ ∧
        ∃ ν : Measure (CurveSpace 2 1),
          IsFiniteMeasure ν ∧ IsCurveDecomp zero_lt_one μ ν ∧
            IsVariationDecomp zero_lt_one μ ν := by
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  let p1 : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let p2 : EuclideanSpace ℝ (Fin 2) := p1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let p3 : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  have h01 : ‖p1 - p0‖ ≤ 1 := by simp [p0, p1, norm_smul]; norm_num
  have h12 : ‖p2 - p1‖ ≤ 1 := by simp [p2, norm_smul]; norm_num
  have h23 : ‖p3 - p2‖ ≤ 1 := by
    have heq : p3 - p2 = -((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
      ext j; fin_cases j <;> simp [p1, p2, p3]
    rw [heq, norm_neg, norm_smul]; simp; norm_num
  have h30 : ‖p0 - p3‖ ≤ 1 := by simp [p0, p3, norm_smul]; norm_num
  let c1 := curveCharge zero_lt_one (segCurve2 p0 p1 h01)
  let c2 := curveCharge zero_lt_one (segCurve2 p1 p2 h12)
  let c3 := curveCharge zero_lt_one (segCurve2 p2 p3 h23)
  let c4 := curveCharge zero_lt_one (segCurve2 p3 p0 h30)
  let μ : Charge 2 := c1 + c2 + c3 + c4
  have hdiv : IsDivFree μ := by
    rw [isDivFree_iff]
    intro ψ
    have hc1 := curveCharge_grad_pair zero_lt_one (segCurve2 p0 p1 h01) ψ
    have hc2 := curveCharge_grad_pair zero_lt_one (segCurve2 p1 p2 h12) ψ
    have hc3 := curveCharge_grad_pair zero_lt_one (segCurve2 p2 p3 h23) ψ
    have hc4 := curveCharge_grad_pair zero_lt_one (segCurve2 p3 p0 h30) ψ
    rw [segCurve2_eval0, segCurve2_eval1] at hc1 hc2 hc3 hc4
    have hgrad_cont := continuous_euclidGradient_test ψ
    obtain ⟨Cg, hCg⟩ := hgrad_cont.bounded_above_of_compact_support
      (hasCompactSupport_euclidGradient_test ψ)
    have hgb := isBounded_of_norm_le Cg hCg
    have hm := hgrad_cont.measurable
    simp only [μ, chargePair_add_left _ _ hm hgb]
    linarith
  have hne : μ ≠ 0 := by
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 < 1 / 4}
    have hAm : MeasurableSet A := by
      have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) = coordCLM 2 1 := by ext x; simp
        rw [heq]
        exact (coordCLM 2 1).continuous.measurable
      exact measurableSet_lt hm1 measurable_const
    have hc1_A : (c1 A) 0 = 1 / 2 := by
      rw [segCurve2_charge_apply p0 p1 h01 hAm]
      have hsub : Icc (0 : ℝ) 1 ∩ curveExt zero_lt_one (segCurve2 p0 p1 h01) ⁻¹' A =
          Icc (0 : ℝ) 1 := by
        refine inter_eq_left.mpr fun t ht ↦ ?_
        rw [mem_preimage, curveExt_of_mem_Icc zero_lt_one _ ht]
        simp [A, segCurve2, p0, p1]
      rw [hsub]
      simp [p0, p1]
    have hc2_A : (c2 A) 0 = 0 := by
      rw [segCurve2_charge_apply p1 p2 h12 hAm]
      simp [p1, p2]
    have hc3_A : (c3 A) 0 = 0 := by
      rw [segCurve2_charge_apply p2 p3 h23 hAm]
      have hempty : Icc (0 : ℝ) 1 ∩ curveExt zero_lt_one (segCurve2 p2 p3 h23) ⁻¹' A = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro ht hmem
        rw [curveExt_of_mem_Icc zero_lt_one _ ht] at hmem
        simp [A, segCurve2, p1, p2, p3] at hmem
        linarith
      rw [hempty]
      simp
    have hc4_A : (c4 A) 0 = 0 := by
      rw [segCurve2_charge_apply p3 p0 h30 hAm]
      simp [p0, p3]
    have hμA0 : (μ A) 0 = 1 / 2 := by
      simp only [μ, add_apply, PiLp.add_apply]
      linarith [hc1_A, hc2_A, hc3_A, hc4_A]
    intro hzero
    rw [hzero] at hμA0
    simp at hμA0
  have hvar_pos : 0 < totalVar μ := by
    rcases lt_or_eq_of_le (totalVar_nonneg μ) with hpos | heq0
    · exact hpos
    · exfalso
      have hvar0 : μ.variation = 0 := by
        ext E _
        have hle := measure_mono (subset_univ E) (μ := μ.variation)
        have htop : μ.variation univ = 0 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ), ← measureReal_def, ← totalVar_def,
            ← heq0, ENNReal.ofReal_zero]
        rw [htop] at hle
        exact le_antisymm hle bot_le
      exact hne (VectorMeasure.variation_eq_zero.mp hvar0)
  obtain ⟨ν, hν_fin, hdec, hvardec, _⟩ := exists_smirnov_decomp_of_isDivFree zero_lt_one hdiv
  exact ⟨μ, hdiv, hne, hvar_pos, ν, hν_fin, hdec, hvardec⟩

/-- Joint non-vacuity witness for **Theorem 2.2**: a single horizontal segment
charge in $\mathbb{R}^2$ has nonzero signed-measure divergence $\delta_a - \delta_b \ne 0$ and
nonzero total variation, and admits a Smirnov curve decomposition. -/
theorem nonzero_hasSignedMeasureDiv_segment_witness :
    ∃ (μ : Charge 2) (σ : SignedMeasure (EuclideanSpace ℝ (Fin 2))),
      HasSignedMeasureDiv μ σ ∧ σ ≠ 0 ∧ μ ≠ 0 ∧ 0 < totalVar μ ∧
        ∃ ν : Measure (CurveSpace 2 1),
          IsFiniteMeasure ν ∧ IsCurveDecomp zero_lt_one μ ν ∧
            IsVariationDecomp zero_lt_one μ ν := by
  let p0 : EuclideanSpace ℝ (Fin 2) := 0
  let p1 : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have h01 : ‖p1 - p0‖ ≤ 1 := by simp [p0, p1, norm_smul]; norm_num
  let γ : CurveSpace 2 1 := segCurve2 p0 p1 h01
  let μ : Charge 2 := curveCharge zero_lt_one γ
  let σ : SignedMeasure (EuclideanSpace ℝ (Fin 2)) :=
    (Measure.dirac p0).toSignedMeasure - (Measure.dirac p1).toSignedMeasure
  have hdiv : HasSignedMeasureDiv μ σ := by
    have h := hasSignedMeasureDiv_curveCharge zero_lt_one γ
    rw [segCurve2_eval0, segCurve2_eval1] at h
    exact h
  have hσ_ne : σ ≠ 0 := by
    intro hzero
    have hval := congrArg (fun v : SignedMeasure (EuclideanSpace ℝ (Fin 2)) ↦ v ({p0} : Set _))
      hzero
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [p0, p1] at this
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton p0),
      Measure.toSignedMeasure_apply_measurable (measurableSet_singleton p0),
      measureReal_def, Measure.dirac_apply' p0 (measurableSet_singleton p0),
      measureReal_def, Measure.dirac_apply' p1 (measurableSet_singleton p0)] at hval
    simp [hp01.symm] at hval
  have hμ_ne : μ ≠ 0 := fun h ↦ by
    have h0 : ∀ ψ : 𝓓(RnOpen 2, ℝ), signedIntegral σ ψ = 0 := fun ψ ↦ by
      rw [(hasSignedMeasureDiv_iff μ σ).mp hdiv ψ, h, chargePair_zero_left, neg_zero]
    have hσ0 : σ = 0 := by
      let p := σ.toJordanDecomposition.posPart
      let q := σ.toJordanDecomposition.negPart
      have hpq : p = q := measure_eq_of_integral_testFunction_eq p q fun ψ ↦ by
        have hψ0 := h0 ψ
        rw [signedIntegral_def, sub_eq_zero] at hψ0
        exact hψ0
      ext A hA
      rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real σ hA]
      change p.real A - q.real A = 0
      rw [hpq, sub_self]
    exact hσ_ne hσ0
  have hvar_pos : 0 < totalVar μ := by
    rcases lt_or_eq_of_le (totalVar_nonneg μ) with hpos | heq0
    · exact hpos
    · exfalso
      have hvar0 : μ.variation = 0 := by
        ext E _
        have hle := measure_mono (subset_univ E) (μ := μ.variation)
        have htop : μ.variation univ = 0 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ), ← measureReal_def, ← totalVar_def,
            ← heq0, ENNReal.ofReal_zero]
        rw [htop] at hle
        exact le_antisymm hle bot_le
      exact hμ_ne (VectorMeasure.variation_eq_zero.mp hvar0)
  obtain ⟨ν, hν_fin, hdec, hvardec, _⟩ :=
    exists_smirnov_decomp_of_hasSignedMeasureDiv zero_lt_one hdiv
  exact ⟨μ, σ, hdiv, hσ_ne, hμ_ne, hvar_pos, ν, hν_fin, hdec, hvardec⟩

end NonVacuity

end Papers.arxiv_2405_13406
