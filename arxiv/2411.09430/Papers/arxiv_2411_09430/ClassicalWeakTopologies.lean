module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.Filter.Defs
public import PaperLib.Analysis.NormedSpace.KadecKlee
public import Papers.arxiv_2411_09430.AbstractFramework

import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Topology Compatibility and Main Direct-Sum Theorem (§5.a)

Core Section 5.a (`main.tex` lines 2014--2108) of `arXiv:2411.09430`: universal `⊕`-compatibility
of the weak topology (`isDirectSumCompatible_weakTop`), sphere-norm continuity from `OC + SM(γ₀)`
without monotone completeness, Theorem 5.a.1 (`hasKadecKlee_directSumSeq_of_pointwise_iff`), and
Remarks 5.a.2--5.a.3 (condition `(A3)`, reflexive `E`, finite-dimensional `E`).
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Compatibility of `weakTop` and `OC + SM(γ₀)` Sphere Continuity -/

section WeakCompatibility

/-- Every bounded linear map between real seminormed spaces is sequentially weak-to-weak
continuous (`main.tex` lines 2046--2048). -/
theorem isSeqContinuousWRT_weakTop_of_continuousLinearMap {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A] [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) : IsSeqContinuousWRT (weakTop A) (weakTop B) T :=
  isSeqContinuousWRT_iff.mpr fun _ _ hu ↦ by
    rw [tendsto_weakTop_iff_forall_dual] at hu ⊢; intro φ; simpa using hu (φ.comp T)

/-- Unconditional `⊕`-compatibility of the weak topologies on `(⨁_{γ ∈ Γ} X_γ)_E`. -/
theorem isDirectSumCompatible_weakTop (Γ E : Type*) (X : Γ → Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)] :
    IsDirectSumCompatible (weakTop E) (fun γ ↦ weakTop (X γ))
      (weakTop (DirectSumSeq Γ E X)) := isDirectSumCompatible_iff.mpr
  ⟨isLinearCoarserTopology_weakTop _,
   fun γ ↦ isSeqContinuousWRT_weakTop_of_continuousLinearMap (coordProj (E := E) (X := X) γ),
   fun γ ↦ isSeqContinuousWRT_weakTop_of_continuousLinearMap (coordEmbed (E := E) (X := X) γ),
   fun u hu ↦ isSeqContinuousWRT_weakTop_of_continuousLinearMap
     (seqEmbed (E := E) u hu).toContinuousLinearMap⟩

/-- Under `IsSeqOrderContinuous Γ E` and `IsStrictlyMonotoneAt Γ E γ₀` (without requiring
`IsSeqMonotoneComplete`), sphere convergence in `τX` forces coordinate norm convergence at
`γ₀`. -/
theorem tendsto_norm_coord_of_isSeqOrderContinuous_of_isStrictlyMonotoneAt {Γ E : Type*}
    {X : Γ → Type*} [Countable Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] {τX : ∀ γ, TopologicalSpace (X γ)}
    (hOC : IsSeqOrderContinuous Γ E) {γ₀ : Γ} (hSM : IsStrictlyMonotoneAt Γ E γ₀)
    (hA4 : ∀ γ, IsSeqLowerSemicontinuous (τX γ) (norm : X γ → ℝ))
    {xs : ℕ → DirectSumSeq Γ E X} {x : DirectSumSeq Γ E X}
    (hxs1 : ∀ n, ‖xs n‖ = 1) (hx1 : ‖x‖ = 1)
    (hcoord : ∀ γ, Tendsto (fun n ↦ xs n γ) atTop (@nhds (X γ) (τX γ) (x γ))) :
    Tendsto (fun n ↦ ‖xs n γ₀‖) atTop (𝓝 ‖x γ₀‖) := by
  classical
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let K : Set (Γ → ℝ) := univ.pi fun γ : Γ ↦ Icc (0 : ℝ) ‖seqSingle Γ E γ‖⁻¹
  have hmem : ∀ k, (fun γ ↦ normProfile (xs (ns k)) γ) ∈ K := fun k γ _ ↦ by
    dsimp only; rw [normProfile_apply, inv_eq_one_div]
    refine ⟨norm_nonneg _, (le_div_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ)).mpr ?_⟩
    exact (norm_apply_mul_norm_seqSingle_le (xs (ns k)) γ).trans_eq (hxs1 (ns k))
  obtain ⟨f, _, φ, hφ_mono, hf_conv⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact hmem
  have hf_pt := tendsto_pi_nhds.mp hf_conv
  have hle_all : ∀ γ, normProfile x γ ≤ f γ := fun γ ↦ normProfile_apply x γ ▸
    (hA4 γ).le_of_tendsto ((hcoord γ).comp (hns.comp hφ_mono.tendsto_atTop))
      (by simpa [normProfile_apply] using hf_pt γ)
  have hEq0 : f γ₀ = normProfile x γ₀ := le_antisymm (by
    by_contra! hlt
    let δ : ℝ := f γ₀ - normProfile x γ₀; have hδ : 0 < δ := sub_pos.mpr hlt
    let b : E := normProfile x; let z : E := b + (δ / 2) • seqSingle Γ E γ₀
    have hb_nn : IsSeqNonneg Γ b := isSeqNonneg_iff.mpr fun γ ↦ by simp [b]
    have hz_nn : IsSeqNonneg Γ z := isSeqNonneg_iff.mpr fun γ ↦ by
      change 0 ≤ (b + (δ / 2) • seqSingle Γ E γ₀) γ; rw [coe_add, coe_smul, seqSingle_apply]
      split_ifs <;> linarith [isSeqNonneg_iff.mp hb_nn γ, hδ]
    have hz_lt : ‖b‖ < ‖z‖ := isStrictlyMonotoneAt_iff.mp hSM b z hb_nn hz_nn
      (fun γ hne ↦ by simp [z, seqSingle_apply_ne hne]) (by simp [z, hδ])
    let r : ℝ := ‖z‖ - 1
    have hr : 0 < r := sub_pos.mpr ((by simp [b, hx1] : ‖b‖ = 1) ▸ hz_lt)
    obtain ⟨F, hF_mono, hF_univ, hF_lim⟩ :=
      exists_finset_exhaustion_tendsto_seq (Γ := Γ) (E := E) hOC
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp (hF_univ ▸ Set.mem_univ γ₀)
    obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp (hF_lim b) r hr
    let Fm : Finset Γ := F (max m₁ m₂)
    have hγ₀_mem : γ₀ ∈ Fm := hF_mono (le_max_left m₁ m₂) (Finset.mem_coe.mp hm₁)
    have hdiff : z - seqRestrictCLM Γ E (Fm : Set Γ) z =
        b - seqRestrictCLM Γ E (Fm : Set Γ) b := IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
      rw [coe_sub, coe_sub, seqRestrictCLM_apply, seqRestrictCLM_apply]
      by_cases hγ : γ ∈ Fm
      · simp [hγ]
      · simp [hγ, z, seqSingle_apply_ne (ne_of_mem_of_not_mem hγ₀_mem hγ).symm]
    have hzm_gt : 1 < ‖seqRestrictCLM Γ E (Fm : Set Γ) z‖ := by
      have hdist : ‖z - seqRestrictCLM Γ E (Fm : Set Γ) z‖ < r := by
        rw [hdiff, ← dist_eq_norm, dist_comm]; exact hm₂ (max m₁ m₂) (le_max_right m₁ m₂)
      linarith [norm_sub_norm_le z (seqRestrictCLM Γ E (Fm : Set Γ) z)]
    let fm : E := ∑ γ ∈ Fm, f γ • seqSingle Γ E γ
    have hfm_lim : Tendsto (fun k ↦ seqRestrictCLM Γ E (Fm : Set Γ)
        (normProfile (xs (ns (φ k))))) atTop (𝓝 fm) := by
      simp_rw [seqRestrictCLM_finset_eq_sum]
      exact tendsto_sum_finset Fm fun γ _ ↦ (hf_pt γ).smul_const (seqSingle Γ E γ)
    have hfm_norm : ‖fm‖ ≤ 1 := le_of_tendsto hfm_lim.norm <| Eventually.of_forall fun k ↦
      (norm_seqRestrictCLM_apply_le (Fm : Set Γ) _).trans_eq (by rw [norm_normProfile, hxs1])
    have hzm_le : SeqLe Γ (seqRestrictCLM Γ E (Fm : Set Γ) z) fm := seqLe_iff.mpr fun γ ↦ by
      rw [seqRestrictCLM_apply]; dsimp only [fm]; rw [coe_sum]; split_ifs with hγ
      · rw [Finset.sum_eq_single γ (fun _ _ hne ↦ by rw [coe_smul, seqSingle_apply_ne hne.symm,
            mul_zero]) (fun h ↦ absurd hγ h), coe_smul, seqSingle_apply_self, mul_one]
        by_cases h0 : γ = γ₀
        · subst h0; simp only [z, coe_add, coe_smul, seqSingle_apply_self, mul_one]
          linarith [show δ = f γ - b γ from rfl]
        · simp only [z, coe_add, coe_smul, seqSingle_apply_ne h0, mul_zero, add_zero]
          exact hle_all γ
      · rw [Finset.sum_eq_zero fun _ hγ' ↦ by
          rw [coe_smul, seqSingle_apply_ne (ne_of_mem_of_not_mem hγ' hγ).symm, mul_zero]]
    exact hzm_gt.not_ge ((norm_le_of_seqNonneg_of_seqLe (isSeqNonneg_seqRestrictCLM _ hz_nn)
      hzm_le).trans hfm_norm)) (hle_all γ₀)
  exact ⟨φ, by simpa [normProfile_apply, hEq0] using hf_pt γ₀⟩

/-- Sufficiency of `OC` + `AgreesWithPointwiseOnNonnegSphere` + `HasSchurStrictMonotoneSplit`
for `IsSeqContinuousOnSphereWRT τ τE normProfile` without `IsSeqMonotoneComplete`. -/
theorem isSeqContinuousOnSphereWRT_normProfile_of_oc_of_split {Γ E : Type*} {X : Γ → Type*}
    [Countable Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    {τE : TopologicalSpace E} {τX : ∀ γ, TopologicalSpace (X γ)}
    {τ : TopologicalSpace (DirectSumSeq Γ E X)} (hOC : IsSeqOrderContinuous Γ E)
    (hA3 : AgreesWithPointwiseOnNonnegSphere Γ E τE)
    (hC2 : ∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ))
    (hA4 : ∀ γ, IsSeqLowerSemicontinuous (τX γ) (norm : X γ → ℝ))
    (hsplit : HasSchurStrictMonotoneSplit Γ E X τX) :
    IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)) := by
  have hnn (z : DirectSumSeq Γ E X) : IsSeqNonneg Γ (normProfile z) :=
    isSeqNonneg_iff.mpr fun γ ↦ by rw [normProfile_apply]; exact norm_nonneg _
  refine isSeqContinuousOnSphereWRT_iff.mpr fun xs x hxs1 hx1 hxs_τ ↦ ?_
  refine (agreesWithPointwiseOnNonnegSphere_iff.mp hA3
    (fun n ↦ hnn (xs n)) (hnn x) (fun n ↦ by rw [norm_normProfile, hxs1 n])
    (by rw [norm_normProfile, hx1])).mpr (tendsto_pointwiseTop_iff.mpr fun γ₀ ↦ ?_)
  rcases hasSchurStrictMonotoneSplit_iff.mp hsplit γ₀ with hSchur | hSM
  · let _ : TopologicalSpace (X γ₀) := UniformSpace.toTopologicalSpace
    simp_rw [normProfile_apply]
    exact ((by simpa [coordProj_apply] using
      hasAbstractSchur_iff.mp hSchur (isSeqContinuousWRT_iff.mp (hC2 γ₀) hxs_τ) :
      Tendsto (fun n ↦ xs n γ₀) atTop (𝓝 (x γ₀)))).norm
  · simp_rw [normProfile_apply]
    exact tendsto_norm_coord_of_isSeqOrderContinuous_of_isStrictlyMonotoneAt hOC hSM hA4 hxs1 hx1
      fun γ ↦ by simpa [coordProj_apply] using isSeqContinuousWRT_iff.mp (hC2 γ) hxs_τ

end WeakCompatibility

/-! ### 2. Theorem 5.a.1 and Remarks 5.a.2--5.a.3 (`H(weak)` for Direct Sums) -/

/-- Direct-sum `H(weak)` from `(A3)`, `H(weak)` on `E` and `X_γ`, and the `(♜)` split. -/
theorem hasKadecKlee_directSumSeq_of_pointwise_and_split {Γ E : Type*} {X : Γ → Type*}
    [Countable Γ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
    (hA3 : AgreesWithPointwiseOnNonnegSphere Γ E (weakTop E))
    (hKKE : NormedSpace.HasKadecKlee ℝ E) (hKKX : ∀ γ, NormedSpace.HasKadecKlee ℝ (X γ))
    (hsplit : HasSchurStrictMonotoneSplit Γ E X (fun γ ↦ weakTop (X γ))) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) := by
  have hCompat := isDirectSumCompatible_weakTop Γ E X
  have hKKE_abs := hasAbstractKadecKlee_weakTop_iff.mpr hKKE
  have hOC := isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue
    (isLinearCoarserTopology_weakTop E) hKKE_abs (isPreLebesgueTopology_weakTop Γ E)
  exact hasAbstractKadecKlee_weakTop_iff.mp <| hasAbstractKadecKlee_directSumSeq
    (isLinearCoarserTopology_weakTop E) (fun γ ↦ isLinearCoarserTopology_weakTop (X γ))
    (isPreLebesgueTopology_weakTop Γ E) hCompat
    (isSeqContinuousOnSphereWRT_normProfile_of_oc_of_split hOC hA3
      (isDirectSumCompatible_iff.mp hCompat).2.1
      (fun γ ↦ isSeqLowerSemicontinuous_norm_weakTop (X γ)) hsplit)
    (fun γ ↦ hasAbstractKadecKlee_weakTop_iff.mpr (hKKX γ)) hKKE_abs

section MainWeakTheorem

variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]

/-- **Remark 5.a.2 (`(A3)` variant)** (`main.tex` lines 2077--2087): Theorem 5.a.1 holds assuming
only `(A3)` (`AgreesWithPointwiseOnNonnegSphere Γ E (weakTop E)`) and `HasKadecKlee ℝ E`. -/
theorem hasKadecKlee_directSumSeq_of_agreesWithPointwise_iff [Countable Γ] [∀ γ, Nontrivial (X γ)]
    (hA3 : AgreesWithPointwiseOnNonnegSphere Γ E (weakTop E))
    (hKKE : NormedSpace.HasKadecKlee ℝ E) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) ↔
      (∀ γ, NormedSpace.HasKadecKlee ℝ (X γ)) ∧
        HasSchurStrictMonotoneSplit Γ E X (fun γ ↦ weakTop (X γ)) := by
  refine ⟨fun hKK ↦ ?_, fun ⟨hKKX, hsplit⟩ ↦
    hasKadecKlee_directSumSeq_of_pointwise_and_split hA3 hKKE hKKX hsplit⟩
  have hres := hereditary_of_hasAbstractKadecKlee (fun γ ↦ isLinearCoarserTopology_weakTop (X γ))
    (isDirectSumCompatible_weakTop Γ E X) (hasAbstractKadecKlee_weakTop_iff.mpr hKK)
  exact ⟨fun γ ↦ hasAbstractKadecKlee_weakTop_iff.mp (hres.1.1 γ), hres.2⟩

/-- **Theorem 5.a.1** (`main.tex` lines 2025--2036): when `E` has `H(point-wise)` (even without
assuming `IsSeqMonotoneComplete Γ E`), `(⨁_{γ ∈ Γ} X_γ)_E` has `H(weak)` if and only if every
`X_γ` has `H(weak)` and `(♜)` holds (`Γ` splits into Schur coordinates and `SM` coordinates). -/
theorem hasKadecKlee_directSumSeq_of_pointwise_iff [Countable Γ] [∀ γ, Nontrivial (X γ)]
    (hKK_pt : HasAbstractKadecKlee E (pointwiseTop Γ E)) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) ↔
      (∀ γ, NormedSpace.HasKadecKlee ℝ (X γ)) ∧
        HasSchurStrictMonotoneSplit Γ E X (fun γ ↦ weakTop (X γ)) :=
  hasKadecKlee_directSumSeq_of_agreesWithPointwise_iff
    (agreesWithPointwiseOnNonnegSphere_of_hasAbstractKadecKlee_pointwiseTop
      (isLinearCoarserTopology_weakTop E)
      (fun _ _ h ↦ h.mono_right (nhds_mono (weakTop_le_pointwiseTop Γ E))) hKK_pt)
    (hasAbstractKadecKlee_weakTop_iff.mp (hKK_pt.mono (weakTop_le_pointwiseTop Γ E)))

/-- When `E` is reflexive, bounded pointwise-convergent sequences converge weakly in `E`. -/
theorem tendsto_weakTop_of_isBounded_of_tendsto_pointwiseTop
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {v : ℕ → E} {y : E} (hbdd : Bornology.IsBounded (Set.range v))
    (hpt : Tendsto v atTop (@nhds E (pointwiseTop Γ E) y)) :
    Tendsto v atTop (@nhds E (weakTop E) y) := by
  rw [tendsto_weakTop_iff_forall_dual]; intro φ
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨z, σ, hσ, hz⟩ := TauCeti.isCompact_closure_toWeakSpace_iff.mp
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl
      (hbdd.subset (Set.range_comp_subset_range ns v)))
    (v ∘ ns) fun k ↦ Set.mem_range_self k
  have hzy : z = y := IsBanachSequenceSpace.ext (Γ := Γ) z y fun γ ↦ tendsto_nhds_unique
    (by simpa only [seqEvalCLM_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz (seqEvalCLM Γ E γ))
    (by simpa only [Function.comp_def] using
      (tendsto_pointwiseTop_iff.mp hpt γ).comp (hns.comp hσ.tendsto_atTop))
  exact ⟨σ, by simpa [hzy] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz φ⟩

/-- Every reflexive Banach sequence space has pointwise sequentially closed closed unit ball. -/
theorem isUnitBallPointwiseSeqClosed_of_reflexive
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    IsUnitBallPointwiseSeqClosed Γ E := by
  rw [isUnitBallPointwiseSeqClosed_iff_def]; intro u _ hle hpt
  obtain ⟨z, σ, hσ, hz⟩ := TauCeti.isCompact_closure_toWeakSpace_iff.mp
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl
      (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hle n⟩))
    u fun n ↦ Set.mem_range_self n
  refine ⟨z, fun γ ↦ tendsto_nhds_unique
    (by simpa only [seqEvalCLM_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz (seqEvalCLM Γ E γ))
    (by simpa only [Function.comp_def] using (hpt γ).comp hσ.tendsto_atTop),
    EReal.coe_le_coe_iff.mp <| (isSeqLowerSemicontinuous_iff.mp
      (isSeqLowerSemicontinuous_norm_weakTop E) (tendsto_weakTop_iff.mpr hz)).trans <|
      liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (hle (σ n)))⟩

/-- When `E` is reflexive, `weakTop E` and `pointwiseTop Γ E` agree on sequences in the
nonnegative unit sphere. -/
theorem agreesWithPointwiseOnNonnegSphere_weakTop_of_reflexive
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    AgreesWithPointwiseOnNonnegSphere Γ E (weakTop E) :=
  agreesWithPointwiseOnNonnegSphere_iff.mpr fun v _ _ _ hv1 _ ↦
    ⟨fun h ↦ h.mono_right (nhds_mono (weakTop_le_pointwiseTop Γ E)),
     fun h ↦ tendsto_weakTop_of_isBounded_of_tendsto_pointwiseTop hRefl
       (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hv1 n).le⟩) h⟩

/-- When `E` is reflexive, `H(point-wise)` and `H(weak)` coincide on `E` (`main.tex` line 2095).
-/
theorem hasAbstractKadecKlee_pointwiseTop_iff_weakTop_of_reflexive
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasAbstractKadecKlee E (pointwiseTop Γ E) ↔ NormedSpace.HasKadecKlee ℝ E :=
  ⟨fun h ↦ hasAbstractKadecKlee_weakTop_iff.mp (h.mono (weakTop_le_pointwiseTop Γ E)),
   fun h ↦ hasAbstractKadecKlee_iff.mpr fun _ _ hu1 hx1 hpt ↦
     hasAbstractKadecKlee_iff.mp (hasAbstractKadecKlee_weakTop_iff.mpr h) hu1 hx1
       (tendsto_weakTop_of_isBounded_of_tendsto_pointwiseTop hRefl
         (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu1 n).le⟩) hpt)⟩

/-- **Remark 5.a.2 (Reflexive variant)** (`main.tex` lines 2090--2096): when `E` is reflexive,
`H(point-wise)` on `E` is both sufficient and necessary for `(⨁_{γ ∈ Γ} X_γ)_E` to have
`H(weak)`. -/
theorem hasKadecKlee_directSumSeq_of_reflexive_iff [Countable Γ] [∀ γ, Nontrivial (X γ)]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) ↔
      ((∀ γ, NormedSpace.HasKadecKlee ℝ (X γ)) ∧ HasAbstractKadecKlee E (pointwiseTop Γ E)) ∧
        HasSchurStrictMonotoneSplit Γ E X (fun γ ↦ weakTop (X γ)) := by
  refine ⟨fun hKK ↦ ?_, fun ⟨⟨hKKX, hKK_pt⟩, hsplit⟩ ↦
    (hasKadecKlee_directSumSeq_of_pointwise_iff hKK_pt).mpr ⟨hKKX, hsplit⟩⟩
  have hres := hereditary_of_hasAbstractKadecKlee (fun γ ↦ isLinearCoarserTopology_weakTop (X γ))
    (isDirectSumCompatible_weakTop Γ E X) (hasAbstractKadecKlee_weakTop_iff.mpr hKK)
  exact ⟨⟨fun γ ↦ hasAbstractKadecKlee_weakTop_iff.mp (hres.1.1 γ),
    (hasAbstractKadecKlee_pointwiseTop_iff_weakTop_of_reflexive hRefl).mpr
      (hasAbstractKadecKlee_weakTop_iff.mp hres.1.2)⟩, hres.2⟩

variable (Γ E) in
/-- Over a finite index set `Γ`, `pointwiseTop Γ E` satisfies `HasAbstractSchur`. -/
theorem hasAbstractSchur_pointwiseTop_of_finite [Finite Γ] :
    HasAbstractSchur E (pointwiseTop Γ E) := hasAbstractSchur_iff.mpr fun u x hu ↦ by
  classical
  let S : Finset Γ := Set.Finite.toFinset (Set.finite_univ (α := Γ))
  have hsum : ∀ n, u n - x = ∑ γ ∈ S, (u n γ - x γ) • seqSingle Γ E γ := fun n ↦
    IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
      rw [coe_sum, coe_sub, Finset.sum_eq_single γ]
      · simp
      · intro γ' _ hne; simp [seqSingle_apply_ne hne.symm]
      · intro hmem; exact absurd (Set.Finite.mem_toFinset _ |>.mpr (Set.mem_univ γ)) hmem
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  exact tendsto_sub_nhds_zero_iff.mp <| by
    simp_rw [hsum]; simpa using tendsto_sum_finset S fun γ _ ↦
      ((tendsto_pointwiseTop_iff.mp hu γ).sub_const (x γ)).smul_const (seqSingle Γ E γ)

variable (Γ E) in
/-- Over a finite index set `Γ`, `pointwiseTop Γ E` satisfies `H(point-wise)`. -/
theorem hasAbstractKadecKlee_pointwiseTop_of_finite [Finite Γ] :
    HasAbstractKadecKlee E (pointwiseTop Γ E) :=
  hasAbstractKadecKlee_of_hasAbstractSchur (hasAbstractSchur_pointwiseTop_of_finite Γ E)

/-- **Remark 5.a.3 (Finite-dimensional `E`, Dowling--Photi--Saejung 2007)**
(`main.tex` lines 2104--2108): over `[Finite Γ]`, Theorem 5.a.1 holds with no extra hypotheses
on `E`. -/
theorem hasKadecKlee_directSumSeq_of_finite_iff [Finite Γ] [∀ γ, Nontrivial (X γ)] :
    NormedSpace.HasKadecKlee ℝ (DirectSumSeq Γ E X) ↔
      (∀ γ, NormedSpace.HasKadecKlee ℝ (X γ)) ∧
        HasSchurStrictMonotoneSplit Γ E X (fun γ ↦ weakTop (X γ)) :=
  hasKadecKlee_directSumSeq_of_pointwise_iff (hasAbstractKadecKlee_pointwiseTop_of_finite Γ E)

end MainWeakTheorem

section SequenceKadecKleeHelpers

/-- A non-negative sequence whose `Finset.range N` partial sums are bounded is summable. -/
theorem summable_tsum_of_bdd {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {C : ℝ}
    (hbd : ∀ N, ∑ n ∈ Finset.range N, f n ≤ C) : Summable f ∧ ∑' n, f n ≤ C :=
  let hb (s : Finset ℕ) : ∑ n ∈ s, f n ≤ C := let ⟨N, hN⟩ := s.exists_nat_subset_range
    (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ hf0 _).trans (hbd N)
  have hs := summable_of_sum_le hf0 hb; ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- A Banach sequence space failing sequential order continuity fails `H(weak)`. -/
theorem not_hasKadecKlee_of_not_oc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ ℕ → ℝ)] [IsBanachSequenceSpace ℕ E]
    (h : ¬ IsSeqOrderContinuous ℕ E) : ¬ NormedSpace.HasKadecKlee ℝ E := fun hKK ↦
  h <| isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue
    (isLinearCoarserTopology_weakTop _) (hasAbstractKadecKlee_weakTop_iff.mpr hKK)
    (isPreLebesgueTopology_weakTop ℕ _)

/-- A Banach sequence space failing sequential order continuity fails `H(point-wise)`. -/
theorem not_hasAbstractKadecKlee_pointwise_of_not_oc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ ℕ → ℝ)] [IsBanachSequenceSpace ℕ E]
    (h : ¬ IsSeqOrderContinuous ℕ E) : ¬ HasAbstractKadecKlee E (pointwiseTop ℕ E) := fun hKK ↦
  h <| isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue
    (isLinearCoarserTopology_pointwiseTop ℕ _) hKK (isPreLebesgueTopology_pointwiseTop ℕ _)

/-- `H(point-wise)` implies `H(weak)` on a Banach sequence space over `ℕ`. -/
theorem hasKadecKlee_of_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ ℕ → ℝ)] [IsBanachSequenceSpace ℕ E]
    (h : HasAbstractKadecKlee E (pointwiseTop ℕ E)) : NormedSpace.HasKadecKlee ℝ E :=
  hasAbstractKadecKlee_weakTop_iff.mp <| h.mono (weakTop_le_pointwiseTop ℕ _)

/-- An element bounded below on an injective subsequence of unit coordinate vectors witnesses
failure of sequential order continuity. -/
theorem not_isSeqOrderContinuous_of_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ ℕ → ℝ)] [IsBanachSequenceSpace ℕ E]
    (x : E) {φ : ℕ → ℕ} (hφ : Function.Injective φ) {c : ℝ} (hc : 0 < c)
    (hx : ∀ k, c ≤ |x (φ k)|) (hn : ∀ k, ‖seqSingle ℕ E (φ k)‖ = 1) :
    ¬ IsSeqOrderContinuous ℕ E := fun hOC ↦ by
  classical
  exact hc.ne' <| by
    simpa [norm_smul, Real.norm_of_nonneg hc.le, hn] using (isSeqOrderContinuous_iff.mp hOC) x
      (fun k ↦ c • seqSingle ℕ E (φ k)) (fun _ ↦ isSeqNonneg_iff.mpr fun _ ↦ by
        rw [coe_smul, seqSingle_apply]; split_ifs <;> positivity)
      (fun m n hmn ↦ isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun i ↦ by
        by_cases hi : i = φ m
        exacts [.inr (by rw [coe_smul, seqSingle_apply_ne (hi ▸ hφ.ne hmn), mul_zero]),
          .inl (by rw [coe_smul, seqSingle_apply_ne hi, mul_zero])])
      (fun k i ↦ by
        rw [coe_smul, seqSingle_apply]; split_ifs with hi
        exacts [(mul_one c).symm ▸ hi ▸ hx k, (mul_zero c).symm ▸ abs_nonneg _])

end SequenceKadecKleeHelpers

end Papers.arxiv_2411_09430
