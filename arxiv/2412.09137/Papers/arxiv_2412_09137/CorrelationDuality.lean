module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Papers.arxiv_2412_09137.CorrelationFunctional
public import Papers.arxiv_2412_09137.DualHierarchy
public import TauCeti.Analysis.Normed.Algebra.Exponential
import PaperLib.Order.Partition.Mobius
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Reduced-State Duality and Observable Specializations

This module formalizes the bilinear duality between the evolved reduced observable sequence `B(t)`
and the evolved reduced state sequence `F(t)` (together with `correlationFunctional`), and
specializes the duality formula to additive-type and `s`-ary environment observables from
Section 3 of V. I. Gerasimenko (`arXiv:2412.09137`, `main.tex` lines 656–758).

## Main declarations

- `Papers.arxiv_2412_09137.compMeasurePreserving_dualCumulant`: general permutation equivariance
  of `dualCumulant` between mapped subset pairs `(K₁, Z₁)` and `(K₂, Z₂)`.
- `Papers.arxiv_2412_09137.integral_obsCumulant_liftEnvSubsetCLM_mul`: sector cumulant duality
  relating `obsCumulant` on lifted observables to `evolvedReducedSectorStep`.
- `Papers.arxiv_2412_09137.one_div_factorial_mul_sectorPairing_evolveReducedSector`: sectorwise
  antidiagonal decomposition of `(1 / s!) (B_{1+s}(t), f_{1+s})`.
- `Papers.arxiv_2412_09137.seqPairing_evolveReducedSeq_eq`: sequence duality
  `(B(t), F₀) = (B₀, F(t))`.
- `Papers.arxiv_2412_09137.seqPairing_evolveReducedSeq_of_finiteSupport`: sharp `L^1_2`-summable
  sequence duality for finitely supported reduced observable sequences.
- `Papers.arxiv_2412_09137.seqPairing_evolveReducedSeq_correlationFunctional`: representation
  `(B(t), F^{(c)}(0)) = (B(0), F(t | F_{1+0}(t)))` (`\label{w}`, `main.tex:660-662`).
- `Papers.arxiv_2412_09137.seqPairing_additive_correlationFunctional`: additive-type reduced
  observable specialization (`\label{avmar-11}`, `main.tex:726-731`).
- `Papers.arxiv_2412_09137.sAryReducedObservable`,
  `Papers.arxiv_2412_09137.seqPairing_sAry_correlationFunctional`: `s`-ary environment observable
  and its correlation-functional representation (`\label{avmar-12}`, `main.tex:735-740`).
- `Papers.arxiv_2412_09137.tracerPerturbPowComp`,
  `Papers.arxiv_2412_09137.openDissectionOp`,
  `Papers.arxiv_2412_09137.openDissectionOp_zero`,
  `Papers.arxiv_2412_09137.openDissectionOp_one`,
  `Papers.arxiv_2412_09137.correlationFunctional_eq_openDissection_tsum`: open-system
  ordered-dissection operators and series expansion of `correlationFunctional`
  (repaired `\label{f}`).

## Source correspondence

Corresponds to Section 3 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
656–758).

## Formalization Notes

- See `README.md#formalization-notes` for the documented genuine source discrepancies
  across Sections 2–4 (spurious leading `0` in `B^{(1)}(0)`, `\label{F_1(t)}` tracer integral,
  `\label{scacu}` / `\label{rrrls}` open-system mismatch, `\label{avmar-12}` domain exponent, and
  exponential convergence claims in Sections 3–4).
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### General Permutation Equivariance and Sector Cumulant Duality -/

section CumulantDuality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma noncommProd_congr_cd {α R : Type*} [Monoid R] {s₁ s₂ : Finset α}
    {f g : α → R} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x)
    (hc₁ : (s₁ : Set α).Pairwise (Function.onFun Commute f))
    (_hc₂ : (s₂ : Set α).Pairwise (Function.onFun Commute g)) :
    s₁.noncommProd f hc₁ = s₂.noncommProd g _hc₂ :=
  Finset.noncommProd_congr h₁ h₂ hc₁

/-- Permutation equivariance of `dualCumulant` carrying `(K₁, Z₁)` to `(K₂, Z₂)` along `τ`. -/
theorem compMeasurePreserving_dualCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {m : ℕ} {K₁ Z₁ K₂ Z₂ : Finset (Fin m)} (h₁ : Disjoint K₁ Z₁) (h₂ : Disjoint K₂ Z₂)
    (τ : Equiv.Perm (Fin m)) (hK : K₁.map τ.toEmbedding = K₂) (hZ : Z₁.map τ.toEmbedding = Z₂)
    (g : Lp ℝ 1 (configMeasure μ m)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ) (measurePreserving_permuteEnv μ τ)
        (dualCumulant sys ε t K₁ Z₁ h₁ g) =
      dualCumulant sys ε t K₂ Z₂ h₂ (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ)
        (measurePreserving_permuteEnv μ τ) g) := by
  let U : Lp ℝ 1 (configMeasure μ m) →L[ℝ] Lp ℝ 1 (configMeasure μ m) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ)
      (measurePreserving_permuteEnv μ τ)).toContinuousLinearMap
  change U (dualCumulant sys ε t K₁ Z₁ h₁ g) = dualCumulant sys ε t K₂ Z₂ h₂ (U g)
  rw [dualCumulant_def, dualCumulant_def]; simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hmemZ : ∀ x, τ x ∈ Z₂ ↔ x ∈ Z₁ := fun x ↦ by
    rw [← hZ, Finset.mem_map]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ (τ.injective hae) ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmemK : ∀ x, τ x ∈ K₂ ↔ x ∈ K₁ := fun x ↦ by
    rw [← hK, Finset.mem_map]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ (τ.injective hae) ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let eOpt : ClusterElem Z₁ ≃ ClusterElem Z₂ := Equiv.optionCongr
    ⟨fun z ↦ ⟨τ z.1, (hmemZ z.1).2 z.2⟩,
      fun z ↦ ⟨τ.symm z.1, (hmemZ (τ.symm z.1)).1 (by simp)⟩,
      fun z ↦ Subtype.ext (τ.symm_apply_apply z.1),
      fun z ↦ Subtype.ext (τ.apply_symm_apply z.1)⟩
  let S₁ : Finset (ClusterElem Z₁) := Finset.univ
  let S₂ : Finset (ClusterElem Z₂) := Finset.univ
  let ePart : Finpartition S₁ ≃ Finpartition S₂ :=
    (Finpartition.orderIsoOfEquiv eOpt S₁).toEquiv.trans
      ⟨fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt),
        fun Q ↦ Q.copy (Finset.map_univ_equiv eOpt).symm,
        fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  have hdec_map : ∀ B : Finset (ClusterElem Z₁),
      ((decluster K₁ B).1, (decluster K₁ B).2.map τ.toEmbedding) =
        decluster K₂ (B.map eOpt.toEmbedding) := fun B ↦ by
    ext1
    · simp only [decluster_def, decide_eq_decide, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun h ↦ ⟨none, h, rfl⟩,
        fun ⟨o, ho, h⟩ ↦ by cases o with | none => exact ho | some _ => cases h⟩
    · ext x; dsimp only; rw [Finset.mem_map, mem_snd_decluster K₂ (B.map eOpt.toEmbedding)]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, rfl⟩; rcases (mem_snd_decluster K₁ B).1 ha with ⟨hn, haK⟩ | ⟨haZ, hasome⟩
        · exact Or.inl ⟨Finset.mem_map.2 ⟨none, hn, rfl⟩, (hmemK a).2 haK⟩
        · exact Or.inr ⟨(hmemZ a).2 haZ, Finset.mem_map.2 ⟨some ⟨a, haZ⟩, hasome, rfl⟩⟩
      · rintro (⟨hn, hxK⟩ | ⟨hxZ, hsome⟩)
        · rcases Finset.mem_map.1 hn with ⟨_ | _, hoB, ho⟩
          · exact ⟨τ.symm x, (mem_snd_decluster K₁ B).2
              (Or.inl ⟨hoB, (hmemK (τ.symm x)).1 (by simpa using hxK)⟩), by simp⟩
          · cases ho
        · rcases Finset.mem_map.1 hsome with ⟨_ | z, hoB, ho⟩
          · cases ho
          · exact ⟨z.1, (mem_snd_decluster K₁ B).2 (Or.inr ⟨z.2, hoB⟩),
              congrArg Subtype.val (Option.some.inj ho)⟩
  let E₁ (B : Finset (ClusterElem Z₁)) :=
    NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K₁ B).1 (decluster K₁ B).2)
  let E₂ (B : Finset (ClusterElem Z₂)) :=
    NormedSpace.exp (t • dualSubsetGenerator sys ε (decluster K₂ B).1 (decluster K₂ B).2)
  have hconj : ∀ B, U.comp (E₁ B) = (E₂ (B.map eOpt.toEmbedding)).comp U := fun B ↦
    ContinuousLinearMap.ext fun f ↦ by
      dsimp only [ContinuousLinearMap.comp_apply, U, E₁, E₂]; rw [← hdec_map B]
      exact compMeasurePreserving_exp_dualSubsetGenerator sys ε t
        (decluster K₁ B).1 (decluster K₁ B).2 τ f
  have hprod_conj : ∀ {s : Finset (Finset (ClusterElem Z₁))} (c₁ c₂), U (s.noncommProd E₁ c₁ g) =
      (s.image (Finset.map eOpt.toEmbedding)).noncommProd E₂ c₂ (U g) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro c₁ c₂
      have ha' : a.map eOpt.toEmbedding ∉ s.image (Finset.map eOpt.toEmbedding) := by
        simpa [Finset.mem_image, (Finset.map_injective _).eq_iff] using ha
      have hcomm : (↑(insert (a.map eOpt.toEmbedding) (s.image (Finset.map eOpt.toEmbedding))) :
          Set (Finset (ClusterElem Z₂))).Pairwise (Function.onFun Commute E₂) :=
        fun x hx y hy hxy ↦ c₂
          (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hx)
          (by simpa only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq] using hy) hxy
      rw [Finset.noncommProd_insert_of_notMem s a E₁ c₁ ha, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, show U (E₁ a _) = (U.comp (E₁ a)) _ from rfl, hconj a,
        ContinuousLinearMap.comp_apply,
        ih _ (hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))]
      have hR := congrFun (congrArg DFunLike.coe
        ((noncommProd_congr_cd (Finset.image_insert _ a s) (fun _ _ ↦ rfl) c₂ hcomm).trans
          (Finset.noncommProd_insert_of_notMem _ _ E₂ hcomm ha'))) (U g)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hR; exact hR.symm
  conv_rhs => rw [← Equiv.sum_comp ePart]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hcard : #(ePart P).parts = #P.parts := by
    simpa [ePart] using Finpartition.card_parts_orderIsoOfEquiv eOpt S₁ P
  have hparts_eq : (ePart P).parts = P.parts.image (Finset.map eOpt.toEmbedding) := by
    ext C; simp [ePart, Finpartition.parts_orderIsoOfEquiv]
  have hc_img : (↑(P.parts.image (Finset.map eOpt.toEmbedding)) :
      Set (Finset (ClusterElem Z₂))).Pairwise (Function.onFun Commute E₂) := by
    rw [← hparts_eq]; exact pairwise_commute_exp_dualDecluster sys ε t h₂ (ePart P)
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, hcard]
  exact congrArg _ ((hprod_conj _ hc_img).trans (congrFun (congrArg DFunLike.coe
    (noncommProd_congr_cd hparts_eq.symm (fun _ _ ↦ rfl) hc_img _)) (U g)))

private def permuteEnvMeasurableEquivCD {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Config Ω m ≃ᵐ Config Ω m where
  toFun := permuteEnv σ
  invFun := permuteEnv σ.symm
  left_inv := permuteEnv_symm_apply σ
  right_inv x := by simpa only [Equiv.symm_symm] using permuteEnv_symm_apply σ.symm x
  measurable_toFun := measurable_permuteEnv σ
  measurable_invFun := measurable_permuteEnv σ.symm

private lemma liftEnvSubsetCLM_cast_apply_cd {m r : ℕ} (K : Finset (Fin m)) (hK : #K = r)
    (b : BoundedBorelMap (Config Ω r) ℝ) (x : Config Ω m) :
    liftEnvSubsetCLM K (hK.symm ▸ b) x = b (x.1, fun i ↦ x.2 (K.orderEmbOfFin hK i)) := by
  subst hK; simp [liftEnvSubsetCLM_apply, restrictEnv_apply]

private lemma integral_obsCumulant_liftEnvSubsetCLM_mul_add (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) {r n : ℕ} (K : Finset (Fin (r + n))) (hK : #K = r)
    (b : ObservableSector Ω r) (f : StateSector Ω μ (r + n)) :
    (∫ x : Config Ω (r + n), (obsCumulant sys ε t K (Finset.univ \ K)
        disjoint_sdiff_self_right (liftEnvSubsetCLM K (hK.symm ▸ b.1))) x * f.1 x
        ∂(configMeasure μ (r + n))) =
      (n ! : ℝ) * sectorPairing μ b (evolvedReducedSectorStep sys ε t r n f) := by
  have hadj := integral_obsCumulantSum_mul_eq sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
    (liftEnvSubsetCLM K (hK.symm ▸ b.1)) f.1
  rw [obsCumulant_def]
  have hsum_eq : (∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
      ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
        P.parts.noncommProd (obsBlockExp sys ε t K)
          (pairwise_commute_parts P (commute_obsBlockExp sys ε t disjoint_sdiff_self_right))) =
      ∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
        ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) • P.parts.noncommProd _
          (pairwise_commute_exp_obsDecluster sys ε t disjoint_sdiff_self_right P) := by
    refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (noncommProd_congr_cd rfl (fun B _ ↦ ?_) _ _)
    rw [obsBlockExp_def]
  rw [hsum_eq, hadj]
  let S₀ : Set (Fin (r + n)) := (castAddFinset r n : Set (Fin (r + n)))
  let S₁ : Set (Fin (r + n)) := (K : Set (Fin (r + n)))
  have hcardS₀ : Fintype.card ↥S₀ = r := by
    rw [show Fintype.card ↥S₀ = #(castAddFinset r n) from Fintype.card_coe _, card_castAddFinset]
  have hcardS₁ : Fintype.card ↥S₁ = r := by
    rw [show Fintype.card ↥S₁ = #K from Fintype.card_coe _, hK]
  let u₀ : Fin r → ↥S₀ := fun i ↦
    ⟨Fin.castAdd n i, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hu₀ : Function.Bijective u₀ := (Fintype.bijective_iff_injective_and_card u₀).2
    ⟨fun _ _ h ↦ Fin.castAdd_injective r n (Subtype.ext_iff.1 h), by rw [Fintype.card_fin, hcardS₀]⟩
  let u₁ : Fin r → ↥S₁ := fun i ↦
    ⟨K.orderEmbOfFin hK i, Finset.mem_coe.2 (Finset.orderEmbOfFin_mem K hK i)⟩
  have hu₁ : Function.Bijective u₁ := (Fintype.bijective_iff_injective_and_card u₁).2
    ⟨fun _ _ h ↦ (K.orderEmbOfFin hK).injective (Subtype.ext_iff.1 h),
      by rw [Fintype.card_fin, hcardS₁]⟩
  let eIn : ↥S₀ ≃ ↥S₁ := (Equiv.ofBijective u₀ hu₀).symm.trans (Equiv.ofBijective u₁ hu₁)
  have hcard_compl : Fintype.card ↥S₀ᶜ = Fintype.card ↥S₁ᶜ := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcardS₀, hcardS₁]
  let τ : Equiv.Perm (Fin (r + n)) := (Equiv.Set.sumCompl S₀).symm.trans
    ((Equiv.sumCongr eIn (Fintype.equivOfCardEq hcard_compl)).trans (Equiv.Set.sumCompl S₁))
  have hτ_cast : ∀ i : Fin r, τ (Fin.castAdd n i) = K.orderEmbOfFin hK i := fun i ↦ by
    have hm : Fin.castAdd n i ∈ S₀ :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (Equiv.Set.sumCompl S₁) ((Equiv.sumCongr eIn (Fintype.equivOfCardEq hcard_compl))
      ((Equiv.Set.sumCompl S₀).symm (Fin.castAdd n i))) = _
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hm, Equiv.sumCongr_apply, Sum.map_inl]
    change (u₁ ((Equiv.ofBijective u₀ hu₀).symm (u₀ i))).1 = _
    simp [u₁]
  have hmapK : (castAddFinset r n).map τ.toEmbedding = K := by
    ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_castAddFinset]
    refine ⟨?_, fun hjK ↦ ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rw [hτ_cast i]; exact Finset.orderEmbOfFin_mem K hK i
    · obtain ⟨i, hi⟩ := (K.orderIsoOfFin hK).surjective ⟨j, hjK⟩
      exact ⟨Fin.castAdd n i, ⟨i, rfl⟩, by rw [hτ_cast i]; exact congrArg Subtype.val hi⟩
  have hmapZ : (castAddCompl r n).map τ.toEmbedding = Finset.univ \ K := by
    rw [castAddCompl_def]
    ext j; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨a, ha, haj⟩ hjK ↦ ha ?_, fun hj ↦ ⟨τ.symm j, fun hm ↦ hj ?_, by simp⟩⟩
    · rw [← hmapK, Finset.mem_map] at hjK
      rcases hjK with ⟨b, hb, hbj⟩
      exact (τ.injective (haj.trans hbj.symm)) ▸ hb
    · have : τ (τ.symm j) ∈ (castAddFinset r n).map τ.toEmbedding :=
        Finset.mem_map_of_mem τ.toEmbedding hm
      rwa [τ.apply_symm_apply, hmapK] at this
  let g₀ : Lp ℝ 1 (configMeasure μ (r + n)) :=
    dualCumulant sys ε t (castAddFinset r n) (castAddCompl r n) disjoint_sdiff_self_right f.1
  have hdual_eq : dualCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right f.1 =
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv τ)
        (measurePreserving_permuteEnv μ τ) g₀ := by
    have hcomp := compMeasurePreserving_dualCumulant sys ε t disjoint_sdiff_self_right
      disjoint_sdiff_self_right τ hmapK hmapZ f.1
    rw [(mem_stateSectorSubmodule Ω f.1).1 f.2 τ] at hcomp
    exact hcomp.symm
  rw [hdual_eq]
  have hae : (fun x : Config Ω (r + n) ↦
      liftEnvSubsetCLM K (hK.symm ▸ b.1) x * (Lp.compMeasurePreserving (permuteEnv τ)
        (measurePreserving_permuteEnv μ τ) g₀) x) =ᵐ[configMeasure μ (r + n)]
      fun x ↦ b.1 ((permuteEnv τ x).1, fun i ↦ (permuteEnv τ x).2 (Fin.castAdd n i)) *
        g₀ (permuteEnv τ x) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving g₀ (measurePreserving_permuteEnv μ τ)] with
      x hx
    rw [hx, liftEnvSubsetCLM_cast_apply_cd K hK]
    dsimp only [Function.comp_def]
    rw [permuteEnv_apply]
    dsimp only
    simp_rw [hτ_cast]
  have hpull := (measurePreserving_permuteEnv μ τ).integral_comp
    (permuteEnvMeasurableEquivCD (Ω := Ω) τ).measurableEmbedding
    (fun y : Config Ω (r + n) ↦ b.1 (y.1, fun i ↦ y.2 (Fin.castAdd n i)) * g₀ y)
  change (∫ x : Config Ω (r + n), liftEnvSubsetCLM K (hK.symm ▸ b.1) x *
    (Lp.compMeasurePreserving (permuteEnv τ) (measurePreserving_permuteEnv μ τ) g₀) x
      ∂(configMeasure μ (r + n))) = _
  rw [integral_congr_ae hae, hpull]
  have hlift := integral_liftEnvSubsetCLM_castAdd_mul μ b.1 g₀ (card_image_castAdd r n)
  have hemb : ⇑((castAddFinset r n).orderEmbOfFin (card_image_castAdd r n)) = Fin.castAdd n :=
    (Finset.orderEmbOfFin_unique (card_image_castAdd r n)
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun _ _ h ↦ h).symm
  have hcast_eq : liftEnvSubsetCLM (castAddFinset r n)
      ((card_image_castAdd r n).symm ▸ b.1) =
      liftEnvSubsetCLM (Finset.image (Fin.castAdd n) Finset.univ)
        ((card_image_castAdd r n).symm ▸ b.1) := rfl
  have hfn_eq : (fun y : Config Ω (r + n) ↦ b.1 (y.1, fun i ↦ y.2 (Fin.castAdd n i)) * g₀ y) =
      fun y ↦ liftEnvSubsetCLM (Finset.image (Fin.castAdd n) Finset.univ)
        ((card_image_castAdd r n).symm ▸ b.1) y * g₀ y := by
    ext y
    rw [← hcast_eq, liftEnvSubsetCLM_cast_apply_cd (castAddFinset r n) (card_image_castAdd r n),
      hemb]
  have hstep : (evolvedReducedSectorStep sys ε t r n f).1 =
      (1 / (n ! : ℝ)) • marginalizeEnvTailLp μ r n g₀ :=
    coe_evolvedReducedSectorStep_apply sys ε t r n f
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [hfn_eq, hlift, sectorPairing_def, hstep]
  have hae2 : (fun y : Config Ω r ↦ b.1 y * ((1 / (n ! : ℝ)) • marginalizeEnvTailLp μ r n g₀) y)
      =ᵐ[configMeasure μ r] fun y ↦ (1 / (n ! : ℝ)) *
        (b.1 y * (marginalizeEnvTailLp μ r n g₀) y) := by
    filter_upwards [Lp.coeFn_smul (1 / (n ! : ℝ)) (marginalizeEnvTailLp μ r n g₀)] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae2, integral_const_mul]
  field_simp [hfact]

private lemma integral_obsCumulant_liftEnvSubsetCLM_mul_eq (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) {s r n : ℕ} (hs : r + n = s) (K : Finset (Fin s)) (hK : #K = r)
    (b : ObservableSector Ω r) (f : StateSector Ω μ s) :
    (∫ x : Config Ω s, (obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
        (liftEnvSubsetCLM K (hK.symm ▸ b.1))) x * f.1 x ∂(configMeasure μ s)) =
      (n ! : ℝ) * sectorPairing μ b
        (evolvedReducedSectorStep sys ε t r n (castStateSector μ hs.symm f)) := by
  subst hs
  rw [castStateSector_def]
  exact integral_obsCumulant_liftEnvSubsetCLM_mul_add sys ε t K hK b f

/-- Sector cumulant duality relating `obsCumulant` on lifted observables `liftEnvSubsetCLM K b.1`
to `evolvedReducedSectorStep`. -/
theorem integral_obsCumulant_liftEnvSubsetCLM_mul (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    {s : ℕ} (K : Finset (Fin s)) (b : ObservableSector Ω #K) (f : StateSector Ω μ s)
    (hm : #K + (s - #K) = s :=
      Nat.add_sub_of_le (K.card_le_univ.trans_eq (Fintype.card_fin s))) :
    (∫ x : Config Ω s, (obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
        (liftEnvSubsetCLM K b.1)) x * f.1 x ∂(configMeasure μ s)) =
      ((s - #K)! : ℝ) * sectorPairing μ b
        (evolvedReducedSectorStep sys ε t #K (s - #K) (castStateSector μ hm.symm f)) :=
  integral_obsCumulant_liftEnvSubsetCLM_mul_eq sys ε t hm K rfl b f

/-- Sectorwise antidiagonal decomposition of `(1 / s!) (B_{1+s}(t), f_{1+s})`. -/
theorem one_div_factorial_mul_sectorPairing_evolveReducedSector (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) (B₀ : ∀ n, ObservableSector Ω n) {s : ℕ} (f : StateSector Ω μ s) :
    (1 / (s ! : ℝ)) * sectorPairing μ (evolveReducedSector sys ε t B₀ s) f =
      ∑ r : Fin (s + 1), (1 / ((r : ℕ)! : ℝ)) *
        sectorPairing μ (B₀ r) (evolvedReducedSectorStep sys ε t r (s - r)
          (castStateSector μ (Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)).symm f)) := by
  have hint : ∀ K : Finset (Fin s), Integrable (fun x : Config Ω s ↦
      (obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
        (liftEnvSubsetCLM K (B₀ #K).1)) x * f.1 x) (configMeasure μ s) := fun K ↦ by
    let g := obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
      (liftEnvSubsetCLM K (B₀ #K).1)
    refine ((L1.integrable_coeFn f.1).norm.const_mul ‖g‖).mono'
      (g.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f.1)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm g x) (abs_nonneg _)
  have heval : sectorPairing μ (evolveReducedSector sys ε t B₀ s) f =
      ∑ K : Finset (Fin s), ((s - #K)! : ℝ) * sectorPairing μ (B₀ #K)
        (evolvedReducedSectorStep sys ε t #K (s - #K)
          (castStateSector μ (Nat.add_sub_of_le
            (K.card_le_univ.trans_eq (Fintype.card_fin s))).symm f)) := by
    rw [sectorPairing_def, coe_evolveReducedSector]
    have hfn : (fun x : Config Ω s ↦
        (∑ K : Finset (Fin s), obsCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right
          (liftEnvSubsetCLM K (B₀ #K).1)) x * f.1 x) =
        fun x ↦ ∑ K : Finset (Fin s), (obsCumulant sys ε t K (Finset.univ \ K)
          disjoint_sdiff_self_right (liftEnvSubsetCLM K (B₀ #K).1)) x * f.1 x := by
      ext x
      have hsum_eval : ∀ (S : Finset (Finset (Fin s)))
          (F : Finset (Fin s) → BoundedBorelMap (Config Ω s) ℝ),
          (∑ K ∈ S, F K) x = ∑ K ∈ S, F K x := fun S F ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_eval, Finset.sum_mul]
    have hsum_int : ∀ (S : Finset (Finset (Fin s)))
        (F : Finset (Fin s) → Config Ω s → ℝ), (∀ K ∈ S, Integrable (F K) (configMeasure μ s)) →
        Integrable (fun x ↦ ∑ K ∈ S, F K x) (configMeasure μ s) ∧
        (∫ x : Config Ω s, (∑ K ∈ S, F K x) ∂(configMeasure μ s)) =
          ∑ K ∈ S, ∫ x : Config Ω s, F K x ∂(configMeasure μ s) := by
      intro S F hF
      classical
      induction S using Finset.induction_on with
      | empty => exact ⟨by simp_rw [Finset.sum_empty]; exact integrable_zero _ _ _, by simp⟩
      | @insert a S ha ih =>
        have hF' : ∀ K ∈ S, Integrable (F K) (configMeasure μ s) :=
          fun K hK ↦ hF K (Finset.mem_insert_of_mem hK)
        obtain ⟨hSI, hintS⟩ := ih hF'
        have haI : Integrable (F a) (configMeasure μ s) := hF a (Finset.mem_insert_self a S)
        simp_rw [Finset.sum_insert ha]
        exact ⟨haI.add hSI, (integral_add haI hSI).trans (congrArg _ hintS)⟩
    rw [hfn, (hsum_int _ _ fun K _ ↦ hint K).2]
    exact Finset.sum_congr rfl fun K _ ↦
      integral_obsCumulant_liftEnvSubsetCLM_mul sys ε t K (B₀ #K) f
  rw [heval, Finset.mul_sum]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin s))))
    (t := (Finset.univ : Finset (Fin (s + 1))))
    (g := fun K : Finset (Fin s) ↦
      (⟨#K, Nat.lt_succ_of_le (K.card_le_univ.trans_eq (Fintype.card_fin s))⟩ : Fin (s + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun K : Finset (Fin s) ↦ (1 / (s ! : ℝ)) * (((s - #K)! : ℝ) * sectorPairing μ (B₀ #K)
      (evolvedReducedSectorStep sys ε t #K (s - #K)
        (castStateSector μ (Nat.add_sub_of_le
          (K.card_le_univ.trans_eq (Fintype.card_fin s))).symm f))))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∀ K ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun K ↦
      (⟨#K, Nat.lt_succ_of_le (K.card_le_univ.trans_eq (Fintype.card_fin s))⟩ : Fin (s + 1)) = r),
      (1 / (s ! : ℝ)) * (((s - #K)! : ℝ) * sectorPairing μ (B₀ #K)
        (evolvedReducedSectorStep sys ε t #K (s - #K)
          (castStateSector μ (Nat.add_sub_of_le
            (K.card_le_univ.trans_eq (Fintype.card_fin s))).symm f))) =
      (1 / (s ! : ℝ)) * (((s - (r : ℕ))! : ℝ) * sectorPairing μ (B₀ r)
        (evolvedReducedSectorStep sys ε t r (s - r)
          (castStateSector μ (Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)).symm f))) := by
    intro K hK
    have hKr : #K = (r : ℕ) := congrArg Fin.val (Finset.mem_filter.1 hK).2
    exact (by rintro _ _ _ _ rfl; rfl : ∀ {a b : ℕ} (ha : a ≤ s) (hb : b ≤ s), a = b →
      (1 / (s ! : ℝ)) * (((s - a)! : ℝ) * sectorPairing μ (B₀ a)
        (evolvedReducedSectorStep sys ε t a (s - a)
          (castStateSector μ (Nat.add_sub_of_le ha).symm f))) =
      (1 / (s ! : ℝ)) * (((s - b)! : ℝ) * sectorPairing μ (B₀ b)
        (evolvedReducedSectorStep sys ε t b (s - b)
          (castStateSector μ (Nat.add_sub_of_le hb).symm f))))
      (K.card_le_univ.trans_eq (Fintype.card_fin s)) (Nat.le_of_lt_succ r.2) hKr
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : #((Finset.univ : Finset (Finset (Fin s))).filter (fun K ↦
      (⟨#K, Nat.lt_succ_of_le (K.card_le_univ.trans_eq (Fintype.card_fin s))⟩ : Fin (s + 1)) = r)) =
      s.choose r := by
    rw [show (Finset.univ : Finset (Finset (Fin s))).filter (fun K ↦
        (⟨#K, Nat.lt_succ_of_le (K.card_le_univ.trans_eq (Fintype.card_fin s))⟩ : Fin (s + 1)) =
          r) = Finset.powersetCard (r : ℕ) (Finset.univ : Finset (Fin s)) by
      ext K; simp [Finset.mem_powersetCard, Fin.ext_iff]]
    simp [Finset.card_powersetCard]
  rw [hcard]
  have hchoose : ((s.choose r : ℕ) : ℝ) * ((r : ℕ)! : ℝ) * ((s - (r : ℕ))! : ℝ) = (s ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ r.2)
  have hsne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
  have hrne : ((r : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hcoeff : ((s.choose r : ℕ) : ℝ) * ((1 / (s ! : ℝ)) * ((s - (r : ℕ))! : ℝ)) =
      1 / ((r : ℕ)! : ℝ) := by
    field_simp [hsne, hrne]
    linarith
  calc ((s.choose r : ℕ) : ℝ) * ((1 / (s ! : ℝ)) * (((s - (r : ℕ))! : ℝ) *
          sectorPairing μ (B₀ r) (evolvedReducedSectorStep sys ε t r (s - r)
            (castStateSector μ (Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)).symm f))))
      = (((s.choose r : ℕ) : ℝ) * ((1 / (s ! : ℝ)) * ((s - (r : ℕ))! : ℝ))) *
          sectorPairing μ (B₀ r) (evolvedReducedSectorStep sys ε t r (s - r)
            (castStateSector μ (Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)).symm f)) := by ring
    _ = _ := by rw [hcoeff]

end CumulantDuality

/-! ### Sequence Duality and Observable Specializations -/

section SequenceDuality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def sectorPairingCLM {r : ℕ} (b : ObservableSector Ω r) : StateSector Ω μ r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := sectorPairing μ b
      map_add' := sectorPairing_add_right μ b
      map_smul' := fun c f ↦ by simp [sectorPairing_smul_right] }
    ‖b‖ (fun f ↦ by simpa [Real.norm_eq_abs] using abs_sectorPairing_le μ b f)

private lemma sectorPairing_tsum {r : ℕ} (b : ObservableSector Ω r)
    {f : ℕ → StateSector Ω μ r} (hf : Summable f) :
    sectorPairing μ b (∑' n : ℕ, f n) = ∑' n : ℕ, sectorPairing μ b (f n) :=
  (sectorPairingCLM (μ := μ) b).map_tsum hf

private lemma sum_fin_succ_eq_antidiagonal {E : Type*} [AddCommMonoid E] (s : ℕ)
    (a : ℕ × ℕ → E) :
    (∑ r : Fin (s + 1), a (r, s - r)) = ∑ p ∈ Finset.antidiagonal s, a p := by
  refine Finset.sum_nbij' (fun r : Fin (s + 1) ↦ ((r : ℕ), s - r))
    (fun p : ℕ × ℕ ↦ if h : p.1 < s + 1 then ⟨p.1, h⟩ else ⟨0, Nat.zero_lt_succ s⟩)
    (fun r _ ↦ Finset.mem_antidiagonal.2 (Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ by simp [r.2])
    (fun p hp ↦ by
      have hsum := Finset.mem_antidiagonal.1 hp
      have hlt : p.1 < s + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      exact Prod.ext rfl (by omega))
    (fun _ _ ↦ rfl)

private lemma summable_prod_of_antidiagonal {a : ℕ × ℕ → ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (hba : ∀ m : ℕ, (∑ p ∈ Finset.antidiagonal m, ‖a p‖) ≤ b m) :
    Summable a := by
  refine Summable.of_norm (summable_of_sum_le (c := ∑' m : ℕ, b m)
    (fun _ ↦ norm_nonneg _) fun S ↦ ?_)
  let K : Finset ℕ := S.image fun p : ℕ × ℕ ↦ p.1 + p.2
  calc ∑ p ∈ S, ‖a p‖
      ≤ ∑ p ∈ K.biUnion Finset.antidiagonal, ‖a p‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_biUnion.2
          ⟨p.1 + p.2, Finset.mem_image_of_mem _ hp, Finset.mem_antidiagonal.2 rfl⟩)
          fun _ _ _ ↦ norm_nonneg _
    _ = ∑ m ∈ K, ∑ p ∈ Finset.antidiagonal m, ‖a p‖ :=
        Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h₁ h₂ ↦
          hne ((Finset.mem_antidiagonal.1 h₁).symm.trans (Finset.mem_antidiagonal.1 h₂))
    _ ≤ ∑ m ∈ K, b m := Finset.sum_le_sum fun m _ ↦ hba m
    _ ≤ ∑' m : ℕ, b m := hb.sum_le_tsum K fun m _ ↦
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hba m)

private lemma tsum_antidiagonal_eq_tsum_prod {a : ℕ × ℕ → ℝ} (ha : Summable a) :
    (∑' s : ℕ, ∑ p ∈ Finset.antidiagonal s, a p) = ∑' r : ℕ, ∑' n : ℕ, a (r, n) := by
  let e : (Σ s : ℕ, ↥(Finset.antidiagonal s)) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.2 rfl⟩⟩
      left_inv := fun ⟨s, ⟨p, hp⟩⟩ ↦ by
        have hps : p.1 + p.2 = s := Finset.mem_antidiagonal.1 hp
        subst hps; rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : Summable (a ∘ e) := ha.comp_injective e.injective
  have hsigma : (∑' s : ℕ, ∑ p ∈ Finset.antidiagonal s, a p) = ∑' p : ℕ × ℕ, a p := by
    calc (∑' s : ℕ, ∑ p ∈ Finset.antidiagonal s, a p)
        = ∑' s : ℕ, ∑' p : ↥(Finset.antidiagonal s), a p.1 := tsum_congr fun s ↦ by
          rw [tsum_fintype, ← Finset.sum_attach (Finset.antidiagonal s) a]
          rfl
      _ = ∑' x : (Σ s : ℕ, ↥(Finset.antidiagonal s)), (a ∘ e) x := (hcomp.tsum_sigma).symm
      _ = ∑' p : ℕ × ℕ, a p := e.tsum_eq a
  rw [hsigma, ha.tsum_prod' fun r ↦ ha.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).2]

private lemma summable_evolved_shift_cd {α : ℝ} (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) (s : ℕ) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖ := by
  let M : ℝ := max α 2
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff s).2 h_sum).mul_left (2 * (M ^ s)⁻¹))
  have h2n : (2 : ℝ) ^ n ≤ M ^ n := pow_le_pow_left₀ zero_le_two (le_max_right _ _) n
  have h1m : (1 : ℝ) ≤ ((n + s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + s)
  calc (2 : ℝ) ^ (n + 1) * ‖F₀ (s + n)‖
      = 2 * (M ^ s)⁻¹ * (M ^ s * ((2 : ℝ) ^ n * ‖F₀ (s + n)‖)) := by
        rw [pow_succ]; field_simp [(pow_pos hM0 s).ne']
    _ ≤ 2 * (M ^ s)⁻¹ * (((n + s + 1 : ℕ) : ℝ) * M ^ (n + s) * ‖F₀ (n + s)‖) := by
        rw [Nat.add_comm s n, pow_add, mul_assoc (((n + s + 1 : ℕ) : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc M ^ s * ((2 : ℝ) ^ n * ‖F₀ (n + s)‖)
            ≤ M ^ s * (M ^ n * ‖F₀ (n + s)‖) := by gcongr
          _ = 1 * ((M ^ n * M ^ s) * ‖F₀ (n + s)‖) := by ring
          _ ≤ ((n + s + 1 : ℕ) : ℝ) * ((M ^ n * M ^ s) * ‖F₀ (n + s)‖) := by gcongr

/-- Sequence duality `(B(t), F₀) = (B₀, F(t))` between the evolved reduced observable
sequence `evolveReducedSeq` and the evolved reduced state sequence `evolvedReducedState`. -/
theorem seqPairing_evolveReducedSeq_eq {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α}
    (sys : TwoBodyOpenSystem Ω μ) (hγα : γ⁻¹ ≤ α) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (B₀ : ObservableSeq Ω γ hγ) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) :
    (∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ ((evolveReducedSeq sys hε t B₀).term s) (F₀ s)) =
      seqPairing μ hγα B₀ (evolvedReducedState (hα := hα) sys hε t.coe_nonneg F₀ h_sum) := by
  let a : ℕ × ℕ → ℝ := fun p ↦ (1 / ((p.1)! : ℝ)) *
    sectorPairing μ (B₀.term p.1) (evolvedReducedSectorStep sys ε (t : ℝ) p.1 p.2 (F₀ (p.1 + p.2)))
  have hM_le : max γ⁻¹ 2 ≤ max α 2 := max_le_max hγα le_rfl
  have ha_le : ∀ p : ℕ × ℕ, ‖a p‖ ≤ 2 * B₀.norm * (max α 2) ^ (p.1 + p.2) * ‖F₀ (p.1 + p.2)‖ := by
    intro ⟨r, n⟩
    have hγr : 0 < γ ^ r := pow_pos hγ r
    have hfact : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
    have hstep := ((evolvedReducedSectorStep sys ε (t : ℝ) r n).le_opNorm (F₀ (r + n))).trans
      (mul_le_mul_of_nonneg_right (norm_evolvedReducedSectorStep_le sys hε t.coe_nonneg r n)
        (norm_nonneg _))
    have h1 : (γ⁻¹) ^ r ≤ (max α 2) ^ r := pow_le_pow_left₀ (inv_nonneg.2 hγ.le)
      ((le_max_left _ _).trans hM_le) r
    have h2 : (2 : ℝ) ^ n ≤ (max α 2) ^ n := pow_le_pow_left₀ zero_le_two (le_max_right _ _) n
    have hBn := B₀.norm_nonneg
    have hBw := B₀.weight_mul_term_norm_le r
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hfact)]
    calc (1 / (r ! : ℝ)) * |sectorPairing μ (B₀.term r)
            (evolvedReducedSectorStep sys ε (t : ℝ) r n (F₀ (r + n)))|
        ≤ (1 / (r ! : ℝ)) * (‖B₀.term r‖ * ((2 : ℝ) ^ (n + 1) * ‖F₀ (r + n)‖)) := by
          gcongr
          exact (abs_sectorPairing_le μ _ _).trans
            (mul_le_mul_of_nonneg_left hstep (_root_.norm_nonneg (B₀.term r)))
      _ = 2 * (((γ ^ r / (r ! : ℝ)) * ‖B₀.term r‖) *
            (((γ⁻¹) ^ r * (2 : ℝ) ^ n) * ‖F₀ (r + n)‖)) := by
          rw [inv_pow, pow_succ]; field_simp [hγr.ne', hfact.ne']
      _ ≤ 2 * (B₀.norm * (((max α 2) ^ r * (max α 2) ^ n) * ‖F₀ (r + n)‖)) := by gcongr
      _ = 2 * B₀.norm * (max α 2) ^ (r + n) * ‖F₀ (r + n)‖ := by rw [pow_add]; ring
  have ha_sum : Summable a :=
      summable_prod_of_antidiagonal (h_sum.mul_left (2 * B₀.norm)) fun m ↦ by
    calc ∑ p ∈ Finset.antidiagonal m, ‖a p‖
        ≤ ∑ p ∈ Finset.antidiagonal m, 2 * B₀.norm * (max α 2) ^ m * ‖F₀ m‖ :=
          Finset.sum_le_sum fun p hp ↦ by rw [← Finset.mem_antidiagonal.1 hp]; exact ha_le p
      _ = 2 * B₀.norm * (((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * ‖F₀ m‖) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; ring
  have hlhs : ∀ s : ℕ, (1 / (s ! : ℝ)) *
      sectorPairing μ ((evolveReducedSeq sys hε t B₀).term s) (F₀ s) =
      ∑ p ∈ Finset.antidiagonal s, a p := fun s ↦ by
    rw [evolveReducedSeq_term, one_div_factorial_mul_sectorPairing_evolveReducedSector,
      ← sum_fin_succ_eq_antidiagonal s a]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hm : (r : ℕ) + (s - r) = s := Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)
    exact (by rintro _ rfl; simp [castStateSector_def, a] :
      ∀ {m : ℕ} (h : (r : ℕ) + (s - r) = m),
        (1 / ((r : ℕ)! : ℝ)) * sectorPairing μ (B₀.term r)
          (evolvedReducedSectorStep sys ε (t : ℝ) r (s - r) (castStateSector μ h.symm (F₀ m))) =
        a (r, s - r)) hm
  have hrhs : seqPairing μ hγα B₀ (evolvedReducedState (hα := hα) sys hε t.coe_nonneg F₀ h_sum) =
      ∑' r : ℕ, ∑' n : ℕ, a (r, n) := by
    rw [seqPairing_def]
    refine tsum_congr fun r ↦ ?_
    rw [evolvedReducedState_term, evolvedReducedSector_def,
      sectorPairing_tsum (B₀.term r) (summable_evolvedReducedSector_terms sys hε t.coe_nonneg F₀ r
        (summable_evolved_shift_cd F₀ h_sum r)), ← tsum_mul_left]
  simp_rw [hlhs]
  rw [hrhs, tsum_antidiagonal_eq_tsum_prod ha_sum]

/-- Sharp `L^1_2`-summable sequence duality for finitely supported reduced observable sequences
(`B₀.term r = 0` for `r ≥ N`). -/
theorem seqPairing_evolveReducedSeq_of_finiteSupport {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (B₀ : ObservableSeq Ω γ hγ)
    (N : ℕ) (hsupp : ∀ r, N ≤ r → B₀.term r = 0) (F₀ : ∀ m, StateSector Ω μ m)
    (h_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ‖F₀ m‖) :
    (∑' s : ℕ, (1 / (s ! : ℝ)) *
        sectorPairing μ ((evolveReducedSeq sys hε t B₀).term s) (F₀ s)) =
      ∑ r ∈ Finset.range N, (1 / (r ! : ℝ)) *
        sectorPairing μ (B₀.term r) (evolvedReducedSector sys ε (t : ℝ) F₀ r) := by
  let a : ℕ × ℕ → ℝ := fun p ↦ (1 / ((p.1)! : ℝ)) *
    sectorPairing μ (B₀.term p.1) (evolvedReducedSectorStep sys ε (t : ℝ) p.1 p.2 (F₀ (p.1 + p.2)))
  have hshift : ∀ r : ℕ, Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * ‖F₀ (r + n)‖ := fun r ↦ by
    refine (((summable_nat_add_iff r).2 h_sum).mul_left ((2 : ℝ)⁻¹ ^ r)).congr fun n ↦ ?_
    rw [inv_pow, Nat.add_comm n r, show r + n + 1 = r + (n + 1) by omega, pow_add]
    field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
  have ha_zero : ∀ r n, N ≤ r → a (r, n) = 0 := fun r n hr ↦ by
    simp [a, hsupp r hr, sectorPairing_def]
  have ha_sum : Summable a := by
    let C : ℝ := ∑ r ∈ Finset.range N, (1 / (r ! : ℝ)) * ‖B₀.term r‖ * ((2 : ℝ)⁻¹ ^ r)
    refine summable_prod_of_antidiagonal (h_sum.mul_left C) fun m ↦ ?_
    have hpt : ∀ p ∈ Finset.antidiagonal m, ‖a p‖ ≤
        (if p.1 < N then (1 / ((p.1)! : ℝ)) * ‖B₀.term p.1‖ * ((2 : ℝ)⁻¹ ^ p.1) else 0) *
          ((2 : ℝ) ^ (m + 1) * ‖F₀ m‖) := fun ⟨r, n⟩ hp ↦ by
      have hm : r + n = m := Finset.mem_antidiagonal.1 hp
      by_cases hr : r < N
      · simp only [hr, ↓reduceIte]
        have hfact : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
        have hstep := ((evolvedReducedSectorStep sys ε (t : ℝ) r n).le_opNorm (F₀ (r + n))).trans
          (mul_le_mul_of_nonneg_right (norm_evolvedReducedSectorStep_le sys hε t.coe_nonneg r n)
            (norm_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hfact)]
        calc (1 / (r ! : ℝ)) * |sectorPairing μ (B₀.term r)
                (evolvedReducedSectorStep sys ε (t : ℝ) r n (F₀ (r + n)))|
            ≤ (1 / (r ! : ℝ)) * (‖B₀.term r‖ * ((2 : ℝ) ^ (n + 1) * ‖F₀ (r + n)‖)) := by
              gcongr
              exact (abs_sectorPairing_le μ _ _).trans
                (mul_le_mul_of_nonneg_left hstep (_root_.norm_nonneg (B₀.term r)))
          _ = (1 / (r ! : ℝ)) * ‖B₀.term r‖ * (2 : ℝ)⁻¹ ^ r * ((2 : ℝ) ^ (m + 1) * ‖F₀ m‖) := by
              rw [← hm, inv_pow, show r + n + 1 = r + (n + 1) by omega, pow_add]
              field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
              ring
      · simp only [hr, ↓reduceIte, zero_mul, ha_zero r n (Nat.le_of_not_lt hr), norm_zero, le_rfl]
    calc ∑ p ∈ Finset.antidiagonal m, ‖a p‖
        ≤ ∑ p ∈ Finset.antidiagonal m,
            (if p.1 < N then (1 / ((p.1)! : ℝ)) * ‖B₀.term p.1‖ * ((2 : ℝ)⁻¹ ^ p.1) else 0) *
              ((2 : ℝ) ^ (m + 1) * ‖F₀ m‖) := Finset.sum_le_sum hpt
      _ = (∑ p ∈ Finset.antidiagonal m,
            if p.1 < N then (1 / ((p.1)! : ℝ)) * ‖B₀.term p.1‖ * ((2 : ℝ)⁻¹ ^ p.1) else 0) *
              ((2 : ℝ) ^ (m + 1) * ‖F₀ m‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * ((2 : ℝ) ^ (m + 1) * ‖F₀ m‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← sum_fin_succ_eq_antidiagonal m (fun p ↦
            if p.1 < N then (1 / ((p.1)! : ℝ)) * ‖B₀.term p.1‖ * ((2 : ℝ)⁻¹ ^ p.1) else 0)]
          calc (∑ r : Fin (m + 1), if (r : ℕ) < N then
                (1 / ((r : ℕ)! : ℝ)) * ‖B₀.term r‖ * ((2 : ℝ)⁻¹ ^ (r : ℕ)) else 0)
              = ∑ r ∈ (Finset.range (m + 1)).filter (· < N),
                  (1 / (r ! : ℝ)) * ‖B₀.term r‖ * ((2 : ℝ)⁻¹ ^ r) := by
                rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
            _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr ↦ Finset.mem_range.2 (Finset.mem_filter.1 hr).2)
                (fun _ _ _ ↦ by positivity)
  have hlhs : ∀ s : ℕ, (1 / (s ! : ℝ)) *
      sectorPairing μ ((evolveReducedSeq sys hε t B₀).term s) (F₀ s) =
      ∑ p ∈ Finset.antidiagonal s, a p := fun s ↦ by
    rw [evolveReducedSeq_term, one_div_factorial_mul_sectorPairing_evolveReducedSector,
      ← sum_fin_succ_eq_antidiagonal s a]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hm : (r : ℕ) + (s - r) = s := Nat.add_sub_of_le (Nat.le_of_lt_succ r.2)
    exact (by rintro _ rfl; simp [castStateSector_def, a] :
      ∀ {m : ℕ} (h : (r : ℕ) + (s - r) = m),
        (1 / ((r : ℕ)! : ℝ)) * sectorPairing μ (B₀.term r)
          (evolvedReducedSectorStep sys ε (t : ℝ) r (s - r) (castStateSector μ h.symm (F₀ m))) =
        a (r, s - r)) hm
  simp_rw [hlhs]
  rw [tsum_antidiagonal_eq_tsum_prod ha_sum, tsum_eq_sum (s := Finset.range N) fun r hr ↦ by
    simp [ha_zero r _ (Nat.le_of_not_lt (Finset.mem_range.not.1 hr))]]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [evolvedReducedSector_def,
    sectorPairing_tsum (B₀.term r)
      (summable_evolvedReducedSector_terms sys hε t.coe_nonneg F₀ r (hshift r)),
    ← tsum_mul_left]

/-- Mean-value representation `(B(t), F^{(c)}(0)) = (B(0), F(t | F_{1+0}(t)))` (`\label{w}`,
`main.tex:660-662`) for correlated initial states. -/
theorem seqPairing_evolveReducedSeq_correlationFunctional {γ α : ℝ} {hγ : 0 < γ} {hα : 1 < α}
    (sys : TwoBodyOpenSystem Ω μ) (hγα : γ⁻¹ ≤ α) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (B₀ : ObservableSeq Ω γ hγ) (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1)
    (h_env_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * (‖g m‖ * ‖F_env m‖))
    (hK : ‖tracerPerturbationOp sys ε (t : ℝ) F_env hF_env g hg_sym‖ < 1) :
    (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ ((evolveReducedSeq sys hε t B₀).term s)
        (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ s)) =
      ∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ (B₀.term s)
        (correlationFunctional sys ε (t : ℝ) F_env hF_env g hg_sym hK s
          (evolvedTracerState sys ε (t : ℝ) F₁₀ F_env hF_env g hg_sym)) := by
  have h_corr_sum : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m *
      ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m *
              ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖
          ≤ ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = ((m + 1 : ℕ) : ℝ) * (max α 2) ^ m * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env_sum.mul_right ‖F₁₀‖)
  have h_env2 : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖) := by
    let M : ℝ := max α 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h_env_sum.mul_left 2)
    have h2n : (2 : ℝ) ^ n ≤ M ^ n := pow_le_pow_left₀ zero_le_two (le_max_right _ _) n
    have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)
        = 2 * (1 * ((2 : ℝ) ^ n * (‖g n‖ * ‖F_env n‖))) := by rw [pow_succ]; ring
      _ ≤ 2 * (((n + 1 : ℕ) : ℝ) * (M ^ n * (‖g n‖ * ‖F_env n‖))) := by gcongr
      _ = 2 * (((n + 1 : ℕ) : ℝ) * M ^ n * (‖g n‖ * ‖F_env n‖)) := by ring
  rw [seqPairing_evolveReducedSeq_eq (hα := hα) sys hγα hε t B₀
    (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) h_corr_sum, seqPairing_def]
  refine tsum_congr fun s ↦ ?_
  rw [evolvedReducedState_term, correlationFunctional_evolvedTracerState sys F_env hF_env g hg_sym
    hε t.coe_nonneg F₁₀ hF_env0 hg0 h_env2 hK s]

/-- Additive-type reduced observable specialization of `\label{w}` (`\label{avmar-11}`,
`main.tex:726-731`). -/
theorem seqPairing_additive_correlationFunctional {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (O₁₀ : ObservableSector Ω 0) (O₀₁ : BoundedBorelMap Ω ℝ) (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1)
    (h_env2 : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε (t : ℝ) F_env hF_env g hg_sym‖ < 1) :
    (∑' s : ℕ, (1 / (s ! : ℝ)) * sectorPairing μ
        ((evolveReducedSeq sys hε t
          (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁)).term s)
        (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ s)) =
      (∫ x : Config Ω 0, O₁₀.1 x *
        (evolvedTracerState sys ε (t : ℝ) F₁₀ F_env hF_env g hg_sym).1 x ∂(configMeasure μ 0)) +
      (∫ x : Config Ω 1, O₀₁ (x.2 0) *
        (correlationFunctional sys ε (t : ℝ) F_env hF_env g hg_sym hK 1
          (evolvedTracerState sys ε (t : ℝ) F₁₀ F_env hF_env g hg_sym)).1 x
          ∂(configMeasure μ 1)) := by
  have h_corr2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) *
      ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc (2 : ℝ) ^ (m + 1) * ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖
          ≤ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env2.mul_right ‖F₁₀‖)
  rw [seqPairing_evolveReducedSeq_of_finiteSupport sys hε t
    (additiveReducedObservable (γ := γ) (hγ := hγ) O₁₀ O₀₁) 2 (fun r hr ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp)
    (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) h_corr2]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    additiveReducedObservable_zero]
  rw [correlationFunctional_evolvedTracerState sys F_env hF_env g hg_sym hε t.coe_nonneg F₁₀
    hF_env0 hg0 h_env2 hK 1, evolvedTracerState_def, sectorPairing_def, sectorPairing_def]
  simp_rw [additiveReducedObservable_one_apply]

/-- `s`-ary environment reduced observable `B^{(s)}(0)` supported in sector `s`
(`main.tex:733-740`), whose sector-`s` component is `(u, u_1, ..., u_s) ↦ O_{0+s}(u_1, ..., u_s)`.
-/
def sAryReducedObservable {γ : ℝ} {hγ : 0 < γ} (s : ℕ) (O₀ₛ : BoundedBorelMap (Fin s → Ω) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin s)) (y : Fin s → Ω), O₀ₛ (fun i ↦ y (σ i)) = O₀ₛ y) :
    ObservableSeq Ω γ hγ where
  term n :=
    if h : n = s then
      h ▸ ⟨BoundedBorelMap.compL (fun x : Config Ω s ↦ x.2)
          (by fun_prop : Measurable fun x : Config Ω s ↦ x.2) O₀ₛ, by
        rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
        intro σ x; simp [permuteEnv_apply, hsym σ x.2]⟩
    else 0
  bddAbove := by
    let b : ObservableSector Ω s := ⟨BoundedBorelMap.compL (fun x : Config Ω s ↦ x.2)
      (by fun_prop : Measurable fun x : Config Ω s ↦ x.2) O₀ₛ, by
      rw [mem_observableSectorSubmodule, isEnvSymmetric_iff]
      intro σ x; simp [permuteEnv_apply, hsym σ x.2]⟩
    refine ⟨max 0 ((γ ^ s / (s ! : ℝ)) * ‖b‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases h : n = s
    · subst h; simp only [↓reduceDIte]; exact le_max_right _ _
    · simp [h]

@[simp] theorem sAryReducedObservable_apply_self {γ : ℝ} {hγ : 0 < γ} (s : ℕ)
    (O₀ₛ : BoundedBorelMap (Fin s → Ω) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin s)) (y : Fin s → Ω), O₀ₛ (fun i ↦ y (σ i)) = O₀ₛ y)
    (x : Config Ω s) :
    ((sAryReducedObservable (γ := γ) (hγ := hγ) s O₀ₛ hsym).term s).1 x = O₀ₛ x.2 := by
  unfold sAryReducedObservable; simp

@[simp] theorem sAryReducedObservable_apply_ne {γ : ℝ} {hγ : 0 < γ} (s : ℕ)
    (O₀ₛ : BoundedBorelMap (Fin s → Ω) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin s)) (y : Fin s → Ω), O₀ₛ (fun i ↦ y (σ i)) = O₀ₛ y)
    {n : ℕ} (hn : n ≠ s) :
    (sAryReducedObservable (γ := γ) (hγ := hγ) s O₀ₛ hsym).term n = 0 := by
  unfold sAryReducedObservable; simp [hn]

/-- `s`-ary environment observable specialization of `\label{w}` (`\label{avmar-12}`,
`main.tex:735-740`). -/
theorem seqPairing_sAry_correlationFunctional {γ : ℝ} {hγ : 0 < γ}
    (sys : TwoBodyOpenSystem Ω μ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0) (s : ℕ)
    (O₀ₛ : BoundedBorelMap (Fin s → Ω) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin s)) (y : Fin s → Ω), O₀ₛ (fun i ↦ y (σ i)) = O₀ₛ y)
    (F₁₀ : StateSector Ω μ 0)
    (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
    (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
      Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
    (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))
    (hF_env0 : (F_env 0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.pi fun _ : Fin 0 ↦ μ] 1)
    (hg0 : ∀ x, g 0 x = 1)
    (h_env2 : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hK : ‖tracerPerturbationOp sys ε (t : ℝ) F_env hF_env g hg_sym‖ < 1) :
    (∑' k : ℕ, (1 / (k ! : ℝ)) * sectorPairing μ
        ((evolveReducedSeq sys hε t
          (sAryReducedObservable (γ := γ) (hγ := hγ) s O₀ₛ hsym)).term k)
        (correlatedSectorState μ F_env hF_env g hg_sym F₁₀ k)) =
      (1 / (s ! : ℝ)) * ∫ x : Config Ω s, O₀ₛ x.2 *
        (correlationFunctional sys ε (t : ℝ) F_env hF_env g hg_sym hK s
          (evolvedTracerState sys ε (t : ℝ) F₁₀ F_env hF_env g hg_sym)).1 x
          ∂(configMeasure μ s) := by
  have h_corr2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) *
      ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      calc (2 : ℝ) ^ (m + 1) * ‖correlatedSectorState μ F_env hF_env g hg_sym F₁₀ m‖
          ≤ (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖ * ‖F₁₀‖) := by
            gcongr; exact norm_correlatedSectorState_le μ F_env hF_env g hg_sym F₁₀ m
        _ = (2 : ℝ) ^ (m + 1) * (‖g m‖ * ‖F_env m‖) * ‖F₁₀‖ := by ring)
      (h_env2.mul_right ‖F₁₀‖)
  rw [seqPairing_evolveReducedSeq_of_finiteSupport sys hε t
    (sAryReducedObservable (γ := γ) (hγ := hγ) s O₀ₛ hsym) (s + 1) (fun r hr ↦
      sAryReducedObservable_apply_ne (hγ := hγ) s O₀ₛ hsym (by omega))
    (correlatedSectorState μ F_env hF_env g hg_sym F₁₀) h_corr2]
  rw [Finset.sum_eq_single s (fun r _ hr ↦ by
    rw [sAryReducedObservable_apply_ne (hγ := hγ) s O₀ₛ hsym hr, sectorPairing_def]
    simp) (fun hs ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self s)) hs)]
  rw [correlationFunctional_evolvedTracerState sys F_env hF_env g hg_sym hε t.coe_nonneg F₁₀
    hF_env0 hg0 h_env2 hK s, sectorPairing_def]
  simp_rw [sAryReducedObservable_apply_self]

end SequenceDuality

/-! ### Open-System Ordered-Dissection Series -/

section OpenDissection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private lemma tsum_antidiagonal_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : ℕ → F →L[ℝ] G} {g : ℕ → E →L[ℝ] F}
    (hf : Summable fun m ↦ ‖f m‖) (hg : Summable fun n ↦ ‖g n‖) :
    (Summable fun n ↦ ‖∑ p ∈ Finset.antidiagonal n, (f p.1).comp (g p.2)‖) ∧
      (∑' n : ℕ, ‖∑ p ∈ Finset.antidiagonal n, (f p.1).comp (g p.2)‖) ≤
        (∑' m, ‖f m‖) * (∑' n, ‖g n‖) ∧
      (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, (f p.1).comp (g p.2)) =
        (∑' m : ℕ, f m).comp (∑' n : ℕ, g n) := by
  let a : ℕ × ℕ → E →L[ℝ] G := fun p ↦ (f p.1).comp (g p.2)
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have ha_norm : Summable fun p : ℕ × ℕ ↦ ‖a p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ ContinuousLinearMap.opNorm_comp_le _ _) hprod_norm
  let e : (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.2 rfl⟩⟩
      left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by cases Finset.mem_antidiagonal.1 hp; rfl
      right_inv := fun _ ↦ rfl }
  have hcomp_norm : Summable fun x : (Σ n : ℕ, ↥(Finset.antidiagonal n)) ↦ ‖a (e x)‖ :=
    ha_norm.comp_injective e.injective
  have hsig_norm : Summable fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, ‖a p‖ := by
    refine hcomp_norm.sigma.congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ ‖a p‖)]; rfl
  have hsum_norm : Summable fun n ↦ ‖∑ p ∈ Finset.antidiagonal n, a p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _) hsig_norm
  have hbd : (∑' n : ℕ, ‖∑ p ∈ Finset.antidiagonal n, a p‖) ≤ (∑' m, ‖f m‖) * (∑' n, ‖g n‖) := by
    calc (∑' n : ℕ, ‖∑ p ∈ Finset.antidiagonal n, a p‖)
        ≤ ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, ‖a p‖ :=
          hsum_norm.tsum_le_tsum (fun _ ↦ norm_sum_le _ _) hsig_norm
      _ = ∑' p : ℕ × ℕ, ‖a p‖ := by
          calc (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, ‖a p‖)
              = ∑' n : ℕ, ∑' p : ↥(Finset.antidiagonal n), ‖a p.1‖ := tsum_congr fun n ↦ by
                rw [tsum_fintype, ← Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ ‖a p‖)]; rfl
            _ = ∑' x : (Σ n : ℕ, ↥(Finset.antidiagonal n)), ‖a (e x)‖ := hcomp_norm.tsum_sigma.symm
            _ = ∑' p : ℕ × ℕ, ‖a p‖ := e.tsum_eq (fun p ↦ ‖a p‖)
      _ ≤ ∑' p : ℕ × ℕ, ‖f p.1‖ * ‖g p.2‖ :=
          ha_norm.tsum_le_tsum (fun p ↦ ContinuousLinearMap.opNorm_comp_le _ _) hprod_norm
      _ = (∑' m, ‖f m‖) * (∑' n, ‖g n‖) := by
          rw [hprod_norm.tsum_prod' fun m ↦ hg.mul_left ‖f m‖]
          simp_rw [tsum_mul_left]; rw [tsum_mul_right]
  have ha : Summable a := ha_norm.of_norm
  have hcomp : Summable (a ∘ e) := ha.comp_injective e.injective
  have heq : (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p) =
      (∑' m : ℕ, f m).comp (∑' n : ℕ, g n) := by
    have hsig : (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p) = ∑' p : ℕ × ℕ, a p := by
      calc (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p)
          = ∑' n : ℕ, ∑' p : ↥(Finset.antidiagonal n), a p.1 := tsum_congr fun n ↦ by
            rw [tsum_fintype, ← Finset.sum_attach (Finset.antidiagonal n) a]; rfl
        _ = ∑' x : (Σ n : ℕ, ↥(Finset.antidiagonal n)), (a ∘ e) x := hcomp.tsum_sigma.symm
        _ = ∑' p : ℕ × ℕ, a p := e.tsum_eq a
    rw [hsig, ha.tsum_prod' fun m ↦ ha.comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).2]
    have hrow : ∀ m : ℕ, (∑' n : ℕ, a (m, n)) = (f m).comp (∑' n : ℕ, g n) := fun m ↦
      ((ContinuousLinearMap.compL ℝ E F G (f m)).map_tsum hg.of_norm).symm
    simp_rw [hrow]
    exact (((ContinuousLinearMap.compL ℝ E F G).flip (∑' n : ℕ, g n)).map_tsum hf.of_norm).symm
  exact ⟨hsum_norm, hbd, heq⟩

variable (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
  (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
  (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
  (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))

/-- `k`-fold ordered composition coefficient of `tracerPerturbationOp ^ k` at total degree `n`,
summing `A_{0, r_1} ∘ ⋯ ∘ A_{0, r_k}` over compositions `r_1 + ⋯ + r_k = n` (`r_i ≥ 1`). -/
def tracerPerturbPowComp : ℕ → ℕ → StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0
  | 0, n => if n = 0 then ContinuousLinearMap.id ℝ (StateSector Ω μ 0) else 0
  | k + 1, n => ∑ r ∈ Finset.Icc 1 n,
      (scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 r).comp
        (tracerPerturbPowComp k (n - r))

private lemma tracerPerturbPowComp_eq_zero_of_lt : ∀ (k n : ℕ), n < k →
    tracerPerturbPowComp sys ε t F_env hF_env g hg_sym k n = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    simp only [tracerPerturbPowComp]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    rw [tracerPerturbPowComp_eq_zero_of_lt k (n - r) (by omega), ContinuousLinearMap.comp_zero]

private lemma tracerPerturbPowComp_succ_eq_antidiagonal (k n : ℕ) :
    tracerPerturbPowComp sys ε t F_env hF_env g hg_sym (k + 1) n =
      ∑ p ∈ Finset.antidiagonal n,
        (if p.1 = 0 then 0 else scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 p.1).comp
          (tracerPerturbPowComp sys ε t F_env hF_env g hg_sym k p.2) := by
  simp only [tracerPerturbPowComp]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    (if a = 0 then 0 else scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 a).comp
      (tracerPerturbPowComp sys ε t F_env hF_env g hg_sym k b))]
  rw [Finset.sum_range_succ']
  simp only [ite_true, ContinuousLinearMap.zero_comp, add_zero]
  refine Finset.sum_nbij' (fun r ↦ r - 1) (fun j ↦ j + 1)
    (fun r hr ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hr; omega))
    (fun j hj ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hj; omega))
    (fun r hr ↦ by have := Finset.mem_Icc.1 hr; omega) (fun _ _ ↦ by omega)
    (fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
      have hr0 : r ≠ 0 := by omega
      have hsub : r - 1 + 1 = r := by omega
      simp [hsub, hr0])

/-- Open-system `(1 + n)`-order dissection operator `\widetilde{\mathfrak{V}}_{1+n}(t, s)`
(including the `1 / n!` factorial weight) in the repaired series `(\ref{f})`–`(\ref{skrrc})`,
expanding over ordered compositions `m + r_1 + ⋯ + r_k = n` (`r_i ≥ 1`) with sign `(-1)^k`. -/
def openDissectionOp (s n : ℕ) : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ s :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k •
    ∑ m ∈ Finset.range (n + 1),
      (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m).comp
        (tracerPerturbPowComp sys ε t F_env hF_env g hg_sym k (n - m))

/-- Leading `n = 0` open-system dissection operator `\widetilde{\mathfrak{V}}_1(t, s)`
matching `\label{rrrls}` (`main.tex:713-716`). -/
theorem openDissectionOp_zero (s : ℕ) :
    openDissectionOp sys ε t F_env hF_env g hg_sym s 0 =
      scatteringCumulantOp sys ε t F_env hF_env g hg_sym s 0 := by
  simp [openDissectionOp, tracerPerturbPowComp]

/-- First-order `n = 1` open-system dissection operator `\widetilde{\mathfrak{V}}_2(t, s)`
(open-system repair of `\label{rrrls}`, `main.tex:717-719`), equal to
`\widehat{\mathfrak{A}}_2(t, s) - \widehat{\mathfrak{A}}_1(t, s) ∘ \widehat{\mathfrak{A}}_2(t, 0)`.
-/
theorem openDissectionOp_one (s : ℕ) :
    openDissectionOp sys ε t F_env hF_env g hg_sym s 1 =
      scatteringCumulantOp sys ε t F_env hF_env g hg_sym s 1 -
        (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s 0).comp
          (scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 1) := by
  simp only [openDissectionOp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_smul, pow_one, neg_one_smul, tracerPerturbPowComp, Nat.sub_zero, Nat.sub_self,
    Finset.Icc_self, Finset.sum_singleton, ite_true, ite_false, Nat.one_ne_zero,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero,
    add_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, sub_eq_add_neg]

/-- Operator-norm summability of `r ↦ ‖scatteringCumulantOp ... 0 (r + 1)‖`. -/
theorem summable_norm_scatteringCumulantOp_zero_succ {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖)) :
    Summable fun r : ℕ ↦ ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (((summable_nat_add_iff 1).2 h_sum).mul_left (Real.exp (2 * |t| * max 0 sys.rateTracerBound)))
  have h := norm_scatteringCumulantOp_le sys F_env hF_env g hg_sym hε ht 0 (r + 1)
  rwa [Nat.zero_add] at h

/-- Exact open-system ordered-dissection series expansion of `correlationFunctional`
(repaired `\label{f}` + `\label{skrrc}`): whenever
`∑_{r ≥ 1} ‖\widehat{\mathfrak{A}}_{1+r}(t, 0)‖ < 1`, the ordered-dissection series
`∑' n, openDissectionOp ... s n ψ` converges absolutely to `correlationFunctional ... s ψ`. -/
theorem correlationFunctional_eq_openDissection_tsum {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hq : (∑' r : ℕ, ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖) < 1)
    (s : ℕ) (ψ : StateSector Ω μ 0) :
    let hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1 := by
      rw [tracerPerturbationOp_def]
      exact (norm_tsum_le_tsum_norm (summable_norm_scatteringCumulantOp_zero_succ sys F_env hF_env
        g hg_sym hε ht h_sum)).trans_lt hq
    correlationFunctional sys ε t F_env hF_env g hg_sym hK s ψ =
      ∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n ψ := by
  intro hK
  let A₀ := fun r ↦ if r = 0 then (0 : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0)
    else scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 r
  let P := tracerPerturbPowComp sys ε t F_env hF_env g hg_sym
  let q := ∑' r : ℕ, ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖
  have hP_zero : ∀ k r, r < k → P k r = 0 := fun k r h ↦
    tracerPerturbPowComp_eq_zero_of_lt sys ε t F_env hF_env g hg_sym k r h
  have hA₀_succ_norm : Summable fun r ↦
      ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖ :=
    summable_norm_scatteringCumulantOp_zero_succ sys F_env hF_env g hg_sym hε ht h_sum
  have hA₀_norm : Summable fun r ↦ ‖A₀ r‖ := by
    rw [← summable_nat_add_iff 1]; simpa [A₀] using hA₀_succ_norm
  have hA₀_tsum_norm : (∑' r, ‖A₀ r‖) = q := by
    rw [hA₀_norm.tsum_eq_zero_add]; simp [A₀, q]
  have hA₀_tsum : (∑' r, A₀ r) = tracerPerturbationOp sys ε t F_env hF_env g hg_sym := by
    rw [hA₀_norm.of_norm.tsum_eq_zero_add, tracerPerturbationOp_def]; simp [A₀]
  have hP : ∀ k : ℕ, (Summable fun n ↦ ‖P k n‖) ∧ (∑' n, ‖P k n‖) ≤ q ^ k ∧
      (∑' n, P k n) = (tracerPerturbationOp sys ε t F_env hF_env g hg_sym) ^ k := by
    intro k; induction k with
    | zero =>
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hne : n ≠ 0 := by simpa using hn
        simp [P, tracerPerturbPowComp, hne], ?_, ?_⟩
      · rw [tsum_eq_single 0 fun n hn ↦ by simp [P, tracerPerturbPowComp, hn]]
        simpa [P, tracerPerturbPowComp] using ContinuousLinearMap.norm_id_le
          (𝕜 := ℝ) (E := StateSector Ω μ 0)
      · rw [tsum_eq_single 0 fun n hn ↦ by simp [P, tracerPerturbPowComp, hn], pow_zero]
        rfl
    | succ k ih =>
      obtain ⟨hsk, hbk, heqk⟩ := ih
      have ⟨hs, hb, heq⟩ := tsum_antidiagonal_comp hA₀_norm hsk
      have hcongr : ∀ n, P (k + 1) n = ∑ p ∈ Finset.antidiagonal n, (A₀ p.1).comp (P k p.2) :=
        fun n ↦ tracerPerturbPowComp_succ_eq_antidiagonal sys ε t F_env hF_env g hg_sym k n
      refine ⟨hs.congr fun n ↦ by rw [hcongr n], ?_, ?_⟩
      · calc (∑' n, ‖P (k + 1) n‖) =
              ∑' n, ‖∑ p ∈ Finset.antidiagonal n, (A₀ p.1).comp (P k p.2)‖ :=
              tsum_congr fun n ↦ by rw [hcongr n]
          _ ≤ (∑' r, ‖A₀ r‖) * (∑' n, ‖P k n‖) := hb
          _ ≤ q * q ^ k := by
              rw [hA₀_tsum_norm]
              exact mul_le_mul_of_nonneg_left hbk (tsum_nonneg fun _ ↦ norm_nonneg _)
          _ = q ^ (k + 1) := by rw [pow_succ']
      · rw [tsum_congr hcongr, heq, hA₀_tsum, heqk, pow_succ']; rfl
  let D : ℕ → StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 :=
    fun r ↦ ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k • P k r
  have hq_nn : 0 ≤ q := tsum_nonneg fun _ ↦ norm_nonneg _
  have hgeom : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_nn hq
  have hpair_norm : Summable fun p : ℕ × ℕ ↦ ‖P p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun k ↦ (hP k).1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (hP k).2.1) hgeom⟩
  have hD_norm : Summable fun r ↦ ‖D r‖ := by
    have hD_le : ∀ r, ‖D r‖ ≤ ∑' k : ℕ, ‖P k r‖ := fun r ↦ by
      refine (norm_sum_le _ _).trans ?_
      rw [tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), norm_zero]]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_le
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hpair_norm.prod_symm).2
  have hD_tsum : (∑' r : ℕ, D r) =
      ∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k := by
    let B : ℕ → ℕ → StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 := fun r k ↦ (-1 : ℝ) ^ k • P k r
    have hB_norm : Summable fun p : ℕ × ℕ ↦ ‖B p.1 p.2‖ := by
      refine hpair_norm.prod_symm.congr fun p ↦ ?_
      dsimp [B]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hB_sum : Summable (Function.uncurry B) := hB_norm.of_norm
    have hD_eq : ∀ r, D r = ∑' k : ℕ, B r k := fun r ↦
      (tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
        change (-1 : ℝ) ^ k • P k r = 0
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), smul_zero]).symm
    have hrow : ∀ r, Summable fun k ↦ B r k := fun r ↦
      summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun k hk ↦ by
        change (-1 : ℝ) ^ k • P k r = 0
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), smul_zero]
    have hcol : ∀ k, Summable fun r ↦ B r k := fun k ↦
      ((hP k).1.of_norm).const_smul ((-1 : ℝ) ^ k)
    simp_rw [hD_eq]
    rw [← Summable.tsum_comm' (f := B) hB_sum hrow hcol]
    refine tsum_congr fun k ↦ ?_
    change (∑' r : ℕ, (-1 : ℝ) ^ k • P k r) = _
    rw [((hP k).1.of_norm).tsum_const_smul, (hP k).2.2, ← smul_pow, neg_one_smul]
  have hshift : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖g (s + m)‖ * ‖F_env (s + m)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff s).2 h_sum)
    have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + s + 1) :=
      pow_le_pow_right₀ one_le_two (by omega)
    rw [Nat.add_comm s m]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hAs_norm : Summable fun m ↦ ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_scatteringCumulantOp_le sys F_env hF_env g hg_sym hε ht s)
      (hshift.mul_left _)
  have ⟨hsV, _, heqV⟩ := tsum_antidiagonal_comp hAs_norm hD_norm
  have hV_eq : ∀ n, openDissectionOp sys ε t F_env hF_env g hg_sym s n =
      ∑ p ∈ Finset.antidiagonal n,
        (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s p.1).comp (D p.2) := fun n ↦ by
    rw [openDissectionOp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
      (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m).comp (D r))]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    rw [show D (n - m) = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k • P k (n - m) by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      rw [hP_zero k (n - m) (by have := Finset.mem_range.not.1 hnot; omega), smul_zero]]
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_sum, map_smul]
    rfl
  have hV_sum : Summable fun n ↦ openDissectionOp sys ε t F_env hF_env g hg_sym s n :=
    hsV.of_norm.congr fun n ↦ (hV_eq n).symm
  have hgeomK : Summable fun k : ℕ ↦
      (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k :=
    summable_geometric_of_norm_lt_one (by rwa [norm_neg])
  have h1 : (∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n) ψ =
      ∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n ψ :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ s) ψ).map_tsum hV_sum
  have h2 : (∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m)
        ((∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ) =
      ∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m
        ((∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ) :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ s) _).map_tsum hAs_norm.of_norm
  have h3 : (∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ =
      ∑' k : ℕ, ((-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ 0) ψ).map_tsum hgeomK
  rw [correlationFunctional_eq_neumann_tsum sys ε t F_env hF_env g hg_sym hK s ψ, ← h3, ← h2, ← h1]
  have hOp : (∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n) =
      (∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m).comp
        (∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) := by
    rw [tsum_congr hV_eq, heqV, hD_tsum]
  rw [hOp, ContinuousLinearMap.comp_apply]

end OpenDissection

end

end Papers.arxiv_2412_09137
