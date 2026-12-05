module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.AngelescoAdaptedDet

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Topology.Circle.Arc

/-!
# Unconditional Adapted Normality and Endpoint-Atom Witnesses for Angelesco Systems

Under standard Lean axioms, this module completes the branch-cut adaptation for Angelesco systems
when the final ordered measure `μ_r` (`r ≥ 2`) may carry a positive point mass at `Circle.exp t₀`.
Combining the angle-space pushforward and simplex decomposition from `AngelescoAdaptedDet` with
strict positivity of the chord-modulus integral establishes an unconditional positive chord-modulus
determinant formula for `adaptedMomentMatrix t₀ μ n`, unique existence (`IsAdaptedPhiNormal`) of
the monic Type II Laurent multiple orthogonal function for every multi-index of any Angelesco
system up to measure permutation, equivalence with `IsPhiNormal` whenever `μ_{r-1}` has zero mass
at `Circle.exp t₀`, and explicit `r = 2` intended-domain witnesses with two-point arc intersection
and positive Dirac mass at `Circle.exp 0`.

## Main declarations

* Unconditional adapted determinant formula and non-vanishing:
  `det_adaptedMomentMatrix_angelesco_eq`, `det_adaptedMomentMatrix_angelesco_ne_zero`.
* Adapted Type II orthogonality and normality: `adaptedHalfSpanEval`, `adaptedMonicPhiAnsatz`,
  `adaptedMomentRhs`, `IsAdaptedMonicPhi`, `IsAdaptedPhiNormal`,
  `isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq`,
  `isAdaptedPhiNormal_iff_det_adaptedMomentMatrix_ne_zero_all`,
  `isAdaptedMonicPhi_iff_isMonicPhi`, `isAdaptedPhiNormal_iff_isPhiNormal`,
  `isAdaptedPhiNormal_of_isOrderedAngelescoSystem`,
  `exists_branch_perm_isAdaptedPhiNormal_of_isAngelescoSystem`.
* Intended-domain endpoint witnesses: `exists_two_inter_angelescoSystem`,
  `exists_atom_endpoint_angelescoSystem`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section `\label{ss:Angelesco}`,
lines 867–949):
* `\label{rem:badAngelesco}` (lines 946–949) and `\label{thm:Angelesco}` adapted branch:
  `det_adaptedMomentMatrix_angelesco_eq`, `det_adaptedMomentMatrix_angelesco_ne_zero`,
  `IsAdaptedMonicPhi`, `IsAdaptedPhiNormal`, `isAdaptedPhiNormal_of_isOrderedAngelescoSystem`,
  `exists_branch_perm_isAdaptedPhiNormal_of_isAngelescoSystem`.
* Two-point arc intersection and upper-endpoint atom witnesses:
  `exists_two_inter_angelescoSystem`, `exists_atom_endpoint_angelescoSystem`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators ENNReal Matrix Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Unconditional Positive Determinant of `adaptedMomentMatrix` -/

private lemma det_adaptedMomentMatrix_angelesco_eq_of_two_le {t₀ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ) (n : Fin r → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (adaptedMomentMatrix t₀ μ n).det =
        ((-1 : ℂ) ^ angelescoSignExp n) * (Complex.I ^ angelescoPhaseExp n) *
          (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ * (C : ℂ) := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  have hinf : ∀ j : Fin r, (μ j).support.Infinite := hμ.2.1
  obtain ⟨a, b, Γ, hab, hchain, hinf_len, hΓ, hsupp⟩ := hμ.exists_ordered_Icc
  let ν : Fin r → Measure ℝ := fun j ↦ (μ j).map (adaptedAngleMap t₀ j)
  have _ (j : Fin r) : IsFiniteMeasure (ν j) :=
    Measure.isFiniteMeasure_map (μ j) (adaptedAngleMap t₀ j)
  let πν : Measure (∀ j : Fin r, Fin (n j) → ℝ) :=
    Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ ν j
  let πμ : Measure (∀ j : Fin r, Fin (n j) → Circle) :=
    Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j
  let pushMap : (∀ j : Fin r, Fin (n j) → Circle) → (∀ j : Fin r, Fin (n j) → ℝ) :=
    fun z j s ↦ adaptedAngleMap t₀ j (z j s)
  have hpush_meas : Measurable pushMap :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun s ↦
      (measurable_adaptedAngleMap t₀ j).comp ((measurable_pi_apply s).comp (measurable_pi_apply j))
  have hπ_map : πμ.map pushMap = πν := by
    have hblock (j : Fin r) :
        (Measure.pi fun _ : Fin (n j) ↦ μ j).map (fun x s ↦ adaptedAngleMap t₀ j (x s)) =
          Measure.pi fun _ : Fin (n j) ↦ ν j :=
      Measure.pi_map_pi (μ := fun _ : Fin (n j) ↦ μ j) (f := fun _ ↦ adaptedAngleMap t₀ j)
        (fun _ ↦ (measurable_adaptedAngleMap t₀ j).aemeasurable)
    have houter :=
      Measure.pi_map_pi
        (X := fun j : Fin r ↦ Fin (n j) → Circle)
        (Y := fun j : Fin r ↦ Fin (n j) → ℝ)
        (μ := fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j)
        (f := fun j (x : Fin (n j) → Circle) (s : Fin (n j)) ↦ adaptedAngleMap t₀ j (x s))
        (fun j ↦ (measurable_pi_iff.2 fun s ↦ (measurable_adaptedAngleMap t₀ j).comp
          (measurable_pi_apply s)).aemeasurable)
    change (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j).map
        (fun x j s ↦ adaptedAngleMap t₀ j (x j s)) =
      Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ ν j
    rw [houter]
    exact congrArg Measure.pi (funext hblock)
  let F : (∀ j : Fin r, Fin (n j) → ℝ) → ℂ := fun θ ↦
    centeredVandermonde id (multiIndexNorm n)
        (fun p ↦
          let q := (blockIndexEquiv n).symm p
          Complex.exp (Complex.I * (θ q.1 q.2 : ℂ) / 2)) *
      (∏ j : Fin r,
        centeredVandermonde id (n j) (fun s ↦ Complex.exp (Complex.I * (θ j s : ℂ) / 2)))
  have hint_F : Integrable F πν := by
    let f : ∀ l : Fin r, Fin (n l) → ℝ → ℂ := fun l s θ ↦
      (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ (-((n l : ℤ) - 1) + 2 * (s : ℤ))
    let g : Fin (∑ l : Fin r, n l) → ℝ → ℂ := fun k θ ↦
      (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))
    have hnorm_exp (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ) / 2)‖ = 1 := by
      rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hfg (l : Fin r) (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) :
        Integrable (fun θ : ℝ ↦ f l s θ * g k θ) (ν l) := by
      have hm : Measurable (fun θ : ℝ ↦ f l s θ * g k θ) :=
        ((Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).div_const 2)).pow_const _).mul
        ((Complex.continuous_exp.measurable.comp
          ((measurable_const.mul Complex.measurable_ofReal).div_const 2)).pow_const _)
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ ↦ by
        simp only [f, g, norm_mul, norm_zpow, hnorm_exp, one_zpow, mul_one, le_rfl])
    refine (integrable_det_multiBlockMatrix_mul_prod_det (μ := ν) hfg).congr
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [centeredVandermonde_def]
      exact congrArg Matrix.det rfl
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      have htr : (Matrix.of fun (a b : Fin (n l)) ↦ f l a (θ l b)) =
          (centeredVandermondeMatrix id (n l)
            (fun b ↦ Complex.exp (Complex.I * (θ l b : ℂ) / 2))).transpose := by
        ext a b; rfl
      rw [htr, Matrix.det_transpose, centeredVandermonde_def]
  let U : Set (∀ j : Fin r, Fin (n j) → ℝ) :=
    ⋃ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)), angleSimplexRegion a b σ
  have hm_σ (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
      MeasurableSet (angleSimplexRegion a b σ) := measurableSet_angleSimplexRegion a b σ
  have hm_U : MeasurableSet U := MeasurableSet.iUnion hm_σ
  have hae_supp : ∀ᵐ θ : ∀ j : Fin r, Fin (n j) → ℝ ∂πν,
      ∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j) := by
    have hm_set : MeasurableSet {θ : ∀ j : Fin r, Fin (n j) → ℝ |
        ∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)} := by
      have hset : {θ : ∀ j : Fin r, Fin (n j) → ℝ |
          ∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)} =
          ⋂ (j : Fin r) (s : Fin (n j)),
            (fun θ : ∀ l : Fin r, Fin (n l) → ℝ ↦ θ j s) ⁻¹' Set.Icc (a j) (b j) := by
        ext θ; simp
      rw [hset]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun s ↦
        measurableSet_Icc.preimage ((measurable_pi_apply s).comp (measurable_pi_apply j))
    rw [← hπ_map, ae_map_iff hpush_meas.aemeasurable hm_set]
    have hae_z : ∀ᵐ z : ∀ j : Fin r, Fin (n j) → Circle ∂πμ,
        ∀ (j : Fin r) (s : Fin (n j)), z j s ∈ (μ j).support := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro s
      have hmp1 : MeasurePreserving (Function.eval j) πμ
          (Measure.pi fun _ : Fin (n j) ↦ μ j) :=
        MeasureTheory.measurePreserving_eval
          (μ := fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) j
      have hmp2 : MeasurePreserving (Function.eval s)
          (Measure.pi fun _ : Fin (n j) ↦ μ j) (μ j) :=
        MeasureTheory.measurePreserving_eval (μ := fun _ : Fin (n j) ↦ μ j) s
      exact (hmp2.comp hmp1).quasiMeasurePreserving.ae Measure.support_mem_ae
    exact hae_z.mono fun z hz j s ↦
      adaptedAngleMap_mem_Icc_of_ordered hr hab hchain hinf_len j (hΓ j ▸ hsupp j (hz j s))
  have hae_zero : ∀ᵐ θ : ∀ j : Fin r, Fin (n j) → ℝ ∂πν, θ ∉ U → F θ = 0 := by
    refine hae_supp.mono fun θ hθ hnot ↦ ?_
    have hcoll : ∃ j : Fin r, ¬ Function.Injective (θ j) := by
      by_contra hinj_all
      push Not at hinj_all
      let σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) := fun j ↦ Tuple.sort (θ j)
      exact hnot (Set.mem_iUnion.2 ⟨σ, hθ, fun j ↦
        (Tuple.monotone_sort (θ j)).strictMono_of_injective ((hinj_all j).comp (σ j).injective)⟩)
    obtain ⟨j₀, hj₀⟩ := hcoll
    simp only [Function.Injective, not_forall] at hj₀
    obtain ⟨s₁, s₂, hseq, hsne⟩ := hj₀
    have hdet0 :
        centeredVandermonde id (n j₀)
            (fun s ↦ Complex.exp (Complex.I * (θ j₀ s : ℂ) / 2)) = 0 := by
      rw [centeredVandermonde_def]
      exact Matrix.det_zero_of_row_eq hsne (funext fun _ ↦ by
        simp [centeredVandermondeMatrix_apply, hseq])
    dsimp only [F]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hdet0, mul_zero]
  have hsplit_U : ∫ θ, F θ ∂πν = ∫ θ in U, F θ ∂πν := by
    have hcomp : ∫ θ in Uᶜ, F θ ∂πν = 0 :=
      setIntegral_eq_zero_of_ae_eq_zero (hae_zero.mono fun _ hθ hθc ↦ hθ hθc)
    rw [← integral_add_compl hm_U hint_F, hcomp, add_zero]
  have hsum_U : ∫ θ in U, F θ ∂πν =
      ∑ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)), ∫ θ in angleSimplexRegion a b σ, F θ ∂πν := by
    rw [show U = ⋃ σ ∈ (Finset.univ : Finset (∀ j : Fin r, Equiv.Perm (Fin (n j)))),
        angleSimplexRegion a b σ by simp [U]]
    exact integral_biUnion_finset Finset.univ (fun σ _ ↦ hm_σ σ)
      (fun _ _ _ _ hne ↦ pairwiseDisjoint_angleSimplexRegion a b hne)
      fun _ _ ↦ hint_F.integrableOn
  have hterm (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
      ∫ θ in angleSimplexRegion a b σ, F θ ∂πν =
        Complex.I ^ angelescoPhaseExp n *
          ((∫ θ in angleSimplexRegion a b σ,
            angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s)) ∂πν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    exact setIntegral_congr_fun (hm_σ σ) fun _ hθ ↦ angle_vandermonde_eq_chord hab hchain σ hθ
  let C : ℝ := ∑ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)),
    ∫ θ in angleSimplexRegion a b σ,
      angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s)) ∂πν
  have hC_pos : 0 < C := by
    obtain ⟨δ, Ubox, hδ_pos, hU_prop, hU_box⟩ :=
      exists_pos_box_on_simplex μ n a b Γ hinf hab hchain hΓ hsupp
    let σ₀ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) := fun j ↦ Equiv.refl (Fin (n j))
    have hnonneg (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
        0 ≤ ∫ θ in angleSimplexRegion a b σ,
          angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s)) ∂πν :=
      setIntegral_nonneg (hm_σ σ) fun θ _ ↦
        angelescoChordIntegrand_nonneg (fun j s ↦ Circle.exp (θ j s))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ ↦ hnonneg σ) (Finset.mem_univ σ₀))
    let B : Set (∀ j : Fin r, Fin (n j) → Circle) :=
      Set.univ.pi fun j ↦ Set.univ.pi fun s ↦ Ubox j s
    let gCh : (∀ j : Fin r, Fin (n j) → ℝ) → ℝ :=
      fun θ ↦ angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s))
    have hgCh_cont : Continuous gCh :=
      continuous_angelescoChordIntegrand.comp
        (continuous_pi fun j ↦ continuous_pi fun s ↦
          Circle.exp.continuous.comp ((continuous_apply s).comp (continuous_apply j)))
    have hgCh_comp : gCh ∘ pushMap = angelescoChordIntegrand := by
      ext z
      exact congrArg angelescoChordIntegrand
        (funext fun j ↦ funext fun s ↦ circleExp_adaptedAngleMap t₀ j (z j s))
    have hint_chμ_all : Integrable angelescoChordIntegrand πμ :=
      (integrable_angelescoChordIntegrand μ n).re
    have hpull_eq :
        ∫ θ in angleSimplexRegion a b σ₀, gCh θ ∂πν =
          ∫ z in pushMap ⁻¹' (angleSimplexRegion a b σ₀), angelescoChordIntegrand z ∂πμ := by
      rw [← hπ_map]
      have hint_ch : Integrable gCh (πμ.map pushMap) :=
        (integrable_map_measure hgCh_cont.aestronglyMeasurable hpush_meas.aemeasurable).2
          (hgCh_comp ▸ hint_chμ_all)
      rw [setIntegral_map (hm_σ σ₀) hint_ch.aestronglyMeasurable hpush_meas.aemeasurable]
      exact congrArg (fun f ↦ ∫ z in pushMap ⁻¹' (angleSimplexRegion a b σ₀), f z ∂πμ) hgCh_comp
    change 0 < ∫ θ in angleSimplexRegion a b σ₀, gCh θ ∂πν
    rw [hpull_eq]
    have hB_meas : MeasurableSet B :=
      MeasurableSet.univ_pi fun j ↦ MeasurableSet.univ_pi fun s ↦ (hU_prop j s).1.measurableSet
    have hB_sub : B ⊆ pushMap ⁻¹' (angleSimplexRegion a b σ₀) := by
      intro z hz
      have hbox := hU_box z (fun j s ↦ (hz j (Set.mem_univ _)) s (Set.mem_univ _))
      have hmem_pre (j : Fin r) (s : Fin (n j)) :
          pushMap z j s = branchArg t₀ (z j s : ℂ) := by
        dsimp only [pushMap]
        rw [adaptedAngleMap_def]
        split_ifs with hj
        · exact (branchArg_eq_branchArgIoc_of_ne t₀ ((hbox.1.1 j s).2 hj.2)).symm
        · rfl
      refine ⟨fun j s ↦ ?_, fun j s₁ s₂ hs ↦ ?_⟩
      · rw [hmem_pre j s]
        have hzg := hbox.1.1 j s
        by_cases hj : (j : ℕ) + 1 = r
        · exact (branchArg_mem_Icc_of_mem_circleExp_Icc_ne (hab j).1 (hab j).2.2
            (hΓ j ▸ hzg.1) (hzg.2 hj)).1
        · exact (branchArg_mem_Icc_of_not_last hab hchain hinf_len hj (hΓ j ▸ hzg.1)).1
      · change pushMap z j (σ₀ j s₁) < pushMap z j (σ₀ j s₂)
        dsimp only [σ₀, Equiv.refl_apply]
        rw [hmem_pre j s₁, hmem_pre j s₂]
        exact hbox.1.2 j hs
    have hB_pos : 0 < πμ B := by
      dsimp only [πμ, B]
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro j _
      rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
      intro s _
      exact (hU_prop j s).2.ne'
    have hB_ne_top : πμ B ≠ ⊤ := measure_ne_top πμ B
    have hint_chμ :
        IntegrableOn angelescoChordIntegrand (pushMap ⁻¹' (angleSimplexRegion a b σ₀)) πμ :=
      hint_chμ_all.integrableOn
    have hmono_int : ∫ z in B, angelescoChordIntegrand z ∂πμ ≤
        ∫ z in pushMap ⁻¹' (angleSimplexRegion a b σ₀), angelescoChordIntegrand z ∂πμ :=
      setIntegral_mono_set hint_chμ (Filter.Eventually.of_forall angelescoChordIntegrand_nonneg)
        hB_sub.eventuallySubset
    have hlow_int : δ * (πμ B).toReal ≤ ∫ z in B, angelescoChordIntegrand z ∂πμ := by
      have hconst : ∫ _ in B, δ ∂πμ = δ * (πμ B).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (C := δ) (hs := hB_ne_top))
        (hint_chμ.mono_set hB_sub) hB_meas fun z hz ↦ ?_
      exact (hU_box z (fun j s ↦ (hz j (Set.mem_univ _)) s (Set.mem_univ _))).2
    exact lt_of_lt_of_le (mul_pos hδ_pos (ENNReal.toReal_pos hB_pos.ne' hB_ne_top))
      (hlow_int.trans hmono_int)
  refine ⟨C, hC_pos, ?_⟩
  rw [det_adaptedMomentMatrix_eq t₀ μ n, hsplit_U, hsum_U]
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast [C]
  ring

private lemma momentMatrix_fin_one_eq (t₀ t₁ : ℝ) (μ : Fin 1 → Measure Circle) (n : Fin 1 → ℕ) :
    momentMatrix t₀ μ n = momentMatrix t₁ μ n := by
  have hnorm : multiIndexNorm n = n 0 := by simp [multiIndexNorm_def]
  ext row col
  obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [momentMatrix_blockIndexEquiv, momentMatrix_blockIndexEquiv,
    momentBlock_apply, momentBlock_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hexp :
      -(multiIndexNorm n : ℤ) + 2 * ((col : ℕ) : ℤ) + ((n 0 : ℤ) - 2 * ((s : ℕ) : ℤ)) =
        2 * (((col : ℕ) : ℤ) - ((s : ℕ) : ℤ)) := by
    omega
  exact (halfPow_add_circle t₀ z _ _).symm.trans
    (by rw [hexp, halfPow_two_mul, ← halfPow_two_mul t₁, ← hexp]; exact halfPow_add_circle t₁ z _ _)

/-- Unconditional positive chord-modulus determinant representation for `adaptedMomentMatrix t₀ μ n`
across every ordered Angelesco system `μ : Fin r → Measure Circle` (for any `r : ℕ`, regardless of
point masses at `Circle.exp t₀`). -/
theorem det_adaptedMomentMatrix_angelesco_eq {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ) (n : Fin r → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (adaptedMomentMatrix t₀ μ n).det =
        ((-1 : ℂ) ^ angelescoSignExp n) * (Complex.I ^ angelescoPhaseExp n) *
          (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ * (C : ℂ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have h0 : multiIndexNorm n = 0 := by simp [multiIndexNorm_def]
    have hs0 : angelescoSignExp n = 0 := by simp [angelescoSignExp_def]
    have hp0 : angelescoPhaseExp n = 0 := by simp [angelescoPhaseExp_def, h0, hs0]
    have : IsEmpty (Fin (multiIndexNorm n)) := by rw [h0]; exact Fin.isEmpty
    refine ⟨1, one_pos, ?_⟩
    rw [Matrix.det_isEmpty, hs0, hp0]
    simp
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · obtain ⟨t₁, σ, hord₁, hno_atom₁⟩ :=
      hμ.isAngelescoSystem.exists_perm_isOrderedAngelescoSystem_of_no_shared_atom
        fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim
    have hσ : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    subst hσ
    obtain ⟨C, hC_pos, hdet⟩ := det_momentMatrix_angelesco_eq hord₁ hno_atom₁ n
    refine ⟨C, hC_pos, ?_⟩
    rw [adaptedMomentMatrix_eq_momentMatrix_of_le_one t₀ le_rfl,
      momentMatrix_fin_one_eq t₀ t₁ μ n]
    exact hdet
  · exact det_adaptedMomentMatrix_angelesco_eq_of_two_le (by omega) hμ n

/-- For every ordered Angelesco system `μ : Fin r → Measure Circle` and every multi-index
`n : Fin r → ℕ`, `(adaptedMomentMatrix t₀ μ n).det ≠ 0` unconditionally (even when `μ_{r-1}` has a
Dirac atom at `Circle.exp t₀`). -/
theorem det_adaptedMomentMatrix_angelesco_ne_zero {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ) (n : Fin r → ℕ) :
    (adaptedMomentMatrix t₀ μ n).det ≠ 0 := by
  obtain ⟨C, hC_pos, hdet⟩ := det_adaptedMomentMatrix_angelesco_eq hμ n
  rw [hdet]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ Complex.I_ne_zero
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n j)))
  · exact Complex.ofReal_ne_zero.2 hC_pos.ne'

/-! ### Section 2: Adapted Type II Orthogonality (`IsAdaptedMonicPhi` and `IsAdaptedPhiNormal`) -/

/-- Branch-adapted half-integer span evaluation `∑ s : Fin d, c s * adaptedHalfPow t₀ j z (...)`
for the `j`-th measure. -/
def adaptedHalfSpanEval (t₀ : ℝ) {r : ℕ} (j : Fin r) (start : ℤ) {d : ℕ}
    (c : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑ s : Fin d, c s * adaptedHalfPow t₀ j z (start + 2 * (s : ℤ))

theorem adaptedHalfSpanEval_def (t₀ : ℝ) {r : ℕ} (j : Fin r) (start : ℤ) {d : ℕ}
    (c : Fin d → ℂ) (z : ℂ) :
    adaptedHalfSpanEval t₀ j start c z =
      ∑ s : Fin d, c s * adaptedHalfPow t₀ j z (start + 2 * (s : ℤ)) :=
  rfl

/-- Branch-adapted evaluation of the monic Type II half-power expansion `monicPhiAnsatz t₀ N c`
with respect to the `j`-th square-root branch (`halfPowIoc t₀` for `j = r - 1` when `r ≥ 2`, else
`halfPow t₀`). -/
def adaptedMonicPhiAnsatz (t₀ : ℝ) {r : ℕ} (j : Fin r) (N : ℕ)
    (c : Fin N → ℂ) (z : ℂ) : ℂ :=
  adaptedHalfPow t₀ j z (N : ℤ) + adaptedHalfSpanEval t₀ j (-(N : ℤ)) c z

theorem adaptedMonicPhiAnsatz_def (t₀ : ℝ) {r : ℕ} (j : Fin r) (N : ℕ)
    (c : Fin N → ℂ) (z : ℂ) :
    adaptedMonicPhiAnsatz t₀ j N c z =
      adaptedHalfPow t₀ j z (N : ℤ) + adaptedHalfSpanEval t₀ j (-(N : ℤ)) c z :=
  rfl

/-- Away from `Circle.exp t₀`, `adaptedMonicPhiAnsatz` coincides pointwise on `Circle` with
`monicPhiAnsatz`. -/
theorem adaptedMonicPhiAnsatz_eq_monicPhiAnsatz_of_ne (t₀ : ℝ) {r : ℕ} (j : Fin r) (N : ℕ)
    (c : Fin N → ℂ) {z : Circle} (hz : z ≠ Circle.exp t₀) :
    adaptedMonicPhiAnsatz t₀ j N c (z : ℂ) = monicPhiAnsatz t₀ N c (z : ℂ) := by
  simp [adaptedMonicPhiAnsatz_def, monicPhiAnsatz_def, adaptedHalfSpanEval_def, halfSpanEval_def,
    adaptedHalfPow_eq_halfPow_of_ne t₀ j hz]

/-- When `N` is even, every term in `monicPhiAnsatz` is an integer power of `z`, so
`adaptedMonicPhiAnsatz` agrees identically with `monicPhiAnsatz` everywhere on `ℂ`. -/
theorem adaptedMonicPhiAnsatz_eq_monicPhiAnsatz_of_even (t₀ : ℝ) {r : ℕ} (j : Fin r) {N : ℕ}
    (hN : Even N) (c : Fin N → ℂ) (z : ℂ) :
    adaptedMonicPhiAnsatz t₀ j N c z = monicPhiAnsatz t₀ N c z := by
  obtain ⟨k, rfl⟩ := hN
  rw [adaptedMonicPhiAnsatz_def, monicPhiAnsatz_def, adaptedHalfSpanEval_def, halfSpanEval_def]
  have hlead : ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; ring
  rw [hlead, adaptedHalfPow_two_mul, halfPow_two_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : -((2 * (k : ℤ))) + 2 * (s : ℤ) = 2 * (-(k : ℤ) + (s : ℤ)) := by ring
  rw [hs, adaptedHalfPow_two_mul, halfPow_two_mul]

/-- Right-hand side moment vector for the adapted monic Type II linear system. -/
def adaptedMomentRhs (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row : Fin (multiIndexNorm n)) : ℂ :=
  let p := (blockIndexEquiv n).symm row
  ∫ z : Circle,
    adaptedHalfPow t₀ p.1 (z : ℂ) (multiIndexNorm n : ℤ) *
      adaptedHalfPow t₀ p.1 (z : ℂ) ((n p.1 : ℤ) - 2 * (p.2 : ℤ)) ∂(μ p.1)

theorem adaptedMomentRhs_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row : Fin (multiIndexNorm n)) :
    adaptedMomentRhs t₀ μ n row =
      let p := (blockIndexEquiv n).symm row
      ∫ z : Circle,
        adaptedHalfPow t₀ p.1 (z : ℂ) (multiIndexNorm n : ℤ) *
          adaptedHalfPow t₀ p.1 (z : ℂ) ((n p.1 : ℤ) - 2 * (p.2 : ℤ)) ∂(μ p.1) :=
  rfl

/-- Block-indexed evaluation of `adaptedMomentRhs` along `blockIndexEquiv`. -/
theorem adaptedMomentRhs_blockIndexEquiv (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (j : Fin r) (s : Fin (n j)) :
    adaptedMomentRhs t₀ μ n (blockIndexEquiv n ⟨j, s⟩) =
      ∫ z : Circle,
        adaptedHalfPow t₀ j (z : ℂ) (multiIndexNorm n : ℤ) *
          adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := by
  rw [adaptedMomentRhs_def, Equiv.symm_apply_apply]

/-- Adapted monic Type II Laurent multiple orthogonality: `φ : ℂ → ℂ` has the monic half-power
expansion `monicPhiAnsatz t₀ |n| c` and satisfies the orthogonality relations with respect to
`μ j` using `adaptedHalfPow t₀ j` (`(t₀, t₀ + 2π]` on `μ_r` for `r ≥ 2`, `[t₀, t₀ + 2π)` on all
other measures). -/
def IsAdaptedMonicPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) : Prop :=
  ∃ c : Fin (multiIndexNorm n) → ℂ,
    φ = monicPhiAnsatz t₀ (multiIndexNorm n) c ∧
      ∀ (j : Fin r) (s : Fin (n j)),
        ∫ z : Circle,
          adaptedMonicPhiAnsatz t₀ j (multiIndexNorm n) c (z : ℂ) *
            adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0

theorem isAdaptedMonicPhi_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) :
    IsAdaptedMonicPhi t₀ μ n φ ↔
      ∃ c : Fin (multiIndexNorm n) → ℂ,
        φ = monicPhiAnsatz t₀ (multiIndexNorm n) c ∧
          ∀ (j : Fin r) (s : Fin (n j)),
            ∫ z : Circle,
              adaptedMonicPhiAnsatz t₀ j (multiIndexNorm n) c (z : ℂ) *
                adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0 :=
  Iff.rfl

/-- Adapted `φ`-normality: unique existence of `φ : ℂ → ℂ` satisfying `IsAdaptedMonicPhi t₀ μ n φ`.
-/
def IsAdaptedPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) : Prop :=
  ∃! φ : ℂ → ℂ, IsAdaptedMonicPhi t₀ μ n φ

theorem isAdaptedPhiNormal_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsAdaptedPhiNormal t₀ μ n ↔ ∃! φ : ℂ → ℂ, IsAdaptedMonicPhi t₀ μ n φ :=
  Iff.rfl

/-- Linear-system characterization of `IsAdaptedMonicPhi` on `monicPhiAnsatz t₀ |n| c`. -/
theorem isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℂ) :
    IsAdaptedMonicPhi t₀ μ n (monicPhiAnsatz t₀ (multiIndexNorm n) c) ↔
      adaptedMomentMatrix t₀ μ n *ᵥ c = -adaptedMomentRhs t₀ μ n := by
  have hmulVec (j : Fin r) (s : Fin (n j)) :
      ∫ z : Circle,
        adaptedMonicPhiAnsatz t₀ j (multiIndexNorm n) c (z : ℂ) *
          adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) =
        (adaptedMomentMatrix t₀ μ n *ᵥ c + adaptedMomentRhs t₀ μ n)
          (blockIndexEquiv n ⟨j, s⟩) := by
    have hspan_int : Integrable (fun z : Circle ↦
        adaptedHalfSpanEval t₀ j (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
          adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) (μ j) := by
      simp only [adaptedHalfSpanEval_def, Finset.sum_mul]
      refine integrable_finsetSum _ fun l _ ↦ ?_
      simpa only [mul_assoc] using
        (integrable_adaptedHalfPow_mul_circle t₀ j (μ j) _ _).const_mul (c l)
    simp only [adaptedMonicPhiAnsatz_def, add_mul, Pi.add_apply, adaptedMomentRhs_blockIndexEquiv]
    rw [integral_add (integrable_adaptedHalfPow_mul_circle t₀ j (μ j) _ _) hspan_int, add_comm]
    congr 1
    simp only [adaptedHalfSpanEval_def, Finset.sum_mul, Matrix.mulVec, dotProduct,
      adaptedMomentMatrix_blockIndexEquiv, adaptedMomentBlock_apply]
    rw [integral_finsetSum _ fun l _ ↦ by
      simpa only [mul_assoc] using
        (integrable_adaptedHalfPow_mul_circle t₀ j (μ j) _ _).const_mul (c l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, mul_comm (c l)]
  constructor
  · rintro ⟨c', heq, horth⟩
    obtain rfl := monicPhiAnsatz_injective t₀ (multiIndexNorm n) heq
    ext row
    obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    have hjs := horth j s
    rw [hmulVec j s, Pi.add_apply] at hjs
    rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]
    exact hjs
  · intro h
    refine ⟨c, rfl, fun j s ↦ ?_⟩
    rw [hmulVec j s, Pi.add_apply, h, Pi.neg_apply, neg_add_cancel]

private lemma existsUnique_mulVec_eq_iff_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (b : m → ℂ) :
    (∃! c : m → ℂ, M *ᵥ c = b) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨c, hc, huniq⟩ hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact hv0 (add_eq_left.1 (huniq (c + v) (by
      dsimp only; rw [Matrix.mulVec_add, hc, hMv, add_zero])))
  · intro hdet
    have hunit : IsUnit M.det := Ne.isUnit hdet
    refine ⟨M⁻¹ *ᵥ b, ?_, fun c hc ↦ ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    · rw [← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]

/-- Adapted moment-matrix criterion: `IsAdaptedPhiNormal t₀ μ n` holds if and only if
`(adaptedMomentMatrix t₀ μ n).det ≠ 0`. -/
theorem isAdaptedPhiNormal_iff_det_adaptedMomentMatrix_ne_zero_all (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    IsAdaptedPhiNormal t₀ μ n ↔ (adaptedMomentMatrix t₀ μ n).det ≠ 0 := by
  rw [← existsUnique_mulVec_eq_iff_det_ne_zero (adaptedMomentMatrix t₀ μ n)
    (-adaptedMomentRhs t₀ μ n)]
  constructor
  · rintro ⟨φ, ⟨c, rfl, horth⟩, huniq⟩
    refine ⟨c, (isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c).1 ⟨c, rfl, horth⟩,
      fun c' hc' ↦ monicPhiAnsatz_injective t₀ (multiIndexNorm n) ?_⟩
    exact huniq _ ((isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c').2 hc')
  · rintro ⟨c, hc, huniq⟩
    refine ⟨monicPhiAnsatz t₀ (multiIndexNorm n) c,
      (isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c).2 hc, fun φ hφ ↦ ?_⟩
    rcases hφ with ⟨c', rfl, horth⟩
    rw [huniq c' ((isAdaptedMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c').1 ⟨c', rfl, horth⟩)]

/-- When `μ_{r-1}` has zero mass at `Circle.exp t₀`, `IsAdaptedMonicPhi` agrees with `IsMonicPhi`.
-/
theorem isAdaptedMonicPhi_iff_isMonicPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    (φ : ℂ → ℂ) :
    IsAdaptedMonicPhi t₀ μ n φ ↔ IsMonicPhi t₀ μ n φ := by
  have hint_eq (c : Fin (multiIndexNorm n) → ℂ) (j : Fin r) (s : Fin (n j)) :
      ∫ z : Circle,
        adaptedMonicPhiAnsatz t₀ j (multiIndexNorm n) c (z : ℂ) *
          adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) =
      ∫ z : Circle,
        monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := by
    by_cases hj : 2 ≤ r ∧ (j : ℕ) + 1 = r
    · have hr_pos : 0 < r := by omega
      have hj_eq : j = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := by
        ext; exact show (j : ℕ) = r - 1 by omega
      have hae : ∀ᵐ z : Circle ∂(μ j), z ≠ Circle.exp t₀ := by
        rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using (hj_eq ▸ hno_atom hr_pos)
      exact integral_congr_ae (hae.mono fun z hz ↦ by
        dsimp only
        rw [adaptedMonicPhiAnsatz_eq_monicPhiAnsatz_of_ne t₀ j _ c hz,
          adaptedHalfPow_eq_halfPow_of_ne t₀ j hz])
    · exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        simp [adaptedMonicPhiAnsatz_def, monicPhiAnsatz_def, adaptedHalfSpanEval_def,
          halfSpanEval_def, adaptedHalfPow_def, hj])
  constructor
  · rintro ⟨c, rfl, horth⟩
    exact ⟨⟨c, rfl⟩, fun j s ↦ (hint_eq c j s).symm.trans (horth j s)⟩
  · rintro ⟨⟨c, rfl⟩, horth⟩
    exact ⟨c, rfl, fun j s ↦ (hint_eq c j s).trans (horth j s)⟩

/-- When `μ_{r-1}` has zero mass at `Circle.exp t₀`, `IsAdaptedPhiNormal` agrees with `IsPhiNormal`.
-/
theorem isAdaptedPhiNormal_iff_isPhiNormal (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0) :
    IsAdaptedPhiNormal t₀ μ n ↔ IsPhiNormal t₀ μ n := by
  simp only [isAdaptedPhiNormal_def, isPhiNormal_def, isAdaptedMonicPhi_iff_isMonicPhi t₀ μ n
    hno_atom]

/-- Every multi-index `n : Fin r → ℕ` of any ordered Angelesco system `μ : Fin r → Measure Circle`
is `IsAdaptedPhiNormal t₀ μ n` unconditionally (requiring zero atom hypothesis at `Circle.exp t₀`).
-/
theorem isAdaptedPhiNormal_of_isOrderedAngelescoSystem {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ) (n : Fin r → ℕ) :
    IsAdaptedPhiNormal t₀ μ n := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  exact (isAdaptedPhiNormal_iff_det_adaptedMomentMatrix_ne_zero_all t₀ μ n).2
    (det_adaptedMomentMatrix_angelesco_ne_zero hμ n)

/-- Every Angelesco system `μ : Fin r → Measure Circle` on the unit circle (for any `r : ℕ`, with
arbitrary point masses) admits a branch cut angle `t₀ : ℝ` and a permutation
`σ : Equiv.Perm (Fin r)` such that every multi-index `n : Fin r → ℕ` satisfies
`IsAdaptedPhiNormal t₀ (μ ∘ σ) n`. -/
theorem exists_branch_perm_isAdaptedPhiNormal_of_isAngelescoSystem {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ) :
    ∃ (t₀ : ℝ) (σ : Equiv.Perm (Fin r)), ∀ n : Fin r → ℕ, IsAdaptedPhiNormal t₀ (μ ∘ σ) n := by
  obtain ⟨t₀, σ, hord⟩ := hμ.exists_perm_isOrderedAngelescoSystem
  exact ⟨t₀, σ, fun n ↦ isAdaptedPhiNormal_of_isOrderedAngelescoSystem hord n⟩

/-! ### Section 3: Intended-Domain Endpoint and Atom Witnesses -/

/-- Concrete `r = 2` Angelesco system whose two supporting closed arcs `Circle.exp '' [0, π]` and
`Circle.exp '' [π, 2π]` touch at both endpoints `e^{i 0}` and `e^{i π}` and satisfy
`IsAdaptedPhiNormal 0 μ n` for every `n : Fin 2 → ℕ`. -/
theorem exists_two_inter_angelescoSystem :
    ∃ (μ : Fin 2 → Measure Circle),
      IsOrderedAngelescoSystem 0 μ ∧ IsAngelescoSystem μ ∧
        (∀ n : Fin 2 → ℕ, (adaptedMomentMatrix 0 μ n).det ≠ 0) ∧
        (∀ n : Fin 2 → ℕ, IsAdaptedPhiNormal 0 μ n) := by
  let a : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 0 else π
  let b : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then π else 2 * π
  let μ : Fin 2 → Measure Circle := fun j ↦ circleArcMeasure (a j) (b j)
  let Γ : Fin 2 → Set Circle := fun j ↦ Circle.exp '' Set.Icc (a j) (b j)
  have hab_lt (j : Fin 2) : a j < b j := by
    fin_cases j <;> dsimp [a, b] <;> linarith [Real.pi_pos]
  have hord_arcs : IsOrderedCircleArcs 0 Γ := by
    refine ⟨a, b, fun j ↦ ?_, fun j k hjk ↦ ?_, fun _ ↦ rfl⟩
    · fin_cases j <;> dsimp [a, b] <;> constructor <;>
        first | linarith [Real.pi_pos] | constructor <;> linarith [Real.pi_pos]
    · fin_cases j <;> fin_cases k
      · exact (lt_irrefl _ hjk).elim
      · dsimp [a, b]; rfl
      · exfalso; exact absurd hjk (by decide)
      · exact (lt_irrefl _ hjk).elim
  have hord : IsOrderedAngelescoSystem 0 μ := by
    refine ⟨fun j ↦ isProbabilityMeasure_circleArcMeasure (hab_lt j), fun j ↦ ?_, Γ, hord_arcs,
      fun j ↦ ?_⟩
    · rw [support_circleArcMeasure_eq (hab_lt j)]
      exact circleExp_image_Icc_infinite_of_lt (hab_lt j)
    · rw [support_circleArcMeasure_eq (hab_lt j)]
  exact ⟨μ, hord, hord.isAngelescoSystem,
    fun n ↦ det_adaptedMomentMatrix_angelesco_ne_zero hord n,
    fun n ↦ isAdaptedPhiNormal_of_isOrderedAngelescoSystem hord n⟩

/-- Concrete `r = 2` ordered Angelesco system on `[0, 2π]` whose second measure
`μ 1 = (1/2) circleArcMeasure π (2π) + (1/2) δ_{Circle.exp 0}` carries a positive atom at the
branch point `Circle.exp 0` and satisfies `IsAdaptedPhiNormal 0 μ n` for every `n : Fin 2 → ℕ`. -/
theorem exists_atom_endpoint_angelescoSystem :
    ∃ (μ : Fin 2 → Measure Circle),
      IsOrderedAngelescoSystem 0 μ ∧ IsAngelescoSystem μ ∧
        μ 1 {Circle.exp 0} ≠ 0 ∧
        (∀ n : Fin 2 → ℕ, (adaptedMomentMatrix 0 μ n).det ≠ 0) ∧
        (∀ n : Fin 2 → ℕ, IsAdaptedPhiNormal 0 μ n) := by
  let w : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  have hw_pos : 0 < w := ENNReal.ofReal_pos.2 (by norm_num)
  let μ₀ : Measure Circle := circleArcMeasure 0 π
  let ν₁ : Measure Circle := circleArcMeasure π (2 * π)
  let μ₁ : Measure Circle := w • ν₁ + w • Measure.dirac (Circle.exp 0)
  let μ : Fin 2 → Measure Circle := fun j ↦ if (j : ℕ) = 0 then μ₀ else μ₁
  let a : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 0 else π
  let b : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then π else 2 * π
  let Γ : Fin 2 → Set Circle := fun j ↦ Circle.exp '' Set.Icc (a j) (b j)
  have h0_lt : (0 : ℝ) < π := Real.pi_pos
  have h1_lt : π < 2 * π := by linarith [Real.pi_pos]
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_circleArcMeasure h0_lt
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_circleArcMeasure h1_lt
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hinf₁ : μ₁.support.Infinite := by
    refine (support_circleArcMeasure_eq h1_lt ▸ circleExp_image_Icc_infinite_of_lt h1_lt).mono ?_
    intro z hz
    rw [Measure.mem_support_iff_forall] at hz ⊢
    intro U hU
    calc 0 < w * ν₁ U := ENNReal.mul_pos hw_pos.ne' (hz U hU).ne'
      _ ≤ w * ν₁ U + w * Measure.dirac (Circle.exp 0) U := le_self_add
      _ = μ₁ U := by simp [μ₁, smul_apply]
  have hΓ1 : Γ 1 = Circle.exp '' Set.Icc π (2 * π) := by simp [Γ, a, b]
  have hsupp₁ : μ₁.support ⊆ Γ 1 := by
    rw [hΓ1]
    refine Measure.support_subset_of_isClosed (TauCeti.isClosed_circleExp_image_Icc π (2 * π)) ?_
    rw [mem_ae_iff]
    let S : Set Circle := Circle.exp '' Set.Icc π (2 * π)
    have hν₁_compl : ν₁ Sᶜ = 0 := by
      have hsub : ν₁.support ⊆ S := by
        dsimp only [ν₁, S]; rw [support_circleArcMeasure_eq h1_lt]
      exact measure_mono_null (Set.compl_subset_compl.2 hsub)
        (mem_ae_iff.1 (Measure.support_mem_ae (μ := ν₁)))
    have hexp_mem : Circle.exp 0 ∈ S := by
      refine ⟨2 * π, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
      simp
    have hdirac_compl : Measure.dirac (Circle.exp 0) Sᶜ = 0 := by
      have hm_compl : MeasurableSet Sᶜ :=
        (TauCeti.isClosed_circleExp_image_Icc π (2 * π)).isOpen_compl.measurableSet
      rw [Measure.dirac_apply' _ hm_compl]
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hexp_mem) _
    change μ₁ Sᶜ = 0
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, hν₁_compl, hdirac_compl, mul_zero, add_zero]
  have hord_arcs : IsOrderedCircleArcs 0 Γ := by
    refine ⟨a, b, fun j ↦ ?_, fun j k hjk ↦ ?_, fun _ ↦ rfl⟩
    · fin_cases j <;> dsimp [a, b] <;> constructor <;>
        first | linarith [Real.pi_pos] | constructor <;> linarith [Real.pi_pos]
    · fin_cases j <;> fin_cases k
      · exact (lt_irrefl _ hjk).elim
      · dsimp [a, b]; rfl
      · exfalso; exact absurd hjk (by decide)
      · exact (lt_irrefl _ hjk).elim
  have hord : IsOrderedAngelescoSystem 0 μ := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, Γ, hord_arcs, fun j ↦ ?_⟩
    · fin_cases j
      · exact isProbabilityMeasure_circleArcMeasure h0_lt
      · exact hprob₁
    · fin_cases j
      · simp only [μ, ↓reduceIte, μ₀]
        rw [support_circleArcMeasure_eq h0_lt]
        exact circleExp_image_Icc_infinite_of_lt h0_lt
      · exact hinf₁
    · fin_cases j
      · simp only [μ, Γ, a, b, ↓reduceIte, μ₀]
        rw [support_circleArcMeasure_eq h0_lt]
      · exact hsupp₁
  have hatom : μ 1 {Circle.exp 0} ≠ 0 := by
    have hμ1 : μ 1 = μ₁ := by simp [μ]
    have hge : w ≤ μ 1 {Circle.exp 0} := by
      rw [hμ1]
      simp only [μ₁, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      exact le_add_self
    exact (lt_of_lt_of_le hw_pos hge).ne'
  exact ⟨μ, hord, hord.isAngelescoSystem, hatom,
    fun n ↦ det_adaptedMomentMatrix_angelesco_ne_zero hord n,
    fun n ↦ isAdaptedPhiNormal_of_isOrderedAngelescoSystem hord n⟩

end Papers.arxiv_2410_12094
