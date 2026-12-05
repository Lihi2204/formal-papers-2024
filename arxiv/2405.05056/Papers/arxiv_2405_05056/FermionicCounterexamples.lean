module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.FermionicInteraction
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Genuine-Carrier Boundary Counterexamples for the Fermionic Multi-Trace Model

This module establishes concrete genuine-carrier sharpness and discrepancy counterexamples for the
fermionic quartic `(0, 1)`-fuzzy matrix model in Section 3.1 of Khalkhali, Pagliaroli, and
Verhoeven, *Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under
standard Lean axioms.

## Main declarations

* `erratum_beta_zero_nonunique`: non-uniqueness of the equilibrium minimizer at `β = 0`.
* `erratum_fermionic_neg_g4_unbounded`: unboundedness from below when `g4 < 0`.
* `erratum_fermionic_nonpos_a`: failure of coercivity and translation invariance when `a ≤ 0`.
* `erratum_source_lit_half_ax_sq`: failure of the unshifted `(a / 2) * x^2` minorant on the
  diagonal for `fermionicInteractionSourceLit`.
* `erratum_fourier_pairing_exp_mk_sq`: inequality between the true `exp (-|m| * k)` Fourier
  kernel and the `exp (-m * k^2)` display in Section 3.1.

## Source correspondence

* Proposition `prop:our_model_satisfies_assumptions` and its proof
  (`main.tex`, lines 523–573), and Assumption
  `ass:interaction_requirements` (`main.tex`, lines 428–448).

## Formalization notes

* See `Papers/arxiv-2405.05056/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

section Counterexamples

private theorem probShift_one_ne (μ : ProbabilityMeasure ℝ) : probShift 1 μ ≠ μ := fun h_eq ↦ by
  have hstep : ∀ z : ℝ, (μ : Measure ℝ) (Set.Iic (z + 1)) = (μ : Measure ℝ) (Set.Iic z) :=
    fun z ↦ by
      have hm := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Set.Iic z)) h_eq
      rw [probShift_toMeasure, Measure.map_apply (measurable_sub_const 1) measurableSet_Iic,
        show (fun x : ℝ ↦ x - 1) ⁻¹' Set.Iic z = Set.Iic (z + 1) by
          ext x; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;> linarith]
        at hm
      exact hm
  have hind : ∀ (n : ℕ) (z : ℝ),
      (μ : Measure ℝ) (Set.Iic (z + (n : ℝ))) = (μ : Measure ℝ) (Set.Iic z) := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [Nat.cast_succ, ← add_assoc, hstep (z + (n : ℝ)), ih z]
  have ht_up := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := (μ : Measure ℝ)) (fun _ _ hn _ hx ↦ le_trans hx (Nat.cast_le.mpr hn) :
      Monotone fun n : ℕ ↦ Set.Iic (n : ℝ))
  rw [show (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact ⟨⌈x⌉₊, Nat.le_ceil x⟩, measure_univ] at ht_up
  have h1 : (1 : ℝ≥0∞) = (μ : Measure ℝ) (Set.Iic 0) := tendsto_nhds_unique
    (ht_up.congr fun n ↦ by simpa using hind n 0) tendsto_const_nhds
  have ht_dn := MeasureTheory.tendsto_measure_iInter_atTop
    (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
    (fun _ _ hn _ hx ↦ le_trans hx (neg_le_neg (Nat.cast_le.mpr hn)) :
      Antitone fun n : ℕ ↦ Set.Iic (-(n : ℝ))) ⟨0, measure_ne_top (μ : Measure ℝ) _⟩
  rw [show (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ by
    ext x; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    exact ⟨⌈-x⌉₊ + 1, by push_cast; linarith [Nat.le_ceil (-x)]⟩, measure_empty] at ht_dn
  have h0 : (0 : ℝ≥0∞) = (μ : Measure ℝ) (Set.Iic 0) := tendsto_nhds_unique
    (ht_dn.congr fun n ↦ by have := hind n (-(n : ℝ)); simpa using this.symm) tendsto_const_nhds
  exact one_ne_zero (h1.trans h0.symm)

private theorem unitInterval_diag_null_and_log :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1))) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hm : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply_symm hd]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hd).aemeasurable).mpr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} by ext x; simp,
      Measure.restrict_apply (measurableSet_singleton y)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  have hlog : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    have hcont_log : Continuous fun x : ℝ ↦ Real.log (1 + x ^ 2) :=
      (continuous_const.add (continuous_pow 2)).log
        fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hlog1 : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      hcont_log.continuousOn.integrableOn_compact isCompact_Icc
    have hlog_self : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      have hmeas_diff : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
        Real.measurable_log.comp
          (continuous_abs.measurable.comp (continuous_fst.sub continuous_snd).measurable)
      rw [integrable_prod_iff hmeas_diff.stronglyMeasurable.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
      · change IntegrableOn (fun y : ℝ ↦ Real.log |x - y|) (Set.Icc (0 : ℝ) 1) volume
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        have h2 := (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x)).comp_sub_left x
        simp only [sub_sub_cancel, sub_self] at h2
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
          (by simpa only [Real.log_abs] using h2.symm)
      · let B : ℝ := ∫ t : ℝ in Set.Ioc (-1 : ℝ) 1, |Real.log t|
        have hint_log1 : IntegrableOn (fun t : ℝ ↦ |Real.log t|) (Set.Ioc (-1 : ℝ) 1) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
            intervalIntegral.intervalIntegrable_log').norm.congr
            (ae_of_all _ fun t ↦ Real.norm_eq_abs (Real.log t))
        refine Integrable.of_bound
          hmeas_diff.norm.stronglyMeasurable.aestronglyMeasurable.integral_prod_right' B ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_iv : ∫ y : ℝ, ‖Real.log |x - y|‖ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
            ∫ y in (0 : ℝ)..1, |Real.log (x - y)| := by
          rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
            rw [Real.norm_eq_abs, Real.log_abs]]
          exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
        rw [heq_iv, intervalIntegral.integral_comp_sub_left (f := fun t ↦ |Real.log t|) x,
          sub_zero, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set hint_log1 (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩)
    exact _root_.MeasureTheory.integrable_log_abs_sub_prod hlog1 hlog1 hdiag hdiag hlog_self
      hlog_self
  exact ⟨hprob, hdiag, hlog⟩

/-- At `β = 0`, the continuous, symmetric, coercive, convex interaction
`U(x, y) = max 0 (|x| - 1) ^ 2 + max 0 (|y| - 1) ^ 2` satisfies all remaining clauses of
`MultiTraceInteractionAssumptions` (with `candidateSet = Set.univ`), yet the uniform probability
measures on `[0, 1]` and `[-1, 0]` are distinct global minimizers of `multiTraceEnergy 0 2 U`. -/
theorem erratum_beta_zero_nonunique :
    let u : ℝ → ℝ := fun t ↦ max 0 (|t| - 1) ^ 2
    let U : (Fin 2 → ℝ) → ℝ := fun x ↦ u (x 0) + u (x 1)
    Continuous U ∧
      (∀ σ : Equiv.Perm (Fin 2), ∀ x : Fin 2 → ℝ, U (x ∘ σ) = U x) ∧
      Continuous u ∧
      (∀ (i : Fin 2) (x : Fin 2 → ℝ), u (x i) ≤ U x) ∧
      Tendsto (fun t : ℝ ↦ u t - (max (0 : ℝ) 2 / 2) * Real.log (1 + t ^ 2))
        (cocompact ℝ) atTop ∧
      (∀ μ ν : ProbabilityMeasure ℝ,
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          Integrable U (Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))) →
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
          (fun s ↦ ∫ x : Fin 2 → ℝ, U x
            ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)))) ∧
      ∃ μ₁ μ₂ : ProbabilityMeasure ℝ, μ₁ ≠ μ₂ ∧
        (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy 0 2 U μ₁ ≤ multiTraceEnergy 0 2 U ν) ∧
        (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy 0 2 U μ₂ ≤ multiTraceEnergy 0 2 U ν) := by
  intro u U
  have hu_cont : Continuous u := (continuous_const.max (continuous_abs.sub continuous_const)).pow 2
  have hU_cont : Continuous U :=
    (hu_cont.comp (continuous_apply 0)).add (hu_cont.comp (continuous_apply 1))
  have hperm : ∀ σ : Equiv.Perm (Fin 2), ∀ x : Fin 2 → ℝ, U (x ∘ σ) = U x := fun σ x ↦ by
    dsimp [U]
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · simp [h0, h1]
    · simp [h0, h1, add_comm]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hUu : ∀ (i : Fin 2) (x : Fin 2 → ℝ), u (x i) ≤ U x := fun i x ↦ by
    fin_cases i <;> [exact le_add_of_nonneg_right (by dsimp [u]; positivity);
      exact le_add_of_nonneg_left (by dsimp [u]; positivity)]
  have htend : Tendsto (fun t : ℝ ↦ u t - (max (0 : ℝ) 2 / 2) * Real.log (1 + t ^ 2))
      (cocompact ℝ) atTop := by
    have hlog := tendsto_quad_sub_log_cocompact (by norm_num : (0 : ℝ) < 1 / 2) 2 (-4)
    refine tendsto_atTop_mono (fun t ↦ ?_) hlog
    have h1 : (1 / 4 : ℝ) * t ^ 2 - 4 ≤ u t := by
      dsimp [u]; rcases le_total (|t| - 1) 0 with h | h
      · rw [max_eq_left h]
        nlinarith [sq_abs t, sq_nonneg (|t| - 4), abs_nonneg t]
      · rw [max_eq_right h]
        nlinarith [sq_abs t, sq_nonneg (|t| - 2), abs_nonneg t]
    have h2 : (max (0 : ℝ) 2 / 2) * Real.log (1 + t ^ 2) = Real.log (1 + t ^ 2) := by norm_num
    have h3 : ((1 / 2 : ℝ) / 2) * t ^ 2 + (-4) - (max (2 : ℝ) 2 / 2) * Real.log (1 + t ^ 2) =
        (1 / 4 : ℝ) * t ^ 2 - 4 - Real.log (1 + t ^ 2) := by rw [max_self]; ring
    linarith
  have hconv : ∀ μ ν : ProbabilityMeasure ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Integrable U (Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun s ↦ ∫ x : Fin 2 → ℝ, U x
          ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))) := fun μ ν hU_mix ↦ by
    have hu_of_U : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable U (Measure.pi fun _ : Fin 2 ↦ ρ) → Integrable u ρ := fun ρ _ hUρ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) 0
      rw [← hmp.map_eq]
      exact (integrable_map_measure hu_cont.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
        (hUρ.mono' (hu_cont.comp (continuous_apply 0)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by dsimp [u]; positivity)]; exact hUu 0 x))
    have h0 := hU_mix 0 ⟨le_rfl, zero_le_one⟩; rw [probMix_zero] at h0
    have h1 := hU_mix 1 ⟨zero_le_one, le_rfl⟩; rw [probMix_one] at h1
    have hu_μ := hu_of_U (μ : Measure ℝ) h0
    have hu_ν := hu_of_U (ν : Measure ℝ) h1
    have hpair : ∀ (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
        Integrable u ρ₁ → Integrable u ρ₂ →
        Integrable (fun p : ℝ × ℝ ↦ U ![p.1, p.2]) (ρ₁.prod ρ₂) ∧
          ∫ p : ℝ × ℝ, U ![p.1, p.2] ∂(ρ₁.prod ρ₂) = (∫ t, u t ∂ρ₁) + (∫ t, u t ∂ρ₂) :=
      fun ρ₁ ρ₂ _ _ h1 h2 ↦ by
        have hf := h1.comp_fst ρ₂; have hs := h2.comp_snd ρ₁
        rw [show (fun p : ℝ × ℝ ↦ U ![p.1, p.2]) = fun p : ℝ × ℝ ↦ u p.1 + u p.2 by
          ext p; simp [U]]
        refine ⟨hf.add hs, ?_⟩
        rw [integral_add hf hs, integral_prod _ hf, integral_prod _ hs]
        simp [integral_const, probReal_univ]
    have hmp_s : ∀ s : ℝ, MeasurePreserving (fun x : Fin 2 → ℝ ↦ (x 0, x 1))
        (Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))
        ((probMix μ ν s : Measure ℝ).prod (probMix μ ν s : Measure ℝ)) :=
      fun s ↦
        _root_.TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))
          (by decide : (0 : Fin 2) ≠ 1)
    have heval : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)) =
          2 * ((1 - s) * (∫ t, u t ∂(μ : Measure ℝ)) + s * (∫ t, u t ∂(ν : Measure ℝ))) :=
      fun s hs ↦ by
        have hus : Integrable u (probMix μ ν s : Measure ℝ) := hu_of_U _ (hU_mix s hs)
        have hUp := hpair (probMix μ ν s : Measure ℝ) (probMix μ ν s : Measure ℝ) hus hus
        let Up' : ℝ × ℝ → ℝ := fun p ↦ U ![p.1, p.2]
        have hUeq : U = Up' ∘ (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) := by
          ext x; dsimp [Up']; congr 1; ext i; fin_cases i <;> rfl
        have hasm : AEStronglyMeasurable Up'
            ((Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)).map
              (fun x : Fin 2 → ℝ ↦ (x 0, x 1))) := by
          rw [(hmp_s s).map_eq]; exact hUp.1.aestronglyMeasurable
        calc ∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ))
            = ∫ x : Fin 2 → ℝ, Up' (x 0, x 1)
                ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)) := by
              rw [hUeq]; rfl
          _ = ∫ p : ℝ × ℝ, Up' p
                ∂((probMix μ ν s : Measure ℝ).prod (probMix μ ν s : Measure ℝ)) := by
              rw [← (hmp_s s).map_eq, integral_map (hmp_s s).measurable.aemeasurable hasm]
          _ = 2 * ∫ t, u t ∂(probMix μ ν s : Measure ℝ) := by rw [hUp.2]; ring
          _ = 2 * ((1 - s) * (∫ t, u t ∂(μ : Measure ℝ)) + s * (∫ t, u t ∂(ν : Measure ℝ))) := by
              rw [integral_probMix_of_mem μ ν hs hu_μ hu_ν]
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    have hcomb := (convex_Icc 0 1) ht₁ ht₂ hw₁ hw₂ hw
    simp only [smul_eq_mul] at hcomb ⊢
    rw [heval t₁ ht₁, heval t₂ ht₂, heval (w₁ * t₁ + w₂ * t₂) hcomb]
    have hw_eq : w₂ = 1 - w₁ := by linarith
    rw [hw_eq]; exact le_of_eq (by ring)
  have hge0 : ∀ ν : ProbabilityMeasure ℝ, ((0 : ℝ) : EReal) ≤ multiTraceEnergy 0 2 U ν :=
    fun ν ↦ le_multiTraceEnergy hU_cont.measurable ν fun x ↦ by
      by_cases hx : x ∈ diagonalPairSet 2
      · rw [energyIntegrand_of_mem_diagonal (by norm_num) U hx]; exact le_top
      · rw [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff,
          permAvg_apply]
        dsimp [U, u]; simp only [uVdm_apply, zero_div, zero_mul, Finset.sum_const_zero,
          mul_zero, sub_zero]; positivity
  rcases unitInterval_diag_null_and_log with ⟨hprob, hdiag1_pair, _⟩
  let μm : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ₁ : ProbabilityMeasure ℝ := ⟨μm, hprob⟩
  let μ₂ : ProbabilityMeasure ℝ := probShift 1 μ₁
  have hdiag1 : Measure.pi (fun _ : Fin 2 ↦ (μ₁ : Measure ℝ)) (diagonalPairSet 2) = 0 :=
    (pi_diagonalPairSet_eq_zero_iff (by norm_num) μm).mpr hdiag1_pair
  have hdiag2 : Measure.pi (fun _ : Fin 2 ↦ (μ₂ : Measure ℝ)) (diagonalPairSet 2) = 0 := by
    have hmap : Measure.pi (fun _ : Fin 2 ↦ (μ₂ : Measure ℝ)) =
        (Measure.pi fun _ : Fin 2 ↦ (μ₁ : Measure ℝ)).map
          (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i - 1) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),
        show (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i - 1) ⁻¹' Set.pi Set.univ s =
          Set.pi Set.univ fun i : Fin 2 ↦ (fun r : ℝ ↦ r - 1) ⁻¹' s i by ext x; simp,
        Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp [μ₂]; rw [probShift_toMeasure, Measure.map_apply (measurable_sub_const 1) (hs i)]
    rw [hmap, Measure.map_apply (by fun_prop) (measurableSet_diagonalPairSet 2),
      show (fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x i - 1) ⁻¹' diagonalPairSet 2 =
        diagonalPairSet 2 by
        ext x; simp only [Set.mem_preimage, mem_diagonalPairSet_iff]
        exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, by linarith⟩,
          fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, by rw [h]⟩⟩]
    exact hdiag1
  have hzero_on_Icc : ∀ (ρ : ProbabilityMeasure ℝ),
      Measure.pi (fun _ : Fin 2 ↦ (ρ : Measure ℝ)) (diagonalPairSet 2) = 0 →
      (ρ : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
      multiTraceEnergy 0 2 U ρ = ((0 : ℝ) : EReal) := fun ρ hdiag hsupp ↦ by
    let ρ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ (ρ : Measure ℝ)
    have hKcompl : ρ2 (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i : Fin 2 ↦
        ((measurePreserving_eval (fun _ : Fin 2 ↦ (ρ : Measure ℝ)) i).measure_preimage
          measurableSet_Icc.compl.nullMeasurableSet).trans hsupp)
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      rcases hx with ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hae_zero : (fun x : Fin 2 → ℝ ↦ U x - permAvg 2 2 (uVdm 0) x) =ᵐ[ρ2] fun _ ↦ 0 := by
      filter_upwards [ae_iff.mpr hKcompl] with x hx
      rw [permAvg_apply]; dsimp [U, u]
      rw [max_eq_left (by linarith [abs_le.mpr (hx 0 trivial)]),
        max_eq_left (by linarith [abs_le.mpr (hx 1 trivial)])]
      simp [uVdm_apply]
    rw [multiTraceEnergy_eq_integral_sub ρ (Or.inr hdiag)
      ((integrable_const (0 : ℝ)).congr hae_zero.symm), integral_congr_ae hae_zero, integral_zero]
  have hsupp1 : (μ₁ : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    change μm (Set.Icc (-1 : ℝ) 1)ᶜ = 0; dsimp [μm]
    rw [Measure.restrict_apply' measurableSet_Icc,
      show (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Icc 0 1 = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, h0, h1⟩; exact h ⟨by linarith, h1⟩,
      measure_empty]
  have hsupp2 : (μ₂ : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [probShift_toMeasure, Measure.map_apply (measurable_sub_const 1) measurableSet_Icc.compl]
    change μm (((fun x : ℝ ↦ x - 1) ⁻¹' Set.Icc (-1 : ℝ) 1)ᶜ) = 0; dsimp [μm]
    rw [Measure.restrict_apply' measurableSet_Icc,
      show ((fun x : ℝ ↦ x - 1) ⁻¹' Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Icc 0 1 = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, h0, h1⟩; exact h ⟨by linarith, by linarith⟩,
      measure_empty]
  exact ⟨hU_cont, hperm, hu_cont, hUu, htend, hconv, μ₁, μ₂, (probShift_one_ne μ₁).symm,
    fun ν ↦ hzero_on_Icc μ₁ hdiag1 hsupp1 ▸ hge0 ν,
    fun ν ↦ hzero_on_Icc μ₂ hdiag2 hsupp2 ▸ hge0 ν⟩

/-- For negative quartic coupling `g4 = -1 < 0` (`g2 = 0, β2 = 2, m = 1, a = 1, β = 2`),
`y ↦ U(x, y)` tends to `-∞` for every `x : ℝ`, and `minEnergy 2 2 U = ⊥`. -/
theorem erratum_fermionic_neg_g4_unbounded :
    let U := fermionicInteraction (-1) 0 2 1 1
    (∀ x : ℝ, Tendsto (fun y : ℝ ↦ U ![x, y]) atTop atBot) ∧
      minEnergy 2 2 U = ⊥ := by
  intro U
  refine ⟨fun x ↦ Filter.tendsto_atBot.mpr fun B ↦ ?_, ?_⟩
  · let C : ℝ := (5 / 4 : ℝ) * x ^ 2 + 1 / 4
    refine Filter.eventually_atTop.mpr ⟨x + max 1 (|C - B| + 1), fun y hy ↦ ?_⟩
    let r : ℝ := y - x
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [le_max_left 1 (|C - B| + 1)]
    have hrB : |C - B| ≤ r := by dsimp [r]; linarith [le_max_right 1 (|C - B| + 1)]
    have hU : U ![x, y] ≤ -r ^ 4 + C := by
      dsimp [U, C]
      simp only [fermionicInteraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
      rw [show (x - y) ^ 2 = r ^ 2 by dsimp [r]; ring,
        show 1 * x * y = x ^ 2 + x * r by dsimp [r]; ring]
      nlinarith [Real.log_nonneg (by linarith [sq_nonneg r] : 1 ≤ 1 + r ^ 2),
        sq_nonneg (r - x / 2), sq_nonneg (r ^ 2 - 1 / 2), sq_nonneg r]
    nlinarith [sq_nonneg r, sq_nonneg (r - 1), le_abs_self (C - B)]
  · suffices h_all : ∀ M : ℝ, minEnergy 2 2 U ≤ (M : EReal) by
      induction h_eq : minEnergy 2 2 U using EReal.rec with
      | bot => rfl
      | top => exact absurd (h_eq ▸ h_all 0) (by simp)
      | coe r => have := h_eq ▸ h_all (r - 1); rw [EReal.coe_le_coe_iff] at this; linarith
    intro M
    rcases unitInterval_diag_null_and_log with ⟨hprob₀, hdiag₀, hlogabs₀⟩
    let μ₀m : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let C_log : ℝ := ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ₀m.prod μ₀m)
    let R : ℝ := max 256 (256 * (|M| + |C_log| + 1))
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    let μRm : Measure ℝ := μ₀m.map (fun t : ℝ ↦ R * t)
    let μR : ProbabilityMeasure ℝ :=
      ⟨μRm, (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob₀⟩
    refine (minEnergy_le 2 2 U μR).trans ?_
    let scale2 : ℝ × ℝ → ℝ × ℝ := Prod.map (fun t : ℝ ↦ R * t) (fun t : ℝ ↦ R * t)
    have hsc_cont : Continuous scale2 := by dsimp [scale2]; fun_prop
    have hprod_R : μRm.prod μRm = (μ₀m.prod μ₀m).map scale2 :=
      Measure.map_prod_map μ₀m μ₀m (by fun_prop) (by fun_prop)
    have hdiagR_pair : ((μR : Measure ℝ).prod (μR : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      change (μRm.prod μRm) _ = 0
      rw [hprod_R, Measure.map_apply hsc_cont.measurable
        (measurableSet_eq_fun measurable_fst measurable_snd),
        show scale2 ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {p : ℝ × ℝ | p.1 = p.2} by
          ext p; simp [scale2, mul_eq_mul_left_iff, hR_pos.ne']]
      exact hdiag₀
    have hdiagR_pi : Measure.pi (fun _ : Fin 2 ↦ (μR : Measure ℝ)) (diagonalPairSet 2) = 0 :=
      (pi_diagonalPairSet_eq_zero_iff (by norm_num) (μR : Measure ℝ)).mpr hdiagR_pair
    have hmeas_la : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
      Real.measurable_log.comp (by fun_prop)
    have hla_congr : (fun p : ℝ × ℝ ↦ Real.log |(scale2 p).1 - (scale2 p).2|) =ᵐ[μ₀m.prod μ₀m]
        fun p : ℝ × ℝ ↦ Real.log R + Real.log |p.1 - p.2| := by
      have hae_ne₀ : ∀ᵐ p : ℝ × ℝ ∂(μ₀m.prod μ₀m), p.1 ≠ p.2 := by
        rw [ae_iff, show {p : ℝ × ℝ | ¬p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext p; simp]
        exact hdiag₀
      filter_upwards [hae_ne₀] with p hp
      dsimp [scale2]
      rw [← mul_sub, abs_mul, abs_of_pos hR_pos,
        Real.log_mul hR_pos.ne' (abs_pos.mpr (sub_ne_zero.mpr hp)).ne']
    have hla_R : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
        ((μR : Measure ℝ).prod (μR : Measure ℝ)) := by
      change Integrable _ (μRm.prod μRm); rw [hprod_R]
      exact (integrable_map_measure hmeas_la.stronglyMeasurable.aestronglyMeasurable
        hsc_cont.measurable.aemeasurable).mpr
        (((integrable_const (Real.log R)).add hlogabs₀).congr hla_congr.symm)
    have hla_R_eq : ∫ p : ℝ × ℝ, Real.log |p.1 - p.2|
        ∂((μR : Measure ℝ).prod (μR : Measure ℝ)) = Real.log R + C_log := by
      change ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μRm.prod μRm) = _
      rw [hprod_R, integral_map hsc_cont.measurable.aemeasurable
        hmeas_la.stronglyMeasurable.aestronglyMeasurable]
      exact (integral_congr_ae hla_congr).trans (by
        rw [integral_add (integrable_const _) hlogabs₀, integral_const, probReal_univ, one_smul])
    let Up : ℝ × ℝ → ℝ := fun p ↦ U ![p.1, p.2]
    have hUp_cont : Continuous Up := (continuous_fermionicInteraction (-1) 0 2 one_ne_zero 1).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    have hprod_eq : μ₀m.prod μ₀m =
        (volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      Measure.prod_restrict _ _
    have hUp_sc_int : Integrable (Up ∘ scale2) (μ₀m.prod μ₀m) := by
      rw [hprod_eq]
      exact (hUp_cont.comp hsc_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hUp_R : Integrable Up (μRm.prod μRm) := by
      rw [hprod_R]
      exact (integrable_map_measure hUp_cont.aestronglyMeasurable
        hsc_cont.measurable.aemeasurable).mpr hUp_sc_int
    have hmp_R := _root_.TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ (μR : Measure ℝ))
      (by decide : (0 : Fin 2) ≠ 1)
    have hU_fun : U = Up ∘ (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) := by
      ext x; dsimp [Up]; congr 1; ext i; fin_cases i <;> rfl
    have hU_R : Integrable U (Measure.pi fun _ : Fin 2 ↦ (μR : Measure ℝ)) := by
      rw [hU_fun]; exact hmp_R.integrable_comp_of_integrable hUp_R
    rw [multiTraceEnergy_eq_integral μR (Or.inr hdiagR_pi) hU_R
      (integrable_permAvg_uVdm_of_log_abs 2 (k := 2) (by norm_num) (μR : Measure ℝ) hdiagR_pair
        hla_R),
      integral_permAvg_uVdm 2 (k := 2) (by norm_num) (μR : Measure ℝ) hdiagR_pair hla_R,
      hla_R_eq, EReal.coe_le_coe_iff]
    have hU_int_eq : ∫ x, U x ∂(Measure.pi fun _ : Fin 2 ↦ (μR : Measure ℝ)) =
        ∫ p, (Up ∘ scale2) p ∂(μ₀m.prod μ₀m) := by
      have hasm : AEStronglyMeasurable Up
          ((Measure.pi fun _ : Fin 2 ↦ (μR : Measure ℝ)).map
            (fun x : Fin 2 → ℝ ↦ (x 0, x 1))) := by
        rw [hmp_R.map_eq]; exact hUp_R.aestronglyMeasurable
      calc ∫ x, U x ∂(Measure.pi fun _ : Fin 2 ↦ (μR : Measure ℝ))
          = ∫ x, Up (x 0, x 1) ∂(Measure.pi fun _ : Fin 2 ↦ (μR : Measure ℝ)) := by
            rw [hU_fun]; rfl
        _ = ∫ p, Up p ∂((μR : Measure ℝ).prod (μR : Measure ℝ)) := by
            rw [← hmp_R.map_eq, integral_map hmp_R.measurable.aemeasurable hasm]
        _ = ∫ p, (Up ∘ scale2) p ∂(μ₀m.prod μ₀m) := by
            change ∫ p, Up p ∂(μRm.prod μRm) = _
            rw [hprod_R,
              integral_map hsc_cont.measurable.aemeasurable hUp_cont.aestronglyMeasurable]
            rfl
    rw [hU_int_eq]
    have hdiff4_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4) (μ₀m.prod μ₀m) := by
      rw [hprod_eq]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4).continuousOn
        |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hdiff4_ge : (1 / 256 : ℝ) ≤ ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(μ₀m.prod μ₀m) := by
      let E : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (3 / 4 : ℝ) 1
      have hE_vol : (μ₀m.prod μ₀m).real E = 1 / 16 := by
        rw [measureReal_def, Measure.prod_prod]; dsimp [μ₀m]
        rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc le_rfl (by norm_num)),
          Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc (by norm_num) le_rfl),
          Real.volume_Icc, Real.volume_Icc]; norm_num
      calc (1 / 256 : ℝ) = ∫ _ in E, (1 / 16 : ℝ) ∂(μ₀m.prod μ₀m) := by
            rw [setIntegral_const, smul_eq_mul, hE_vol]; norm_num
        _ ≤ ∫ p in E, (p.1 - p.2) ^ 4 ∂(μ₀m.prod μ₀m) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hdiff4_int.integrableOn
              (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
                rw [show (p.1 - p.2) ^ 4 = (p.2 - p.1) ^ 4 by ring,
                  show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 by norm_num]
                exact pow_le_pow_left₀ (by norm_num) (by linarith [hp.1.2, hp.2.1]) 4
        _ ≤ ∫ p, (p.1 - p.2) ^ 4 ∂(μ₀m.prod μ₀m) :=
            setIntegral_le_integral hdiff4_int (Eventually.of_forall fun _ ↦ by positivity)
    have hae_box : ∀ᵐ p : ℝ × ℝ ∂(μ₀m.prod μ₀m),
        p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [hprod_eq]; exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hUp_dom : ∫ p, (Up ∘ scale2) p ∂(μ₀m.prod μ₀m) ≤
        -2 * R ^ 4 * (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(μ₀m.prod μ₀m)) + R ^ 2 := by
      have hdom_int : Integrable (fun p : ℝ × ℝ ↦ -2 * R ^ 4 * (p.1 - p.2) ^ 4 + R ^ 2)
          (μ₀m.prod μ₀m) := (hdiff4_int.const_mul (-2 * R ^ 4)).add (integrable_const _)
      refine (integral_mono_ae hUp_sc_int hdom_int (hae_box.mono fun p hp ↦ ?_)).trans_eq ?_
      · dsimp [Up, U, scale2]
        simp only [fermionicInteraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
        have hxy : (R * p.1) * (R * p.2) ≤ R ^ 2 := by
          have hp12 : p.1 * p.2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
          nlinarith [sq_nonneg R]
        nlinarith [Real.log_nonneg (by linarith [sq_nonneg (R * p.1 - R * p.2)] :
            1 ≤ 1 + (R * p.1 - R * p.2) ^ 2),
          show (R * p.1 - R * p.2) ^ 4 = R ^ 4 * (p.1 - p.2) ^ 4 by ring,
          sq_nonneg (R * p.1 - R * p.2)]
      · rw [integral_add (hdiff4_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    have hR_ge : 256 ≤ R := le_max_left _ _
    have hR_bound : 256 * (|M| + |C_log| + 1) ≤ R := le_max_right _ _
    have hR4_ge : (1 / 256 : ℝ) * R ≤ (1 / 128 : ℝ) * R ^ 4 - R ^ 2 := by
      nlinarith [sq_nonneg R, sq_nonneg (R - 256)]
    have hmul_int : (1 / 128 : ℝ) * R ^ 4 ≤
        2 * R ^ 4 * ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(μ₀m.prod μ₀m) := by
      nlinarith [pow_pos hR_pos 4]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R), neg_le_abs M, neg_le_abs C_log]

/-- For nonpositive fiber parameter `a ≤ 0` (`g4 = 1, g2 = 1, β2 = 2, m = 1`), no minorant `u`
satisfies the logarithmic growth condition, and at `a = 0` every probability measure has distinct
translates with identical energy. -/
theorem erratum_fermionic_nonpos_a :
    (∀ {a β : ℝ}, a ≤ 0 → IsEmpty (MultiTraceInteractionAssumptions β 2
      (fermionicInteraction 1 1 2 1 a))) ∧
    (∀ (β t : ℝ) (μ : ProbabilityMeasure ℝ),
      multiTraceEnergy β 2 (fermionicInteraction 1 1 2 1 0) (probShift t μ) =
        multiTraceEnergy β 2 (fermionicInteraction 1 1 2 1 0) μ) ∧
    (∀ μ : ProbabilityMeasure ℝ, probShift 1 μ ≠ μ) := by
  refine ⟨fun {a β} ha ↦ ⟨fun h ↦ ?_⟩, fun β t μ ↦ ?_, probShift_one_ne⟩
  · have hub : ∀ t : ℝ, h.u t - (max β 2 / 2) * Real.log (1 + t ^ 2) ≤ 4 := fun t ↦ by
      have h0 := h.U_ge_u 0 ![t, t]
      simp only [fermionicInteraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, Real.log_one, mul_zero,
        sub_zero] at h0
      have hK : 0 ≤ (max β 2 / 2) * Real.log (1 + t ^ 2) :=
        mul_nonneg (div_nonneg (le_trans (by norm_num) (le_max_right β 2)) (by norm_num))
          (Real.log_nonneg (by linarith [sq_nonneg t]))
      nlinarith [sq_nonneg t]
    have ht := h.tendsto_u_sub_log
    rw [cocompact_eq_atBot_atTop, tendsto_sup] at ht
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (ht.2.eventually (Filter.eventually_ge_atTop 5))
    linarith [hR R le_rfl, hub R]
  · let U₀ := fermionicInteraction 1 1 2 1 0
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ x i - t
    have hT_meas : Measurable T := by fun_prop
    have hE_eq : ∀ x : Fin 2 → ℝ, energyIntegrand β 2 U₀ (T x) = energyIntegrand β 2 U₀ x :=
      fun x ↦ by
        by_cases hx : x ∈ diagonalPairSet 2
        · have hTx : T x ∈ diagonalPairSet 2 := by
            rcases mem_diagonalPairSet_iff.mp hx with ⟨i, j, hij, h⟩
            exact mem_diagonalPairSet_iff.mpr ⟨i, j, hij, by simp [T, h]⟩
          rw [energyIntegrand_of_mem_diagonal (by norm_num) U₀ hTx,
            energyIntegrand_of_mem_diagonal (by norm_num) U₀ hx]
        · have hTx : T x ∉ diagonalPairSet 2 := fun h ↦ hx (by
            rcases mem_diagonalPairSet_iff.mp h with ⟨i, j, hij, he⟩
            exact mem_diagonalPairSet_iff.mpr ⟨i, j, hij, by dsimp [T] at he; linarith⟩)
          rw [energyIntegrand_of_not_mem_diagonal U₀ hTx,
            energyIntegrand_of_not_mem_diagonal U₀ hx, permAvg_apply, permAvg_apply]
          have hs : (∑ ι : Fin 2 ↪ Fin 2, uVdm β ((T x) ∘ ι)) =
              ∑ ι : Fin 2 ↪ Fin 2, uVdm β (x ∘ ι) :=
            Finset.sum_congr rfl fun ι _ ↦ by
              simp [uVdm_apply, T, sub_sub_sub_cancel_right]
          rw [hs]
          simp [U₀, fermionicInteraction_apply, T, sub_sub_sub_cancel_right]
    have hmE : Measurable (energyIntegrand β 2 U₀) :=
      measurable_energyIntegrand (measurable_fermionicInteraction 1 1 2 1 0)
    have hmap : Measure.pi (fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) =
        (Measure.pi fun _ : Fin 2 ↦ (μ : Measure ℝ)).map T := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hT_meas (MeasurableSet.univ_pi hs),
        show T ⁻¹' Set.pi Set.univ s =
          Set.pi Set.univ fun i : Fin 2 ↦ (fun r : ℝ ↦ r - t) ⁻¹' s i by ext x; simp [T],
        Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [probShift_toMeasure, Measure.map_apply (measurable_sub_const t) (hs i)]
    simp only [multiTraceEnergy_apply]
    change ((∫⁻ x, (energyIntegrand β 2 U₀ x).toENNReal
          ∂(Measure.pi fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-energyIntegrand β 2 U₀ x).toENNReal
          ∂(Measure.pi fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) : ℝ≥0∞) : EReal) = _
    rw [hmap,
      lintegral_map (f := fun x ↦ (energyIntegrand β 2 U₀ x).toENNReal)
        hmE.ereal_toENNReal hT_meas,
      lintegral_map (f := fun x ↦ (-energyIntegrand β 2 U₀ x).toENNReal)
        hmE.neg.ereal_toENNReal hT_meas]
    simp_rw [hE_eq]; rfl

/-- For `fermionicInteractionSourceLit 1 (-2) 0 1 1`, the literal unshifted bound
`U(x, y) ≥ (1 / 2) * a * x ^ 2` fails along `y = x` for every `x : ℝ`. -/
theorem erratum_source_lit_half_ax_sq (x : ℝ) :
    fermionicInteractionSourceLit 1 (-2) 0 1 1 ![x, x] < (1 / 2) * 1 * x ^ 2 := by
  simp only [fermionicInteractionSourceLit_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self]
  norm_num; linarith

/-- At `μ = Measure.dirac 0`, `ν = Measure.dirac 1`, `m = 1`, and `β2 = 2`, the true Fourier
pairing equals `Real.log 2`, whereas the literal `exp (-m * k ^ 2)` variant is at most `1 / 2 <
Real.log 2`, so the two expressions are strictly unequal. -/
theorem erratum_fourier_pairing_exp_mk_sq :
    let μ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := Measure.dirac 1
    IntegrableOn (fun k : ℝ ↦ (Real.exp (-1 * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2)
        (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn
        (fun k : ℝ ↦ (Real.exp (-1 * k ^ 2) / k) * ‖charFun ν k - charFun μ k‖ ^ 2)
        (Set.Ioi (0 : ℝ)) ∧
      (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(ν.prod ν)) +
          (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod μ)) -
          2 * (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod ν)) = Real.log 2 ∧
      ((2 : ℝ) / 2) * ∫ k in Set.Ioi (0 : ℝ),
          (Real.exp (-1 * k ^ 2) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 ≤ 1 / 2 ∧
      (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(ν.prod ν)) +
          (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod μ)) -
          2 * (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod ν)) ≠
        ((2 : ℝ) / 2) * ∫ k in Set.Ioi (0 : ℝ),
          (Real.exp (-1 * k ^ 2) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 := by
  intro μ ν
  have hμ_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ := integrable_dirac (by simp)
  have hν_log : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν := integrable_dirac (by simp)
  have hint_true :
      IntegrableOn (fun k : ℝ ↦ (Real.exp (-1 * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2)
        (Set.Ioi (0 : ℝ)) := by
    simpa [one_mul, abs_one] using
      _root_.MeasureTheory.integrableOn_Ioi_exp_div_mul_norm_charFun_sub_sq hμ_log hν_log
        (m := 1) one_ne_zero
  have hcf_sq : ∀ k : ℝ, ‖charFun ν k - charFun μ k‖ ^ 2 ≤ k ^ 2 := fun k ↦ by
    rw [show charFun μ k = 1 by simp [μ],
      show charFun ν k = Complex.exp ((k : ℂ) * Complex.I) by simp [ν],
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h2 : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
      rw [show Real.cos k = Real.cos (2 * (k / 2)) by ring_nf, Real.cos_two_mul]
      nlinarith [Real.cos_sq_add_sin_sq (k / 2)]
    have hsin : Real.sin (k / 2) ^ 2 ≤ (k / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (k / 2)), ← sq_abs (k / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith [Real.cos_sq_add_sin_sq k]
  let F : ℝ → ℝ := fun k ↦ -(1 / 2 : ℝ) * Real.exp (-k ^ 2)
  have hderiv : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt F (k * Real.exp (-k ^ 2)) k := fun k _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * k)) k :=
      ((hasDerivAt_pow 2 k).neg.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (h1.exp.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have htend : Tendsto F atTop (𝓝 (0 : ℝ)) := by
    simpa [F] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))).const_mul
      (-(1 / 2 : ℝ))
  have hint_ke : IntegrableOn (fun k : ℝ ↦ k * Real.exp (-k ^ 2)) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun k hk ↦ by have hk0 : 0 < k := hk; positivity) htend
  have heval_ke : ∫ k in Set.Ioi (0 : ℝ), k * Real.exp (-k ^ 2) = 1 / 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_ke htend]; simp [F]
  let g_lit : ℝ → ℝ := fun k ↦ (Real.exp (-1 * k ^ 2) / k) * ‖charFun ν k - charFun μ k‖ ^ 2
  have hg_meas : Measurable g_lit :=
    (((measurable_const.mul (measurable_id.pow_const 2)).exp).div measurable_id).mul
      (((measurable_charFun.sub measurable_charFun).norm).pow_const 2)
  have hg_le : ∀ k ∈ Set.Ioi (0 : ℝ), g_lit k ≤ k * Real.exp (-k ^ 2) := fun k hk ↦ by
    have hk0 : 0 < k := hk
    exact (mul_le_mul_of_nonneg_left (hcf_sq k) (by positivity)).trans_eq
      (by field_simp [hk0.ne'])
  have hint_lit : IntegrableOn g_lit (Set.Ioi (0 : ℝ)) := by
    refine hint_ke.mono' hg_meas.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := hk
    rw [Real.norm_of_nonneg (by dsimp [g_lit]; positivity)]; exact hg_le k hk
  have hlit_le : ((2 : ℝ) / 2) * ∫ k in Set.Ioi (0 : ℝ), g_lit k ≤ 1 / 2 := by
    linarith [setIntegral_mono_on hint_lit hint_ke measurableSet_Ioi hg_le, heval_ke]
  have htrue_val :
      (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(ν.prod ν)) +
        (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod μ)) -
        2 * (∫ p : ℝ × ℝ, fermionicLogPart 2 1 ![p.1, p.2] ∂(μ.prod ν)) = Real.log 2 := by
    simp only [μ, ν, Measure.dirac_prod_dirac, integral_dirac, fermionicLogPart_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_sub]
    norm_num; ring
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; by_contra hge
    have hsq : (4 : ℝ) ≤ Real.exp 1 :=
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 2
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [Real.exp_one_lt_d9]
  exact ⟨hint_true, hint_lit, htrue_val, hlit_le, by linarith⟩

end Counterexamples

end Papers.arxiv_2405_05056
