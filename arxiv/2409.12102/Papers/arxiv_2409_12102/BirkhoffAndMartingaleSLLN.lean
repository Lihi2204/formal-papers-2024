module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.SymmDiff
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Martingale.Convergence

/-!
# Continuous-Time Birkhoff's Ergodic Theorem, Kronecker's Lemma, and `L²` Martingale SLLN

This module formalizes the ergodic and martingale strong-law machinery from Vivek Kaushik,
*Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`):

1. **Continuous-time Birkhoff's Ergodic Theorem** (Chapter 2, Theorem 2.4,
   `\label{thm: Birkhoff's Ergodic Theorem}`): defines ergodic measure-preserving semiflows
   `IsErgodicSemiflow`, establishes ergodicity from strong mixing and a.e.-constancy of
   shift-invariant observables, and proves `birkhoff_ergodic_semiflow_integrable`,
   `birkhoff_ergodic_process_memLp`, and `birkhoff_ergodic_process_outer`.
2. **Kronecker's Lemma** (used in Chapter 3, Theorem 3.7): Abel summation by parts combined with
   Cesàro convergence yields `tendsto_inv_mul_sum_zero_of_tendsto_sum_div` and
   `tendsto_inv_mul_sum_zero_of_summable_div`.
3. **Discrete- and continuous-time `L²` martingale strong laws of large numbers** (used in
   Chapter 3, Theorem 3.7): `ae_tendsto_inv_mul_discrete_martingale_zero` via `L²`-bounded
   martingale transforms and Kronecker's Lemma, and
   `ae_tendsto_inv_mul_continuous_martingale_zero` via the continuous-time Doob `L²` maximal
   inequality, Markov's inequality, and the Borel–Cantelli lemma.

## Main declarations

* `IsErgodicSemiflow`, `isErgodicSemiflow_def`, `isErgodicSemiflow_iff`,
  `IsErgodicSemiflow.iterate_one`, `IsErgodicSemiflow.of_strong_mixing`,
  `IsErgodicSemiflow.ae_eq_const_of_ae_invariant`
* `birkhoff_ergodic_semiflow_integrable`, `birkhoff_ergodic_process_memLp`,
  `birkhoff_ergodic_process_outer`
* `tendsto_inv_mul_sum_zero_of_tendsto_sum_div`, `tendsto_inv_mul_sum_zero_of_summable_div`
* `ae_tendsto_inv_mul_discrete_martingale_zero`, `ae_tendsto_inv_mul_continuous_martingale_zero`
-/

@[expose] public section

namespace Papers.arxiv_2409_12102

open MeasureTheory Filter Function Set
open scoped NNReal ENNReal Topology

/-! ### 1. Continuous-Time Birkhoff's Ergodic Theorem -/

section ContinuousBirkhoff

variable {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ≥0 → Ω → Ω} {P : Measure Ω}

/-- A jointly measurable, measure-preserving semiflow `θ : ℝ≥0 → Ω → Ω` on `(Ω, P)` that is
shift-ergodic: every measurable event `s` that is `P`-a.e. invariant under every shift `θ t` has
either zero measure or full measure (`P sᶜ = 0`). -/
def IsErgodicSemiflow (θ : ℝ≥0 → Ω → Ω) (P : Measure Ω) : Prop :=
  θ 0 = id ∧
  (∀ s t : ℝ≥0, θ (s + t) = θ s ∘ θ t) ∧
  Measurable (Function.uncurry θ) ∧
  (∀ t : ℝ≥0, MeasurePreserving (θ t) P P) ∧
  (∀ s : Set Ω, MeasurableSet s →
    (∀ t : ℝ≥0, P (symmDiff s (θ t ⁻¹' s)) = 0) → P s = 0 ∨ P sᶜ = 0)

/-- Definitional equality for `IsErgodicSemiflow`. -/
lemma isErgodicSemiflow_def (θ : ℝ≥0 → Ω → Ω) (P : Measure Ω) :
    IsErgodicSemiflow θ P =
      (θ 0 = id ∧ (∀ s t : ℝ≥0, θ (s + t) = θ s ∘ θ t) ∧ Measurable (Function.uncurry θ) ∧
        (∀ t : ℝ≥0, MeasurePreserving (θ t) P P) ∧
        (∀ s : Set Ω, MeasurableSet s →
          (∀ t : ℝ≥0, P (symmDiff s (θ t ⁻¹' s)) = 0) → P s = 0 ∨ P sᶜ = 0)) := rfl

/-- Equivalent expanded characterization of `IsErgodicSemiflow`. -/
@[simp, grind =]
lemma isErgodicSemiflow_iff (θ : ℝ≥0 → Ω → Ω) (P : Measure Ω) :
    IsErgodicSemiflow θ P ↔
      θ 0 = id ∧ (∀ s t : ℝ≥0, θ (s + t) = θ s ∘ θ t) ∧ Measurable (Function.uncurry θ) ∧
      (∀ t : ℝ≥0, MeasurePreserving (θ t) P P) ∧
      (∀ s : Set Ω, MeasurableSet s →
        (∀ t : ℝ≥0, P (symmDiff s (θ t ⁻¹' s)) = 0) → P s = 0 ∨ P sᶜ = 0) := Iff.rfl

/-- Iterates of the time-1 shift `θ 1` coincide with integer-time shifts `θ (n : ℝ≥0)`. -/
lemma IsErgodicSemiflow.iterate_one (hθ : IsErgodicSemiflow θ P) (n : ℕ) :
    (θ 1)^[n] = θ (n : ℝ≥0) := by
  rcases hθ with ⟨h0, hadd, -, -, -⟩
  induction n with
  | zero => simpa using h0.symm
  | succ k ih => rw [Function.iterate_succ', ih, ← hadd 1 (k : ℝ≥0), add_comm, Nat.cast_succ]

/-- A strongly mixing, jointly measurable, measure-preserving semiflow on a probability space is an
ergodic semiflow. -/
lemma IsErgodicSemiflow.of_strong_mixing [IsProbabilityMeasure P]
    (h0 : θ 0 = id) (hadd : ∀ s t : ℝ≥0, θ (s + t) = θ s ∘ θ t)
    (hmeas : Measurable (Function.uncurry θ))
    (hmp : ∀ t : ℝ≥0, MeasurePreserving (θ t) P P)
    (hmix : ∀ s : Set Ω, MeasurableSet s →
      Tendsto (fun t : ℝ≥0 ↦ P (s ∩ θ t ⁻¹' s)) atTop (𝓝 (P s * P s))) :
    IsErgodicSemiflow θ P := by
  refine ⟨h0, hadd, hmeas, hmp, fun s hs hinv ↦ ?_⟩
  have heq (t : ℝ≥0) : P (s ∩ θ t ⁻¹' s) = P s := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : s ⊆ (s ∩ θ t ⁻¹' s) ∪ symmDiff s (θ t ⁻¹' s) := fun ω hω ↦ by
      by_cases ht : ω ∈ θ t ⁻¹' s
      · exact Or.inl ⟨hω, ht⟩
      · exact Or.inr (Or.inl ⟨hω, ht⟩)
    calc P s ≤ P ((s ∩ θ t ⁻¹' s) ∪ symmDiff s (θ t ⁻¹' s)) := measure_mono hsub
      _ ≤ P (s ∩ θ t ⁻¹' s) + P (symmDiff s (θ t ⁻¹' s)) := measure_union_le _ _
      _ = P (s ∩ θ t ⁻¹' s) := by rw [hinv t, add_zero]
  have hsq : P s = P s * P s :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [heq] using hmix s hs)
  have hreal : P.real s = P.real s * P.real s := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hsq
  rcases mul_eq_zero.mp (by linarith : P.real s * (1 - P.real s) = 0) with hz | h1
  · left
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
    exact hz.resolve_right (measure_ne_top P s)
  · right
    have hps : P s = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P s), ← measureReal_def,
        show P.real s = 1 by linarith, ENNReal.ofReal_one]
    exact (prob_compl_eq_zero_iff hs).mpr hps

/-- Under an ergodic semiflow on a probability space, every measurable real-valued function that is
`P`-a.e. invariant under all shifts `θ t` is `P`-a.e. constant. -/
lemma IsErgodicSemiflow.ae_eq_const_of_ae_invariant [IsProbabilityMeasure P]
    (hθ : IsErgodicSemiflow θ P) {L : Ω → ℝ} (hL : Measurable L)
    (hinv : ∀ t : ℝ≥0, L ∘ θ t =ᵐ[P] L) :
    ∃ c : ℝ, L =ᵐ[P] fun _ ↦ c := by
  let A : ℝ → Set Ω := fun r ↦ {ω | L ω ≤ r}
  have hA_meas (r : ℝ) : MeasurableSet (A r) := measurableSet_le hL measurable_const
  have hA_01 (r : ℝ) : P (A r) = 0 ∨ P (A r) = 1 := by
    have hsymm (t : ℝ≥0) : P (symmDiff (A r) (θ t ⁻¹' A r)) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hinv t))
      simp only [Set.mem_ofPred_eq, comp_apply]
      rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq] at h1 h2 <;>
        exact fun heq ↦ h2 (heq ▸ h1)
    rcases hθ.2.2.2.2 (A r) (hA_meas r) hsymm with h0 | hc
    · exact Or.inl h0
    · exact Or.inr ((prob_compl_eq_zero_iff (hA_meas r)).mp hc)
  have hA_mono : Monotone A := fun _ _ hr _ hω ↦ le_trans hω hr
  let S : Set ℝ := {r : ℝ | P (A r) = 1}
  have hS_ne : S.Nonempty := by
    by_contra hne
    have hall0 (n : ℕ) : P (A (n : ℝ)) = 0 := (hA_01 n).resolve_right fun h1 ↦ hne ⟨n, h1⟩
    have hunion : (⋃ n : ℕ, A (n : ℝ)) = univ := by
      ext ω; simp only [mem_iUnion, mem_univ, iff_true, A, mem_ofPred_eq]; exact exists_nat_ge (L ω)
    have hsup : ⨆ n : ℕ, P (A (n : ℝ)) = 1 := by
      rw [← Monotone.measure_iUnion (fun _ _ hmn ↦ hA_mono (Nat.cast_le.mpr hmn)), hunion,
        measure_univ]
    simp [hall0] at hsup
  have hS_bdd : BddBelow S := by
    have hex0 : ∃ m : ℕ, P (A (-(m : ℝ))) = 0 := by
      by_contra hall; push Not at hall
      have hall1 (m : ℕ) : P (A (-(m : ℝ))) = 1 := (hA_01 _).resolve_left (hall m)
      have hinter : (⋂ m : ℕ, A (-(m : ℝ))) = ∅ := by
        ext ω
        simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, mem_ofPred_eq, not_le]
        obtain ⟨m, hm⟩ := exists_nat_gt (-L ω); exact ⟨m, by linarith⟩
      have hinf : ⨅ m : ℕ, P (A (-(m : ℝ))) = 0 := by
        rw [← Antitone.measure_iInter (fun _ _ hmn ↦ hA_mono (neg_le_neg (Nat.cast_le.mpr hmn)))
          (fun _ ↦ (hA_meas _).nullMeasurableSet) ⟨0, measure_ne_top P _⟩, hinter, measure_empty]
      simp [hall1] at hinf
    obtain ⟨m, hm⟩ := hex0
    refine ⟨-(m : ℝ), fun r hr ↦ by_contra fun hlt ↦ ?_⟩
    have hle : P (A r) ≤ P (A (-(m : ℝ))) := measure_mono (hA_mono (le_of_not_ge hlt))
    rw [hr, hm] at hle; exact one_ne_zero (le_antisymm hle zero_le)
  let c : ℝ := sInf S
  have hle_ae : ∀ᵐ ω ∂P, L ω ≤ c := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, L ω ≤ c + 1 / ((n : ℝ) + 1) := ae_all_iff.mpr fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨r, hrS, hrc⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right c hpos)
      exact ae_iff.mpr ((prob_compl_eq_zero_iff (hA_meas _)).mpr
        (le_antisymm prob_le_one (hrS ▸ measure_mono (hA_mono hrc.le))))
    filter_upwards [hall] with ω hω
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; exact (hω n).trans (by linarith)
  have hge_ae : ∀ᵐ ω ∂P, c ≤ L ω := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, c - 1 / ((n : ℝ) + 1) < L ω := ae_all_iff.mpr fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h0 : P (A (c - 1 / ((n : ℝ) + 1))) = 0 := (hA_01 _).resolve_right fun hmem ↦
        not_le.mpr (sub_lt_self c hpos) (csInf_le hS_bdd hmem)
      exact ae_iff.mpr (by simpa [A, not_lt] using h0)
    filter_upwards [hall] with ω hω
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; linarith [hω n]
  exact ⟨c, (hle_ae.and hge_ae).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

private lemma tendsto_add_div_self_one (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (t + c) / t) atTop (𝓝 1) := by
  have h1 : ∀ᶠ t : ℝ in atTop, (t + c) / t = 1 + c * t⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    field_simp
  have h2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + c * t⁻¹) atTop (𝓝 1) := by
    have h2' : Tendsto (fun t : ℝ ↦ (1 : ℝ) + c * t⁻¹) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simpa only [mul_zero, add_zero] using h2'
  exact h2.congr' (h1.mono fun _ e ↦ e.symm)

private lemma intervalIntegrable_zero_of_unit_steps {g : ℝ → ℝ}
    (hg : ∀ k : ℕ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    {a : ℝ} (ha : 0 ≤ a) : IntervalIntegrable g volume 0 a := by
  have h0n (n : ℕ) : IntervalIntegrable g volume 0 (n : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih => exact ih.trans (hg k)
  exact (h0n ⌈a⌉₊).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.mpr (Or.inl ⟨ha, Nat.le_ceil a⟩)))

private lemma intervalIntegral_shift_eq {f : Ω → ℝ}
    (hθ : IsErgodicSemiflow θ P) (a : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
    ∫ s in (0 : ℝ)..t, f (θ s.toNNReal (θ a ω)) =
      ∫ s in (a : ℝ)..(t + (a : ℝ)), f (θ s.toNNReal ω) := by
  have hcongr : ∫ s in (0 : ℝ)..t, f (θ s.toNNReal (θ a ω)) =
      ∫ s in (0 : ℝ)..t, f (θ (s + (a : ℝ)).toNNReal ω) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [Real.toNNReal_add hs.1 a.coe_nonneg, Real.toNNReal_coe, hθ.2.1 s.toNNReal a, comp_apply]
  rw [hcongr, intervalIntegral.integral_comp_add_right (fun s ↦ f (θ s.toNNReal ω)) (a : ℝ),
    zero_add]

private lemma birkhoff_ergodic_semiflow_measurable [IsProbabilityMeasure P]
    (hθ : IsErgodicSemiflow θ P) {f : Ω → ℝ} (hf_meas : Measurable f) (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, f (θ s.toNNReal ω))
      atTop (𝓝 (∫ ω', f ω' ∂P)) := by
  have hmp := hθ.2.2.2.1
  have hmp_int (g : Ω → ℝ) (hg : Measurable g) (t : ℝ≥0) : ∫ ω, g (θ t ω) ∂P = ∫ ω, g ω ∂P := by
    rw [← integral_map_of_stronglyMeasurable (hmp t).measurable hg.stronglyMeasurable,
      (hmp t).map_eq]
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hφ_meas : Measurable (fun p : ℝ × Ω ↦ f (θ p.1.toNNReal p.2)) :=
    hf_meas.comp (hθ.2.2.1.comp (measurable_fst.real_toNNReal.prodMk measurable_snd))
  have hφ_int : Integrable (fun p : ℝ × Ω ↦ f (θ p.1.toNNReal p.2)) (μI.prod P) := by
    rw [integrable_prod_iff hφ_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ (hmp s.toNNReal).integrable_comp_of_integrable hf, ?_⟩
    have hconst : (fun s : ℝ ↦ ∫ ω, ‖f (θ s.toNNReal ω)‖ ∂P) = fun _ ↦ ∫ ω, ‖f ω‖ ∂P := by
      ext s; exact hmp_int (fun ω ↦ ‖f ω‖) hf_meas.norm s.toNNReal
    rw [hconst]; exact integrable_const _
  let F : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..1, f (θ s.toNNReal ω)
  let G : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..1, |f (θ s.toNNReal ω)|
  have hF_int : Integrable F P := by
    rw [show F = fun ω ↦ ∫ s, f (θ s.toNNReal ω) ∂μI from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    exact hφ_int.integral_prod_right
  have hG_int : Integrable G P := by
    have hG_eq : G = fun ω ↦ ∫ s, ‖f (θ s.toNNReal ω)‖ ∂μI := by
      ext ω; simp only [G, Real.norm_eq_abs]; exact intervalIntegral.integral_of_le zero_le_one
    rw [hG_eq]
    exact ((integrable_prod_iff' hφ_meas.aestronglyMeasurable).mp hφ_int).2
  have hF_exp : ∫ ω, F ω ∂P = ∫ ω, f ω ∂P := by
    have hφ_unc : Integrable (uncurry fun s ω ↦ f (θ s.toNNReal ω))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod P) := by
      rw [Set.uIoc_of_le zero_le_one]; exact hφ_int
    rw [← intervalIntegral_integral_swap hφ_unc]
    simp only [fun s : ℝ ↦ hmp_int f hf_meas s.toNNReal, intervalIntegral.integral_const, sub_zero,
      one_smul]
  have hae_int_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      IntervalIntegrable (fun s ↦ f (θ s.toNNReal ω)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    have hae01 : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ f (θ s.toNNReal ω)) volume 0 1 :=
      ((integrable_prod_iff' hφ_meas.aestronglyMeasurable).mp hφ_int).1.mono fun _ hω ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hω
    refine ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [(hmp (k : ℝ≥0)).quasiMeasurePreserving.ae hae01] with ω hω
    have hshift : IntervalIntegrable (fun s ↦ f (θ (s + (k : ℝ)).toNNReal ω)) volume 0 1 := by
      refine hω.congr_ae ?_
      change ∀ᵐ s ∂volume.restrict (Set.uIoc 0 1),
        f (θ s.toNNReal (θ (k : ℝ≥0) ω)) = f (θ (s + (k : ℝ)).toNNReal ω)
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.toNNReal_add hs.1.le (Nat.cast_nonneg k), Real.toNNReal_natCast,
        hθ.2.1 s.toNNReal (k : ℝ≥0), comp_apply]
    simpa only [zero_add, add_comm (1 : ℝ) (k : ℝ), Nat.cast_add, Nat.cast_one] using
      (IntervalIntegrable.comp_add_right_iff (f := fun s ↦ f (θ s.toNNReal ω))
        (a := (0 : ℝ)) (b := 1) (c := (k : ℝ))).mp hshift
  let L : Ω → ℝ := P[F | MeasurableSpace.invariants (θ 1)]
  let M : Ω → ℝ := P[G | MeasurableSpace.invariants (θ 1)]
  have hstep (g : Ω → ℝ) (k : ℕ) (ω : Ω) :
      (∫ s in (0 : ℝ)..1, g (θ s.toNNReal ((θ 1)^[k] ω))) =
        ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (θ s.toNNReal ω) := by
    rw [hθ.iterate_one k]
    simpa only [NNReal.coe_natCast, add_comm (1 : ℝ) (k : ℝ), Nat.cast_add, Nat.cast_one] using
      intervalIntegral_shift_eq (f := g) hθ (k : ℝ≥0) 1 zero_le_one ω
  have h_to_L : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, f (θ s.toNNReal ω))
      atTop (𝓝 (L ω)) := by
    filter_upwards [hae_int_all, (hmp 1).ae_tendsto_birkhoffAverage_condExp hF_int,
      (hmp 1).ae_tendsto_birkhoffAverage_condExp hG_int] with ω hω_int hω_F hω_G
    have hsum_F (n : ℕ) :
        birkhoffSum (θ 1) F n ω = ∫ s in (0 : ℝ)..(n : ℝ), f (θ s.toNNReal ω) := by
      simp only [birkhoffSum, F, hstep f]
      simpa only [Nat.cast_zero] using
        intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
          (fun k _ ↦ hω_int k)
    have hG_tail : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * G ((θ 1)^[n] ω)) atTop (𝓝 0) := by
      have h_eq : ∀ᶠ n : ℕ in atTop, ((n : ℝ))⁻¹ * G ((θ 1)^[n] ω) =
          (((n : ℝ) + 1) / (n : ℝ)) * birkhoffAverage ℝ (θ 1) G (n + 1) ω -
            birkhoffAverage ℝ (θ 1) G n ω := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ_apply, Nat.cast_add, Nat.cast_one]
        field_simp; ring
      have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) *
          birkhoffAverage ℝ (θ 1) G (n + 1) ω - birkhoffAverage ℝ (θ 1) G n ω)
          atTop (𝓝 (1 * M ω - M ω)) :=
        (((tendsto_add_div_self_one 1).comp tendsto_natCast_atTop_atTop).mul
          (hω_G.comp (tendsto_add_atTop_nat 1))).sub hω_G
      simpa only [one_mul, sub_self] using hlim.congr' (h_eq.mono fun _ h ↦ h.symm)
    have hfloor_ratio : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ ↦ 1 - t⁻¹)
        (h := fun _ ↦ (1 : ℝ)) (by simpa only [sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero) tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := by linarith
        rw [le_div_iff₀ ht0, sub_mul, one_mul, inv_mul_cancel₀ ht0.ne']
        exact (Nat.sub_one_lt_floor t).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact (div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))
    have hmain : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) / t) * birkhoffAverage ℝ (θ 1) F ⌊t⌋₊ ω)
        atTop (𝓝 (L ω)) := by
      have hF_fl : Tendsto (fun t : ℝ ↦ birkhoffAverage ℝ (θ 1) F ⌊t⌋₊ ω) atTop (𝓝 (L ω)) :=
        hω_F.comp tendsto_nat_floor_atTop
      simpa only [one_mul] using hfloor_ratio.mul hF_fl
    have hrem : Tendsto
        (fun t : ℝ ↦ t⁻¹ * ∫ s in (⌊t⌋₊ : ℝ)..t, f (θ s.toNNReal ω)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ ((⌊t⌋₊ : ℝ))⁻¹ * G ((θ 1)^[⌊t⌋₊] ω)) ?_
        (hG_tail.comp tendsto_nat_floor_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr ht)
      have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
      have ht_le : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
      have h_abs_le : |∫ s in (⌊t⌋₊ : ℝ)..t, f (θ s.toNNReal ω)| ≤ G ((θ 1)^[⌊t⌋₊] ω) := by
        rw [show G ((θ 1)^[⌊t⌋₊] ω) = _ from hstep (fun x ↦ |f x|) ⌊t⌋₊ ω]
        exact (intervalIntegral.abs_integral_le_integral_abs hfl_le).trans
          (intervalIntegral.integral_mono_interval le_rfl hfl_le ht_le
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (hω_int ⌊t⌋₊).abs)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht0]
      exact (mul_le_mul_of_nonneg_left h_abs_le (inv_nonneg.mpr ht0.le)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hfl_pos hfl_le) ((abs_nonneg _).trans h_abs_le))
    have hsplit : ∀ᶠ t : ℝ in atTop, t⁻¹ * ∫ s in (0 : ℝ)..t, f (θ s.toNNReal ω) =
        ((⌊t⌋₊ : ℝ) / t) * birkhoffAverage ℝ (θ 1) F ⌊t⌋₊ ω +
          t⁻¹ * ∫ s in (⌊t⌋₊ : ℝ)..t, f (θ s.toNNReal ω) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr ht)
      have htail_int : IntervalIntegrable (fun s ↦ f (θ s.toNNReal ω)) volume (⌊t⌋₊ : ℝ) t :=
        (hω_int ⌊t⌋₊).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl
          ⟨Nat.floor_le ht0.le, by simpa only [Nat.cast_add, Nat.cast_one] using
            (Nat.lt_floor_add_one t).le⟩)))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_zero_of_unit_steps hω_int (Nat.cast_nonneg _)) htail_int, mul_add,
        ← hsum_F ⌊t⌋₊]
      congr 1; simp only [birkhoffAverage, smul_eq_mul]; field_simp [ht0.ne', hfl_pos.ne']
    simpa only [add_zero] using (hmain.add hrem).congr' (hsplit.mono fun _ h ↦ h.symm)
  have hL_inv (h : ℝ≥0) : L ∘ θ h =ᵐ[P] L := by
    filter_upwards [hae_int_all, h_to_L, (hmp h).quasiMeasurePreserving.ae h_to_L] with
      ω hω_int hω_lim hω_shift
    have hrew : ∀ᶠ t : ℝ in atTop, t⁻¹ * ∫ s in (0 : ℝ)..t, f (θ s.toNNReal (θ h ω)) =
        ((t + (h : ℝ)) / t) * ((t + (h : ℝ))⁻¹ *
          ∫ s in (0 : ℝ)..(t + (h : ℝ)), f (θ s.toNNReal ω)) -
        t⁻¹ * ∫ s in (0 : ℝ)..(h : ℝ), f (θ s.toNNReal ω) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hth : 0 < t + (h : ℝ) := by linarith [h.coe_nonneg]
      rw [intervalIntegral_shift_eq hθ h t ht0.le ω]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_zero_of_unit_steps hω_int h.coe_nonneg)
        ((intervalIntegrable_zero_of_unit_steps hω_int hth.le).mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨h.coe_nonneg, by linarith⟩)) Set.right_mem_uIcc))
      have hsub : ∫ s in (h : ℝ)..(t + (h : ℝ)), f (θ s.toNNReal ω) =
          (∫ s in (0 : ℝ)..(t + (h : ℝ)), f (θ s.toNNReal ω)) -
            (∫ s in (0 : ℝ)..(h : ℝ), f (θ s.toNNReal ω)) := by linarith
      rw [hsub, mul_sub]; congr 1; field_simp [ht0.ne', hth.ne']
    have h2 := hω_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (h : ℝ))))
    have h3 : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..(h : ℝ), f (θ s.toNNReal ω))
        atTop (𝓝 0) := by
      have h3' : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..(h : ℝ), f (θ s.toNNReal ω))
          atTop (𝓝 (0 * ∫ s in (0 : ℝ)..(h : ℝ), f (θ s.toNNReal ω))) :=
        tendsto_inv_atTop_zero.mul tendsto_const_nhds
      simpa only [zero_mul] using h3'
    exact tendsto_nhds_unique hω_shift (by
      simpa only [one_mul, sub_zero] using
        (((tendsto_add_div_self_one (h : ℝ)).mul h2).sub h3).congr' (hrew.mono fun _ e ↦ e.symm))
  have hL_meas : Measurable L :=
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le (θ 1))).measurable
  obtain ⟨c, hc⟩ := hθ.ae_eq_const_of_ae_invariant hL_meas hL_inv
  have hc_eq : c = ∫ ω', f ω' ∂P := by
    calc c = ∫ _, c ∂P := by simp
      _ = ∫ ω', L ω' ∂P := (integral_congr_ae hc).symm
      _ = ∫ ω', F ω' ∂P := integral_condExp (MeasurableSpace.invariants_le (θ 1))
      _ = ∫ ω', f ω' ∂P := hF_exp
  filter_upwards [h_to_L, hc] with ω hω_lim hω_c
  rwa [hω_c, hc_eq] at hω_lim

/-- **Continuous-Time Birkhoff's Ergodic Theorem**: for an ergodic semiflow `θ` on a probability
space `(Ω, P)` and any `P`-integrable observable `f : Ω → ℝ`, the continuous time averages
`t⁻¹ * ∫ s in 0..t, f (θ s.toNNReal ω)` converge `P`-almost surely to `∫ ω', f ω' ∂P` as
`t → ∞`. -/
theorem birkhoff_ergodic_semiflow_integrable [IsProbabilityMeasure P]
    (hθ : IsErgodicSemiflow θ P) {f : Ω → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, f (θ s.toNNReal ω))
      atTop (𝓝 (∫ ω', f ω' ∂P)) := by
  let g : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[P] g := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  have hae_path : ∀ᵐ ω ∂P, ∀ k : ℕ,
      volume.restrict (Set.Ioc (0 : ℝ) (k : ℝ)) {s | θ s.toNNReal ω ∈ N} = 0 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let μk : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (k : ℝ))
    let E : Set (ℝ × Ω) := {p | θ p.1.toNNReal p.2 ∈ N}
    have hE : MeasurableSet E :=
      hN_meas.preimage (hθ.2.2.1.comp (measurable_fst.real_toNNReal.prodMk measurable_snd))
    have hlint_zero : ∫⁻ ω, μk ((fun s ↦ (s, ω)) ⁻¹' E) ∂P = 0 := by
      rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
      have hslice (s : ℝ) : P (Prod.mk s ⁻¹' E) = 0 := by
        change P (θ s.toNNReal ⁻¹' N) = 0
        rw [(hθ.2.2.2.1 s.toNNReal).measure_preimage hN_meas.nullMeasurableSet, hN_zero]
      simp [hslice]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)).mp hlint_zero
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  filter_upwards [birkhoff_ergodic_semiflow_measurable hθ hg_meas (hf.congr hfg), hae_path] with
    ω hω_lim hω_path
  rw [integral_congr_ae hfg]
  refine hω_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : {s : ℝ | s ∈ Set.uIoc 0 t ∧ g (θ s.toNNReal ω) ≠ f (θ s.toNNReal ω)} ⊆
      {s : ℝ | θ s.toNNReal ω ∈ N} ∩ Set.Ioc 0 (⌈t⌉₊ : ℝ) := fun s ⟨hs_mem, hne⟩ ↦ by
    rw [Set.uIoc_of_le ht] at hs_mem
    exact ⟨hN_sub hne.symm, hs_mem.1, hs_mem.2.trans (Nat.le_ceil t)⟩
  have hzero : volume {s : ℝ | s ∈ Set.uIoc 0 t ∧ g (θ s.toNNReal ω) ≠ f (θ s.toNNReal ω)} = 0 := by
    refine measure_mono_null hsub ?_
    simpa only [Measure.restrict_apply' measurableSet_Ioc] using hω_path ⌈t⌉₊
  simpa only [ae_iff, not_imp] using hzero

/-- **Chapter 2, Theorem 2.4 (`thm: Birkhoff's Ergodic Theorem`)**: if `x : ℝ≥0 → Ω → (Fin N → ℝ)`
is a shift-equivariant process under an ergodic semiflow `θ` on `(Ω, P)`, `1 ≤ p`, and
`f (x 0 ·) ∈ L^p(P)`, then the continuous time averages `t⁻¹ * ∫ s in 0..t, f (x s.toNNReal ω)`
converge `P`-almost surely to `∫ ω', f (x 0 ω') ∂P`. -/
theorem birkhoff_ergodic_process_memLp [IsProbabilityMeasure P] {N : ℕ}
    (hθ : IsErgodicSemiflow θ P) {x : ℝ≥0 → Ω → (Fin N → ℝ)}
    (hx : ∀ s t ω, x t (θ s ω) = x (s + t) ω) {p : ℕ} (hp : 1 ≤ p)
    {f : (Fin N → ℝ) → ℝ} (hf : MemLp (fun ω ↦ f (x 0 ω)) p P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, f (x s.toNNReal ω))
      atTop (𝓝 (∫ ω', f (x 0 ω') ∂P)) := by
  have hshift (s : ℝ) (ω : Ω) : f (x 0 (θ s.toNNReal ω)) = f (x s.toNNReal ω) := by
    rw [hx s.toNNReal 0 ω, add_zero]
  simpa only [hshift] using
    birkhoff_ergodic_semiflow_integrable hθ (hf.integrable (by exact_mod_cast hp))

/-- Outer-product corollary of Birkhoff's Ergodic Theorem for square-integrable shift-equivariant
`ℝ^N`-valued processes: every empirical second-moment entry
`t⁻¹ * ∫ s in 0..t, x s.toNNReal ω i * x s.toNNReal ω j` converges `P`-almost surely to
`∫ ω', x 0 ω' i * x 0 ω' j ∂P`. -/
theorem birkhoff_ergodic_process_outer [IsProbabilityMeasure P] {N : ℕ}
    (hθ : IsErgodicSemiflow θ P) {x : ℝ≥0 → Ω → (Fin N → ℝ)}
    (hx : ∀ s t ω, x t (θ s ω) = x (s + t) ω)
    (hx2 : ∀ i : Fin N, MemLp (fun ω ↦ x 0 ω i) 2 P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N,
      Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, x s.toNNReal ω i * x s.toNNReal ω j)
        atTop (𝓝 (∫ ω', x 0 ω' i * x 0 ω' j ∂P)) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  have hint : Integrable (fun ω ↦ x 0 ω i * x 0 ω j) P := (hx2 i).integrable_mul (hx2 j)
  have hshift (s : ℝ) (ω : Ω) :
      x 0 (θ s.toNNReal ω) i * x 0 (θ s.toNNReal ω) j = x s.toNNReal ω i * x s.toNNReal ω j := by
    rw [hx s.toNNReal 0 ω, add_zero]
  simpa only [hshift] using birkhoff_ergodic_semiflow_integrable hθ hint

end ContinuousBirkhoff

/-! ### 2. Kronecker's Lemma -/

section KroneckerLemma

/-- **Kronecker's Lemma (partial-sum convergence form)**: if the weighted partial sums
`∑ k ∈ Finset.range K, a (k + 1) / (k + 1)` converge to a finite limit `L`, then the Cesàro
averages `K⁻¹ * ∑ k ∈ Finset.range K, a (k + 1)` converge to `0`. -/
theorem tendsto_inv_mul_sum_zero_of_tendsto_sum_div {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, a (k + 1) / ((k : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, a (k + 1)) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦ a (k + 1) / ((k : ℝ) + 1)
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, b k
  have habel (K : ℕ) : ∑ k ∈ Finset.range K, a (k + 1) =
      (K : ℝ) * S K - ∑ k ∈ Finset.range K, S k := by
    induction K with
    | zero => simp [S]
    | succ n ih =>
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have ha_eq : a (n + 1) = ((n : ℝ) + 1) * b n := by simp only [b]; field_simp
      rw [Finset.sum_range_succ, ih, ha_eq, Finset.sum_range_succ]
      simp only [S, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
  have hrew : ∀ᶠ K : ℕ in atTop, ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, a (k + 1) =
      S K - ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, S k := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    rw [habel K, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hlim : Tendsto (fun K : ℕ ↦ S K - ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, S k) atTop (𝓝 0) := by
    simpa only [sub_self] using h.sub h.cesaro
  exact hlim.congr' (hrew.mono fun _ e ↦ e.symm)

/-- **Kronecker's Lemma (summable form)**: if `k ↦ a (k + 1) / (k + 1)` is summable, then
`K⁻¹ * ∑ k ∈ Finset.range K, a (k + 1) → 0` as `K → ∞`. -/
theorem tendsto_inv_mul_sum_zero_of_summable_div {a : ℕ → ℝ}
    (h : Summable (fun k : ℕ ↦ a (k + 1) / ((k : ℝ) + 1))) :
    Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, a (k + 1)) atTop (𝓝 0) :=
  tendsto_inv_mul_sum_zero_of_tendsto_sum_div h.hasSum.tendsto_sum_nat

end KroneckerLemma

/-! ### 3. Discrete and Continuous-Time `L²` Martingale Strong Laws of Large Numbers -/

section MartingaleSLLN

/-- **Discrete-time `L²` Martingale Strong Law of Large Numbers**: if `R` is a square-integrable
martingale starting at `0` with `∑_k E[(R (k + 1) - R k)²] / (k + 1)² < ∞`, then `R K / K → 0`
almost surely as `K → ∞`. -/
theorem ae_tendsto_inv_mul_discrete_martingale_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {R : ℕ → Ω → ℝ}
    (hR : Martingale R 𝒢 P) (hR0 : R 0 = 0) (hR2 : ∀ k, MemLp (R k) 2 P)
    (hsum : Summable (fun k : ℕ ↦ (∫ ω, (R (k + 1) ω - R k ω) ^ 2 ∂P) / ((k : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹ * R K ω) atTop (𝓝 0) := by
  let d : ℕ → Ω → ℝ := fun k ω ↦ (R (k + 1) ω - R k ω) / ((k : ℝ) + 1)
  let M : ℕ → Ω → ℝ := fun K ω ↦ ∑ k ∈ Finset.range K, d k ω
  have hd_sm (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] (d k) :=
    ((hR.stronglyAdapted (k + 1)).sub
      ((hR.stronglyAdapted k).mono (𝒢.mono (Nat.le_succ k)))).mul_const _
  have hd_lp (k : ℕ) : MemLp (d k) 2 P := by
    have h1 : MemLp (fun ω ↦ ((k : ℝ) + 1)⁻¹ * (R (k + 1) ω - R k ω)) 2 P :=
      ((hR2 (k + 1)).sub (hR2 k)).const_mul (((k : ℝ) + 1)⁻¹)
    simpa only [d, div_eq_inv_mul] using h1
  have hd_int (k : ℕ) : Integrable (d k) P := (hd_lp k).integrable one_le_two
  have hd_ce (k : ℕ) : P[d k | 𝒢 k] =ᵐ[P] 0 := by
    rw [show d k = ((k : ℝ) + 1)⁻¹ • (R (k + 1) - R k) from funext fun _ ↦ by
      simp [d, div_eq_inv_mul]]
    have h4 : P[R k | 𝒢 k] = R k :=
      condExp_of_stronglyMeasurable (𝒢.le k) (hR.stronglyAdapted k) (hR.integrable k)
    filter_upwards [condExp_smul (((k : ℝ) + 1)⁻¹) (R (k + 1) - R k) (𝒢 k) (μ := P),
      condExp_sub (hR.integrable (k + 1)) (hR.integrable k) (𝒢 k),
      hR.condExp_ae_eq (Nat.le_succ k)] with ω h1ω h2ω h3ω
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at h1ω h2ω h3ω ⊢
    rw [h1ω, h2ω, h3ω, h4, sub_self, mul_zero]
  have hM_step (K : ℕ) : M (K + 1) = M K + d K := funext fun _ ↦ by simp [M, Finset.sum_range_succ]
  have hM_adp : StronglyAdapted 𝒢 M := fun K ↦ by
    induction K with
    | zero => rw [show M 0 = 0 from funext fun _ ↦ by simp [M]]; exact stronglyMeasurable_zero
    | succ k ih => rw [hM_step k]; exact (ih.mono (𝒢.mono (Nat.le_succ k))).add (hd_sm k)
  have hM_lp (K : ℕ) : MemLp (M K) 2 P := by
    induction K with
    | zero => rw [show M 0 = 0 from funext fun _ ↦ by simp [M]]; exact MemLp.zero
    | succ k ih => rw [hM_step k]; exact ih.add (hd_lp k)
  have hM_int (K : ℕ) : Integrable (M K) P := (hM_lp K).integrable one_le_two
  have hM_mart : Martingale M 𝒢 P := by
    refine martingale_nat hM_adp hM_int fun K ↦ ?_
    rw [hM_step K]
    have hMK := condExp_of_stronglyMeasurable (𝒢.le K) (hM_adp K) (hM_int K)
    filter_upwards [condExp_add (hM_int K) (hd_int K) (𝒢 K), hd_ce K] with ω haddω hdω
    simp only [Pi.add_apply, Pi.zero_apply] at haddω hdω ⊢
    rw [haddω, hMK, hdω, add_zero]
  have hM_sq (K : ℕ) : ∫ ω, (M K ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range K, (∫ ω, (R (k + 1) ω - R k ω) ^ 2 ∂P) / ((k : ℝ) + 1) ^ 2 := by
    induction K with
    | zero => simp [M]
    | succ k ih =>
      have horth : ∫ ω, M k ω * d k ω ∂P = 0 := by
        calc ∫ ω, M k ω * d k ω ∂P
            = ∫ ω, P[M k * d k | 𝒢 k] ω ∂P := (integral_condExp (𝒢.le k)).symm
          _ = ∫ ω, (M k * P[d k | 𝒢 k]) ω ∂P := integral_congr_ae
              (condExp_mul_of_stronglyMeasurable_left (hM_adp k)
                ((hM_lp k).integrable_mul (hd_lp k)) (hd_int k))
          _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
              filter_upwards [hd_ce k] with ω hω; simp [Pi.mul_apply, hω])
          _ = 0 := integral_zero _ _
      have hint_md : Integrable (fun ω ↦ 2 * (M k ω * d k ω)) P :=
        ((hM_lp k).integrable_mul (hd_lp k)).const_mul 2
      have hsplit : ∫ ω, (M (k + 1) ω) ^ 2 ∂P =
          (∫ ω, (M k ω) ^ 2 ∂P) + (∫ ω, 2 * (M k ω * d k ω) ∂P) + ∫ ω, (d k ω) ^ 2 ∂P := by
        have h1 : ∫ ω, (M (k + 1) ω) ^ 2 ∂P =
            ∫ ω, (((fun ω ↦ (M k ω) ^ 2) + (fun ω ↦ 2 * (M k ω * d k ω))) ω + (d k ω) ^ 2) ∂P := by
          congr 1; ext ω; rw [hM_step k]; simp only [Pi.add_apply]; ring
        rw [h1, integral_add (((hM_lp k).integrable_sq).add hint_md) (hd_lp k).integrable_sq]
        simp only [Pi.add_apply]
        rw [integral_add (hM_lp k).integrable_sq hint_md]
      rw [hsplit, integral_const_mul, horth, mul_zero, add_zero, ih, Finset.sum_range_succ]
      congr 1; simp only [d, div_pow, integral_div]
  let Stot : ℝ := ∑' k : ℕ, (∫ ω, (R (k + 1) ω - R k ω) ^ 2 ∂P) / ((k : ℝ) + 1) ^ 2
  have hbdd (K : ℕ) : eLpNorm (M K) 1 P ≤ (((1 + Stot).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    have hsq_le : ∫ ω, (M K ω) ^ 2 ∂P ≤ Stot := by
      rw [hM_sq K]
      exact hsum.sum_le_tsum (Finset.range K) fun _ _ ↦
        div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hnorm_le : ∫ ω, ‖M K ω‖ ∂P ≤ 1 + Stot := by
      calc ∫ ω, ‖M K ω‖ ∂P
          ≤ ∫ ω, (1 + (M K ω) ^ 2) ∂P :=
            integral_mono (hM_int K).norm ((integrable_const 1).add (hM_lp K).integrable_sq)
              fun ω ↦ by rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|M K ω| - 1), sq_abs (M K ω)]
        _ = 1 + ∫ ω, (M K ω) ^ 2 ∂P := by
            rw [integral_add (integrable_const 1) (hM_lp K).integrable_sq, integral_const,
              probReal_univ, one_smul]
        _ ≤ 1 + Stot := by linarith
    rw [eLpNorm_one_eq_lintegral_eNorm (hM_int K).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hM_int K)]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hbdd_sup : (⨆ K, eLpNorm (M K) 1 P) < ⊤ :=
    (iSup_le hbdd).trans_lt ENNReal.coe_lt_top
  filter_upwards [hM_mart.submartingale.ae_tendsto_limitProcess hbdd_sup] with ω hω
  let a : ℕ → ℝ := fun k ↦ R k ω - R (k - 1) ω
  have hkron := tendsto_inv_mul_sum_zero_of_tendsto_sum_div
    (a := a) (L := 𝒢.limitProcess M P ω) (by simpa only [a, Nat.add_sub_cancel] using hω)
  have htel (K : ℕ) : ∑ k ∈ Finset.range K, a (k + 1) = R K ω := by
    simp only [a, Nat.add_sub_cancel, Finset.sum_range_sub (fun k ↦ R k ω) K, hR0, Pi.zero_apply,
      sub_zero]
  simpa only [htel] using hkron

/-- **Continuous-time `L²` Martingale Strong Law of Large Numbers** (used in Chapter 3,
Theorem 3.7): if `R` is an a.s. sample-path continuous square-integrable martingale starting at `0`
with uniformly bounded unit-step variance `∫ (R (K + 1) - R K)² dP ≤ C`, then
`t⁻¹ * R t.toNNReal ω → 0` almost surely as `t → ∞`. -/
theorem ae_tendsto_inv_mul_continuous_martingale_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {R : ℝ≥0 → Ω → ℝ}
    (hR : Martingale R ℱ P) (hR0 : R 0 = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω))
    (hR2 : ∀ t, MemLp (R t) 2 P)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ K : ℕ, ∫ ω, (R ((K + 1 : ℕ) : ℝ≥0) ω - R (K : ℝ≥0) ω) ^ 2 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * R t.toNNReal ω) atTop (𝓝 0) := by
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun K ↦ ℱ (K : ℝ≥0), fun _ _ hij ↦ ℱ.mono (Nat.cast_le.mpr hij), fun K ↦ ℱ.le (K : ℝ≥0)⟩
  have hRd : Martingale (fun K : ℕ ↦ R (K : ℝ≥0)) 𝒢 P :=
    ⟨fun K ↦ hR.stronglyAdapted (K : ℝ≥0), fun _ _ hij ↦ hR.condExp_ae_eq (Nat.cast_le.mpr hij)⟩
  have hsum_disc : Summable (fun k : ℕ ↦
      (∫ ω, (R ((k + 1 : ℕ) : ℝ≥0) ω - R (k : ℝ≥0) ω) ^ 2 ∂P) / ((k : ℝ) + 1) ^ 2) := by
    have hdom : Summable (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two).comp_injective Nat.succ_injective
      simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using h1.mul_left C
    exact Summable.of_nonneg_of_le
      (fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun k ↦ div_le_div_of_nonneg_right (hC k) (sq_nonneg _)) hdom
  have h_disc : ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹ * R (K : ℝ≥0) ω) atTop (𝓝 0) :=
    ae_tendsto_inv_mul_discrete_martingale_zero hRd (by simpa only [Nat.cast_zero] using hR0)
      (fun k ↦ hR2 (k : ℝ≥0)) hsum_disc
  let SK : ℕ → Ω → ℝ := fun K ω ↦
    sSup ((fun u : ℝ≥0 ↦ |R ((K : ℝ≥0) + u) ω - R (K : ℝ≥0) ω|) '' Set.Icc 0 1)
  have hSK_props (K : ℕ) :
      Integrable (fun ω ↦ (SK K ω) ^ 2) P ∧ ∫ ω, (SK K ω) ^ 2 ∂P ≤ 4 * C := by
    let ℱK : Filtration ℝ≥0 mΩ :=
      ⟨fun u ↦ ℱ ((K : ℝ≥0) + u), fun _ _ huv ↦ ℱ.mono (add_le_add_right huv _),
        fun u ↦ ℱ.le ((K : ℝ≥0) + u)⟩
    let YK : ℝ≥0 → Ω → ℝ := fun u ↦ R ((K : ℝ≥0) + u) - R (K : ℝ≥0)
    have hYK : Martingale YK ℱK P := by
      refine ⟨fun u ↦ (hR.stronglyAdapted ((K : ℝ≥0) + u)).sub
        ((hR.stronglyAdapted (K : ℝ≥0)).mono (ℱ.mono le_self_add)), fun u v huv ↦ ?_⟩
      have hce2 : P[R (K : ℝ≥0) | ℱK u] = R (K : ℝ≥0) := condExp_of_stronglyMeasurable (ℱK.le u)
        ((hR.stronglyAdapted (K : ℝ≥0)).mono (ℱ.mono le_self_add)) (hR.integrable (K : ℝ≥0))
      filter_upwards [condExp_sub (hR.integrable ((K : ℝ≥0) + v)) (hR.integrable (K : ℝ≥0)) (ℱK u),
        hR.condExp_ae_eq (add_le_add_right huv (K : ℝ≥0))] with ω hsubω hce1ω
      simp only [YK, Pi.sub_apply] at hsubω hce1ω ⊢
      rw [hsubω, hce1ω, hce2]
    have hYK_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ YK u ω) :=
      hc.mono fun _ hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const
    have hYK_lp : MemLp (YK 1) 2 P := (hR2 ((K : ℝ≥0) + 1)).sub (hR2 (K : ℝ≥0))
    refine ⟨(hYK.memLp_sSup_abs_Icc hYK_cont 1 hYK_lp).integrable_sq, ?_⟩
    exact (hYK.integral_sq_sSup_abs_Icc_le hYK_cont 1 hYK_lp).trans (mul_le_mul_of_nonneg_left
      (by simpa only [YK, Pi.sub_apply, Nat.cast_add, Nat.cast_one] using hC K) (by norm_num))
  let E : ℕ → Set Ω := fun K ↦ if K = 0 then ∅ else {ω | (K : ℝ) ^ ((2 : ℝ) / 3) < SK K ω}
  have hE_le (K : ℕ) : P (E K) ≤ ENNReal.ofReal (4 * C / (K : ℝ) ^ ((4 : ℝ) / 3)) := by
    by_cases hK : K = 0
    · simp [E, hK]
    · simp only [E, hK, ite_false]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have hε_pos : (0 : ℝ) < (K : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hK_pos _
      have hsub : {ω | (K : ℝ) ^ ((2 : ℝ) / 3) < SK K ω} ⊆
          {ω | (K : ℝ) ^ ((4 : ℝ) / 3) ≤ (SK K ω) ^ 2} := fun ω hω ↦ by
        have hsq := pow_le_pow_left₀ (Real.rpow_pos_of_pos hK_pos _).le hω.le 2
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
          show ((2 : ℝ) / 3) * (2 : ℕ) = 4 / 3 by norm_num] at hsq
      have hreal_le : P.real {ω | (K : ℝ) ^ ((2 : ℝ) / 3) < SK K ω} ≤
          4 * C / (K : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [le_div_iff₀ hε_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le).trans
          ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hSK_props K).1 _).trans (hSK_props K).2)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hreal_le
  have hE_sum : (∑' K : ℕ, P (E K)) ≠ ⊤ := by
    have hsum_r : Summable (fun K : ℕ ↦ 4 * C / (K : ℝ) ^ ((4 : ℝ) / 3)) := by
      simpa only [mul_one_div] using
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < (4 : ℝ) / 3)).mul_left (4 * C)
    have hle : (∑' K : ℕ, P (E K)) ≤
        ENNReal.ofReal (∑' K : ℕ, 4 * C / (K : ℝ) ^ ((4 : ℝ) / 3)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun K ↦ div_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg K) _)) hsum_r]
      exact tsum_le_tsum hE_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [h_disc, ae_eventually_notMem hE_sum, hc] with ω hω_disc hω_bc hω_cont
  have hbound_ev : ∀ᶠ t : ℝ in atTop, ‖t⁻¹ * R t.toNNReal ω‖ ≤
      ((⌊t⌋₊ : ℝ)) ^ (-(1 : ℝ) / 3) + |((⌊t⌋₊ : ℝ))⁻¹ * R (⌊t⌋₊ : ℝ≥0) ω| := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ne_atTop 0),
      tendsto_nat_floor_atTop.eventually hω_bc] with t ht hfl0 hnotE
    have ht0 : 0 < t := by linarith
    have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfl0)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have hSK_le : SK ⌊t⌋₊ ω ≤ (⌊t⌋₊ : ℝ) ^ ((2 : ℝ) / 3) := by
      simpa only [E, hfl0, ite_false, Set.mem_ofPred_eq, not_lt] using hnotE
    let u : ℝ≥0 := (t - (⌊t⌋₊ : ℝ)).toNNReal
    have hu_mem : u ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨zero_le, by
      change (u : ℝ) ≤ 1; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hfl_le)]
      linarith [Nat.lt_floor_add_one t]⟩
    have hu_eq : (⌊t⌋₊ : ℝ≥0) + u = t.toNNReal := by
      ext
      simp only [u, NNReal.coe_add, NNReal.coe_natCast, Real.coe_toNNReal _ (sub_nonneg.mpr hfl_le),
        Real.coe_toNNReal _ ht0.le]; ring
    have hdiff_le : |R t.toNNReal ω - R (⌊t⌋₊ : ℝ≥0) ω| ≤ (⌊t⌋₊ : ℝ) ^ ((2 : ℝ) / 3) := by
      have hcont_u : Continuous (fun v : ℝ≥0 ↦ |R ((⌊t⌋₊ : ℝ≥0) + v) ω - R (⌊t⌋₊ : ℝ≥0) ω|) :=
        ((hω_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs
      rw [← hu_eq]
      exact (le_csSup (isCompact_Icc.image hcont_u).bddAbove ⟨u, hu_mem, rfl⟩).trans hSK_le
    have hrpow : ((⌊t⌋₊ : ℝ))⁻¹ * (⌊t⌋₊ : ℝ) ^ ((2 : ℝ) / 3) = (⌊t⌋₊ : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one (⌊t⌋₊ : ℝ), ← Real.rpow_add hfl_pos]; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht0]
    calc t⁻¹ * |R t.toNNReal ω|
        ≤ ((⌊t⌋₊ : ℝ))⁻¹ * |R t.toNNReal ω| :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hfl_pos hfl_le) (abs_nonneg _)
      _ ≤ ((⌊t⌋₊ : ℝ))⁻¹ * (|R t.toNNReal ω - R (⌊t⌋₊ : ℝ≥0) ω| + |R (⌊t⌋₊ : ℝ≥0) ω|) := by
          gcongr
          simpa only [sub_add_cancel] using
            abs_add_le (R t.toNNReal ω - R (⌊t⌋₊ : ℝ≥0) ω) (R (⌊t⌋₊ : ℝ≥0) ω)
      _ = ((⌊t⌋₊ : ℝ))⁻¹ * |R t.toNNReal ω - R (⌊t⌋₊ : ℝ≥0) ω| +
            |((⌊t⌋₊ : ℝ))⁻¹ * R (⌊t⌋₊ : ℝ≥0) ω| := by
          rw [mul_add, abs_mul, abs_inv, abs_of_pos hfl_pos]
      _ ≤ (⌊t⌋₊ : ℝ) ^ (-(1 : ℝ) / 3) + |((⌊t⌋₊ : ℝ))⁻¹ * R (⌊t⌋₊ : ℝ≥0) ω| := by
          rw [← hrpow]; gcongr
  have h1 : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ)) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)
    exact hpow.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  have h2 : Tendsto (fun t : ℝ ↦ |((⌊t⌋₊ : ℝ))⁻¹ * R (⌊t⌋₊ : ℝ≥0) ω|) atTop (𝓝 0) := by
    have h2' : Tendsto (fun K : ℕ ↦ |((K : ℝ))⁻¹ * R (K : ℝ≥0) ω|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hω_disc.abs
    exact h2'.comp tendsto_nat_floor_atTop
  exact squeeze_zero_norm' hbound_ev (by simpa only [add_zero] using h1.add h2)

end MartingaleSLLN

end Papers.arxiv_2409_12102
