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

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2405_05056.EquilibriumDefs
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Existence, Uniqueness, and Compact Support of the Multi-Trace Equilibrium Measure

This module proves existence, uniqueness, and compact support of the minimizing probability
measure for the multi-trace logarithmic-repulsion energy functional
(`thm:equilibrium_measure_exists`) of Khalkhali, Pagliaroli, and Verhoeven,
*Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard Lean
axioms.

## Main declarations

* `minEnergy_lt_top`, `minEnergy_ne_bot`: finiteness of the minimum multi-trace energy.
* `lowerSemicontinuous_multiTraceEnergy`, `isTightMeasureSet_sublevel_multiTraceEnergy`,
  `isCompact_sublevel_multiTraceEnergy`: weak lower semicontinuity, tightness, and compactness of
  energy sublevel sets.
* `isCompact_support_of_isMinimizer`: compact support of every energy minimizer via binomial
  expansion of product measures and coercive tail truncation.
* `equilibrium_measure_exists_unique`, `equilibriumMeasure`,
  `isCompact_support_equilibriumMeasure`: existence, uniqueness, and compact support of the
  equilibrium probability measure.

## Source correspondence

* Theorem `thm:equilibrium_measure_exists` (`main.tex`,
  lines 456–462).

## Formalization notes

* Positivity `0 < β` and arity `2 ≤ k` are recorded explicitly in
  `MultiTraceInteractionAssumptions` (see `Papers/arxiv-2405.05056/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Product Marginals and Vandermonde Pair Integrals -/

section ProductMarginals

/-- A product power `μ^{⊗ k}` (`2 ≤ k`) assigns zero measure to `diagonalPairSet k` if and only
if `μ.prod μ` assigns zero measure to the pair diagonal `{p | p.1 = p.2}`. -/
theorem pi_diagonalPairSet_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : Fin k ↦ μ) (diagonalPairSet k) = 0 ↔
      (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hd_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  constructor
  · intro h0
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [i₀, i₁] at this; omega
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) hne
    rw [← hmp.measure_preimage hd_meas.nullMeasurableSet]
    exact measure_mono_null (fun x hx ↦ mem_diagonalPairSet_iff.mpr ⟨i₀, i₁, hne, hx⟩) h0
  · intro hpair
    have hcov : diagonalPairSet k ⊆
        ⋃ i : Fin k, ⋃ j : Fin k,
          if i ≠ j then {x : Fin k → ℝ | x i = x j} else ∅ := by
      intro x hx
      rcases mem_diagonalPairSet_iff.mp hx with ⟨i, j, hij, heq⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, by simpa [hij] using heq⟩⟩
    refine measure_mono_null hcov
      (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) hij
      exact (hmp.measure_preimage hd_meas.nullMeasurableSet).trans hpair

private theorem uVdm_pair_integrable_and_integral (β : ℝ) (μ : Measure ℝ)
    (hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hlog : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ)) :
    Integrable (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) (μ.prod μ) ∧
      ∫ p : ℝ × ℝ, uVdm β ![p.1, p.2] ∂(μ.prod μ) =
        (β / 2) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ) := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 :=
    ae_iff.mpr (by convert hdiag using 2; ext p; simp)
  have hcongr : (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) =ᵐ[μ.prod μ]
      fun p ↦ (β / 2) * Real.log |p.1 - p.2| := by
    filter_upwards [hae] with p hp
    have hne : (![p.1, p.2] : Fin 2 → ℝ) 0 ≠ (![p.1, p.2] : Fin 2 → ℝ) 1 := hp
    simpa using uVdm_eq_half_log_abs (β := β) hne
  exact ⟨(hlog.const_mul (β / 2)).congr hcongr.symm,
    (integral_congr_ae hcongr).trans (integral_const_mul _ _)⟩

/-- Off-diagonal integrability of `permAvg 2 k (uVdm β)` under `μ^{⊗ k}` from pair integrability
of `Real.log |p.1 - p.2|` under `μ.prod μ`. -/
theorem integrable_permAvg_uVdm_of_log_abs (β : ℝ) {k : ℕ} (_hk : 2 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hlog : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ)) :
    Integrable (permAvg 2 k (uVdm β)) (Measure.pi fun _ : Fin k ↦ μ) := by
  have hu_pair := (uVdm_pair_integrable_and_integral β μ hdiag hlog).1
  rw [show permAvg 2 k (uVdm β) = fun x : Fin k → ℝ ↦
      ((Nat.descFactorial k 2 : ℕ) : ℝ)⁻¹ * ∑ ι : Fin 2 ↪ Fin k, uVdm β (x ∘ ι) by
    ext x; exact permAvg_apply 2 k (uVdm β) x]
  refine (integrable_finsetSum _ fun ι _ ↦ ?_).const_mul _
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) h01
  refine (hmp.integrable_comp_of_integrable hu_pair).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]; congr 1; ext j; fin_cases j <;> rfl

/-- Exact reduction of `∫ permAvg 2 k (uVdm β) dμ^{⊗ k}` to `(β / 2) * ∫ log |x - y| d(μ × μ)`. -/
theorem integral_permAvg_uVdm (β : ℝ) {k : ℕ} (hk : 2 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hlog : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μ.prod μ)) :
    ∫ x : Fin k → ℝ, permAvg 2 k (uVdm β) x ∂(Measure.pi fun _ : Fin k ↦ μ) =
      (β / 2) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ) := by
  rcases uVdm_pair_integrable_and_integral β μ hdiag hlog with ⟨hu_pair, hu_int_eq⟩
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  have hterm : ∀ ι : Fin 2 ↪ Fin k,
      Integrable (fun x : Fin k → ℝ ↦ uVdm β (x ∘ ι)) μk ∧
        ∫ x : Fin k → ℝ, uVdm β (x ∘ ι) ∂μk =
          (β / 2) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2| ∂(μ.prod μ) := fun ι ↦ by
    have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) h01
    have hfun : (fun x : Fin k → ℝ ↦ uVdm β (x ∘ ι)) =
        (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) ∘ (fun x : Fin k → ℝ ↦ (x (ι 0), x (ι 1))) := by
      ext x; dsimp only [Function.comp_def]; congr 1; ext j; fin_cases j <;> rfl
    rw [hfun]
    refine ⟨hmp.integrable_comp_of_integrable hu_pair, ?_⟩
    have hu_asm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2])
        (μk.map fun x : Fin k → ℝ ↦ (x (ι 0), x (ι 1))) := by
      rw [hmp.map_eq]; exact hu_pair.aestronglyMeasurable
    rw [← hu_int_eq, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hu_asm]
    rfl
  rw [show (permAvg 2 k (uVdm β)) = fun x : Fin k → ℝ ↦
      ((Nat.descFactorial k 2 : ℕ) : ℝ)⁻¹ * ∑ ι : Fin 2 ↪ Fin k, uVdm β (x ∘ ι) by
    ext x; exact permAvg_apply 2 k (uVdm β) x]
  rw [integral_const_mul, integral_finsetSum _ fun ι _ ↦ (hterm ι).1]
  simp_rw [(hterm _).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'), one_mul]

/-- Any continuous function `F : (Fin k → ℝ) → ℝ` is integrable under `μ^{⊗ k}` when `μ` assigns
zero mass outside a compact interval `[-R, R]`. -/
private theorem integrable_pi_of_continuous_of_compl_Icc_eq_zero {k : ℕ}
    {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : μ (Set.Icc (-R) R)ᶜ = 0) :
    Integrable F (Measure.pi fun _ : Fin k ↦ μ) := by
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-R) R
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := K) hF.continuousOn
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  have hcompl : μk Kᶜ = 0 := by
    have hsub : Kᶜ ⊆ ⋃ i : Fin k, Function.eval i ⁻¹' (Set.Icc (-R) R)ᶜ := by
      intro x hx
      simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
        not_forall] at hx
      rcases hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    exact ((measurePreserving_eval (fun _ : Fin k ↦ μ) i).measure_preimage
      measurableSet_Icc.compl.nullMeasurableSet).trans hR
  exact Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    ((ae_iff.mpr hcompl).mono fun x hx ↦ hC x hx)

/-- Uniform probability measure on `[0, 1]` has finite multi-trace energy for any continuous
interaction `U`. -/
theorem exists_multiTraceEnergy_lt_top (β : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {U : (Fin k → ℝ) → ℝ} (hU : Continuous U) :
    ∃ μ₀ : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ₀ < ⊤ := by
  have hw := MeasureTheory.integral_neg_log_unitInterval_witness
  dsimp only at hw
  rcases hw with ⟨hprob, _, _, _, _, hlog_abs, _, _, _⟩
  let μm : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ₀ : ProbabilityMeasure ℝ := ⟨μm, hprob⟩
  refine ⟨μ₀, ?_⟩
  have hsing : ∀ x : ℝ, μm {x} = 0 := fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  have hdiag_pair : (μm.prod μm) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply_symm hd]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hd).aemeasurable).mpr ?_
    refine Eventually.of_forall fun y ↦ ?_
    have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
    dsimp only; rw [hpre, hsing y]; rfl
  have hdiag_pi : Measure.pi (fun _ : Fin k ↦ (μ₀ : Measure ℝ)) (diagonalPairSet k) = 0 :=
    (pi_diagonalPairSet_eq_zero_iff hk μm).mpr hdiag_pair
  have hIcc : μm (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have hemp : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h0 hx1
      linarith [h1 (by linarith [h0])]
    rw [hemp, measure_empty]
  rw [multiTraceEnergy_eq_integral μ₀ (Or.inr hdiag_pi)
    (integrable_pi_of_continuous_of_compl_Icc_eq_zero hU μm hIcc)
    (integrable_permAvg_uVdm_of_log_abs β hk μm hdiag_pair hlog_abs)]
  exact EReal.coe_lt_top _

theorem minEnergy_lt_top {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    minEnergy β k U < ⊤ := by
  obtain ⟨μ₀, hμ₀⟩ := exists_multiTraceEnergy_lt_top β h.k_ge_two h.continuous_U
  exact (minEnergy_le β k U μ₀).trans_lt hμ₀

theorem minEnergy_ne_top {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    minEnergy β k U ≠ ⊤ :=
  (minEnergy_lt_top h).ne

theorem minEnergy_ne_bot {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    minEnergy β k U ≠ ⊥ := by
  obtain ⟨b, hb⟩ := h.exists_lower_bound
  have hle : (b : EReal) ≤ minEnergy β k U :=
    le_minEnergy fun μ ↦ le_multiTraceEnergy h.continuous_U.measurable μ hb
  intro hbot; rw [hbot] at hle; exact absurd hle (by simp)

end ProductMarginals

/-! ## Weak Lower Semicontinuity, Tightness, and Existence of a Minimizer -/

section Existence

private theorem exists_joint_lower_bound {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ∃ b : ℝ, (∀ t : ℝ, b ≤ h.u t - (β / 2) * Real.log (1 + t ^ 2)) ∧
      (∀ x : Fin k → ℝ, (b : EReal) ≤ energyIntegrand β k U x) := by
  have hk2 := h.k_ge_two
  obtain ⟨b, hb_u⟩ := exists_lower_bound_sub_log h.β_pos.le h.continuous_u h.tendsto_u_sub_log
  refine ⟨b, hb_u, fun x ↦ ?_⟩
  by_cases hx : x ∈ diagonalPairSet k
  · rw [energyIntegrand_of_mem_diagonal hk2 U hx]; exact le_top
  · rw [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff]
    refine le_trans ?_ (sub_permAvg_uVdm_ge h.β_pos.le hk2 h.U_ge_u hx)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (k : ℝ) * b ≤ ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb_u (x i)
    calc b = (k : ℝ)⁻¹ * ((k : ℝ) * b) := by field_simp [hk0]
      _ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem ereal_ennreal_add_le_coe_iff {s : ℝ≥0∞} {b r : ℝ} (hbr : b ≤ r) :
    (s : EReal) + (b : EReal) ≤ (r : EReal) ↔ s ≤ ENNReal.ofReal (r - b) := by
  constructor
  · intro hle
    by_cases htop : s = ⊤
    · rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)] at hle
      exact absurd hle (not_le.mpr (EReal.coe_lt_top r))
    · have hE : (s : EReal) = (s.toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hE, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro hle
    have htop : s ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hE : (s : EReal) = (s.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hE, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbr)] at hreal
    linarith

/-- The shifted `ℝ≥0∞` multi-trace integrand `(energyIntegrand β k U x - b).toENNReal` is lower
semicontinuous on `Fin k → ℝ` whenever `0 < β`, `2 ≤ k`, and `U` is continuous. -/
theorem lowerSemicontinuous_shiftedEnergyIntegrand {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 2 ≤ k)
    {U : (Fin k → ℝ) → ℝ} (hU : Continuous U) (b : ℝ) :
    LowerSemicontinuous fun x : Fin k → ℝ ↦ (energyIntegrand β k U x - (b : EReal)).toENNReal := by
  rw [lowerSemicontinuous_iff]
  intro x₀
  by_cases hx₀ : x₀ ∈ diagonalPairSet k
  · rw [lowerSemicontinuousAt_iff]
    intro y hy
    rw [energyIntegrand_of_mem_diagonal hk U hx₀] at hy
    have hy_top : y < ⊤ := hy.trans_le le_top
    let M : ℝ := y.toReal + 1
    have hyM : y < ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hy_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [ENNReal.toReal_nonneg (a := y)])
    rcases mem_diagonalPairSet_iff.mp hx₀ with ⟨i₀, j₀, hij₀, heq₀⟩
    let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    have hp₀ : (i₀, j₀) ∈ S := by simp [S, hij₀]
    let B : ℝ := ‖x₀‖ + 1
    let C_pair : ℝ := (β / 2) * Real.log (1 + B ^ 2)
    let N_pairs : ℝ := ((k * (k - 1) : ℕ) : ℝ)
    have hNp_pos : 0 < N_pairs := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    let L : ℝ := (4 / β) * (N_pairs * (M + b - (U x₀ - 1)) + (S.erase (i₀, j₀)).card * C_pair)
    let r : ℝ := min 1 (Real.exp (-L / 2) / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos,
      hU.continuousAt.eventually (lt_mem_nhds (by linarith : U x₀ - 1 < U x₀))] with x hx_b hxU
    by_cases hx_diag : x ∈ diagonalPairSet k
    · rw [energyIntegrand_of_mem_diagonal hk U hx_diag]; simpa using hy_top
    · refine hyM.trans_le ?_
      rw [energyIntegrand_of_not_mem_diagonal U hx_diag, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinj : Function.Injective x := not_mem_diagonalPairSet_iff_injective.mp hx_diag
      have hdist : ∀ i : Fin k, |x i - x₀ i| < r := fun i ↦ by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (x - x₀) i).trans_lt (Metric.mem_ball.mp hx_b)
      have hx_norm : ∀ i : Fin k, |x i| ≤ B := fun i ↦ by
        have hx0_i : |x₀ i| ≤ ‖x₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ i
        have htri : |x i| ≤ |x i - x₀ i| + |x₀ i| := by
          simpa using abs_add_le (x i - x₀ i) (x₀ i)
        linarith [hdist i, min_le_left 1 (Real.exp (-L / 2) / 2)]
      have hpair_other : ∀ p ∈ S.erase (i₀, j₀), uVdm β ![x p.1, x p.2] ≤ C_pair := fun p hp ↦ by
        have hp_ne : (![x p.1, x p.2] : Fin 2 → ℝ) 0 ≠ (![x p.1, x p.2] : Fin 2 → ℝ) 1 := by
          simpa using hinj.ne (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
        have hu := uVdm_le_log_one_add_sq hβ.le hp_ne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu
        have hB1 : (x p.1) ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < B)]; exact hx_norm p.1)
        have hB2 : (x p.2) ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < B)]; exact hx_norm p.2)
        have hl1 := Real.log_le_log (by positivity) (by linarith : 1 + (x p.1) ^ 2 ≤ 1 + B ^ 2)
        have hl2 := Real.log_le_log (by positivity) (by linarith : 1 + (x p.2) ^ 2 ≤ 1 + B ^ 2)
        dsimp [C_pair]; nlinarith
      have hp0_bound : uVdm β ![x i₀, x j₀] ≤ -(β / 4) * L := by
        have htri : |x i₀ - x j₀| ≤ |x i₀ - x₀ i₀| + |x j₀ - x₀ j₀| := by
          calc |x i₀ - x j₀| = |(x i₀ - x₀ i₀) - (x j₀ - x₀ j₀)| := by rw [heq₀]; ring_nf
            _ ≤ |x i₀ - x₀ i₀| + |x j₀ - x₀ j₀| := abs_sub _ _
        have hdiff_abs : |x i₀ - x j₀| ≤ Real.exp (-L / 2) := by
          linarith [hdist i₀, hdist j₀, min_le_right 1 (Real.exp (-L / 2) / 2)]
        have hsq_le : (x i₀ - x j₀) ^ 2 ≤ Real.exp (-L) := by
          calc (x i₀ - x j₀) ^ 2 = |x i₀ - x j₀| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.exp (-L / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
            _ = Real.exp (-L) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hlog_le : Real.log ((x i₀ - x j₀) ^ 2) ≤ -L := by
          simpa [Real.log_exp] using
            Real.log_le_log (sq_pos_of_ne_zero (sub_ne_zero.mpr (hinj.ne hij₀))) hsq_le
        rw [uVdm_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
      have hsum_le : ∑ p ∈ S, uVdm β ![x p.1, x p.2] ≤
          -N_pairs * (M + b - (U x₀ - 1)) := by
        rw [← Finset.add_sum_erase S _ hp₀]
        have hrest : ∑ p ∈ S.erase (i₀, j₀), uVdm β ![x p.1, x p.2] ≤
            (S.erase (i₀, j₀)).card * C_pair :=
          (Finset.sum_le_sum hpair_other).trans_eq (by simp [nsmul_eq_mul])
        have hL_eq : -(β / 4) * L + (S.erase (i₀, j₀)).card * C_pair =
            -N_pairs * (M + b - (U x₀ - 1)) := by
          dsimp [L]; field_simp [hβ.ne']; ring
        linarith
      have hperm_le : permAvg 2 k (uVdm β) x ≤ U x₀ - 1 - M - b := by
        rw [permAvg_two_apply]
        calc N_pairs⁻¹ * ∑ p ∈ S, uVdm β ![x p.1, x p.2]
            ≤ N_pairs⁻¹ * (-N_pairs * (M + b - (U x₀ - 1))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = U x₀ - 1 - M - b := by field_simp [hNp_pos.ne']; ring
      linarith
  · have hopen : (diagonalPairSet k)ᶜ ∈ 𝓝 x₀ :=
      (isClosed_diagonalPairSet k).isOpen_compl.mem_nhds hx₀
    have hinj₀ : Function.Injective x₀ := not_mem_diagonalPairSet_iff_injective.mp hx₀
    have hcont_perm : ContinuousAt (permAvg 2 k (uVdm β)) x₀ := by
      rw [show permAvg 2 k (uVdm β) = fun x : Fin k → ℝ ↦
          ((Nat.descFactorial k 2 : ℕ) : ℝ)⁻¹ * ∑ ι : Fin 2 ↪ Fin k, uVdm β (x ∘ ι) by
        ext x; exact permAvg_apply 2 k (uVdm β) x]
      refine ContinuousAt.mul continuousAt_const ?_
      change Tendsto (fun x : Fin k → ℝ ↦ ∑ ι : Fin 2 ↪ Fin k, uVdm β (x ∘ ι)) (𝓝 x₀)
        (𝓝 (∑ ι : Fin 2 ↪ Fin k, uVdm β (x₀ ∘ ι)))
      refine tendsto_finsetSum Finset.univ fun ι _ ↦ ?_
      have hne : x₀ (ι 0) - x₀ (ι 1) ≠ 0 :=
        sub_ne_zero.mpr (hinj₀.ne (ι.injective.ne (by decide : (0 : Fin 2) ≠ 1)))
      have hsq_cont : ContinuousAt (fun x : Fin k → ℝ ↦ (x (ι 0) - x (ι 1)) ^ 2) x₀ :=
        Continuous.continuousAt (by fun_prop)
      simp only [uVdm_apply]
      exact ((continuousAt_const : ContinuousAt (fun _ : Fin k → ℝ ↦ β / 4) x₀).fun_mul
        (hsq_cont.log (sq_pos_of_ne_zero hne).ne')).tendsto
    have hcont_real : ContinuousAt
        (fun x : Fin k → ℝ ↦ ENNReal.ofReal (U x - permAvg 2 k (uVdm β) x - b)) x₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((hU.continuousAt.sub hcont_perm).sub continuousAt_const)
    have hcongr : (fun x : Fin k → ℝ ↦ (energyIntegrand β k U x - (b : EReal)).toENNReal) =ᶠ[𝓝 x₀]
        fun x : Fin k → ℝ ↦ ENNReal.ofReal (U x - permAvg 2 k (uVdm β) x - b) := by
      filter_upwards [hopen] with x hx
      rw [energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    exact (hcont_real.congr hcongr.symm).lowerSemicontinuousAt

private theorem lowerSemicontinuous_lintegral_shiftedEnergy {β : ℝ} (hβ : 0 < β) {k : ℕ}
    (hk : 2 ≤ k) {U : (Fin k → ℝ) → ℝ} (hU : Continuous U) (b : ℝ) :
    LowerSemicontinuous fun μ : ProbabilityMeasure ℝ ↦
      ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) := by
  have hlsc := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
    (lowerSemicontinuous_shiftedEnergyIntegrand hβ hk hU b)
  have hcont_pi : Continuous (fun μ : ProbabilityMeasure ℝ ↦
      ProbabilityMeasure.pi (fun _ : Fin k ↦ μ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id)
  have heq : (fun μ : ProbabilityMeasure ℝ ↦
        ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
          ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))) =
      (fun ν : ProbabilityMeasure (Fin k → ℝ) ↦
        ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
          ∂(ν : Measure (Fin k → ℝ))) ∘
        (fun μ : ProbabilityMeasure ℝ ↦ ProbabilityMeasure.pi (fun _ : Fin k ↦ μ)) := by
    ext μ; simp [ProbabilityMeasure.toMeasure_pi]
  rw [heq]
  exact hlsc.comp hcont_pi

/-- Weak lower semicontinuity of `multiTraceEnergy β k U` on `ProbabilityMeasure ℝ`. -/
theorem lowerSemicontinuous_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    LowerSemicontinuous (multiTraceEnergy β k U) := by
  obtain ⟨b, _, hb⟩ := exists_joint_lower_bound h
  let F : ProbabilityMeasure ℝ → ℝ≥0∞ := fun μ ↦
    ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
      ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))
  have hF : LowerSemicontinuous F :=
    lowerSemicontinuous_lintegral_shiftedEnergy h.β_pos h.k_ge_two h.continuous_U b
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hyb : y < (b : EReal)
  · have hemp : multiTraceEnergy β k U ⁻¹' Set.Iic y = ∅ := by
      ext μ
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hyb.trans_le (le_multiTraceEnergy h.continuous_U.measurable μ hb)
    rw [hemp]; exact isClosed_empty
  · have hby : (b : EReal) ≤ y := not_lt.mp hyb
    induction y using EReal.rec with
    | bot => exact absurd hby (by simp)
    | top =>
        have huniv : multiTraceEnergy β k U ⁻¹' Set.Iic ⊤ = Set.univ := by ext μ; simp
        rw [huniv]; exact isClosed_univ
    | coe r =>
        have hbr : b ≤ r := EReal.coe_le_coe_iff.mp hby
        have hset : multiTraceEnergy β k U ⁻¹' Set.Iic (r : EReal) =
            F ⁻¹' Set.Iic (ENNReal.ofReal (r - b)) := by
          ext μ
          simp only [Set.mem_preimage, Set.mem_Iic]
          rw [multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable μ hb]
          exact ereal_ennreal_add_le_coe_iff hbr
        rw [hset]
        exact hF.isClosed_preimage (ENNReal.ofReal (r - b))

/-- Along any weakly convergent family of probability measures, `multiTraceEnergy` can only drop
in the limit. -/
theorem le_liminf_multiTraceEnergy_of_tendsto {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U)
    {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs L (𝓝 μ)) :
    multiTraceEnergy β k U μ ≤ liminf (fun i ↦ multiTraceEnergy β k U (μs i)) L := by
  refine ((lowerSemicontinuous_multiTraceEnergy h).le_liminf μ).trans ?_
  simpa [Function.comp_def] using htend.liminf_le_liminf_comp (u := multiTraceEnergy β k U)

private theorem lintegral_sub_log_le_shiftedEnergy {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 2 ≤ k)
    {U : (Fin k → ℝ) → ℝ} {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hUu : ∀ (i : Fin k) (x : Fin k → ℝ), u (x i) ≤ U x) {b : ℝ}
    (hb : ∀ t : ℝ, b ≤ u t - (β / 2) * Real.log (1 + t ^ 2)) (μ : ProbabilityMeasure ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (u t - (β / 2) * Real.log (1 + t ^ 2) - b) ∂(μ : Measure ℝ) ≤
      ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) := by
  let w : ℝ → ℝ := fun t ↦ u t - (β / 2) * Real.log (1 + t ^ 2) - b
  have hw_nn : ∀ t : ℝ, 0 ≤ w t := fun t ↦ sub_nonneg.mpr (hb t)
  have hw_meas : Measurable w :=
    (hu_meas.sub (measurable_const.mul (Real.measurable_log.comp (by fun_prop)))).sub
      measurable_const
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
  have hpt : ∀ x : Fin k → ℝ,
      ENNReal.ofReal ((k : ℝ)⁻¹) * ∑ i : Fin k, ENNReal.ofReal (w (x i)) ≤
        (energyIntegrand β k U x - (b : EReal)).toENNReal := fun x ↦ by
    by_cases hx : x ∈ diagonalPairSet k
    · rw [energyIntegrand_of_mem_diagonal hk U hx]; simp
    · rw [energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn (x i),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge := sub_permAvg_uVdm_ge hβ hk hUu hx
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have havg : (k : ℝ)⁻¹ * ∑ i : Fin k, w (x i) =
          (k : ℝ)⁻¹ * ∑ i : Fin k, (u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) - b := by
        dsimp [w]
        rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
      linarith
  have hm_sum : Measurable (fun x : Fin k → ℝ ↦ ∑ i : Fin k, ENNReal.ofReal (w (x i))) :=
    Finset.measurable_sum _ fun i _ ↦ hw_meas.ennreal_ofReal.comp (measurable_pi_apply i)
  have h_eq : ∫⁻ t : ℝ, ENNReal.ofReal (w t) ∂(μ : Measure ℝ) =
      ∫⁻ x : Fin k → ℝ,
        (ENNReal.ofReal ((k : ℝ)⁻¹) * ∑ i : Fin k, ENNReal.ofReal (w (x i))) ∂μk := by
    rw [lintegral_const_mul _ hm_sum,
      lintegral_finsetSum Finset.univ
        (f := fun i (x : Fin k → ℝ) ↦ ENNReal.ofReal (w (x i)))
        fun i _ ↦ hw_meas.ennreal_ofReal.comp (measurable_pi_apply i)]
    have hcoord : ∀ i : Fin k, ∫⁻ x : Fin k → ℝ, ENNReal.ofReal (w (x i)) ∂μk =
        ∫⁻ t : ℝ, ENNReal.ofReal (w t) ∂(μ : Measure ℝ) := fun i ↦
      (measurePreserving_eval (fun _ : Fin k ↦ (μ : Measure ℝ)) i).lintegral_comp
        (f := fun t ↦ ENNReal.ofReal (w t)) hw_meas.ennreal_ofReal
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ENNReal.ofReal ((k : ℝ)⁻¹) * (k : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hk0, ENNReal.ofReal_one]
    rw [h1, one_mul]
  exact h_eq.trans_le (lintegral_mono hpt)

private theorem tendsto_u_sub_beta_log_cocompact {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Tendsto (fun x : ℝ ↦ h.u x - (β / 2) * Real.log (1 + x ^ 2)) (cocompact ℝ) atTop := by
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_) h.tendsto_u_sub_log
  have hlog : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by linarith [sq_nonneg x])
  have hmax : β / 2 ≤ max β 2 / 2 := div_le_div_of_nonneg_right (le_max_left β 2) (by norm_num)
  nlinarith

/-- Every finite sublevel set `{μ | multiTraceEnergy β k U μ ≤ M}` is tight. -/
theorem isTightMeasureSet_sublevel_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (M : ℝ) :
    IsTightMeasureSet
      {(μ : Measure ℝ) |
        μ ∈ {μ : ProbabilityMeasure ℝ | multiTraceEnergy β k U μ ≤ (M : EReal)}} := by
  obtain ⟨b, hb_u, hb_E⟩ := exists_joint_lower_bound h
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨∅, isCompact_empty, fun _ _ ↦ by rw [hε_top]; exact le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let C : ℝ := max (M - b) 0
    let L : ℝ := C / ε.toReal + 1
    have hL_pos : 0 < L := by positivity
    have htend : Tendsto (fun t : ℝ ↦ h.u t - (β / 2) * Real.log (1 + t ^ 2) - b)
        (cocompact ℝ) atTop :=
      (tendsto_u_sub_beta_log_cocompact h).atTop_add tendsto_const_nhds
    rw [cocompact_eq_atBot_atTop, tendsto_sup] at htend
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp
      (htend.1.eventually (Filter.eventually_ge_atTop L))
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      (htend.2.eventually (Filter.eventually_ge_atTop L))
    let R : ℝ := max 0 (max (-R₁) R₂)
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨μ, hμM, rfl⟩
    simp only [Set.mem_ofPred_eq] at hμM
    have hCb : b ≤ b + C := by linarith [le_max_right (M - b) 0]
    have hμMC : multiTraceEnergy β k U μ ≤ ((b + C : ℝ) : EReal) :=
      hμM.trans (EReal.coe_le_coe_iff.mpr (by linarith [le_max_left (M - b) 0]))
    rw [multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable μ hb_E,
      ereal_ennreal_add_le_coe_iff hCb, add_sub_cancel_left] at hμMC
    have hmom := (lintegral_sub_log_le_shiftedEnergy h.β_pos.le h.k_ge_two
      h.continuous_u.measurable h.U_ge_u hb_u μ).trans hμMC
    have hmarkov : ENNReal.ofReal L * (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤ ENNReal.ofReal C := by
      calc ENNReal.ofReal L * (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ
          = ∫⁻ _ in (Set.Icc (-R) R)ᶜ, ENNReal.ofReal L ∂(μ : Measure ℝ) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in (Set.Icc (-R) R)ᶜ,
              ENNReal.ofReal (h.u t - (β / 2) * Real.log (1 + t ^ 2) - b) ∂(μ : Measure ℝ) := by
            refine setLIntegral_mono' measurableSet_Icc.compl fun t ht ↦
              ENNReal.ofReal_le_ofReal ?_
            rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with hlt | hgt
            · exact hR₁ t (by linarith [le_max_left (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])
            · exact hR₂ t (by linarith [le_max_right (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])
        _ ≤ ∫⁻ t, ENNReal.ofReal (h.u t - (β / 2) * Real.log (1 + t ^ 2) - b) ∂(μ : Measure ℝ) :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal C := hmom
    have hdiv : (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤ ENNReal.ofReal C / ENNReal.ofReal L :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hL_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hL_pos, ← ENNReal.ofReal_toReal hε_top]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL_pos).mpr ?_)
    have h1 : ε.toReal * L = C + ε.toReal := by dsimp [L]; field_simp [hε_pos.ne']
    linarith

/-- Every finite sublevel set `{μ | multiTraceEnergy β k U μ ≤ M}` is weakly compact in
`ProbabilityMeasure ℝ`. -/
theorem isCompact_sublevel_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (M : ℝ) :
    IsCompact {μ : ProbabilityMeasure ℝ | multiTraceEnergy β k U μ ≤ (M : EReal)} :=
  (isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_sublevel_multiTraceEnergy h M)).of_isClosed_subset
    ((lowerSemicontinuous_multiTraceEnergy h).isClosed_preimage (M : EReal)) subset_closure

/-- Any sequence of probability measures whose multi-trace energies approach `minEnergy β k U` is
tight. -/
theorem isTightMeasureSet_of_tendsto_minEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μs : ℕ → ProbabilityMeasure ℝ}
    (htend : Tendsto (fun n ↦ multiTraceEnergy β k U (μs n)) atTop (𝓝 (minEnergy β k U))) :
    IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure ℝ)) := by
  have hlt : minEnergy β k U < (((minEnergy β k U).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal (minEnergy_ne_top h) (minEnergy_ne_bot h)]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((htend.eventually (gt_mem_nhds hlt)).mono fun _ hn ↦ hn.le)
  let Ttail : Set (Measure ℝ) :=
    {(μ : Measure ℝ) | μ ∈ {μ : ProbabilityMeasure ℝ |
      multiTraceEnergy β k U μ ≤ (((minEnergy β k U).toReal + 1 : ℝ) : EReal)}}
  have htight_tail : IsTightMeasureSet Ttail :=
    isTightMeasureSet_sublevel_multiTraceEnergy h ((minEnergy β k U).toReal + 1)
  let Tinit : Set (Measure ℝ) := (fun n : Fin N₀ ↦ (μs n : Measure ℝ)) '' Set.univ
  have htight_init : IsTightMeasureSet Tinit := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hfin : ∀ i : Fin N₀, ∃ K : Set ℝ, IsCompact K ∧ (μs i : Measure ℝ) Kᶜ ≤ ε := fun i ↦ by
      obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μs i : Measure ℝ))) ε hε
      exact ⟨K, hK, hKε _ rfl⟩
    choose K hK hKε using hfin
    refine ⟨⋃ i : Fin N₀, K i, isCompact_iUnion hK, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact (measure_mono (compl_subset_compl.mpr (subset_iUnion K i))).trans (hKε i)
  refine (htight_init.union htight_tail).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N₀
  · exact Or.inl ⟨⟨n, hn⟩, trivial, rfl⟩
  · exact Or.inr ⟨μs n, hN₀ n (not_lt.mp hn), rfl⟩

/-- Existence of a probability measure minimizing `multiTraceEnergy β k U`. -/
theorem exists_minimizer_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ∃ μ_E : ProbabilityMeasure ℝ,
      ∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ_E ≤ multiTraceEnergy β k U ν := by
  obtain ⟨μ₀, hμ₀_top⟩ := exists_multiTraceEnergy_lt_top β h.k_ge_two h.continuous_U
  obtain ⟨b, _, hb⟩ := exists_joint_lower_bound h
  have hμ₀_bot : multiTraceEnergy β k U μ₀ ≠ ⊥ :=
    multiTraceEnergy_ne_bot h.continuous_U.measurable μ₀ hb
  let M : ℝ := (multiTraceEnergy β k U μ₀).toReal
  have hM_eq : (M : EReal) = multiTraceEnergy β k U μ₀ := EReal.coe_toReal hμ₀_top.ne hμ₀_bot
  let S : Set (ProbabilityMeasure ℝ) :=
    {μ : ProbabilityMeasure ℝ | multiTraceEnergy β k U μ ≤ (M : EReal)}
  obtain ⟨μ_E, hμ_ES, hmin⟩ :=
    ((lowerSemicontinuous_multiTraceEnergy h).lowerSemicontinuousOn S).exists_isMinOn
      ⟨μ₀, hM_eq.symm.le⟩ (isCompact_sublevel_multiTraceEnergy h M)
  refine ⟨μ_E, fun ν ↦ ?_⟩
  by_cases hν : ν ∈ S
  · exact hmin hν
  · simp only [S, Set.mem_ofPred_eq, not_le] at hν
    exact hμ_ES.trans hν.le

end Existence

/-! ## Binomial Product Expansion and Compact Support of Minimizers -/

section CompactSupport

private theorem pi_smul_measure {k : ℕ} (c : Fin k → ℝ≥0∞) (α : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (α i)] (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i : Fin k ↦ c i • α i) = (∏ i : Fin k, c i) • Measure.pi α := by
  let ν : Fin k → Measure ℝ := fun i ↦ c i • α i
  have : ∀ i, IsFiniteMeasure (ν i) := fun i ↦
    ⟨by simp [ν, ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hc i)) (measure_lt_top (α i) _)]⟩
  refine (Measure.pi_eq (μ := ν) fun s _ ↦ ?_)
  simp only [ν, smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]

private theorem pi_add_eq_sum {k : ℕ} (α β : Measure ℝ)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Measure.pi (fun _ : Fin k ↦ α + β) =
      ∑ S : Finset (Fin k), Measure.pi (fun i : Fin k ↦ if i ∈ S then β else α) := by
  let ν : Fin k → Measure ℝ := fun _ ↦ α + β
  have : ∀ i, IsFiniteMeasure (ν i) := fun _ ↦ inferInstance
  have : ∀ (S : Finset (Fin k)) (i : Fin k),
      IsFiniteMeasure (if i ∈ S then β else α) := fun S i ↦ by split_ifs <;> infer_instance
  refine (Measure.pi_eq (μ := ν) fun s _ ↦ ?_)
  simp only [ν, FunLike.coe_sum, Finset.sum_apply, Measure.pi_pi, FunLike.coe_add, Pi.add_apply]
  simp_rw [add_comm (α (s _)) (β (s _))]
  rw [Fintype.prod_add (fun i : Fin k ↦ β (s i)) (fun i : Fin k ↦ α (s i))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hite : ∀ i : Fin k, (if i ∈ S then β else α) (s i) = if i ∈ S then β (s i) else α (s i) :=
    fun i ↦ by split_ifs <;> rfl
  simp_rw [hite]
  rw [Finset.prod_ite, Finset.filter_univ_mem]
  congr 2; ext i; simp

private theorem lintegral_pi_mono :
    ∀ {n : ℕ} (α β : Fin n → Measure ℝ) [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)],
      (∀ i, α i ≤ β i) → ∀ {F : (Fin n → ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ x, F x ∂(Measure.pi α) ≤ ∫⁻ x, F x ∂(Measure.pi β)
  | 0, α, β, _, _, _, F, _ => by
      have hFc : F = fun _ ↦ F Fin.elim0 :=
        funext fun x ↦ congrArg F (funext fun i ↦ Fin.elim0 i)
      rw [hFc, lintegral_const, lintegral_const, Measure.pi_univ, Measure.pi_univ]
      simp
  | n + 1, α, β, _, _, hle, F, hF => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmpα := measurePreserving_piFinSuccAbove α 0
      have hmpβ := measurePreserving_piFinSuccAbove β 0
      let G : ℝ × (Fin n → ℝ) → ℝ≥0∞ := F ∘ e.symm
      have hG : Measurable G := hF.comp e.symm.measurable
      have heq : F = fun x ↦ G (e x) := by ext x; simp [G, e]
      rw [heq]
      change ∫⁻ x, G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0) x)
          ∂(Measure.pi α) ≤
        ∫⁻ x, G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0) x)
          ∂(Measure.pi β)
      rw [hmpα.lintegral_comp hG, hmpβ.lintegral_comp hG,
        lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.aemeasurable]
      have hstep : ∀ a : ℝ,
          ∫⁻ w : Fin n → ℝ, G (a, w) ∂(Measure.pi fun j : Fin n ↦ α (Fin.succAbove 0 j)) ≤
            ∫⁻ w : Fin n → ℝ, G (a, w) ∂(Measure.pi fun j : Fin n ↦ β (Fin.succAbove 0 j)) :=
        fun a ↦ lintegral_pi_mono (fun j ↦ α (Fin.succAbove 0 j))
          (fun j ↦ β (Fin.succAbove 0 j)) (fun _ ↦ hle _) (hG.comp measurable_prodMk_left)
      exact (lintegral_mono hstep).trans (lintegral_mono' (hle 0) le_rfl)

/-- Every probability measure minimizing `multiTraceEnergy β k U` assigns zero mass outside a
compact interval `[-R, R]`. -/
theorem exists_compl_Icc_eq_zero_of_isMinimizer {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ : ProbabilityMeasure ℝ}
    (hmin : ∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) :
    ∃ R : ℝ, 0 ≤ R ∧ (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
  have hk2 := h.k_ge_two
  have hμ_lt_top : multiTraceEnergy β k U μ < ⊤ :=
    (isMinimizer_iff_eq_minEnergy.mp hmin).trans_lt (minEnergy_lt_top h)
  obtain ⟨b, hb_u, hb_E⟩ := exists_joint_lower_bound h
  let g : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦ (energyIntegrand β k U x - (b : EReal)).toENNReal
  have hg_meas : Measurable g :=
    ((measurable_energyIntegrand h.continuous_U.measurable).sub_const _).ereal_toENNReal
  let I_μ : ℝ≥0∞ := ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))
  have hI_lt_top : I_μ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have heq := multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable μ hb_E
    change multiTraceEnergy β k U μ = (I_μ : EReal) + (b : EReal) at heq
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)] at heq
    exact hμ_lt_top.ne heq
  have hunion : (⋃ n : ℕ, Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨⌈|t|⌉₊, by linarith [neg_abs_le t, Nat.le_ceil |t|],
      by linarith [le_abs_self t, Nat.le_ceil |t|]⟩
  have hmono_Icc : Monotone (fun n : ℕ ↦ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) :=
    fun _ _ hn _ ht ↦ ⟨by linarith [ht.1, (Nat.cast_le.mpr hn : (_ : ℝ) ≤ _)],
      by linarith [ht.2, (Nat.cast_le.mpr hn : (_ : ℝ) ≤ _)]⟩
  have htend_Icc := MeasureTheory.tendsto_measure_iUnion_atTop hmono_Icc (μ := (μ : Measure ℝ))
  rw [hunion, measure_univ] at htend_Icc
  obtain ⟨n₀, hn₀⟩ := (htend_Icc.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  let R₀ : ℝ := (n₀ : ℝ) + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hp₀_ge : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure ℝ) (Set.Icc (-R₀) R₀) := hn₀.le
  have hp₀_ne0 : (μ : Measure ℝ) (Set.Icc (-R₀) R₀) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hp₀_ge).ne'
  let σ : Measure ℝ :=
    ((μ : Measure ℝ) (Set.Icc (-R₀) R₀))⁻¹ • ((μ : Measure ℝ).restrict (Set.Icc (-R₀) R₀))
  have : IsProbabilityMeasure σ := ⟨by
    simp only [σ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hp₀_ne0 (measure_ne_top _ _)⟩
  have hσ_le : σ ≤ (2 : ℝ≥0∞) • (μ : Measure ℝ) := fun s ↦ by
    simp only [σ, smul_apply, smul_eq_mul]
    have hinv_le : ((μ : Measure ℝ) (Set.Icc (-R₀) R₀))⁻¹ ≤ 2 := by
      simpa using ENNReal.inv_le_inv.mpr hp₀_ge
    exact mul_le_mul' hinv_le (Measure.restrict_apply_le _ s)
  let C_upper : ℝ≥0∞ := (4 : ℝ≥0∞) ^ k * I_μ
  have hC_lt_top : C_upper < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hI_lt_top
  let L : ℝ := (k : ℝ) * (2 : ℝ) ^ (k - 1) * (C_upper.toReal + 1)
  have htend_w : Tendsto (fun t : ℝ ↦ h.u t - (β / 2) * Real.log (1 + t ^ 2) - b)
      (cocompact ℝ) atTop :=
    (tendsto_u_sub_beta_log_cocompact h).atTop_add tendsto_const_nhds
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at htend_w
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp
    (htend_w.1.eventually (Filter.eventually_ge_atTop L))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (htend_w.2.eventually (Filter.eventually_ge_atTop L))
  let R : ℝ := max R₀ (max (-R₁) R₂)
  have hR_ge_R₀ : R₀ ≤ R := le_max_left _ _
  refine ⟨R, hR₀_pos.le.trans hR_ge_R₀, ?_⟩
  by_contra hq_ne0
  let μ₀ : Measure ℝ := (μ : Measure ℝ).restrict (Set.Icc (-R) R)
  let η : Measure ℝ := (μ : Measure ℝ).restrict (Set.Icc (-R) R)ᶜ
  have hμ_split : (μ : Measure ℝ) = μ₀ + η :=
    (Measure.restrict_add_restrict_compl measurableSet_Icc).symm
  let q : ℝ≥0∞ := (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ
  have hq_lt_top : q < ⊤ := measure_lt_top _ _
  have hq_le_one : q ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  let ν_meas : Measure ℝ := μ₀ + q • σ
  have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
    simp only [ν_meas, μ₀, q, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one, Measure.restrict_apply_univ]
    exact (measure_add_measure_compl measurableSet_Icc).trans measure_univ⟩
  let ν_R : ProbabilityMeasure ℝ := ⟨ν_meas, hν_prob⟩
  let I₀ : ℝ≥0∞ := ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ μ₀)
  have hμ₀_le : μ₀ ≤ (μ : Measure ℝ) := Measure.restrict_le_self
  have hI₀_lt_top : I₀ < ⊤ :=
    (lintegral_pi_mono (fun _ ↦ μ₀) (fun _ ↦ (μ : Measure ℝ)) (fun _ ↦ hμ₀_le) hg_meas).trans_lt
      hI_lt_top
  have hν_expand :
      ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ)) ≤ I₀ + q * C_upper := by
    have : IsFiniteMeasure (q • σ) := ⟨by simp [hq_lt_top]⟩
    have : ∀ (S : Finset (Fin k)) (i : Fin k),
        IsFiniteMeasure (if i ∈ S then q • σ else μ₀) := fun S i ↦ by split_ifs <;> infer_instance
    have hsum_eq : Measure.pi (fun _ : Fin k ↦ (ν_R : Measure ℝ)) =
        ∑ S : Finset (Fin k), Measure.pi (fun i : Fin k ↦ if i ∈ S then q • σ else μ₀) :=
      pi_add_eq_sum μ₀ (q • σ)
    rw [hsum_eq, lintegral_finsetSum_measure,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    have hemp_term : (fun i : Fin k ↦ if i ∈ (∅ : Finset (Fin k)) then q • σ else μ₀) =
        fun _ : Fin k ↦ μ₀ := by ext i; simp
    rw [hemp_term]
    refine add_le_add le_rfl ?_
    have hterm_le : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        ∫⁻ x, g x ∂(Measure.pi fun i : Fin k ↦ if i ∈ S then q • σ else μ₀) ≤
          q * ((2 : ℝ≥0∞) ^ k * I_μ) := fun S hS ↦ by
      have h1S : 1 ≤ S.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
      have hfac : (fun i : Fin k ↦ if i ∈ S then q • σ else μ₀) =
          fun i : Fin k ↦ (if i ∈ S then q else 1) • (if i ∈ S then σ else μ₀) := by
        ext i s; by_cases hi : i ∈ S <;> simp [hi]
      have : ∀ i : Fin k, IsFiniteMeasure (if i ∈ S then σ else μ₀) := fun i ↦ by
        split_ifs <;> infer_instance
      rw [hfac, pi_smul_measure _ _
        (fun i ↦ by split_ifs <;> [exact hq_lt_top.ne; exact ENNReal.one_ne_top]),
        lintegral_smul_measure, smul_eq_mul]
      have hprod_q : (∏ i : Fin k, if i ∈ S then q else 1) ≤ q := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_univ_mem,
          Finset.prod_const]
        exact pow_le_of_le_one zero_le hq_le_one (by omega)
      have hdom : ∀ i : Fin k, (if i ∈ S then σ else μ₀) ≤ (2 : ℝ≥0∞) • (μ : Measure ℝ) := by
        intro i; split_ifs
        · exact hσ_le
        · exact hμ₀_le.trans fun s ↦ le_mul_of_one_le_left' (by norm_num)
      have : IsFiniteMeasure ((2 : ℝ≥0∞) • (μ : Measure ℝ)) := ⟨by simp⟩
      have hdom_int : ∫⁻ x, g x ∂(Measure.pi fun i : Fin k ↦ if i ∈ S then σ else μ₀) ≤
          (2 : ℝ≥0∞) ^ k * I_μ := by
        refine (lintegral_pi_mono _ _ hdom hg_meas).trans_eq ?_
        rw [pi_smul_measure _ _ (fun _ ↦ by norm_num), lintegral_smul_measure, smul_eq_mul,
          Finset.prod_const, Finset.card_fin]
      exact mul_le_mul' hprod_q hdom_int
    calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            ∫⁻ x, g x ∂(Measure.pi fun i : Fin k ↦ if i ∈ S then q • σ else μ₀)
        ≤ ∑ _ ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, q * ((2 : ℝ≥0∞) ^ k * I_μ) :=
          Finset.sum_le_sum hterm_le
      _ ≤ (2 : ℝ≥0∞) ^ k * (q * ((2 : ℝ≥0∞) ^ k * I_μ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ : Finset (Finset (Fin k))).erase ∅).card ≤ 2 ^ k :=
            Finset.card_erase_le.trans (by simp)
          exact mul_le_mul' (by exact_mod_cast hc) le_rfl
      _ = q * C_upper := by
          dsimp [C_upper]
          rw [← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ k) q, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ k),
            ← mul_pow]
          norm_num
  let i₀ : Fin k := ⟨0, by omega⟩
  let S₀ : Finset (Fin k) := {i₀}
  have hS₀_mem : S₀ ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅ := by simp [S₀]
  have hμ_lower :
      I₀ + q * (ENNReal.ofReal ((k : ℝ)⁻¹ * L) * ((1 / 2 : ℝ≥0∞) ^ (k - 1))) ≤ I_μ := by
    have : ∀ (S : Finset (Fin k)) (i : Fin k),
        IsFiniteMeasure (if i ∈ S then η else μ₀) := fun S i ↦ by split_ifs <;> infer_instance
    have hsum_eq : Measure.pi (fun _ : Fin k ↦ (μ : Measure ℝ)) =
        ∑ S : Finset (Fin k), Measure.pi (fun i : Fin k ↦ if i ∈ S then η else μ₀) := by
      rw [hμ_split]; exact pi_add_eq_sum μ₀ η
    dsimp only [I_μ]
    rw [hsum_eq, lintegral_finsetSum_measure,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    have hemp_term : (fun i : Fin k ↦ if i ∈ (∅ : Finset (Fin k)) then η else μ₀) =
        fun _ : Fin k ↦ μ₀ := by ext i; simp
    rw [hemp_term]
    refine add_le_add le_rfl (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hS₀_mem))
    let E : Set (Fin k → ℝ) :=
      Set.pi Set.univ fun i : Fin k ↦ if i ∈ S₀ then (Set.Icc (-R) R)ᶜ else Set.Icc (-R) R
    have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun i ↦ by
      split_ifs <;> [exact measurableSet_Icc.compl; exact measurableSet_Icc]
    have hg_on_E : ∀ x ∈ E, ENNReal.ofReal ((k : ℝ)⁻¹ * L) ≤ g x := fun x hx ↦ by
      have hxi₀ : x i₀ ∈ (Set.Icc (-R) R)ᶜ := by simpa [E, S₀] using hx i₀ trivial
      have hw_i₀ : L ≤ h.u (x i₀) - (β / 2) * Real.log (1 + (x i₀) ^ 2) - b := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hxi₀
        rcases hxi₀ with hlt | hgt
        · exact hR₁ (x i₀) (by linarith [le_max_left (-R₁) R₂, le_max_right R₀ (max (-R₁) R₂)])
        · exact hR₂ (x i₀) (by linarith [le_max_right (-R₁) R₂, le_max_right R₀ (max (-R₁) R₂)])
      by_cases hdiag : x ∈ diagonalPairSet k
      · dsimp only [g]; rw [energyIntegrand_of_mem_diagonal hk2 U hdiag]; simp
      · dsimp only [g]
        rw [energyIntegrand_of_not_mem_diagonal U hdiag, ← EReal.coe_sub,
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        refine ENNReal.ofReal_le_ofReal ?_
        have hge := sub_permAvg_uVdm_ge h.β_pos.le hk2 h.U_ge_u hdiag
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum_w : L ≤ ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2) - b) :=
          hw_i₀.trans (Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hb_u (x i)))
            (Finset.mem_univ i₀))
        have havg : (k : ℝ)⁻¹ * ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2) - b) =
            (k : ℝ)⁻¹ * ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) - b := by
          rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
        linarith [mul_le_mul_of_nonneg_left hsum_w (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)]
    have hmeas_E : q * ((1 / 2 : ℝ≥0∞) ^ (k - 1)) ≤
        (Measure.pi fun i : Fin k ↦ if i ∈ S₀ then η else μ₀) E := by
      rw [Measure.pi_pi]
      have hfac_E : ∀ i : Fin k,
          (if i ∈ S₀ then η else μ₀) (if i ∈ S₀ then (Set.Icc (-R) R)ᶜ else Set.Icc (-R) R) =
            if i = i₀ then q else μ₀ (Set.Icc (-R) R) := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [S₀, η, q]
        · simp [S₀, hi, μ₀]
      simp_rw [hfac_E]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have her : ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then q else μ₀ (Set.Icc (-R) R)) = (μ₀ (Set.Icc (-R) R)) ^ (k - 1) := by
        calc ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then q else μ₀ (Set.Icc (-R) R))
            = ∏ _ ∈ Finset.univ.erase i₀, μ₀ (Set.Icc (-R) R) :=
              Finset.prod_congr rfl fun i hi ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
          _ = (μ₀ (Set.Icc (-R) R)) ^ (k - 1) := by simp
      rw [her]
      have hμ₀_ge : (1 / 2 : ℝ≥0∞) ≤ μ₀ (Set.Icc (-R) R) := by
        simp only [μ₀, Measure.restrict_apply measurableSet_Icc, Set.inter_self]
        exact hp₀_ge.trans (measure_mono fun t ht ↦
          ⟨by linarith [ht.1, hR_ge_R₀], by linarith [ht.2, hR_ge_R₀]⟩)
      exact mul_le_mul' le_rfl (pow_le_pow_left' hμ₀_ge (k - 1))
    calc q * (ENNReal.ofReal ((k : ℝ)⁻¹ * L) * ((1 / 2 : ℝ≥0∞) ^ (k - 1)))
        = ENNReal.ofReal ((k : ℝ)⁻¹ * L) * (q * ((1 / 2 : ℝ≥0∞) ^ (k - 1))) := by ring
      _ ≤ ENNReal.ofReal ((k : ℝ)⁻¹ * L) *
            (Measure.pi fun i : Fin k ↦ if i ∈ S₀ then η else μ₀) E :=
          mul_le_mul' le_rfl hmeas_E
      _ = ∫⁻ _ in E, ENNReal.ofReal ((k : ℝ)⁻¹ * L)
            ∂(Measure.pi fun i : Fin k ↦ if i ∈ S₀ then η else μ₀) :=
          (setLIntegral_const E _).symm
      _ ≤ ∫⁻ x in E, g x ∂(Measure.pi fun i : Fin k ↦ if i ∈ S₀ then η else μ₀) :=
          setLIntegral_mono' hE_meas hg_on_E
      _ ≤ ∫⁻ x, g x ∂(Measure.pi fun i : Fin k ↦ if i ∈ S₀ then η else μ₀) :=
          setLIntegral_le_lintegral _ _
  have hC_lt : C_upper < ENNReal.ofReal ((k : ℝ)⁻¹ * L) * ((1 / 2 : ℝ≥0∞) ^ (k - 1)) := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_eq : ((1 / 2 : ℝ≥0∞) ^ (k - 1)) = ENNReal.ofReal (((2 : ℝ) ^ (k - 1))⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow, one_div]
    rw [hpow_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hprod_L : (k : ℝ)⁻¹ * L * ((2 : ℝ) ^ (k - 1))⁻¹ = C_upper.toReal + 1 := by
      dsimp [L]; field_simp [hk0]
    rw [hprod_L]
    conv_lhs => rw [← ENNReal.ofReal_toReal hC_lt_top.ne]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hq_lt : q * C_upper <
      q * (ENNReal.ofReal ((k : ℝ)⁻¹ * L) * ((1 / 2 : ℝ≥0∞) ^ (k - 1))) := by
    rw [mul_comm q, mul_comm q]
    exact ENNReal.mul_lt_mul_left hq_ne0 hq_lt_top.ne hC_lt
  have hstrict_int :
      ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ)) < I_μ :=
    (hν_expand.trans_lt (ENNReal.add_lt_add_left hI₀_lt_top.ne hq_lt)).trans_le hμ_lower
  have hE_lt : multiTraceEnergy β k U ν_R < multiTraceEnergy β k U μ := by
    rw [multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable ν_R hb_E,
      multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable μ hb_E]
    change (∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ)) : EReal) + (b : EReal) <
      (I_μ : EReal) + (b : EReal)
    have hν_ne : ∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ)) ≠ ⊤ :=
      (hstrict_int.trans hI_lt_top).ne
    have hE1 : (∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ)) : EReal) =
        ((∫⁻ x, g x ∂(Measure.pi fun _ : Fin k ↦ (ν_R : Measure ℝ))).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hν_ne]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hE2 : (I_μ : EReal) = (I_μ.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hI_lt_top.ne]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hE1, hE2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith [(ENNReal.toReal_lt_toReal hν_ne hI_lt_top.ne).mpr hstrict_int]
  exact not_lt_of_ge (hmin ν_R) hE_lt

/-- Every probability measure minimizing `multiTraceEnergy β k U` has compact support. -/
theorem isCompact_support_of_isMinimizer {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ : ProbabilityMeasure ℝ}
    (hmin : ∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) :
    IsCompact (μ : Measure ℝ).support := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_of_isMinimizer h hmin
  have hae : Set.Icc (-R) R ∈ ae (μ : Measure ℝ) := by rw [mem_ae_iff]; exact hR
  exact isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc hae)

end CompactSupport

/-! ## Uniqueness and Equilibrium Measure API -/

section Uniqueness

private theorem finiteEnergy_compact_props {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ : ProbabilityMeasure ℝ}
    (hfin : multiTraceEnergy β k U μ < ⊤) {R : ℝ}
    (hR : (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0) :
    Measure.pi (fun _ : Fin k ↦ (μ : Measure ℝ)) (diagonalPairSet k) = 0 ∧
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧
      Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (μ : Measure ℝ) ∧
      Integrable U (Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
        ((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
  have hk2 := h.k_ge_two
  obtain ⟨b, _, hb⟩ := exists_joint_lower_bound h
  let μm : Measure ℝ := (μ : Measure ℝ)
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μm
  have hdiag_pi : μk (diagonalPairSet k) = 0 := by
    by_contra hne
    exact hfin.ne (multiTraceEnergy_eq_top_of_pos_measure_diagonal hk2
      h.continuous_U.measurable μ hb hne)
  have hdiag_pair : (μm.prod μm) {p : ℝ × ℝ | p.1 = p.2} = 0 :=
    (pi_diagonalPairSet_eq_zero_iff hk2 μm).mp hdiag_pi
  have hcont_log : Continuous fun x : ℝ ↦ Real.log (1 + x ^ 2) :=
    Continuous.log (by fun_prop) fun x ↦ by positivity
  have hlog_1 : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μm := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-R) R) hcont_log.continuousOn
    exact Integrable.mono' (integrable_const C) hcont_log.aestronglyMeasurable
      ((ae_iff.mpr hR).mono fun x hx ↦ hC x hx)
  have hU_int : Integrable U μk :=
    integrable_pi_of_continuous_of_compl_Icc_eq_zero h.continuous_U μm hR
  have hae_off : ∀ᵐ x ∂μk, x ∉ diagonalPairSet k :=
    ae_iff.mpr (by convert hdiag_pi using 2; ext x; simp)
  have hW_int : Integrable (fun x : Fin k → ℝ ↦ U x - permAvg 2 k (uVdm β) x) μk := by
    have hs_lt : ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal ∂μk < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have heq := multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable μ hb
      rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)] at heq
      exact hfin.ne heq
    have hWb_int : Integrable (fun x : Fin k → ℝ ↦ U x - permAvg 2 k (uVdm β) x - b) μk := by
      refine ⟨((h.continuous_U.measurable.sub (measurable_permAvg (measurable_uVdm β))).sub
        measurable_const).stronglyMeasurable.aestronglyMeasurable, ?_⟩
      have hcongr : (fun x : Fin k → ℝ ↦ ‖U x - permAvg 2 k (uVdm β) x - b‖ₑ) =ᵐ[μk]
          fun x ↦ (energyIntegrand β k U x - (b : EReal)).toENNReal := by
        filter_upwards [hae_off] with x hx
        have hbr : b ≤ U x - permAvg 2 k (uVdm β) x := by
          have := hb x
          rwa [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff] at this
        rw [Real.eNorm_of_nonneg (sub_nonneg.mpr hbr),
          energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
      exact hs_lt
    exact (hWb_int.add (integrable_const b)).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hperm_int : Integrable (permAvg 2 k (uVdm β)) μk :=
    (hU_int.sub hW_int).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hlog_abs : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (μm.prod μm) := by
    let j₀ : Fin k := ⟨0, by omega⟩
    let j₁ : Fin k := ⟨1, by omega⟩
    have hj01 : j₀ ≠ j₁ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [j₀, j₁] at this; omega
    let ι₀ : Fin 2 ↪ Fin k :=
      ⟨![j₀, j₁], fun a c hac ↦ by
        fin_cases a <;> fin_cases c
        · rfl
        · exact absurd hac hj01
        · exact absurd hac.symm hj01
        · rfl⟩
    let φ : (Fin 2 ↪ Fin k) → (Fin k → ℝ) → ℝ := fun ι x ↦
      (β / 4) * Real.log (1 + (x (ι 0)) ^ 2) + (β / 4) * Real.log (1 + (x (ι 1)) ^ 2) -
        uVdm β (x ∘ ι)
    have hsum_top : Integrable (fun x : Fin k → ℝ ↦
        ∑ ι : Fin 2 ↪ Fin k,
          ((β / 4) * Real.log (1 + (x (ι 0)) ^ 2) + (β / 4) * Real.log (1 + (x (ι 1)) ^ 2))) μk :=
      integrable_finsetSum _ fun ι _ ↦
        ((measurePreserving_eval (fun _ : Fin k ↦ μm) (ι 0)).integrable_comp_of_integrable
          (hlog_1.const_mul (β / 4))).add
        ((measurePreserving_eval (fun _ : Fin k ↦ μm) (ι 1)).integrable_comp_of_integrable
          (hlog_1.const_mul (β / 4)))
    have hsum_bot : Integrable (fun x : Fin k → ℝ ↦ ∑ ι : Fin 2 ↪ Fin k, uVdm β (x ∘ ι)) μk := by
      refine (hperm_int.const_mul ((Nat.descFactorial k 2 : ℕ) : ℝ)).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [permAvg_apply, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk2).ne'), one_mul]
    have hsum_int : Integrable (fun x : Fin k → ℝ ↦ ∑ ι : Fin 2 ↪ Fin k, φ ι x) μk :=
      (hsum_top.sub hsum_bot).congr (Eventually.of_forall fun x ↦ by
        dsimp [φ]; rw [Finset.sum_sub_distrib])
    have hmeas_φ₀ : Measurable (φ ι₀) :=
      ((measurable_const.mul (Real.measurable_log.comp (by fun_prop))).add
        (measurable_const.mul (Real.measurable_log.comp (by fun_prop)))).sub
        ((measurable_uVdm β).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ι₀ j)))
    have hφ₀_int : Integrable (φ ι₀) μk := by
      refine hsum_int.mono' hmeas_φ₀.stronglyMeasurable.aestronglyMeasurable ?_
      filter_upwards [hae_off] with x hx
      have hinj : Function.Injective x := not_mem_diagonalPairSet_iff_injective.mp hx
      have hnn : ∀ ι : Fin 2 ↪ Fin k, 0 ≤ φ ι x := fun ι ↦ by
        have hne : (x ∘ ι) 0 ≠ (x ∘ ι) 1 :=
          hinj.ne (ι.injective.ne (by decide : (0 : Fin 2) ≠ 1))
        have hu := uVdm_le_log_one_add_sq h.β_pos.le hne
        simp only [Function.comp_apply] at hu
        dsimp [φ]; linarith
      rw [Real.norm_of_nonneg (hnn ι₀)]
      exact Finset.single_le_sum (fun ι _ ↦ hnn ι) (Finset.mem_univ ι₀)
    have hu₀_int : Integrable (fun x : Fin k → ℝ ↦ uVdm β (x ∘ ι₀)) μk := by
      have h0 := (measurePreserving_eval (fun _ : Fin k ↦ μm) (ι₀ 0)).integrable_comp_of_integrable
        (hlog_1.const_mul (β / 4))
      have h1 := (measurePreserving_eval (fun _ : Fin k ↦ μm) (ι₀ 1)).integrable_comp_of_integrable
        (hlog_1.const_mul (β / 4))
      exact ((h0.add h1).sub hφ₀_int).congr (Eventually.of_forall fun x ↦ by
        dsimp [φ, Function.comp_def]; ring)
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μm) hj01
    have hfun : (fun x : Fin k → ℝ ↦ uVdm β (x ∘ ι₀)) =
        (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) ∘ (fun x : Fin k → ℝ ↦ (x j₀, x j₁)) := by
      ext x; dsimp only [Function.comp_def, ι₀]; congr 1; ext j; fin_cases j <;> rfl
    rw [hfun] at hu₀_int
    have hm : Measurable (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) :=
      (measurable_uVdm β).comp (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j <;> [exact measurable_fst; exact measurable_snd])
    have hu_pair : Integrable (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) (μm.prod μm) := by
      rw [← hmp.map_eq]
      exact (integrable_map_measure hm.stronglyMeasurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mpr hu₀_int
    have hae_pair : ∀ᵐ p : ℝ × ℝ ∂(μm.prod μm), p.1 ≠ p.2 :=
      ae_iff.mpr (by convert hdiag_pair using 2; ext p; simp)
    refine (hu_pair.const_mul (2 / β)).congr ?_
    filter_upwards [hae_pair] with p hp
    have hne : (![p.1, p.2] : Fin 2 → ℝ) 0 ≠ (![p.1, p.2] : Fin 2 → ℝ) 1 := hp
    change (2 / β) * uVdm β ![p.1, p.2] = Real.log |p.1 - p.2|
    rw [uVdm_eq_half_log_abs (β := β) hne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h.β_pos.ne']
  exact ⟨hdiag_pi, hdiag_pair, hlog_1, hU_int, hlog_abs⟩

/-- Uniqueness of the probability measure minimizing `multiTraceEnergy β k U`. -/
theorem minimizer_unique_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ σ : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U σ)
    (hν : ∀ σ : ProbabilityMeasure ℝ, multiTraceEnergy β k U ν ≤ multiTraceEnergy β k U σ) :
    μ = ν := by
  by_contra hne
  have hne_meas : (μ : Measure ℝ) ≠ (ν : Measure ℝ) :=
    fun heq ↦ hne (ProbabilityMeasure.toMeasure_injective heq)
  have hμ_eq := isMinimizer_iff_eq_minEnergy.mp hμ
  have hν_eq := isMinimizer_iff_eq_minEnergy.mp hν
  have hμ_fin : multiTraceEnergy β k U μ < ⊤ := hμ_eq.trans_lt (minEnergy_lt_top h)
  have hν_fin : multiTraceEnergy β k U ν < ⊤ := hν_eq.trans_lt (minEnergy_lt_top h)
  obtain ⟨R₁, _, hR₁⟩ := exists_compl_Icc_eq_zero_of_isMinimizer h hμ
  obtain ⟨R₂, _, hR₂⟩ := exists_compl_Icc_eq_zero_of_isMinimizer h hν
  let R : ℝ := max R₁ R₂
  have hμR : (μ : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_left R₁ R₂)) (le_max_left R₁ R₂))) hR₁
  have hνR : (ν : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_right R₁ R₂)) (le_max_right R₁ R₂))) hR₂
  rcases finiteEnergy_compact_props h hμ_fin hμR with
    ⟨hμ_dpi, hμ_dpair, hμ_log1, hμ_U, hμ_logabs⟩
  rcases finiteEnergy_compact_props h hν_fin hνR with
    ⟨hν_dpi, hν_dpair, hν_log1, hν_U, hν_logabs⟩
  have hmixR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (probMix μ ν t : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := fun t ht ↦ by
    rw [probMix_toMeasure_of_mem μ ν ht]; simp [hμR, hνR]
  have hU_mix : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable U (Measure.pi fun _ : Fin k ↦ (probMix μ ν t : Measure ℝ)) :=
    fun t ht ↦ integrable_pi_of_continuous_of_compl_Icc_eq_zero h.continuous_U _ (hmixR t ht)
  have hconv_U := h.convex_integral_U μ (h.minimizer_mem_candidateSet μ hμ)
    ν (h.minimizer_mem_candidateSet ν hν) hμ_fin hν_fin hU_mix
  have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let σ : ProbabilityMeasure ℝ := probMix μ ν (1 / 2)
  have hU_mid :
      ∫ x : Fin k → ℝ, U x ∂(Measure.pi fun _ : Fin k ↦ (σ : Measure ℝ)) ≤
        (1 / 2 : ℝ) * ∫ x : Fin k → ℝ, U x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) +
          (1 / 2 : ℝ) * ∫ x : Fin k → ℝ, U x ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure ℝ)) := by
    have hmid := hconv_U.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [σ, smul_eq_mul, probMix_zero, probMix_one] using hmid
  have hσ_eq : (σ : Measure ℝ) =
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • (μ : Measure ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) • (ν : Measure ℝ) :=
    probMix_toMeasure_of_mem μ ν hhalf_Icc
  have hmn_dpair := MeasureTheory.prod_diag_eq_zero_of_self (ν := (ν : Measure ℝ)) hμ_dpair
  have hnm_dpair := MeasureTheory.prod_diag_eq_zero_of_self (ν := (μ : Measure ℝ)) hν_dpair
  have hσ_dpair : ((σ : Measure ℝ).prod (σ : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [hσ_eq]
    simp [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right,
      hμ_dpair, hν_dpair, hmn_dpair, hnm_dpair]
  have hσ_dpi : Measure.pi (fun _ : Fin k ↦ (σ : Measure ℝ)) (diagonalPairSet k) = 0 :=
    (pi_diagonalPairSet_eq_zero_iff h.k_ge_two (σ : Measure ℝ)).mpr hσ_dpair
  have hmn_logabs := MeasureTheory.integrable_log_abs_sub_prod hμ_log1 hν_log1 hμ_dpair hν_dpair
    hμ_logabs hν_logabs
  have hnm_logabs := MeasureTheory.integrable_log_abs_sub_prod hν_log1 hμ_log1 hν_dpair hμ_dpair
    hν_logabs hμ_logabs
  have hσ_logabs : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      ((σ : Measure ℝ).prod (σ : Measure ℝ)) := by
    rw [hσ_eq, Measure.add_prod, Measure.prod_add, Measure.prod_add]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    have htop : ∀ a b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b ≠ ⊤ := fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ((hμ_logabs.smul_measure (htop _ _)).add_measure
      (hmn_logabs.smul_measure (htop _ _))).add_measure
      ((hnm_logabs.smul_measure (htop _ _)).add_measure (hν_logabs.smul_measure (htop _ _)))
  have hstrict_log := MeasureTheory.integral_neg_log_abs_strictConvex hμ_log1 hν_log1
    hμ_dpair hν_dpair hμ_logabs hν_logabs hhalf_Ioo hne_meas
  rw [← hσ_eq] at hstrict_log
  have hsplit : ∀ (ρ : ProbabilityMeasure ℝ)
      (hdpi : Measure.pi (fun _ : Fin k ↦ (ρ : Measure ℝ)) (diagonalPairSet k) = 0)
      (hdpair : ((ρ : Measure ℝ).prod (ρ : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0)
      (hUρ : Integrable U (Measure.pi fun _ : Fin k ↦ (ρ : Measure ℝ)))
      (hlρ : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
        ((ρ : Measure ℝ).prod (ρ : Measure ℝ))),
      multiTraceEnergy β k U ρ =
        ((∫ x, U x ∂(Measure.pi fun _ : Fin k ↦ (ρ : Measure ℝ)) +
          (β / 2) * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2|
            ∂((ρ : Measure ℝ).prod (ρ : Measure ℝ)) : ℝ) : EReal) := fun ρ hdpi hdpair hUρ hlρ ↦ by
    rw [multiTraceEnergy_eq_integral ρ (Or.inr hdpi) hUρ
      (integrable_permAvg_uVdm_of_log_abs β h.k_ge_two _ hdpair hlρ),
      integral_permAvg_uVdm β h.k_ge_two _ hdpair hlρ, integral_neg]
    congr 1; ring
  have hE_μ := hsplit μ hμ_dpi hμ_dpair hμ_U hμ_logabs
  have hE_ν := hsplit ν hν_dpi hν_dpair hν_U hν_logabs
  have hE_σ := hsplit σ hσ_dpi hσ_dpair (hU_mix (1 / 2) hhalf_Icc) hσ_logabs
  have hμν_eq_real :
      ∫ x, U x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) +
        (β / 2) * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) =
      ∫ x, U x ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure ℝ)) +
        (β / 2) * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
    have := hμ_eq.trans hν_eq.symm
    rwa [hE_μ, hE_ν, EReal.coe_eq_coe_iff] at this
  have hσ_lt_μ : multiTraceEnergy β k U σ < multiTraceEnergy β k U μ := by
    rw [hE_σ, hE_μ, EReal.coe_lt_coe_iff]
    have hmul_lt := mul_lt_mul_of_pos_left hstrict_log (half_pos h.β_pos)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12] at hmul_lt
    linarith
  exact not_lt_of_ge (hμ σ) hσ_lt_μ

/-- Existence, uniqueness, and compact support of the multi-trace equilibrium probability
measure. -/
theorem equilibrium_measure_exists_unique {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    (∃! μ_E : ProbabilityMeasure ℝ,
      ∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ_E ≤ multiTraceEnergy β k U ν) ∧
    ∀ μ_E : ProbabilityMeasure ℝ,
      (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ_E ≤ multiTraceEnergy β k U ν) →
        IsCompact (μ_E : Measure ℝ).support ∧ multiTraceEnergy β k U μ_E < ⊤ := by
  obtain ⟨μ_E, hμ_E⟩ := exists_minimizer_multiTraceEnergy h
  refine ⟨⟨μ_E, hμ_E, fun ν hν ↦ (minimizer_unique_multiTraceEnergy h hμ_E hν).symm⟩, ?_⟩
  intro μ hmin
  exact ⟨isCompact_support_of_isMinimizer h hmin,
    (isMinimizer_iff_eq_minEnergy.mp hmin).trans_lt (minEnergy_lt_top h)⟩

/-- The unique equilibrium probability measure minimizing `multiTraceEnergy β k U`. -/
def equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) : ProbabilityMeasure ℝ :=
  (exists_minimizer_multiTraceEnergy h).choose

/-- Definitional equation for `equilibriumMeasure`. -/
theorem equilibriumMeasure_def {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    equilibriumMeasure h = (exists_minimizer_multiTraceEnergy h).choose := by
  rfl

theorem equilibriumMeasure_spec {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (ν : ProbabilityMeasure ℝ) :
    multiTraceEnergy β k U (equilibriumMeasure h) ≤ multiTraceEnergy β k U ν :=
  (exists_minimizer_multiTraceEnergy h).choose_spec ν

theorem multiTraceEnergy_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    multiTraceEnergy β k U (equilibriumMeasure h) = minEnergy β k U :=
  isMinimizer_iff_eq_minEnergy.mp (equilibriumMeasure_spec h)

theorem multiTraceEnergy_equilibriumMeasure_lt_top {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    multiTraceEnergy β k U (equilibriumMeasure h) < ⊤ := by
  rw [multiTraceEnergy_equilibriumMeasure]
  exact minEnergy_lt_top h

theorem multiTraceEnergy_equilibriumMeasure_ne_bot {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    multiTraceEnergy β k U (equilibriumMeasure h) ≠ ⊥ := by
  rw [multiTraceEnergy_equilibriumMeasure]
  exact minEnergy_ne_bot h

theorem equilibriumMeasure_unique {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) :
    μ = equilibriumMeasure h :=
  minimizer_unique_multiTraceEnergy h hμ (equilibriumMeasure_spec h)

theorem isMinimizer_iff_eq_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {μ : ProbabilityMeasure ℝ} :
    (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) ↔
      μ = equilibriumMeasure h :=
  ⟨equilibriumMeasure_unique h, fun heq ↦ heq ▸ equilibriumMeasure_spec h⟩

theorem equilibriumMeasure_mem_candidateSet {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    equilibriumMeasure h ∈ h.candidateSet :=
  h.minimizer_mem_candidateSet _ (equilibriumMeasure_spec h)

theorem isCompact_support_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    IsCompact (equilibriumMeasure h : Measure ℝ).support :=
  isCompact_support_of_isMinimizer h (equilibriumMeasure_spec h)

theorem exists_compl_Icc_eq_zero_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ∃ R : ℝ, 0 ≤ R ∧ (equilibriumMeasure h : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 :=
  exists_compl_Icc_eq_zero_of_isMinimizer h (equilibriumMeasure_spec h)

theorem equilibriumMeasure_pi_diagonalPairSet_eq_zero {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Measure.pi (fun _ : Fin k ↦ (equilibriumMeasure h : Measure ℝ)) (diagonalPairSet k) = 0 := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  exact (finiteEnergy_compact_props h (multiTraceEnergy_equilibriumMeasure_lt_top h) hR).1

theorem equilibriumMeasure_prod_diag_eq_zero {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    ((equilibriumMeasure h : Measure ℝ).prod (equilibriumMeasure h : Measure ℝ))
        {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  exact (finiteEnergy_compact_props h (multiTraceEnergy_equilibriumMeasure_lt_top h) hR).2.1

theorem integrable_log_one_add_sq_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (equilibriumMeasure h : Measure ℝ) := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  exact (finiteEnergy_compact_props h (multiTraceEnergy_equilibriumMeasure_lt_top h) hR).2.2.1

theorem integrable_U_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Integrable U (Measure.pi fun _ : Fin k ↦ (equilibriumMeasure h : Measure ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  exact (finiteEnergy_compact_props h (multiTraceEnergy_equilibriumMeasure_lt_top h) hR).2.2.2.1

theorem integrable_log_abs_sub_equilibriumMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      ((equilibriumMeasure h : Measure ℝ).prod (equilibriumMeasure h : Measure ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  exact (finiteEnergy_compact_props h (multiTraceEnergy_equilibriumMeasure_lt_top h) hR).2.2.2.2

end Uniqueness

end Papers.arxiv_2405_05056
