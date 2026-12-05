module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Papers.arxiv_2406_09886.ArcsineLaw
public import Papers.arxiv_2406_09886.BaxterLemma
public import Papers.arxiv_2406_09886.Sampling
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2406_09886.SphericalUniform
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Group.TupleSpacings
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing

/-!
# Occupation Times of Lévy Bridges

This module formalizes Theorem 4 (`thm:occupation_time_levy_bridge`, lines 433–435 & 877–920 of
`occupation_time.tex`) of Aurzada–Döring–Pitters
(`arXiv:2406.09886`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.09886».levyBridge`: the bridge process `X̊_t = X_t - t X_1` and its `[0, 1]`
  joint measurability.
- `Papers.«arxiv-2406.09886».IsLevyProcess.nullSingletonClass_eval_of_one`: propagation of
  atomlessness from `X_1` to `X_t` (`t > 0`).
- `Papers.«arxiv-2406.09886».levyBridgeIncrementVec`,
  `Papers.«arxiv-2406.09886».map_perm_levyBridgeIncrementVec_prod`, and
  `Papers.«arxiv-2406.09886».map_perm_levyBridgeIncrementVec`: exchangeability and cyclic-shift
  invariance of planar gap-increment vectors `(U_{m:k} - U_{m:k-1}, X_{U_{m:k}} - X_{U_{m:k-1}})`.
- `Papers.«arxiv-2406.09886».ae_isSkewVecs_levyBridgeIncrementVec_prod`: almost-sure skewness of
  planar increment vectors when `X_1` has no atoms.
- `Papers.«arxiv-2406.09886».persistence_prob_levyBridge_prod`,
  `Papers.«arxiv-2406.09886».occupation_time_levy_bridge`, and
  `Papers.«arxiv-2406.09886».occupation_time_levy_bridge_of_isAtomless`: persistence probability
  `1 / (m + 1)` and uniformity of `∫_0^1 1_{X̊_t > 0} dt` on `(0, 1)`.
- `Papers.«arxiv-2406.09886».occupation_time_brownian_bridge_gluedWienerProcess` and
  `Papers.«arxiv-2406.09886».zero_levyProcess_bridge_not_uniform`: Brownian bridge and zero-process
  witnesses.

## Source correspondence

- `occupation_time.tex`: Section 1.3
  (`thm:occupation_time_levy_bridge`, lines 433–435) and Section 2.2.2 (lines 877–920).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open TauCeti (orderStatistic orderStatistic_def measurable_orderStatistic tupleSpacings
  tupleSpacings_apply measurable_tupleSpacings)
open TauCeti.Probability (uniformMeasure uniformMeasure_eq_smul
  isProbabilityMeasure_uniformMeasure ae_mem_Ioc_uniformMeasure dirichletMeasure
  ae_pos_dirichletMeasure map_tupleSpacings_orderStatistics_pi_uniformMeasure)
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_09886

/-! ### 1. Definition and measurability of the Lévy bridge -/

section LevyBridgeDefinition

/-- The Lévy bridge `X̊_t = X_t - t * X_1` induced by a real-valued process `X`. -/
noncomputable def levyBridge {Ω : Type*} (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  bridgeFn (fun s ↦ X s ω) t

/-- Unfolding identity for `levyBridge` in terms of `bridgeFn`. -/
theorem levyBridge_def {Ω : Type*} (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    levyBridge X t ω = bridgeFn (fun s ↦ X s ω) t := rfl

/-- Evaluation formula `levyBridge X t ω = X t ω - t * X 1 ω`. -/
theorem levyBridge_apply {Ω : Type*} (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    levyBridge X t ω = X t ω - t * X 1 ω := by rw [levyBridge_def, bridgeFn_def]

/-- At `t = 0`, the bridge evaluates to `X 0 ω`. -/
@[simp]
theorem levyBridge_zero {Ω : Type*} (X : ℝ → Ω → ℝ) (ω : Ω) :
    levyBridge X 0 ω = X 0 ω := by rw [levyBridge_def, bridgeFn_zero]

/-- At `t = 1`, the bridge vanishes identically. -/
@[simp]
theorem levyBridge_one {Ω : Type*} (X : ℝ → Ω → ℝ) (ω : Ω) :
    levyBridge X 1 ω = 0 := by rw [levyBridge_def, bridgeFn_one]

/-- Joint measurability of `(ω, t) ↦ levyBridge X (max t 0) ω` for any process jointly measurable
on `Ω × [0, ∞)`. -/
theorem measurable_uncurry_levyBridge_max_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} (hX : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1)) :
    Measurable (fun p : Ω × ℝ ↦ levyBridge X (max p.2 0) p.1) := by
  simp_rw [levyBridge_apply]
  have h1 : Measurable (fun ω : Ω ↦ X 1 ω) := by
    simpa only [Function.comp_def, max_eq_left zero_le_one, id_eq] using
      hX.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ)))
  exact hX.sub ((measurable_snd.max measurable_const).mul (h1.comp measurable_fst))

/-- Joint measurability of `(ω, t) ↦ levyBridge X (max t 0) ω` for any càdlàg Lévy process. -/
theorem measurable_uncurry_levyBridge_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) :
    Measurable (fun p : Ω × ℝ ↦ levyBridge X (max p.2 0) p.1) :=
  measurable_uncurry_levyBridge_max_of_measurable hX.measurable_uncurry

/-- On `[0, 1]`, the occupation time of `levyBridge X` equals that of its `[0, ∞)`-clamped
modification `t ↦ levyBridge X (max t 0)`. -/
theorem occupationTime_levyBridge_eq_max {Ω : Type*} (X : ℝ → Ω → ℝ) (S : Set ℝ) :
    occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) S =
      occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun t ω ↦ levyBridge X (max t 0) ω) S := by
  ext ω; simp only [occupationTime_def]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [max_eq_left ht.1]

/-- For any process jointly measurable on `Ω × [0, ∞)` and Borel set `S`, the bridge occupation
time on `[0, 1]` is measurable. -/
theorem measurable_occupationTime_levyBridge_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} (hX : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1))
    {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) S) := by
  rw [occupationTime_levyBridge_eq_max]
  exact measurable_occupationTime (measurable_uncurry_levyBridge_max_of_measurable hX) hS

/-- For a càdlàg Lévy process `X` and Borel set `S`, the bridge occupation time on `[0, 1]` is
measurable. -/
theorem measurable_occupationTime_levyBridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) S) :=
  measurable_occupationTime_levyBridge_of_measurable hX.measurable_uncurry hS

/-- The occupation time of `levyBridge X` over `[0, 1]` always lies in `[0, 1]`. -/
theorem occupationTime_levyBridge_mem_Icc {Ω : Type*} (X : ℝ → Ω → ℝ) (S : Set ℝ) (ω : Ω) :
    occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) S ω ∈
      Set.Icc (0 : ℝ) 1 := by
  refine ⟨occupationTime_nonneg _ _ _ _, ?_⟩
  have hle := occupationTime_le_measureReal_univ
    (α := volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) (S := S) ω
  have hmass : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  linarith

end LevyBridgeDefinition

/-! ### 2. Atomlessness propagation for Lévy processes -/

section AtomlessPropagation

/-- Independent addition preserves `NullSingletonClass`: if `U` and `V` are independent under a
probability measure `P` and `P.map U` has no atoms, then `P.map (U + V)` has no atoms. -/
theorem nullSingletonClass_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hUV : IndepFun U V P) (hU_ns : NullSingletonClass (P.map U)) :
    NullSingletonClass (P.map (fun ω ↦ U ω + V ω)) := by
  have _ : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (U ω, V ω)) ((P.map U).prod (P.map V)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hU.aemeasurable)
      (hasLaw_map hV.aemeasurable)).mp hUV
  refine ⟨fun z ↦ ?_⟩
  rw [show (fun ω ↦ U ω + V ω) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (U ω, V ω)) from rfl,
    ← Measure.map_map measurable_add (hU.prodMk hV), hpair.map_eq,
    Measure.map_apply measurable_add (measurableSet_singleton z),
    Measure.prod_apply_symm ((measurableSet_singleton z).preimage measurable_add)]
  have hslice (v : ℝ) :
      (P.map U) ((Prod.mk · v) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {z})) = 0 := by
    rw [show (Prod.mk · v) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {z}) = {z - v} by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_sub_iff_add_eq]]
    exact measure_singleton (z - v)
  simp [hslice]

/-- If `X 1` has no atoms for a Lévy process in probability `X`, then `X (1 / n)` has no atoms for
every positive natural `n ≥ 1`. -/
theorem IsLevyProcessInProb.nullSingletonClass_one_div_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcessInProb P X)
    (h1 : NullSingletonClass (P.map (X 1))) {n : ℕ} (hn : 1 ≤ n) :
    NullSingletonClass (P.map (X (1 / (n : ℝ)))) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨fun a ↦ ?_⟩
  by_contra hne
  have hpos : 0 < P.map (X (1 / (n : ℝ))) {a} := pos_iff_ne_zero.mpr hne
  let τ : Fin (n + 1) → ℝ≥0 := fun k ↦ ⟨(k : ℝ) / (n : ℝ), by positivity⟩
  have hτ_mono : Monotone τ := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)
  let Δ : Fin n → Ω → ℝ := fun j ω ↦ X (τ j.succ) ω - X (τ j.castSucc) ω
  have hΔ_ind : iIndepFun Δ P := hX.hasIndepIncrements n τ hτ_mono
  have hΔ_meas (j : Fin n) : Measurable (Δ j) :=
    (hX.measurable_eval (τ j.succ).2).sub (hX.measurable_eval (τ j.castSucc).2)
  have hΔ_law (j : Fin n) : P.map (Δ j) = P.map (X (1 / (n : ℝ))) := by
    have hstep : (τ j.succ : ℝ) - (τ j.castSucc : ℝ) = 1 / (n : ℝ) := by
      change ((j.succ : ℕ) : ℝ) / (n : ℝ) - ((j.castSucc : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ)
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    simpa [Δ, hstep] using hX.map_sub_eq (τ j.castSucc).2 (hτ_mono (Fin.castSucc_le_succ j))
  have h_inter : P (⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) =
      (P.map (X (1 / (n : ℝ))) {a}) ^ n := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hΔ_ind Finset.univ (sets := fun _ ↦ {a})
      (fun _ _ ↦ measurableSet_singleton a)]
    have hterm (j : Fin n) : P (Δ j ⁻¹' {a}) = P.map (X (1 / (n : ℝ))) {a} := by
      rw [← hΔ_law j, Measure.map_apply (hΔ_meas j) (measurableSet_singleton a)]
    simp [hterm]
  have h_pow_pos : 0 < P (⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) := by
    rw [h_inter]; exact ENNReal.pow_pos hpos n
  have h_sub_ae : (⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) ∩ {ω | X 0 ω = 0} ⊆
      X 1 ⁻¹' {(n : ℝ) * a} := by
    intro ω ⟨hmem, h0⟩
    simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
      forall_true_left] at hmem
    have htele : ∑ j : Fin n, Δ j ω = X 1 ω := by
      have ht := Fin.sum_univ_succ_sub_castSucc (fun k : Fin (n + 1) ↦ X (τ k) ω)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlast : (τ (Fin.last n) : ℝ) = 1 := by
        change ((Fin.last n : ℕ) : ℝ) / (n : ℝ) = 1; simp [div_self hn_ne]
      have hzero : (τ 0 : ℝ) = 0 := by change ((0 : Fin (n + 1)) : ℕ) / (n : ℝ) = 0; simp
      rwa [hlast, hzero, h0, sub_zero] at ht
    have hna : ∑ j : Fin n, Δ j ω = (n : ℝ) * a := by simp [hmem, Finset.sum_const, nsmul_eq_mul]
    simp [Set.mem_preimage, Set.mem_singleton_iff, ← htele, hna]
  have h_meas_zero : P (⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) = 0 := by
    have h_eq : P ((⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) ∩ {ω | X 0 ω = 0}) =
        P (⋂ j ∈ (Finset.univ : Finset (Fin n)), Δ j ⁻¹' {a}) :=
      measure_congr (hX.ae_zero.mono fun ω h0 ↦ by simp [h0])
    rw [← h_eq]
    refine measure_mono_null h_sub_ae ?_
    rw [← Measure.map_apply (hX.measurable_eval zero_le_one) (measurableSet_singleton _)]
    exact measure_singleton ((n : ℝ) * a)
  exact h_pow_pos.ne' h_meas_zero

/-- Atomlessness propagation: if `X 1` has no atoms for a Lévy process in probability `X`, then
`X t` has no atoms for every `t > 0`. -/
theorem IsLevyProcessInProb.nullSingletonClass_eval_of_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcessInProb P X)
    (h1 : NullSingletonClass (P.map (X 1))) {t : ℝ} (ht : 0 < t) :
    NullSingletonClass (P.map (X t)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
  let s : ℝ := 1 / ((k : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  have hs_ns : NullSingletonClass (P.map (X s)) := by
    simpa [s, Nat.cast_add, Nat.cast_one] using
      IsLevyProcessInProb.nullSingletonClass_one_div_nat hX h1 (Nat.succ_pos k)
  have hind : IndepFun (X s) (fun ω ↦ X t ω - X s ω) P :=
    hX.hasIndepIncrements.indepFun_eval_sub (r := (0 : ℝ≥0)) (s := ⟨s, hs_pos.le⟩)
      (t := ⟨t, ht.le⟩) bot_le (show (⟨s, hs_pos.le⟩ : ℝ≥0) ≤ ⟨t, ht.le⟩ from hk.le) hX.ae_zero
  rw [show X t = fun ω ↦ X s ω + (X t ω - X s ω) from funext fun ω ↦ by ring]
  exact nullSingletonClass_add_of_indepFun (hX.measurable_eval hs_pos.le)
    ((hX.measurable_eval ht.le).sub (hX.measurable_eval hs_pos.le)) hind hs_ns

/-- Atomlessness propagation for càdlàg Lévy processes: if `NullSingletonClass (P.map (X 1))`,
then `NullSingletonClass (P.map (X t))` for every `t > 0`. -/
theorem IsLevyProcess.nullSingletonClass_eval_of_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (h1 : NullSingletonClass (P.map (X 1))) {t : ℝ} (ht : 0 < t) :
    NullSingletonClass (P.map (X t)) :=
  IsLevyProcessInProb.nullSingletonClass_eval_of_one hX.isLevyProcessInProb h1 ht

/-- `IsAtomless` version of atomlessness propagation for càdlàg Lévy processes. -/
theorem IsLevyProcess.isAtomless_eval_of_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    [IsAtomless (P.map (X 1))] {t : ℝ} (ht : 0 < t) : IsAtomless (P.map (X t)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval zero_le_one).aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval ht.le).aemeasurable).mpr ‹_›
  exact isAtomless_iff_nullSingletonClass.mpr
    (IsLevyProcess.nullSingletonClass_eval_of_one hX (isAtomless_iff_nullSingletonClass.mp ‹_›) ht)

end AtomlessPropagation

/-! ### 3. Exchangeability of planar gap-increment vectors (Step 1) -/

section IncrementExchangeability

/-- The `m + 2` ordered partition endpoints `0 = u_{m:0} ≤ u_{m:1} ≤ ⋯ ≤ u_{m:m} ≤ u_{m:m+1} = 1`
associated to `u : Fin m → ℝ`. -/
noncomputable def levyBridgeTime {m : ℕ} (u : Fin m → ℝ) (k : Fin (m + 2)) : ℝ :=
  (Fin.cons (0 : ℝ) (Fin.snoc (fun i ↦ orderStatistic i u) (1 : ℝ)) : Fin (m + 2) → ℝ) k

/-- Unfolding identity for `levyBridgeTime`. -/
theorem levyBridgeTime_def {m : ℕ} (u : Fin m → ℝ) (k : Fin (m + 2)) :
    levyBridgeTime u k =
      (Fin.cons (0 : ℝ) (Fin.snoc (fun i ↦ orderStatistic i u) (1 : ℝ)) : Fin (m + 2) → ℝ) k := rfl

/-- The initial endpoint `levyBridgeTime u 0` is `0`. -/
@[simp]
theorem levyBridgeTime_zero {m : ℕ} (u : Fin m → ℝ) : levyBridgeTime u 0 = 0 := by
  rw [levyBridgeTime_def, Fin.cons_zero]

/-- The terminal endpoint `levyBridgeTime u (Fin.last (m + 1))` is `1`. -/
@[simp]
theorem levyBridgeTime_last {m : ℕ} (u : Fin m → ℝ) :
    levyBridgeTime u (Fin.last (m + 1)) = 1 := by
  rw [levyBridgeTime_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- Interior endpoints `levyBridgeTime u i.castSucc.succ` equal `orderStatistic i u`. -/
theorem levyBridgeTime_succ_castSucc {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    levyBridgeTime u i.castSucc.succ = orderStatistic i u := by
  rw [levyBridgeTime_def, Fin.cons_succ, Fin.snoc_castSucc]

/-- Each endpoint `levyBridgeTime u k` is a measurable function of `u`. -/
theorem measurable_levyBridgeTime {m : ℕ} (k : Fin (m + 2)) :
    Measurable (fun u : Fin m → ℝ ↦ levyBridgeTime u k) := by
  induction k using Fin.cases with
  | zero => simp [levyBridgeTime_zero]
  | succ j =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.succ_last, levyBridgeTime_last] using measurable_const
    | cast i => simpa only [levyBridgeTime_succ_castSucc] using measurable_orderStatistic i

/-- When `u i ∈ [0, 1]` for all `i`, every `levyBridgeTime u k` lies in `[0, 1]`. -/
theorem levyBridgeTime_mem_Icc {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin (m + 2)) : levyBridgeTime u k ∈ Set.Icc (0 : ℝ) 1 := by
  induction k using Fin.cases with
  | zero => simp [zero_le_one]
  | succ j =>
    induction j using Fin.lastCases with
    | last => simp [zero_le_one]
    | cast i =>
      rw [levyBridgeTime_succ_castSucc, orderStatistic_def]
      exact hu (Tuple.sort u i)

/-- When `u i ∈ [0, 1]` for all `i`, `levyBridgeTime u` is monotone. -/
theorem levyBridgeTime_monotone {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (levyBridgeTime u) := by
  have hsnoc : Monotone (Fin.snoc (fun i ↦ orderStatistic i u) (1 : ℝ) : Fin (m + 1) → ℝ) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last => obtain rfl := le_antisymm (Fin.le_last b) hab; rfl
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last, orderStatistic_def]
        exact (hu (Tuple.sort u i)).2
      | cast j =>
        simp only [Fin.snoc_castSucc, orderStatistic_def]
        exact Tuple.monotone_sort u (by exact_mod_cast hab)
  intro a b hab
  induction a using Fin.cases with
  | zero => rw [levyBridgeTime_zero]; exact (levyBridgeTime_mem_Icc hu b).1
  | succ i =>
    induction b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos i) hab)).elim
    | succ j =>
      simp only [levyBridgeTime_def, Fin.cons_succ]
      exact hsnoc (Fin.succ_le_succ_iff.mp hab)

/-- The `m + 1` planar gap-increment vectors
`k ↦ (u_{m:k+1} - u_{m:k}, X (u_{m:k+1}) ω - X (u_{m:k}) ω)`. -/
noncomputable def levyBridgeIncrementVec {Ω : Type*} {m : ℕ} (X : ℝ → Ω → ℝ)
    (u : Fin m → ℝ) (k : Fin (m + 1)) (ω : Ω) : ℝ × ℝ :=
  (levyBridgeTime u k.succ - levyBridgeTime u k.castSucc,
    X (levyBridgeTime u k.succ) ω - X (levyBridgeTime u k.castSucc) ω)

/-- Unfolding identity for `levyBridgeIncrementVec`. -/
theorem levyBridgeIncrementVec_def {Ω : Type*} {m : ℕ} (X : ℝ → Ω → ℝ)
    (u : Fin m → ℝ) (k : Fin (m + 1)) (ω : Ω) :
    levyBridgeIncrementVec X u k ω =
      (levyBridgeTime u k.succ - levyBridgeTime u k.castSucc,
        X (levyBridgeTime u k.succ) ω - X (levyBridgeTime u k.castSucc) ω) := rfl

/-- The first coordinate of `levyBridgeIncrementVec X u k ω` is
`tupleSpacings 0 1 (fun i ↦ orderStatistic i u) k`. -/
theorem levyBridgeIncrementVec_fst_eq_tupleSpacings {Ω : Type*} {m : ℕ} (X : ℝ → Ω → ℝ)
    (u : Fin m → ℝ) (k : Fin (m + 1)) (ω : Ω) :
    (levyBridgeIncrementVec X u k ω).1 =
      tupleSpacings 0 1 (fun i ↦ orderStatistic i u) k := by
  rw [levyBridgeIncrementVec_def, tupleSpacings_apply]
  simp_rw [levyBridgeTime_def]

/-- Measurability of the `[0, ∞)`-clamped planar increment family on `Ω × (Fin m → ℝ)` for any
process jointly measurable on `Ω × [0, ∞)`. -/
theorem measurable_uncurry_levyBridgeIncrementVec_max_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} (hX : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1)) (m : ℕ) :
    Measurable (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
      levyBridgeIncrementVec (fun t ω ↦ X (max t 0) ω) p.2 k p.1) := by
  refine Measurable.of_eval fun k ↦ ?_
  have h1 : Measurable (fun p : Ω × (Fin m → ℝ) ↦
      levyBridgeTime p.2 k.succ - levyBridgeTime p.2 k.castSucc) :=
    ((measurable_levyBridgeTime k.succ).comp measurable_snd).sub
      ((measurable_levyBridgeTime k.castSucc).comp measurable_snd)
  have h2 : Measurable (fun p : Ω × (Fin m → ℝ) ↦
      X (max (levyBridgeTime p.2 k.succ) 0) p.1 -
        X (max (levyBridgeTime p.2 k.castSucc) 0) p.1) :=
    (hX.comp (measurable_fst.prodMk
      ((measurable_levyBridgeTime k.succ).comp measurable_snd))).sub
      (hX.comp (measurable_fst.prodMk
        ((measurable_levyBridgeTime k.castSucc).comp measurable_snd)))
  simpa only [levyBridgeIncrementVec_def] using h1.prodMk h2

/-- Measurability of the `[0, ∞)`-clamped planar increment family on `Ω × (Fin m → ℝ)`. -/
theorem measurable_uncurry_levyBridgeIncrementVec_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (m : ℕ) :
    Measurable (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
      levyBridgeIncrementVec (fun t ω ↦ X (max t 0) ω) p.2 k p.1) :=
  measurable_uncurry_levyBridgeIncrementVec_max_of_measurable hX.measurable_uncurry m

private lemma ae_mem_Ioc_pi_uniformMeasure (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1), ∀ i : Fin m, u i ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ uniformMeasure 0 1) i).quasiMeasurePreserving.ae
      ae_mem_Ioc_uniformMeasure

private lemma ae_mem_Icc_pi_uniformMeasure (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1), ∀ i : Fin m, u i ∈ Set.Icc (0 : ℝ) 1 :=
  (ae_mem_Ioc_pi_uniformMeasure m).mono fun _ hu i ↦ Set.Ioc_subset_Icc_self (hu i)

private lemma ae_levyBridgeIncrementVec_eq_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (m : ℕ) :
    (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦ levyBridgeIncrementVec X p.2 k p.1)
      =ᵐ[P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)]
      (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
        levyBridgeIncrementVec (fun t ω ↦ X (max t 0) ω) p.2 k p.1) := by
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_mem_Icc_pi_uniformMeasure m)] with ⟨ω, u⟩ hu
  ext k <;> simp [levyBridgeIncrementVec_def, max_eq_left (levyBridgeTime_mem_Icc hu _).1]

/-- A.e.-measurability of the un-clamped planar increment family under
`P.prod (Measure.pi fun _ ↦ uniformMeasure 0 1)` for processes jointly measurable on `Ω × [0, ∞)`.
-/
theorem aemeasurable_levyBridgeIncrementVec_prod_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1)) (m : ℕ) :
    AEMeasurable (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
      levyBridgeIncrementVec X p.2 k p.1)
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)) :=
  (measurable_uncurry_levyBridgeIncrementVec_max_of_measurable hX m).aemeasurable.congr
    (ae_levyBridgeIncrementVec_eq_max m).symm

/-- A.e.-measurability of the un-clamped planar increment family under
`P.prod (Measure.pi fun _ ↦ uniformMeasure 0 1)`. -/
theorem aemeasurable_levyBridgeIncrementVec_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (m : ℕ) :
    AEMeasurable (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
      levyBridgeIncrementVec X p.2 k p.1)
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)) :=
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  aemeasurable_levyBridgeIncrementVec_prod_of_measurable hX.measurable_uncurry m

private noncomputable def levyMarginalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (t : ℝ) : ProbabilityMeasure ℝ :=
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  ⟨P.map (fun ω ↦ X (max t 0) ω),
    (Measure.isProbabilityMeasure_map_iff
      (hX.measurable_eval (le_max_right t 0)).aemeasurable).mpr inferInstance⟩

private lemma measurable_levyMarginalProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) :
    Measurable (levyMarginalProb hX) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_)
  change Measurable (fun t : ℝ ↦ (P.map (fun ω ↦ X (max t 0) ω)) S)
  simp_rw [Measure.map_apply (hX.measurable_eval (le_max_right _ 0)) hS]
  have hset : MeasurableSet {p : Ω × ℝ | X (max p.2 0) p.1 ∈ S} := hX.measurable_uncurry hS
  have heq : (fun t : ℝ ↦ P ((fun ω ↦ X (max t 0) ω) ⁻¹' S)) =
      fun t : ℝ ↦ ∫⁻ ω : Ω, ({p : Ω × ℝ | X (max p.2 0) p.1 ∈ S}.indicator 1) (ω, t) ∂P := by
    ext t
    rw [← lintegral_indicator_one ((hX.measurable_eval (le_max_right t 0)) hS)]
    refine lintegral_congr fun ω ↦ by by_cases hω : X (max t 0) ω ∈ S <;> simp [hω]
  rw [heq]
  exact Measurable.lintegral_prod_left' (measurable_const.indicator hset)

private noncomputable def levyGapKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℝ) (m : ℕ) (δ : Fin (m + 1) → ℝ) :
    Measure (Fin (m + 1) → ℝ × ℝ) :=
  Measure.pi fun k : Fin (m + 1) ↦
    (Measure.dirac (δ k)).prod (P.map (fun ω ↦ X (max (δ k) 0) ω))

private lemma measurable_levyGapKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (m : ℕ) :
    Measurable (levyGapKernel P X m) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ν : Fin (m + 1) → (Fin (m + 1) → ℝ) → ProbabilityMeasure (ℝ × ℝ) := fun k δ ↦
    ProbabilityMeasure.prod ⟨Measure.dirac (δ k), inferInstance⟩ (levyMarginalProb hX (δ k))
  have hν (k : Fin (m + 1)) : Measurable (ν k) := by
    have hd : Measurable (fun δ : Fin (m + 1) → ℝ ↦
        (⟨Measure.dirac (δ k), inferInstance⟩ : ProbabilityMeasure ℝ)) :=
      (Measure.measurable_dirac.comp (measurable_pi_apply k)).subtype_mk
    exact (ProbabilityMeasure.measurable_fun_prod.comp
      (hd.prodMk ((measurable_levyMarginalProb hX).comp (measurable_pi_apply k)))).subtype_mk
  have heq : levyGapKernel P X m = fun δ ↦ (ProbabilityMeasure.pi fun k ↦ ν k δ).toMeasure := by
    ext δ S
    simp only [levyGapKernel, ν, levyMarginalProb, ProbabilityMeasure.toMeasure_pi]
    rfl
  rw [heq]
  exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν

private lemma map_perm_pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (π : Equiv.Perm ι) :
    (Measure.pi μ).map (fun y k ↦ y (π k)) = Measure.pi fun k ↦ μ (π k) := by
  have hm : Measurable (fun y : ι → α ↦ fun k ↦ y (π k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (π k)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun y : ι → α ↦ fun k ↦ y (π k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ s (π.symm i) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i ↦ by simpa using h (π.symm i), fun h k ↦ by simpa using h (π k)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact (Equiv.prod_comp π (fun k ↦ μ k (s (π.symm k)))).symm.trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

private lemma map_perm_levyGapKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (δ : Fin (m + 1) → ℝ) :
    (levyGapKernel P X m δ).map (fun y k ↦ y (π k)) = levyGapKernel P X m (fun k ↦ δ (π k)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ (k : Fin (m + 1)) :
      IsProbabilityMeasure ((Measure.dirac (δ k)).prod (P.map (fun ω ↦ X (max (δ k) 0) ω))) := by
    have _ : IsProbabilityMeasure (P.map (fun ω ↦ X (max (δ k) 0) ω)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hX.measurable_eval (le_max_right _ 0)).aemeasurable).mpr inferInstance
    infer_instance
  exact map_perm_pi _ π

private lemma map_levyBridgeIncrementVec_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {m : ℕ} {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    P.map (fun ω k ↦ levyBridgeIncrementVec X u k ω) =
      levyGapKernel P X m (tupleSpacings 0 1 (fun i ↦ orderStatistic i u)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let τ : Fin (m + 2) → ℝ≥0 := fun k ↦ ⟨levyBridgeTime u k, (levyBridgeTime_mem_Icc hu k).1⟩
  have hτ_mono : Monotone τ := fun a b hab ↦ levyBridgeTime_monotone hu hab
  let Δ : Fin (m + 1) → Ω → ℝ := fun k ω ↦
    X (levyBridgeTime u k.succ) ω - X (levyBridgeTime u k.castSucc) ω
  have hΔ_ind : iIndepFun Δ P := hX.hasIndepIncrements (m + 1) τ hτ_mono
  have hΔ_meas (k : Fin (m + 1)) : Measurable (Δ k) :=
    (hX.measurable_eval (levyBridgeTime_mem_Icc hu k.succ).1).sub
      (hX.measurable_eval (levyBridgeTime_mem_Icc hu k.castSucc).1)
  let δ : Fin (m + 1) → ℝ := tupleSpacings 0 1 (fun i ↦ orderStatistic i u)
  have hstep_δ (k : Fin (m + 1)) :
      levyBridgeTime u k.succ - levyBridgeTime u k.castSucc = δ k := by
    change levyBridgeTime u k.succ - levyBridgeTime u k.castSucc =
      tupleSpacings 0 1 (fun i ↦ orderStatistic i u) k
    rw [tupleSpacings_apply]; simp_rw [← levyBridgeTime_def]
  have hδ_nonneg (k : Fin (m + 1)) : 0 ≤ δ k := by
    rw [← hstep_δ k]; exact sub_nonneg.mpr (levyBridgeTime_monotone hu (Fin.castSucc_le_succ k))
  have hΔ_law (k : Fin (m + 1)) :
      HasLaw (Δ k) (P.map (fun ω ↦ X (max (δ k) 0) ω)) P := by
    refine ⟨(hΔ_meas k).aemeasurable, ?_⟩
    rw [max_eq_left (hδ_nonneg k), ← hstep_δ k]
    exact hX.map_sub_eq (levyBridgeTime_mem_Icc hu k.castSucc).1
      (levyBridgeTime_monotone hu (Fin.castSucc_le_succ k))
  have hΔ_pi : P.map (fun ω k ↦ Δ k ω) =
      Measure.pi fun k ↦ P.map (fun ω ↦ X (max (δ k) 0) ω) :=
    (hΔ_ind.hasLaw_pi hΔ_law).map_eq
  let Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ × ℝ) := fun y k ↦ (δ k, y k)
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun k ↦ measurable_const.prodMk (measurable_pi_apply k)
  have hcomp : (fun ω k ↦ levyBridgeIncrementVec X u k ω) = Φ ∘ fun ω k ↦ Δ k ω := by
    ext ω k
    · exact levyBridgeIncrementVec_fst_eq_tupleSpacings X u k ω
    · simp [Φ, levyBridgeIncrementVec_def, Δ]
  rw [hcomp, ← Measure.map_map hΦ (Measurable.of_eval hΔ_meas), hΔ_pi]
  have _ (k : Fin (m + 1)) : IsProbabilityMeasure (P.map (fun ω ↦ X (max (δ k) 0) ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      (hX.measurable_eval (le_max_right _ 0)).aemeasurable).mpr inferInstance
  have _ (k : Fin (m + 1)) :
      IsProbabilityMeasure ((Measure.dirac (δ k)).prod (P.map (fun ω ↦ X (max (δ k) 0) ω))) :=
    inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs),
    show Φ ⁻¹' Set.univ.pi s = Set.univ.pi fun k ↦ Prod.mk (δ k) ⁻¹' s k by ext y; simp [Φ],
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change (P.map (fun ω ↦ X (max (δ k) 0) ω)) (Prod.mk (δ k) ⁻¹' s k) =
    ((Measure.dirac (δ k)).prod (P.map (fun ω ↦ X (max (δ k) 0) ω))) (s k)
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (hs k)]

/-- Product-space exchangeability: under `P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)`,
the `(m + 1)`-tuple of planar gap-increment vectors
`(U_{m:k} - U_{m:k-1}, X_{U_{m:k}} - X_{U_{m:k-1}})` is exchangeable. -/
theorem map_perm_levyBridgeIncrementVec_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (m : ℕ) (π : Equiv.Perm (Fin (m + 1))) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
        (fun p k ↦ levyBridgeIncrementVec X p.2 (π k) p.1) =
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
        (fun p k ↦ levyBridgeIncrementVec X p.2 k p.1) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  let Q : Measure (Ω × (Fin m → ℝ)) := P.prod μU
  let zmax : Ω × (Fin m → ℝ) → Fin (m + 1) → ℝ × ℝ := fun p k ↦
    levyBridgeIncrementVec (fun t ω ↦ X (max t 0) ω) p.2 k p.1
  have hzmax : Measurable zmax := measurable_uncurry_levyBridgeIncrementVec_max hX m
  have hperm_m : Measurable (fun y : Fin (m + 1) → ℝ × ℝ ↦ fun k ↦ y (π k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (π k)
  have hL : Q.map (fun p k ↦ levyBridgeIncrementVec X p.2 (π k) p.1) =
      (Q.map zmax).map (fun y k ↦ y (π k)) := by
    rw [Measure.map_map hperm_m hzmax]
    refine Measure.map_congr ?_
    filter_upwards [ae_levyBridgeIncrementVec_eq_max (P := P) (X := X) m] with p hp
    ext k <;> simp [Function.comp_apply, zmax, congrFun hp (π k)]
  have hR : Q.map (fun p k ↦ levyBridgeIncrementVec X p.2 k p.1) = Q.map zmax :=
    Measure.map_congr (ae_levyBridgeIncrementVec_eq_max m)
  rw [hL, hR]
  let δ : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦
    tupleSpacings 0 1 (fun i ↦ orderStatistic i u)
  have hδ : Measurable δ :=
    (measurable_tupleSpacings 0 1).comp (Measurable.of_eval measurable_orderStatistic)
  have h_eval (A : Set (Fin (m + 1) → ℝ × ℝ)) (hA : MeasurableSet A) :
      (Q.map zmax) A = ∫⁻ u, levyGapKernel P X m (δ u) A ∂μU := by
    rw [Measure.map_apply hzmax hA, Measure.prod_apply_symm (hzmax hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Icc_pi_uniformMeasure m] with u hu
    have hzu : (fun ω ↦ zmax (ω, u)) = fun ω k ↦ levyBridgeIncrementVec X u k ω := by
      ext ω k <;>
        simp [zmax, levyBridgeIncrementVec_def, max_eq_left (levyBridgeTime_mem_Icc hu _).1]
    have hzm : Measurable (fun ω ↦ zmax (ω, u)) :=
      hzmax.comp (measurable_id.prodMk measurable_const)
    change P ((fun ω ↦ zmax (ω, u)) ⁻¹' A) = _
    rw [← Measure.map_apply hzm hA, hzu, map_levyBridgeIncrementVec_fixed hX hu]
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.toMeasurableEquiv
  let ePerm : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (π k)
  have hePerm : Measurable ePerm :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (π k)).continuous.measurable)
  have h_eδ : Measurable (fun u ↦ e.symm (δ u)) := e.symm.measurable.comp hδ
  have hdir : μU.map (fun u ↦ e.symm (δ u)) = dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ)) :=
    map_tupleSpacings_orderStatistics_pi_uniformMeasure m
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hperm_m hA, h_eval _ (hperm_m hA), h_eval A hA]
  have hK (B : Set (Fin (m + 1) → ℝ × ℝ)) (hB : MeasurableSet B) :
      ∫⁻ u, levyGapKernel P X m (δ u) B ∂μU =
        ∫⁻ x, levyGapKernel P X m (e x) B
          ∂(dirichletMeasure fun _ : Fin (m + 1) ↦ (1 : ℝ)) := by
    rw [← hdir, lintegral_map _ h_eδ]
    · exact lintegral_congr fun u ↦ by rw [e.apply_symm_apply]
    · exact ((Measure.measurable_coe hB).comp (measurable_levyGapKernel hX m)).comp e.measurable
  rw [hK _ (hperm_m hA), hK A hA]
  have hcongr (x : EuclideanSpace ℝ (Fin (m + 1))) :
      levyGapKernel P X m (e x) ((fun y k ↦ y (π k)) ⁻¹' A) =
        levyGapKernel P X m (e (ePerm x)) A := by
    rw [← Measure.map_apply hperm_m hA, map_perm_levyGapKernel hX]; rfl
  simp_rw [hcongr]
  conv_rhs => rw [← map_perm_dirichletMeasure_ones (m := m) π]
  rw [lintegral_map _ hePerm]
  exact ((Measure.measurable_coe hA).comp (measurable_levyGapKernel hX m)).comp e.measurable

/-- Product-space cyclic-shift invariance of `levyBridgeIncrementVec` under `k ↦ k + r`. -/
theorem map_cyclicShift_levyBridgeIncrementVec_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (m : ℕ) (r : Fin (m + 1)) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
        (fun p k ↦ levyBridgeIncrementVec X p.2 (k + r) p.1) =
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
        (fun p k ↦ levyBridgeIncrementVec X p.2 k p.1) :=
  map_perm_levyBridgeIncrementVec_prod hX m (Equiv.addRight r)

private abbrev levyCadlagPathSpace := {f : ℝ≥0 → ℝ // IsCadlag f ∧ f 0 = 0}

private noncomputable def levyCadlagPathMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (ω : Ω) : levyCadlagPathSpace :=
  ⟨fun t : ℝ≥0 ↦ X (t : ℝ) ω, hX.isCadlag ω, by simpa using hX.zero_apply ω⟩

private noncomputable def levyCadlagCoord (t : ℝ) (w : levyCadlagPathSpace) : ℝ :=
  w.1 t.toNNReal

private lemma measurable_levyCadlagPathMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) :
    Measurable (levyCadlagPathMap hX) :=
  (measurable_pi_iff.mpr fun t : ℝ≥0 ↦ hX.measurable_eval t.2).subtype_mk

private lemma isLevyProcess_levyCadlagCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) :
    IsLevyProcess (P.map (levyCadlagPathMap hX)) levyCadlagCoord := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hZ : Measurable (levyCadlagPathMap hX) := measurable_levyCadlagPathMap hX
  let PZ : Measure levyCadlagPathSpace := P.map (levyCadlagPathMap hX)
  have _ : IsProbabilityMeasure PZ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hXZ_meas (t : ℝ) : Measurable (levyCadlagCoord t) :=
    (measurable_pi_apply t.toNNReal).comp measurable_subtype_coe
  have hXZ_apply {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
      levyCadlagCoord t (levyCadlagPathMap hX ω) = X t ω := by
    simp [levyCadlagCoord, levyCadlagPathMap, Real.coe_toNNReal t ht]
  refine ⟨⟨inferInstance, fun t _ ↦ hXZ_meas t,
    ae_of_all _ fun w ↦ by simp [levyCadlagCoord, w.2.2],
    fun n τ hτ ↦ ?_, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun w ↦ by simpa [levyCadlagCoord, Real.toNNReal_coe] using w.2.1,
    fun w ↦ by simp [levyCadlagCoord, w.2.2]⟩
  · have hid : iIndepFun (fun (i : Fin n) ω ↦
        levyCadlagCoord (τ i.succ : ℝ) (levyCadlagPathMap hX ω) -
          levyCadlagCoord (τ i.castSucc : ℝ) (levyCadlagPathMap hX ω)) P := by
      simpa only [levyCadlagCoord, levyCadlagPathMap, Real.toNNReal_coe] using
        hX.hasIndepIncrements n τ hτ
    refine (iIndepFun_iff_hasLaw_pi_pi fun i ↦
      hasLaw_map ((hXZ_meas _).sub (hXZ_meas _)).aemeasurable).mpr ?_
    have hlaw_z : HasLaw
        (fun ω (i : Fin n) ↦ levyCadlagCoord (τ i.succ : ℝ) (levyCadlagPathMap hX ω) -
          levyCadlagCoord (τ i.castSucc : ℝ) (levyCadlagPathMap hX ω))
        (Measure.pi fun (i : Fin n) ↦ P.map (fun ω ↦
          levyCadlagCoord (τ i.succ : ℝ) (levyCadlagPathMap hX ω) -
            levyCadlagCoord (τ i.castSucc : ℝ) (levyCadlagPathMap hX ω))) P :=
      hid.hasLaw_pi fun i ↦ hasLaw_map (((hXZ_meas _).sub (hXZ_meas _)).comp hZ).aemeasurable
    have hdiff_m : Measurable (fun w (i : Fin n) ↦
        (levyCadlagCoord (τ i.succ : ℝ) - levyCadlagCoord (τ i.castSucc : ℝ)) w) :=
      Measurable.of_eval fun i ↦ (hXZ_meas _).sub (hXZ_meas _)
    refine ⟨hdiff_m.aemeasurable, ?_⟩
    rw [Measure.map_map hdiff_m hZ]
    have hmap_i (i : Fin n) :
        (P.map (levyCadlagPathMap hX)).map
            (levyCadlagCoord (τ i.succ : ℝ) - levyCadlagCoord (τ i.castSucc : ℝ)) =
          P.map (fun ω ↦ levyCadlagCoord (τ i.succ : ℝ) (levyCadlagPathMap hX ω) -
            levyCadlagCoord (τ i.castSucc : ℝ) (levyCadlagPathMap hX ω)) :=
      Measure.map_map ((hXZ_meas _).sub (hXZ_meas _)) hZ
    simp_rw [hmap_i]; exact hlaw_z.map_eq
  · have hsub_map : PZ.map (fun w ↦ levyCadlagCoord t w - levyCadlagCoord s w) =
        P.map (fun ω ↦ levyCadlagCoord t (levyCadlagPathMap hX ω) -
          levyCadlagCoord s (levyCadlagPathMap hX ω)) :=
      Measure.map_map ((hXZ_meas t).sub (hXZ_meas s)) hZ
    rw [hsub_map, Measure.map_map (hXZ_meas (t - s)) hZ]
    change P.map (fun ω ↦ levyCadlagCoord t (levyCadlagPathMap hX ω) -
        levyCadlagCoord s (levyCadlagPathMap hX ω)) =
      P.map (fun ω ↦ levyCadlagCoord (t - s) (levyCadlagPathMap hX ω))
    simp_rw [hXZ_apply (hs.trans hst), hXZ_apply hs, hXZ_apply (sub_nonneg.mpr hst)]
    exact hX.map_sub_eq hs hst
  · refine (hX.tendsto_measure_norm_sub_gt ht hε).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    simp_rw [← hXZ_apply hs, ← hXZ_apply ht]
    exact (Measure.map_apply hZ (measurableSet_lt measurable_const
      ((hXZ_meas s).sub (hXZ_meas t)).norm)).symm

/-- Random-variable exchangeability: if `U` is an i.i.d. `uniformMeasure 0 1` tuple independent of
the càdlàg Lévy process `(X_t)_{t ≥ 0}`, then `k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) k ω`
is exchangeable. -/
theorem map_perm_levyBridgeIncrementVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {m : ℕ} {U : Fin m → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω (t : ℝ≥0) ↦ X t ω) P)
    (π : Equiv.Perm (Fin (m + 1))) :
    P.map (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) (π k) ω) =
      P.map (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) k ω) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hZ : Measurable (levyCadlagPathMap hX) := measurable_levyCadlagPathMap hX
  have hXZ : IsLevyProcess (P.map (levyCadlagPathMap hX)) levyCadlagCoord :=
    isLevyProcess_levyCadlagCoord hX
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  have hUZ : IndepFun (fun ω i ↦ U i ω) (levyCadlagPathMap hX) P := by
    rw [IndepFun_iff_Indep] at hUX ⊢
    simpa [levyCadlagPathSpace, Subtype.instMeasurableSpace, MeasurableSpace.comap_comp,
      Function.comp_def, levyCadlagPathMap] using hUX
  have hpair : HasLaw (fun ω ↦ (levyCadlagPathMap hX ω, fun i ↦ U i ω))
      ((P.map (levyCadlagPathMap hX)).prod μU) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable) (hU_ind.hasLaw_pi hU_law)).mp
      hUZ.symm
  have hU_mem : ∀ᵐ ω ∂P, ∀ i : Fin m, U i ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦
      ((ae_map_iff (hU_law i).aemeasurable measurableSet_Ioc).mp
        ((hU_law i).map_eq ▸ ae_mem_Ioc_uniformMeasure)).mono fun _ h ↦ Set.Ioc_subset_Icc_self h
  have heq (σ : Equiv.Perm (Fin (m + 1))) :
      (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) (σ k) ω) =ᵐ[P]
        (fun p k ↦ levyBridgeIncrementVec levyCadlagCoord p.2 (σ k) p.1) ∘
          (fun ω ↦ (levyCadlagPathMap hX ω, fun i ↦ U i ω)) := by
    filter_upwards [hU_mem] with ω hω
    ext k
    · rfl
    · simp only [Function.comp_apply, levyBridgeIncrementVec_def, levyCadlagCoord,
        levyCadlagPathMap]
      rw [Real.coe_toNNReal _ (levyBridgeTime_mem_Icc hω (σ k).succ).1,
        Real.coe_toNNReal _ (levyBridgeTime_mem_Icc hω (σ k).castSucc).1]
  have hfmax_id : (fun p : levyCadlagPathSpace × (Fin m → ℝ) ↦
      fun k : Fin (m + 1) ↦ levyBridgeIncrementVec levyCadlagCoord p.2 k p.1) =
      fun p k ↦ levyBridgeIncrementVec (fun t w ↦ levyCadlagCoord (max t 0) w) p.2 k p.1 := by
    ext p k
    · rfl
    · simp only [levyBridgeIncrementVec_def, levyCadlagCoord]
      have hmax (r : ℝ) : (max r 0).toNNReal = r.toNNReal := by
        by_cases hr : 0 ≤ r
        · rw [max_eq_left hr]
        · rw [max_eq_right (not_le.mp hr).le, Real.toNNReal_of_nonpos (not_le.mp hr).le,
            Real.toNNReal_zero]
      simp [hmax]
  have hfmax : Measurable (fun p : levyCadlagPathSpace × (Fin m → ℝ) ↦
      fun k : Fin (m + 1) ↦ levyBridgeIncrementVec levyCadlagCoord p.2 k p.1) := by
    rw [hfmax_id]; exact measurable_uncurry_levyBridgeIncrementVec_max hXZ m
  have hfmax_π : Measurable (fun p : levyCadlagPathSpace × (Fin m → ℝ) ↦
      fun k : Fin (m + 1) ↦ levyBridgeIncrementVec levyCadlagCoord p.2 (π k) p.1) :=
    (Measurable.of_eval fun k ↦ measurable_pi_apply (π k)).comp hfmax
  have heq_id : (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) k ω) =ᵐ[P]
      (fun p k ↦ levyBridgeIncrementVec levyCadlagCoord p.2 k p.1) ∘
        (fun ω ↦ (levyCadlagPathMap hX ω, fun i ↦ U i ω)) := heq (Equiv.refl _)
  rw [Measure.map_congr (heq π), Measure.map_congr heq_id,
    ← AEMeasurable.map_map_of_aemeasurable hfmax_π.aemeasurable hpair.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hfmax.aemeasurable hpair.aemeasurable, hpair.map_eq]
  exact map_perm_levyBridgeIncrementVec_prod hXZ m π

/-- Random-variable cyclic-shift invariance of `levyBridgeIncrementVec` under `k ↦ k + r`. -/
theorem map_cyclicShift_levyBridgeIncrementVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {m : ℕ} {U : Fin m → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω (t : ℝ≥0) ↦ X t ω) P) (r : Fin (m + 1)) :
    P.map (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) (k + r) ω) =
      P.map (fun ω k ↦ levyBridgeIncrementVec X (fun i ↦ U i ω) k ω) :=
  map_perm_levyBridgeIncrementVec hX hU_ind hU_law hUX (Equiv.addRight r)

end IncrementExchangeability

/-! ### 4. Almost-sure skewness of planar increment vectors -/

section AlmostSureSkewness

/-- The set of skew planar vector families `z : Fin n → ℝ × ℝ` is Borel measurable. -/
theorem measurableSet_isSkewVecs {n : ℕ} :
    MeasurableSet {z : Fin n → ℝ × ℝ | IsSkewVecs z} := by
  let S : Finset (Fin n) → (Fin n → ℝ × ℝ) → ℝ × ℝ := fun M z ↦ ∑ k ∈ M, z k
  have hS (M : Finset (Fin n)) : Measurable (S M) :=
    Finset.measurable_sum M fun k _ ↦ measurable_pi_apply k
  have hcross (M M' : Finset (Fin n)) :
      Measurable (fun z : Fin n → ℝ × ℝ ↦ crossProd2D (S M' z) (S M z)) := by
    simp_rw [crossProd2D_def]
    exact ((measurable_fst.comp (hS M')).mul (measurable_snd.comp (hS M))).sub
      ((measurable_snd.comp (hS M')).mul (measurable_fst.comp (hS M)))
  have heq : {z : Fin n → ℝ × ℝ | IsSkewVecs z} =
      ⋂ M : Finset (Fin n), ⋂ M' ∈ (Finset.univ : Finset (Finset (Fin n))).filter (· ≠ M),
        ({z | S M z = 0 ∧ S M' z = 0}ᶜ ∩
          {z | S M z ≠ 0 ∧ S M' z ≠ 0 ∧ crossProd2D (S M' z) (S M z) = 0}ᶜ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_compl_iff, not_and]
    constructor
    · intro hz M M' hne
      refine ⟨fun h0 h0' ↦ hne.symm (hz M M' 1 one_ne_zero (by
          change S M z = (1 * (S M' z).1, 1 * (S M' z).2); ext <;> simp [h0, h0'])),
        fun hM hM' hcp ↦ ?_⟩
      obtain ⟨c, hc⟩ := (crossProd2D_eq_zero_iff hM').mp hcp
      have hc0 : c ≠ 0 := fun h0 ↦ hM (by ext <;> simp [hc, h0])
      exact hne.symm (hz M M' c hc0 hc)
    · intro hz M M' c hc hEq
      by_contra hne
      have hbad := hz M M' (Ne.symm hne)
      change S M z = (c * (S M' z).1, c * (S M' z).2) at hEq
      by_cases hM' : S M' z = 0
      · exact hbad.1 (by simp [hEq, hM']) hM'
      · have hM : S M z ≠ 0 := fun h0 ↦ hM' <| by
          rw [h0] at hEq
          exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst hEq).symm).resolve_left hc)
            ((mul_eq_zero.mp (congrArg Prod.snd hEq).symm).resolve_left hc)
        exact hbad.2 hM hM' (by rw [hEq, crossProd2D_def]; ring)
  rw [heq]
  refine MeasurableSet.iInter fun M ↦ MeasurableSet.biInter (Set.to_countable _) fun M' _ ↦ ?_
  have hs0 (K : Finset (Fin n)) : MeasurableSet {z : Fin n → ℝ × ℝ | S K z = 0} :=
    measurableSet_eq_fun (hS K) measurable_const
  exact ((hs0 M).inter (hs0 M')).compl.inter
    (((hs0 M).compl.inter ((hs0 M').compl.inter
      (measurableSet_eq_fun (hcross M M') measurable_const))).compl)

private lemma measure_linear_comb_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Δ : Fin (m + 1) → Ω → ℝ}
    (hΔ_ind : iIndepFun Δ P) (hΔ_meas : ∀ k, Measurable (Δ k))
    (β : Fin (m + 1) → ℝ) {k₀ : Fin (m + 1)} (hβ : β k₀ ≠ 0)
    (hk₀ : NullSingletonClass (P.map (Δ k₀))) :
    P {ω | ∑ k : Fin (m + 1), β k * Δ k ω = 0} = 0 := by
  let ν : Fin (m + 1) → Measure ℝ := fun k ↦ P.map (Δ k)
  have _ (k : Fin (m + 1)) : IsProbabilityMeasure (ν k) :=
    (Measure.isProbabilityMeasure_map_iff (hΔ_meas k).aemeasurable).mpr inferInstance
  have hΔ_pi : P.map (fun ω k ↦ Δ k ω) = Measure.pi ν :=
    (hΔ_ind.hasLaw_pi fun k ↦ hasLaw_map (hΔ_meas k).aemeasurable).map_eq
  let A : Set (Fin (m + 1) → ℝ) := {x | ∑ k : Fin (m + 1), β k * x k = 0}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
    measurable_const
  have hP_eq : P {ω | ∑ k : Fin (m + 1), β k * Δ k ω = 0} = (Measure.pi ν) A := by
    rw [← hΔ_pi, Measure.map_apply (Measurable.of_eval hΔ_meas) hA_meas]; rfl
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀).symm
  rw [hP_eq, ← (measurePreserving_piFinSuccAbove ν k₀).symm.map_eq,
    Measure.map_apply e.measurable hA_meas, Measure.prod_apply_symm (e.measurable hA_meas)]
  have hslice (y : Fin m → ℝ) : ν k₀ ((Prod.mk · y) ⁻¹' (e ⁻¹' A)) = 0 := by
    let c : ℝ := -(∑ j : Fin m, β (k₀.succAbove j) * y j) / β k₀
    refine measure_mono_null (fun a ha ↦ ?_) (measure_singleton (μ := ν k₀) c)
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq] at ha
    rw [Fin.sum_univ_succAbove _ k₀] at ha
    have ha0 : e (a, y) k₀ = a := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have haj (j : Fin m) : e (a, y) (k₀.succAbove j) = y j := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [ha0, haj] at ha
    exact Set.mem_singleton_iff.mpr (eq_div_of_mul_eq hβ (by linarith))
  simp [hslice]

private lemma ae_pos_tupleSpacings_orderStatistics_pi_uniformMeasure (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1),
      ∀ k : Fin (m + 1), 0 < tupleSpacings 0 1 (fun i ↦ orderStatistic i u) k := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.toMeasurableEquiv
  have hm : Measurable (fun u : Fin m → ℝ ↦
      e.symm (tupleSpacings 0 1 (fun i ↦ orderStatistic i u))) :=
    e.symm.measurable.comp ((measurable_tupleSpacings 0 1).comp
      (Measurable.of_eval measurable_orderStatistic))
  have hpos : ∀ᵐ x ∂dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ)),
      ∀ k : Fin (m + 1), 0 < x k := ae_pos_dirichletMeasure
  rw [← map_tupleSpacings_orderStatistics_pi_uniformMeasure m] at hpos
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ k : Fin (m + 1), 0 < x k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable
  filter_upwards [(ae_map_iff hm.aemeasurable hset).mp hpos] with u hu k
  simpa [e] using hu k

/-- Almost-sure skewness of planar gap increments: if `X 1` has no atoms, then for
`P × (uniformMeasure 0 1)^m`-almost every `(ω, u)`, the `(m + 1)`-tuple of planar increments
`levyBridgeIncrementVec X u · ω` satisfies `IsSkewVecs`. -/
theorem ae_isSkewVecs_levyBridgeIncrementVec_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (h1 : NullSingletonClass (P.map (X 1))) (m : ℕ) :
    ∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)),
      IsSkewVecs (fun k : Fin (m + 1) ↦ levyBridgeIncrementVec X p.2 k p.1) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  let Q : Measure (Ω × (Fin m → ℝ)) := P.prod μU
  let zmax : Ω × (Fin m → ℝ) → Fin (m + 1) → ℝ × ℝ := fun p k ↦
    levyBridgeIncrementVec (fun t ω ↦ X (max t 0) ω) p.2 k p.1
  have hzmax : Measurable zmax := measurable_uncurry_levyBridgeIncrementVec_max hX m
  have hbad_meas : MeasurableSet {p : Ω × (Fin m → ℝ) | ¬ IsSkewVecs (zmax p)} :=
    (hzmax measurableSet_isSkewVecs).compl
  have hnull_max : Q {p | ¬ IsSkewVecs (zmax p)} = 0 := by
    rw [Measure.prod_apply_symm hbad_meas]
    have hzero_u : ∀ᵐ u ∂μU, P ((Prod.mk · u) ⁻¹' {p | ¬ IsSkewVecs (zmax p)}) = 0 := by
      filter_upwards [ae_mem_Icc_pi_uniformMeasure m,
        ae_pos_tupleSpacings_orderStatistics_pi_uniformMeasure m] with u hu hpos
      let τ : Fin (m + 2) → ℝ≥0 := fun k ↦ ⟨levyBridgeTime u k, (levyBridgeTime_mem_Icc hu k).1⟩
      let Δ : Fin (m + 1) → Ω → ℝ := fun k ω ↦
        X (levyBridgeTime u k.succ) ω - X (levyBridgeTime u k.castSucc) ω
      have hΔ_ind : iIndepFun Δ P :=
        hX.hasIndepIncrements (m + 1) τ fun _ _ hab ↦ levyBridgeTime_monotone hu hab
      have hΔ_meas (k : Fin (m + 1)) : Measurable (Δ k) :=
        (hX.measurable_eval (levyBridgeTime_mem_Icc hu k.succ).1).sub
          (hX.measurable_eval (levyBridgeTime_mem_Icc hu k.castSucc).1)
      let δ : Fin (m + 1) → ℝ := tupleSpacings 0 1 (fun i ↦ orderStatistic i u)
      have hΔ_ns (k : Fin (m + 1)) : NullSingletonClass (P.map (Δ k)) := by
        have hstep : levyBridgeTime u k.succ - levyBridgeTime u k.castSucc = δ k := by
          change levyBridgeTime u k.succ - levyBridgeTime u k.castSucc =
            tupleSpacings 0 1 (fun i ↦ orderStatistic i u) k
          rw [tupleSpacings_apply]; simp_rw [← levyBridgeTime_def]
        rw [show P.map (Δ k) = P.map (X (δ k)) by
          rw [← hstep]
          exact hX.map_sub_eq (levyBridgeTime_mem_Icc hu k.castSucc).1
            (levyBridgeTime_monotone hu (Fin.castSucc_le_succ k))]
        exact IsLevyProcess.nullSingletonClass_eval_of_one hX h1 (hpos k)
      let β (M M' : Finset (Fin (m + 1))) (k : Fin (m + 1)) : ℝ :=
        (if k ∈ M then ∑ j ∈ M', δ j else 0) - (if k ∈ M' then ∑ j ∈ M, δ j else 0)
      have hsub : ((Prod.mk · u) ⁻¹' {p | ¬ IsSkewVecs (zmax p)}) ⊆
          ⋃ M ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter Finset.Nonempty,
            ⋃ M' ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter
                (fun K ↦ K.Nonempty ∧ K ≠ M),
              {ω | ∑ k : Fin (m + 1), β M M' k * Δ k ω = 0} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
        rw [isSkewVecs_iff] at hω; push Not at hω
        obtain ⟨M, M', c, hc, hEq, hne⟩ := hω
        have hfst : ∑ k ∈ M, δ k = c * ∑ k ∈ M', δ k := by
          have h1 (K : Finset (Fin (m + 1))) : (∑ k ∈ K, zmax (ω, u) k).1 = ∑ k ∈ K, δ k := by
            rw [Prod.fst_sum]
            exact Finset.sum_congr rfl fun k _ ↦ levyBridgeIncrementVec_fst_eq_tupleSpacings _ u k ω
          simpa [h1] using congrArg Prod.fst hEq
        have hsnd : ∑ k ∈ M, Δ k ω = c * ∑ k ∈ M', Δ k ω := by
          have h2 (K : Finset (Fin (m + 1))) : (∑ k ∈ K, zmax (ω, u) k).2 = ∑ k ∈ K, Δ k ω := by
            rw [Prod.snd_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              simp [zmax, levyBridgeIncrementVec_def, Δ,
                max_eq_left (levyBridgeTime_mem_Icc hu _).1]
          simpa [h2] using congrArg Prod.snd hEq
        have hsum_zero (K : Finset (Fin (m + 1))) (hK0 : ∑ k ∈ K, δ k = 0) : K = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
            have := Finset.single_le_sum (fun j _ ↦ (hpos j).le) hk
            linarith [hpos k]
        have hM'_ne : M'.Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty, mul_zero] at hfst
          exact hne ((hsum_zero M hfst).trans (Finset.not_nonempty_iff_eq_empty.mp hEmp).symm)
        have hM_ne : M.Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty] at hfst
          exact hne ((Finset.not_nonempty_iff_eq_empty.mp hEmp).trans
            (hsum_zero M' ((mul_eq_zero.mp hfst.symm).resolve_left hc)).symm)
        have hsum_eq : ∑ k : Fin (m + 1), β M M' k * Δ k ω =
            (∑ j ∈ M', δ j) * (∑ k ∈ M, Δ k ω) - (∑ j ∈ M, δ j) * (∑ k ∈ M', Δ k ω) := by
          simp_rw [β, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        have hzero_sum : ∑ k : Fin (m + 1), β M M' k * Δ k ω = 0 := by
          rw [hsum_eq, hfst, hsnd]; ring
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM_ne⟩)
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'_ne, hne.symm⟩)
            hzero_sum)
      refine measure_mono_null hsub <|
        (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun M hM ↦
          (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun M' hM' ↦ ?_
      rcases Finset.mem_filter.mp hM with ⟨_, hM_ne⟩
      rcases Finset.mem_filter.mp hM' with ⟨_, hM'_ne, hne'⟩
      have hS_pos : 0 < ∑ j ∈ M, δ j := Finset.sum_pos (fun j _ ↦ hpos j) hM_ne
      have hS'_pos : 0 < ∑ j ∈ M', δ j := Finset.sum_pos (fun j _ ↦ hpos j) hM'_ne
      have hdiff : ∃ k₀ : Fin (m + 1), β M M' k₀ ≠ 0 := by
        by_contra hAll; push Not at hAll; apply hne'.symm; ext k
        by_cases hkM : k ∈ M <;> by_cases hkM' : k ∈ M'
        · simp [hkM, hkM']
        · have hk0 := hAll k
          simp only [β, hkM, ↓reduceIte, hkM', sub_zero] at hk0
          exact (hS'_pos.ne' hk0).elim
        · have hk0 := hAll k
          simp only [β, hkM, ↓reduceIte, hkM', zero_sub, neg_eq_zero] at hk0
          exact (hS_pos.ne' hk0).elim
        · simp [hkM, hkM']
      obtain ⟨k₀, hk₀⟩ := hdiff
      exact measure_linear_comb_eq_zero hΔ_ind hΔ_meas (β M M') hk₀ (hΔ_ns k₀)
    simpa [lintegral_zero] using lintegral_congr_ae hzero_u
  have hae_max : ∀ᵐ p ∂Q, IsSkewVecs (zmax p) := ae_iff.mpr hnull_max
  filter_upwards [hae_max, ae_levyBridgeIncrementVec_eq_max (P := P) (X := X) m] with p hp heq
  simpa [zmax, heq] using hp

end AlmostSureSkewness

/-! ### 5. Persistence probability and occupation time of Lévy bridges -/

section OccupationTimeLevyBridge

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private noncomputable def bridgeSampleTimes {m : ℕ} (u : Fin m → ℝ) (k : ℕ) : ℝ :=
  if h : k < m + 2 then levyBridgeTime u ⟨k, h⟩ else 1

private lemma bridgeSampleTimes_zero {m : ℕ} (u : Fin m → ℝ) : bridgeSampleTimes u 0 = 0 := by
  simp [bridgeSampleTimes]

private lemma bridgeSampleTimes_last {m : ℕ} (u : Fin m → ℝ) : bridgeSampleTimes u (m + 1) = 1 := by
  simp only [bridgeSampleTimes, Nat.lt_add_one_iff, le_rfl, ↓reduceDIte]
  exact levyBridgeTime_last u

private lemma bridgeSampleTimes_succ_mem {m : ℕ} (u : Fin m → ℝ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 m) :
    bridgeSampleTimes u k = orderStatistic ⟨k - 1, by
      have hk' := Finset.mem_Icc.mp hk; omega⟩ u := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  have hlt : k < m + 2 := by omega
  simp only [bridgeSampleTimes, hlt, ↓reduceDIte]
  rw [show (⟨k, hlt⟩ : Fin (m + 2)) = (⟨k - 1, by omega⟩ : Fin m).castSucc.succ by
    ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega, levyBridgeTime_succ_castSucc]

private lemma bridgeSampleTimes_increments_eq {Ω : Type*} {m : ℕ} (X : ℝ → Ω → ℝ)
    (u : Fin m → ℝ) (ω : Ω) :
    (fun i : Fin (m + 1) ↦ (bridgeSampleTimes u (i.1 + 1) - bridgeSampleTimes u i.1,
      X (bridgeSampleTimes u (i.1 + 1)) ω - X (bridgeSampleTimes u i.1) ω)) =
      fun i : Fin (m + 1) ↦ levyBridgeIncrementVec X u i ω := by
  ext i <;>
    · have hi1 : i.1 + 1 < m + 2 := by omega
      have hi0 : i.1 < m + 2 := by omega
      simp only [bridgeSampleTimes, hi1, hi0, ↓reduceDIte, levyBridgeIncrementVec_def]; rfl

/-- General persistence probability on `(0, 1)` (Remark at lines 918–920): for any real
process `X` vanishing a.s. at `0` whose planar gap-increment vectors `(U_{m:k} - U_{m:k-1},
X_{U_{m:k}} - X_{U_{m:k-1}})_{k=0}^m` are a.e.-measurable, exchangeable, and almost surely skew
under `P × (uniformMeasure 0 1)^m`, the bridge `X̊_t = X_t - t X_1` stays strictly positive at
`m` i.i.d. uniform points in `(0, 1)` with probability `1 / (m + 1)`. -/
theorem persistence_prob_bridge_of_gapIncrements {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) {m : ℕ}
    (hinc_ae : AEMeasurable (fun p : Ω × (Fin m → ℝ) ↦ fun k : Fin (m + 1) ↦
        levyBridgeIncrementVec X p.2 k p.1)
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)))
    (hinc_exch : ∀ π : Equiv.Perm (Fin (m + 1)),
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
          (fun p k ↦ levyBridgeIncrementVec X p.2 (π k) p.1) =
        (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
          (fun p k ↦ levyBridgeIncrementVec X p.2 k p.1))
    (hskew : ∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)),
      IsSkewVecs (fun k : Fin (m + 1) ↦ levyBridgeIncrementVec X p.2 k p.1)) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).real
        {p | ∀ i : Fin m, 0 < levyBridge X (p.2 i) p.1} =
      1 / ((m : ℝ) + 1) := by
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  let Q : Measure (Ω × (Fin m → ℝ)) := P.prod μU
  let z : Ω × (Fin m → ℝ) → Fin (m + 1) → ℝ × ℝ := fun p k ↦ levyBridgeIncrementVec X p.2 k p.1
  let zmax : Ω × (Fin m → ℝ) → Fin (m + 1) → ℝ × ℝ := hinc_ae.mk z
  have hzmax : Measurable zmax := hinc_ae.measurable_mk
  have hae_z : z =ᵐ[Q] zmax := hinc_ae.ae_eq_mk
  let goodShift (r : Fin (m + 1)) : Set (Fin (m + 1) → ℝ × ℝ) :=
    {v | ∀ k ∈ Finset.Icc 1 (m + 1), cyclicShiftPartialSum v r k ∈ leftHalfSpace (∑ i, v i)}
  have hgood_meas (r : Fin (m + 1)) : MeasurableSet (goodShift r) := by
    rw [show goodShift r = ⋂ k ∈ Finset.Icc 1 (m + 1),
        {v : Fin (m + 1) → ℝ × ℝ | 0 ≤ crossProd2D (∑ i, v i) (cyclicShiftPartialSum v r k)} by
      ext v; simp only [goodShift, Set.mem_ofPred_eq, Set.mem_iInter, mem_leftHalfSpace_iff]]
    refine MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ ?_
    have hS : Measurable (fun v : Fin (m + 1) → ℝ × ℝ ↦ ∑ i, v i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hC : Measurable (fun v : Fin (m + 1) → ℝ × ℝ ↦ cyclicShiftPartialSum v r k) := by
      simp_rw [cyclicShiftPartialSum_def]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply (i + r)
    simp_rw [crossProd2D_def]
    exact measurableSet_le measurable_const
      (((measurable_fst.comp hS).mul (measurable_snd.comp hC)).sub
        ((measurable_snd.comp hS).mul (measurable_fst.comp hC)))
  have hgood_shift (r : Fin (m + 1)) (v : Fin (m + 1) → ℝ × ℝ) :
      v ∈ goodShift r ↔ (fun i ↦ v (i + r)) ∈ goodShift 0 := by
    have hsum : ∑ i : Fin (m + 1), v (i + r) = ∑ i : Fin (m + 1), v i :=
      Equiv.sum_comp (Equiv.addRight r) v
    have hpart (k : ℕ) : cyclicShiftPartialSum (fun i ↦ v (i + r)) 0 k =
        cyclicShiftPartialSum v r k := by simp only [cyclicShiftPartialSum_def, add_zero]
    simp only [goodShift, Set.mem_ofPred_eq, hsum, hpart]
  have hnull_shift (r : Fin (m + 1)) : NullMeasurableSet (z ⁻¹' goodShift r) Q :=
    (hzmax (hgood_meas r)).nullMeasurableSet.congr <| hae_z.mono fun p hp ↦ by
      simp only [Set.mem_preimage]; rw [hp]
  have hprob_shift (r : Fin (m + 1)) : Q.real (z ⁻¹' goodShift r) = Q.real (z ⁻¹' goodShift 0) := by
    have hae_r : AEMeasurable (fun p k ↦ z p (k + r)) Q :=
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + r)).comp_aemeasurable hinc_ae
    have hmap_r : Q.map (fun p k ↦ z p (k + r)) = Q.map z := hinc_exch (Equiv.addRight r)
    rw [Measure.real, Measure.real,
      show z ⁻¹' goodShift r = (fun p k ↦ z p (k + r)) ⁻¹' goodShift 0 from
        Set.ext fun p ↦ hgood_shift r (z p),
      ← Measure.map_apply_of_aemeasurable hae_r (hgood_meas 0),
      hmap_r,
      Measure.map_apply_of_aemeasurable hinc_ae (hgood_meas 0)]
  have hsum_one : ∀ᵐ p ∂Q,
      (∑ r : Fin (m + 1), (z ⁻¹' goodShift r).indicator (fun _ ↦ (1 : ℝ)) p) = 1 := by
    filter_upwards [hskew] with p hp_skew
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := baxter_lemma_cyclicShift_closed (Nat.succ_pos m) hp_skew
    have hmem (r : Fin (m + 1)) : p ∈ z ⁻¹' goodShift r ↔ r = r₀ :=
      ⟨fun hr ↦ hr₀_uniq r hr, fun h ↦ h ▸ hr₀⟩
    rw [Finset.sum_eq_single r₀]
    · exact Set.indicator_of_mem ((hmem r₀).mpr rfl) _
    · intro r _ hne; exact Set.indicator_of_notMem (mt (hmem r).mp hne) _
    · intro h; exact absurd (Finset.mem_univ r₀) h
  have hint_shift (r : Fin (m + 1)) :
      Integrable ((z ⁻¹' goodShift r).indicator (fun _ ↦ (1 : ℝ))) Q :=
    Integrable.of_bound (aestronglyMeasurable_const.indicator₀ (hnull_shift r)) 1
      (Filter.Eventually.of_forall fun p ↦ by by_cases h : p ∈ z ⁻¹' goodShift r <;> simp [h])
  have hsum_real : ((m : ℝ) + 1) * Q.real (z ⁻¹' goodShift 0) = 1 := by
    calc ((m : ℝ) + 1) * Q.real (z ⁻¹' goodShift 0)
        = ∑ _r : Fin (m + 1), Q.real (z ⁻¹' goodShift 0) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = ∑ r : Fin (m + 1), Q.real (z ⁻¹' goodShift r) :=
          Finset.sum_congr rfl fun r _ ↦ (hprob_shift r).symm
      _ = ∑ r : Fin (m + 1), ∫ p, (z ⁻¹' goodShift r).indicator (fun _ ↦ (1 : ℝ)) p ∂Q :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [integral_indicator₀ (hnull_shift r), setIntegral_one_eq_measureReal]
      _ = ∫ p, ∑ r : Fin (m + 1), (z ⁻¹' goodShift r).indicator (fun _ ↦ (1 : ℝ)) p ∂Q :=
          (integral_finsetSum _ fun r _ ↦ hint_shift r).symm
      _ = ∫ _p, (1 : ℝ) ∂Q := integral_congr_ae hsum_one
      _ = 1 := by simp
  have hev_ae : {p : Ω × (Fin m → ℝ) | ∀ i : Fin m, 0 < levyBridge X (p.2 i) p.1} =ᵐ[Q]
      z ⁻¹' goodShift 0 := by
    filter_upwards [hskew, measurePreserving_fst.quasiMeasurePreserving.ae hX0] with p hp_skew hp0
    simp only [Set.mem_preimage]
    have hsort_iff : (∀ i : Fin m, 0 < levyBridge X (p.2 i) p.1) ↔
        ∀ i : Fin m, 0 < levyBridge X (orderStatistic i p.2) p.1 :=
      ⟨fun h i ↦ by rw [orderStatistic_def]; exact h (Tuple.sort p.2 i), fun h j ↦ by
        have hj := h ((Tuple.sort p.2).symm j)
        rwa [orderStatistic_def, Equiv.apply_symm_apply] at hj⟩
    have hIcc_iff : (∀ i : Fin m, 0 < levyBridge X (orderStatistic i p.2) p.1) ↔
        ∀ k ∈ Finset.Icc 1 m, 0 < bridgeFn (fun s ↦ X s p.1) (bridgeSampleTimes p.2 k) := by
      refine ⟨fun h k hk ↦ by rw [bridgeSampleTimes_succ_mem p.2 hk, ← levyBridge_def]; exact h _,
        fun h i ↦ ?_⟩
      have hi : i.1 + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h' := h (i.1 + 1) hi
      rwa [bridgeSampleTimes_succ_mem p.2 hi,
        show (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i by ext; simp, ← levyBridge_def] at h'
    have htele (k : ℕ) (hk : k ≤ m + 1) :
        cyclicShiftPartialSum (z p) 0 k =
          (bridgeSampleTimes p.2 k, X (bridgeSampleTimes p.2 k) p.1) := by
      have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      change cyclicShiftPartialSum (fun i ↦ levyBridgeIncrementVec X p.2 i p.1) 0 k = _
      rw [← h0, ← bridgeSampleTimes_increments_eq X p.2 p.1]
      exact cyclicShiftPartialSum_increments_zero (fun s ↦ X s p.1) (bridgeSampleTimes p.2)
        hp0 (bridgeSampleTimes_zero p.2) (Nat.succ_pos m) k hk
    have hsum_eq : ∑ i : Fin (m + 1), z p i = (1, X 1 p.1) := by
      rw [← cyclicShiftPartialSum_self (z p) 0, htele (m + 1) le_rfl, bridgeSampleTimes_last p.2]
    have hopen_iff :
        (∀ k ∈ Finset.Icc 1 m,
          (bridgeSampleTimes p.2 k, X (bridgeSampleTimes p.2 k) p.1) ∈
            leftHalfSpaceOpen (1, X 1 p.1)) ↔
        (∀ k ∈ Finset.Icc 1 ((m + 1) - 1),
          cyclicShiftPartialSum (z p) 0 k ∈ leftHalfSpaceOpen (∑ i, z p i)) := by
      simp only [Nat.add_sub_cancel, hsum_eq]
      exact forall₂_congr fun k hk ↦ by
        rw [htele k ((Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m))]
    rw [hsort_iff, hIcc_iff, baxter_corollary_open (fun s ↦ X s p.1) m (bridgeSampleTimes p.2),
      hopen_iff, ← baxter_lemma_cyclicShift_open_iff hp_skew 0]
    rfl
  rw [measureReal_congr hev_ae]
  exact eq_div_of_mul_eq (by positivity) (by linarith)

/-- Persistence probability on `(0, 1)`: for a càdlàg Lévy process `X` whose marginal `X 1` has
no atoms, the probability that the Lévy bridge stays strictly positive at `m` i.i.d. uniform points
in `(0, 1)` equals `1 / (m + 1)`. -/
theorem persistence_prob_levyBridge_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    (h1 : NullSingletonClass (P.map (X 1))) (m : ℕ) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).real
        {p | ∀ i : Fin m, 0 < levyBridge X (p.2 i) p.1} =
      1 / ((m : ℝ) + 1) :=
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  persistence_prob_bridge_of_gapIncrements (ae_of_all P hX.zero_apply)
    (aemeasurable_levyBridgeIncrementVec_prod hX m)
    (map_perm_levyBridgeIncrementVec_prod hX m)
    (ae_isSkewVecs_levyBridgeIncrementVec_prod hX h1 m)

/-- Remark (lines 918–920): the bridge occupation-time uniformity theorem holds for any stochastic
process `X` jointly measurable on `Ω × [0, ∞)` with `X 0 = 0` a.s. whose planar gap-increment
vectors `(U_{m:k} - U_{m:k-1}, X_{U_{m:k}} - X_{U_{m:k-1}})_{k=0}^m` are exchangeable and
almost surely skew for every `m : ℕ`. -/
theorem occupation_time_bridge_of_exchangeable_gapIncrements {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX_meas : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hinc_exch : ∀ (m : ℕ) (π : Equiv.Perm (Fin (m + 1))),
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
          (fun p k ↦ levyBridgeIncrementVec X p.2 (π k) p.1) =
        (P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
          (fun p k ↦ levyBridgeIncrementVec X p.2 k p.1))
    (hskew : ∀ m : ℕ, ∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)),
      IsSkewVecs (fun k : Fin (m + 1) ↦ levyBridgeIncrementVec X p.2 k p.1)) :
    HasLaw (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0))
      (uniformMeasure 0 1) P := by
  let α : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hα_univ : α Set.univ = 1 := by simp [α, Real.volume_Icc]
  have hα_fin : IsFiniteMeasure α := ⟨by rw [hα_univ]; exact ENNReal.one_lt_top⟩
  have hα_ne0 : α ≠ 0 := fun h ↦ by simp [h] at hα_univ
  have hα_norm : (α Set.univ)⁻¹ • α = uniformMeasure 0 1 := by
    rw [hα_univ, inv_one, one_smul]
    exact uniformMeasure_zero_one_eq_restrict_Icc.symm
  have hα_real : α.real Set.univ = 1 := by simp [Measure.real, hα_univ]
  refine eq_uniformMeasure_zero_one_of_moments
    (measurable_occupationTime_levyBridge_of_measurable hX_meas measurableSet_Ioi).aemeasurable
    (ae_of_all P fun ω ↦ occupationTime_levyBridge_mem_Icc X (Set.Ioi 0) ω) fun m ↦ ?_
  rw [occupationTime_levyBridge_eq_max,
    sampling_indicator_moment_prod hα_ne0
      (measurable_uncurry_levyBridge_max_of_measurable hX_meas) measurableSet_Ioi m,
    hα_real, one_pow, one_mul, hα_norm]
  have hae_set :
      {p : Ω × (Fin m → ℝ) | ∀ i : Fin m, levyBridge X (max (p.2 i) 0) p.1 ∈ Set.Ioi 0}
      =ᵐ[P.prod (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)]
      {p : Ω × (Fin m → ℝ) | ∀ i : Fin m, 0 < levyBridge X (p.2 i) p.1} := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_mem_Icc_pi_uniformMeasure m)] with ⟨ω, u⟩ hu
    simp only [Set.mem_Ioi]
    exact forall_congr' fun i ↦ by rw [max_eq_left (hu i).1]
  rw [measureReal_congr hae_set]
  exact persistence_prob_bridge_of_gapIncrements hX0
    (aemeasurable_levyBridgeIncrementVec_prod_of_measurable hX_meas m) (hinc_exch m) (hskew m)

/-- If `X` is a càdlàg Lévy process such that `X 1` has no atoms (`NullSingletonClass`), then the
occupation time `∫_[0,1] 1_{X̊_t > 0} dt` of its Lévy bridge `X̊_t = X_t - t X_1` has the uniform
distribution on `(0, 1)`. -/
theorem occupation_time_levy_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (h1 : NullSingletonClass (P.map (X 1))) :
    HasLaw (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0))
      (uniformMeasure 0 1) P :=
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  occupation_time_bridge_of_exchangeable_gapIncrements hX.measurable_uncurry
    (ae_of_all P hX.zero_apply) (map_perm_levyBridgeIncrementVec_prod hX)
    (ae_isSkewVecs_levyBridgeIncrementVec_prod hX h1)

/-- Open-left-endpoint `(0, 1]` formulation of `occupation_time_levy_bridge`. -/
theorem occupation_time_levy_bridge_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (h1 : NullSingletonClass (P.map (X 1))) :
    HasLaw (occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0))
      (uniformMeasure 0 1) P := by
  rw [show occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0) =
      occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0) from
    funext fun ω ↦ (occupationTime_Icc_eq_Ioc (Set.Ioi 0) 1 ω).symm]
  exact occupation_time_levy_bridge hX h1

/-- Interval-integral formulation of `occupation_time_levy_bridge`. -/
theorem occupation_time_levy_bridge_intervalIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (h1 : NullSingletonClass (P.map (X 1))) :
    HasLaw (fun ω ↦ ∫ t in (0 : ℝ)..1,
        Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (levyBridge X t ω))
      (uniformMeasure 0 1) P := by
  rw [show (fun ω ↦ ∫ t in (0 : ℝ)..1,
        Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (levyBridge X t ω)) =
      occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0) from
    funext fun ω ↦ (occupationTime_Ioc_eq_intervalIntegral (Set.Ioi 0) zero_le_one ω).symm]
  exact occupation_time_levy_bridge_Ioc hX h1

private lemma nullSingletonClass_eval_one_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) [IsAtomless (P.map (X 1))] :
    NullSingletonClass (P.map (X 1)) :=
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval zero_le_one).aemeasurable).mpr ‹_›
  isAtomless_iff_nullSingletonClass.mp ‹_›

/-- Atomless-marginal (`IsAtomless`) formulation: if `X` is a càdlàg Lévy process and `P.map (X 1)`
is atomless, then the bridge occupation time on `[0, 1]` has law `uniformMeasure 0 1`. -/
theorem occupation_time_levy_bridge_of_isAtomless {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) [IsAtomless (P.map (X 1))] :
    HasLaw (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0))
      (uniformMeasure 0 1) P :=
  occupation_time_levy_bridge hX (nullSingletonClass_eval_one_of_isAtomless hX)

/-- `IsAtomless` version of `occupation_time_levy_bridge_Ioc`. -/
theorem occupation_time_levy_bridge_Ioc_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) [IsAtomless (P.map (X 1))] :
    HasLaw (occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1)) (levyBridge X) (Set.Ioi 0))
      (uniformMeasure 0 1) P :=
  occupation_time_levy_bridge_Ioc hX (nullSingletonClass_eval_one_of_isAtomless hX)

/-- `IsAtomless` version of `occupation_time_levy_bridge_intervalIntegral`. -/
theorem occupation_time_levy_bridge_intervalIntegral_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) [IsAtomless (P.map (X 1))] :
    HasLaw (fun ω ↦ ∫ t in (0 : ℝ)..1,
        Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (levyBridge X t ω))
      (uniformMeasure 0 1) P :=
  occupation_time_levy_bridge_intervalIntegral hX (nullSingletonClass_eval_one_of_isAtomless hX)

end OccupationTimeLevyBridge

/-! ### 6. Intended-domain witnesses: standard Brownian bridge and zero-process sharpness -/

section Witnesses

/-- Every everywhere-continuous standard Brownian motion `B : ℝ≥0 → Ω → ℝ` starting identically at
`0` with measurable marginals defines a real càdlàg Lévy process `t ↦ B t.toNNReal`. -/
theorem isLevyProcess_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB_meas : ∀ t : ℝ≥0, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω))
    (hB0 : ∀ ω, B 0 ω = 0) :
    IsLevyProcess P (fun t ω ↦ B t.toNNReal ω) := by
  refine ⟨⟨inferInstance, fun t _ ↦ hB_meas t.toNNReal,
      ae_of_all P fun ω ↦ by simp [hB0 ω], ?_, fun s t hs hst ↦ ?_,
      fun t _ ε hε ↦ ?_⟩,
    fun ω ↦ by simpa only [Real.toNNReal_coe] using (hB_cont ω).isCadlag,
    fun ω ↦ by simp [hB0 ω]⟩
  · simpa only [Real.toNNReal_coe] using hB.hasIndepIncrements
  · have hsub : P.map (fun ω ↦ B t.toNNReal ω - B s.toNNReal ω) =
        gaussianReal 0 (nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ)) :=
      (hB.hasLaw_sub t.toNNReal s.toNNReal).map_eq
    have hdist : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = (t - s).toNNReal := NNReal.eq <| by
      change dist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = ((t - s).toNNReal : ℝ)
      rw [Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hst)]
    rw [hdist] at hsub
    exact hsub.trans (hB.hasLaw_eval (t - s).toNNReal).map_eq.symm
  · rw [Filter.tendsto_iff_seq_tendsto]
    intro u hu
    let F : ℕ → Ω → ℝ := fun n ω ↦
      ({ω' : Ω | ε < |B (u n).toNNReal ω' - B t.toNNReal ω'|}).indicator (fun _ ↦ (1 : ℝ)) ω
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P :=
      (measurable_const.indicator
        (measurableSet_lt measurable_const ((hB_meas _).sub (hB_meas _)).norm)).aestronglyMeasurable
    have hF_lim : ∀ ω : Ω, Filter.Tendsto (fun n ↦ F n ω) Filter.atTop (nhds 0) := by
      intro ω
      have hut : Filter.Tendsto u Filter.atTop (nhds t) := hu.mono_right nhdsWithin_le_nhds
      have hcont : Filter.Tendsto (fun n ↦ |B (u n).toNNReal ω - B t.toNNReal ω|)
          Filter.atTop (nhds 0) := by
        have hB_lim := ((hB_cont ω).tendsto t.toNNReal).comp
          (continuous_real_toNNReal.continuousAt.tendsto.comp hut)
        simpa using (hB_lim.sub (tendsto_const_nhds (x := B t.toNNReal ω))).abs
      rw [Metric.tendsto_atTop] at hcont ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := hcont ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : |B (u n).toNNReal ω - B t.toNNReal ω| < ε := by
        simpa [Real.dist_eq] using hN n hn
      simp [F, not_lt.mpr hlt.le, hδ]
    have hInt := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hF_meas
      (integrable_const 1) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ {ω' : Ω | ε < |B (u n).toNNReal ω' - B t.toNNReal ω'|} <;> simp [F, h])
      (Filter.Eventually.of_forall hF_lim)
    have hInt_eq (n : ℕ) : ∫ ω, F n ω ∂P =
        P.real {ω | ε < ‖B (u n).toNNReal ω - B t.toNNReal ω‖} := by
      have hset : MeasurableSet {ω : Ω | ε < ‖B (u n).toNNReal ω - B t.toNNReal ω‖} :=
        measurableSet_lt measurable_const ((hB_meas _).sub (hB_meas _)).norm
      change ∫ ω, ({ω' : Ω | ε < ‖B (u n).toNNReal ω' - B t.toNNReal ω'‖}).indicator
        (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_indicator hset, setIntegral_one_eq_measureReal]
    simp_rw [hInt_eq, integral_zero] at hInt
    have hENN : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal (P.real {ω | ε < ‖B (u n).toNNReal ω - B t.toNNReal ω‖}))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hInt
    refine hENN.congr fun n ↦ ?_
    change ENNReal.ofReal (P.real {ω | ε < ‖B (u n).toNNReal ω - B t.toNNReal ω‖}) =
      P {ω | ε < ‖B (u n).toNNReal ω - B t.toNNReal ω‖}
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- The continuous modification `brownianMod gluedWienerProcess stdWienerInfinitePi` is a
càdlàg Lévy process under `stdWienerInfinitePi`. -/
theorem isLevyProcess_brownianMod_gluedWienerProcess :
    IsLevyProcess stdWienerInfinitePi
      (fun t ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi t.toNNReal ω) :=
  isLevyProcess_of_isBrownianReal
    (isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess)
    (measurable_brownianMod_eval isBrownianReal_gluedWienerProcess)
    (continuous_brownianMod isBrownianReal_gluedWienerProcess)
    (brownianMod_zero isBrownianReal_gluedWienerProcess)

/-- The time-`1` marginal of `brownianMod gluedWienerProcess stdWienerInfinitePi` is
`gaussianReal 0 1` and hence atomless (`NullSingletonClass` and `IsAtomless`). -/
theorem isAtomless_map_one_brownianMod_gluedWienerProcess :
    NullSingletonClass (stdWienerInfinitePi.map
        (fun ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi (1 : ℝ).toNNReal ω)) ∧
      IsAtomless (stdWienerInfinitePi.map
        (fun ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi (1 : ℝ).toNNReal ω)) := by
  have hlaw : HasLaw (fun ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi (1 : ℝ).toNNReal ω)
      (gaussianReal 0 1) stdWienerInfinitePi := by
    simpa only [Real.toNNReal_one] using
      (isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess).hasLaw_eval 1
  rw [hlaw.map_eq]
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact ⟨hns, isAtomless_iff_nullSingletonClass.mpr hns⟩

/-- Intended-domain witness: the positive occupation time on `[0, 1]` of the standard Brownian
bridge induced by `brownianMod gluedWienerProcess stdWienerInfinitePi` has uniform law on
`(0, 1)`. -/
theorem occupation_time_brownian_bridge_gluedWienerProcess :
    HasLaw (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1))
        (levyBridge (fun t ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi t.toNNReal ω))
        (Set.Ioi 0))
      (uniformMeasure 0 1) stdWienerInfinitePi :=
  occupation_time_levy_bridge isLevyProcess_brownianMod_gluedWienerProcess
    isAtomless_map_one_brownianMod_gluedWienerProcess.1

/-- Sharpness witness for atomlessness of `X 1`: the identically zero Lévy process `X ≡ 0` under
`Measure.dirac 0` has an atomic marginal `Measure.dirac 0` at `t = 1`, its bridge occupation time
in `(0, ∞)` is identically `0` (law `Measure.dirac 0`), and therefore fails to be
`uniformMeasure 0 1`. -/
theorem zero_levyProcess_bridge_not_uniform :
    let P₀ : Measure ℝ := Measure.dirac 0
    let X₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsLevyProcess P₀ X₀ ∧ ¬ NullSingletonClass (P₀.map (X₀ 1)) ∧ ¬ IsAtomless (P₀.map (X₀ 1)) ∧
      (∀ ω, occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1))
        (levyBridge X₀) (Set.Ioi 0) ω = 0) ∧
      ¬ HasLaw (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1))
        (levyBridge X₀) (Set.Ioi 0)) (uniformMeasure 0 1) P₀ := by
  intro P₀ X₀
  have hX₀ : IsLevyProcess P₀ X₀ := by simpa [X₀] using isLevyProcess_mul_const (P := P₀) (0 : ℝ)
  have hmap_X1 : P₀.map (X₀ 1) = Measure.dirac (0 : ℝ) := by simp [P₀, X₀]
  have hnot_ns : ¬ NullSingletonClass (P₀.map (X₀ 1)) := fun h ↦ by
    have h0' : (Measure.dirac (0 : ℝ)) {0} = 0 := by rw [← hmap_X1]; exact measure_singleton 0
    simp at h0'
  have hnot_atom : ¬ IsAtomless (P₀.map (X₀ 1)) := fun h ↦ by
    have _ : IsAtomless (Measure.dirac (0 : ℝ)) := by rwa [← hmap_X1]
    exact hnot_ns inferInstance
  have hocc_zero (ω : ℝ) :
      occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X₀) (Set.Ioi 0) ω = 0 := by
    simp only [occupationTime_def]
    rw [show (fun t : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (levyBridge X₀ t ω)) = 0 by ext t; simp [levyBridge_apply, X₀]]
    simp
  refine ⟨hX₀, hnot_ns, hnot_atom, hocc_zero, fun hlaw ↦ ?_⟩
  have hmap_occ : P₀.map (occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1))
      (levyBridge X₀) (Set.Ioi 0)) = Measure.dirac 0 := by
    rw [show occupationTime (volume.restrict (Set.Icc (0 : ℝ) 1)) (levyBridge X₀) (Set.Ioi 0) =
      fun _ ↦ (0 : ℝ) from funext hocc_zero]; simp [P₀]
  have heq : Measure.dirac (0 : ℝ) = uniformMeasure 0 1 := hmap_occ.symm.trans hlaw.map_eq
  have h1 : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
  have h0 : uniformMeasure 0 1 {0} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      show ({0} : Set ℝ) ∩ Set.Ioc 0 1 = ∅ by ext x; simp, measure_empty, mul_zero]
  rw [heq, h0] at h1
  exact zero_ne_one h1

end Witnesses

end Papers.arxiv_2406_09886
