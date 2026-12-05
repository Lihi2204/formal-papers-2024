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

public import PaperLib.Probability.LevyProcess.Basic
public import Papers.arxiv_2406_09886.ArcsineLaw
public import Papers.arxiv_2406_09886.LevyOccupationMoments
public import TauCeti.Probability.Distributions.Beta.Basic

import PaperLib.Probability.Combinatorics.LittlewoodOfford
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2406_09886.MonomialConvolution

/-!
# The Getoor–Sharpe Generalized Arcsine Law

This module formalizes Corollary `cor:GS` (the Getoor–Sharpe equivalence characterizing
generalized arcsine occupation-time laws of one-dimensional Lévy processes by constant positivity)
from Section 1.3 and Section 2.2.1 of Aurzada, Döring, and Pitters (*Occupation times and
areas derived from random sampling*, `arXiv:2406.09886`), under standard Lean axioms, building on
the monomial convolution and rising-factorial partition identity in
`Papers.«arxiv-2406.09886».MonomialConvolution`.

## Main declarations

- `Papers.«arxiv-2406.09886».getoor_sharpe_pos`: Corollary `cor:GS`, proving for every Lévy process
  `X` and `c ∈ (0, 1)` that `ℙ(X_t > 0) = c` for all `t > 0` if and only if `t⁻¹ A_t` has law
  `betaMeasure c (1 - c)` for all `t > 0`.
- `Papers.«arxiv-2406.09886».brownian_getoor_sharpe_witness` and
  `Papers.«arxiv-2406.09886».unitPoissonProcess_not_getoor_sharpe`: non-vacuity and sharpness
  witnesses on continuous glued Brownian motion (`c = 1 / 2`) and on `unitPoissonProcess`
  (`c = 1 - e⁻¹`).

## Source correspondence

- `occupation_time.tex`: Corollary `cor:GS` (lines 367–378) and
  Section 2.2.1 (Proof of Corollary `cor:GS`, lines 826–842).
-/

@[expose] public section

namespace Papers.arxiv_2406_09886

open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal

/-! ### 1. Unconditional Getoor–Sharpe equivalence (`cor:GS`) -/

section GetoorSharpe

private lemma levy_pos_congr_volConvList {L₁ L₂ : List (ℝ → ℝ)}
    (hL : List.Forall₂ (fun f₁ f₂ ↦ ∀ u : ℝ, 0 < u → f₁ u = f₂ u) L₁ L₂)
    {s : ℝ} (hs : 0 < s) :
    volConvList L₁ s = volConvList L₂ s := by
  induction hL generalizing s with
  | nil => simp [volConvList_nil]
  | @cons f₁ f₂ L₁ L₂ hf hL ih =>
    cases L₁ with
    | nil => cases hL; rw [volConvList_singleton, volConvList_singleton]; exact hf s hs
    | cons g₁ L₁' =>
      cases hL with
      | cons _ _ =>
        rw [volConvList_cons_cons, volConvList_cons_cons,
          halfLineConv_eq_intervalIntegral _ _ hs.le,
          halfLineConv_eq_intervalIntegral _ _ hs.le,
          intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hus⟩ ↦
          by rw [hf u hu0, ih (sub_pos.mpr hus)]

private lemma levy_occupation_hasLaw_betaMeasure_of_const_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ t : ℝ, 0 < t → P.real {ω | 0 < X t ω} = c)
    {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω)
      (betaMeasure c (1 - c)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hc0 : 0 < c := hc.1; have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  let Y : Ω → ℝ := fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω
  have hY_meas : Measurable Y := by
    let Xr : ℝ≥0 → Ω → ℝ := fun r ω ↦ X (r : ℝ) ω
    have hXr : Measurable (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) := by
      rw [show (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) = fun p : Ω × ℝ≥0 ↦ X (max (p.2 : ℝ) 0) p.1 by
        ext ⟨ω, r⟩; simp [Xr]]
      exact hX.measurable_uncurry.comp (measurable_fst.prodMk
        (measurable_subtype_coe.comp measurable_snd))
    have hocc_eq : occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) =
        occupationTime (volume.restrict (Set.Icc 0 t))
          (fun r ω ↦ Xr r.toNNReal ω) (Set.Ioi 0) := by
      ext ω; simp only [occupationTime_def]
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦
        by simp [Xr, Real.coe_toNNReal s hs.1]
    dsimp only [Y]; rw [hocc_eq]
    have hXr_r : Measurable (fun p : Ω × ℝ ↦ Xr p.2.toNNReal p.1) :=
      hXr.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
    exact measurable_const.mul (measurable_occupationTime (α := volume.restrict (Set.Icc 0 t))
      hXr_r measurableSet_Ioi)
  have hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun ω ↦
    ⟨mul_nonneg (inv_nonneg.mpr ht.le) (occupationTime_nonneg _ _ _ _), by
      dsimp only [Y]; rw [inv_mul_le_iff₀ ht, mul_one]
      refine (occupationTime_le_measureReal_univ X ω).trans_eq ?_
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [ht.le]), sub_zero]⟩
  refine eq_betaMeasure_of_moments hY_meas.aemeasurable hY_mem hc0 hc1 fun m ↦ ?_
  cases m with
  | zero => have : IsProbabilityMeasure (betaMeasure c (1 - c)) := isProbabilityMeasureBeta hc0 hc1
            simp
  | succ n =>
    have hm : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [show (fun ω ↦ (Y ω) ^ (n + 1)) = fun ω ↦ (t⁻¹) ^ (n + 1) *
          (occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω) ^ (n + 1) from
        funext fun ω ↦ mul_pow _ _ _,
      integral_const_mul, levy_occupationTime_moment_pos hX hm ht.le]
    have hsum_congr : (∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
          ∫ s in (0 : ℝ)..t, finpartitionVolConv ρ
              (fun B u ↦ u ^ (B.card - 1) * P.real {ω | 0 < X u ω}) s) =
        ∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
          c ^ ρ.parts.card * ((∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)) / (n.factorial : ℝ)) *
            (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
      have hfor2 : ∀ L : List (Colex (Finset (Fin (n + 1)))),
          List.Forall₂ (fun f₁ f₂ ↦ ∀ u : ℝ, 0 < u → f₁ u = f₂ u)
            (L.map fun B u ↦ u ^ ((ofColex B).card - 1) * P.real {ω | 0 < X u ω})
            (L.map fun B u ↦ u ^ ((ofColex B).card - 1) * c) := fun L ↦ by
        induction L with
        | nil => exact List.Forall₂.nil
        | cons B L ihL => exact List.Forall₂.cons (fun u hu ↦ by dsimp only; rw [hpos u hu]) ihL
      have heq_s : EqOn (fun s ↦ finpartitionVolConv ρ
            (fun B u ↦ u ^ (B.card - 1) * P.real {ω | 0 < X u ω}) s)
          (fun s ↦ (c ^ ρ.parts.card *
            ((∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)) / (n.factorial : ℝ))) * s ^ n)
          (Ioo 0 t) := fun s ⟨hs0, _⟩ ↦ by
        dsimp only
        rw [finpartitionVolConv_apply, levy_pos_congr_volConvList (hfor2 _) hs0,
          ← finpartitionVolConv_apply ρ (fun B u ↦ u ^ (B.card - 1) * c) s,
          monomials_finpartitionVolConv hm ρ c hs0.le]
        simp [mul_assoc]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_s, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      push_cast; ring
    have hpull : (∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
          c ^ ρ.parts.card * ((∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)) / (n.factorial : ℝ)) *
            (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) =
        (t ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
            c ^ ρ.parts.card * ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    rw [hsum_congr, hpull, sum_finpartition_pow_card_mul_factorial hm c,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod hc0 hc1 (n + 1)]
    have hden : ∀ k : ℕ, ∏ i ∈ Finset.range k, (c + (1 - c) + (i : ℝ)) = (k.factorial : ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, ihk, Nat.factorial_succ, Nat.cast_mul, add_sub_cancel]
        push_cast; ring
    rw [Finset.prod_div_distrib, hden (n + 1), inv_pow]
    field_simp [pow_ne_zero (n + 1) ht.ne']

private lemma measurable_prod_measure_slice {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω × β → ℝ} (hφ : Measurable φ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun y : β ↦ P {ω : Ω | φ (ω, y) ∈ S}) := by
  have heq : (fun y : β ↦ P {ω : Ω | φ (ω, y) ∈ S}) =
      fun y : β ↦ ∫⁻ ω, (φ ⁻¹' S).indicator (1 : Ω × β → ℝ≥0∞) (ω, y) ∂P := by
    ext y
    have hm_y : MeasurableSet {ω : Ω | φ (ω, y) ∈ S} :=
      (hφ.comp (measurable_id.prodMk measurable_const)) hS
    rw [← lintegral_indicator_one hm_y]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hmem : φ (ω, y) ∈ S
    · have hp : (ω, y) ∈ φ ⁻¹' S := hmem; simp [Set.indicator_of_mem, hmem, hp]
    · have hp : (ω, y) ∉ φ ⁻¹' S := hmem; simp [Set.indicator_of_notMem, hmem, hp]
  rw [heq]; exact (Measurable.indicator measurable_const (hφ hS)).lintegral_prod_left'

private lemma levy_symm_grid_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {k : ℕ} {s t₀ : ℝ}
    (hs : 0 < s) (hk_le : (k : ℝ) * s ≤ t₀) :
    let Q := P.prod P
    let grid : Fin (k + 2) → ℝ≥0 := fun j ↦
      if j.val ≤ k then ((j.val : ℝ) * s).toNNReal else t₀.toNNReal
    let g : Fin (k + 1) → Ω → ℝ := fun j ω ↦
      X (grid j.succ : ℝ) ω - X (grid j.castSucc : ℝ) ω
    let Z : Fin (k + 1) → Ω × Ω → ℝ := fun j p ↦ g j p.1 - g j p.2
    iIndepFun Z Q ∧
      (∀ i : Fin k,
        Measure.map (Z i.castSucc) Q = Measure.map (fun p : Ω × Ω ↦ X s p.1 - X s p.2) Q) ∧
      (∀ j : Fin (k + 1), Measure.map (fun x ↦ -x) (Measure.map (Z j) Q) = Measure.map (Z j) Q) ∧
      ∀ p : Ω × Ω, (∑ i : Fin k, Z i.castSucc p) + Z (Fin.last k) p = X t₀ p.1 - X t₀ p.2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro Q grid g Z
  have hgrid_mono : Monotone grid := fun a b hab ↦ by
    dsimp only [grid]; split_ifs with ha hb hb
    · exact Real.toNNReal_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hs.le)
    · exact Real.toNNReal_mono
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hs.le).trans hk_le)
    · omega
    · exact le_rfl
  have hg_indep : iIndepFun g P := hX.hasIndepIncrements (k + 1) grid hgrid_mono
  have hg_meas : ∀ j : Fin (k + 1), Measurable (g j) := fun j ↦
    (hX.measurable_eval (NNReal.coe_nonneg _)).sub (hX.measurable_eval (NNReal.coe_nonneg _))
  have hZ_meas : ∀ j : Fin (k + 1), Measurable (Z j) := fun j ↦
    ((hg_meas j).comp measurable_fst).sub ((hg_meas j).comp measurable_snd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hm_S : MeasurableSet (⋂ i ∈ S, Z i ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun j hj ↦ hZ_meas j (hsets j hj)
    rw [show Q (⋂ i ∈ S, Z i ⁻¹' sets i) =
        (P.prod P) (⋂ i ∈ S, Z i ⁻¹' sets i) from rfl,
      Measure.prod_apply_symm hm_S]
    have hslice : ∀ ω₂ : Ω, P ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (⋂ j ∈ S, Z j ⁻¹' sets j)) =
        ∏ j ∈ S, P ((fun ω₁ ↦ g j ω₁ - g j ω₂) ⁻¹' sets j) := fun ω₂ ↦ by
      rw [show (fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (⋂ j ∈ S, Z j ⁻¹' sets j) =
          ⋂ j ∈ S, g j ⁻¹' ((fun x ↦ x - g j ω₂) ⁻¹' sets j) by ext ω₁; simp [Z]]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg_indep) S
        (fun j hj ↦ (hsets j hj).preimage (measurable_id.sub measurable_const))
    simp_rw [hslice]
    have hB_m : ∀ j : Fin (k + 1), MeasurableSet (if j ∈ S then sets j else Set.univ) := fun j ↦ by
      by_cases hj : j ∈ S <;> simp [hj, hsets j]
    have h_meas : ∀ j : Fin (k + 1), Measurable (fun ω₂ : Ω ↦
        P ((fun ω₁ ↦ g j ω₁ - g j ω₂) ⁻¹' (if j ∈ S then sets j else Set.univ))) := fun j ↦
      measurable_prod_measure_slice (hZ_meas j) (hB_m j)
    have hind_ω₂ : iIndepFun (fun (j : Fin (k + 1)) (ω₂ : Ω) ↦
        P ((fun ω₁ ↦ g j ω₁ - g j ω₂) ⁻¹' (if j ∈ S then sets j else Set.univ))) P :=
      hg_indep.comp (fun j y ↦
        P ((fun ω₁ ↦ g j ω₁ - y) ⁻¹' (if j ∈ S then sets j else Set.univ))) fun j ↦
        measurable_prod_measure_slice (((hg_meas j).comp measurable_fst).sub measurable_snd)
          (hB_m j)
    have hcongr_prod : (∫⁻ ω₂, ∏ j ∈ S, P ((fun ω₁ ↦ g j ω₁ - g j ω₂) ⁻¹' sets j) ∂P) =
        ∫⁻ ω₂, ∏ j ∈ S, P ((fun ω₁ ↦ g j ω₁ - g j ω₂) ⁻¹'
          (if j ∈ S then sets j else Set.univ)) ∂P :=
      lintegral_congr fun _ ↦ Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    rw [hcongr_prod, lintegral_prod_eq_prod_lintegral_of_indepFun S _ hind_ω₂ h_meas]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceIte]
    rw [show Q (Z j ⁻¹' sets j) = (P.prod P) (Z j ⁻¹' sets j) from rfl,
      Measure.prod_apply_symm (hZ_meas j (hsets j hj))]; rfl
  · intro i
    have hgi : g i.castSucc = fun ω ↦ X (((i.val + 1 : ℕ) : ℝ) * s) ω - X ((i.val : ℝ) * s) ω := by
      ext ω; dsimp only [g, grid]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp : i.castSucc.succ.val ≤ k)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp : i.castSucc.castSucc.val ≤ k)),
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hs.le),
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hs.le)]; simp
    have hmap_i : Measure.map (g i.castSucc) P = Measure.map (X s) P := by
      rw [hgi]
      have hsub : ((i.val + 1 : ℕ) : ℝ) * s - (i.val : ℝ) * s = s := by push_cast; ring
      have hle_st : (i.val : ℝ) * s ≤ ((i.val + 1 : ℕ) : ℝ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hs.le
      have hm := hX.map_sub_eq (mul_nonneg (Nat.cast_nonneg _) hs.le) hle_st
      rwa [hsub] at hm
    have hm_sub : Measurable (fun q : ℝ × ℝ ↦ q.1 - q.2) := measurable_fst.sub measurable_snd
    rw [show Z i.castSucc = (fun q : ℝ × ℝ ↦ q.1 - q.2) ∘
          Prod.map (g i.castSucc) (g i.castSucc) from rfl,
      ← Measure.map_map hm_sub ((hg_meas i.castSucc).prodMap (hg_meas i.castSucc)),
      ← Measure.map_prod_map P P (hg_meas i.castSucc) (hg_meas i.castSucc), hmap_i,
      show (fun p : Ω × Ω ↦ X s p.1 - X s p.2) =
        (fun q : ℝ × ℝ ↦ q.1 - q.2) ∘ Prod.map (X s) (X s) from rfl,
      ← Measure.map_map hm_sub ((hX.measurable_eval hs.le).prodMap (hX.measurable_eval hs.le)),
      ← Measure.map_prod_map P P (hX.measurable_eval hs.le) (hX.measurable_eval hs.le)]
  · intro j; rw [Measure.map_map measurable_neg (hZ_meas j)]
    have hswap : MeasurePreserving Prod.swap Q Q := Measure.measurePreserving_swap
    conv_rhs => rw [← hswap.map_eq]
    rw [Measure.map_map (hZ_meas j) measurable_swap]; congr 1; ext ⟨ω₁, ω₂⟩; simp [Z]
  · intro p
    have ht₀_nn : 0 ≤ t₀ := (mul_nonneg (Nat.cast_nonneg k) hs.le).trans hk_le
    have hsum_ω : ∀ ω : Ω, (∑ i : Fin k, g i.castSucc ω) + g (Fin.last k) ω = X t₀ ω := fun ω ↦ by
      let u : ℕ → ℝ := fun m ↦ if hm : m ≤ k then X (grid ⟨m, by omega⟩ : ℝ) ω else 0
      have htel : ∑ i : Fin k, g i.castSucc ω = X (grid (Fin.last k).castSucc : ℝ) ω := by
        have hsum_eq : ∑ i : Fin k, g i.castSucc ω = ∑ m ∈ Finset.range k, (u (m + 1) - u m) := by
          rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ u (m + 1) - u m)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [g, u]
          have h1 : i.val + 1 ≤ k := i.isLt
          have h2 : i.val ≤ k := i.isLt.le
          simp only [h1, h2, ↓reduceDIte]; congr 3
        rw [hsum_eq, Finset.sum_range_sub u k]; dsimp only [u]
        rw [dite_eq_left_of_eq_true (eq_true le_rfl),
          dite_eq_left_of_eq_true (eq_true (Nat.zero_le k)),
          show (grid (⟨0, by omega⟩ : Fin (k + 2)) : ℝ) = 0 by dsimp only [grid]; simp,
          hX.zero_apply ω, sub_zero,
          show (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc by ext; simp]
      have hlast : (grid (Fin.last k).succ : ℝ) = t₀ := by
        dsimp only [grid]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
          Real.coe_toNNReal _ ht₀_nn]
      dsimp only [g] at htel ⊢; rw [htel, hlast]; ring
    dsimp only [Z]; rw [Finset.sum_sub_distrib, sub_add_sub_comm, hsum_ω p.1, hsum_ω p.2]

private lemma levy_rademacher_anti_concentration {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {k : ℕ} {Δ : Fin k → Ω → ℝ} {R : Ω → ℝ}
    (hΔ_meas : ∀ i, Measurable (Δ i)) (hR_meas : Measurable R)
    (hind : iIndepFun (Fin.lastCases R Δ : Fin (k + 1) → Ω → ℝ) Q)
    (hsym : ∀ i : Fin k, Measure.map (fun x ↦ -x) (Measure.map (Δ i) Q) = Measure.map (Δ i) Q) :
    Q.real {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} ≤
      ∫ ω, (1 / Real.sqrt ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card + 1)) ∂Q := by
  let μB := uniformBoolCubeMeasure (Fin k); let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hflip_law : ∀ x : Fin k → Bool,
      Measure.map (fun ω ↦ (fun i : Fin k ↦ sgn (x i) * Δ i ω, R ω)) Q =
        Measure.map (fun ω ↦ (fun i : Fin k ↦ Δ i ω, R ω)) Q := fun x ↦ by
    let F : Fin (k + 1) → Ω → ℝ := Fin.lastCases R Δ
    let G : Fin (k + 1) → Ω → ℝ := Fin.lastCases R (fun i ω ↦ sgn (x i) * Δ i ω)
    have hF_meas : ∀ j, Measurable (F j) := fun j ↦
      Fin.lastCases (motive := fun j ↦ Measurable (F j))
        (by simpa [F] using hR_meas) (fun i ↦ by simpa [F] using hΔ_meas i) j
    let φ : Fin (k + 1) → ℝ → ℝ := Fin.lastCases id (fun i u ↦ sgn (x i) * u)
    have hφ : ∀ j, Measurable (φ j) := fun j ↦
      Fin.lastCases (motive := fun j ↦ Measurable (φ j)) (by simp [φ, measurable_id])
        (fun i ↦ by simpa [φ] using measurable_id.const_mul (sgn (x i))) j
    have hG_ind : iIndepFun G Q := by
      rw [show G = fun j ω ↦ φ j (F j ω) from by
        ext j ω; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [G, F, φ]]
      exact hind.comp φ hφ
    have hG_marg : ∀ j, HasLaw (G j) (Measure.map (F j) Q) Q := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [G, F] using (⟨hR_meas.aemeasurable, rfl⟩ : HasLaw R (Measure.map R Q) Q)
      · simp only [G, F, Fin.lastCases_castSucc]
        refine ⟨((hΔ_meas i).const_mul (sgn (x i))).aemeasurable, ?_⟩
        cases hxi : x i
        · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
          rw [show (fun ω ↦ -Δ i ω) = (fun u ↦ -u) ∘ Δ i from rfl,
            ← Measure.map_map measurable_neg (hΔ_meas i), hsym i]
        · simp [sgn]
    have hpi_eq : Measure.map (fun ω j ↦ G j ω) Q = Measure.map (fun ω j ↦ F j ω) Q :=
      (hG_ind.hasLaw_pi hG_marg).map_eq.trans
        (hind.hasLaw_pi fun j ↦ ⟨(hF_meas j).aemeasurable, rfl⟩).map_eq.symm
    let proj : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ :=
      fun v ↦ (fun i ↦ v i.castSucc, v (Fin.last k))
    have hproj_m : Measurable proj :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last k))
    have hG_meas : ∀ j, Measurable (G j) := fun j ↦
      Fin.lastCases (motive := fun j ↦ Measurable (G j)) (by simpa [G] using hR_meas)
        (fun i ↦ by simpa [G] using (hΔ_meas i).const_mul (sgn (x i))) j
    have h1 := congrArg (Measure.map proj) hpi_eq
    rw [Measure.map_map hproj_m (measurable_pi_iff.mpr hG_meas),
      Measure.map_map hproj_m (measurable_pi_iff.mpr hF_meas),
      show proj ∘ (fun ω j ↦ G j ω) = fun ω ↦ (fun i : Fin k ↦ sgn (x i) * Δ i ω, R ω) by
        ext ω i <;> simp [proj, G],
      show proj ∘ (fun ω j ↦ F j ω) = fun ω ↦ (fun i : Fin k ↦ Δ i ω, R ω) by
        ext ω i <;> simp [proj, F]] at h1
    exact h1
  let Zset : Set ((Fin k → ℝ) × ℝ) := {p | (∑ i : Fin k, p.1 i) + p.2 = 0}
  have hZset_m : MeasurableSet Zset := measurableSet_eq_fun
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).add
      measurable_snd) measurable_const
  have hprob_x : ∀ x : Fin k → Bool, Q.real {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} =
      Q.real {ω | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} := fun x ↦ by
    have hm1 := (measurable_pi_iff.mpr hΔ_meas).prodMk hR_meas
    have hm2 := (measurable_pi_iff.mpr fun i ↦ (hΔ_meas i).const_mul (sgn (x i))).prodMk hR_meas
    rw [Measure.real, Measure.real,
      show {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} = (fun ω ↦ (fun i : Fin k ↦ Δ i ω, R ω)) ⁻¹' Zset
        from rfl,
      show {ω | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} =
        (fun ω ↦ (fun i : Fin k ↦ sgn (x i) * Δ i ω, R ω)) ⁻¹' Zset from rfl,
      ← Measure.map_apply hm1 hZset_m, ← Measure.map_apply hm2 hZset_m, hflip_law x]
  have hconst_μB : ∫ _ : Fin k → Bool, Q.real {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} ∂μB =
      Q.real {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} := by
    rw [integral_const, probReal_univ, one_smul]
  have havg : Q.real {ω | (∑ i : Fin k, Δ i ω) + R ω = 0} =
      ∫ x, Q.real {ω | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} ∂μB :=
    hconst_μB.symm.trans (integral_congr_ae (Filter.Eventually.of_forall hprob_x))
  rw [havg]
  let E : Set ((Fin k → Bool) × Ω) := {q | (∑ i : Fin k, sgn (q.1 i) * Δ i q.2) + R q.2 = 0}
  have hm_sumE : Measurable (fun q : (Fin k → Bool) × Ω ↦
      (∑ i : Fin k, sgn (q.1 i) * Δ i q.2) + R q.2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((Measurable.of_discrete (f := sgn)).comp
        ((measurable_pi_apply i).comp measurable_fst)).mul
        ((hΔ_meas i).comp measurable_snd)).add (hR_meas.comp measurable_snd)
  have hE_m : MeasurableSet E := measurableSet_eq_fun hm_sumE measurable_const
  have hind_int : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (μB.prod Q) :=
    (integrable_const (1 : ℝ)).indicator hE_m
  have hslice_x : ∀ x : Fin k → Bool,
      Q.real {ω | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} =
        ∫ ω, (E.indicator fun _ ↦ (1 : ℝ)) (x, ω) ∂Q := fun x ↦ by
    have hset_x : MeasurableSet {ω : Ω | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} :=
      hE_m.preimage (measurable_const.prodMk measurable_id)
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator hset_x]; rfl
  simp_rw [hslice_x]
  rw [← integral_prod _ hind_int, integral_prod_symm _ hind_int]
  have hbound_int : Integrable (fun ω ↦
      1 / Real.sqrt ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card + 1)) Q := by
    have hm_cnt : Measurable (fun ω ↦
        ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card : ℝ)) := by
      have heq_s : (fun ω ↦ ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card : ℝ)) =
          fun ω ↦ ∑ i : Fin k, ({0}ᶜ : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Δ i ω) := by
        ext ω; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h0 : Δ i ω = 0 <;> simp [h0]
      rw [heq_s]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (measurableSet_singleton 0).compl).comp (hΔ_meas i)
    refine Integrable.of_bound ((measurable_const.div (Real.continuous_sqrt.measurable.comp
      (hm_cnt.add measurable_const))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcard_nn : (0 : ℝ) ≤ (Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card :=
      Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith)
  refine integral_mono (hind_int.integral_prod_right) hbound_int fun ω ↦ ?_
  have hslice_ω : (∫ x, (E.indicator fun _ ↦ (1 : ℝ)) (x, ω) ∂μB) =
      μB.real {x : Fin k → Bool | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} := by
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator (.of_discrete)]; rfl
  rw [hslice_ω]
  let v : Fin k → ℝ := fun i ↦ 2 * Δ i ω; let a : ℝ := (∑ i : Fin k, Δ i ω) - R ω
  have hset_eq : {x : Fin k → Bool | (∑ i : Fin k, sgn (x i) * Δ i ω) + R ω = 0} =
      {x : Fin k → Bool | (∑ i : Fin k, if x i then v i else 0) = a} := by
    ext x; simp only [Set.mem_ofPred_eq, v, a, sgn]
    have hsum_id : ∀ i : Fin k,
        (if x i then (1 : ℝ) else -1) * Δ i ω = (if x i then 2 * Δ i ω else 0) - Δ i ω :=
      fun i ↦ by cases x i with | false => simp | true => simp; ring
    simp_rw [hsum_id, Finset.sum_sub_distrib]; constructor <;> intro h <;> linarith
  have hsupp_eq : (Function.support v).ncard =
      (Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [v]
  rw [hset_eq, ← hsupp_eq]; exact littlewood_offord_real_le_inv_sqrt_add_one v a

private lemma binomial_inv_sqrt_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) {Δ : Fin k → Ω → ℝ} {q : ℝ}
    (hΔ_meas : ∀ i, Measurable (Δ i)) (hind : iIndepFun Δ Q)
    (hq : ∀ i : Fin k, Q.real {ω | Δ i ω ≠ 0} = q) :
    ∫ ω, (1 / Real.sqrt ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card + 1)) ∂Q ≤
      (6 / ((k : ℝ) * q + 1)) + Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := by
  have hq_nn : 0 ≤ q := hq ⟨0, hk⟩ ▸ measureReal_nonneg
  have hq_le1 : q ≤ 1 := hq ⟨0, hk⟩ ▸ measureReal_le_one
  let ind₀ : ℝ → ℝ := ({0}ᶜ : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  let X_i : Fin k → Ω → ℝ := fun i ω ↦ ind₀ (Δ i ω)
  let Y_i : Fin k → Ω → ℝ := fun i ω ↦ X_i i ω - q
  have hind₀_m : Measurable ind₀ := measurable_const.indicator (measurableSet_singleton 0).compl
  have hX_meas : ∀ i : Fin k, Measurable (X_i i) := fun i ↦ hind₀_m.comp (hΔ_meas i)
  have hY_meas : ∀ i : Fin k, Measurable (Y_i i) := fun i ↦ (hX_meas i).sub measurable_const
  have hX_int : ∀ i : Fin k, Integrable (X_i i) Q := fun i ↦
    Integrable.of_bound (hX_meas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X_i, ind₀]; by_cases h0 : Δ i ω = 0 <;> simp [h0])
  have hY_bdd : ∀ (i : Fin k) (ω : Ω), |Y_i i ω| ≤ 1 := fun i ω ↦ by
    dsimp only [Y_i, X_i, ind₀]; by_cases h0 : Δ i ω = 0 <;> simp [h0, abs_le] <;> constructor <;>
      linarith
  have hY_mul_int : ∀ i j : Fin k, Integrable (fun ω ↦ Y_i i ω * Y_i j ω) Q := fun i j ↦
    Integrable.of_bound ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hY_bdd i ω) (hY_bdd j ω) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))
  have hEX : ∀ i : Fin k, ∫ ω, X_i i ω ∂Q = q := fun i ↦ by
    have hpre : (X_i i) = {ω | Δ i ω ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h0 : Δ i ω = 0 <;> simp [X_i, ind₀, h0]
    have hm_ne0 : MeasurableSet {ω | Δ i ω ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (hΔ_meas i)
    rw [hpre, integral_indicator hm_ne0, setIntegral_one_eq_measureReal, hq i]
  have hEY : ∀ i : Fin k, ∫ ω, Y_i i ω ∂Q = 0 := fun i ↦ by
    dsimp only [Y_i]; rw [integral_sub (hX_int i) (integrable_const q), hEX i, integral_const,
      probReal_univ, one_smul, sub_self]
  have hEY2 : ∀ i : Fin k, ∫ ω, Y_i i ω * Y_i i ω ∂Q ≤ q := fun i ↦ by
    simp_rw [show ∀ ω, Y_i i ω * Y_i i ω = (1 - 2 * q) * X_i i ω + q ^ 2 from fun ω ↦ by
      dsimp only [Y_i, X_i, ind₀]; by_cases h0 : Δ i ω = 0 <;> simp [h0] <;> ring]
    rw [integral_add ((hX_int i).const_mul _) (integrable_const _), integral_const_mul, hEX i,
      integral_const, probReal_univ, one_smul]
    nlinarith
  let N_fn : Ω → ℝ := fun ω ↦ ((Finset.univ.filter (fun i : Fin k ↦ Δ i ω ≠ 0)).card : ℝ)
  have hN_eq : ∀ ω : Ω, N_fn ω = ∑ i : Fin k, X_i i ω := fun ω ↦ by
    dsimp only [N_fn, X_i, ind₀]; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h0 : Δ i ω = 0 <;> simp [h0]
  have hN_meas : Measurable N_fn := by
    rw [funext hN_eq]; exact Finset.measurable_sum _ fun i _ ↦ hX_meas i
  have hsumY : ∀ ω : Ω, (N_fn ω - (k : ℝ) * q) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, Y_i i ω * Y_i j ω := fun ω ↦ by
    have h1 : N_fn ω - (k : ℝ) * q = ∑ i : Fin k, Y_i i ω := by
      rw [hN_eq ω]; dsimp only [Y_i]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hvar : ∫ ω, (N_fn ω - (k : ℝ) * q) ^ 2 ∂Q ≤ (k : ℝ) * q := by
    simp_rw [hsumY]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hY_mul_int i j]
    have hY_ind : iIndepFun Y_i Q :=
      hind.comp (fun _ x ↦ ind₀ x - q) fun _ ↦ hind₀_m.sub measurable_const
    have hinner : ∀ i : Fin k, (∫ ω, ∑ j : Fin k, Y_i i ω * Y_i j ω ∂Q) ≤ q := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hY_mul_int i j,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i, ∫ ω, Y_i i ω * Y_i j ω ∂Q = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          change ∫ ω, (Y_i i * Y_i j) ω ∂Q = 0
          rw [(hY_ind.indepFun (Finset.ne_of_mem_erase hj).symm).integral_mul_eq_mul_integral
            (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable, hEY i, zero_mul]
      rw [hoff, add_zero]; exact hEY2 i
    calc (∑ i : Fin k, ∫ ω, ∑ j : Fin k, Y_i i ω * Y_i j ω ∂Q)
        ≤ ∑ _ : Fin k, q := Finset.sum_le_sum fun i _ ↦ hinner i
      _ = (k : ℝ) * q := by simp
  let f : Ω → ℝ := fun ω ↦ 1 / Real.sqrt (N_fn ω + 1)
  have hf_meas : Measurable f :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp (hN_meas.add measurable_const))
  have hf_le1 : ∀ ω : Ω, f ω ≤ 1 := fun ω ↦ by
    dsimp only [f]; have hN_nn : 0 ≤ N_fn ω := Nat.cast_nonneg _
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hf_int : Integrable f Q := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [f, N_fn]; positivity)]; exact hf_le1 ω)
  by_cases hkq : (k : ℝ) * q ≤ 5
  · have h6 : 1 ≤ 6 / ((k : ℝ) * q + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hint_le1 : ∫ ω, f ω ∂Q ≤ 1 :=
      (integral_mono hf_int (integrable_const 1) hf_le1).trans_eq (by simp)
    have hrt_nn : 0 ≤ Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := by positivity
    exact hint_le1.trans (by linarith)
  · push Not at hkq
    let A : Set Ω := {ω | ((k : ℝ) * q / 2) ^ 2 ≤ (N_fn ω - (k : ℝ) * q) ^ 2}
    have hA_m : MeasurableSet A :=
      measurableSet_le measurable_const ((hN_meas.sub measurable_const).pow_const 2)
    have hsq_int : Integrable (fun ω ↦ (N_fn ω - (k : ℝ) * q) ^ 2) Q := by
      simp_rw [hsumY]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hY_mul_int i j
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (N_fn ω - (k : ℝ) * q))
      hsq_int (((k : ℝ) * q / 2) ^ 2)
    have hQA_le : Q.real A ≤ 6 / ((k : ℝ) * q + 1) := by
      have h1 : (((k : ℝ) * q / 2) ^ 2) * Q.real A ≤ (k : ℝ) * q := hmarkov.trans hvar
      have hQA_4 : Q.real A ≤ 4 / ((k : ℝ) * q) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      refine hQA_4.trans ?_; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hpt_split : ∀ ω : Ω,
        f ω ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω +
          Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := fun ω ↦ by
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        have hrt_nn : 0 ≤ Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := by positivity
        linarith [hf_le1 ω]
      · rw [Set.indicator_of_notMem hωA, zero_add]
        have habs : |N_fn ω - (k : ℝ) * q| < (k : ℝ) * q / 2 := by
          have := sq_lt_sq.mp (by simpa [A] using hωA)
          rwa [abs_of_pos (by linarith : 0 < (k : ℝ) * q / 2)] at this
        have hN_ge : ((k : ℝ) * q + 1) / 2 ≤ N_fn ω + 1 := by
          have := (abs_lt.mp habs).1; linarith
        dsimp only [f]
        have hrt_le := Real.sqrt_le_sqrt hN_ge
        rw [Real.sqrt_div (by linarith)] at hrt_le
        have hpos1 : 0 < Real.sqrt ((k : ℝ) * q + 1) / Real.sqrt 2 :=
          div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr zero_lt_two)
        simpa [one_div_div] using one_div_le_one_div_of_le hpos1 hrt_le
    calc ∫ ω, f ω ∂Q
        ≤ ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω +
            Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1)) ∂Q :=
          integral_mono hf_int
            ((integrable_const (1 : ℝ)).indicator hA_m |>.add (integrable_const _)) hpt_split
      _ = Q.real A + Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator hA_m) (integrable_const _),
            integral_indicator hA_m, setIntegral_one_eq_measureReal, integral_const,
            probReal_univ, one_smul]
      _ ≤ 6 / ((k : ℝ) * q + 1) + Real.sqrt 2 / Real.sqrt ((k : ℝ) * q + 1) := by linarith

private lemma additive_on_Ioc_eq_linear {a : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hadd : ∀ u v : ℝ, 0 < u → 0 < v → u + v ≤ τ → a (u + v) = a u + a v)
    (hcont : ∀ s ∈ Ioc 0 τ, ContinuousWithinAt a (Ioc 0 τ) s) :
    ∀ s ∈ Ioc 0 τ, a s = (s / τ) * a τ := by
  have hmul_nat : ∀ (m : ℕ), 1 ≤ m → ∀ u : ℝ, 0 < u → (m : ℝ) * u ≤ τ →
      a ((m : ℝ) * u) = (m : ℝ) * a u := by
    intro m hm; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction n with
    | zero => intro u _ _; simp
    | succ n ih =>
      intro u hu hle
      have hle' : ((n + 1 : ℕ) : ℝ) * u ≤ τ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hu.le).trans hle
      have hsplit : ((n + 2 : ℕ) : ℝ) * u = ((n + 1 : ℕ) : ℝ) * u + u := by push_cast; ring
      rw [hsplit, hadd _ u (mul_pos (by positivity) hu) hu (hsplit ▸ hle),
        ih (Nat.le_add_left 1 n) u hu hle']; push_cast; ring
  have hrat : ∀ (p q : ℕ), 1 ≤ p → p ≤ q →
      a (((p : ℝ) / (q : ℝ)) * τ) = ((p : ℝ) / (q : ℝ)) * a τ := by
    intro p q hp hpq
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (hp.trans hpq)
    have h1 := hmul_nat p hp (τ / (q : ℝ)) (div_pos hτ hq_pos) (by
      rw [mul_div_assoc', div_le_iff₀ hq_pos, mul_comm τ (q : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq) hτ.le)
    have h2 := hmul_nat q (hp.trans hpq) (τ / (q : ℝ)) (div_pos hτ hq_pos)
      (by rw [mul_div_cancel₀ _ hq_pos.ne'])
    rw [mul_div_cancel₀ _ hq_pos.ne'] at h2
    rw [show ((p : ℝ) / (q : ℝ)) * τ = (p : ℝ) * (τ / (q : ℝ)) by ring, h1,
      show a (τ / (q : ℝ)) = a τ / (q : ℝ) from by rw [eq_div_iff hq_pos.ne', mul_comm, ← h2]]; ring
  intro s ⟨hs0, hsτ⟩
  rcases eq_or_lt_of_le hsτ with rfl | hst_lt
  · rw [div_self hτ.ne', one_mul]
  · let p_n : ℕ → ℕ := fun n ↦ ⌊(s / τ) * (n + 1 : ℝ)⌋₊ + 1
    let r_n : ℕ → ℝ := fun n ↦ ((p_n n : ℝ) / (n + 1 : ℝ)) * τ
    have hp_pos : ∀ n : ℕ, 1 ≤ p_n n := fun n ↦ Nat.succ_le_succ (Nat.zero_le _)
    have hp_le_q : ∀ n : ℕ, p_n n ≤ n + 1 := fun n ↦ (Nat.floor_lt (by positivity)).mpr (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hτ, mul_comm ((n + 1 : ℕ) : ℝ) τ]; push_cast
      exact mul_lt_mul_of_pos_right hst_lt (by positivity))
    have hr_mem : ∀ n : ℕ, r_n n ∈ Ioc 0 τ := fun n ↦ by
      have hq_pos : (0 : ℝ) < n + 1 := by positivity
      have hle1 : (p_n n : ℝ) / (n + 1 : ℝ) ≤ 1 :=
        (div_le_one hq_pos).mpr (by exact_mod_cast hp_le_q n)
      exact ⟨mul_pos (div_pos (Nat.cast_pos.mpr (hp_pos n)) hq_pos) hτ, by nlinarith⟩
    have hr_tendsto : Tendsto r_n atTop (𝓝 s) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (τ / ε)
      refine ⟨N, fun n hn ↦ ?_⟩; dsimp only [r_n, p_n]
      have hq_pos : (0 : ℝ) < n + 1 := by positivity
      have hfl := Nat.floor_le (by positivity : 0 ≤ (s / τ) * (n + 1 : ℝ))
      have hlt_fl := Nat.lt_floor_add_one ((s / τ) * (n + 1 : ℝ))
      have hs_eq : s * (n + 1 : ℝ) = ((s / τ) * (n + 1 : ℝ)) * τ := by field_simp [hτ.ne']
      have hs_lt : s < (((⌊(s / τ) * (n + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) * τ := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hq_pos, hs_eq]; push_cast
        exact mul_lt_mul_of_pos_right hlt_fl hτ
      have hle_s : (((⌊(s / τ) * (n + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) * τ ≤
          s + τ / (n + 1 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
        rw [show (s + τ / (n + 1 : ℝ)) * (n + 1 : ℝ) = s * (n + 1 : ℝ) + τ by
          field_simp [hq_pos.ne'], hs_eq]; push_cast; nlinarith
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have hdiv_lt : τ / (n + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ hq_pos]
        have hN' : τ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have hn' : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
        nlinarith
      linarith
    have hlim1 : Tendsto (a ∘ r_n) atTop (𝓝 (a s)) :=
      (hcont s ⟨hs0, hsτ⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        r_n hr_tendsto (Filter.Eventually.of_forall hr_mem))
    have heq_fn : a ∘ r_n = fun n ↦ (r_n n / τ) * a τ := funext fun n ↦ by
      dsimp only [Function.comp_apply, r_n]
      have h := hrat (p_n n) (n + 1) (hp_pos n) (hp_le_q n)
      push_cast at h; rw [h, mul_div_cancel_right₀ _ hτ.ne']
    rw [heq_fn] at hlim1; exact tendsto_nhds_unique hlim1 ((hr_tendsto.div_const τ).mul_const (a τ))

private lemma measurable_levy_pos_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) :
    Measurable (fun s : ℝ ↦ P.real {ω | 0 < X (max s 0) ω}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm_un : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1) := hX.measurable_uncurry
  have hset : MeasurableSet {p : Ω × ℝ | 0 < X (max p.2 0) p.1} := hm_un measurableSet_Ioi
  rw [show (fun s : ℝ ↦ P.real {ω | 0 < X (max s 0) ω}) = fun s : ℝ ↦ ∫ ω,
      ({p : Ω × ℝ | 0 < X (max p.2 0) p.1}.indicator fun _ ↦ (1 : ℝ)) (ω, s) ∂P from funext
    fun s ↦ by
      have hm_s : MeasurableSet {ω : Ω | 0 < X (max s 0) ω} :=
        (hm_un.comp (measurable_id.prodMk measurable_const)) measurableSet_Ioi
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hm_s]; rfl]
  exact (measurable_const.indicator hset).stronglyMeasurable.integral_prod_left'.measurable

private lemma integrableOn_levy_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) (τ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ P.real {ω | 0 < X s ω}) (Ioc 0 τ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_levy_pos_max hX).aestronglyMeasurable.restrict 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)).congr_fun
    (fun s hs ↦ by dsimp only; rw [max_eq_left hs.1.le]) measurableSet_Ioc

private lemma levy_measure_eq_zero_of_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hint_pos : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, P.real {ω | 0 < X s ω} = c * t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    P {ω | X t₀ ω = 0} = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hc0 : 0 < c := hc.1; have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  rw [← measureReal_eq_zero_iff (measure_ne_top P _)]; by_contra hα_ne
  have hα_pos : 0 < P.real {ω | X t₀ ω = 0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hα_ne)
  set α : ℝ := P.real {ω | X t₀ ω = 0}
  let Q := P.prod P; let q_fn : ℝ → ℝ := fun s ↦ Q.real {p : Ω × Ω | X s p.1 - X s p.2 ≠ 0}
  let M₀ : ℝ := max 1 ((12 / α ^ 2) ^ 2)
  have hM₀_pos : 1 ≤ M₀ := le_max_left _ _
  have hkq_bdd : ∀ s : ℝ, 0 < s → s ≤ t₀ / 2 → (⌊t₀ / s⌋₊ : ℝ) * q_fn s ≤ M₀ := by
    intro s hs hst₀; let k : ℕ := ⌊t₀ / s⌋₊
    have h2_le : (2 : ℝ) ≤ t₀ / s := (le_div_iff₀ hs).mpr (by linarith)
    have hk_pos : 1 ≤ k := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
    have hk_le : (k : ℝ) * s ≤ t₀ := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
    obtain ⟨hZ_ind, hZ_map, hZ_sym, hZ_sum⟩ := levy_symm_grid_indep hX hs hk_le
    let grid : Fin (k + 2) → ℝ≥0 := fun j ↦
      if j.val ≤ k then ((j.val : ℝ) * s).toNNReal else t₀.toNNReal
    let g : Fin (k + 1) → Ω → ℝ := fun j ω ↦
      X (grid j.succ : ℝ) ω - X (grid j.castSucc : ℝ) ω
    let Z : Fin (k + 1) → Ω × Ω → ℝ := fun j p ↦ g j p.1 - g j p.2
    have hZ_meas : ∀ j : Fin (k + 1), Measurable (Z j) := fun j ↦
      (((hX.measurable_eval (NNReal.coe_nonneg _)).sub
        (hX.measurable_eval (NNReal.coe_nonneg _))).comp measurable_fst).sub
        (((hX.measurable_eval (NNReal.coe_nonneg _)).sub
          (hX.measurable_eval (NNReal.coe_nonneg _))).comp measurable_snd)
    let Δ : Fin k → Ω × Ω → ℝ := fun i ↦ Z i.castSucc
    let R : Ω × Ω → ℝ := Z (Fin.last k)
    have hlast_eq : (Fin.lastCases R Δ : Fin (k + 1) → Ω × Ω → ℝ) = Z := by
      ext j p; induction j using Fin.lastCases with | last => simp [R] | cast i => simp [Δ]
    have hrad := levy_rademacher_anti_concentration
      (fun i ↦ hZ_meas i.castSucc) (hZ_meas (Fin.last k))
      (by rw [hlast_eq]; exact hZ_ind) (fun i ↦ hZ_sym i.castSucc)
    have hΔ_q : ∀ i : Fin k, Q.real {p | Δ i p ≠ 0} = q_fn s := fun i ↦ by
      have hm2 : Measurable (fun p : Ω × Ω ↦ X s p.1 - X s p.2) :=
        ((hX.measurable_eval hs.le).comp measurable_fst).sub
          ((hX.measurable_eval hs.le).comp measurable_snd)
      change Q.real ((Z i.castSucc) ⁻¹' ({0}ᶜ : Set ℝ)) =
        Q.real ((fun p : Ω × Ω ↦ X s p.1 - X s p.2) ⁻¹' ({0}ᶜ : Set ℝ))
      rw [Measure.real, Measure.real,
        ← Measure.map_apply (hZ_meas i.castSucc) (measurableSet_singleton 0).compl,
        ← Measure.map_apply hm2 (measurableSet_singleton 0).compl, hZ_map i]
    have hbin := binomial_inv_sqrt_bound hk_pos (fun i ↦ hZ_meas i.castSucc)
      (hZ_ind.precomp (Fin.castSucc_injective k)) hΔ_q
    have hα2_le : α ^ 2 ≤ Q.real {p : Ω × Ω | (∑ i : Fin k, Δ i p) + R p = 0} := by
      have hsub : ({ω | X t₀ ω = 0} ×ˢ {ω | X t₀ ω = 0}) ⊆
          {p : Ω × Ω | (∑ i : Fin k, Δ i p) + R p = 0} := fun ⟨ω₁, ω₂⟩ ⟨h1, h2⟩ ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        change (∑ i : Fin k, Z i.castSucc (ω₁, ω₂)) + Z (Fin.last k) (ω₁, ω₂) = 0
        rw [hZ_sum (ω₁, ω₂), h1, h2, sub_self]
      have hprod_eq : Q.real ({ω | X t₀ ω = 0} ×ˢ {ω | X t₀ ω = 0}) = α ^ 2 := by
        dsimp only [Q, α]
        rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, sq]
      exact hprod_eq ▸ measureReal_mono hsub
    have hineq := (hα2_le.trans hrad).trans hbin
    by_contra hgt; push Not at hgt
    have hgt2 : (12 / α ^ 2) ^ 2 < (k : ℝ) * q_fn s :=
      (le_max_right 1 ((12 / α ^ 2) ^ 2)).trans_lt hgt
    have hrt_gt : 12 / α ^ 2 < Real.sqrt ((k : ℝ) * q_fn s + 1) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 / α ^ 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hkq_gt1 : 1 < (k : ℝ) * q_fn s := hM₀_pos.trans_lt hgt
    have hterm1 : 6 / ((k : ℝ) * q_fn s + 1) < α ^ 2 / 2 := by
      have h1 : 6 / ((k : ℝ) * q_fn s + 1) ≤ 6 / Real.sqrt ((k : ℝ) * q_fn s + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      have h2 : 6 / Real.sqrt ((k : ℝ) * q_fn s + 1) < 6 / (12 / α ^ 2) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hrt_gt
      have h3 : 6 / (12 / α ^ 2) = α ^ 2 / 2 := by field_simp; ring
      linarith
    have hterm2 : Real.sqrt 2 / Real.sqrt ((k : ℝ) * q_fn s + 1) < α ^ 2 / 2 := by
      have h1 : Real.sqrt 2 / Real.sqrt ((k : ℝ) * q_fn s + 1) ≤
          2 / Real.sqrt ((k : ℝ) * q_fn s + 1) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
          (Real.sqrt_nonneg _)
      have h2 : 2 / Real.sqrt ((k : ℝ) * q_fn s + 1) < 2 / (12 / α ^ 2) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hrt_gt
      have h3 : 2 / (12 / α ^ 2) = α ^ 2 / 6 := by field_simp; ring
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
      linarith
    linarith
  have hqs_lin : ∀ s : ℝ, 0 < s → s ≤ t₀ / 2 → q_fn s ≤ (2 * M₀ / t₀) * s := fun s hs hst₀ ↦ by
    have hk_gt : t₀ / (2 * s) ≤ (⌊t₀ / s⌋₊ : ℝ) := by
      have hlt1 := Nat.lt_floor_add_one (t₀ / s)
      have hts_ge2 : 2 ≤ t₀ / s := (le_div_iff₀ hs).mpr (by linarith)
      rw [show t₀ / (2 * s) = (t₀ / s) / 2 by ring]; linarith
    have h1 := (mul_le_mul_of_nonneg_right hk_gt measureReal_nonneg).trans (hkq_bdd s hs hst₀)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]; linarith
  let δ : ℝ := min (1 / 8) (min c (1 - c) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (lt_min hc0 hc1))
  have hδ_le_c : δ ≤ c / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hδ_le_1c : δ ≤ (1 - c) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let C_lin : ℝ := 2 * M₀ / t₀; have hC_pos : 0 < C_lin := div_pos (by positivity) ht₀
  let τ : ℝ := min (t₀ / 2) (δ / (2 * C_lin))
  have hτ_pos : 0 < τ := lt_min (half_pos ht₀) (div_pos hδ_pos (by positivity))
  have hCτ_lt : C_lin * τ < δ := by
    have hle : C_lin * τ ≤ C_lin * (δ / (2 * C_lin)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    rw [show C_lin * (δ / (2 * C_lin)) = δ / 2 by field_simp [hC_pos.ne']] at hle; linarith
  have hex_atom : ∀ s ∈ Ioc 0 τ, ∃ a : ℝ, 1 - δ < P.real {ω | X s ω = a} := by
    intro s ⟨hs0, hsτ⟩
    have hq_lt : q_fn s < δ :=
      (hqs_lin s hs0 (hsτ.trans (min_le_left _ _))).trans_lt
        ((mul_le_mul_of_nonneg_left hsτ hC_pos.le).trans_lt hCτ_lt)
    have hm_eq : MeasurableSet {p : Ω × Ω | X s p.1 = X s p.2} :=
      measurableSet_eq_fun ((hX.measurable_eval hs0.le).comp measurable_fst)
        ((hX.measurable_eval hs0.le).comp measurable_snd)
    have hdiag_gt : 1 - δ < Q.real {p : Ω × Ω | X s p.1 = X s p.2} := by
      have hcompl : {p : Ω × Ω | X s p.1 - X s p.2 ≠ 0} =
          {p : Ω × Ω | X s p.1 = X s p.2}ᶜ := by ext ⟨ω₁, ω₂⟩; simp [sub_eq_zero]
      have hsum : Q.real {p : Ω × Ω | X s p.1 = X s p.2} + q_fn s = 1 := by
        dsimp only [q_fn]; rw [hcompl, probReal_compl_eq_one_sub hm_eq]; ring
      linarith
    by_contra hall_le; push Not at hall_le
    have hslice_eq : ∀ ω₂, P.real {ω₁ | X s ω₁ = X s ω₂} =
        ∫ ω₁, ({p : Ω × Ω | X s p.1 = X s p.2}.indicator fun _ ↦ (1 : ℝ)) (ω₁, ω₂) ∂P := by
      intro ω₂; rw [← setIntegral_one_eq_measureReal,
        ← integral_indicator (measurableSet_eq_fun (hX.measurable_eval hs0.le) measurable_const)]
      rfl
    have hfub : Q.real {p : Ω × Ω | X s p.1 = X s p.2} =
        ∫ ω₂, P.real {ω₁ | X s ω₁ = X s ω₂} ∂P := by
      rw [← setIntegral_one_eq_measureReal, ← integral_indicator hm_eq,
        integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hm_eq)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ (hslice_eq ω₂).symm)
    have hslice_m : Measurable (fun ω₂ : Ω ↦ P.real {ω₁ | X s ω₁ = X s ω₂}) := by
      rw [funext hslice_eq]
      exact (measurable_const.indicator hm_eq).stronglyMeasurable.integral_prod_left'.measurable
    have hint_slice : Integrable (fun ω₂ : Ω ↦ P.real {ω₁ | X s ω₁ = X s ω₂}) P :=
      Integrable.of_bound hslice_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hle_const : Q.real {p : Ω × Ω | X s p.1 = X s p.2} ≤ 1 - δ := by
      rw [hfub]; exact (integral_mono hint_slice (integrable_const _)
        fun ω₂ ↦ hall_le (X s ω₂)).trans_eq (by simp)
    linarith
  classical
  let a_fn : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioc 0 τ then (hex_atom s hs).choose else 0
  have ha_spec : ∀ s (hs : s ∈ Ioc 0 τ), 1 - δ < P.real {ω | X s ω = a_fn s} := fun s hs ↦ by
    dsimp only [a_fn]; rw [dite_eq_left_of_eq_true (eq_true hs)]; exact (hex_atom s hs).choose_spec
  have ha_gt_34 : ∀ s ∈ Ioc 0 τ, 3 / 4 < P.real {ω | X s ω = a_fn s} := fun s hs ↦ by
    have := ha_spec s hs; have : δ ≤ 1 / 8 := min_le_left _ _; linarith
  have ha_unique : ∀ s ∈ Ioc 0 τ, ∀ b : ℝ, 1 / 2 < P.real {ω | X s ω = b} → b = a_fn s := by
    intro s hs b hb; by_contra hne
    have hdisj : Disjoint {ω | X s ω = b} {ω | X s ω = a_fn s} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hm2 : MeasurableSet {ω | X s ω = a_fn s} :=
      measurableSet_eq_fun (hX.measurable_eval hs.1.le) measurable_const
    have hunion : P.real ({ω | X s ω = b} ∪ {ω | X s ω = a_fn s}) ≤ 1 := measureReal_le_one
    rw [measureReal_union hdisj hm2] at hunion; linarith [ha_gt_34 s hs]
  have ha_add : ∀ u v : ℝ, 0 < u → 0 < v → u + v ≤ τ → a_fn (u + v) = a_fn u + a_fn v := by
    intro u v hu hv huv; symm; refine ha_unique (u + v) ⟨by linarith, huv⟩ (a_fn u + a_fn v) ?_
    have hinc_prob : P.real {ω | X (u + v) ω - X u ω = a_fn v} = P.real {ω | X v ω = a_fn v} := by
      have hm_inc : Measurable (fun ω ↦ X (u + v) ω - X u ω) :=
        (hX.measurable_eval (by linarith)).sub (hX.measurable_eval hu.le)
      have hmap := hX.map_sub_eq hu.le (by linarith : u ≤ u + v); rw [add_sub_cancel_left] at hmap
      rw [Measure.real, Measure.real,
        show {ω | X (u + v) ω - X u ω = a_fn v} = (fun ω ↦ X (u + v) ω - X u ω) ⁻¹' {a_fn v}
          from rfl,
        show {ω | X v ω = a_fn v} = (X v) ⁻¹' {a_fn v} from rfl,
        ← Measure.map_apply hm_inc (measurableSet_singleton _),
        ← Measure.map_apply (hX.measurable_eval hv.le) (measurableSet_singleton _), hmap]
    let E₁ : Set Ω := {ω | X u ω = a_fn u}; let E₂ : Set Ω := {ω | X (u + v) ω - X u ω = a_fn v}
    have hprob_inter : 1 / 2 < P.real (E₁ ∩ E₂) := by
      have h1 := ha_gt_34 u ⟨hu, by linarith⟩
      have h2 : P.real E₂ > 3 / 4 := by
        dsimp only [E₂]; rw [hinc_prob]; exact ha_gt_34 v ⟨hv, by linarith⟩
      have hunion : P.real (E₁ ∪ E₂) ≤ 1 := measureReal_le_one
      have hm_E₂ : MeasurableSet E₂ :=
        measurableSet_eq_fun ((hX.measurable_eval (by linarith)).sub (hX.measurable_eval hu.le))
          measurable_const
      linarith [measureReal_union_add_inter (μ := P) (s := E₁) (t := E₂) hm_E₂]
    exact hprob_inter.trans_le (measureReal_mono fun ω ⟨h1, h2⟩ ↦ by
      simp only [E₁, E₂, Set.mem_ofPred_eq] at h1 h2 ⊢; linarith)
  have ha_cont : ∀ s ∈ Ioc 0 τ, ContinuousWithinAt a_fn (Ioc 0 τ) s := by
    intro s hs; rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hst := hX.tendsto_measure_norm_sub_gt hs.1.le (half_pos hε)
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hs.1)] at hst
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp
      (hst.eventually (gt_mem_nhds (by positivity : 0 < ENNReal.ofReal (1 / 4))))
    refine ⟨η, hη_pos, fun r hr_m hr_dist ↦ ?_⟩
    have hsmall : P.real {ω | ε / 2 < ‖X r ω - X s ω‖} ≤ 1 / 4 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hη_ball hr_dist).le).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    let A_r : Set Ω := {ω | X r ω = a_fn r}; let A_s : Set Ω := {ω | X s ω = a_fn s}
    let B_rs : Set Ω := {ω | ε / 2 < ‖X r ω - X s ω‖}
    have hinter_pos : 0 < P.real ((A_r ∩ A_s) \ B_rs) := by
      have hunion1 : P.real (A_r ∪ A_s) ≤ 1 := measureReal_le_one
      have hm_As : MeasurableSet A_s := measurableSet_eq_fun (hX.measurable_eval hs.1.le)
        measurable_const
      have hinter1 : P.real (A_r ∩ A_s) > 1 / 2 := by
        linarith [ha_gt_34 r hr_m, ha_gt_34 s hs,
          measureReal_union_add_inter (μ := P) (s := A_r) (t := A_s) hm_As]
      have hsub_b : P.real (A_r ∩ A_s) ≤ P.real ((A_r ∩ A_s) \ B_rs) + P.real B_rs :=
        (measureReal_mono fun ω hω ↦ by
          by_cases hb : ω ∈ B_rs
          · exact Or.inr hb
          · exact Or.inl ⟨hω, hb⟩).trans
          (measureReal_union_le _ _)
      linarith
    obtain ⟨ω₀, ⟨hωr, hωs⟩, hωB⟩ : ((A_r ∩ A_s) \ B_rs).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    simp only [A_r, A_s, B_rs, Set.mem_ofPred_eq, not_lt, Real.norm_eq_abs] at hωr hωs hωB
    rw [Real.dist_eq, ← hωr, ← hωs]; linarith
  have ha_lin := additive_on_Ioc_eq_linear hτ_pos ha_add ha_cont
  have hvol_τ : volume.real (Ioc 0 τ) = τ := by
    rw [Real.volume_real_Ioc_of_le hτ_pos.le, sub_zero]
  by_cases haτ_pos : 0 < a_fn τ
  · have hlower : ∀ s ∈ Ioc 0 τ, c + δ ≤ P.real {ω | 0 < X s ω} := fun s hs ↦ by
      have has_pos : 0 < a_fn s := by
        rw [ha_lin s hs]; exact mul_pos (div_pos hs.1 hτ_pos) haτ_pos
      have hsub_pos : {ω | X s ω = a_fn s} ⊆ {ω | 0 < X s ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      linarith [(ha_spec s hs).trans_le (measureReal_mono hsub_pos), hδ_le_1c]
    have hint_ge : (c + δ) * τ ≤ ∫ s in (0 : ℝ)..τ, P.real {ω | 0 < X s ω} := by
      rw [intervalIntegral.integral_of_le hτ_pos.le]
      calc (c + δ) * τ = ∫ _ in Ioc 0 τ, (c + δ) := by
            rw [setIntegral_const, smul_eq_mul, hvol_τ, mul_comm]
        _ ≤ ∫ s in Ioc 0 τ, P.real {ω | 0 < X s ω} :=
            setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
              (integrableOn_levy_pos hX τ) measurableSet_Ioc hlower
    rw [hint_pos τ hτ_pos.le] at hint_ge; nlinarith
  · have haτ_le : a_fn τ ≤ 0 := not_lt.mp haτ_pos
    have hupper : ∀ s ∈ Ioc 0 τ, P.real {ω | 0 < X s ω} ≤ c - δ := fun s hs ↦ by
      have has_le : a_fn s ≤ 0 := by
        rw [ha_lin s hs]; exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs.1.le hτ_pos.le) haτ_le
      have hdisj : Disjoint {ω | 0 < X s ω} {ω | X s ω = a_fn s} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
      have hm2 : MeasurableSet {ω | X s ω = a_fn s} :=
        measurableSet_eq_fun (hX.measurable_eval hs.1.le) measurable_const
      have hunion : P.real ({ω | 0 < X s ω} ∪ {ω | X s ω = a_fn s}) ≤ 1 := measureReal_le_one
      rw [measureReal_union hdisj hm2] at hunion; linarith [ha_spec s hs, hδ_le_c]
    have hint_le : (∫ s in (0 : ℝ)..τ, P.real {ω | 0 < X s ω}) ≤ (c - δ) * τ := by
      rw [intervalIntegral.integral_of_le hτ_pos.le]
      calc ∫ s in Ioc 0 τ, P.real {ω | 0 < X s ω} ≤ ∫ _ in Ioc 0 τ, (c - δ) :=
            setIntegral_mono_on (integrableOn_levy_pos hX τ)
              (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hupper
        _ = (c - δ) * τ := by rw [setIntegral_const, smul_eq_mul, hvol_τ, mul_comm]
    rw [hint_pos τ hτ_pos.le] at hint_le; nlinarith

private lemma continuousAt_levy_pos_of_no_zero_atom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {t : ℝ} (ht : 0 < t) (hzero : P {ω | X t ω = 0} = 0) :
    ContinuousAt (fun s : ℝ ↦ P.real {ω | 0 < X s ω}) t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [Metric.continuousAt_iff]; intro ε hε
  let F : ℕ → Set Ω := fun n ↦ {ω | -(1 / ((n : ℝ) + 1)) < X t ω ∧ X t ω ≤ 1 / ((n : ℝ) + 1)}
  have hF_m : ∀ n : ℕ, MeasurableSet (F n) := fun n ↦
    (measurableSet_lt measurable_const (hX.measurable_eval ht.le)).inter
      (measurableSet_le (hX.measurable_eval ht.le) measurable_const)
  have hF_anti : Antitone F := fun m n hmn ω ⟨h1, h2⟩ ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith, h2.trans hle⟩
  have hF_inter : (⋂ n : ℕ, F n) = {ω | X t ω = 0} := by
    ext ω; simp only [Set.mem_iInter, F, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h n ↦ ?_⟩
    · by_contra hpos; push Not at hpos; obtain ⟨N, hN⟩ := exists_nat_gt (1 / X t ω)
      have hlt : 1 / ((N : ℝ) + 1) < X t ω := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hpos).mp hN; nlinarith
      linarith [(h N).2]
    · by_contra hneg; push Not at hneg; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-X t ω))
      have hlt : 1 / ((N : ℝ) + 1) < -X t ω := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hN; nlinarith
      linarith [(h N).1]
    · have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [h]; exact ⟨neg_lt_zero.mpr hpos_n, hpos_n.le⟩
  have hF_tendsto : Tendsto (fun n : ℕ ↦ P (F n)) atTop (𝓝 0) := by
    have htend := tendsto_measure_iInter_atTop (fun n ↦ (hF_m n).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top P (F 0)⟩
    rwa [hF_inter, hzero] at htend
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := by positivity
  obtain ⟨N, hN⟩ := (hF_tendsto.eventually (gt_mem_nhds hε2)).exists
  let η : ℝ := 1 / ((N : ℝ) + 1)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hFN_real : P.real (F N) ≤ ε / 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hst := hX.tendsto_measure_norm_sub_gt ht.le hη_pos
  rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)] at hst
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hst.eventually (gt_mem_nhds hε2)).and (lt_mem_nhds ht))
  refine ⟨δ, hδ_pos, fun s hs_dist ↦ ?_⟩
  obtain ⟨hst_s, _⟩ := hδ_ball hs_dist
  have hB_real : P.real {ω | η < ‖X s ω - X t ω‖} < ε / 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hst_s
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hsub1 : {ω | 0 < X t ω} ⊆ {ω | 0 < X s ω} ∪ F N ∪ {ω | η < ‖X s ω - X t ω‖} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq, F, Real.norm_eq_abs] at hω ⊢
    by_cases hs0 : 0 < X s ω; · exact Or.inl (Or.inl hs0)
    · by_cases hle_η : X t ω ≤ η; · exact Or.inl (Or.inr ⟨by linarith, hle_η⟩)
      · right; push Not at hs0 hle_η; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hsub2 : {ω | 0 < X s ω} ⊆ {ω | 0 < X t ω} ∪ F N ∪ {ω | η < ‖X s ω - X t ω‖} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq, F, Real.norm_eq_abs] at hω ⊢
    by_cases ht0 : 0 < X t ω; · exact Or.inl (Or.inl ht0)
    · by_cases hgt_neg : -η < X t ω; · exact Or.inl (Or.inr ⟨hgt_neg, by linarith⟩)
      · right; push Not at ht0 hgt_neg; rw [abs_of_nonneg (by linarith)]; linarith
  have hle1 : P.real {ω | 0 < X t ω} ≤
      P.real {ω | 0 < X s ω} + P.real (F N) + P.real {ω | η < ‖X s ω - X t ω‖} :=
    (measureReal_mono hsub1).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  have hle2 : P.real {ω | 0 < X s ω} ≤
      P.real {ω | 0 < X t ω} + P.real (F N) + P.real {ω | η < ‖X s ω - X t ω‖} :=
    (measureReal_mono hsub2).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Getoor–Sharpe Generalized Arcsine Equivalence** (`cor:GS`): for any real-valued Lévy process
`X` under `P` and any `c ∈ (0, 1)`, the positivity probability `ℙ(X_t > 0)` equals `c` for all
`t > 0` if and only if the normalized occupation time `t⁻¹ A_t = t⁻¹ ∫_0^t 𝟙_{X_s > 0} ds` has
the generalized arcsine distribution `betaMeasure c (1 - c)` for all `t > 0`. -/
theorem getoor_sharpe_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ t : ℝ, 0 < t → P.real {ω | 0 < X t ω} = c) ↔
      (∀ t : ℝ, 0 < t →
        HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω)
          (betaMeasure c (1 - c)) P) := by
  refine ⟨fun hpos t ht ↦ levy_occupation_hasLaw_betaMeasure_of_const_pos hX hc hpos ht,
    fun hlaw ↦ ?_⟩
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hc0 : 0 < c := hc.1; have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
  have hint_pos : ∀ u : ℝ, 0 ≤ u → ∫ s in (0 : ℝ)..u, P.real {ω | 0 < X s ω} = c * u := by
    intro u hu; rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · have h1 := (hlaw u hu_pos).integral_comp (f := id) measurable_id.aestronglyMeasurable
      simp only [Function.comp_def, id_eq] at h1
      rw [TauCeti.Probability.integral_id_betaMeasure hc0 hc1, add_sub_cancel, div_one,
        integral_const_mul, levy_occupationTime_first_moment_pos hX hu] at h1
      exact (inv_mul_eq_iff_eq_mul₀ hu_pos.ne').mp h1 |> fun h ↦ by linarith
  intro t ht
  have hcont_t := continuousAt_levy_pos_of_no_zero_atom hX ht
    (levy_measure_eq_zero_of_integral_pos hX hc hint_pos ht)
  have hint_ivl : IntervalIntegrable (fun s : ℝ ↦ P.real {ω | 0 < X s ω}) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (integrableOn_levy_pos hX t)
  have hsmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ P.real {ω | 0 < X s ω}) (𝓝 t) :=
    ⟨Ioi 0, Ioi_mem_nhds ht, (measurable_levy_pos_max hX).aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        by dsimp only; rw [max_eq_left hs.le])⟩
  have hftc := (intervalIntegral.integral_hasStrictDerivAt_right hint_ivl hsmeas hcont_t).hasDerivAt
  have hlin_deriv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, P.real {ω | 0 < X s ω}) c t :=
    HasDerivAt.congr_of_eventuallyEq (f := fun u : ℝ ↦ c * u)
      (by simpa using (hasDerivAt_id t).const_mul c)
      (by filter_upwards [lt_mem_nhds ht] with u hu; exact hint_pos u hu.le)
  exact hftc.unique hlin_deriv

end GetoorSharpe

/-! ### 4. Intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isLevyProcess_brownianMod_gluedWienerProcess :
    IsLevyProcess stdWienerInfinitePi
      (fun t ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi t.toNNReal ω) := by
  let B := brownianMod gluedWienerProcess stdWienerInfinitePi
  have hB : IsBrownianReal B stdWienerInfinitePi :=
    isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  refine ⟨⟨inferInstance, fun t _ ↦ measurable_brownianMod_eval
      isBrownianReal_gluedWienerProcess t.toNNReal,
    ae_of_all _ fun ω ↦ by simpa using brownianMod_zero isBrownianReal_gluedWienerProcess ω,
    ?_, ?_, ?_⟩,
    fun ω ↦ by
      convert (continuous_brownianMod isBrownianReal_gluedWienerProcess ω).isCadlag using 2 with r
      simp,
    fun ω ↦ by simpa using brownianMod_zero isBrownianReal_gluedWienerProcess ω⟩
  · convert hB.hasIndepIncrements using 2 with r; simp [B]
  · intro s t hs hst
    have hnnd : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = (t - s).toNNReal := NNReal.eq <| by
      change dist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = ((t - s).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs,
        Real.coe_toNNReal _ (sub_nonneg.mpr hst), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    have hmap1 : Measure.map (fun ω ↦ B t.toNNReal ω - B s.toNNReal ω) stdWienerInfinitePi =
        gaussianReal 0 (t - s).toNNReal := by
      have h1 : stdWienerInfinitePi.map (fun ω ↦ B t.toNNReal ω - B s.toNNReal ω) =
          gaussianReal 0 (nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ)) :=
        (hB.hasLaw_sub t.toNNReal s.toNNReal).map_eq
      rwa [hnnd] at h1
    exact hmap1.trans (hB.hasLaw_eval (t - s).toNNReal).map_eq.symm
  · intro t ht ε hε
    have hbound_prob : ∀ s : ℝ, 0 ≤ s →
        stdWienerInfinitePi {ω | ε < ‖B s.toNNReal ω - B t.toNNReal ω‖} ≤
          ENNReal.ofReal (|s - t| / ε ^ 2) := fun s hs ↦ by
      let v : ℝ≥0 := nndist (s.toNNReal : ℝ) (t.toNNReal : ℝ)
      have hv_eq : (v : ℝ) = |s - t| := by
        change dist (s.toNNReal : ℝ) (t.toNNReal : ℝ) = |s - t|
        rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, Real.dist_eq]
      have hpre : {ω | ε < ‖B s.toNNReal ω - B t.toNNReal ω‖} =
          (fun ω ↦ B s.toNNReal ω - B t.toNNReal ω) ⁻¹' {x : ℝ | ε < ‖x‖} := rfl
      have hmeas_sub : Measurable (fun ω ↦ B s.toNNReal ω - B t.toNNReal ω) :=
        (measurable_brownianMod_eval isBrownianReal_gluedWienerProcess s.toNNReal).sub
          (measurable_brownianMod_eval isBrownianReal_gluedWienerProcess t.toNNReal)
      rw [hpre, ← Measure.map_apply hmeas_sub (measurableSet_lt measurable_const measurable_norm),
        show Measure.map (fun ω ↦ B s.toNNReal ω - B t.toNNReal ω) stdWienerInfinitePi =
          gaussianReal 0 v from (hB.hasLaw_sub s.toNNReal t.toNNReal).map_eq]
      have hmark := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v)
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg x)
        ((memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq) (ε ^ 2)
      have hint_val : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
        have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
        simpa [integral_id_gaussianReal] using hvar
      rw [hint_val, hv_eq] at hmark
      have hsub_sq : {x : ℝ | ε < ‖x‖} ⊆ {x : ℝ | ε ^ 2 ≤ x ^ 2} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
        rw [← sq_abs x]; exact (sq_lt_sq.mpr (by rwa [abs_of_pos hε, abs_abs])).le
      have hreal_le : (gaussianReal 0 v).real {x : ℝ | ε < ‖x‖} ≤ |s - t| / ε ^ 2 :=
        (measureReal_mono hsub_sq).trans
          (by rw [le_div_iff₀ (pow_pos hε 2), mul_comm]; exact hmark)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 v) _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have htend_rhs : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (|s - t| / ε ^ 2))
        (𝓝[Ici 0] t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal (|s - t| / ε ^ 2)) :=
        ENNReal.continuous_ofReal.comp
          (((continuous_id.sub continuous_const).abs).div_const (ε ^ 2))
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.Eventually.of_forall fun _ ↦ bot_le)
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun s hs ↦ hbound_prob s hs))

/-- **Non-vacuity witness (`c = 1 / 2`)**: the continuous Brownian modification
`brownianMod gluedWienerProcess stdWienerInfinitePi` is a real-valued Lévy process satisfying both
equivalent conditions of `getoor_sharpe_pos` at `c = 1 / 2`, recovering the classical arcsine law
`betaMeasure (1 / 2) (1 / 2)`. -/
theorem brownian_getoor_sharpe_witness :
    let X : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi t.toNNReal ω
    IsLevyProcess stdWienerInfinitePi X ∧
      (∀ t : ℝ, 0 < t → stdWienerInfinitePi.real {ω | 0 < X t ω} = 1 / 2) ∧
      (∀ t : ℝ, 0 < t →
        HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω)
          (betaMeasure (1 / 2) (1 / 2)) stdWienerInfinitePi) := by
  intro X
  have hlevy : IsLevyProcess stdWienerInfinitePi X := isLevyProcess_brownianMod_gluedWienerProcess
  have hB : IsBrownianReal (brownianMod gluedWienerProcess stdWienerInfinitePi)
      stdWienerInfinitePi := isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  have hlaw_occ : ∀ t : ℝ, 0 < t →
      HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω)
        (betaMeasure (1 / 2) (1 / 2)) stdWienerInfinitePi := fun t ht ↦ by
    have harc := levy_second_arcsine_law hB ht
    rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure] at harc
    have heq : (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω) =
        fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Ioc 0 t))
          (fun s ω ↦ brownianMod gluedWienerProcess stdWienerInfinitePi s.toNNReal ω)
          (Set.Ioi 0) ω := by ext ω; rw [occupationTime_Icc_eq_Ioc]
    rwa [heq]
  exact ⟨hlevy, (getoor_sharpe_pos hlevy ⟨by norm_num, by norm_num⟩).mpr
    (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hlaw_occ), hlaw_occ⟩

/-- **Sharpness witness (`unitPoissonProcess`)**: for `c = 1 - Real.exp (-1) ∈ (0, 1)`, the unit
Poisson process `N_t = unitPoissonProcess t` is a Lévy process satisfying `ℙ(N_1 > 0) = c` at
time `t = 1`, yet its normalized occupation time `t⁻¹ ∫_0^t 𝟙_{N_s > 0} ds` does **not** follow
`betaMeasure c (1 - c)` for all `t > 0` because `ℙ(N_t > 0) = 1 - e^{-t}` is non-constant. -/
theorem unitPoissonProcess_not_getoor_sharpe :
    let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
    let c : ℝ := 1 - Real.exp (-1)
    IsLevyProcess P unitPoissonProcess ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
      P.real {ω | 0 < unitPoissonProcess 1 ω} = c ∧
      ¬ (∀ t : ℝ, 0 < t →
          HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Icc 0 t))
            unitPoissonProcess (Set.Ioi 0) ω)
            (betaMeasure c (1 - c)) P) := by
  intro P c
  have hX : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)), sub_lt_self 1 (Real.exp_pos (-1))⟩
  have hprob_t : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | 0 < unitPoissonProcess t ω} = 1 - Real.exp (-t) := fun t ht ↦ by
    have hlaw := hasLaw_unitPoissonProcess ht; have hm_eval := hX.measurable_eval ht
    have h0_prob : P.real {ω | unitPoissonProcess t ω = 0} = Real.exp (-t) := by
      rw [Measure.real,
        show {ω | unitPoissonProcess t ω = 0} = unitPoissonProcess t ⁻¹' {(0 : ℝ)} from rfl,
        ← Measure.map_apply hm_eval (measurableSet_singleton 0), hlaw.map_eq,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
        show ((Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)}) = {(0 : ℕ)} by ext n; simp,
        ← Measure.real, TauCeti.Probability.poissonMeasure_real_singleton_zero,
        Real.coe_toNNReal _ ht]
    have hpart_nn : P.real {ω | 0 ≤ unitPoissonProcess t ω} = 1 := by
      rw [Measure.real,
        show {ω | 0 ≤ unitPoissonProcess t ω} = unitPoissonProcess t ⁻¹' Set.Ici 0 from rfl,
        ← Measure.map_apply hm_eval measurableSet_Ici, hlaw.map_eq,
        Measure.map_apply Measurable.of_discrete measurableSet_Ici,
        show ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (0 : ℝ)) = Set.univ by ext n; simp,
        measure_univ, ENNReal.toReal_one]
    have hunion : {ω | 0 ≤ unitPoissonProcess t ω} =
        {ω | 0 < unitPoissonProcess t ω} ∪ {ω | unitPoissonProcess t ω = 0} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq.trans (by tauto)
    have hdisj : Disjoint {ω | 0 < unitPoissonProcess t ω} {ω | unitPoissonProcess t ω = 0} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    rw [hunion, measureReal_union hdisj (measurableSet_eq_fun hm_eval measurable_const),
      h0_prob] at hpart_nn
    linarith
  refine ⟨hX, hc_mem, hprob_t 1 zero_le_one, fun h_all ↦ ?_⟩
  have hconst := (getoor_sharpe_pos hX hc_mem).mpr h_all 2 zero_lt_two
  rw [hprob_t 2 (by norm_num)] at hconst; dsimp only [c] at hconst
  have hlt_exp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Witnesses

end Papers.arxiv_2406_09886
