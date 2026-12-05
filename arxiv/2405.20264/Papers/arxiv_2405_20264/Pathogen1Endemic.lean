module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.TwoSpeciesTwoPathogens
public import Papers.arxiv_2405_20264.GlobalStability

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Pathogen-1 Endemic Equilibrium for 2P2V (`arXiv:2405.20264v1`, Theorem 4)

This module proves the general existence of a pathogen-1-endemic / pathogen-2-free equilibrium in
`omegaSet p` whenever `1 < R0v p 0`, for all nonnegative transmission matrices `0 ≤ p.β`
(covering coupled, pure cross-species, unidirectional/triangular, and decoupled 2-species models),
for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v1`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open Topology Filter

public section

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- When `1 < R0v p 0` and both isolated species reproduction numbers satisfy `R_{0p}^1 ≤ 1`,
the coupling product `B₀₁ B₁₀` strictly dominates `(1 - R_{00}^0)(1 - R_{01}^0)`. -/
theorem R0pv_lt_det_one_sub_BvMatrix (p : ModelParams (Fin 2) (Fin 2))
    (hR0 : 1 < R0v p 0) (h0 : R0pv p 0 0 ≤ 1) (h1 : R0pv p 1 0 ≤ 1) :
    (1 - R0pv p 0 0) * (1 - R0pv p 1 0) < BvMatrix p 0 0 1 * BvMatrix p 0 1 0 := by
  rw [R0v_twoSpeciesTwoPathogens_eq, twoByTwoPerronFormula_apply, ← R0pv_apply p 0 0,
    ← R0pv_apply p 1 0] at hR0
  have hdisc_nn :
      0 ≤ (R0pv p 0 0 - R0pv p 1 0) ^ 2 + 4 * BvMatrix p 0 0 1 * BvMatrix p 0 1 0 := by
    have := BvMatrix_nonneg p 0 0 1; have := BvMatrix_nonneg p 0 1 0; positivity
  nlinarith [Real.sq_sqrt hdisc_nn]

private def endemicCap (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) : ℝ :=
  p.b q * p.ε q 0 / ((p.ε q 0 + p.d q) * (p.γ q 0 + p.d q))

private lemma endemicCap_pos (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) :
    0 < endemicCap p q := by
  have := p.hb q; have := p.hε q 0; have := p.hγ q 0; have := p.hd q
  unfold endemicCap; positivity

private lemma R0pv_eq_beta_mul_endemicCap_div (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) :
    R0pv p q 0 = p.β q q 0 * endemicCap p q / p.d q := by
  rw [R0pv_def, S0_apply, endemicCap]
  field_simp [(p.hd q).ne', (add_pos (p.hε q 0) (p.hd q)).ne',
    (add_pos (p.hγ q 0) (p.hd q)).ne']

private def pathogen1State (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    CompIdx (Fin 2) (Fin 2) → ℝ
  | CompIdx.S q => p.b q / (p.β q 0 0 * x + p.β q 1 0 * y + p.d q)
  | CompIdx.L q v =>
      if v = 1 then 0 else (p.γ q 0 + p.d q) / p.ε q 0 * (if q = 0 then x else y)
  | CompIdx.I q v => if v = 1 then 0 else if q = 0 then x else y
  | CompIdx.R q => p.γ q 0 / p.d q * (if q = 0 then x else y)

private lemma pathogen1State_eq_zero_and_mem_omegaSet (p : ModelParams (Fin 2) (Fin 2))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x ∨ 0 < y)
    (h0 : (p.β 0 0 0 * x + p.β 0 1 0 * y) * (endemicCap p 0 - x) = p.d 0 * x)
    (h1 : (p.β 1 0 0 * x + p.β 1 1 0 * y) * (endemicCap p 1 - y) = p.d 1 * y) :
    pathogen1State p x y ∈ omegaSet p ∧
      slirVecField p (pathogen1State p x y) = 0 ∧
      (∀ q : Fin 2, 0 < pathogen1State p x y (CompIdx.S q) ∧
        pathogen1State p x y (CompIdx.L q 1) = 0 ∧
        pathogen1State p x y (CompIdx.I q 1) = 0) ∧
      (∃ q : Fin 2, 0 < pathogen1State p x y (CompIdx.L q 0) ∧
        0 < pathogen1State p x y (CompIdx.I q 0) ∧
        0 < pathogen1State p x y (CompIdx.R q)) := by
  have hd_pos : ∀ q : Fin 2, 0 < p.β q 0 0 * x + p.β q 1 0 * y + p.d q := fun q ↦ by
    have := p.hβ q 0 0; have := p.hβ q 1 0; have := p.hd q; positivity
  have heq : slirVecField p (pathogen1State p x y) = 0 := by
    ext c; cases c with
    | S q =>
        rw [Pi.zero_apply, slirVecField_2p2v_S]
        rcases fin2_cases q with rfl | rfl <;>
          · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
            field_simp [(hd_pos _).ne']; ring
    | L q v =>
        rcases fin2_cases v with rfl | rfl
        · rw [Pi.zero_apply, slirVecField_2p2v_L]
          rcases fin2_cases q with rfl | rfl
          · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
            have hden : (p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0) ≠ 0 :=
              (mul_pos (add_pos (p.hε 0 0) (p.hd 0)) (add_pos (p.hγ 0 0) (p.hd 0))).ne'
            have he0 : (p.β 0 0 0 * x + p.β 0 1 0 * y) * (p.b 0 * p.ε 0 0) =
                (p.β 0 0 0 * x + p.β 0 1 0 * y + p.d 0) * x *
                  ((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0)) := by
              have hmul := congrArg (· * ((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0))) h0
              rw [endemicCap, mul_assoc, sub_mul, div_mul_cancel₀ _ hden] at hmul
              linear_combination hmul
            field_simp [(hd_pos 0).ne', (p.hε 0 0).ne']
            linear_combination he0
          · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
            have hden : (p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1) ≠ 0 :=
              (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 1 0) (p.hd 1))).ne'
            have he1 : (p.β 1 0 0 * x + p.β 1 1 0 * y) * (p.b 1 * p.ε 1 0) =
                (p.β 1 0 0 * x + p.β 1 1 0 * y + p.d 1) * y *
                  ((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1)) := by
              have hmul := congrArg (· * ((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1))) h1
              rw [endemicCap, mul_assoc, sub_mul, div_mul_cancel₀ _ hden] at hmul
              linear_combination hmul
            field_simp [(hd_pos 1).ne', (p.hε 1 0).ne']
            linear_combination he1
        · simp [pathogen1State]
    | I q v =>
        rcases fin2_cases v with rfl | rfl
        · rw [Pi.zero_apply, slirVecField_2p2v_I]
          rcases fin2_cases q with rfl | rfl <;>
            · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
              field_simp [(p.hε _ 0).ne']; ring
        · simp [pathogen1State]
    | R q =>
        rw [Pi.zero_apply, slirVecField_2p2v_R]
        rcases fin2_cases q with rfl | rfl <;>
          · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
            field_simp [(p.hd _).ne']; ring
  have hnn : ∀ c, 0 ≤ pathogen1State p x y c := fun c ↦ by
    cases c with
    | S q => have := p.hb q; have := hd_pos q; exact div_nonneg (by positivity) (by positivity)
    | L q v =>
        rcases fin2_cases v with rfl | rfl
        · have := p.hγ q 0; have := p.hd q; have := p.hε q 0
          rcases fin2_cases q with rfl | rfl <;>
            · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
              positivity
        · simp [pathogen1State]
    | I q v =>
        rcases fin2_cases v with rfl | rfl
        · rcases fin2_cases q with rfl | rfl <;> simpa [pathogen1State]
        · simp [pathogen1State]
    | R q =>
        have := p.hγ q 0; have := p.hd q
        rcases fin2_cases q with rfl | rfl <;>
          · simp only [pathogen1State, Fin.isValue, one_ne_zero, ↓reduceIte]
            positivity
  have hpop : ∀ q : Fin 2, totalPop (pathogen1State p x y) q ≤ S0 p q := fun q ↦ by
    have hsum : slirVecField p (pathogen1State p x y) (CompIdx.S q) +
        (∑ v : Fin 2, slirVecField p (pathogen1State p x y) (CompIdx.L q v)) +
        (∑ v : Fin 2, slirVecField p (pathogen1State p x y) (CompIdx.I q v)) +
        slirVecField p (pathogen1State p x y) (CompIdx.R q) = 0 := by
      simp only [heq, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    have halg : slirVecField p (pathogen1State p x y) (CompIdx.S q) +
        (∑ v : Fin 2, slirVecField p (pathogen1State p x y) (CompIdx.L q v)) +
        (∑ v : Fin 2, slirVecField p (pathogen1State p x y) (CompIdx.I q v)) +
        slirVecField p (pathogen1State p x y) (CompIdx.R q) =
        p.b q - p.d q * totalPop (pathogen1State p x y) q := by
      simp only [slirVecField_S, slirVecField_L, slirVecField_I, slirVecField_R, totalPop_apply,
        Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; ring
    rw [halg] at hsum; rw [S0_apply]
    linarith [(by field_simp [(p.hd q).ne']; linarith :
      totalPop (pathogen1State p x y) q = p.b q / p.d q)]
  refine ⟨(mem_omegaSet_iff p _).mpr ⟨hnn, hpop⟩, heq, fun q ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · have := p.hb q; have := hd_pos q; exact div_pos (by assumption) (by assumption)
  · simp [pathogen1State]
  · simp [pathogen1State]
  · rcases hxy with hx_pos | hy_pos
    · refine ⟨0, ?_, hx_pos, ?_⟩
      · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte]
        have := p.hγ 0 0; have := p.hd 0; have := p.hε 0 0; positivity
      · simp only [pathogen1State, Fin.isValue, ↓reduceIte]
        have := p.hγ 0 0; have := p.hd 0; positivity
    · refine ⟨1, ?_, hy_pos, ?_⟩
      · simp only [pathogen1State, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
        have := p.hγ 1 0; have := p.hd 1; have := p.hε 1 0; positivity
      · simp only [pathogen1State, Fin.isValue, one_ne_zero, ↓reduceIte]
        have := p.hγ 1 0; have := p.hd 1; positivity

private lemma single_species_endemic_pos (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2)
    (hR : 1 < R0pv p q 0) :
    0 < p.β q q 0 ∧ 0 < endemicCap p q - p.d q / p.β q q 0 ∧
      (p.β q q 0 * (endemicCap p q - p.d q / p.β q q 0)) *
        (endemicCap p q - (endemicCap p q - p.d q / p.β q q 0)) =
        p.d q * (endemicCap p q - p.d q / p.β q q 0) := by
  rw [R0pv_eq_beta_mul_endemicCap_div, one_lt_div (p.hd q)] at hR
  have hβ : 0 < p.β q q 0 := by
    by_contra hle
    have h0 : p.β q q 0 = 0 := le_antisymm (not_lt.mp hle) (p.hβ q q 0)
    rw [h0, zero_mul] at hR
    exact (p.hd q).not_ge hR.le
  refine ⟨hβ, sub_pos.mpr ((div_lt_iff₀ hβ).mpr (by linarith)), ?_⟩
  field_simp [hβ.ne']; ring

private lemma exists_forced_eq {d a K m : ℝ} (hd : 0 < d) (hK : 0 < K) (ha : 0 ≤ a)
    (hm : 0 ≤ m) :
    ∃ u : ℝ, 0 ≤ u ∧ (m + a * u) * (K - u) = d * u := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · by_cases hR : d < a * K
    · have ha_pos : 0 < a := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) ha, zero_mul] at hR
        exact hd.not_ge hR.le
      refine ⟨K - d / a, sub_nonneg.mpr ((div_le_iff₀ ha_pos).mpr (by linarith)), ?_⟩
      field_simp [ha_pos.ne']; ring
    · exact ⟨0, le_rfl, by ring⟩
  · let f : ℝ → ℝ := fun u ↦ -((m + a * u) * (K - u) - d * u)
    have hf_cont : ContinuousOn f (Set.Icc 0 K) := by
      unfold f; fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc (f 0) (f K) :=
      ⟨by simp only [f]; linarith [mul_pos hm_pos hK],
        by simp only [f, sub_self, mul_zero, zero_sub, neg_neg]; positivity⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hK.le hf_cont h0
    exact ⟨u, hu_mem.1, by simp only [f] at hu_eq; linarith⟩

private lemma R0pv_max_of_offdiag_zero (p : ModelParams (Fin 2) (Fin 2))
    (h0 : p.β 0 1 0 = 0 ∨ p.β 1 0 0 = 0) (hR0 : 1 < R0v p 0) :
    1 < R0pv p 0 0 ∨ 1 < R0pv p 1 0 := by
  have hmul : BvMatrix p 0 0 1 * BvMatrix p 0 1 0 = 0 := by
    rcases h0 with h | h <;> simp [BvMatrix_apply, h]
  rw [R0v_twoSpeciesTwoPathogens_eq, twoByTwoPerronFormula_apply, ← R0pv_apply p 0 0,
    ← R0pv_apply p 1 0, mul_assoc, hmul, mul_zero, add_zero] at hR0
  rcases le_total (R0pv p 0 0) (R0pv p 1 0) with hle | hle
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)] at hR0
    exact Or.inr (by linarith)
  · rw [Real.sqrt_sq (sub_nonneg.mpr hle)] at hR0
    exact Or.inl (by linarith)

private def gcAux (d a b K u : ℝ) : ℝ := (d / (K - u) - a) / b

private lemma gcAux_nonneg {d a b K u : ℝ} (hb : 0 < b) (hlo : a * (K - u) ≤ d) (hhi : u < K) :
    0 ≤ gcAux d a b K u :=
  div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr hhi)).mpr hlo)) hb.le

private lemma gcAux_pos {d a b K u : ℝ} (hb : 0 < b) (hlo : a * (K - u) < d) (hhi : u < K) :
    0 < gcAux d a b K u :=
  div_pos (sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hhi)).mpr hlo)) hb

private lemma gcAux_strictMonoOn {d a b K : ℝ} (hd : 0 < d) (hb : 0 < b) :
    StrictMonoOn (gcAux d a b K) (Set.Iio K) := fun _ _ _ hc hac ↦
  div_lt_div_of_pos_right (sub_lt_sub_right
    (div_lt_div_of_pos_left hd (sub_pos.mpr hc) (by linarith)) _) hb

private lemma continuousOn_gcAux {d a b K u v : ℝ} (hv : v < K) :
    ContinuousOn (gcAux d a b K) (Set.Icc u v) :=
  ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun _ (hx : _ ∈ Set.Icc u v) ↦
    (sub_pos.mpr (hx.2.trans_lt hv)).ne').sub continuousOn_const).div_const _

private def endemicMin (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) : ℝ :=
  if 1 < R0pv p q 0 then endemicCap p q - p.d q / p.β q q 0 else 0

private lemma endemicMin_spec (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2) :
    0 ≤ endemicMin p q ∧ endemicMin p q < endemicCap p q ∧
      p.β q q 0 * (endemicCap p q - endemicMin p q) ≤ p.d q ∧
      (∀ u, endemicMin p q < u → u < endemicCap p q →
        p.β q q 0 * (endemicCap p q - u) < p.d q) ∧
      (1 < R0pv p q 0 → p.β q q 0 * (endemicCap p q - endemicMin p q) = p.d q) := by
  by_cases hR : 1 < R0pv p q 0
  · obtain ⟨hβ, hpos, _⟩ := single_species_endemic_pos p q hR
    have heq : p.β q q 0 * (endemicCap p q - (endemicCap p q - p.d q / p.β q q 0)) = p.d q := by
      field_simp [hβ.ne']; ring
    refine ⟨by simp only [endemicMin, hR, ↓reduceIte]; exact hpos.le,
      by simp only [endemicMin, hR, ↓reduceIte]; linarith [div_pos (p.hd q) hβ],
      by simp only [endemicMin, hR, ↓reduceIte, heq]; exact le_rfl, fun u hu _ ↦ ?_,
      fun _ ↦ by simp only [endemicMin, hR, ↓reduceIte, heq]⟩
    simp only [endemicMin, hR, ↓reduceIte] at hu
    nlinarith
  · have hmul : p.β q q 0 * endemicCap p q ≤ p.d q := by
      have hle := not_lt.mp hR
      rw [R0pv_eq_beta_mul_endemicCap_div, div_le_one (p.hd q)] at hle
      exact hle
    refine ⟨by simp only [endemicMin, hR, ↓reduceIte]; exact le_rfl,
      by simp only [endemicMin, hR, ↓reduceIte]; exact endemicCap_pos p q,
      by simp only [endemicMin, hR, ↓reduceIte, sub_zero]; exact hmul,
      fun u hu _ ↦ ?_, fun h ↦ absurd h hR⟩
    simp only [endemicMin, hR, ↓reduceIte] at hu
    rcases (p.hβ q q 0).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact p.hd q
    · nlinarith

private lemma coupled_pathogen1_endemic (p : ModelParams (Fin 2) (Fin 2))
    (hb01 : 0 < p.β 0 1 0) (hb10 : 0 < p.β 1 0 0) (hR0 : 1 < R0v p 0) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (p.β 0 0 0 * x + p.β 0 1 0 * y) * (endemicCap p 0 - x) = p.d 0 * x ∧
      (p.β 1 0 0 * x + p.β 1 1 0 * y) * (endemicCap p 1 - y) = p.d 1 * y := by
  let K₀ := endemicCap p 0
  let K₁ := endemicCap p 1
  let x₀ := endemicMin p 0
  let y₀ := endemicMin p 1
  let gc1 : ℝ → ℝ := gcAux (p.d 0) (p.β 0 0 0) (p.β 0 1 0) K₀
  let yc1 : ℝ → ℝ := fun x ↦ x * gc1 x
  let gc2 : ℝ → ℝ := gcAux (p.d 1) (p.β 1 1 0) (p.β 1 0 0) K₁
  let Hc : ℝ → ℝ := fun x ↦ gc1 x * gc2 (yc1 x)
  obtain ⟨hx0_nn, hx0_lt, hx0_le, hx0_lt_d, hx0_eq⟩ := endemicMin_spec p 0
  obtain ⟨hy0_nn, hy0_lt, hy0_le, hy0_lt_d, hy0_eq⟩ := endemicMin_spec p 1
  have hK₀ := endemicCap_pos p 0; have hK₁ := endemicCap_pos p 1
  have hd0 := p.hd 0; have hd1 := p.hd 1
  have hyc_mono : StrictMonoOn yc1 (Set.Ico x₀ K₀) := fun a ha b hb hab ↦ by
    have hga := gcAux_nonneg hb01
      (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ha.1 K₀) (p.hβ 0 0 0)) hx0_le) ha.2
    have hlt := gcAux_strictMonoOn (a := p.β 0 0 0) hd0 hb01 ha.2 hb.2 hab
    calc a * gc1 a ≤ b * gc1 a := mul_le_mul_of_nonneg_right hab.le hga
      _ < b * gc1 b := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt (hx0_nn.trans ha.1) hab)
  let z : ℝ := (x₀ + K₀) / 2
  have hz_gt : x₀ < z := by dsimp [z]; linarith
  have hz_lt : z < K₀ := by dsimp [z]; linarith
  have hz_pos : 0 < z := lt_of_le_of_lt hx0_nn hz_gt
  let δ₁ := min ((K₀ - z) / 2) (z * p.d 0 / (2 * (z * p.β 0 0 0 + p.β 0 1 0 * K₁)))
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by have := p.hβ 0 0 0; positivity)
  let x₁ : ℝ := K₀ - δ₁
  have hx₁_gt : z < x₁ := by
    have := min_le_left ((K₀ - z) / 2) (z * p.d 0 / (2 * (z * p.β 0 0 0 + p.β 0 1 0 * K₁)))
    dsimp [x₁]; linarith
  have hx₁_lt : x₁ < K₀ := by dsimp [x₁]; linarith
  have hy₁_gt : K₁ < yc1 x₁ := by
    have hden_pos : 0 < 2 * (z * p.β 0 0 0 + p.β 0 1 0 * K₁) := by
      have := p.hβ 0 0 0; positivity
    have hmul : δ₁ * (2 * (z * p.β 0 0 0 + p.β 0 1 0 * K₁)) ≤ z * p.d 0 :=
      (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    have hdiv : (z * p.β 0 0 0 + p.β 0 1 0 * K₁) / z < p.d 0 / δ₁ := by
      rw [div_lt_div_iff₀ hz_pos hδ₁]; nlinarith
    have hsub : K₁ < z * gc1 x₁ := by
      simp only [gc1, gcAux, show K₀ - x₁ = δ₁ by dsimp [x₁]; ring]
      rw [← mul_div_assoc, lt_div_iff₀ hb01]; linarith [(div_lt_iff₀ hz_pos).mp hdiv]
    exact hsub.trans (mul_lt_mul_of_pos_right hx₁_gt
      (gcAux_pos hb01 (hx0_lt_d x₁ (hz_gt.trans hx₁_gt) hx₁_lt) hx₁_lt))
  have hyx₀ : yc1 x₀ = 0 := by
    by_cases hR1 : 1 < R0pv p 0 0
    · have h0 : gc1 x₀ = 0 := by
        simp only [gc1, gcAux]
        have hmul := hx0_eq hR1
        have hsub : 0 < K₀ - x₀ := sub_pos.mpr hx0_lt
        rw [(div_eq_iff hsub.ne').mpr hmul.symm, sub_self, zero_div]
      simp [yc1, h0]
    · have hx0z : x₀ = 0 := by simp only [x₀, endemicMin, hR1, ↓reduceIte]
      simp [yc1, hx0z]
  obtain ⟨b, hb_mem, hby⟩ := intermediate_value_Icc (hz_gt.trans hx₁_gt).le
    (continuousOn_id.mul (continuousOn_gcAux hx₁_lt))
    ⟨by change yc1 x₀ ≤ K₁; rw [hyx₀]; exact hK₁.le, hy₁_gt.le⟩
  change yc1 b = K₁ at hby
  have hb_gt : x₀ < b := lt_of_le_of_ne hb_mem.1 fun h ↦ by linarith [h ▸ hby, hyx₀]
  have hb_lt : b < K₀ := (lt_of_le_of_ne hb_mem.2 fun h ↦ by linarith [h ▸ hby]).trans hx₁_lt
  have ha_ex : ∃ a ∈ Set.Ico x₀ b, yc1 a = y₀ ∧ Hc a < 1 := by
    by_cases hR2 : 1 < R0pv p 1 0
    · obtain ⟨_, hy0_pos, _⟩ := single_species_endemic_pos p 1 hR2
      have hy0_pos' : 0 < y₀ := by
        simpa only [y₀, endemicMin, hR2, ↓reduceIte] using hy0_pos
      obtain ⟨a, ha_mem, hay⟩ := intermediate_value_Icc hb_gt.le
        (continuousOn_id.mul (continuousOn_gcAux hb_lt))
        ⟨by change yc1 x₀ ≤ y₀; rw [hyx₀]; exact hy0_pos'.le,
          by change y₀ ≤ yc1 b; rw [hby]; exact hy0_lt.le⟩
      change yc1 a = y₀ at hay
      have hg2z : gc2 y₀ = 0 := by
        simp only [gc2, gcAux]
        have hmul := hy0_eq hR2
        have hsub : 0 < K₁ - y₀ := sub_pos.mpr hy0_lt
        rw [(div_eq_iff hsub.ne').mpr hmul.symm, sub_self, zero_div]
      refine ⟨a, ⟨ha_mem.1, lt_of_le_of_ne ha_mem.2 fun h ↦ by linarith [h ▸ hay, hby, hy0_lt]⟩,
        hay, ?_⟩
      rw [show Hc a = gc1 a * gc2 (yc1 a) by rfl, hay, hg2z, mul_zero]; exact zero_lt_one
    · have hy0z : y₀ = 0 := by simp only [y₀, endemicMin, hR2, ↓reduceIte]
      refine ⟨x₀, ⟨le_rfl, hb_gt⟩, by rw [hyx₀, hy0z], ?_⟩
      by_cases hR1 : 1 < R0pv p 0 0
      · have hg1z : gc1 x₀ = 0 := by
          simp only [gc1, gcAux]
          have hmul := hx0_eq hR1
          have hsub : 0 < K₀ - x₀ := sub_pos.mpr hx0_lt
          rw [(div_eq_iff hsub.ne').mpr hmul.symm, sub_self, zero_div]
        simp only [Hc, hg1z, zero_mul]; exact zero_lt_one
      · have hx0z : x₀ = 0 := by simp only [x₀, endemicMin, hR1, ↓reduceIte]
        have hprod : (p.β 0 1 0 * K₀ / p.d 0) * (p.β 1 0 0 * K₁ / p.d 1) =
            BvMatrix p 0 0 1 * BvMatrix p 0 1 0 := by
          simp only [BvMatrix_apply, K₀, K₁, endemicCap, S0_apply]
          field_simp [hd0.ne', hd1.ne', (add_pos (p.hε 0 0) hd0).ne',
            (add_pos (p.hγ 0 0) hd0).ne', (add_pos (p.hε 1 0) hd1).ne',
            (add_pos (p.hγ 1 0) hd1).ne']
        have hBpos : 0 < BvMatrix p 0 0 1 * BvMatrix p 0 1 0 := by
          rw [← hprod]; positivity
        have hH0 : Hc 0 =
            (1 - R0pv p 0 0) * (1 - R0pv p 1 0) / (BvMatrix p 0 0 1 * BvMatrix p 0 1 0) := by
          rw [← hprod]
          simp only [Hc, yc1, zero_mul, gc1, gc2, gcAux, sub_zero, R0pv_eq_beta_mul_endemicCap_div]
          dsimp only [K₀, K₁]
          field_simp [hK₀.ne', hK₁.ne', hd0.ne', hd1.ne', hb01.ne', hb10.ne']
        rw [hx0z, hH0, div_lt_one hBpos]
        exact R0pv_lt_det_one_sub_BvMatrix p hR0 (not_lt.mp hR1) (not_lt.mp hR2)
  obtain ⟨a, ⟨ha_ge, ha_lt⟩, hay, haH⟩ := ha_ex
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hgm : 0 < gc1 m := gcAux_pos hb01 (hx0_lt_d m (ha_ge.trans_lt ham) (hmb.trans hb_lt))
    (hmb.trans hb_lt)
  have hym_lt : yc1 m < K₁ :=
    hby ▸ hyc_mono ⟨ha_ge.trans ham.le, hmb.trans hb_lt⟩ ⟨hb_gt.le, hb_lt⟩ hmb
  let δ₂ := min ((K₁ - yc1 m) / 2) (p.d 1 / (2 * (p.β 1 1 0 + p.β 1 0 0 / gc1 m)))
  have hδ₂ : 0 < δ₂ := lt_min (by linarith) (by have := p.hβ 1 1 0; positivity)
  let y_t : ℝ := K₁ - δ₂
  have hyt_gt : yc1 m < y_t := by
    have := min_le_left ((K₁ - yc1 m) / 2) (p.d 1 / (2 * (p.β 1 1 0 + p.β 1 0 0 / gc1 m)))
    dsimp [y_t]; linarith
  have hyt_lt : y_t < K₁ := by dsimp [y_t]; linarith
  have hg2_gt : 1 / gc1 m < gc2 y_t := by
    have hden2 : 0 < 2 * (p.β 1 1 0 + p.β 1 0 0 / gc1 m) := by
      have := p.hβ 1 1 0; positivity
    have hmul : δ₂ * (2 * (p.β 1 1 0 + p.β 1 0 0 / gc1 m)) ≤ p.d 1 :=
      (le_div_iff₀ hden2).mp (min_le_right _ _)
    simp only [gc2, gcAux, show K₁ - y_t = δ₂ by dsimp [y_t]; ring]
    rw [lt_div_iff₀ hb10, lt_sub_iff_add_lt, lt_div_iff₀ hδ₂]
    linarith [show (1 / gc1 m * p.β 1 0 0 + p.β 1 1 0) * δ₂ =
      (p.β 1 1 0 + p.β 1 0 0 / gc1 m) * δ₂ by ring]
  obtain ⟨x_hi, hxhi_mem, hxhi_y⟩ := intermediate_value_Icc hmb.le
    (continuousOn_id.mul (continuousOn_gcAux hb_lt))
    ⟨hyt_gt.le, by change y_t ≤ yc1 b; rw [hby]; exact hyt_lt.le⟩
  change yc1 x_hi = y_t at hxhi_y
  have hxhi_gt : m < x_hi := lt_of_le_of_ne hxhi_mem.1 fun h ↦ by linarith [h ▸ hxhi_y, hyt_gt]
  have hxhi_lt : x_hi < b := lt_of_le_of_ne hxhi_mem.2 fun h ↦ by linarith [h ▸ hxhi_y, hby, hyt_lt]
  have hxhi_H : 1 < Hc x_hi := by
    have hg_lt := gcAux_strictMonoOn (a := p.β 0 0 0) hd0 hb01
      (hmb.trans hb_lt) (hxhi_lt.trans hb_lt) hxhi_gt
    change 1 < gc1 x_hi * gc2 (yc1 x_hi); rw [hxhi_y]
    calc 1 = gc1 m * (1 / gc1 m) := (mul_one_div_cancel hgm.ne').symm
      _ < gc1 x_hi * (1 / gc1 m) := mul_lt_mul_of_pos_right hg_lt (one_div_pos.mpr hgm)
      _ < gc1 x_hi * gc2 y_t := mul_lt_mul_of_pos_left hg2_gt (hgm.trans hg_lt)
  have hH_cont : ContinuousOn Hc (Set.Icc a x_hi) := by
    refine (continuousOn_gcAux (hxhi_lt.trans hb_lt)).mul
      ((continuousOn_gcAux (u := 0) hyt_lt).comp
        (continuousOn_id.mul (continuousOn_gcAux (hxhi_lt.trans hb_lt))) fun x hx ↦ ⟨?_, ?_⟩)
    · exact hy0_nn.trans (by
        change y₀ ≤ yc1 x
        exact hay ▸ hyc_mono.monotoneOn ⟨ha_ge, ha_lt.trans hb_lt⟩
          ⟨ha_ge.trans hx.1, hx.2.trans_lt (hxhi_lt.trans hb_lt)⟩ hx.1)
    · exact hxhi_y ▸ hyc_mono.monotoneOn ⟨ha_ge.trans hx.1, hx.2.trans_lt (hxhi_lt.trans hb_lt)⟩
        ⟨ha_ge.trans (ham.trans hxhi_gt).le, hxhi_lt.trans hb_lt⟩ hx.2
  obtain ⟨x_s, hxs_mem, hxs_H⟩ := intermediate_value_Icc (ham.trans hxhi_gt).le hH_cont
    ⟨haH.le, hxhi_H.le⟩
  have hxs_gt : a < x_s := lt_of_le_of_ne hxs_mem.1 fun h ↦ by linarith [h ▸ hxs_H, haH]
  have hxs_hi : x_s < x_hi := lt_of_le_of_ne hxs_mem.2 fun h ↦ by linarith [h ▸ hxs_H, hxhi_H]
  have hxs_pos : 0 < x_s := lt_of_le_of_lt (hx0_nn.trans ha_ge) hxs_gt
  have hxs_Max : x_s < K₀ := hxs_hi.trans (hxhi_lt.trans hb_lt)
  let y_s : ℝ := yc1 x_s
  have hys_pos : 0 < y_s := lt_of_le_of_lt hy0_nn (by
    change y₀ < y_s
    exact hay ▸ hyc_mono ⟨ha_ge, ha_lt.trans hb_lt⟩ ⟨ha_ge.trans hxs_gt.le, hxs_Max⟩ hxs_gt)
  have hys_Max : y_s < K₁ := by
    have hlt := hyc_mono ⟨ha_ge.trans hxs_gt.le, hxs_Max⟩
      ⟨ha_ge.trans (ham.trans hxhi_gt).le, hxhi_lt.trans hb_lt⟩ hxs_hi
    dsimp [y_s]; rw [hxhi_y] at hlt; exact hlt.trans hyt_lt
  refine ⟨x_s, y_s, hxs_pos, hys_pos, ?_, ?_⟩
  · have hdx := (sub_pos.mpr hxs_Max).ne'
    have hys : y_s = x_s * ((p.d 0 / (K₀ - x_s) - p.β 0 0 0) / p.β 0 1 0) := rfl
    rw [hys]; field_simp [hdx, hb01.ne']; ring
  · change gc1 x_s * gc2 y_s = 1 at hxs_H
    have hx_eq : x_s = y_s * gc2 y_s := by
      dsimp [y_s, yc1]; rw [mul_assoc, hxs_H, mul_one]
    have hdy := (sub_pos.mpr hys_Max).ne'
    dsimp [gc2, gcAux] at hx_eq
    rw [hx_eq]; field_simp [hdy, hb10.ne']; ring

/-- General existence of a pathogen-1-endemic / pathogen-2-free equilibrium in `omegaSet p`
whenever `1 < R0v p 0`, for all nonnegative transmission matrices `0 ≤ p.β` (including pure
cross-species, unidirectional, or decoupled models). -/
theorem exists_pathogen1_endemic_equilibrium (p : ModelParams (Fin 2) (Fin 2))
    (hR0₁ : 1 < R0v p 0) :
    ∃ e ∈ omegaSet p, slirVecField p e = 0 ∧
      (∀ q : Fin 2, 0 < e (CompIdx.S q) ∧ e (CompIdx.L q 1) = 0 ∧ e (CompIdx.I q 1) = 0) ∧
      (∃ q : Fin 2, 0 < e (CompIdx.L q 0) ∧ 0 < e (CompIdx.I q 0) ∧ 0 < e (CompIdx.R q)) := by
  by_cases h01 : p.β 0 1 0 = 0
  · rcases R0pv_max_of_offdiag_zero p (Or.inl h01) hR0₁ with hR00 | hR10
    · obtain ⟨_, hx_pos, hx_eq⟩ := single_species_endemic_pos p 0 hR00
      let x := endemicCap p 0 - p.d 0 / p.β 0 0 0
      obtain ⟨y, hy_nn, hy_eq⟩ := exists_forced_eq (p.hd 1) (endemicCap_pos p 1) (p.hβ 1 1 0)
        (mul_nonneg (p.hβ 1 0 0) hx_pos.le)
      exact ⟨pathogen1State p x y, pathogen1State_eq_zero_and_mem_omegaSet p hx_pos.le hy_nn
        (Or.inl hx_pos) (by simp only [h01, zero_mul, add_zero]; exact hx_eq)
        (by simpa [add_comm] using hy_eq)⟩
    · obtain ⟨_, hy_pos, hy_eq⟩ := single_species_endemic_pos p 1 hR10
      let y := endemicCap p 1 - p.d 1 / p.β 1 1 0
      exact ⟨pathogen1State p 0 y, pathogen1State_eq_zero_and_mem_omegaSet p le_rfl hy_pos.le
        (Or.inr hy_pos) (by simp [h01]) (by simpa [y] using hy_eq)⟩
  · by_cases h10 : p.β 1 0 0 = 0
    · rcases R0pv_max_of_offdiag_zero p (Or.inr h10) hR0₁ with hR00 | hR10
      · obtain ⟨_, hx_pos, hx_eq⟩ := single_species_endemic_pos p 0 hR00
        let x := endemicCap p 0 - p.d 0 / p.β 0 0 0
        exact ⟨pathogen1State p x 0, pathogen1State_eq_zero_and_mem_omegaSet p hx_pos.le le_rfl
          (Or.inl hx_pos) (by simpa [x] using hx_eq) (by simp [h10])⟩
      · obtain ⟨_, hy_pos, hy_eq⟩ := single_species_endemic_pos p 1 hR10
        let y := endemicCap p 1 - p.d 1 / p.β 1 1 0
        obtain ⟨x, hx_nn, hx_eq⟩ := exists_forced_eq (p.hd 0) (endemicCap_pos p 0) (p.hβ 0 0 0)
          (mul_nonneg (p.hβ 0 1 0) hy_pos.le)
        exact ⟨pathogen1State p x y, pathogen1State_eq_zero_and_mem_omegaSet p hx_nn hy_pos.le
          (Or.inr hy_pos) (by simpa [add_comm] using hx_eq)
          (by simp only [h10, zero_mul, zero_add]; exact hy_eq)⟩
    · have hb01 := lt_of_le_of_ne (p.hβ 0 1 0) (Ne.symm h01)
      have hb10 := lt_of_le_of_ne (p.hβ 1 0 0) (Ne.symm h10)
      obtain ⟨x, y, hx_pos, hy_pos, h0, h1⟩ := coupled_pathogen1_endemic p hb01 hb10 hR0₁
      exact ⟨pathogen1State p x y, pathogen1State_eq_zero_and_mem_omegaSet p hx_pos.le hy_pos.le
        (Or.inl hx_pos) h0 h1⟩

end

end Papers.arxiv_2405_20264
