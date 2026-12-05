/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo M. Colombo, Luca Giuzzi, Francesca
   Marcellini, "Nash Equilibria in Traffic Networks with Multiple Populations and
   Origins-Destinations", arXiv:2411.12416, https://arxiv.org/abs/2411.12416, DOI:
   https://doi.org/10.1007/s10957-025-02706-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12416.Defs

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Existence of Nash Equilibria via Brouwer's Fixed-Point Theorem

Formalizes the fixed-point map and existence theorem for two-population traffic Nash equilibria of
Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
Sections 2 and 4):

1. Order-preserving compactification map `\bar\phi : [0, +\infty] \to [0, 1]` sending `\xi` to
   `\xi / (1 + \xi)` and `\top` to `1` (`barPhi`).
2. Simplex projection operator `projStep` and step-size bound
   `\lambda = \frac{1}{2} \min\{1 / \widehat n, 1 / \widecheck n\}` (`TrafficNetwork.nashLambda`)
   ensuring positive normalization denominators on `simplex nHat ×ˢ simplex nCheck`.
3. Fixed-point operator `TrafficNetwork.nashFixedPointMap`, bidirectional equivalence between its
   fixed points and Nash equilibria (`TrafficNetwork.isFixedPt_nashFixedPointMap_iff`), and general
   existence under continuous `[0, +\infty]`-valued road travel times via Brouwer's fixed-point
   theorem (`TrafficNetwork.exists_isNashEquilibrium`).

## Main declarations

- `Papers.arxiv_2411_12416.barPhi`, `Papers.arxiv_2411_12416.projStep`,
  `Papers.arxiv_2411_12416.TrafficNetwork.nashLambda`.
- `Papers.arxiv_2411_12416.TrafficNetwork.nashFixedPointMap`.
- `Papers.arxiv_2411_12416.TrafficNetwork.isFixedPt_nashFixedPointMap_iff`.
- `Papers.arxiv_2411_12416.TrafficNetwork.exists_isNashEquilibrium`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\label{thm:existence}`, `\eqref{eq:40new}`, `\eqref{eq:15}`, `\eqref{eq:2}` (lines 710–719,
  2271–2627): `barPhi`, `exists_not_mem_Icc_barPhi_printed`, `projStep`,
  `TrafficNetwork.nashLambda`, `TrafficNetwork.nashFixedPointMap`,
  `TrafficNetwork.isFixedPt_nashFixedPointMap_iff`, `TrafficNetwork.exists_isNashEquilibrium`.

## Formalization Notes

In the proof of `\ref{thm:existence}`, equation `\eqref{eq:40new}` (line 2287 of
`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`) prints `\xi / (1 - \xi)` for finite
`\xi \in \mathbb{R}_+`, which leaves `[0, 1]` for `\xi > 1` (`exists_not_mem_Icc_barPhi_printed`);
`barPhi` uses `\xi / (1 + \xi)`, preserving the `[0, 1]` codomain, continuity, and strict
monotonicity used in Claims 1–3 of the proof.
-/

public section

open Filter Finset Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2411_12416

section Existence

/-- Order-preserving compactification `\bar\phi : ℝ≥0∞ → ℝ` mapping finite `\xi` to
`\xi / (1 + \xi)` and `⊤` to `1`. -/
noncomputable def barPhi (ξ : ℝ≥0∞) : ℝ :=
  if ξ = ⊤ then 1 else ξ.toReal / (1 + ξ.toReal)

/-- Definitional unfolding of `barPhi`. -/
theorem barPhi_def (ξ : ℝ≥0∞) :
    barPhi ξ = if ξ = ⊤ then 1 else ξ.toReal / (1 + ξ.toReal) := by rfl

/-- Evaluation of `barPhi` at `⊤`. -/
@[simp, grind =]
theorem barPhi_top : barPhi ⊤ = 1 := by rfl

/-- Witness that the printed expression `ξ / (1 - ξ)` in `\eqref{eq:40new}` does not map `[0, +∞)`
into `[0, 1]` (at `ξ = 2`, `2 / (1 - 2) = -2 ∉ [0, 1]`), motivating `ξ / (1 + ξ)` in `barPhi`. -/
theorem exists_not_mem_Icc_barPhi_printed :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ / (1 - ξ) ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨2, by norm_num, ?_⟩
  simp only [Set.mem_Icc]
  norm_num

private lemma barPhi_mem_Icc (ξ : ℝ≥0∞) : barPhi ξ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hξ : ξ = ⊤
  · simp [barPhi, hξ]
  · have h0 : 0 ≤ ξ.toReal := ENNReal.toReal_nonneg
    simp only [barPhi, hξ, ↓reduceIte]
    exact ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma strictMono_barPhi : StrictMono barPhi := by
  intro a b hab
  by_cases hb : b = ⊤
  · subst hb
    have ha : a ≠ ⊤ := hab.ne_top
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    simp only [barPhi, ha, ↓reduceIte]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · have ha : a ≠ ⊤ := (hab.trans_le le_top).ne_top
    have hlt : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha hb).mpr hab
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    simp only [barPhi, ha, hb, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith

private lemma continuous_barPhi : Continuous barPhi := by
  refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
  by_cases hξ : ξ = ⊤
  · subst hξ
    change Tendsto barPhi (𝓝 (⊤ : ℝ≥0∞)) (𝓝 (barPhi ⊤))
    rw [barPhi_top, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    let K : ℝ≥0 := n
    filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top (r := K))] with ζ hζ
    by_cases hζ_top : ζ = ⊤
    · simp [barPhi, hζ_top, hε]
    · have hK_lt : (K : ℝ) < ζ.toReal := by
        have hlt := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hζ_top).mpr hζ
        simpa using hlt
      have hζ0 : 0 ≤ ζ.toReal := ENNReal.toReal_nonneg
      have hpos : 0 < 1 + ζ.toReal := by linarith
      simp only [barPhi, hζ_top, ↓reduceIte, Real.dist_eq]
      have heq_sub : ζ.toReal / (1 + ζ.toReal) - 1 = -(1 / (1 + ζ.toReal)) := by
        field_simp; ring
      rw [heq_sub, abs_neg, abs_of_pos (one_div_pos.mpr hpos), div_lt_iff₀ hpos]
      have hn' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      nlinarith
  · have hc : ContinuousAt (fun ζ : ℝ≥0∞ ↦ ζ.toReal / (1 + ζ.toReal)) ξ := by
      have ht := ENNReal.continuousAt_toReal hξ
      exact ht.div (continuousAt_const.add ht) (by linarith [ENNReal.toReal_nonneg (a := ξ)])
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [ENNReal.isOpen_ne_top.mem_nhds hξ] with ζ hζ
    simp [barPhi, hζ]

/-- Positive-part simplex normalization step
`\mathcal{N}(w - \lambda (u - (w^\intercal u) \mathbf{1}))` associated to strategy weights
`w : Fin m → ℝ`, compactified costs `u : Fin m → ℝ`, and step size `lam : ℝ`. -/
noncomputable def projStep {m : ℕ} (lam : ℝ) (w u : Fin m → ℝ) : Fin m → ℝ :=
  let avg := ∑ k : Fin m, w k * u k
  let raw : Fin m → ℝ := fun k ↦ max 0 (w k - lam * (u k - avg))
  fun i ↦ raw i / ∑ k : Fin m, raw k

/-- Definitional unfolding of `projStep`. -/
theorem projStep_def {m : ℕ} (lam : ℝ) (w u : Fin m → ℝ) :
    projStep lam w u =
      fun i ↦ max 0 (w i - lam * (u i - ∑ k : Fin m, w k * u k)) /
        ∑ k : Fin m, max 0 (w k - lam * (u k - ∑ j : Fin m, w j * u j)) := by rfl

/-- Coordinatewise evaluation of `projStep`. -/
@[simp, grind =]
theorem projStep_apply {m : ℕ} (lam : ℝ) (w u : Fin m → ℝ) (i : Fin m) :
    projStep lam w u i =
      max 0 (w i - lam * (u i - ∑ k : Fin m, w k * u k)) /
        ∑ k : Fin m, max 0 (w k - lam * (u k - ∑ j : Fin m, w j * u j)) := by rfl

private lemma exists_ge_inv_of_mem_simplex {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ}
    (hw : w ∈ simplex m) : ∃ k₀ : Fin m, 1 / (m : ℝ) ≤ w k₀ := by
  by_contra hlt
  push Not at hlt
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ k : Fin m, w k < ∑ _k : Fin m, (1 / (m : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hlt k
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrhs : (∑ _k : Fin m, (1 / (m : ℝ))) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hm_ne]
  linarith [sum_eq_one_of_mem_simplex hw]

private lemma projStep_denom_ge {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam₀ : 0 < lam)
    (hlam₁ : lam ≤ 1 / (2 * (m : ℝ))) {w u : Fin m → ℝ} (hw : w ∈ simplex m)
    (hu : ∀ k : Fin m, u k ∈ Set.Icc (0 : ℝ) 1) :
    1 / (2 * (m : ℝ)) ≤
      ∑ k : Fin m, max (0 : ℝ) (w k - lam * (u k - ∑ j : Fin m, w j * u j)) := by
  obtain ⟨k₀, hk₀⟩ := exists_ge_inv_of_mem_simplex hm hw
  have havg_nn : 0 ≤ ∑ j : Fin m, w j * u j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_simplex hw j) (hu j).1
  have hdiff_le : u k₀ - ∑ j : Fin m, w j * u j ≤ 1 := by linarith [(hu k₀).2]
  have hmul_le : lam * (u k₀ - ∑ j : Fin m, w j * u j) ≤ 1 / (2 * (m : ℝ)) :=
    (mul_le_of_le_one_right hlam₀.le hdiff_le).trans hlam₁
  have hhalf : 1 / (2 * (m : ℝ)) ≤ w k₀ - lam * (u k₀ - ∑ j : Fin m, w j * u j) := by
    have : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
    linarith
  exact (hhalf.trans (le_max_right (0 : ℝ) _)).trans
    (Finset.single_le_sum
      (f := fun k ↦ max (0 : ℝ) (w k - lam * (u k - ∑ j, w j * u j)))
      (fun k _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ k₀))

private lemma projStep_mem_simplex {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam₀ : 0 < lam)
    (hlam₁ : lam ≤ 1 / (2 * (m : ℝ))) {w u : Fin m → ℝ} (hw : w ∈ simplex m)
    (hu : ∀ k : Fin m, u k ∈ Set.Icc (0 : ℝ) 1) :
    projStep lam w u ∈ simplex m := by
  have hm_pos : 0 < 1 / (2 * (m : ℝ)) := by positivity
  have hden : 0 < ∑ k : Fin m, max (0 : ℝ) (w k - lam * (u k - ∑ j : Fin m, w j * u j)) :=
    hm_pos.trans_le (projStep_denom_ge hm hlam₀ hlam₁ hw hu)
  refine mem_simplex_iff.mpr ⟨fun i ↦ div_nonneg (le_max_left 0 _) hden.le, ?_⟩
  change (∑ i : Fin m, max (0 : ℝ) (w i - lam * (u i - ∑ j, w j * u j)) /
    ∑ k : Fin m, max (0 : ℝ) (w k - lam * (u k - ∑ j, w j * u j))) = 1
  rw [← Finset.sum_div, div_self hden.ne']

private lemma projStep_eq_self_iff {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam₀ : 0 < lam)
    (hlam₁ : lam ≤ 1 / (2 * (m : ℝ))) {w u : Fin m → ℝ} (hw : w ∈ simplex m)
    (hu : ∀ k : Fin m, u k ∈ Set.Icc (0 : ℝ) 1) :
    projStep lam w u = w ↔
      (∀ i : Fin m, (∑ k : Fin m, w k * u k) ≤ u i) ∧
        (∀ i : Fin m, w i ≠ 0 → u i = ∑ k : Fin m, w k * u k) := by
  set avg : ℝ := ∑ k : Fin m, w k * u k
  let raw : Fin m → ℝ := fun k ↦ max 0 (w k - lam * (u k - avg))
  set S : ℝ := ∑ k : Fin m, raw k
  have hm_pos : 0 < 1 / (2 * (m : ℝ)) := by positivity
  have hS_pos : 0 < S := hm_pos.trans_le (projStep_denom_ge hm hlam₀ hlam₁ hw hu)
  constructor
  · intro hfix
    have hraw_eq : ∀ i : Fin m, raw i = w i * S := fun i ↦
      (div_eq_iff hS_pos.ne').mp (congr_fun hfix i)
    have hzero_le : ∀ i : Fin m, w i = 0 → avg ≤ u i := fun i hwi ↦ by
      have hr0 : raw i = 0 := by simp [hraw_eq i, hwi]
      have hle : w i - lam * (u i - avg) ≤ 0 := by
        linarith [le_max_right (0 : ℝ) (w i - lam * (u i - avg)),
          show max (0 : ℝ) (w i - lam * (u i - avg)) = 0 from hr0]
      rw [hwi, zero_sub, neg_nonpos] at hle
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hle hlam₀)
    have hnz_eq : ∀ i : Fin m, w i ≠ 0 → lam * (u i - avg) = (1 - S) * w i := fun i hwi ↦ by
      have hwi_pos : 0 < w i := lt_of_le_of_ne (nonneg_of_mem_simplex hw i) (Ne.symm hwi)
      have hraw_pos : 0 < raw i := by rw [hraw_eq i]; positivity
      have harg_pos : 0 < w i - lam * (u i - avg) := by
        by_contra hnp
        dsimp only [raw] at hraw_pos
        exact hraw_pos.ne' (max_eq_left (not_lt.mp hnp))
      have hval : w i - lam * (u i - avg) = w i * S := by
        linarith [max_eq_right harg_pos.le, show max 0 (w i - lam * (u i - avg)) = w i * S from
          hraw_eq i]
      linarith
    have hprod : ∀ i : Fin m, w i * (lam * (u i - avg)) = (1 - S) * w i ^ 2 := fun i ↦ by
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [hnz_eq i hwi]; ring
    have hcentered : ∑ i : Fin m, w i * (u i - avg) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_eq_one_of_mem_simplex hw,
        one_mul]
      exact sub_self avg
    have hS_one : S = 1 := by
      have hsum_sq : (1 - S) * ∑ i : Fin m, w i ^ 2 = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin m, (1 - S) * w i ^ 2
            = ∑ i : Fin m, w i * (lam * (u i - avg)) :=
              Finset.sum_congr rfl fun i _ ↦ (hprod i).symm
          _ = lam * ∑ i : Fin m, w i * (u i - avg) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := by rw [hcentered, mul_zero]
      obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_simplex hw
      have hsq_pos : 0 < ∑ i : Fin m, w i ^ 2 :=
        (sq_pos_of_pos hi₀).trans_le
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀))
      linarith [(mul_eq_zero.mp hsum_sq).resolve_right hsq_pos.ne']
    have heq_pos : ∀ i : Fin m, w i ≠ 0 → u i = avg := fun i hwi ↦ by
      have h := hnz_eq i hwi
      rw [hS_one, sub_self, zero_mul] at h
      linarith [(mul_eq_zero.mp h).resolve_left hlam₀.ne']
    refine ⟨fun i ↦ ?_, heq_pos⟩
    by_cases hwi : w i = 0
    · exact hzero_le i hwi
    · exact (heq_pos i hwi).ge
  · rintro ⟨hle, heq⟩
    have hraw_w : ∀ i : Fin m, raw i = w i := fun i ↦ by
      by_cases hwi : w i = 0
      · have hnp : w i - lam * (u i - avg) ≤ 0 := by
          rw [hwi, zero_sub, neg_nonpos]
          exact mul_nonneg hlam₀.le (sub_nonneg.mpr (hle i))
        simpa [raw, hwi] using max_eq_left hnp
      · have h0 : w i - lam * (u i - avg) = w i := by rw [heq i hwi, sub_self, mul_zero, sub_zero]
        simpa [raw, h0] using max_eq_right (nonneg_of_mem_simplex hw i)
    have hS_eq : S = 1 := by
      dsimp only [S]
      simp_rw [hraw_w]
      exact sum_eq_one_of_mem_simplex hw
    ext i
    change raw i / S = w i
    rw [hraw_w i, hS_eq, div_one]

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun _ _ ↦ Finset.sum_insert hi

private lemma continuousOn_max_zero {α : Type*} [TopologicalSpace α] {f : α → ℝ} {t : Set α}
    (hf : ContinuousOn f t) : ContinuousOn (fun x ↦ max (0 : ℝ) (f x)) t := by
  have heq : (fun x ↦ max (0 : ℝ) (f x)) = fun x ↦ (f x + ‖f x‖) * (1 / 2 : ℝ) := by
    ext x; rw [Real.norm_eq_abs]
    rcases le_or_gt 0 (f x) with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx.le, abs_of_neg hx]; ring
  rw [heq]
  exact (hf.add hf.norm).mul continuousOn_const

private lemma continuousOn_projStep {α : Type*} [TopologicalSpace α] {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / (2 * (m : ℝ))) {t : Set α}
    {w u : α → Fin m → ℝ} (hw_cont : ContinuousOn w t) (hu_cont : ContinuousOn u t)
    (hw_mem : ∀ x ∈ t, w x ∈ simplex m)
    (hu_mem : ∀ x ∈ t, ∀ k : Fin m, u x k ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun x ↦ projStep lam (w x) (u x)) t := by
  have havg : ContinuousOn (fun x ↦ ∑ k : Fin m, w x k * u x k) t :=
    continuousOn_sum _ fun k _ ↦
      ((continuous_apply k).comp_continuousOn hw_cont).mul
        ((continuous_apply k).comp_continuousOn hu_cont)
  have hraw : ∀ k : Fin m, ContinuousOn
      (fun x ↦ max (0 : ℝ) (w x k - lam * (u x k - ∑ j : Fin m, w x j * u x j))) t := fun k ↦
    continuousOn_max_zero
      (((continuous_apply k).comp_continuousOn hw_cont).sub
        (continuousOn_const.mul (((continuous_apply k).comp_continuousOn hu_cont).sub havg)))
  refine continuousOn_pi.mpr fun i ↦ ContinuousOn.div (hraw i)
    (continuousOn_sum _ fun k _ ↦ hraw k) fun x hx ↦ ?_
  have hm_pos : 0 < 1 / (2 * (m : ℝ)) := by
    have := Nat.cast_pos (α := ℝ).mpr hm; positivity
  exact (hm_pos.trans_le (projStep_denom_ge hm hlam₀ hlam₁ (hw_mem x hx) (hu_mem x hx))).ne'

namespace TrafficNetwork

/-- Step-size parameter `\lambda = \frac{1}{2} \min\{1 / \widehat n, 1 / \widecheck n\}` used in
`TrafficNetwork.nashFixedPointMap`. -/
noncomputable def nashLambda {J N nHat nCheck : ℕ}
    (_net : TrafficNetwork J N nHat nCheck) : ℝ :=
  (1 / 2) * min (1 / (nHat : ℝ)) (1 / (nCheck : ℝ))

/-- Definitional unfolding of `TrafficNetwork.nashLambda`. -/
theorem nashLambda_def {J N nHat nCheck : ℕ} (net : TrafficNetwork J N nHat nCheck) :
    net.nashLambda = (1 / 2) * min (1 / (nHat : ℝ)) (1 / (nCheck : ℝ)) := by rfl

private lemma nashLambda_bounds {J N nHat nCheck : ℕ} (net : TrafficNetwork J N nHat nCheck) :
    0 < net.nashLambda ∧
      net.nashLambda ≤ 1 / (2 * (nHat : ℝ)) ∧
      net.nashLambda ≤ 1 / (2 * (nCheck : ℝ)) := by
  have h1 : 0 < (nHat : ℝ) := Nat.cast_pos.mpr net.nHat_pos
  have h2 : 0 < (nCheck : ℝ) := Nat.cast_pos.mpr net.nCheck_pos
  refine ⟨mul_pos (by norm_num) (lt_min (by positivity) (by positivity)), ?_, ?_⟩
  · calc (1 / 2) * min (1 / (nHat : ℝ)) (1 / (nCheck : ℝ))
        ≤ (1 / 2) * (1 / (nHat : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = 1 / (2 * (nHat : ℝ)) := by ring
  · calc (1 / 2) * min (1 / (nHat : ℝ)) (1 / (nCheck : ℝ))
        ≤ (1 / 2) * (1 / (nCheck : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = 1 / (2 * (nCheck : ℝ)) := by ring

/-- Continuous self-map `\mathcal{F} : S^{\widehat n} \times S^{\widecheck n} \to
S^{\widehat n} \times S^{\widecheck n}` constructed by applying the simplex projection step with
`\bar\phi(\xi) = \xi / (1 + \xi)` (`1` at `\top`) and step size
`\lambda = \frac{1}{2} \min\{1 / \widehat n, 1 / \widecheck n\}` to both populations' route travel
times. -/
noncomputable def nashFixedPointMap {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : (Fin nHat → ℝ) × (Fin nCheck → ℝ) :=
  (projStep net.nashLambda θ.1 (fun i ↦ barPhi (net.hatTravelTime costs θ i)),
   projStep net.nashLambda θ.2 (fun j ↦ barPhi (net.checkTravelTime costs θ j)))

/-- Definitional unfolding of `TrafficNetwork.nashFixedPointMap`. -/
theorem nashFixedPointMap_def {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.nashFixedPointMap costs θ =
      (projStep net.nashLambda θ.1 (fun i ↦ barPhi (net.hatTravelTime costs θ i)),
       projStep net.nashLambda θ.2 (fun j ↦ barPhi (net.checkTravelTime costs θ j))) := by rfl

/-- On `simplex nHat ×ˢ simplex nCheck`, fixed points of `nashFixedPointMap` coincide with Nash
equilibria. -/
theorem isFixedPt_nashFixedPointMap_iff {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) :
    Function.IsFixedPt (net.nashFixedPointMap costs) θ ↔ net.IsNashEquilibrium costs θ := by
  obtain ⟨hlam₀, hlamHat, hlamCheck⟩ := net.nashLambda_bounds
  let uHat : Fin nHat → ℝ := fun i ↦ barPhi (net.hatTravelTime costs θ i)
  let uCheck : Fin nCheck → ℝ := fun j ↦ barPhi (net.checkTravelTime costs θ j)
  have huHat : ∀ i, uHat i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ barPhi_mem_Icc _
  have huCheck : ∀ j, uCheck j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ barPhi_mem_Icc _
  rw [Function.IsFixedPt, nashFixedPointMap_def, Prod.ext_iff,
    projStep_eq_self_iff net.nHat_pos hlam₀ hlamHat hθ.1 huHat,
    projStep_eq_self_iff net.nCheck_pos hlam₀ hlamCheck hθ.2 huCheck]
  constructor
  · rintro ⟨⟨hHat_le, hHat_eq⟩, ⟨hCheck_le, hCheck_eq⟩⟩
    have heq : net.IsEquilibriumState costs θ := by
      refine (net.isEquilibriumState_iff costs θ).mpr ⟨hθ, ?_, ?_⟩
      · intro i j hi hj
        exact strictMono_barPhi.injective ((hHat_eq i hi).trans (hHat_eq j hj).symm)
      · intro i j hi hj
        exact strictMono_barPhi.injective ((hCheck_eq i hi).trans (hCheck_eq j hj).symm)
    refine (net.isNashEquilibrium_iff_forall_le costs θ).mpr ⟨hθ, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_simplex hθ.1
      rw [← heq.hatTravelTime_eq_hatMeanTravelTime hi₀.ne']
      exact strictMono_barPhi.le_iff_le.mp ((hHat_eq i₀ hi₀.ne').trans_le (hHat_le i))
    · obtain ⟨k₀, hk₀⟩ := exists_pos_of_mem_simplex hθ.2
      rw [← heq.checkTravelTime_eq_checkMeanTravelTime hk₀.ne']
      exact strictMono_barPhi.le_iff_le.mp ((hCheck_eq k₀ hk₀.ne').trans_le (hCheck_le j))
  · intro hN
    have hHat_const : ∀ k : Fin nHat, θ.1 k ≠ 0 → uHat k = barPhi (net.hatMeanTravelTime costs θ) :=
      fun k hk ↦ congrArg barPhi (hN.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime hk)
    have hCheck_const : ∀ k : Fin nCheck, θ.2 k ≠ 0 →
        uCheck k = barPhi (net.checkMeanTravelTime costs θ) :=
      fun k hk ↦ congrArg barPhi (hN.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime hk)
    have hHat_avg : ∑ k : Fin nHat, θ.1 k * uHat k = barPhi (net.hatMeanTravelTime costs θ) := by
      calc ∑ k : Fin nHat, θ.1 k * uHat k
          = ∑ k : Fin nHat, θ.1 k * barPhi (net.hatMeanTravelTime costs θ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              by_cases hk : θ.1 k = 0 <;> simp [hk, hHat_const]
        _ = (∑ k : Fin nHat, θ.1 k) * barPhi (net.hatMeanTravelTime costs θ) :=
            (Finset.sum_mul _ _ _).symm
        _ = barPhi (net.hatMeanTravelTime costs θ) := by
            rw [sum_eq_one_of_mem_simplex hθ.1, one_mul]
    have hCheck_avg :
        ∑ k : Fin nCheck, θ.2 k * uCheck k = barPhi (net.checkMeanTravelTime costs θ) := by
      calc ∑ k : Fin nCheck, θ.2 k * uCheck k
          = ∑ k : Fin nCheck, θ.2 k * barPhi (net.checkMeanTravelTime costs θ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              by_cases hk : θ.2 k = 0 <;> simp [hk, hCheck_const]
        _ = (∑ k : Fin nCheck, θ.2 k) * barPhi (net.checkMeanTravelTime costs θ) :=
            (Finset.sum_mul _ _ _).symm
        _ = barPhi (net.checkMeanTravelTime costs θ) := by
            rw [sum_eq_one_of_mem_simplex hθ.2, one_mul]
    refine ⟨⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rw [hHat_avg]; exact strictMono_barPhi.monotone (hN.hatMeanTravelTime_le i)
    · rw [hHat_avg]; exact hHat_const i hi
    · rw [hCheck_avg]; exact strictMono_barPhi.monotone (hN.checkMeanTravelTime_le j)
    · rw [hCheck_avg]; exact hCheck_const j hj

/-- Under continuous road travel times on `[0, 1]²`, every two-population traffic network admits at
least one Nash equilibrium in `simplex nHat ×ˢ simplex nCheck`. -/
theorem exists_isNashEquilibrium {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcont : IsContinuousRoadCostPair costs) :
    ∃ θ ∈ simplex nHat ×ˢ simplex nCheck, net.IsNashEquilibrium costs θ := by
  let C : Set ((Fin nHat → ℝ) × (Fin nCheck → ℝ)) := simplex nHat ×ˢ simplex nCheck
  obtain ⟨hlam₀, hlamHat, hlamCheck⟩ := net.nashLambda_bounds
  let uHat : (Fin nHat → ℝ) × (Fin nCheck → ℝ) → Fin nHat → ℝ :=
    fun θ i ↦ barPhi (net.hatTravelTime costs θ i)
  let uCheck : (Fin nHat → ℝ) × (Fin nCheck → ℝ) → Fin nCheck → ℝ :=
    fun θ j ↦ barPhi (net.checkTravelTime costs θ j)
  have hF_maps : Set.MapsTo (net.nashFixedPointMap costs) C C := fun θ hθ ↦
    ⟨projStep_mem_simplex net.nHat_pos hlam₀ hlamHat hθ.1 (fun _ ↦ barPhi_mem_Icc _),
     projStep_mem_simplex net.nCheck_pos hlam₀ hlamCheck hθ.2 (fun _ ↦ barPhi_mem_Icc _)⟩
  have huHat_cont : ContinuousOn uHat C :=
    continuousOn_pi.mpr fun i ↦
      continuous_barPhi.comp_continuousOn (net.continuousOn_hatTravelTime costs hcont i)
  have huCheck_cont : ContinuousOn uCheck C :=
    continuousOn_pi.mpr fun j ↦
      continuous_barPhi.comp_continuousOn (net.continuousOn_checkTravelTime costs hcont j)
  have hHat_cont : ContinuousOn (fun θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ) ↦
      projStep net.nashLambda θ.1 (uHat θ)) C :=
    continuousOn_projStep net.nHat_pos hlam₀ hlamHat continuous_fst.continuousOn huHat_cont
      (fun _ hθ ↦ hθ.1) (fun _ _ _ ↦ barPhi_mem_Icc _)
  have hCheck_cont : ContinuousOn (fun θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ) ↦
      projStep net.nashLambda θ.2 (uCheck θ)) C :=
    continuousOn_projStep net.nCheck_pos hlam₀ hlamCheck continuous_snd.continuousOn huCheck_cont
      (fun _ hθ ↦ hθ.2) (fun _ _ _ ↦ barPhi_mem_Icc _)
  have hF_cont : ContinuousOn (net.nashFixedPointMap costs) C := hHat_cont.prodMk hCheck_cont
  obtain ⟨⟨θ, hθ⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    ((isCompact_simplex nHat).prod (isCompact_simplex nCheck))
    ((convex_simplex nHat).prod (convex_simplex nCheck))
    (net.hatSimplex_nonempty.prod net.checkSimplex_nonempty)
    ⟨hF_maps.restrict (net.nashFixedPointMap costs) C C, hF_cont.mapsToRestrict hF_maps⟩
  exact ⟨θ, hθ, (net.isFixedPt_nashFixedPointMap_iff costs hθ).mp (congrArg Subtype.val hfix)⟩

end TrafficNetwork

end Existence

end Papers.arxiv_2411_12416
