module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoshana Abramovich, "On Jensen Functional,
   Convexity and Uniform Convexity", arXiv:2405.15681, https://arxiv.org/abs/2405.15681v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2405_15681.JensenFunctional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Increasing-Rearrangement Jensen Bounds and Remark 1 Characterization

This file formalizes Theorem 2 (, eq. `(1.2)`) and Remark 1 of
Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity*
(`arXiv:2405.15681v1`):
- `rearrangementPerm`, `sortedPoints`, `rearrangedWeights`: the increasing rearrangement
  `x_↑ = x ∘ π` of `x : Fin n → ℝ` via `Tuple.sort x` and simultaneously permuted weights
  `p̄ = p ∘ π`, `q̄ = q ∘ π`.
- `prefixWeightRatio`, `suffixWeightRatio`, `rearrangedMinRatio` (`m*`), and
  `rearrangedMaxRatio` (`M*`).
- `jensenFunctional_ge_rearrangedMinRatio_mul`, `jensenFunctional_le_rearrangedMaxRatio_mul`,
  and `jensenFunctional_bounds_of_rearrangement` (Theorem 2, eq. `(1.2)`).
- `ratioMin_le_rearrangedMinRatio`, `rearrangedMaxRatio_le_ratioMax`,
  `ratioMin_lt_rearrangedMinRatio_iff`, `rearrangedMaxRatio_lt_ratioMax_iff`, and
  `remark1_counterexample` (sharp necessary and sufficient characterization and
  counterexample for Remark 1).
-/

/-
Source paper attribution (adapted work):
- Title: On Jensen Functional, Convexity and Uniform Convexity
- Author: Shoshana Abramovich
- Source: https://arxiv.org/abs/2405.15681v1 (arXiv:2405.15681v1, 2024-05-22)
- Copyright: Copyright (c) 2024 Shoshana Abramovich
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Warranty disclaimer: Provided "as-is" without warranties of any kind (CC BY 4.0 Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the original author is implied.
-/

public section

open Finset Set

namespace Papers.arxiv_2405_15681

/-! ### Theorem 2: Increasing Rearrangement Bounds (, eq. `(1.2)`) and Remark 1 -/

section Theorem2

/-- The sorting permutation `π` transferring `x : Fin n → ℝ` to its increasing rearrangement. -/
noncomputable def rearrangementPerm {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort x

/-- The increasing rearrangement `x_↑ = x ∘ π` of `x : Fin n → ℝ`. -/
noncomputable def sortedPoints {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ rearrangementPerm x

@[simp]
theorem sortedPoints_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sortedPoints x i = x (rearrangementPerm x i) := by
  unfold sortedPoints
  rfl

/-- The weights `p̄ = p ∘ π` permuted simultaneously with `x`. -/
noncomputable def rearrangedWeights {n : ℕ} (p x : Fin n → ℝ) : Fin n → ℝ :=
  p ∘ rearrangementPerm x

@[simp]
theorem rearrangedWeights_apply {n : ℕ} (p x : Fin n → ℝ) (i : Fin n) :
    rearrangedWeights p x i = p (rearrangementPerm x i) := by
  unfold rearrangedWeights
  rfl

theorem monotone_sortedPoints {n : ℕ} (x : Fin n → ℝ) : Monotone (sortedPoints x) :=
  Tuple.monotone_sort x

theorem jensenFunctional_sortedPoints {n : ℕ} (f : ℝ → ℝ) (x p : Fin n → ℝ) :
    jensenFunctional f (sortedPoints x) (rearrangedWeights p x) = jensenFunctional f x p :=
  jensenFunctional_comp_perm f x p (rearrangementPerm x)

/-- Prefix weight ratio `m_i = (∑_{j ≤ i} p_j) / (∑_{j ≤ i} q_j)`. -/
noncomputable def prefixWeightRatio {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.Iic i, p j) / (∑ j ∈ Finset.Iic i, q j)

theorem prefixWeightRatio_apply {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    prefixWeightRatio p q i = (∑ j ∈ Finset.Iic i, p j) / (∑ j ∈ Finset.Iic i, q j) := by
  unfold prefixWeightRatio
  rfl

/-- Suffix weight ratio `m̄_i = (∑_{j ≥ i} p_j) / (∑_{j ≥ i} q_j)`. -/
noncomputable def suffixWeightRatio {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.Ici i, p j) / (∑ j ∈ Finset.Ici i, q j)

theorem suffixWeightRatio_apply {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    suffixWeightRatio p q i = (∑ j ∈ Finset.Ici i, p j) / (∑ j ∈ Finset.Ici i, q j) := by
  unfold suffixWeightRatio
  rfl

/-- Minimum prefix/suffix ratio `m* = min_{1 ≤ i ≤ n} {m_i, m̄_i}` for the increasing
rearrangement of `x`. -/
noncomputable def rearrangedMinRatio {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) : ℝ :=
  min
    (univ.inf' univ_nonempty fun i ↦ prefixWeightRatio (rearrangedWeights p x)
      (rearrangedWeights q x) i)
    (univ.inf' univ_nonempty fun i ↦ suffixWeightRatio (rearrangedWeights p x)
      (rearrangedWeights q x) i)

/-- Maximum prefix/suffix ratio `M* = max_{1 ≤ i ≤ n} {m_i, m̄_i}` for the increasing
rearrangement of `x`. -/
noncomputable def rearrangedMaxRatio {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) : ℝ :=
  max
    (univ.sup' univ_nonempty fun i ↦ prefixWeightRatio (rearrangedWeights p x)
      (rearrangedWeights q x) i)
    (univ.sup' univ_nonempty fun i ↦ suffixWeightRatio (rearrangedWeights p x)
      (rearrangedWeights q x) i)

theorem rearrangedMinRatio_le_prefix {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) (i : Fin n) :
    rearrangedMinRatio p q x ≤
      prefixWeightRatio (rearrangedWeights p x) (rearrangedWeights q x) i :=
  (min_le_left _ _).trans (inf'_le _ (mem_univ i))

theorem rearrangedMinRatio_le_suffix {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) (i : Fin n) :
    rearrangedMinRatio p q x ≤
      suffixWeightRatio (rearrangedWeights p x) (rearrangedWeights q x) i :=
  (min_le_right _ _).trans (inf'_le _ (mem_univ i))

theorem prefix_le_rearrangedMaxRatio {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) (i : Fin n) :
    prefixWeightRatio (rearrangedWeights p x) (rearrangedWeights q x) i ≤
      rearrangedMaxRatio p q x :=
  (le_max_left _ _).trans' (le_sup' (fun j ↦ prefixWeightRatio (rearrangedWeights p x)
    (rearrangedWeights q x) j) (mem_univ i))

theorem suffix_le_rearrangedMaxRatio {n : ℕ} [NeZero n] (p q x : Fin n → ℝ) (i : Fin n) :
    suffixWeightRatio (rearrangedWeights p x) (rearrangedWeights q x) i ≤
      rearrangedMaxRatio p q x :=
  (le_max_right _ _).trans' (le_sup' (fun j ↦ suffixWeightRatio (rearrangedWeights p x)
    (rearrangedWeights q x) j) (mem_univ i))

section PrivateAbel

/-- Finite supporting slope at `z` for a convex function `f` on `I` relative to a finite
tuple `y : Fin m → ℝ`. -/
private noncomputable def supportingSlope {m : ℕ} (f : ℝ → ℝ) (y : Fin m → ℝ) (z : ℝ) : ℝ :=
  let L : Finset ℝ := (univ.filter fun i ↦ y i < z).image fun i ↦ (f z - f (y i)) / (z - y i)
  let R : Finset ℝ := (univ.filter fun j ↦ z < y j).image fun j ↦ (f (y j) - f z) / (y j - z)
  if hL : L.Nonempty then L.max' hL
  else if hR : R.Nonempty then R.min' hR
  else 0

private lemma supportingSlope_spec {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {y : Fin m → ℝ} (hy : ∀ i, y i ∈ I) {z : ℝ} (_hz : z ∈ I) :
    ∀ i : Fin m, supportingSlope f y z * (y i - z) ≤ f (y i) - f z := by
  intro i
  dsimp only [supportingSlope]
  set L : Finset ℝ := (univ.filter fun k ↦ y k < z).image fun k ↦ (f z - f (y k)) / (z - y k)
  set R : Finset ℝ := (univ.filter fun j ↦ z < y j).image fun j ↦ (f (y j) - f z) / (y j - z)
  have hLR : ∀ a ∈ L, ∀ b ∈ R, a ≤ b := by
    intro a ha b hb
    rcases mem_image.mp ha with ⟨k, hk, rfl⟩
    rcases mem_image.mp hb with ⟨j, hj, rfl⟩
    have hkz : y k < z := (mem_filter.mp hk).2
    have hzj : z < y j := (mem_filter.mp hj).2
    have hkj : 0 < y j - y k := sub_pos.mpr (hkz.trans hzj)
    have hzk : 0 < z - y k := sub_pos.mpr hkz
    have hjz : 0 < y j - z := sub_pos.mpr hzj
    let a' : ℝ := (y j - z) / (y j - y k)
    let b' : ℝ := (z - y k) / (y j - y k)
    have ha' : 0 ≤ a' := div_nonneg hjz.le hkj.le
    have hb' : 0 ≤ b' := div_nonneg hzk.le hkj.le
    have hab' : a' + b' = 1 := by
      dsimp [a', b']
      rw [← add_div]
      have : y j - z + (z - y k) = y j - y k := by ring
      rw [this, div_self hkj.ne']
    have hz_comb : a' • y k + b' • y j = z := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [a', b']
      field_simp [hkj.ne']
      ring
    have hc := hf.2 (hy k) (hy j) ha' hb' hab'
    rw [hz_comb, smul_eq_mul, smul_eq_mul] at hc
    rw [div_le_div_iff₀ hzk hjz]
    dsimp [a', b'] at hc
    have hc' : f z * (y j - y k) ≤ (y j - z) * f (y k) + (z - y k) * f (y j) := by
      have := mul_le_mul_of_nonneg_right hc hkj.le
      field_simp [hkj.ne'] at this
      linarith
    nlinarith
  rcases lt_trichotomy (y i) z with hlt | heq | hgt
  · have hmemL : (f z - f (y i)) / (z - y i) ∈ L :=
      mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩, rfl⟩
    have hneL : L.Nonempty := ⟨_, hmemL⟩
    rw [dite_eq_left_of_eq_true (eq_true hneL)]
    have hle : (f z - f (y i)) / (z - y i) ≤ L.max' hneL := le_max' L _ hmemL
    have hzy : 0 < z - y i := sub_pos.mpr hlt
    rw [div_le_iff₀ hzy] at hle
    linarith
  · rw [heq, sub_self, mul_zero, sub_self]
  · have hmemR : (f (y i) - f z) / (y i - z) ∈ R :=
      mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hgt⟩, rfl⟩
    have hneR : R.Nonempty := ⟨_, hmemR⟩
    have hyz : 0 < y i - z := sub_pos.mpr hgt
    by_cases hneL : L.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hneL)]
      have hmax_le : L.max' hneL ≤ (f (y i) - f z) / (y i - z) :=
        (max'_le_iff L hneL).mpr fun a ha ↦ hLR a ha _ hmemR
      exact (le_div_iff₀ hyz).mp hmax_le
    · rw [dite_eq_right_of_eq_false (eq_false hneL), dite_eq_left_of_eq_true (eq_true hneR)]
      have hmin_le : R.min' hneR ≤ (f (y i) - f z) / (y i - z) := min'_le R _ hmemR
      exact (le_div_iff₀ hyz).mp hmin_le

private lemma convex_sub_affine {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) (c d : ℝ) :
    ConvexOn ℝ I fun t ↦ f t - c - d * t := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hlin : c + d * (a * x + b * y) = a * (c + d * x) + b * (c + d * y) := by
    calc
      c + d * (a * x + b * y) = c * (a + b) + d * (a * x + b * y) := by rw [hab, mul_one]
      _ = a * (c + d * x) + b * (c + d * y) := by ring
  linarith

private lemma antitone_on_le_of_convex_zero {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g)
    {z : ℝ} (hz : z ∈ I) (hgz : g z = 0) {u v : ℝ} (hu : u ∈ I) (_hv : v ∈ I)
    (hgu : 0 ≤ g u) (huv : u ≤ v) (hvz : v ≤ z) :
    g v ≤ g u := by
  by_cases huz : u = z
  · have hv_eq : v = u := le_antisymm (huz ▸ hvz) huv
    rw [hv_eq]
  · have huz_lt : u < z := lt_of_le_of_ne (huv.trans hvz) huz
    have hzu_pos : 0 < z - u := sub_pos.mpr huz_lt
    let a : ℝ := (z - v) / (z - u)
    let b : ℝ := (v - u) / (z - u)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hvz) hzu_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr huv) hzu_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div]
      have : z - v + (v - u) = z - u := by ring
      rw [this, div_self hzu_pos.ne']
    have hv_comb : a * u + b * z = v := by
      dsimp [a, b]
      field_simp [hzu_pos.ne']
      ring
    have hc := hg.2 hu hz ha hb hab
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv_comb, hgz, mul_zero, add_zero] at hc
    have ha_le1 : a ≤ 1 := by linarith
    nlinarith

private lemma monotone_on_ge_of_convex_zero {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g)
    {z : ℝ} (hz : z ∈ I) (hgz : g z = 0) {u v : ℝ} (_hu : u ∈ I) (hv : v ∈ I)
    (hgv : 0 ≤ g v) (hzu : z ≤ u) (huv : u ≤ v) :
    g u ≤ g v := by
  by_cases hzv : z = v
  · have hu_eq : u = v := le_antisymm huv (hzv ▸ hzu)
    rw [hu_eq]
  · have hzv_lt : z < v := lt_of_le_of_ne (hzu.trans huv) hzv
    have hvz_pos : 0 < v - z := sub_pos.mpr hzv_lt
    let a : ℝ := (v - u) / (v - z)
    let b : ℝ := (u - z) / (v - z)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr huv) hvz_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hzu) hvz_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div]
      have : v - u + (u - z) = v - z := by ring
      rw [this, div_self hvz_pos.ne']
    have hu_comb : a * z + b * v = u := by
      dsimp [a, b]
      field_simp [hvz_pos.ne']
      ring
    have hc := hg.2 hz hv ha hb hab
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hu_comb, hgz, mul_zero, zero_add] at hc
    have hb_le1 : b ≤ 1 := by linarith
    nlinarith

private lemma abel_prefix_sum {n : ℕ} (w g : Fin n → ℝ) :
    ∀ (k : ℕ) (hkn : k ≤ n),
      ∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < k), w j * g j =
        (∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < k),
          (∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, w j) *
            (g ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) +
        (if hk : 0 < k then
          (∑ j ∈ Finset.Iic ⟨k - 1, by omega⟩, w j) * g ⟨k - 1, by omega⟩
        else 0)
  | 0, _ => by
      have hf1 : univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by ext; simp
      have hf2 : univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < 0) = ∅ := by ext; simp
      rw [hf1, hf2]
      simp
  | k + 1, hkn => by
      cases k with
      | zero =>
          have hf1 : univ.filter (fun j : Fin n ↦ j.1 < 1) = {⟨0, by omega⟩} := by
            ext j
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          have hf2 : univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < 1) = ∅ := by
            ext i
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          have hiic : Finset.Iic (⟨0, by omega⟩ : Fin n) = {⟨0, by omega⟩} := by
            ext j
            simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
            omega
          rw [hf1, hf2]
          simp [hiic]
      | succ m =>
          have ih := abel_prefix_sum w g (m + 1) (by omega)
          let idxm : Fin n := ⟨m, by omega⟩
          let idxm1 : Fin n := ⟨m + 1, hkn⟩
          let idxi : Fin (n - 1) := ⟨m, by omega⟩
          have hf1 : univ.filter (fun j : Fin n ↦ j.1 < m + 2) =
              insert idxm1 (univ.filter (fun j : Fin n ↦ j.1 < m + 1)) := by
            ext j
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              idxm1]
            omega
          have hnot1 : idxm1 ∉ univ.filter (fun j : Fin n ↦ j.1 < m + 1) := by
            simp [idxm1]
          have hf2 : univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < m + 2) =
              insert idxi (univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < m + 1)) := by
            ext i
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              idxi]
            omega
          have hnot2 : idxi ∉ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < m + 1) := by
            simp [idxi]
          have hiic_diff : ∑ j ∈ Finset.Iic idxm1, w j =
              (∑ j ∈ Finset.Iic idxm, w j) + w idxm1 := by
            have hsub : Finset.Iic idxm ⊆ Finset.Iic idxm1 := fun j hj ↦ by
              simp only [Finset.mem_Iic, Fin.le_def, idxm, idxm1] at hj ⊢
              omega
            rw [← sum_sdiff hsub]
            have hsdiff : Finset.Iic idxm1 \ Finset.Iic idxm = {idxm1} := by
              ext j
              simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_singleton, Fin.le_def,
                Fin.ext_iff, idxm, idxm1]
              omega
            rw [hsdiff, sum_singleton, add_comm]
          rw [hf1, sum_insert hnot1, ih, hf2, sum_insert hnot2]
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          change w idxm1 * g idxm1 +
              ((∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < m + 1),
                (∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, w j) *
                  (g ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) +
                (∑ j ∈ Finset.Iic idxm, w j) * g idxm) =
            (∑ j ∈ Finset.Iic idxm, w j) * (g idxm - g idxm1) +
              (∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < m + 1),
                (∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, w j) *
                  (g ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) +
              (∑ j ∈ Finset.Iic idxm1, w j) * g idxm1
          rw [hiic_diff]
          ring

private lemma abel_suffix_sum {n : ℕ} (w g : Fin n → ℝ) :
    ∀ (d : ℕ) (_hdn : d ≤ n),
      ∑ j ∈ univ.filter (fun j : Fin n ↦ n - d ≤ j.1), w j * g j =
        (if hk : n - d < n then
          (∑ j ∈ Finset.Ici ⟨n - d, hk⟩, w j) * g ⟨n - d, hk⟩ else 0) +
        (∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ n - d ≤ i.1),
          (∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j) *
            (g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - g ⟨i.1, Nat.lt_of_lt_pred i.2⟩))
  | 0, _ => by
      have hf1 : univ.filter (fun j : Fin n ↦ n - 0 ≤ j.1) = ∅ := by
        ext j
        simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := j.2
        omega
      have hf2 : univ.filter (fun i : Fin (n - 1) ↦ n - 0 ≤ i.1) = ∅ := by
        ext i
        simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := i.2
        omega
      rw [hf1, hf2]
      simp
  | d + 1, hdn => by
      cases d with
      | zero =>
          have hk_lt : n - 1 < n := by omega
          have hf1 : univ.filter (fun j : Fin n ↦ n - 1 ≤ j.1) = {⟨n - 1, hk_lt⟩} := by
            ext j
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            have := j.2
            omega
          have hf2 : univ.filter (fun i : Fin (n - 1) ↦ n - 1 ≤ i.1) = ∅ := by
            ext i
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have := i.2
            omega
          have hici : Finset.Ici (⟨n - 1, hk_lt⟩ : Fin n) = {⟨n - 1, hk_lt⟩} := by
            ext j
            simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
            have := j.2
            omega
          rw [hf1, hf2]
          simp [hici, hk_lt]
      | succ m =>
          have ih := abel_suffix_sum w g (m + 1) (by omega)
          have hk_lt : n - (m + 2) < n := by omega
          have hk1_lt : n - (m + 2) + 1 < n := by omega
          have hk1_eq : n - (m + 1) = n - (m + 2) + 1 := by omega
          set k := n - (m + 2)
          let idxk : Fin n := ⟨k, hk_lt⟩
          let idxk1 : Fin n := ⟨k + 1, hk1_lt⟩
          let idxi : Fin (n - 1) := ⟨k, by omega⟩
          have hf1 : univ.filter (fun j : Fin n ↦ k ≤ j.1) =
              insert idxk (univ.filter (fun j : Fin n ↦ k + 1 ≤ j.1)) := by
            ext j
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              idxk]
            omega
          have hnot1 : idxk ∉ univ.filter (fun j : Fin n ↦ k + 1 ≤ j.1) := by
            simp [idxk]
          have hf2 : univ.filter (fun i : Fin (n - 1) ↦ k ≤ i.1) =
              insert idxi (univ.filter (fun i : Fin (n - 1) ↦ k + 1 ≤ i.1)) := by
            ext i
            simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              idxi]
            omega
          have hnot2 : idxi ∉ univ.filter (fun i : Fin (n - 1) ↦ k + 1 ≤ i.1) := by
            simp [idxi]
          have hici_diff : ∑ j ∈ Finset.Ici idxk, w j =
              w idxk + ∑ j ∈ Finset.Ici idxk1, w j := by
            have hsub : Finset.Ici idxk1 ⊆ Finset.Ici idxk := fun j hj ↦ by
              simp only [Finset.mem_Ici, Fin.le_def, idxk, idxk1] at hj ⊢
              omega
            rw [← sum_sdiff hsub]
            have hsdiff : Finset.Ici idxk \ Finset.Ici idxk1 = {idxk} := by
              ext j
              simp only [Finset.mem_sdiff, Finset.mem_Ici, Finset.mem_singleton, Fin.le_def,
                Fin.ext_iff, idxk, idxk1]
              omega
            rw [hsdiff, sum_singleton, add_comm]
          rw [hk1_eq] at ih
          rw [hf1, sum_insert hnot1, ih, hf2, sum_insert hnot2]
          simp only [hk_lt, hk1_lt, ↓reduceDIte]
          change w idxk * g idxk +
              ((∑ j ∈ Finset.Ici idxk1, w j) * g idxk1 +
                ∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ k + 1 ≤ i.1),
                  (∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j) *
                    (g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - g ⟨i.1, Nat.lt_of_lt_pred i.2⟩)) =
            (∑ j ∈ Finset.Ici idxk, w j) * g idxk +
              ((∑ j ∈ Finset.Ici idxk1, w j) * (g idxk1 - g idxk) +
                ∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ k + 1 ≤ i.1),
                  (∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j) *
                    (g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - g ⟨i.1, Nat.lt_of_lt_pred i.2⟩))
          rw [hici_diff]
          ring

/-- Four-term discrete Abel summation split at `r : Fin (n + 1)`. -/
private lemma abel_sum_split {n : ℕ} (w g : Fin n → ℝ) (r : Fin (n + 1)) :
    ∑ j, w j * g j =
      (∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < r.1),
        (∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, w j) *
          (g ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) +
      (if hr : 0 < r.1 then
        (∑ j ∈ Finset.Iic ⟨r.1 - 1, by omega⟩, w j) * g ⟨r.1 - 1, by omega⟩ else 0) +
      (if hr : r.1 < n then (∑ j ∈ Finset.Ici ⟨r.1, hr⟩, w j) * g ⟨r.1, hr⟩ else 0) +
      (∑ i ∈ univ.filter (fun i : Fin (n - 1) ↦ r.1 ≤ i.1),
        (∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j) *
          (g ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - g ⟨i.1, Nat.lt_of_lt_pred i.2⟩)) := by
  have hpart : ∑ j : Fin n, w j * g j =
      (∑ j ∈ univ.filter (fun j : Fin n ↦ j.1 < r.1), w j * g j) +
      (∑ j ∈ univ.filter (fun j : Fin n ↦ r.1 ≤ j.1), w j * g j) := by
    rw [← sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, mem_filter, Finset.mem_univ, true_and, true_iff]
      omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
  have hp := abel_prefix_sum w g r.1 (Nat.le_of_lt_succ r.2)
  have hs := abel_suffix_sum w g (n - r.1) (Nat.sub_le n r.1)
  have hsub_eq : n - (n - r.1) = r.1 := Nat.sub_sub_self (Nat.le_of_lt_succ r.2)
  rw [hsub_eq] at hs
  rw [hpart, hp, hs]
  ring

/-- Core monotone-tuple comparison step for Theorem 2. -/
theorem jensenFunctional_bounds_monotone {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p q : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ I) (hx_mono : Monotone x)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, p j) (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, p j ≤ 1)
    (hp₁ : ∑ i, p i = 1) (hq_pref : ∀ i : Fin (n - 1),
      0 < ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, q j ∧
      ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, q j < 1)
    (hq₁ : ∑ i, q i = 1) :
    let mStar := min
      (univ.inf' univ_nonempty fun i ↦ prefixWeightRatio p q i)
      (univ.inf' univ_nonempty fun i ↦ suffixWeightRatio p q i)
    let MStar := max
      (univ.sup' univ_nonempty fun i ↦ prefixWeightRatio p q i)
      (univ.sup' univ_nonempty fun i ↦ suffixWeightRatio p q i)
    mStar * jensenFunctional f x q ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ MStar * jensenFunctional f x q := by
  intro mStar MStar
  set ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hq_pref_pos : ∀ i : Fin n, 0 < ∑ j ∈ Finset.Iic i, q j := by
    intro i
    by_cases hlast : i.1 + 1 < n
    · exact (hq_pref ⟨i.1, Nat.lt_sub_of_add_lt hlast⟩).1
    · have hi : i = ilast := by
        ext
        simp only [ilast]
        have := i.2
        have := NeZero.pos n
        omega
      rw [hi]
      have huniv : Finset.Iic ilast = Finset.univ := by
        ext j
        rw [Finset.mem_Iic]
        simp only [Finset.mem_univ, iff_true]
        refine Fin.mk_le_mk.mpr ?_
        have := j.2
        have := NeZero.pos n
        omega
      rw [huniv, hq₁]
      exact zero_lt_one
  have hq_suff_pos : ∀ i : Fin n, 0 < ∑ j ∈ Finset.Ici i, q j := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, NeZero.pos n⟩ := Fin.ext h0
      subst hi
      have huniv : Finset.Ici (⟨0, NeZero.pos n⟩ : Fin n) = Finset.univ := by
        ext j
        simp
      rw [huniv, hq₁]
      exact zero_lt_one
    · have hpart : (∑ j ∈ Finset.Iic ⟨i.1 - 1, by omega⟩, q j) +
          (∑ j ∈ Finset.Ici i, q j) = ∑ j, q j := by
        rw [← sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_univ, iff_true,
            Fin.le_def]
          have := j.2
          have := i.2
          omega
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_def] at hj1 hj2
          omega
      have hlt1 := (hq_pref ⟨i.1 - 1, by omega⟩).2
      linarith
  have hp_suff_nonneg : ∀ i : Fin n, 0 ≤ ∑ j ∈ Finset.Ici i, p j := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, NeZero.pos n⟩ := Fin.ext h0
      subst hi
      have huniv : Finset.Ici (⟨0, NeZero.pos n⟩ : Fin n) = Finset.univ := by
        ext j
        simp
      rw [huniv, hp₁]
      exact zero_le_one
    · have hpart : (∑ j ∈ Finset.Iic ⟨i.1 - 1, by omega⟩, p j) +
          (∑ j ∈ Finset.Ici i, p j) = ∑ j, p j := by
        rw [← sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_univ, iff_true,
            Fin.le_def]
          have := j.2
          have := i.2
          omega
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_def] at hj1 hj2
          omega
      linarith [hp_pref1 ⟨i.1 - 1, by omega⟩]
  have hmStar_nonneg : 0 ≤ mStar := by
    dsimp [mStar]
    refine le_min ?_ ?_
    · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j ↦ prefixWeightRatio p q j)
      rw [hi]
      exact div_nonneg (hp_pref i) (hq_pref_pos i).le
    · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j ↦ suffixWeightRatio p q j)
      rw [hi]
      exact div_nonneg (hp_suff_nonneg i) (hq_suff_pos i).le
  have hMStar_nonneg : 0 ≤ MStar := hmStar_nonneg.trans (by
    have h0 : Fin n := ⟨0, NeZero.pos n⟩
    exact ((min_le_left _ _).trans (inf'_le _ (Finset.mem_univ h0))).trans
      ((le_sup' (fun j ↦ prefixWeightRatio p q j) (Finset.mem_univ h0)).trans (le_max_left _ _)))
  have hmean_bounds : ∀ w : Fin n → ℝ,
      (∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, w j) → (∀ i, ∑ j ∈ Finset.Iic i, w j ≤ 1) → ∑ i, w i = 1 →
      x 0 ≤ ∑ j, w j * x j ∧ ∑ j, w j * x j ≤ x ilast ∧ ∑ j, w j * x j ∈ I := by
    intro w hw_lo hw_hi hw1
    have hw_suff : ∀ i : Fin (n - 1),
        0 ≤ ∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j := by
      intro i
      have hpart : (∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, w j) +
          (∑ j ∈ Finset.Ici ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, w j) = ∑ j, w j := by
        rw [← sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_univ, iff_true,
            Fin.le_def]
          have := j.2
          have := i.2
          omega
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_def] at hj1 hj2
          omega
      linarith [hw_hi ⟨i.1, Nat.lt_of_lt_pred i.2⟩]
    have hlo_abel := abel_sum_split w (fun j ↦ x j - x 0) ⟨0, Nat.succ_pos n⟩
    have hhi_abel := abel_sum_split w (fun j ↦ x ilast - x j) ⟨n, Nat.lt_succ_self n⟩
    have h0eq : ∀ h : 0 < n, (⟨0, h⟩ : Fin n) = 0 := fun _ ↦ rfl
    have hlo_nonneg : 0 ≤ ∑ j, w j * (x j - x 0) := by
      rw [hlo_abel]
      have hf1 : univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < 0) = ∅ := by ext; simp
      have hf2 : univ.filter (fun i : Fin (n - 1) ↦ 0 ≤ i.1) = Finset.univ := by ext; simp
      rw [hf1, hf2]
      simp only [sum_empty, zero_add, lt_self_iff_false, ↓reduceDIte, NeZero.pos n, h0eq,
        sub_self, mul_zero]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hw_suff i) (by
        have hstep : (⟨i.1, Nat.lt_of_lt_pred i.2⟩ : Fin n) ≤
            ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := Fin.mk_le_mk.mpr (Nat.le_succ i.1)
        have := hx_mono hstep
        linarith)
    have hhi_nonneg : 0 ≤ ∑ j, w j * (x ilast - x j) := by
      rw [hhi_abel]
      have hf1 : univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < n) = Finset.univ := by
        ext i
        simp only [mem_filter, Finset.mem_univ, true_and, iff_true]
        have := i.2
        omega
      have hf2 : univ.filter (fun i : Fin (n - 1) ↦ n ≤ i.1) = ∅ := by
        ext i
        simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := i.2
        omega
      have hlast_eq : ∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) = ilast := fun _ ↦ rfl
      rw [hf1, hf2]
      simp only [sum_empty, add_zero, lt_self_iff_false, ↓reduceDIte, NeZero.pos n, hlast_eq,
        sub_self, mul_zero]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hw_lo ⟨i.1, Nat.lt_of_lt_pred i.2⟩) (by
        have hstep : (⟨i.1, Nat.lt_of_lt_pred i.2⟩ : Fin n) ≤
            ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := Fin.mk_le_mk.mpr (Nat.le_succ i.1)
        have := hx_mono hstep
        linarith)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul] at hlo_nonneg hhi_nonneg
    have hlo : x 0 ≤ ∑ j, w j * x j := by linarith
    have hhi : ∑ j, w j * x j ≤ x ilast := by linarith
    refine ⟨hlo, hhi, ?_⟩
    by_cases heq_end : x 0 = x ilast
    · have hmean_eq : ∑ j, w j * x j = x 0 := le_antisymm (heq_end ▸ hhi) hlo
      rw [hmean_eq]
      exact hx_mem 0
    · have hlt_end : x 0 < x ilast := lt_of_le_of_ne (hx_mono (Fin.zero_le _)) heq_end
      have hden_pos : 0 < x ilast - x 0 := sub_pos.mpr hlt_end
      let a : ℝ := (x ilast - ∑ j, w j * x j) / (x ilast - x 0)
      let b : ℝ := ((∑ j, w j * x j) - x 0) / (x ilast - x 0)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hhi) hden_pos.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlo) hden_pos.le
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div]
        have : x ilast - ∑ j, w j * x j + ((∑ j, w j * x j) - x 0) = x ilast - x 0 := by ring
        rw [this, div_self hden_pos.ne']
      have hcomb : a • x 0 + b • x ilast = ∑ j, w j * x j := by
        rw [smul_eq_mul, smul_eq_mul]
        dsimp [a, b]
        field_simp [hden_pos.ne']
        ring
      rw [← hcomb]
      exact hf.1 (hx_mem 0) (hx_mem ilast) ha hb hab
  obtain ⟨hxp_lo, hxp_hi, hxp_mem⟩ := hmean_bounds p hp_pref hp_pref1 hp₁
  obtain ⟨hxq_lo, hxq_hi, hxq_mem⟩ := hmean_bounds q (fun i ↦ (hq_pref_pos i).le)
    (fun i ↦ by
      by_cases hlast : i.1 + 1 < n
      · exact (hq_pref ⟨i.1, Nat.lt_sub_of_add_lt hlast⟩).2.le
      · have hi : i = ilast := by
          ext
          simp only [ilast]
          have := i.2
          have := NeZero.pos n
          omega
        rw [hi]
        have huniv : Finset.Iic ilast = Finset.univ := by
          ext j
          rw [Finset.mem_Iic]
          simp only [Finset.mem_univ, iff_true]
          refine Fin.mk_le_mk.mpr ?_
          have := j.2
          have := NeZero.pos n
          omega
        rw [huniv, hq₁]) hq₁
  set zp : ℝ := ∑ j, p j * x j
  set zq : ℝ := ∑ j, q j * x j
  let aug : Fin (n + 2) → ℝ := Fin.cases zp (Fin.cases zq x)
  have haug_mem : ∀ k : Fin (n + 2), aug k ∈ I :=
    Fin.cases hxp_mem (Fin.cases hxq_mem hx_mem)
  have hweighted_cmp : ∀ z ∈ I, ∀ s : ℝ,
      (∀ u ∈ I, u ∈ Set.range aug → s * (u - z) ≤ f u - f z) →
      let g : ℝ → ℝ := fun t ↦ f t - f z - s * (t - z)
      mStar * (∑ j, q j * g (x j)) ≤ ∑ j, p j * g (x j) ∧
        ∑ j, p j * g (x j) ≤ MStar * (∑ j, q j * g (x j)) := by
    intro z hz s hs_supp g
    have hg_conv : ConvexOn ℝ I g := by
      have hrew : g = fun t ↦ f t - (f z - s * z) - s * t := by
        ext t
        dsimp [g]
        ring
      rw [hrew]
      exact convex_sub_affine hf (f z - s * z) s
    have hgz : g z = 0 := by simp [g]
    have hg_nonneg : ∀ j, 0 ≤ g (x j) := fun j ↦ by
      have := hs_supp (x j) (hx_mem j) ⟨j.succ.succ, rfl⟩
      dsimp [g]
      linarith
    let S_lt := univ.filter fun i : Fin n ↦ x i < z
    let r : Fin (n + 1) := ⟨S_lt.card,
      Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (Finset.card_fin n))⟩
    have hr_lt : ∀ i : Fin n, i.1 < r.1 → x i ≤ z := by
      intro i hi
      by_contra hnot
      push Not at hnot
      have hsub : S_lt ⊆ Finset.Iio i := by
        intro j hj
        have hjz : x j < z := (mem_filter.mp hj).2
        rw [Finset.mem_Iio]
        by_contra hji
        have : x i ≤ x j := hx_mono (not_lt.mp hji)
        linarith
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      dsimp [r] at hi
      omega
    have hr_ge : ∀ i : Fin n, r.1 ≤ i.1 → z ≤ x i := by
      intro i hi
      by_contra hnot
      push Not at hnot
      have hsub : Finset.Iic i ⊆ S_lt := by
        intro j hj
        exact mem_filter.mpr
          ⟨Finset.mem_univ j, (hx_mono (Finset.mem_Iic.mp hj)).trans_lt hnot⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      dsimp [r] at hi
      omega
    have habel_p := abel_sum_split p (fun j ↦ g (x j)) r
    have habel_q := abel_sum_split q (fun j ↦ g (x j)) r
    have hterm1 : ∀ i ∈ univ.filter (fun i : Fin (n - 1) ↦ i.1 + 1 < r.1),
        let idx0 : Fin n := ⟨i.1, Nat.lt_of_lt_pred i.2⟩
        let idx1 : Fin n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
        mStar * ((∑ j ∈ Finset.Iic idx0, q j) * (g (x idx0) - g (x idx1))) ≤
          (∑ j ∈ Finset.Iic idx0, p j) * (g (x idx0) - g (x idx1)) ∧
        (∑ j ∈ Finset.Iic idx0, p j) * (g (x idx0) - g (x idx1)) ≤
          MStar * ((∑ j ∈ Finset.Iic idx0, q j) * (g (x idx0) - g (x idx1))) := by
      intro i hi
      simp only [mem_filter, Finset.mem_univ, true_and] at hi
      intro idx0 idx1
      have hdiff_nonneg : 0 ≤ g (x idx0) - g (x idx1) := by
        have hanti := antitone_on_le_of_convex_zero hg_conv hz hgz (hx_mem idx0) (hx_mem idx1)
          (hg_nonneg idx0) (hx_mono (Fin.mk_le_mk.mpr (Nat.le_succ i.1)))
          (hr_lt idx1 (by dsimp [idx1]; exact hi))
        linarith
      have hm_le : mStar * (∑ j ∈ Finset.Iic idx0, q j) ≤ ∑ j ∈ Finset.Iic idx0, p j :=
        (le_div_iff₀ (hq_pref_pos idx0)).mp
          ((min_le_left _ _).trans (inf'_le _ (Finset.mem_univ idx0)))
      have hM_ge : ∑ j ∈ Finset.Iic idx0, p j ≤ MStar * (∑ j ∈ Finset.Iic idx0, q j) :=
        (div_le_iff₀ (hq_pref_pos idx0)).mp
          ((le_sup' (fun k ↦ prefixWeightRatio p q k) (Finset.mem_univ idx0)).trans
            (le_max_left _ _))
      exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm_le hdiff_nonneg,
             by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM_ge hdiff_nonneg⟩
    have hterm2a :
        mStar * (if hr : 0 < r.1 then
          (∑ j ∈ Finset.Iic ⟨r.1 - 1, by omega⟩, q j) * g (x ⟨r.1 - 1, by omega⟩) else 0) ≤
          (if hr : 0 < r.1 then
            (∑ j ∈ Finset.Iic ⟨r.1 - 1, by omega⟩, p j) * g (x ⟨r.1 - 1, by omega⟩) else 0) ∧
        (if hr : 0 < r.1 then
          (∑ j ∈ Finset.Iic ⟨r.1 - 1, by omega⟩, p j) * g (x ⟨r.1 - 1, by omega⟩) else 0) ≤
          MStar * (if hr : 0 < r.1 then
            (∑ j ∈ Finset.Iic ⟨r.1 - 1, by omega⟩, q j) * g (x ⟨r.1 - 1, by omega⟩) else 0) := by
      split_ifs with hr
      · set idx : Fin n := ⟨r.1 - 1, by omega⟩
        have hm_le : mStar * (∑ j ∈ Finset.Iic idx, q j) ≤ ∑ j ∈ Finset.Iic idx, p j :=
          (le_div_iff₀ (hq_pref_pos idx)).mp
            ((min_le_left _ _).trans (inf'_le _ (Finset.mem_univ idx)))
        have hM_ge : ∑ j ∈ Finset.Iic idx, p j ≤ MStar * (∑ j ∈ Finset.Iic idx, q j) :=
          (div_le_iff₀ (hq_pref_pos idx)).mp
            ((le_sup' (fun k ↦ prefixWeightRatio p q k) (Finset.mem_univ idx)).trans
              (le_max_left _ _))
        exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm_le (hg_nonneg idx),
               by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM_ge (hg_nonneg idx)⟩
      · simp
    have hterm2b :
        mStar * (if hr : r.1 < n then (∑ j ∈ Finset.Ici ⟨r.1, hr⟩, q j) * g (x ⟨r.1, hr⟩) else 0) ≤
          (if hr : r.1 < n then (∑ j ∈ Finset.Ici ⟨r.1, hr⟩, p j) * g (x ⟨r.1, hr⟩) else 0) ∧
        (if hr : r.1 < n then (∑ j ∈ Finset.Ici ⟨r.1, hr⟩, p j) * g (x ⟨r.1, hr⟩) else 0) ≤
          MStar *
            (if hr : r.1 < n then (∑ j ∈ Finset.Ici ⟨r.1, hr⟩, q j) * g (x ⟨r.1, hr⟩) else 0) := by
      split_ifs with hr
      · set idx : Fin n := ⟨r.1, hr⟩
        have hm_le : mStar * (∑ j ∈ Finset.Ici idx, q j) ≤ ∑ j ∈ Finset.Ici idx, p j :=
          (le_div_iff₀ (hq_suff_pos idx)).mp
            ((min_le_right _ _).trans (inf'_le _ (Finset.mem_univ idx)))
        have hM_ge : ∑ j ∈ Finset.Ici idx, p j ≤ MStar * (∑ j ∈ Finset.Ici idx, q j) :=
          (div_le_iff₀ (hq_suff_pos idx)).mp
            ((le_sup' (fun k ↦ suffixWeightRatio p q k) (Finset.mem_univ idx)).trans
              (le_max_right _ _))
        exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm_le (hg_nonneg idx),
               by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM_ge (hg_nonneg idx)⟩
      · simp
    have hterm3 : ∀ i ∈ univ.filter (fun i : Fin (n - 1) ↦ r.1 ≤ i.1),
        let idx0 : Fin n := ⟨i.1, Nat.lt_of_lt_pred i.2⟩
        let idx1 : Fin n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
        mStar * ((∑ j ∈ Finset.Ici idx1, q j) * (g (x idx1) - g (x idx0))) ≤
          (∑ j ∈ Finset.Ici idx1, p j) * (g (x idx1) - g (x idx0)) ∧
        (∑ j ∈ Finset.Ici idx1, p j) * (g (x idx1) - g (x idx0)) ≤
          MStar * ((∑ j ∈ Finset.Ici idx1, q j) * (g (x idx1) - g (x idx0))) := by
      intro i hi
      simp only [mem_filter, Finset.mem_univ, true_and] at hi
      intro idx0 idx1
      have hdiff_nonneg : 0 ≤ g (x idx1) - g (x idx0) := by
        have hmono := monotone_on_ge_of_convex_zero hg_conv hz hgz (hx_mem idx0) (hx_mem idx1)
          (hg_nonneg idx1) (hr_ge idx0 (by dsimp [idx0]; exact hi))
          (hx_mono (Fin.mk_le_mk.mpr (Nat.le_succ i.1)))
        linarith
      have hm_le : mStar * (∑ j ∈ Finset.Ici idx1, q j) ≤ ∑ j ∈ Finset.Ici idx1, p j :=
        (le_div_iff₀ (hq_suff_pos idx1)).mp
          ((min_le_right _ _).trans (inf'_le _ (Finset.mem_univ idx1)))
      have hM_ge : ∑ j ∈ Finset.Ici idx1, p j ≤ MStar * (∑ j ∈ Finset.Ici idx1, q j) :=
        (div_le_iff₀ (hq_suff_pos idx1)).mp
          ((le_sup' (fun k ↦ suffixWeightRatio p q k) (Finset.mem_univ idx1)).trans
            (le_max_right _ _))
      exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm_le hdiff_nonneg,
             by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM_ge hdiff_nonneg⟩
    rw [habel_p, habel_q]
    simp only [mul_add, mul_sum]
    refine ⟨add_le_add (add_le_add (add_le_add
              (sum_le_sum fun i hi ↦ (hterm1 i hi).1) hterm2a.1) hterm2b.1)
              (sum_le_sum fun i hi ↦ (hterm3 i hi).1),
            add_le_add (add_le_add (add_le_add
              (sum_le_sum fun i hi ↦ (hterm1 i hi).2) hterm2a.2) hterm2b.2)
              (sum_le_sum fun i hi ↦ (hterm3 i hi).2)⟩
  have hsum_affine : ∀ (w : Fin n → ℝ) (z s : ℝ), ∑ i, w i = 1 →
      ∑ j, w j * (f (x j) - f z - s * (x j - z)) =
        jensenFunctional f x w + f (∑ j, w j * x j) - (f z + s * ((∑ j, w j * x j) - z)) := by
    intro w z s hw1
    have h1 : ∑ j, w j * (f (x j) - f z - s * (x j - z)) =
        ∑ j, w j * f (x j) - f z * ∑ j, w j - s * (∑ j, w j * x j - z * ∑ j, w j) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ s, ← mul_sum]
      ring
    rw [h1, hw1, jensenFunctional_real_apply]
    ring
  constructor
  · set sp : ℝ := supportingSlope f aug zp
    have hsp : ∀ u ∈ I, u ∈ Set.range aug → sp * (u - zp) ≤ f u - f zp := by
      rintro u _ ⟨k, rfl⟩
      exact supportingSlope_spec hf haug_mem hxp_mem k
    have hcmp := (hweighted_cmp zp hxp_mem sp hsp).1
    dsimp only at hcmp
    have hsum_p := hsum_affine p zp sp hp₁
    have hsum_q := hsum_affine q zp sp hq₁
    have hzp0 : zp - zp = 0 := sub_self zp
    rw [hzp0, mul_zero, add_zero] at hsum_p
    have hzq_bound : f zp + sp * (zq - zp) ≤ f zq := by
      have := hsp zq hxq_mem ⟨1, rfl⟩
      linarith
    have hmul_q := mul_le_mul_of_nonneg_left
      (by dsimp [zq] at hsum_q hzq_bound; linarith :
        jensenFunctional f x q ≤ ∑ j, q j * (f (x j) - f zp - sp * (x j - zp))) hmStar_nonneg
    dsimp [zp] at hsum_p
    linarith
  · set sq : ℝ := supportingSlope f aug zq
    have hsq : ∀ u ∈ I, u ∈ Set.range aug → sq * (u - zq) ≤ f u - f zq := by
      rintro u _ ⟨k, rfl⟩
      exact supportingSlope_spec hf haug_mem hxq_mem k
    have hcmp := (hweighted_cmp zq hxq_mem sq hsq).2
    dsimp only at hcmp
    have hsum_q := hsum_affine q zq sq hq₁
    have hsum_p := hsum_affine p zq sq hp₁
    have hsum_q' : ∑ j, q j * (f (x j) - f zq - sq * (x j - zq)) = jensenFunctional f x q := by
      rw [hsum_q]
      change jensenFunctional f x q + f zq - (f zq + sq * (zq - zq)) = jensenFunctional f x q
      ring
    have hzp_bound : f zq + sq * (zp - zq) ≤ f zp := by
      have := hsq zp hxp_mem ⟨0, rfl⟩
      linarith
    dsimp [zp] at hsum_p hzp_bound
    rw [hsum_q'] at hcmp
    linarith

end PrivateAbel

/-- Lower inequality of Theorem 2 (, eq. `(1.2)`):
`m* * J_n(f, x, q) ≤ J_n(f, x, p)`. -/
theorem jensenFunctional_ge_rearrangedMinRatio_mul {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1)
    (hp₁ : ∑ i, p i = 1)
    (hq_pref : ∀ i : Fin (n - 1),
      0 < ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j ∧
      ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j < 1)
    (hq₁ : ∑ i, q i = 1) :
    rearrangedMinRatio p q x * jensenFunctional f x q ≤ jensenFunctional f x p := by
  have hp₁' : ∑ i, rearrangedWeights p x i = 1 :=
    (Equiv.sum_comp (rearrangementPerm x) p).trans hp₁
  have hq₁' : ∑ i, rearrangedWeights q x i = 1 :=
    (Equiv.sum_comp (rearrangementPerm x) q).trans hq₁
  have h := (jensenFunctional_bounds_monotone hf (fun i ↦ hx (rearrangementPerm x i))
    (monotone_sortedPoints x) hp_pref hp_pref1 hp₁' hq_pref hq₁').1
  change rearrangedMinRatio p q x * jensenFunctional f (sortedPoints x) (rearrangedWeights q x) ≤
    jensenFunctional f (sortedPoints x) (rearrangedWeights p x) at h
  simpa only [jensenFunctional_sortedPoints] using h

/-- Upper inequality of Theorem 2 (, eq. `(1.2)`):
`J_n(f, x, p) ≤ M* * J_n(f, x, q)`. -/
theorem jensenFunctional_le_rearrangedMaxRatio_mul {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1)
    (hp₁ : ∑ i, p i = 1)
    (hq_pref : ∀ i : Fin (n - 1),
      0 < ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j ∧
      ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j < 1)
    (hq₁ : ∑ i, q i = 1) :
    jensenFunctional f x p ≤ rearrangedMaxRatio p q x * jensenFunctional f x q := by
  have hp₁' : ∑ i, rearrangedWeights p x i = 1 :=
    (Equiv.sum_comp (rearrangementPerm x) p).trans hp₁
  have hq₁' : ∑ i, rearrangedWeights q x i = 1 :=
    (Equiv.sum_comp (rearrangementPerm x) q).trans hq₁
  have h := (jensenFunctional_bounds_monotone hf (fun i ↦ hx (rearrangementPerm x i))
    (monotone_sortedPoints x) hp_pref hp_pref1 hp₁' hq_pref hq₁').2
  change jensenFunctional f (sortedPoints x) (rearrangedWeights p x) ≤
    rearrangedMaxRatio p q x * jensenFunctional f (sortedPoints x) (rearrangedWeights q x) at h
  simpa only [jensenFunctional_sortedPoints] using h

/-- Theorem 2 (, eq. `(1.2)`): Abramovich–Dragomir increasing-rearrangement
comparison bounds for the normalized Jensen functional. -/
theorem jensenFunctional_bounds_of_rearrangement {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1)
    (hp₁ : ∑ i, p i = 1)
    (hq_pref : ∀ i : Fin (n - 1),
      0 < ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j ∧
      ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j < 1)
    (hq₁ : ∑ i, q i = 1) (_hpq : p ≠ q) :
    rearrangedMinRatio p q x * jensenFunctional f x q ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ rearrangedMaxRatio p q x * jensenFunctional f x q :=
  ⟨jensenFunctional_ge_rearrangedMinRatio_mul hf hx hp_pref hp_pref1 hp₁ hq_pref hq₁,
   jensenFunctional_le_rearrangedMaxRatio_mul hf hx hp_pref hp_pref1 hp₁ hq_pref hq₁⟩

/-! ### Remark 1: Strict Refinement Criterion and Counterexample -/

/-- General inequality `m ≤ m*` between the unpermuted minimum ratio and the rearranged
prefix/suffix minimum ratio when `q_i > 0`. -/
theorem ratioMin_le_rearrangedMinRatio {n : ℕ} [NeZero n] {p q x : Fin n → ℝ}
    (hq₀ : ∀ i, 0 < q i) :
    ratioMin p q ≤ rearrangedMinRatio p q x := by
  set m : ℝ := ratioMin p q
  have hm_le : ∀ i : Fin n, m * rearrangedWeights q x i ≤ rearrangedWeights p x i := by
    intro i
    have h1 := (le_div_iff₀ (hq₀ (rearrangementPerm x i))).mp
      (ratioMin_le p q (rearrangementPerm x i))
    simpa [rearrangedWeights] using h1
  refine le_min ?_ ?_
  · rw [le_inf'_iff]
    intro i _
    have hq_pos : 0 < ∑ j ∈ Finset.Iic i, rearrangedWeights q x j :=
      sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
    rw [prefixWeightRatio, le_div_iff₀ hq_pos, mul_sum]
    exact sum_le_sum fun j _ ↦ hm_le j
  · rw [le_inf'_iff]
    intro i _
    have hq_pos : 0 < ∑ j ∈ Finset.Ici i, rearrangedWeights q x j :=
      sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Ici.mpr le_rfl⟩
    rw [suffixWeightRatio, le_div_iff₀ hq_pos, mul_sum]
    exact sum_le_sum fun j _ ↦ hm_le j

/-- General inequality `M* ≤ M` between the rearranged prefix/suffix maximum ratio and the
unpermuted maximum ratio when `q_i > 0`. -/
theorem rearrangedMaxRatio_le_ratioMax {n : ℕ} [NeZero n] {p q x : Fin n → ℝ}
    (hq₀ : ∀ i, 0 < q i) :
    rearrangedMaxRatio p q x ≤ ratioMax p q := by
  set M : ℝ := ratioMax p q
  have hM_ge : ∀ i : Fin n, rearrangedWeights p x i ≤ M * rearrangedWeights q x i := by
    intro i
    have h1 := (div_le_iff₀ (hq₀ (rearrangementPerm x i))).mp
      (le_ratioMax p q (rearrangementPerm x i))
    simpa [rearrangedWeights] using h1
  refine max_le ?_ ?_
  · rw [sup'_le_iff]
    intro i _
    have hq_pos : 0 < ∑ j ∈ Finset.Iic i, rearrangedWeights q x j :=
      sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
    rw [prefixWeightRatio, div_le_iff₀ hq_pos, mul_sum]
    exact sum_le_sum fun j _ ↦ hM_ge j
  · rw [sup'_le_iff]
    intro i _
    have hq_pos : 0 < ∑ j ∈ Finset.Ici i, rearrangedWeights q x j :=
      sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Ici.mpr le_rfl⟩
    rw [suffixWeightRatio, div_le_iff₀ hq_pos, mul_sum]
    exact sum_le_sum fun j _ ↦ hM_ge j

/-- Sharp characterization of strict lower refinement in Remark 1:
`m < m*` holds if and only if `n ≥ 2` and the minimum ratio `m` is attained at neither
rearranged endpoint `0` nor `n - 1`. -/
theorem ratioMin_lt_rearrangedMinRatio_iff {n : ℕ} [NeZero n] {p q x : Fin n → ℝ}
    (hq₀ : ∀ i, 0 < q i) :
    ratioMin p q < rearrangedMinRatio p q x ↔
      2 ≤ n ∧
        ratioMin p q < rearrangedWeights p x ⟨0, NeZero.pos n⟩ /
          rearrangedWeights q x ⟨0, NeZero.pos n⟩ ∧
        ratioMin p q < rearrangedWeights p x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
          rearrangedWeights q x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  set m : ℝ := ratioMin p q
  set pbar := rearrangedWeights p x
  set qbar := rearrangedWeights q x
  set ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hm_le : ∀ j : Fin n, m * qbar j ≤ pbar j := fun j ↦
    (le_div_iff₀ (hq₀ _)).mp (ratioMin_le p q _)
  constructor
  · intro hlt
    have h0 : m < pbar ⟨0, NeZero.pos n⟩ / qbar ⟨0, NeZero.pos n⟩ := by
      have hp0 := hlt.trans_le (rearrangedMinRatio_le_prefix p q x (0 : Fin n))
      have hset : Finset.Iic (0 : Fin n) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_zero]
        omega
      simpa [prefixWeightRatio, hset, pbar, qbar] using hp0
    have hlast : m < pbar ilast / qbar ilast := by
      have hsl := hlt.trans_le (rearrangedMinRatio_le_suffix p q x ilast)
      have hset : Finset.Ici ilast = {ilast} := by
        ext j
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, ilast]
        have := j.2
        have := NeZero.pos n
        omega
      simpa [suffixWeightRatio, hset, pbar, qbar] using hsl
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have hp0 : rearrangementPerm x 0 = 0 := Subsingleton.elim _ _
      have h0_eq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      have hge0 : p 0 / q 0 ≤ m := le_ratioMin fun j ↦ by fin_cases j; exact le_rfl
      simp only [pbar, qbar, rearrangedWeights, Function.comp_apply, h0_eq, hp0] at h0
      exact False.elim (lt_irrefl _ (h0.trans_le hge0))
    exact ⟨hn2, h0, hlast⟩
  · rintro ⟨_, h0, hlast⟩
    have hm_lt0 : m * qbar ⟨0, NeZero.pos n⟩ < pbar ⟨0, NeZero.pos n⟩ :=
      (lt_div_iff₀ (hq₀ _)).mp h0
    have hm_lt_last : m * qbar ilast < pbar ilast :=
      (lt_div_iff₀ (hq₀ _)).mp hlast
    rw [rearrangedMinRatio, lt_min_iff]
    constructor
    · rw [lt_inf'_iff]
      intro i _
      have hq_pos : 0 < ∑ j ∈ Finset.Iic i, qbar j :=
        sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
      rw [prefixWeightRatio, lt_div_iff₀ hq_pos, mul_sum]
      exact sum_lt_sum (fun j _ ↦ hm_le j)
        ⟨⟨0, NeZero.pos n⟩, Finset.mem_Iic.mpr (Fin.zero_le i), hm_lt0⟩
    · rw [lt_inf'_iff]
      intro i _
      have hq_pos : 0 < ∑ j ∈ Finset.Ici i, qbar j :=
        sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Ici.mpr le_rfl⟩
      rw [suffixWeightRatio, lt_div_iff₀ hq_pos, mul_sum]
      have hle_last : i ≤ ilast := by
        simp only [Fin.le_def, ilast]
        have := i.2
        omega
      exact sum_lt_sum (fun j _ ↦ hm_le j) ⟨ilast, Finset.mem_Ici.mpr hle_last, hm_lt_last⟩

/-- Sharp characterization of strict upper refinement in Remark 1:
`M* < M` holds if and only if `n ≥ 2` and the maximum ratio `M` is attained at neither
rearranged endpoint `0` nor `n - 1`. -/
theorem rearrangedMaxRatio_lt_ratioMax_iff {n : ℕ} [NeZero n] {p q x : Fin n → ℝ}
    (hq₀ : ∀ i, 0 < q i) :
    rearrangedMaxRatio p q x < ratioMax p q ↔
      2 ≤ n ∧
        rearrangedWeights p x ⟨0, NeZero.pos n⟩ /
          rearrangedWeights q x ⟨0, NeZero.pos n⟩ < ratioMax p q ∧
        rearrangedWeights p x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ /
          rearrangedWeights q x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < ratioMax p q := by
  set M : ℝ := ratioMax p q
  set pbar := rearrangedWeights p x
  set qbar := rearrangedWeights q x
  set ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hM_ge : ∀ j : Fin n, pbar j ≤ M * qbar j := fun j ↦
    (div_le_iff₀ (hq₀ _)).mp (le_ratioMax p q _)
  constructor
  · intro hlt
    have h0 : pbar ⟨0, NeZero.pos n⟩ / qbar ⟨0, NeZero.pos n⟩ < M := by
      have hp0 := (prefix_le_rearrangedMaxRatio p q x (0 : Fin n)).trans_lt hlt
      have hset : Finset.Iic (0 : Fin n) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_zero]
        omega
      simpa [prefixWeightRatio, hset, pbar, qbar] using hp0
    have hlast : pbar ilast / qbar ilast < M := by
      have hsl := (suffix_le_rearrangedMaxRatio p q x ilast).trans_lt hlt
      have hset : Finset.Ici ilast = {ilast} := by
        ext j
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, ilast]
        have := j.2
        have := NeZero.pos n
        omega
      simpa [suffixWeightRatio, hset, pbar, qbar] using hsl
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have hp0 : rearrangementPerm x 0 = 0 := Subsingleton.elim _ _
      have h0_eq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      have hle0 : M ≤ p 0 / q 0 := ratioMax_le fun j ↦ by fin_cases j; exact le_rfl
      simp only [pbar, qbar, rearrangedWeights, Function.comp_apply, h0_eq, hp0] at h0
      exact False.elim (lt_irrefl _ (hle0.trans_lt h0))
    exact ⟨hn2, h0, hlast⟩
  · rintro ⟨_, h0, hlast⟩
    have hM_gt0 : pbar ⟨0, NeZero.pos n⟩ < M * qbar ⟨0, NeZero.pos n⟩ :=
      (div_lt_iff₀ (hq₀ _)).mp h0
    have hM_gt_last : pbar ilast < M * qbar ilast :=
      (div_lt_iff₀ (hq₀ _)).mp hlast
    rw [rearrangedMaxRatio, max_lt_iff]
    constructor
    · rw [sup'_lt_iff]
      intro i _
      have hq_pos : 0 < ∑ j ∈ Finset.Iic i, qbar j :=
        sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
      rw [prefixWeightRatio, div_lt_iff₀ hq_pos, mul_sum]
      exact sum_lt_sum (fun j _ ↦ hM_ge j)
        ⟨⟨0, NeZero.pos n⟩, Finset.mem_Iic.mpr (Fin.zero_le i), hM_gt0⟩
    · rw [sup'_lt_iff]
      intro i _
      have hq_pos : 0 < ∑ j ∈ Finset.Ici i, qbar j :=
        sum_pos (fun j _ ↦ hq₀ _) ⟨i, Finset.mem_Ici.mpr le_rfl⟩
      rw [suffixWeightRatio, div_lt_iff₀ hq_pos, mul_sum]
      have hle_last : i ≤ ilast := by
        simp only [Fin.le_def, ilast]
        have := i.2
        omega
      exact sum_lt_sum (fun j _ ↦ hM_ge j) ⟨ilast, Finset.mem_Ici.mpr hle_last, hM_gt_last⟩

/-- Counterexample to Remark 1: for `x = (1, 2, 3)`, `p = (1/6, 1/2, 1/3)`,
and `q = (1/3, 1/3, 1/3)`, the maximum ratio `M = 3/2` is attained at the interior index `1`,
yet `m* = m = 1/2` (so `m* > m` fails); and for `p' = (1/6, 1/6, 2/3)`, the minimum ratio
`m = 1/2` is attained at the interior index `1` as well as index `0`, yet `m* = m = 1/2`. -/
theorem remark1_counterexample :
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let p : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 3]
    let p' : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
    let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 < q i) ∧ ∑ i, p i = 1 ∧ ∑ i, q i = 1 ∧
      ratioMax p q = rearrangedWeights p x 1 / rearrangedWeights q x 1 ∧
      rearrangedMinRatio p q x = ratioMin p q ∧
      (∀ i, 0 ≤ p' i) ∧ ∑ i, p' i = 1 ∧
      ratioMin p' q = rearrangedWeights p' x 1 / rearrangedWeights q x 1 ∧
      rearrangedMinRatio p' q x = ratioMin p' q := by
  intro x p p' q
  have hx_strict : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ ; norm_num
  have hperm : rearrangementPerm x = 1 := by
    have hmono : Monotone (rearrangementPerm x) := by
      intro i j hij
      exact hx_strict.le_iff_le.mp (monotone_sortedPoints x hij)
    have h01 : (rearrangementPerm x 0).1 < (rearrangementPerm x 1).1 :=
      lt_of_le_of_ne (hmono (by decide : (0 : Fin 3) ≤ 1))
        (Fin.val_ne_of_ne ((rearrangementPerm x).injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    have h12 : (rearrangementPerm x 1).1 < (rearrangementPerm x 2).1 :=
      lt_of_le_of_ne (hmono (by decide : (1 : Fin 3) ≤ 2))
        (Fin.val_ne_of_ne ((rearrangementPerm x).injective.ne (by decide : (1 : Fin 3) ≠ 2)))
    have hlt0 := (rearrangementPerm x 0).2
    have hlt2 := (rearrangementPerm x 2).2
    have h00 : (rearrangementPerm x 0).1 = 0 := by omega
    have h11 : (rearrangementPerm x 1).1 = 1 := by omega
    have h22 : (rearrangementPerm x 2).1 = 2 := by omega
    ext i
    fin_cases i
    · simpa using h00
    · simpa using h11
    · simpa using h22
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> simp [p]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> simp [q]
  have hp_sum : ∑ i, p i = 1 := by simp [Fin.sum_univ_three, p]; norm_num
  have hq_sum : ∑ i, q i = 1 := by simp [Fin.sum_univ_three, q]; norm_num
  have hp'_nonneg : ∀ i, 0 ≤ p' i := fun i ↦ by fin_cases i <;> simp [p'] ; norm_num
  have hp'_sum : ∑ i, p' i = 1 := by simp [Fin.sum_univ_three, p']; norm_num
  have hm_p : ratioMin p q = 1 / 2 := by
    apply le_antisymm
    · exact (ratioMin_le p q 0).trans_eq (by simp [p, q]; norm_num)
    · exact le_ratioMin fun i ↦ by fin_cases i <;> simp [p, q] <;> norm_num
  have hM_p : ratioMax p q = 3 / 2 := by
    apply le_antisymm
    · exact ratioMax_le fun i ↦ by fin_cases i <;> simp [p, q] <;> norm_num
    · exact (by simp [p, q]; norm_num : (3 / 2 : ℝ) ≤ p 1 / q 1).trans (le_ratioMax p q 1)
  have hmStar_p : rearrangedMinRatio p q x = 1 / 2 := by
    apply le_antisymm
    · have h0 := rearrangedMinRatio_le_prefix p q x 0
      have hset : Finset.Iic (0 : Fin 3) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff]
        omega
      simp only [prefixWeightRatio, hset, sum_singleton, rearrangedWeights, Function.comp_apply,
        hperm, Equiv.Perm.coe_one, id_eq, p, q, Matrix.cons_val_zero] at h0
      linarith
    · rw [← hm_p]
      exact ratioMin_le_rearrangedMinRatio hq_pos
  have hm_p' : ratioMin p' q = 1 / 2 := by
    apply le_antisymm
    · exact (ratioMin_le p' q 1).trans_eq (by simp [p', q]; norm_num)
    · exact le_ratioMin fun i ↦ by fin_cases i <;> simp [p', q] <;> norm_num
  have hmStar_p' : rearrangedMinRatio p' q x = 1 / 2 := by
    apply le_antisymm
    · have h0 := rearrangedMinRatio_le_prefix p' q x 0
      have hset : Finset.Iic (0 : Fin 3) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff]
        omega
      simp only [prefixWeightRatio, hset, sum_singleton, rearrangedWeights, Function.comp_apply,
        hperm, Equiv.Perm.coe_one, id_eq, p', q, Matrix.cons_val_zero] at h0
      linarith
    · rw [← hm_p']
      exact ratioMin_le_rearrangedMinRatio hq_pos
  refine ⟨hp_nonneg, hq_pos, hp_sum, hq_sum, ?_, ?_, hp'_nonneg, hp'_sum, ?_, ?_⟩
  · rw [hM_p]
    simp [rearrangedWeights, hperm, p, q]
    norm_num
  · rw [hmStar_p, hm_p]
  · rw [hm_p']
    simp [rearrangedWeights, hperm, p', q]
    norm_num
  · rw [hmStar_p', hm_p']

end Theorem2

end Papers.arxiv_2405_15681
