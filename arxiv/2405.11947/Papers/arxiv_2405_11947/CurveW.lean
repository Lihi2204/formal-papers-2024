module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub Aliyev, "The extremal values of the
   ratio of differences of power mean, arithmetic mean, and geometric mean", arXiv:2405.11947,
   https://arxiv.org/abs/2405.11947, DOI: https://doi.org/10.1007/s00009-025-02937-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11947.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate Map `s` and Auxiliary Factors `U, V, W` (`arXiv:2405.11947`)

Formalizes Section 3's coordinate reparametrization `s(x) = x / (1 - (n - 1) x)` (with inverse
`sInv`), the auxiliary factors `U(s)`, `V(s)`, and `W(x) = wS n r (s(x))`, and their continuity,
limits, `r = 2` formula, and monotonicity trichotomies for *The extremal values of the ratio of
differences of power mean, arithmetic mean, and geometric mean* (`arXiv:2405.11947`,
`impan-article-2020Train.tex`). All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_11947.sInv`, `sMap_strictMonoOn_Ioo`, `sMap_sInv`, `sInv_sMap`:
  properties, limits, and inverse of `s(x) = x / (1 - (n - 1) x)`.
- `Papers.arxiv_2405_11947.wS`, `uFun_strictAnti`, `uFun_strictMono`, `vFun_strictMono`,
  `vFun_strictAnti`, `hasDerivAt_uFun_one`, `hasDerivAt_wS_one`: monotonicity and center
  derivatives of `U`, `V`, and `W`.
- `Papers.arxiv_2405_11947.wS_trichotomy_lt_two`, `wS_trichotomy_neg`, `wS_trichotomy_gt_two`,
  `wS_two_eq`, `wS_strictMonoOn_two`, `continuousOn_wS`, `continuousOn_wFun`,
  `tendsto_wS_zero_of_lt_one`, `tendsto_wS_zero_of_gt_one`, `tendsto_wS_atTop_of_neg`,
  `tendsto_wS_atTop_of_gt_one`: monotonicity trichotomies, continuity, limits, and `r = 2` formula
  for `wS` and `wFun`.

## Source correspondence

- `impan-article-2020Train.tex`, Section 3 (lines 323–426).

## Formalization Notes

None.
-/

public section

open Filter PaperLib Set
open scoped Topology

namespace Papers.arxiv_2405_11947

/-! ### 1. Properties and inverse of `sMap n` -/

/-- Positivity of `1 - ((n : ℝ) - 1) * x` for `x < (n - 1)⁻¹` (`1 < n`). -/
theorem one_sub_mul_pos {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x < ((n : ℝ) - 1)⁻¹) :
    0 < 1 - ((n : ℝ) - 1) * x := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hmul : ((n : ℝ) - 1) * x < 1 := by
    calc ((n : ℝ) - 1) * x < ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ := mul_lt_mul_of_pos_left hx hn1
      _ = 1 := mul_inv_cancel₀ hn1.ne'
  linarith

/-- Membership `(n : ℝ)⁻¹ ∈ (0, (n - 1)⁻¹)` when `1 < n`. -/
theorem inv_mem_Ioo {n : ℕ} (hn : 1 < n) :
    (n : ℝ)⁻¹ ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  exact ⟨inv_pos.mpr hn_pos, (inv_lt_inv₀ hn_pos hn1).mpr (by linarith)⟩

/-- Identity `1 - (n - 1) * n⁻¹ = n⁻¹` when `1 < n`. -/
theorem one_sub_mul_inv {n : ℕ} (hn : 1 < n) :
    1 - ((n : ℝ) - 1) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

/-- Positivity of `sMap n x` on `(0, (n - 1)⁻¹)` when `1 < n`. -/
theorem sMap_pos {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    0 < sMap n x := by
  rw [sMap_apply]
  exact div_pos hx.1 (one_sub_mul_pos hn hx.2)

private lemma hasDerivAt_one_sub_mul (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - ((n : ℝ) - 1) * t) (-((n : ℝ) - 1)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 - ((n : ℝ) - 1) * t) (0 - ((n : ℝ) - 1) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul ((n : ℝ) - 1))
  exact h.congr_deriv (by ring)

/-- Derivative of `sMap n` at any `x` with `1 - ((n : ℝ) - 1) * x ≠ 0`. -/
theorem hasDerivAt_sMap {n : ℕ} {x : ℝ} (hx : 1 - ((n : ℝ) - 1) * x ≠ 0) :
    HasDerivAt (sMap n) (1 / (1 - ((n : ℝ) - 1) * x) ^ 2) x := by
  rw [sMap_def]
  have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id' x
  refine (hnum.fun_div (hasDerivAt_one_sub_mul n x) hx).congr_deriv ?_
  field_simp [hx]
  ring

/-- `sMap n` is strictly increasing on `[0, (n - 1)⁻¹)` when `1 < n`. -/
theorem sMap_strictMonoOn_Ico {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (sMap n) (Set.Ico 0 ((n : ℝ) - 1)⁻¹) := by
  intro x hx y hy hxy
  have hdx : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  have hdy : 0 < 1 - ((n : ℝ) - 1) * y := one_sub_mul_pos hn hy.2
  rw [sMap_apply, sMap_apply, ← sub_pos]
  have heq : y / (1 - ((n : ℝ) - 1) * y) - x / (1 - ((n : ℝ) - 1) * x) =
      (y - x) / ((1 - ((n : ℝ) - 1) * y) * (1 - ((n : ℝ) - 1) * x)) := by
    rw [div_sub_div _ _ hdy.ne' hdx.ne']
    congr 1
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hxy) (mul_pos hdy hdx)

/-- `sMap n` is strictly increasing on `(0, (n - 1)⁻¹)` when `1 < n`. -/
theorem sMap_strictMonoOn_Ioo {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (sMap n) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :=
  (sMap_strictMonoOn_Ico hn).mono Set.Ioo_subset_Ico_self

/-- Characterization `sMap n x < 1 ↔ x < n⁻¹` on `[0, (n - 1)⁻¹)`. -/
theorem sMap_lt_one_iff {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : x ∈ Set.Ico 0 ((n : ℝ) - 1)⁻¹) :
    sMap n x < 1 ↔ x < (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  rw [sMap_apply, div_lt_one hden]
  constructor
  · intro h
    rw [← one_div, lt_div_iff₀ hn_pos]
    linarith
  · intro h
    have hnx : (n : ℝ) * x < 1 := by
      calc (n : ℝ) * x < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left h hn_pos
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    linarith

/-- Characterization `1 < sMap n x ↔ n⁻¹ < x` on `[0, (n - 1)⁻¹)`. -/
theorem sMap_gt_one_iff {n : ℕ} (hn : 1 < n) {x : ℝ}
    (hx : x ∈ Set.Ico 0 ((n : ℝ) - 1)⁻¹) :
    1 < sMap n x ↔ (n : ℝ)⁻¹ < x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 1 - ((n : ℝ) - 1) * x := one_sub_mul_pos hn hx.2
  rw [sMap_apply, one_lt_div hden]
  constructor
  · intro h
    have hnx : 1 < (n : ℝ) * x := by linarith
    calc (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ < (n : ℝ)⁻¹ * ((n : ℝ) * x) := mul_lt_mul_of_pos_left hnx (inv_pos.mpr hn_pos)
      _ = x := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  · intro h
    have hnx : 1 < (n : ℝ) * x := by
      calc 1 = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
        _ < (n : ℝ) * x := mul_lt_mul_of_pos_left h hn_pos
    linarith

/-- Inverse coordinate map `sInv n s = s / (1 + (n - 1) * s)` mapping `(0, ∞)` onto
`(0, (n - 1)⁻¹)`. -/
noncomputable def sInv (n : ℕ) (s : ℝ) : ℝ :=
  s / (1 + ((n : ℝ) - 1) * s)

/-- Unfolding equation for `sInv`. -/
theorem sInv_def (n : ℕ) :
    sInv n = fun s ↦ s / (1 + ((n : ℝ) - 1) * s) := by
  ext s
  rw [sInv]

/-- Pointwise evaluation formula for `sInv`. -/
@[simp]
theorem sInv_apply (n : ℕ) (s : ℝ) :
    sInv n s = s / (1 + ((n : ℝ) - 1) * s) := by
  rw [sInv]

/-- Value of `sInv` at `1`. -/
theorem sInv_one {n : ℕ} (hn : 0 < n) : sInv n 1 = (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sInv_apply]
  field_simp [hn0]
  ring

/-- `sInv n` maps `(0, ∞)` into `(0, (n - 1)⁻¹)` when `1 < n`. -/
theorem sInv_mem_Ioo {n : ℕ} (hn : 1 < n) {s : ℝ} (hs : 0 < s) :
    sInv n s ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hden : 0 < 1 + ((n : ℝ) - 1) * s := by positivity
  rw [sInv_apply]
  refine ⟨div_pos hs hden, ?_⟩
  rw [div_lt_iff₀ hden, ← sub_pos]
  have heq : ((n : ℝ) - 1)⁻¹ * (1 + ((n : ℝ) - 1) * s) - s = ((n : ℝ) - 1)⁻¹ := by
    field_simp [hn1.ne']
    ring
  rw [heq]
  exact inv_pos.mpr hn1

/-- Left inverse identity `sMap n (sInv n s) = s` for `s ∈ [0, ∞)` (`1 < n`). -/
theorem sMap_sInv {n : ℕ} (hn : 1 < n) {s : ℝ} (hs : 0 ≤ s) :
    sMap n (sInv n s) = s := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hden : 1 + ((n : ℝ) - 1) * s ≠ 0 := by positivity
  rw [sMap_apply, sInv_apply]
  have h1 : 1 - ((n : ℝ) - 1) * (s / (1 + ((n : ℝ) - 1) * s)) =
      1 / (1 + ((n : ℝ) - 1) * s) := by
    field_simp [hden]
    ring
  rw [h1, div_div_div_cancel_right₀ hden, div_one]

/-- Right inverse identity `sInv n (sMap n x) = x` on `[0, (n - 1)⁻¹)` (`1 < n`). -/
theorem sInv_sMap {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : x < ((n : ℝ) - 1)⁻¹) :
    sInv n (sMap n x) = x := by
  have hden : 1 - ((n : ℝ) - 1) * x ≠ 0 := (one_sub_mul_pos hn hx).ne'
  rw [sInv_apply, sMap_apply]
  have h1 : 1 + ((n : ℝ) - 1) * (x / (1 - ((n : ℝ) - 1) * x)) =
      1 / (1 - ((n : ℝ) - 1) * x) := by
    field_simp [hden]
    ring
  rw [h1, div_div_div_cancel_right₀ hden, div_one]

/-- `sInv n` is strictly increasing on `[0, ∞)` when `1 < n`. -/
theorem sInv_strictMonoOn {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (sInv n) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hd₁ : 0 < 1 + ((n : ℝ) - 1) * s₁ := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    have hle := Set.mem_Ici.mp hs₁
    nlinarith
  have hd₂ : 0 < 1 + ((n : ℝ) - 1) * s₂ := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    have hle := Set.mem_Ici.mp hs₂
    nlinarith
  rw [sInv_apply, sInv_apply, ← sub_pos]
  have heq : s₂ / (1 + ((n : ℝ) - 1) * s₂) - s₁ / (1 + ((n : ℝ) - 1) * s₁) =
      (s₂ - s₁) / ((1 + ((n : ℝ) - 1) * s₂) * (1 + ((n : ℝ) - 1) * s₁)) := by
    rw [div_sub_div _ _ hd₂.ne' hd₁.ne']
    congr 1
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hlt) (mul_pos hd₂ hd₁)

/-- Right-hand limit `sMap n x → 0` within `(0, ∞)` as `x → 0⁺` (`1 < n`). -/
theorem tendsto_sMap_zero {n : ℕ} (hn : 1 < n) :
    Tendsto (sMap n) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : ContinuousAt (sMap n) 0 := by
    rw [sMap_def]
    exact continuousAt_id.div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [sMap_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
      linarith
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hn1)] with x hx
    exact sMap_pos hn hx

/-- Left-hand limit `sMap n x → +∞` as `x → ((n - 1)⁻¹)⁻` when `1 < n`. -/
theorem tendsto_sMap_inv_sub_one {n : ℕ} (hn : 1 < n) :
    Tendsto (sMap n) (𝓝[<] ((n : ℝ) - 1)⁻¹) atTop := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hnum : Tendsto (fun x : ℝ ↦ x) (𝓝[<] ((n : ℝ) - 1)⁻¹) (𝓝 ((n : ℝ) - 1)⁻¹) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun x : ℝ ↦ 1 - ((n : ℝ) - 1) * x)
      (𝓝[<] ((n : ℝ) - 1)⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : (1 : ℝ) - ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ = 0 := by
        rw [mul_inv_cancel₀ hn1.ne', sub_self]
      rw [← h1]
      exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact one_sub_mul_pos hn hx
  have hinv : Tendsto (fun x : ℝ ↦ (1 - ((n : ℝ) - 1) * x)⁻¹)
      (𝓝[<] ((n : ℝ) - 1)⁻¹) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden0
  simpa only [sMap_def, div_eq_mul_inv] using hnum.pos_mul_atTop (inv_pos.mpr hn1) hinv

/-! ### 2. Reparametrized factor `wS`, positivity, and monotonicity of `U` and `V` -/

/-- Factor `W` expressed as a function of `s = s(x)`: `wS n r s = U_r(s) * V_{n,r}(s)`. -/
noncomputable def wS (n : ℕ) (r s : ℝ) : ℝ :=
  uFun r s * vFun n r s

/-- Unfolding equation for `wS`. -/
theorem wS_def (n : ℕ) (r : ℝ) :
    wS n r = fun s ↦ uFun r s * vFun n r s := by
  ext s
  rw [wS]

/-- Pointwise evaluation formula for `wS`. -/
@[simp]
theorem wS_apply (n : ℕ) (r s : ℝ) :
    wS n r s = uFun r s * vFun n r s := by
  rw [wS]

/-- Compatibility `wS n r (sMap n x) = wFun n r x`. -/
theorem wS_sMap (n : ℕ) (r x : ℝ) :
    wS n r (sMap n x) = wFun n r x := by
  rw [wS_apply, wFun_apply]

/-- Value of `wS` at `s = 1`. -/
theorem wS_one {n : ℕ} (hn : 0 < n) (r : ℝ) : wS n r 1 = 1 := by
  rw [wS_apply, uFun_one, vFun_one hn, mul_one]

private lemma one_sub_one_div_ne_zero {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (1 - 1 / r : ℝ) ≠ 0 := by
  intro h
  have h1 : 1 / r = 1 := by linarith
  exact hr1 (by rw [div_eq_one_iff_eq hr0] at h1; exact h1.symm)

/-- Positivity of `uFun r s` on `(0, ∞)` when `r ≠ 0, 1`. -/
theorem uFun_pos {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {s : ℝ} (hs : 0 < s) :
    0 < uFun r s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [uFun_one]; exact one_pos
  · rw [uFun_of_ne_one r hs1]
    have hp_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
    set p : ℝ := 1 - 1 / r
    have hmvt : ∀ {a b : ℝ}, 0 < a → a < b → (s = a ∨ s = b) →
        0 < (b ^ p - a ^ p) / (p * (b - a)) := fun {a b} ha hab _ ↦ by
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) hab
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht.1).ne')
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
      have heq : (b ^ p - a ^ p) / (p * (b - a)) = ξ ^ (p - 1) := by
        field_simp [hp_ne, sub_ne_zero.mpr hab.ne'] at hsl ⊢
        linarith
      rw [heq]
      exact Real.rpow_pos_of_pos (ha.trans hξ.1) _
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have := hmvt hs hlt (Or.inl rfl)
      rw [Real.one_rpow, ← neg_sub (s ^ p) 1, ← neg_sub s 1, mul_neg, neg_div_neg_eq] at this
      exact this
    · simpa only [Real.one_rpow] using hmvt one_pos hgt (Or.inr rfl)

/-- Positivity of `vFun n r s` on `(0, ∞)` when `1 < n`. -/
theorem vFun_pos {n : ℕ} (hn : 1 < n) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < vFun n r s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [vFun_apply]
  exact div_pos (add_pos (mul_pos hn1 (Real.rpow_pos_of_pos hs _)) one_pos) hn_pos

/-- Positivity of `wS n r s` on `(0, ∞)` when `1 < n` and `r ≠ 0, 1`. -/
theorem wS_pos {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {s : ℝ} (hs : 0 < s) :
    0 < wS n r s := by
  rw [wS_apply]
  exact mul_pos (uFun_pos hr0 hr1 hs) (vFun_pos hn r hs)

/-- Positivity of `wFun n r x` on `(0, (n - 1)⁻¹)` when `1 < n` and `r ≠ 0, 1`. -/
theorem wFun_pos {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 ((n : ℝ) - 1)⁻¹) :
    0 < wFun n r x := by
  rw [← wS_sMap]
  exact wS_pos hn hr0 hr1 (sMap_pos hn hx)

/-- Strict monotonicity of `vFun n r` on `[0, ∞)` when `1 < n` and `0 < r`. -/
theorem vFun_strictMono {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (vFun n r) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ _ hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [vFun_apply, vFun_apply]
  refine div_lt_div_of_pos_right ?_ hn_pos
  have hrp := Real.rpow_lt_rpow hs₁ hlt (one_div_pos.mpr hr)
  nlinarith

/-- Strict antitone monotonicity of `vFun n r` on `(0, ∞)` when `1 < n` and `r < 0`. -/
theorem vFun_strictAnti {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0) :
    StrictAntiOn (vFun n r) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ _ hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [vFun_apply, vFun_apply]
  refine div_lt_div_of_pos_right ?_ hn_pos
  have hrp := Real.rpow_lt_rpow_of_neg hs₁ hlt (one_div_neg.mpr hr)
  nlinarith

/-- Derivative of `vFun n r` on `(0, ∞)` (`0 < n`, `r ≠ 0`). -/
theorem hasDerivAt_vFun {n : ℕ} (hn : 0 < n) {r : ℝ} (hr0 : r ≠ 0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (vFun n r) ((((n : ℝ) - 1) / ((n : ℝ) * r)) * s ^ (1 / r - 1)) s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [vFun_def]
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r)) ((1 / r) * s ^ (1 / r - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  refine ((((hrp.const_mul ((n : ℝ) - 1)).add_const 1).div_const (n : ℝ))).congr_deriv ?_
  field_simp [hr0, hn_pos.ne']

private lemma tendsto_rpow_sub_linear_div_sq (p : ℝ) :
    Tendsto (fun s : ℝ ↦ (s ^ p - (1 + p * (s - 1))) / (s - 1) ^ 2)
      (𝓝[≠] 1) (𝓝 (p * (p - 1) / 2)) := by
  let N : ℝ → ℝ := fun t ↦ t ^ p - (1 + p * (t - 1))
  let N' : ℝ → ℝ := fun t ↦ p * (t ^ (p - 1) - 1)
  let D : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let D' : ℝ → ℝ := fun t ↦ 2 * (t - 1)
  have hN_d : ∀ᶠ t in 𝓝[≠] (1 : ℝ), HasDerivAt N (N' t) t := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with t ht
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl (Set.mem_Ioi.mp ht).ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + p * (u - 1)) p t :=
      (((hasDerivAt_id' t).sub_const 1).const_mul p).const_add 1 |>.congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by dsimp only [N']; ring)
  have hD_d : ∀ᶠ t in 𝓝[≠] (1 : ℝ), HasDerivAt D (D' t) t :=
    Eventually.of_forall fun t ↦
      (((hasDerivAt_id' t).sub_const 1).pow 2).congr_deriv (by dsimp only [D']; ring)
  have hD'_ne : ∀ᶠ t in 𝓝[≠] (1 : ℝ), D' t ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  have hN_lim : Tendsto N (𝓝[≠] 1) (𝓝 0) := by
    have hca : ContinuousAt N 1 :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).sub
        (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)))
    simpa [N] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hD_lim : Tendsto D (𝓝[≠] 1) (𝓝 0) := by
    have hca : ContinuousAt D 1 := ((continuous_id.sub continuous_const).pow 2).continuousAt
    simpa [D] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) (p - 1) 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun t : ℝ ↦ (t ^ (p - 1) - 1) / (t - 1)) (𝓝[≠] 1) (𝓝 (p - 1)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hpow).congr' (Eventually.of_forall fun t ↦ ?_)
    rw [slope_def_field, Real.one_rpow]
  have hdiv : Tendsto (fun t : ℝ ↦ N' t / D' t) (𝓝[≠] 1) (𝓝 (p * (p - 1) / 2)) := by
    rw [show p * (p - 1) / 2 = (p / 2) * (p - 1) by ring]
    refine (hslope.const_mul (p / 2)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    dsimp only [N', D']
    field_simp [sub_ne_zero.mpr ht]
  exact HasDerivAt.lhopital_zero_nhdsNE hN_d hD_d hD'_ne hN_lim hD_lim hdiv

/-- Derivative of `uFun r` at `s = 1` equals `-(1 / (2 * r))` (`r ≠ 0, 1`). -/
theorem hasDerivAt_uFun_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    HasDerivAt (uFun r) (-(1 / (2 * r))) 1 := by
  have hp_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
  have hlim := (tendsto_rpow_sub_linear_div_sq (1 - 1 / r)).const_mul (1 - 1 / r)⁻¹
  have hval : (1 - 1 / r)⁻¹ * ((1 - 1 / r) * ((1 - 1 / r) - 1) / 2) = -(1 / (2 * r)) := by
    field_simp [hr0, hp_ne]; ring
  rw [hval] at hlim
  refine hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
  rw [slope_def_field, uFun_one, uFun_of_ne_one r hs]
  field_simp [hp_ne, sub_ne_zero.mpr hs]
  ring

/-- Derivative of `wS n r` at `s = 1` equals `(n - 2) / (2 * n * r)` (`0 < n`, `r ≠ 0, 1`). -/
theorem hasDerivAt_wS_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    HasDerivAt (wS n r) (((n : ℝ) - 2) / (2 * (n : ℝ) * r)) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [wS_def]
  have hmul := (hasDerivAt_uFun_one hr0 hr1).fun_mul (hasDerivAt_vFun hn hr0 one_pos)
  refine hmul.congr_deriv ?_
  rw [uFun_one, vFun_one hn, Real.one_rpow, mul_one, one_mul]
  field_simp [hn_pos.ne', hr0]
  ring

private lemma uFun_mono_pieces {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (0 < r → StrictAntiOn (uFun r) (Set.Ioo 0 1) ∧ StrictAntiOn (uFun r) (Set.Ioi 1)) ∧
    (r < 0 → StrictMonoOn (uFun r) (Set.Ioo 0 1) ∧ StrictMonoOn (uFun r) (Set.Ioi 1)) := by
  have hp_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
  let f : ℝ → ℝ := fun s ↦ (s ^ (1 - 1 / r) - 1) / (1 - 1 / r)
  let g : ℝ → ℝ := fun s ↦ s - 1
  have hfc : ∀ a b : ℝ, 0 < a → ContinuousOn f (Set.Icc a b) := fun a b ha ↦
    ((continuousOn_id.rpow_const fun s hs ↦
      Or.inl (ha.trans_le (Set.mem_Icc.mp hs).1).ne').sub continuousOn_const).div_const _
  have hgc : ∀ a b : ℝ, ContinuousOn g (Set.Icc a b) := fun _ _ ↦
    (continuous_id.sub continuous_const).continuousOn
  have hf_d : ∀ {a b : ℝ}, 0 < a → DifferentiableOn ℝ f (Set.Ioo a b) := fun ha s hs ↦
    (((Real.hasDerivAt_rpow_const (p := 1 - 1 / r)
      (Or.inl (ha.trans hs.1).ne')).sub_const 1).div_const
      _).differentiableAt.differentiableWithinAt
  have hg_d : ∀ {a b : ℝ}, DifferentiableOn ℝ g (Set.Ioo a b) := fun s _ ↦
    ((hasDerivAt_id' s).sub_const 1).differentiableAt.differentiableWithinAt
  have hg_ne : ∀ {a b : ℝ}, ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0 := fun s _ ↦ by
    rw [((hasDerivAt_id' s).sub_const 1).deriv]; exact one_ne_zero
  have hdiv : ∀ s : ℝ, 0 < s → deriv f s / deriv g s = s ^ (-1 / r) := fun s hs ↦ by
    have hd : HasDerivAt f (s ^ (-1 / r)) s := by
      refine (((Real.hasDerivAt_rpow_const (p := 1 - 1 / r)
        (Or.inl hs.ne')).sub_const 1).div_const _).congr_deriv ?_
      rw [show (1 - 1 / r - 1 : ℝ) = -1 / r by ring]; field_simp [hp_ne]
    rw [hd.deriv, ((hasDerivAt_id' s).sub_const 1).deriv, div_one]
  have hfg : ∀ s : ℝ, s ≠ 1 → f s / g s = uFun r s := fun s hs ↦ by
    rw [uFun_of_ne_one r hs]; dsimp only [f, g]; rw [div_div]
  have hanti_of_div : ∀ (p : ℝ → ℝ), p 1 = 0 →
      (∀ a b : ℝ, 0 < a → ContinuousOn p (Set.Icc a b)) →
      (∀ {a b : ℝ}, 0 < a → DifferentiableOn ℝ p (Set.Ioo a b)) →
      (∀ a b : ℝ, 0 < a → ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, u < v →
        deriv p v / deriv g v < deriv p u / deriv g u) →
      StrictAntiOn (fun s ↦ p s / g s) (Set.Ioo 0 1) ∧
        StrictAntiOn (fun s ↦ p s / g s) (Set.Ioi 1) := fun p hp1 hpc hp_d hq ↦
    ⟨fun x hx y hy hxy ↦ Real.strictAntiOn_div_of_deriv_div_right (hpc (x / 2) 1 (half_pos hx.1))
        (hgc (x / 2) 1) (hp_d (half_pos hx.1)) hg_d hg_ne hp1 (by simp [g])
        (hq (x / 2) 1 (half_pos hx.1)) ⟨half_lt_self hx.1, hx.2⟩
        ⟨(half_lt_self hx.1).trans hxy, hy.2⟩ hxy,
     fun x hx y hy hxy ↦ Real.strictAntiOn_div_of_deriv_div (hpc 1 (y + 1) one_pos)
        (hgc 1 (y + 1)) (hp_d one_pos) hg_d hg_ne hp1 (by simp [g]) (hq 1 (y + 1) one_pos)
        ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ hxy⟩
  refine ⟨fun hr_pos ↦ ?_, fun hr_neg ↦ ?_⟩
  · have hA := hanti_of_div f (by simp [f]) hfc hf_d fun a b ha u hu v hv huv ↦ by
      rw [hdiv u (ha.trans hu.1), hdiv v (ha.trans hv.1)]
      exact Real.rpow_lt_rpow_of_neg (ha.trans hu.1) huv
        (by rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr hr_pos))
    exact ⟨fun x hx y hy hxy ↦ by
        rw [← hfg x hx.2.ne, ← hfg y hy.2.ne]; exact hA.1 hx hy hxy,
      fun x hx y hy hxy ↦ by
        rw [← hfg x (Set.mem_Ioi.mp hx).ne', ← hfg y (Set.mem_Ioi.mp hy).ne']
        exact hA.2 hx hy hxy⟩
  · have hA := hanti_of_div (fun s ↦ -f s) (by simp [f]) (fun a b ha ↦ (hfc a b ha).neg)
        (fun ha ↦ (hf_d ha).neg) fun a b ha u hu v hv huv ↦ by
      simp only [deriv.fun_neg, neg_div, neg_lt_neg_iff]
      rw [hdiv u (ha.trans hu.1), hdiv v (ha.trans hv.1)]
      exact Real.rpow_lt_rpow (ha.trans hu.1).le huv
        (by rw [neg_div]; exact neg_pos.mpr (one_div_neg.mpr hr_neg))
    exact ⟨fun x hx y hy hxy ↦ by
        rw [← hfg x hx.2.ne, ← hfg y hy.2.ne, ← neg_lt_neg_iff]
        simpa only [neg_div] using hA.1 hx hy hxy,
      fun x hx y hy hxy ↦ by
        rw [← hfg x (Set.mem_Ioi.mp hx).ne', ← hfg y (Set.mem_Ioi.mp hy).ne', ← neg_lt_neg_iff]
        simpa only [neg_div] using hA.2 hx hy hxy⟩

private lemma strictAntiOn_Ioi_of_split {f : ℝ → ℝ}
    (h1 : StrictAntiOn f (Set.Ioo 0 1)) (h2 : StrictAntiOn f (Set.Ioi 1))
    (hc : ContinuousAt f 1) : StrictAntiOn f (Set.Ioi 0) := by
  have hIoc : StrictAntiOn f (Set.Ioc 0 1) :=
    Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo h1 hc.continuousWithinAt
  have hIco : ∀ b : ℝ, 1 < b → StrictAntiOn f (Set.Ico 1 b) := fun b _ ↦
    Real.strictAntiOn_Ico_of_strictAntiOn_Ioo (h2.mono Set.Ioo_subset_Ioi_self)
      hc.continuousWithinAt
  intro x hx y hy hxy
  rcases le_or_gt y 1 with hy1 | hy1
  · exact hIoc ⟨hx, hxy.le.trans hy1⟩ ⟨hy, hy1⟩ hxy
  · rcases le_or_gt 1 x with hx1 | hx1
    · exact hIco (y + 1) (by linarith) ⟨hx1, by linarith⟩ ⟨hy1.le, by linarith⟩ hxy
    · exact (hIco (y + 1) (by linarith) ⟨le_rfl, by linarith⟩ ⟨hy1.le, by linarith⟩ hy1).trans
        (hIoc ⟨hx, hx1.le⟩ ⟨one_pos, le_rfl⟩ hx1)

private lemma strictMonoOn_Ioi_of_split {f : ℝ → ℝ}
    (h1 : StrictMonoOn f (Set.Ioo 0 1)) (h2 : StrictMonoOn f (Set.Ioi 1))
    (hc : ContinuousAt f 1) : StrictMonoOn f (Set.Ioi 0) := by
  have h_anti := strictAntiOn_Ioi_of_split (f := fun s ↦ -f s)
    (fun x hx y hy hxy ↦ neg_lt_neg (h1 hx hy hxy))
    (fun x hx y hy hxy ↦ neg_lt_neg (h2 hx hy hxy)) hc.neg
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (h_anti hx hy hxy)

private lemma strictMonoOn_Ioi_of_deriv_pos_ne_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hd : ∀ s : ℝ, 0 < s → s ≠ 1 → 0 < deriv f s) :
    StrictMonoOn f (Set.Ioi 0) := by
  refine strictMonoOn_Ioi_of_split ?_ ?_
    ((hcont 1 one_pos).continuousAt (isOpen_Ioi.mem_nhds one_pos))
  · exact strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (hcont.mono Set.Ioo_subset_Ioi_self)
      fun s hs ↦ by rw [interior_Ioo] at hs; exact hd s hs.1 hs.2.ne
  · exact strictMonoOn_of_deriv_pos (convex_Ioi 1) (hcont.mono (Set.Ioi_subset_Ioi zero_le_one))
      fun s hs ↦ by rw [interior_Ioi] at hs; exact hd s (one_pos.trans hs) hs.ne'

private lemma strictAntiOn_Ioi_of_deriv_neg_ne_one {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hd : ∀ s : ℝ, 0 < s → s ≠ 1 → deriv f s < 0) :
    StrictAntiOn f (Set.Ioi 0) := by
  refine strictAntiOn_Ioi_of_split ?_ ?_
    ((hcont 1 one_pos).continuousAt (isOpen_Ioi.mem_nhds one_pos))
  · exact strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (hcont.mono Set.Ioo_subset_Ioi_self)
      fun s hs ↦ by rw [interior_Ioo] at hs; exact hd s hs.1 hs.2.ne
  · exact strictAntiOn_of_deriv_neg (convex_Ioi 1) (hcont.mono (Set.Ioi_subset_Ioi zero_le_one))
      fun s hs ↦ by rw [interior_Ioi] at hs; exact hd s (one_pos.trans hs) hs.ne'

/-- Strict antitone monotonicity of `uFun r` on `(0, ∞)` when `0 < r` and `r ≠ 1`. -/
theorem uFun_strictAnti {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
    StrictAntiOn (uFun r) (Set.Ioi 0) :=
  let ⟨h1, h2⟩ := (uFun_mono_pieces hr0.ne' hr1).1 hr0
  strictAntiOn_Ioi_of_split h1 h2 (hasDerivAt_uFun_one hr0.ne' hr1).continuousAt

/-- Strict monotonicity of `uFun r` on `(0, ∞)` when `r < 0`. -/
theorem uFun_strictMono {r : ℝ} (hr : r < 0) :
    StrictMonoOn (uFun r) (Set.Ioi 0) :=
  let ⟨h1, h2⟩ := (uFun_mono_pieces hr.ne (by linarith)).2 hr
  strictMonoOn_Ioi_of_split h1 h2 (hasDerivAt_uFun_one hr.ne (by linarith)).continuousAt

private lemma strict_bernoulli {p s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    ((0 < p ∧ p < 1) → s ^ p < 1 + p * (s - 1)) ∧
    ((p < 0 ∨ 1 < p) → 1 + p * (s - 1) < s ^ p) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ p - (1 + p * (t - 1))
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').sub
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (p * (t ^ (p - 1) - 1)) t := fun t ht ↦ by
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + p * (u - 1)) p t :=
      (((hasDerivAt_id' t).sub_const 1).const_mul p).const_add 1 |>.congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hrp_lt : ∀ {t q : ℝ}, 0 < t → t < 1 →
      (q < 0 → 1 < t ^ q) ∧ (0 < q → t ^ q < 1) := fun {t q} ht0 ht1 ↦
    ⟨fun hq ↦ by
      rw [← neg_neg q, Real.rpow_neg ht0.le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos ht0 _)).mpr
        (Real.rpow_lt_one ht0.le ht1 (neg_pos.mpr hq)),
     fun hq ↦ Real.rpow_lt_one ht0.le ht1 hq⟩
  have hrp_gt : ∀ {t q : ℝ}, 1 < t →
      (q < 0 → t ^ q < 1) ∧ (0 < q → 1 < t ^ q) := fun {t q} ht1 ↦
    ⟨fun hq ↦ by
      rw [← neg_neg q, Real.rpow_neg (one_pos.trans ht1).le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ht1 (neg_pos.mpr hq)),
     fun hq ↦ Real.one_lt_rpow ht1 hq⟩
  have h_neg_of_pos_neg : (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv φ t) →
      (∀ t ∈ Set.Ioi (1 : ℝ), deriv φ t < 0) → φ s < 0 := fun hL hR ↦ by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have hM := strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
        (hφ_cont.mono Set.Ioc_subset_Ioi_self) fun t ht ↦ by rw [interior_Ioc] at ht; exact hL t ht
      simpa only [hφ1] using hM ⟨hs, hlt.le⟩ ⟨one_pos, le_rfl⟩ hlt
    · have hA := strictAntiOn_of_deriv_neg (convex_Ici 1)
        (hφ_cont.mono (Set.Ici_subset_Ioi.mpr one_pos))
        fun t ht ↦ by rw [interior_Ici] at ht; exact hR t ht
      simpa only [hφ1] using hA (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  have h_pos_of_neg_pos : (∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ t < 0) →
      (∀ t ∈ Set.Ioi (1 : ℝ), 0 < deriv φ t) → 0 < φ s := fun hL hR ↦ by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have hA := strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
        (hφ_cont.mono Set.Ioc_subset_Ioi_self) fun t ht ↦ by rw [interior_Ioc] at ht; exact hL t ht
      simpa only [hφ1] using hA ⟨hs, hlt.le⟩ ⟨one_pos, le_rfl⟩ hlt
    · have hM := strictMonoOn_of_deriv_pos (convex_Ici 1)
        (hφ_cont.mono (Set.Ici_subset_Ioi.mpr one_pos))
        fun t ht ↦ by rw [interior_Ici] at ht; exact hR t ht
      simpa only [hφ1] using hM (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  refine ⟨fun ⟨hp0, hp1⟩ ↦ sub_neg.mp (h_neg_of_pos_neg ?_ ?_),
    fun hp ↦ sub_pos.mp (h_pos_of_neg_pos ?_ ?_)⟩
  · intro t ht
    rw [(hφ_deriv t ht.1).deriv]
    exact mul_pos hp0 (sub_pos.mpr ((hrp_lt ht.1 ht.2).1 (by linarith)))
  · intro t ht
    rw [(hφ_deriv t (one_pos.trans ht)).deriv]
    exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr ((hrp_gt ht).1 (by linarith)))
  · intro t ht
    rw [(hφ_deriv t ht.1).deriv]
    rcases hp with hp_neg | hp_gt
    · exact mul_neg_of_neg_of_pos hp_neg (sub_pos.mpr ((hrp_lt ht.1 ht.2).1 (by linarith)))
    · exact mul_neg_of_pos_of_neg (zero_lt_one.trans hp_gt)
        (sub_neg.mpr ((hrp_lt ht.1 ht.2).2 (by linarith)))
  · intro t ht
    rw [(hφ_deriv t (one_pos.trans ht)).deriv]
    rcases hp with hp_neg | hp_gt
    · exact mul_pos_of_neg_of_neg hp_neg (sub_neg.mpr ((hrp_gt ht).1 (by linarith)))
    · exact mul_pos (zero_lt_one.trans hp_gt) (sub_pos.mpr ((hrp_gt ht).2 (by linarith)))

/-! ### 3. Monotonicity trichotomies of `wS` and crossing points `μ_1..μ_4` of `W` -/

private noncomputable def invU (r s : ℝ) : ℝ :=
  (uFun r s)⁻¹

private lemma invU_eq_of_ne_one {r s : ℝ} (hs1 : s ≠ 1) :
    invU r s = ((1 - 1 / r) * (s - 1)) / (s ^ (1 - 1 / r) - 1) := by
  rw [invU, uFun_of_ne_one r hs1, inv_div]

private lemma uFun_den_ne_zero {r s : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hs : 0 < s) (hs1 : s ≠ 1) :
    s ^ (1 - 1 / r) - 1 ≠ 0 := by
  have hu_ne : uFun r s ≠ 0 := (uFun_pos hr0 hr1 hs).ne'
  rw [uFun_of_ne_one r hs1] at hu_ne
  intro h
  rw [h, zero_div] at hu_ne
  exact hu_ne rfl

private lemma rpow_one_sub_eq_mul {a s : ℝ} (hs : 0 < s) :
    s ^ (1 - a) = s * s ^ (-a) := by
  calc s ^ (1 - a) = s ^ (1 + -a) := by rw [sub_eq_add_neg]
    _ = s ^ (1 : ℝ) * s ^ (-a) := Real.rpow_add hs _ _
    _ = s * s ^ (-a) := by rw [Real.rpow_one]

private lemma rpow_neg_mul_rpow {a s : ℝ} (hs : 0 < s) :
    s ^ (-a) * s ^ a = 1 := by
  rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]

private lemma hasDerivAt_invU_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    HasDerivAt (invU r) (1 / (2 * r)) 1 := by
  have h := (hasDerivAt_uFun_one hr0 hr1).inv (by rw [uFun_one]; exact one_ne_zero)
  refine h.congr_deriv ?_
  rw [uFun_one]
  ring

private lemma hasDerivAt_invU_ne_one {r s : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hs : 0 < s) (hs1 : s ≠ 1) :
    HasDerivAt (invU r)
      (((1 - 1 / r) *
        ((1 / r) * s ^ (1 - 1 / r) - 1 + (1 - 1 / r) * s ^ (-(1 / r)))) /
        (s ^ (1 - 1 / r) - 1) ^ 2) s := by
  have hden_ne : s ^ (1 - 1 / r) - 1 ≠ 0 := uFun_den_ne_zero hr0 hr1 hs hs1
  have hev : invU r =ᶠ[𝓝 s] fun t ↦ ((1 - 1 / r) * (t - 1)) / (t ^ (1 - 1 / r) - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with t ht
    exact invU_eq_of_ne_one ht
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 - 1 / r) * (t - 1)) (1 - 1 / r) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).sub_const 1).const_mul (1 - 1 / r)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ (1 - 1 / r) - 1)
      ((1 - 1 / r) * s ^ (-(1 / r))) s := by
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - 1 / r) (Or.inl hs.ne')).sub_const 1
    rwa [show 1 - 1 / r - 1 = -(1 / r) by ring] at hd
  refine ((hnum.fun_div hden hden_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rpow_one_sub_eq_mul hs]
  ring

private lemma bernoulli_sub_ne_zero {r s : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hs : 0 < s) (hs1 : s ≠ 1) :
    1 + (1 / r) * (s - 1) - s ^ (1 / r) ≠ 0 := by
  have hbern := strict_bernoulli (p := 1 / r) hs hs1
  rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
  · exact (sub_neg.mpr (hbern.2 (Or.inl (one_div_neg.mpr hr_neg)))).ne
  · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
    · exact (sub_neg.mpr (hbern.2 (Or.inr ((one_lt_div hr_pos).mpr hr_lt1)))).ne
    · exact (sub_pos.mpr (hbern.1 ⟨one_div_pos.mpr hr_pos, (div_lt_one hr_pos).mpr hr_gt1⟩)).ne'

private lemma deriv_invU_sign {r s : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hs : 0 < s) :
    (0 < r → 0 < deriv (invU r) s / invU r s) ∧
    (r < 0 → deriv (invU r) s / invU r s < 0) := by
  have hf2_pos : 0 < invU r s := inv_pos.mpr (uFun_pos hr0 hr1 hs)
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [(hasDerivAt_invU_one hr0 hr1).deriv]
    exact ⟨fun hr ↦ div_pos (div_pos one_pos (by linarith)) hf2_pos,
      fun hr ↦ div_neg_of_neg_of_pos (div_neg_of_pos_of_neg one_pos (by linarith)) hf2_pos⟩
  · rw [(hasDerivAt_invU_ne_one hr0 hr1 hs hs1).deriv]
    have hnum_fac : (1 / r) * s ^ (1 - 1 / r) - 1 + (1 - 1 / r) * s ^ (-(1 / r)) =
        s ^ (-(1 / r)) * (1 + (1 / r) * (s - 1) - s ^ (1 / r)) := by
      rw [rpow_one_sub_eq_mul (a := 1 / r) hs]
      have hsaa := rpow_neg_mul_rpow (a := 1 / r) hs
      calc (1 / r) * (s * s ^ (-(1 / r))) - 1 + (1 - 1 / r) * s ^ (-(1 / r))
          = (1 / r) * (s * s ^ (-(1 / r))) - s ^ (-(1 / r)) * s ^ (1 / r) +
              (1 - 1 / r) * s ^ (-(1 / r)) := by rw [hsaa]
        _ = s ^ (-(1 / r)) * (1 + (1 / r) * (s - 1) - s ^ (1 / r)) := by ring
    have hden_sq : 0 < (s ^ (1 - 1 / r) - 1) ^ 2 :=
      sq_pos_of_ne_zero (uFun_den_ne_zero hr0 hr1 hs hs1)
    have hsr : 0 < s ^ (-(1 / r)) := Real.rpow_pos_of_pos hs _
    have hbern := strict_bernoulli (p := 1 / r) hs hs1
    rw [hnum_fac]
    refine ⟨fun hr_pos ↦ div_pos (div_pos ?_ hden_sq) hf2_pos,
      fun hr_neg ↦ div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ hden_sq) hf2_pos⟩
    · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
      · have hb := hbern.2 (Or.inr ((one_lt_div hr_pos).mpr hr_lt1))
        exact mul_pos_of_neg_of_neg (by linarith [(one_lt_div hr_pos).mpr hr_lt1])
          (mul_neg_of_pos_of_neg hsr (by linarith))
      · have hb := hbern.1 ⟨one_div_pos.mpr hr_pos, (div_lt_one hr_pos).mpr hr_gt1⟩
        exact mul_pos (by linarith [(div_lt_one hr_pos).mpr hr_gt1]) (mul_pos hsr (by linarith))
    · have hb := hbern.2 (Or.inl (one_div_neg.mpr hr_neg))
      exact mul_neg_of_pos_of_neg (by linarith [one_div_neg.mpr hr_neg])
        (mul_neg_of_pos_of_neg hsr (by linarith))

private noncomputable def qUV (n : ℕ) (r s : ℝ) : ℝ :=
  if s = 1 then 2 * ((n : ℝ) - 1) / (n : ℝ)
  else ((1 / r) * ((n : ℝ) - 1) / ((n : ℝ) * (1 - 1 / r))) *
    ((s - s ^ (1 / r)) ^ 2 / (s * (1 + (1 / r) * (s - 1) - s ^ (1 / r))))

private lemma qUV_eq_deriv_div {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    {s : ℝ} (hs : 0 < s) :
    deriv (vFun n r) s / deriv (invU r) s = qUV n r s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [(hasDerivAt_vFun (Nat.zero_lt_of_lt hn) hr0 hs).deriv]
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [(hasDerivAt_invU_one hr0 hr1).deriv, qUV]
    simp only [↓reduceIte, Real.one_rpow, mul_one]; field_simp [hr0, hn_pos.ne']
  · rw [(hasDerivAt_invU_ne_one hr0 hr1 hs hs1).deriv, qUV,
      ite_eq_right_iff.mpr fun h ↦ absurd h hs1]
    have h1r_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
    have hbern_ne := bernoulli_sub_ne_zero hr0 hr1 hs hs1
    have hden_ne := uFun_den_ne_zero hr0 hr1 hs hs1
    have hpow1 : s ^ (1 / r - 1) = s ^ (1 / r) * s⁻¹ := by
      rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
    have hpow2 : s ^ (1 - 1 / r) = s * s ^ (-(1 / r)) := rpow_one_sub_eq_mul hs
    have hinv : s ^ (-(1 / r)) * s ^ (1 / r) = 1 := rpow_neg_mul_rpow hs
    set sa := s ^ (1 / r); set sna := s ^ (-(1 / r))
    have hsub : s - sa = sa * (s * sna - 1) := by
      calc s - sa = s * (sna * sa) - sa := by rw [hinv, mul_one]
        _ = sa * (s * sna - 1) := by ring
    have hbern_fac : 1 + (1 / r) * (s - 1) - sa =
        sa * ((1 / r) * (s * sna) - 1 + (1 - 1 / r) * sna) := by
      calc 1 + (1 / r) * (s - 1) - sa
          = (1 / r) * s * (sna * sa) - sa + (1 - 1 / r) * (sna * sa) := by rw [hinv]; ring
        _ = sa * ((1 / r) * (s * sna) - 1 + (1 - 1 / r) * sna) := by ring
    rw [hpow2] at hden_ne
    rw [hpow1, hpow2, hsub, hbern_fac]
    have hfac_ne : (1 / r) * (s * sna) - 1 + (1 - 1 / r) * sna ≠ 0 := fun h ↦
      hbern_ne (by rw [h, mul_zero] at hbern_fac; exact hbern_fac)
    field_simp [hn_pos.ne', hr0, h1r_ne, hs.ne', hden_ne,
      (Real.rpow_pos_of_pos hs (1 / r)).ne', hfac_ne]

private lemma continuousAt_of_tendsto_nhdsNE {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : ContinuousAt f a := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp h) ε hε))
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  rcases eq_or_ne x a with rfl | hne
  · simpa using hε
  · exact hball hx (by simpa using hne)

private lemma continuousAt_qUV_one {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ContinuousAt (qUV n r) 1 := by
  refine continuousAt_of_tendsto_nhdsNE ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1r_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
  have hnum_d : HasDerivAt (fun t : ℝ ↦ t - t ^ (1 / r)) (1 - 1 / r) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).fun_sub
      (Real.hasDerivAt_rpow_const (p := 1 / r) (Or.inl one_ne_zero))).congr_deriv (by simp)
  have hnum_lim : Tendsto (fun s : ℝ ↦ ((s - s ^ (1 / r)) / (s - 1)) ^ 2)
      (𝓝[≠] 1) (𝓝 ((1 - 1 / r) ^ 2)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hnum_d).congr' (Eventually.of_forall fun s ↦ by
      rw [slope_def_field, Real.one_rpow, sub_self, sub_zero])).pow 2
  have hden_lim :
      Tendsto (fun s : ℝ ↦ s * -((s ^ (1 / r) - (1 + (1 / r) * (s - 1))) / (s - 1) ^ 2))
        (𝓝[≠] 1) (𝓝 (1 * -(1 / r * (1 / r - 1) / 2))) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_rpow_sub_linear_div_sq (1 / r)).neg
  have hden_ne : (1 * -(1 / r * (1 / r - 1) / 2) : ℝ) ≠ 0 :=
    mul_ne_zero one_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (one_div_ne_zero hr0)
      (sub_ne_zero.mpr fun h ↦ h1r_ne (by linarith))) two_ne_zero))
  have hq_lim := (hnum_lim.div hden_lim hden_ne).const_mul
    ((1 / r) * ((n : ℝ) - 1) / ((n : ℝ) * (1 - 1 / r)))
  have hval : ((1 / r) * ((n : ℝ) - 1) / ((n : ℝ) * (1 - 1 / r))) *
      ((1 - 1 / r) ^ 2 / (1 * -(1 / r * (1 / r - 1) / 2))) = qUV n r 1 := by
    rw [qUV, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    field_simp [hn_pos.ne', hr0, h1r_ne]; ring
  rw [hval] at hq_lim
  refine hq_lim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)]
    with s hs hs_pos
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
  rw [qUV, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
  dsimp only [Pi.div_apply]
  rw [show -((s ^ (1 / r) - (1 + (1 / r) * (s - 1))) / (s - 1) ^ 2) =
      (1 + (1 / r) * (s - 1) - s ^ (1 / r)) / (s - 1) ^ 2 by ring]
  field_simp [sub_ne_zero.mpr hs, hs_pos.ne',
    bernoulli_sub_ne_zero hr0 hr1 hs_pos hs, h1r_ne, hn_pos.ne']

private noncomputable def hAux (α s : ℝ) : ℝ :=
  s + (2 * α - 1) * s * s ^ α - (2 * α - 1) * s ^ α - (s ^ α) ^ 2

private noncomputable def hAuxDiv (α s : ℝ) : ℝ :=
  s ^ (1 - 2 * α) + (2 * α - 1) * s ^ (1 - α) - (2 * α - 1) * s ^ (-α) - 1

private lemma hasDerivAt_qUV {n : ℕ} (hn : 1 < n) {r s : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hs : 0 < s) (hs1 : s ≠ 1) :
    HasDerivAt (qUV n r)
      (((1 / r) * ((n : ℝ) - 1) / (n : ℝ)) *
        (((s - s ^ (1 / r)) * hAux (1 / r) s) /
          (s * (1 + (1 / r) * (s - 1) - s ^ (1 / r))) ^ 2)) s := by
  have h1r_ne : (1 - 1 / r : ℝ) ≠ 0 := one_sub_one_div_ne_zero hr0 hr1
  have hbern_ne := bernoulli_sub_ne_zero hr0 hr1 hs hs1
  let A : ℝ → ℝ := fun t ↦ t - t ^ (1 / r)
  let B : ℝ → ℝ := fun t ↦ 1 + (1 / r) * (t - 1) - t ^ (1 / r)
  have hev : qUV n r =ᶠ[𝓝 s] fun t ↦
      ((1 / r) * ((n : ℝ) - 1) / ((n : ℝ) * (1 - 1 / r))) * (A t ^ 2 / (t * B t)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [qUV, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  have hA : HasDerivAt A (1 - (1 / r) * s ^ (1 / r - 1)) s :=
    (hasDerivAt_id' s).fun_sub (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  have hB : HasDerivAt B (1 / r - (1 / r) * s ^ (1 / r - 1)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (1 / r) * (t - 1)) (1 / r) s := by
      simpa only [mul_one] using
        (((hasDerivAt_id' s).sub_const 1).const_mul (1 / r)).const_add 1
    exact hlin.fun_sub (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  have hsB : HasDerivAt (fun t ↦ t * B t) (1 * B s + s * (1 / r - (1 / r) * s ^ (1 / r - 1))) s :=
    (hasDerivAt_id' s).fun_mul hB
  have hnum : HasDerivAt (fun t ↦ A t ^ 2) (2 * A s * (1 - (1 / r) * s ^ (1 / r - 1))) s := by
    simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one, mul_assoc] using (hA.fun_pow 2)
  have hq := ((hnum.fun_div hsB (mul_ne_zero hs.ne' hbern_ne)).const_mul
    ((1 / r) * ((n : ℝ) - 1) / ((n : ℝ) * (1 - 1 / r)))).congr_of_eventuallyEq hev
  refine hq.congr_deriv ?_
  have hs_pow : s * s ^ (1 / r - 1) = s ^ (1 / r) := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1; ring
  have h_eq : (1 * B s + s * (1 / r - (1 / r) * s ^ (1 / r - 1))) =
      1 - 1 / r + 2 * (1 / r) * s - (1 + 1 / r) * s ^ (1 / r) := by
    dsimp only [B]
    calc 1 * (1 + 1 / r * (s - 1) - s ^ (1 / r)) + s * (1 / r - 1 / r * s ^ (1 / r - 1))
        = 1 + 1 / r * (s - 1) - s ^ (1 / r) + s * (1 / r) - 1 / r * (s * s ^ (1 / r - 1)) := by
            ring
      _ = 1 - 1 / r + 2 * (1 / r) * s - (1 + 1 / r) * s ^ (1 / r) := by rw [hs_pow]; ring
  rw [h_eq]
  set α := 1 / r
  set x := s ^ α
  have hmul : (1 - α * s ^ (α - 1)) * s = s - α * x := by
    rw [sub_mul, mul_assoc, mul_comm (s ^ (α - 1)) s, hs_pow]; ring
  have h_eq2 : (2 * (s - x) * (1 - α * s ^ (α - 1))) * (s * (1 + α * (s - 1) - x)) =
      2 * (s - x) * (s - α * x) * (1 + α * (s - 1) - x) := by
    calc (2 * (s - x) * (1 - α * s ^ (α - 1))) * (s * (1 + α * (s - 1) - x))
        = 2 * (s - x) * ((1 - α * s ^ (α - 1)) * s) * (1 + α * (s - 1) - x) := by ring
      _ = 2 * (s - x) * (s - α * x) * (1 + α * (s - 1) - x) := by rw [hmul]
  dsimp only [A, B, hAux]
  change α * ((n : ℝ) - 1) / ((n : ℝ) * (1 - α)) *
      (((2 * (s - x) * (1 - α * s ^ (α - 1))) * (s * (1 + α * (s - 1) - x)) -
        (s - x) ^ 2 * (1 - α + 2 * α * s - (1 + α) * x)) /
        (s * (1 + α * (s - 1) - x)) ^ 2) = _
  rw [h_eq2]
  field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne', h1r_ne, hs.ne', hbern_ne]
  ring

private lemma hAux_eq_mul_hAuxDiv {α s : ℝ} (hs : 0 < s) :
    hAux α s = s ^ (2 * α) * hAuxDiv α s := by
  have h1 : s ^ (2 * α) * s ^ (1 - 2 * α) = s := by
    rw [← Real.rpow_add hs, add_sub_cancel, Real.rpow_one]
  have h2 : s ^ (2 * α) * s ^ (1 - α) = s * s ^ α := by
    rw [← Real.rpow_add hs, show 2 * α + (1 - α) = 1 + α by ring,
      Real.rpow_add hs, Real.rpow_one]
  have h3 : s ^ (2 * α) * s ^ (-α) = s ^ α := by
    rw [← Real.rpow_add hs, show 2 * α + -α = α by ring]
  have h4 : s ^ (2 * α) = (s ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs.le, mul_comm, Nat.cast_ofNat]
  rw [hAux, hAuxDiv]
  calc s + (2 * α - 1) * s * s ^ α - (2 * α - 1) * s ^ α - (s ^ α) ^ 2
      = s ^ (2 * α) * s ^ (1 - 2 * α) + (2 * α - 1) * (s ^ (2 * α) * s ^ (1 - α)) -
          (2 * α - 1) * (s ^ (2 * α) * s ^ (-α)) - s ^ (2 * α) := by
          rw [h1, h2, h3, ← h4, mul_assoc]
    _ = s ^ (2 * α) *
          (s ^ (1 - 2 * α) + (2 * α - 1) * s ^ (1 - α) - (2 * α - 1) * s ^ (-α) - 1) := by ring

private lemma hAuxDiv_mono_or_anti {r : ℝ} :
    ((r < 0 ∨ (1 < r ∧ r < 2)) → StrictMonoOn (hAuxDiv (1 / r)) (Set.Ioi 0)) ∧
    (((0 < r ∧ r < 1) ∨ 2 < r) → StrictAntiOn (hAuxDiv (1 / r)) (Set.Ioi 0)) := by
  let α := 1 / r
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (hAuxDiv α)
      (-((2 * α - 1) / s ^ (α + 1)) * (s ^ (1 - α) - (1 + (1 - α) * (s - 1)))) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (p := 1 - 2 * α) (Or.inl hs.ne')
    have h2 := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hs.ne')).const_mul (2 * α - 1)
    have h3 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hs.ne')).const_mul (2 * α - 1)
    refine ((h1.fun_add h2).fun_sub h3).sub_const 1 |>.congr_deriv ?_
    have hp1 : s ^ (1 - 2 * α - 1) = s ^ (1 - α) / s ^ (α + 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; ring
    have hp2 : s ^ (1 - α - 1) = s / s ^ (α + 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]
      nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; congr 1; ring
    have hp3 : s ^ (-α - 1) = 1 / s ^ (α + 1) := by
      rw [one_div, ← Real.rpow_neg hs.le]; congr 1; ring
    rw [hp1, hp2, hp3]
    field_simp [(Real.rpow_pos_of_pos hs (α + 1)).ne']
    ring
  have hcont : ContinuousOn (hAuxDiv α) (Set.Ioi 0) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have h1 : ∀ s : ℝ, 0 < s → s ≠ 1 →
      ((r < 0 ∨ (1 < r ∧ r < 2)) → 0 < deriv (hAuxDiv α) s) ∧
      (((0 < r ∧ r < 1) ∨ 2 < r) → deriv (hAuxDiv α) s < 0) := by
    intro s hs hs1
    rw [(hderiv s hs).deriv]
    have hsp : 0 < s ^ (α + 1) := Real.rpow_pos_of_pos hs _
    have hbern := strict_bernoulli (p := 1 - α) hs hs1
    constructor
    · rintro (hr_neg | ⟨hr1', hr2'⟩)
      · have ha0 : α < 0 := one_div_neg.mpr hr_neg
        exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hsp))
          (sub_pos.mpr (hbern.2 (Or.inr (by linarith))))
      · have hr0' : 0 < r := zero_lt_one.trans hr1'
        have ha12 : 1 / 2 < α := by
          dsimp only [α]; rw [one_div, one_div, inv_lt_inv₀ two_pos hr0']; exact hr2'
        have ha1 : α < 1 := (div_lt_one hr0').mpr hr1'
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (by linarith) hsp))
          (sub_neg.mpr (hbern.1 ⟨by linarith, by linarith [one_div_pos.mpr hr0']⟩))
    · rintro (⟨hr0', hr1'⟩ | hr2')
      · have ha1 : 1 < α := (one_lt_div hr0').mpr hr1'
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by linarith) hsp))
          (sub_pos.mpr (hbern.2 (Or.inl (by linarith))))
      · have hr_pos : 0 < r := by linarith
        have ha12 : α < 1 / 2 := (one_div_lt_one_div hr_pos two_pos).mpr hr2'
        exact mul_neg_of_pos_of_neg (neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hsp))
          (sub_neg.mpr (hbern.1 ⟨by linarith, by linarith [one_div_pos.mpr hr_pos]⟩))
  exact ⟨fun hr ↦ strictMonoOn_Ioi_of_deriv_pos_ne_one hcont fun s hs hs1 ↦ (h1 s hs hs1).1 hr,
    fun hr ↦ strictAntiOn_Ioi_of_deriv_neg_ne_one hcont fun s hs hs1 ↦ (h1 s hs hs1).2 hr⟩

private lemma qUV_mono_or_anti {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ((0 < r ∧ r < 2) → StrictMonoOn (qUV n r) (Set.Ioi 0)) ∧
    ((r < 0 ∨ 2 < r) → StrictAntiOn (qUV n r) (Set.Ioi 0)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hAux1 : hAuxDiv (1 / r) 1 = 0 := by simp [hAuxDiv]
  have h_sub_sgn : ∀ s : ℝ, 0 < s → s ≠ 1 →
      ((0 < r ∧ r < 1) → (s < 1 → 0 < s - s ^ (1 / r)) ∧ (1 < s → s - s ^ (1 / r) < 0)) ∧
      ((r < 0 ∨ 1 < r) → (s < 1 → s - s ^ (1 / r) < 0) ∧ (1 < s → 0 < s - s ^ (1 / r))) := by
    intro s hs _
    refine ⟨fun ⟨hr0', hr1'⟩ ↦ ?_, fun hr' ↦ ?_⟩
    · have hexp : (1 : ℝ) < 1 / r := (one_lt_div hr0').mpr hr1'
      exact ⟨fun hlt ↦ sub_pos.mpr (by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hs hlt hexp),
        fun hgt ↦ sub_neg.mpr (by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hgt hexp)⟩
    · have hexp : 1 / r < (1 : ℝ) := hr'.elim (fun h ↦ (one_div_neg.mpr h).trans zero_lt_one)
        fun h ↦ (div_lt_one (zero_lt_one.trans h)).mpr h
      exact ⟨fun hlt ↦ sub_neg.mpr (by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hs hlt hexp),
        fun hgt ↦ sub_pos.mpr (by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hgt hexp)⟩
  have h_prod_sign : ∀ s : ℝ, 0 < s → s ≠ 1 →
      ((r < 0 ∨ (0 < r ∧ r < 2)) → 0 < (s - s ^ (1 / r)) * hAuxDiv (1 / r) s) ∧
      (2 < r → (s - s ^ (1 / r)) * hAuxDiv (1 / r) s < 0) := by
    intro s hs hs1
    have hm := hAuxDiv_mono_or_anti (r := r)
    have h_same : ((s < 1 → s - s ^ (1 / r) < 0) ∧ (1 < s → 0 < s - s ^ (1 / r))) →
        StrictMonoOn (hAuxDiv (1 / r)) (Set.Ioi 0) → 0 < (s - s ^ (1 / r)) * hAuxDiv (1 / r) s :=
      fun hd hM ↦ by
        rcases lt_or_gt_of_ne hs1 with hlt | hgt
        · exact mul_pos_of_neg_of_neg (hd.1 hlt) (hAux1 ▸ hM hs one_pos hlt)
        · exact mul_pos (hd.2 hgt) (hAux1 ▸ hM one_pos hs hgt)
    constructor
    · rintro (hr_neg | ⟨hr0', hr2'⟩)
      · exact h_same ((h_sub_sgn s hs hs1).2 (Or.inl hr_neg)) (hm.1 (Or.inl hr_neg))
      · rcases lt_or_gt_of_ne hr1 with hr1' | hr1'
        · rcases lt_or_gt_of_ne hs1 with hlt | hgt
          · exact mul_pos ((h_sub_sgn s hs hs1).1 ⟨hr0', hr1'⟩ |>.1 hlt)
              (hAux1 ▸ hm.2 (Or.inl ⟨hr0', hr1'⟩) hs one_pos hlt)
          · exact mul_pos_of_neg_of_neg ((h_sub_sgn s hs hs1).1 ⟨hr0', hr1'⟩ |>.2 hgt)
              (hAux1 ▸ hm.2 (Or.inl ⟨hr0', hr1'⟩) one_pos hs hgt)
        · exact h_same ((h_sub_sgn s hs hs1).2 (Or.inr hr1')) (hm.1 (Or.inr ⟨hr1', hr2'⟩))
    · intro hr2'
      have hA := hm.2 (Or.inr hr2')
      have hsgn := (h_sub_sgn s hs hs1).2 (Or.inr (by linarith : 1 < r))
      rcases lt_or_gt_of_ne hs1 with hlt | hgt
      · exact mul_neg_of_neg_of_pos (hsgn.1 hlt) (hAux1 ▸ hA hs one_pos hlt)
      · exact mul_neg_of_pos_of_neg (hsgn.2 hgt) (hAux1 ▸ hA one_pos hs hgt)
  have hderiv_sign : ∀ s : ℝ, 0 < s → s ≠ 1 →
      ((0 < r ∧ r < 2) → 0 < deriv (qUV n r) s) ∧
      ((r < 0 ∨ 2 < r) → deriv (qUV n r) s < 0) := by
    intro s hs hs1
    rw [(hasDerivAt_qUV hn hr0 hr1 hs hs1).deriv, hAux_eq_mul_hAuxDiv hs]
    have hden : 0 < (s * (1 + (1 / r) * (s - 1) - s ^ (1 / r))) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hs.ne' (bernoulli_sub_ne_zero hr0 hr1 hs hs1))
    have hs2a : 0 < s ^ (2 * (1 / r)) := Real.rpow_pos_of_pos hs _
    have heq : (s - s ^ (1 / r)) * (s ^ (2 * (1 / r)) * hAuxDiv (1 / r) s) =
        s ^ (2 * (1 / r)) * ((s - s ^ (1 / r)) * hAuxDiv (1 / r) s) := by ring
    rw [heq]
    constructor
    · rintro ⟨hr0', hr2'⟩
      exact mul_pos (div_pos (mul_pos (one_div_pos.mpr hr0') hn1) hn_pos)
        (div_pos (mul_pos hs2a ((h_prod_sign s hs hs1).1 (Or.inr ⟨hr0', hr2'⟩))) hden)
    · rintro (hr_neg | hr2')
      · exact mul_neg_of_neg_of_pos
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (one_div_neg.mpr hr_neg) hn1) hn_pos)
          (div_pos (mul_pos hs2a ((h_prod_sign s hs hs1).1 (Or.inl hr_neg))) hden)
      · exact mul_neg_of_pos_of_neg
          (div_pos (mul_pos (one_div_pos.mpr (by linarith)) hn1) hn_pos)
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs2a ((h_prod_sign s hs hs1).2 hr2')) hden)
  have hcont : ContinuousOn (qUV n r) (Set.Ioi 0) := fun s hs ↦ by
    rcases eq_or_ne s 1 with rfl | hs1
    · exact (continuousAt_qUV_one hn hr0 hr1).continuousWithinAt
    · exact (hasDerivAt_qUV hn hr0 hr1 hs hs1).continuousAt.continuousWithinAt
  exact ⟨fun hr ↦ strictMonoOn_Ioi_of_deriv_pos_ne_one hcont
      fun s hs hs1 ↦ (hderiv_sign s hs hs1).1 hr,
    fun hr ↦ strictAntiOn_Ioi_of_deriv_neg_ne_one hcont
      fun s hs hs1 ↦ (hderiv_sign s hs hs1).2 hr⟩

private lemma uShape_trichotomy_Ioi_of_Ioo {Q : ℝ → ℝ}
    (h : ∀ b : ℝ, 1 < b → StrictMonoOn Q (Set.Ioo 0 b) ∨ StrictAntiOn Q (Set.Ioo 0 b) ∨
      ∃ c ∈ Set.Ioo 0 b, StrictAntiOn Q (Set.Ioc 0 c) ∧ StrictMonoOn Q (Set.Ico c b)) :
    StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn Q (Set.Ioc 0 c) ∧ StrictMonoOn Q (Set.Ici c) := by
  by_cases hm : ∀ b : ℝ, 1 < b → StrictMonoOn Q (Set.Ioo 0 b)
  · exact Or.inl fun x hx y hy hxy ↦ hm (max y 1 + 1) (by linarith [le_max_right y 1])
      ⟨hx, by linarith [le_max_left y 1]⟩ ⟨hy, by linarith [le_max_left y 1]⟩ hxy
  · by_cases ha : ∀ b : ℝ, 1 < b → StrictAntiOn Q (Set.Ioo 0 b)
    · exact Or.inr (Or.inl fun x hx y hy hxy ↦ ha (max y 1 + 1) (by linarith [le_max_right y 1])
        ⟨hx, by linarith [le_max_left y 1]⟩ ⟨hy, by linarith [le_max_left y 1]⟩ hxy)
    · right; right
      push Not at hm ha
      obtain ⟨b₁, hb₁, hnm⟩ := hm
      obtain ⟨b₂, hb₂, hna⟩ := ha
      let b₀ := max b₁ b₂
      have hb₀ : 1 < b₀ := lt_of_lt_of_le hb₁ (le_max_left _ _)
      rcases h b₀ hb₀ with hm₀ | ha₀ | ⟨c, hc, hanti₀, hmono₀⟩
      · exact absurd (hm₀.mono (Set.Ioo_subset_Ioo_right (le_max_left _ _))) hnm
      · exact absurd (ha₀.mono (Set.Ioo_subset_Ioo_right (le_max_right _ _))) hna
      · refine ⟨c, hc.1, hanti₀, ?_⟩
        have hgrow : ∀ b : ℝ, b₀ ≤ b → StrictMonoOn Q (Set.Ico c b) := fun b hbb ↦ by
          rcases h b (lt_of_lt_of_le hb₀ hbb) with hmb | hab | ⟨c', hc', hanti', hmono'⟩
          · have h1 := hmb ⟨half_pos hc.1, (half_lt_self hc.1).trans (hc.2.trans_le hbb)⟩
              ⟨hc.1, hc.2.trans_le hbb⟩ (half_lt_self hc.1)
            have h2 := hanti₀ ⟨half_pos hc.1, (half_lt_self hc.1).le⟩ ⟨hc.1, le_rfl⟩
              (half_lt_self hc.1)
            linarith
          · have hcm : c < (c + b₀) / 2 := by linarith [hc.2]
            have hmb₀ : (c + b₀) / 2 < b₀ := by linarith [hc.2]
            have h1 := hab ⟨hc.1, hc.2.trans_le hbb⟩ ⟨hc.1.trans hcm, hmb₀.trans_le hbb⟩ hcm
            have h2 := hmono₀ ⟨le_rfl, hc.2⟩ ⟨hcm.le, hmb₀⟩ hcm
            linarith
          · have hcc' : c' = c := by
              rcases lt_trichotomy c' c with hlt | rfl | hgt
              · have h1 : c' < (c' + c) / 2 := by linarith
                have h2 : (c' + c) / 2 < c := by linarith
                have ha1 := hanti₀ ⟨hc'.1, hlt.le⟩ ⟨hc'.1.trans h1, h2.le⟩ h1
                have hm1 := hmono' ⟨le_rfl, hc'.2⟩ ⟨h1.le, h2.trans (hc.2.trans_le hbb)⟩ h1
                linarith
              · rfl
              · have hcb : c < min c' b₀ := lt_min hgt hc.2
                have h1 : c < (c + min c' b₀) / 2 := by linarith
                have h2 : (c + min c' b₀) / 2 < min c' b₀ := by linarith
                have hm1 := hmono₀ ⟨le_rfl, hc.2⟩ ⟨h1.le, h2.trans_le (min_le_right _ _)⟩ h1
                have ha1 := hanti' ⟨hc.1, hgt.le⟩ ⟨hc.1.trans h1, h2.le.trans (min_le_left _ _)⟩ h1
                linarith
            rwa [hcc'] at hmono'
        intro x hx y hy hxy
        exact hgrow (max y b₀ + 1) (by linarith [le_max_right y b₀])
          ⟨hx, by linarith [le_max_left y b₀]⟩ ⟨hy, by linarith [le_max_left y b₀]⟩ hxy

private lemma capShape_trichotomy_Ioi_of_Ioo {Q : ℝ → ℝ}
    (h : ∀ b : ℝ, 1 < b → StrictMonoOn Q (Set.Ioo 0 b) ∨ StrictAntiOn Q (Set.Ioo 0 b) ∨
      ∃ c ∈ Set.Ioo 0 b, StrictMonoOn Q (Set.Ioc 0 c) ∧ StrictAntiOn Q (Set.Ico c b)) :
    StrictMonoOn Q (Set.Ioi 0) ∨ StrictAntiOn Q (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictMonoOn Q (Set.Ioc 0 c) ∧ StrictAntiOn Q (Set.Ici c) := by
  have hU := uShape_trichotomy_Ioi_of_Ioo (Q := fun s ↦ -Q s) fun b hb ↦ by
    rcases h b hb with hm | ha | ⟨c, hc, hmc, hac⟩
    · exact Or.inr (Or.inl fun x hx y hy hxy ↦ neg_lt_neg (hm hx hy hxy))
    · exact Or.inl fun x hx y hy hxy ↦ neg_lt_neg (ha hx hy hxy)
    · exact Or.inr (Or.inr ⟨c, hc,
        fun x hx y hy hxy ↦ neg_lt_neg (hmc hx hy hxy),
        fun x hx y hy hxy ↦ neg_lt_neg (hac hx hy hxy)⟩)
  rcases hU with hm | ha | ⟨c, hc, hac, hmc⟩
  · exact Or.inr (Or.inl fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hm hx hy hxy))
  · exact Or.inl fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (ha hx hy hxy)
  · exact Or.inr (Or.inr ⟨c, hc,
      fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hac hx hy hxy),
      fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hmc hx hy hxy)⟩)

private lemma wS_congr_of_subset {n : ℕ} {r b : ℝ}
    (hw_eq : ∀ s ∈ Set.Ioo 0 b, vFun n r s / invU r s = wS n r s)
    {S : Set ℝ} (hS : S ⊆ Set.Ioo 0 b) :
    (StrictMonoOn (fun s ↦ vFun n r s / invU r s) S → StrictMonoOn (wS n r) S) ∧
    (StrictAntiOn (fun s ↦ vFun n r s / invU r s) S → StrictAntiOn (wS n r) S) :=
  ⟨fun h x hx y hy hxy ↦ by
    rw [← hw_eq x (hS hx), ← hw_eq y (hS hy)]; exact h hx hy hxy,
   fun h x hx y hy hxy ↦ by
    rw [← hw_eq x (hS hx), ← hw_eq y (hS hy)]; exact h hx hy hxy⟩

private lemma wS_quotient_hypotheses {n : ℕ} (hn : 1 < n) (r b : ℝ) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    DifferentiableOn ℝ (vFun n r) (Set.Ioo 0 b) ∧
    DifferentiableOn ℝ (invU r) (Set.Ioo 0 b) ∧
    (∀ s ∈ Set.Ioo 0 b, invU r s ≠ 0) ∧
    (∀ s ∈ Set.Ioo 0 b, deriv (invU r) s ≠ 0) ∧
    (0 < r → ∀ s ∈ Set.Ioo 0 b, 0 < deriv (invU r) s / invU r s) ∧
    (r < 0 → ∀ s ∈ Set.Ioo 0 b, deriv (invU r) s / invU r s < 0) ∧
    (∀ s ∈ Set.Ioo 0 b, vFun n r s / invU r s = wS n r s) ∧
    (∀ s ∈ Set.Ioo 0 b, deriv (vFun n r) s / deriv (invU r) s = qUV n r s) := by
  have hf1 : DifferentiableOn ℝ (vFun n r) (Set.Ioo 0 b) := fun s hs ↦
    (hasDerivAt_vFun (Nat.zero_lt_of_lt hn) hr0 hs.1).differentiableAt.differentiableWithinAt
  have hf2 : DifferentiableOn ℝ (invU r) (Set.Ioo 0 b) := fun s hs ↦ by
    rcases eq_or_ne s 1 with rfl | hs1
    · exact (hasDerivAt_invU_one hr0 hr1).differentiableAt.differentiableWithinAt
    · exact (hasDerivAt_invU_ne_one hr0 hr1 hs.1 hs1).differentiableAt.differentiableWithinAt
  have hf2_ne : ∀ s ∈ Set.Ioo 0 b, invU r s ≠ 0 :=
    fun s hs ↦ (inv_pos.mpr (uFun_pos hr0 hr1 hs.1)).ne'
  have hf2'_ne : ∀ s ∈ Set.Ioo 0 b, deriv (invU r) s ≠ 0 := fun s hs ↦ by
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · have hlt := (deriv_invU_sign hr0 hr1 hs.1).2 hr_neg
      exact fun h ↦ by simp [h] at hlt
    · have hgt := (deriv_invU_sign hr0 hr1 hs.1).1 hr_pos
      exact fun h ↦ by simp [h] at hgt
  refine ⟨hf1, hf2, hf2_ne, hf2'_ne,
    fun hr s hs ↦ (deriv_invU_sign hr0 hr1 hs.1).1 hr,
    fun hr s hs ↦ (deriv_invU_sign hr0 hr1 hs.1).2 hr,
    fun s _ ↦ by rw [invU, div_inv_eq_mul, mul_comm, wS_apply],
    fun s hs ↦ qUV_eq_deriv_div hn hr0 hr1 hs.1⟩

private lemma wS_tri_u_of {n : ℕ} {r : ℝ}
    (htri_fn : ∀ b : ℝ, 1 < b →
      (∀ s ∈ Set.Ioo 0 b, vFun n r s / invU r s = wS n r s) →
      StrictMonoOn (fun s ↦ vFun n r s / invU r s) (Set.Ioo 0 b) ∨
        StrictAntiOn (fun s ↦ vFun n r s / invU r s) (Set.Ioo 0 b) ∨
        ∃ c ∈ Set.Ioo 0 b,
          StrictAntiOn (fun s ↦ vFun n r s / invU r s) (Set.Ioc 0 c) ∧
          StrictMonoOn (fun s ↦ vFun n r s / invU r s) (Set.Ico c b)) :
    StrictMonoOn (wS n r) (Set.Ioi 0) ∨ StrictAntiOn (wS n r) (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn (wS n r) (Set.Ioc 0 c) ∧
        StrictMonoOn (wS n r) (Set.Ici c) := by
  refine uShape_trichotomy_Ioi_of_Ioo fun b hb ↦ ?_
  have hw_eq : ∀ s ∈ Set.Ioo 0 b, vFun n r s / invU r s = wS n r s := fun s _ ↦ by
    rw [invU, div_inv_eq_mul, mul_comm, wS_apply]
  rcases htri_fn b hb hw_eq with hm | ha | ⟨c, hc, hac, hmc⟩
  · exact Or.inl ((wS_congr_of_subset hw_eq Subset.rfl).1 hm)
  · exact Or.inr (Or.inl ((wS_congr_of_subset hw_eq Subset.rfl).2 ha))
  · exact Or.inr (Or.inr ⟨c, hc,
      (wS_congr_of_subset hw_eq (Set.Ioc_subset_Ioo_right hc.2)).2 hac,
      (wS_congr_of_subset hw_eq (Set.Ico_subset_Ioo_left hc.1)).1 hmc⟩)

/-- Monotonicity trichotomy of `wS n r` on `(0, ∞)` when `0 < r < 2` (`r ≠ 1`, `1 < n`). -/
theorem wS_trichotomy_lt_two {n : ℕ} (hn : 1 < n) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r < 2) (hr1 : r ≠ 1) :
    StrictMonoOn (wS n r) (Set.Ioi 0) ∨ StrictAntiOn (wS n r) (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn (wS n r) (Set.Ioc 0 c) ∧
        StrictMonoOn (wS n r) (Set.Ici c) := by
  refine wS_tri_u_of fun b hb _ ↦ ?_
  obtain ⟨hf1, hf2, hf2_ne, hf2'_ne, hpos, _, _, hq_eq⟩ := wS_quotient_hypotheses hn r b hr0.ne' hr1
  have hq_mono := (qUV_mono_or_anti hn hr0.ne' hr1).1 ⟨hr0, hr2⟩
  exact quotient_trichotomy_pos hf1 hf2 hf2_ne hf2'_ne
    (hpos hr0) fun x hx y hy hxy ↦ by
      dsimp only; rw [hq_eq x hx, hq_eq y hy]; exact hq_mono hx.1 hy.1 hxy

/-- Monotonicity trichotomy of `wS n r` on `(0, ∞)` when `r < 0` (`1 < n`). -/
theorem wS_trichotomy_neg {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0) :
    StrictMonoOn (wS n r) (Set.Ioi 0) ∨ StrictAntiOn (wS n r) (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictAntiOn (wS n r) (Set.Ioc 0 c) ∧
        StrictMonoOn (wS n r) (Set.Ici c) := by
  refine wS_tri_u_of fun b hb _ ↦ ?_
  obtain ⟨hf1, hf2, hf2_ne, hf2'_ne, _, hneg, _, hq_eq⟩ :=
    wS_quotient_hypotheses hn r b hr.ne (by linarith)
  have hq_anti := (qUV_mono_or_anti hn hr.ne (by linarith)).2 (Or.inl hr)
  exact quotient_trichotomy_of_deriv_div_strictAnti_neg
    hf1 hf2 hf2_ne hf2'_ne (hneg hr) fun x hx y hy hxy ↦ by
      dsimp only; rw [hq_eq x hx, hq_eq y hy]; exact hq_anti hx.1 hy.1 hxy

/-- Monotonicity trichotomy of `wS n r` on `(0, ∞)` when `2 < r` (`1 < n`). -/
theorem wS_trichotomy_gt_two {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : 2 < r) :
    StrictMonoOn (wS n r) (Set.Ioi 0) ∨ StrictAntiOn (wS n r) (Set.Ioi 0) ∨
      ∃ c ∈ Set.Ioi 0, StrictMonoOn (wS n r) (Set.Ioc 0 c) ∧
        StrictAntiOn (wS n r) (Set.Ici c) := by
  refine capShape_trichotomy_Ioi_of_Ioo fun b hb ↦ ?_
  obtain ⟨hf1, hf2, hf2_ne, hf2'_ne, hpos, _, hw_eq, hq_eq⟩ :=
    wS_quotient_hypotheses hn r b (by linarith) (by linarith)
  have hq_anti := (qUV_mono_or_anti hn (by linarith) (by linarith)).2 (Or.inr hr)
  have htri := quotient_trichotomy_of_deriv_div_strictAnti_pos
    hf1 hf2 hf2_ne hf2'_ne (hpos (by linarith)) fun x hx y hy hxy ↦ by
      dsimp only; rw [hq_eq x hx, hq_eq y hy]; exact hq_anti hx.1 hy.1 hxy
  rcases htri with hm | ha | ⟨c, hc, hmc, hac⟩
  · exact Or.inl ((wS_congr_of_subset hw_eq Subset.rfl).1 hm)
  · exact Or.inr (Or.inl ((wS_congr_of_subset hw_eq Subset.rfl).2 ha))
  · exact Or.inr (Or.inr ⟨c, hc,
      (wS_congr_of_subset hw_eq (Set.Ioc_subset_Ioo_right hc.2)).1 hmc,
      (wS_congr_of_subset hw_eq (Set.Ico_subset_Ioo_left hc.1)).2 hac⟩)

/-- Exact closed form for `wS n 2 s` (`s ≥ 0`, `0 < n`). -/
theorem wS_two_eq {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    wS n 2 s = 2 * (((n : ℝ) - 1) * √s + 1) / ((n : ℝ) * (√s + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt_p : 0 < √s + 1 := by positivity
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs
  have hrp : s ^ (1 / (2 : ℝ)) = √s := (Real.sqrt_eq_rpow s).symm
  rw [wS_apply, vFun_apply, hrp]
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [uFun_one, Real.sqrt_one]; field_simp [hn0]; ring
  · rw [uFun_of_ne_one 2 hs1, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, hrp]
    have hfac : s - 1 = (√s - 1) * (√s + 1) := by
      calc s - 1 = √s ^ 2 - 1 := by rw [hsq]
        _ = (√s - 1) * (√s + 1) := by ring
    have hsqrt_ne : √s - 1 ≠ 0 := by
      intro h
      apply hs1
      have h1 : √s = 1 := sub_eq_zero.mp h
      rw [← hsq, h1, one_pow]
    rw [hfac]
    field_simp [hn0, hsqrt_ne, hsqrt_p.ne']

/-! ### 4. Continuity, limits, and `r = 2` monotonicity -/

/-- Continuity of `uFun r` on `(0, ∞)` when `r ≠ 0, 1`. -/
theorem continuousOn_uFun {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ContinuousOn (uFun r) (Set.Ioi 0) := fun s hs ↦ by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact (hasDerivAt_uFun_one hr0 hr1).continuousAt.continuousWithinAt
  · have hca : ContinuousAt (fun t : ℝ ↦ (t ^ (1 - 1 / r) - 1) / ((1 - 1 / r) * (t - 1))) s :=
      ((Real.continuousAt_rpow_const s (1 - 1 / r) (Or.inl (Set.mem_Ioi.mp hs).ne')).sub
        continuousAt_const).div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero (one_sub_one_div_ne_zero hr0 hr1) (sub_ne_zero.mpr hs1))
    exact (hca.congr (by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with t ht
      exact (uFun_of_ne_one r ht).symm)).continuousWithinAt

/-- Continuity of `vFun n r` on `(0, ∞)`. -/
theorem continuousOn_vFun (n : ℕ) (r : ℝ) : ContinuousOn (vFun n r) (Set.Ioi 0) := by
  rw [vFun_def]
  exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
    Or.inl (Set.mem_Ioi.mp hs).ne')).add continuousOn_const).div_const _

/-- Continuity of `wS n r` on `(0, ∞)` when `r ≠ 0, 1`. -/
theorem continuousOn_wS (n : ℕ) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ContinuousOn (wS n r) (Set.Ioi 0) := by
  rw [wS_def]
  exact (continuousOn_uFun hr0 hr1).mul (continuousOn_vFun n r)

/-- Continuity of `wFun n r` on `(0, (n - 1)⁻¹)` when `1 < n` and `r ≠ 0, 1`. -/
theorem continuousOn_wFun {n : ℕ} (hn : 1 < n) {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ContinuousOn (wFun n r) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) := by
  rw [show wFun n r = fun x ↦ wS n r (sMap n x) from funext fun x ↦ (wS_sMap n r x).symm]
  have hs_cont : ContinuousOn (sMap n) (Set.Ioo 0 ((n : ℝ) - 1)⁻¹) := by
    rw [sMap_def]
    exact continuousOn_id.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun x hx ↦ (one_sub_mul_pos hn hx.2).ne'
  exact (continuousOn_wS n hr0 hr1).comp hs_cont fun x hx ↦ sMap_pos hn hx

private lemma tendsto_uFun_zero_of_pos_exp {r : ℝ} (hr : r < 0 ∨ 1 < r) :
    Tendsto (uFun r) (𝓝[>] 0) (𝓝 (r / (r - 1))) := by
  have hr0 : r ≠ 0 := hr.elim ne_of_lt fun h ↦ by linarith
  have hr1 : r ≠ 1 := hr.elim (fun h ↦ by linarith) ne_of_gt
  have hp : 0 < 1 - 1 / r := hr.elim (fun h ↦ by have := one_div_neg.mpr h; linarith)
    fun h ↦ by have := (div_lt_one (zero_lt_one.trans h)).mpr h; linarith
  have hnum : Tendsto (fun s : ℝ ↦ s ^ (1 - 1 / r) - 1) (𝓝[>] 0) (𝓝 (0 - 1)) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 - 1 / r) (Or.inr hp.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow hp.ne'] at hc
    exact hc.sub_const 1
  have hden : Tendsto (fun s : ℝ ↦ (1 - 1 / r) * (s - 1)) (𝓝[>] 0) (𝓝 ((1 - 1 / r) * (0 - 1))) :=
    (((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).sub_const 1).const_mul
      (1 - 1 / r)
  have hlim : (0 - 1 : ℝ) / ((1 - 1 / r) * (0 - 1)) = r / (r - 1) := by
    field_simp [hr0, sub_ne_zero.mpr hr1]
  rw [← hlim]
  refine (hnum.div hden (mul_ne_zero hp.ne' (by norm_num))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  exact (uFun_of_ne_one r hs.2.ne).symm

private lemma tendsto_vFun_zero_of_pos {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    Tendsto (vFun n r) (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : Tendsto (fun s : ℝ ↦ s ^ (1 / r)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / r)
      (Or.inr (one_div_pos.mpr hr).le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow (one_div_ne_zero hr.ne')] at hc
  rw [vFun_def]
  have hlim := ((hpow.const_mul ((n : ℝ) - 1)).add_const 1).div_const (n : ℝ)
  simpa only [mul_zero, zero_add, one_div] using hlim

/-- Right-hand limit `wS n r s → +∞` as `s → 0⁺` for `r < 0 ∨ 0 < r < 1` (`1 < n`). -/
theorem tendsto_wS_zero_of_lt_one {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0 ∨ (0 < r ∧ r < 1)) :
    Tendsto (wS n r) (𝓝[>] 0) atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  rw [wS_def]
  rcases hr with hr_neg | ⟨hr0, hr1⟩
  · have hu := tendsto_uFun_zero_of_pos_exp (Or.inl hr_neg)
    have hv_pow := (tendsto_rpow_neg_nhdsGT_zero (one_div_neg.mpr hr_neg)).const_mul_atTop' hn1
    have hv : Tendsto (vFun n r) (𝓝[>] 0) atTop := by
      rw [vFun_def]
      exact ((tendsto_atTop_add_const_right _ 1 hv_pow).atTop_mul_const'
        (inv_pos.mpr hn_pos)).congr' (Eventually.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)
    exact hu.pos_mul_atTop (div_pos_of_neg_of_neg hr_neg (by linarith)) hv
  · have h1r_neg : 1 - 1 / r < 0 := by have := (one_lt_div hr0).mpr hr1; linarith
    have hnum := tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_rpow_neg_nhdsGT_zero h1r_neg)
    have hden : Tendsto (fun s : ℝ ↦ (1 - 1 / r) * (s - 1)) (𝓝[>] 0) (𝓝 (-(1 - 1 / r))) := by
      have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_sub, mul_neg, mul_one] using (hid.sub_const 1).const_mul (1 - 1 / r)
    have hu : Tendsto (uFun r) (𝓝[>] 0) atTop := by
      refine (hnum.atTop_mul_pos (inv_pos.mpr (neg_pos.mpr h1r_neg))
        (hden.inv₀ (neg_pos.mpr h1r_neg).ne')).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      rw [uFun_of_ne_one r hs.2.ne, ← sub_eq_add_neg, ← div_eq_mul_inv]
    exact hu.atTop_mul_pos (one_div_pos.mpr hn_pos)
      (tendsto_vFun_zero_of_pos (Nat.zero_lt_of_lt hn) hr0)

/-- Right-hand limit `wS n r s → r / (n * (r - 1))` as `s → 0⁺` for `1 < r` (`0 < n`). -/
theorem tendsto_wS_zero_of_gt_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 < r) :
    Tendsto (wS n r) (𝓝[>] 0) (𝓝 (r / ((n : ℝ) * (r - 1)))) := by
  rw [wS_def, show r / ((n : ℝ) * (r - 1)) = (r / (r - 1)) * (1 / (n : ℝ)) by
    rw [div_mul_div_comm, mul_one, mul_comm (r - 1)]]
  exact (tendsto_uFun_zero_of_pos_exp (Or.inr hr)).mul
    (tendsto_vFun_zero_of_pos hn (zero_lt_one.trans hr))

/-- Limit `wS n r s → +∞` as `s → +∞` for `r < 0` (`1 < n`). -/
theorem tendsto_wS_atTop_of_neg {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : r < 0) :
    Tendsto (wS n r) atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : 0 < -(1 / r) := neg_pos.mpr (one_div_neg.mpr hr)
  have h1r : 0 < 1 - 1 / r := by linarith
  have hu_num : Tendsto (fun s : ℝ ↦ s ^ (-(1 / r)) - s⁻¹) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_rpow_atTop hp).atTop_add tendsto_inv_atTop_zero.neg
  have hu_den : Tendsto (fun s : ℝ ↦ (1 - 1 / r) * (1 - s⁻¹)) atTop (𝓝 (1 - 1 / r)) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_inv_atTop_zero.const_sub (1 : ℝ)).const_mul (1 - 1 / r)
  have hu : Tendsto (uFun r) atTop atTop := by
    refine (hu_num.atTop_mul_pos (inv_pos.mpr h1r) (hu_den.inv₀ h1r.ne')).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with s hs
    rw [uFun_of_ne_one r hs.ne', rpow_one_sub_eq_mul (one_pos.trans hs), ← div_eq_mul_inv]
    field_simp [(one_pos.trans hs).ne', h1r.ne', sub_ne_zero.mpr hs.ne']
  have hv_pow : Tendsto (fun s : ℝ ↦ s ^ (1 / r)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop hp
  have hv : Tendsto (vFun n r) atTop (𝓝 (1 / (n : ℝ))) := by
    rw [vFun_def]
    simpa only [mul_zero, zero_add, one_div] using
      ((hv_pow.const_mul ((n : ℝ) - 1)).add_const 1).div_const (n : ℝ)
  rw [wS_def]
  exact hu.atTop_mul_pos (one_div_pos.mpr hn_pos) hv

/-- Limit `wS n r s → r * (n - 1) / (n * (r - 1))` as `s → +∞` for `1 < r` (`0 < n`). -/
theorem tendsto_wS_atTop_of_gt_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 < r) :
    Tendsto (wS n r) atTop (𝓝 (r * ((n : ℝ) - 1) / ((n : ℝ) * (r - 1)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1r : 0 < 1 - 1 / r := by have := (div_lt_one hr0).mpr hr; linarith
  have h_fac : Tendsto (fun _ : ℝ ↦ 1 / ((n : ℝ) * (1 - 1 / r))) atTop
      (𝓝 (1 / ((n : ℝ) * (1 - 1 / r)))) := tendsto_const_nhds
  have h_s : Tendsto (fun s : ℝ ↦ (1 - s⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, inv_one] using
      (tendsto_inv_atTop_zero.const_sub (1 : ℝ)).inv₀ (by norm_num)
  have h_p1 : Tendsto (fun s : ℝ ↦ s ^ (-1 / r)) atTop (𝓝 0) := by
    simpa only [← neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hr0)
  have h_p2 : Tendsto (fun s : ℝ ↦ s ^ (1 / r - 1)) atTop (𝓝 0) := by
    simpa only [show -(1 - 1 / r) = 1 / r - 1 by ring] using tendsto_rpow_neg_atTop h1r
  have h_sum : Tendsto (fun s : ℝ ↦ ((n : ℝ) - 1) + s ^ (-1 / r) -
      ((n : ℝ) - 1) * s ^ (1 / r - 1) - s⁻¹) atTop (𝓝 ((n : ℝ) - 1)) := by
    simpa only [add_zero, mul_zero, sub_zero] using
      (((h_p1.const_add ((n : ℝ) - 1)).sub (h_p2.const_mul _)).sub tendsto_inv_atTop_zero)
  have hlim : (1 / ((n : ℝ) * (1 - 1 / r))) * (1 * ((n : ℝ) - 1)) =
      r * ((n : ℝ) - 1) / ((n : ℝ) * (r - 1)) := by
    field_simp [hn_pos.ne', hr0.ne', (sub_pos.mpr hr).ne', h1r.ne']
  rw [← hlim]
  refine (h_fac.mul (h_s.mul h_sum)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hs0 : 0 < s := one_pos.trans hs
  rw [wS_apply, uFun_of_ne_one r hs.ne', vFun_apply]
  have hs_mul : s ^ (1 - 1 / r) * s ^ (1 / r) = s := by
    rw [← Real.rpow_add hs0, sub_add_cancel, Real.rpow_one]
  have hs1 : s ^ (1 - 1 / r) = s * s ^ (-1 / r) := by
    simpa only [neg_div] using rpow_one_sub_eq_mul (a := 1 / r) hs0
  have hs2 : s ^ (1 / r) = s * s ^ (1 / r - 1) := by
    calc s ^ (1 / r) = s ^ ((1 : ℝ) + (1 / r - 1)) := by ring_nf
      _ = s ^ (1 : ℝ) * s ^ (1 / r - 1) := Real.rpow_add hs0 _ _
      _ = s * s ^ (1 / r - 1) := by rw [Real.rpow_one]
  have h_lhs : (s ^ (1 - 1 / r) - 1) * (((n : ℝ) - 1) * s ^ (1 / r) + 1) =
      s * (((n : ℝ) - 1) + s ^ (-1 / r) - ((n : ℝ) - 1) * s ^ (1 / r - 1) - s⁻¹) := by
    calc (s ^ (1 - 1 / r) - 1) * (((n : ℝ) - 1) * s ^ (1 / r) + 1)
        = ((n : ℝ) - 1) * (s ^ (1 - 1 / r) * s ^ (1 / r)) + s ^ (1 - 1 / r) -
            ((n : ℝ) - 1) * s ^ (1 / r) - 1 := by ring
      _ = ((n : ℝ) - 1) * s + s * s ^ (-1 / r) - ((n : ℝ) - 1) * (s * s ^ (1 / r - 1)) - 1 := by
          rw [hs_mul, hs1, hs2]
      _ = s * (((n : ℝ) - 1) + s ^ (-1 / r) - ((n : ℝ) - 1) * s ^ (1 / r - 1) - s⁻¹) := by
          field_simp [hs0.ne']
  rw [div_mul_div_comm, h_lhs]
  field_simp [hs0.ne', hn_pos.ne', h1r.ne', sub_ne_zero.mpr hs.ne']

/-- Strict monotonicity of `wS n 2` on `[0, ∞)` when `2 < n`. -/
theorem wS_strictMonoOn_two {n : ℕ} (hn : 2 < n) :
    StrictMonoOn (wS n 2) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [wS_two_eq (by omega) hs₁, wS_two_eq (by omega) hs₂, ← sub_pos]
  set a := √s₁; set b := √s₂
  have ha1 : 0 < a + 1 := by positivity
  have hb1 : 0 < b + 1 := by positivity
  rw [show 2 * (((n : ℝ) - 1) * b + 1) / ((n : ℝ) * (b + 1)) -
      2 * (((n : ℝ) - 1) * a + 1) / ((n : ℝ) * (a + 1)) =
      2 * ((n : ℝ) - 2) * (b - a) / ((n : ℝ) * (b + 1) * (a + 1)) by
        field_simp [hn_pos.ne', hb1.ne', ha1.ne']; ring]
  exact div_pos (mul_pos (mul_pos two_pos hn2) (sub_pos.mpr (Real.sqrt_lt_sqrt hs₁ hlt)))
    (mul_pos (mul_pos hn_pos hb1) ha1)

end Papers.arxiv_2405_11947
