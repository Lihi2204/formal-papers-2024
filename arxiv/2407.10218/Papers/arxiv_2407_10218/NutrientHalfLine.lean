module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nutrient Half-Line Comparison and Existence on `(-∞, 0]`

Formalizes under standard Lean axioms the negative-half-line nutrient existence, uniqueness, and
exponential comparison theory (`prop-EXUN`, `r:sigma12`), together with reusable ODE gluing and
barrier lemmas on `(-∞, 0]`.

## Main declarations

* `Papers.«arxiv-2407.10218».nutrient_negHalfLine_unique`: uniqueness of bounded solutions to the
  nutrient ODE on `(-∞, 0]`.
* `Papers.«arxiv-2407.10218».nutrient_negHalfLine_bounds`: positivity, monotonicity, exponential
  comparison bounds, derivative decay, and integral tail bound for nutrient solutions on `(-∞, 0]`.
* `Papers.«arxiv-2407.10218».exists_unique_nutrient_negHalfLine`: existence, exponential
  comparison, and derivative estimates on `(-∞, 0]`.
* `Papers.«arxiv-2407.10218».nutrientProfile`: canonical nutrient profile on `(-∞, 0]` associated
  with a bounded continuous bacteria profile `β`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 3):
  `prop-EXUN`, `r:sigma12`, `eq-bound-n`, `eq-eta0`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter Metric Set Topology
open scoped NNReal

section SharedODEHelpers

/-- Gluing two ODE solutions on `[a, t]` and `[t, b]` that agree at `t` into a solution on
`[a, b]`. -/
theorem ode_glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    {Y X : ℝ → E} (hYt : Y t = X t)
    (hY : ∀ ξ ∈ Icc a t, HasDerivWithinAt Y (F ξ (Y ξ)) (Icc a t) ξ)
    (hX : ∀ ξ ∈ Icc t b, HasDerivWithinAt X (F ξ (X ξ)) (Icc t b) ξ) :
    let Z : ℝ → E := fun ξ ↦ if ξ ≤ t then Y ξ else X ξ
    (∀ ξ ∈ Icc a t, Z ξ = Y ξ) ∧ (∀ ξ ∈ Icc t b, Z ξ = X ξ) ∧
      ∀ ξ ∈ Icc a b, HasDerivWithinAt Z (F ξ (Z ξ)) (Icc a b) ξ := by
  intro Z
  have hZL : ∀ ξ ∈ Icc a t, Z ξ = Y ξ := fun ξ hξ ↦ by simp [Z, hξ.2]
  have hZR : ∀ ξ ∈ Icc t b, Z ξ = X ξ := fun ξ hξ ↦ by
    dsimp [Z]; split_ifs with hle
    · rw [le_antisymm hle hξ.1, hYt]
    · rfl
  refine ⟨hZL, hZR, fun ξ hξ ↦ ?_⟩
  rcases lt_trichotomy ξ t with hlt | hEq | hgt
  · have hZY : Z =ᶠ[𝓝[Icc a b] ξ] Y :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun s hs ↦ by
        simp [Z, (mem_Iio.mp hs).le]
    have hdY := (hY ξ ⟨hξ.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds hlt))
        fun s hs ↦ ⟨hs.1.1, (mem_Iio.mp hs.2).le⟩)
    rw [hZL ξ ⟨hξ.1, hlt.le⟩]
    exact hdY.congr_of_eventuallyEq hZY (hZL ξ ⟨hξ.1, hlt.le⟩)
  · subst hEq
    rw [(Icc_union_Icc_eq_Icc hat htb).symm]
    have hdL : HasDerivWithinAt Z (F ξ (Z ξ)) (Icc a ξ) ξ := by
      rw [hZL ξ ⟨hat, le_rfl⟩]; exact (hY ξ ⟨hat, le_rfl⟩).congr hZL (hZL ξ ⟨hat, le_rfl⟩)
    have hdR : HasDerivWithinAt Z (F ξ (Z ξ)) (Icc ξ b) ξ := by
      rw [hZR ξ ⟨le_rfl, htb⟩]; exact (hX ξ ⟨le_rfl, htb⟩).congr hZR (hZR ξ ⟨le_rfl, htb⟩)
    exact hdL.union hdR
  · have hZX : Z =ᶠ[𝓝[Icc a b] ξ] X :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hs ↦ by
        simp [Z, not_le.mpr (mem_Ioi.mp hs)]
    have hdX := (hX ξ ⟨hgt.le, hξ.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds hgt))
        fun s hs ↦ ⟨(mem_Ioi.mp hs.2).le, hs.1.2⟩)
    rw [hZR ξ ⟨hgt.le, hξ.2⟩]
    exact hdX.congr_of_eventuallyEq hZX (hZR ξ ⟨hgt.le, hξ.2⟩)

/-- Glue a compatible sequence of ODE solutions on `[b - n * h, b]` into a global solution on
`Iic b`. -/
theorem glue_Icc_seq_to_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {b h : ℝ} (hh : 0 < h) (Xseq : ℕ → ℝ → E)
    (hD : ∀ n : ℕ, ∀ ξ ∈ Icc (b - (n : ℝ) * h) b,
      HasDerivWithinAt (Xseq n) (F ξ (Xseq n ξ)) (Icc (b - (n : ℝ) * h) b) ξ)
    (hcompat : ∀ n m : ℕ, n ≤ m → EqOn (Xseq n) (Xseq m) (Icc (b - (n : ℝ) * h) b)) :
    let X : ℝ → E := fun ξ ↦ Xseq (Nat.ceil ((b - ξ) / h) + 1) ξ
    (∀ n : ℕ, EqOn X (Xseq n) (Icc (b - (n : ℝ) * h) b)) ∧
      ∀ ξ ≤ b, HasDerivWithinAt X (F ξ (X ξ)) (Iic b) ξ := by
  intro X
  have hX_eq : ∀ n : ℕ, EqOn X (Xseq n) (Icc (b - (n : ℝ) * h) b) := by
    intro n ξ hξ
    set k : ℕ := Nat.ceil ((b - ξ) / h) + 1
    set N : ℕ := max n k
    have hξk : b - (k : ℝ) * h ≤ ξ := by
      have h1 : b - ξ ≤ (Nat.ceil ((b - ξ) / h) : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
      have : (k : ℝ) = (Nat.ceil ((b - ξ) / h) : ℝ) + 1 := by push_cast [k]; ring
      nlinarith
    change Xseq k ξ = Xseq n ξ
    rw [hcompat k N (le_max_right n k) ⟨hξk, hξ.2⟩, ← hcompat n N (le_max_left n k) hξ]
  refine ⟨hX_eq, fun ξ hξ ↦ ?_⟩
  set n : ℕ := Nat.ceil ((b - ξ) / h) + 2
  have hlt : b - (n : ℝ) * h < ξ := by
    have h1 : b - ξ ≤ (Nat.ceil ((b - ξ) / h) : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
    have : (n : ℝ) = (Nat.ceil ((b - ξ) / h) : ℝ) + 2 := by push_cast [n]; ring
    nlinarith
  have hmem : Icc (b - (n : ℝ) * h) b ∈ 𝓝[Iic b] ξ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hlt)) fun s hs ↦ ⟨hs.2.le, hs.1⟩
  have hXξ : X ξ = Xseq n ξ := hX_eq n ⟨hlt.le, hξ⟩
  rw [hXξ]
  exact ((hD n ξ ⟨hlt.le, hξ⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    (Filter.mem_of_superset hmem fun s hs ↦ hX_eq n hs) hXξ

/-- Backward barrier lemma: if `g` is differentiable within `[a, b]` (`a < b`) with derivative `g'`,
`g b ≤ 0`, `0 < g' b`, and `g s = 0 → 0 < g' s` on `[a, b)`, then `g s < 0` on `[a, b)`. -/
theorem ode_barrier_lt_zero_left {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hgb : g b ≤ 0) (hg'b : 0 < g' b)
    (hzero : ∀ s ∈ Ico a b, g s = 0 → 0 < g' s) :
    ∀ s ∈ Ico a b, g s < 0 := by
  have hg_cont : ContinuousOn g (Icc a b) := fun s hs ↦ (hg s hs).continuousWithinAt
  have hslope_b := (hasDerivWithinAt_iff_tendsto_slope.mp (hg b ⟨hab.le, le_rfl⟩)).mono_left
    (nhdsWithin_mono _ fun t (ht : t ∈ Ioo a b) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope_b (Ioi_mem_nhds hg'b))
  set δ : ℝ := min δ₀ ((b - a) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hneg_near : ∀ t ∈ Ioo (b - δ) b, g t < 0 := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo a b := ⟨by linarith [ht.1, min_le_right δ₀ ((b - a) / 2)], ht.2⟩
    have hpos : 0 < slope g b t := hball ⟨mem_ball_iff_norm.mpr (by
      rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [ht.1, min_le_left δ₀ ((b - a) / 2)]), ht_Ioo⟩
    rw [slope_def_field] at hpos
    have hmul := mul_neg_of_pos_of_neg hpos (sub_neg.mpr ht.2)
    rw [div_mul_cancel₀ _ (sub_neg.mpr ht.2).ne] at hmul
    linarith
  by_contra! h
  obtain ⟨s₀, hs₀, hnn⟩ := h
  have hs₀_le : s₀ ≤ b - δ / 2 := by
    by_contra! hgt; exact absurd hnn (not_le.mpr (hneg_near s₀ ⟨by linarith, hs₀.2⟩))
  let S : Set ℝ := Icc a (b - δ / 2) ∩ g ⁻¹' Ici 0
  have hS_closed : IsClosed S :=
    (hg_cont.mono fun s (hs : s ∈ Icc a (b - δ / 2)) ↦
      ⟨hs.1, hs.2.trans (by linarith)⟩).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := ⟨b - δ / 2, fun _ hs ↦ hs.1.2⟩
  let s₁ : ℝ := sSup S
  have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem ⟨s₀, ⟨hs₀.1, hs₀_le⟩, hnn⟩ hS_bdd
  have hs₁_lt : s₁ < b := hs₁_mem.1.2.trans_lt (by linarith)
  have hg_neg_right : ∀ t ∈ Ioo s₁ b, g t < 0 := fun t ht ↦ by
    rcases le_or_gt t (b - δ / 2) with hle | hgt
    · by_contra! hnn1; exact ht.1.not_ge (le_csSup hS_bdd ⟨⟨hs₁_mem.1.1.trans ht.1.le, hle⟩, hnn1⟩)
    · exact hneg_near t ⟨by linarith, ht.2⟩
  have hg_le : g s₁ ≤ 0 := by
    have hc : Tendsto g (𝓝[>] s₁) (𝓝 (g s₁)) :=
      (hg_cont s₁ ⟨hs₁_mem.1.1, hs₁_lt.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₁_lt)
          fun t ht ↦ ⟨hs₁_mem.1.1.trans ht.1.le, ht.2.le⟩))
    exact le_of_tendsto hc (Filter.Eventually.mono (Ioo_mem_nhdsGT hs₁_lt)
      fun t ht ↦ (hg_neg_right t ht).le)
  have hg_eq : g s₁ = 0 := le_antisymm hg_le hs₁_mem.2
  have hslope_s₁ : Tendsto (slope g s₁) (𝓝[>] s₁) (𝓝 (g' s₁)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hg s₁ ⟨hs₁_mem.1.1, hs₁_lt.le⟩)).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₁_lt)
        fun t ht ↦ ⟨⟨hs₁_mem.1.1.trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
  have hg'_le : g' s₁ ≤ 0 := le_of_tendsto hslope_s₁
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hs₁_lt) fun t ht ↦ by
      rw [slope_def_field, hg_eq, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hg_neg_right t ht).le (sub_pos.mpr ht.1).le)
  linarith [hzero s₁ ⟨hs₁_mem.1.1, hs₁_lt⟩ hg_eq]

/-- Any monotone function on `Iio b` bounded below converges to its infimum as `x → -∞`. -/
private theorem tendsto_atBot_sInf_of_monotoneOn {f : ℝ → ℝ} {b : ℝ}
    (hmono : MonotoneOn f (Iio b)) (hbdd : BddBelow (f '' Iio b)) :
    Tendsto f atBot (𝓝 (sInf (f '' Iio b))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := f '' Iio b)
    ⟨f (b - 1), b - 1, sub_one_lt b, rfl⟩ (lt_add_of_pos_right _ hε)
  refine Filter.eventually_atBot.mpr ⟨x₁, fun x hx ↦ ?_⟩
  have hle1 : sInf (f '' Iio b) ≤ f x := csInf_le hbdd ⟨x, hx.trans_lt hx₁, rfl⟩
  have hle2 : f x ≤ f x₁ := hmono (hx.trans_lt hx₁) hx₁ hx
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

/-- Any antitone function on `Iic b` bounded above converges to its supremum as `x → -∞`. -/
theorem tendsto_atBot_sSup_of_antitoneOn {f : ℝ → ℝ} {b : ℝ}
    (hanti : AntitoneOn f (Iic b)) (hbdd : BddAbove (f '' Iic b)) :
    Tendsto f atBot (𝓝 (sSup (f '' Iic b))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (s := f '' Iic b)
    ⟨f b, b, le_rfl, rfl⟩ (sub_lt_self _ hε)
  refine Filter.eventually_atBot.mpr ⟨x₁, fun x hx ↦ ?_⟩
  have hle1 : f x₁ ≤ f x := hanti (hx.trans hx₁) hx₁ hx
  have hle2 : f x ≤ sSup (f '' Iic b) := le_csSup hbdd ⟨x, hx.trans hx₁, rfl⟩
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

end SharedODEHelpers

section NutrientHalfLine

/-- First and second derivatives of `fun t ↦ u t - v t` at `s < 0` for `C²` functions on `Iic 0`. -/
private theorem deriv_sub_C2 {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Iic 0))
    (hv : ContDiffOn ℝ 2 v (Iic 0)) {s : ℝ} (hs : s < 0) :
    deriv (fun t ↦ u t - v t) s = deriv u s - deriv v s ∧
      deriv (deriv (fun t ↦ u t - v t)) s = deriv (deriv u) s - deriv (deriv v) s := by
  have hnhds : Iic (0 : ℝ) ∈ 𝓝 s := Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self
  have hdu := (hu.differentiableOn (by norm_num) s hs.le).differentiableAt hnhds
  have hdv := (hv.differentiableOn (by norm_num) s hs.le).differentiableAt hnhds
  have hd2_of : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Iic 0) → DifferentiableAt ℝ (deriv f) s := by
    intro f hf
    have h1 := ((hf.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).differentiableOn one_ne_zero s
      hs.le).differentiableAt hnhds
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact (derivWithin_of_mem_nhds (Filter.mem_of_superset (Iio_mem_nhds ht)
      Iio_subset_Iic_self)).symm
  have hd_sub : deriv (fun t ↦ u t - v t) =ᶠ[𝓝 s] fun t ↦ deriv u t - deriv v t := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    have hnt : Iic (0 : ℝ) ∈ 𝓝 t :=
      Filter.mem_of_superset (Iio_mem_nhds ht) Iio_subset_Iic_self
    exact deriv_sub ((hu.differentiableOn (by norm_num) t ht.le).differentiableAt hnt)
      ((hv.differentiableOn (by norm_num) t ht.le).differentiableAt hnt)
  exact ⟨deriv_sub hdu hdv, by rw [hd_sub.deriv_eq]; exact deriv_sub (hd2_of hu) (hd2_of hv)⟩

/-- Second derivative test at an interior local maximum of a `C²` function on `Iic 0`. -/
private theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Iic 0)) {x : ℝ} (hx : x < 0) (hmax : IsLocalMax f x) :
    deriv f x = 0 ∧ deriv (deriv f) x ≤ 0 := by
  have hd0 : deriv f x = 0 := hmax.deriv_eq_zero
  refine ⟨hd0, ?_⟩
  by_contra! hpos
  have heq : derivWithin f (Iic 0) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact derivWithin_of_mem_nhds (Filter.mem_of_superset (Iio_mem_nhds ht) Iio_subset_Iic_self)
  have hdiff_d : DifferentiableAt ℝ (deriv f) x :=
    (((hf.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).differentiableOn one_ne_zero x
      hx.le).differentiableAt (Filter.mem_of_superset (Iio_mem_nhds hx)
      Iio_subset_Iic_self)).congr_of_eventuallyEq heq.symm
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff_d.hasDerivAt).mono_left
    (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  have hpos_ev : ∀ᶠ t in 𝓝[>] x, 0 < deriv f t := by
    filter_upwards [hslope (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht hgt
    have ht' : 0 < (deriv f t - deriv f x) / (t - x) := by simpa [slope_def_field] using ht
    rw [hd0, sub_zero] at ht'
    exact (div_pos_iff_of_pos_right (sub_pos.mpr (mem_Ioi.mp hgt))).mp ht'
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hpos_ev
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ : ℝ := min (min δ₁ δ₂) (-x / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hδx : δ ≤ -x / 2 := min_le_right _ _
  obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x < x + δ / 2)
    (hf.continuousOn.mono fun t ht ↦ show t ≤ 0 by linarith [ht.2])
    (fun t ht ↦ by
      have ht0 : t < 0 := by linarith [ht.2]
      exact ((hf.differentiableOn (by norm_num) t ht0.le).differentiableAt
        (Filter.mem_of_superset (Iio_mem_nhds ht0) Iio_subset_Iic_self)).hasDerivAt)
  have hξ_pos : 0 < deriv f ξ := hball₁ ⟨mem_ball_iff_norm.mpr (by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [hξ.2, (min_le_left (min δ₁ δ₂) (-x / 2)).trans (min_le_left δ₁ δ₂)]), hξ.1⟩
  have hf_le : f (x + δ / 2) ≤ f x := hball₂ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith [(min_le_left (min δ₁ δ₂) (-x / 2)).trans (min_le_right δ₁ δ₂)])
  have hslope_le : (f (x + δ / 2) - f x) / (x + δ / 2 - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf_le) (by linarith)
  linarith

/-- Maximum principle on `Iic 0` for `C²` functions with `w 0 ≤ 0` and `w(-∞) = 0`. -/
private theorem nonpos_on_Iic_of_ode_max_principle {c : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Iic 0)) (hw0 : w 0 ≤ 0) (hw_bot : Tendsto w atBot (𝓝 0))
    (hmp : ∀ ξ < 0, 0 < w ξ → deriv w ξ = 0 →
      0 < deriv (deriv w) ξ + c * deriv w ξ) :
    ∀ ξ ≤ 0, w ξ ≤ 0 := by
  by_contra! h
  obtain ⟨ξ₀, hξ₀_le, hξ₀_pos⟩ := h
  have hξ₀_lt : ξ₀ < 0 := lt_of_le_of_ne hξ₀_le fun heq ↦ by linarith [heq ▸ hξ₀_pos]
  obtain ⟨R, hR⟩ := eventually_atBot.mp (hw_bot (Iio_mem_nhds hξ₀_pos))
  set a : ℝ := min R (ξ₀ - 1)
  have ha_lt : a < ξ₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ξm, hξm_mem, hξm_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (ha_lt.trans hξ₀_lt).le) (hw.continuousOn.mono fun _ ht ↦ ht.2)
  have hξm_ge : w ξ₀ ≤ w ξm := hξm_max ⟨ha_lt.le, hξ₀_le⟩
  have hξm_pos : 0 < w ξm := hξ₀_pos.trans_le hξm_ge
  have hξm_lt0 : ξm < 0 := lt_of_le_of_ne hξm_mem.2 fun heq ↦ by linarith [heq ▸ hξm_pos]
  have hξm_gta : a < ξm := lt_of_le_of_ne hξm_mem.1 fun heq ↦ by
    have hwa : w a < w ξ₀ := hR a (min_le_left _ _); linarith [heq ▸ hξm_ge]
  obtain ⟨hd1, hd2⟩ := second_deriv_nonpos_of_isLocalMax hw hξm_lt0
    (Filter.mem_of_superset (Ioo_mem_nhds hξm_gta hξm_lt0) fun t ht ↦ hξm_max ⟨ht.1.le, ht.2.le⟩)
  have hstrict := hmp ξm hξm_lt0 hξm_pos hd1
  rw [hd1, mul_zero, add_zero] at hstrict; linarith

/-- Maximum principle on `[a, 0]` (`a < 0`) for `C²` functions on `Iic 0`. -/
private theorem nonpos_on_Icc_of_ode_max_principle {c a : ℝ} (ha : a < 0) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Iic 0)) (hwa : w a ≤ 0) (hw0 : w 0 ≤ 0)
    (hmp : ∀ ξ ∈ Ioo a 0, 0 < w ξ → deriv w ξ = 0 →
      0 < deriv (deriv w) ξ + c * deriv w ξ) :
    ∀ ξ ∈ Icc a 0, w ξ ≤ 0 := by
  by_contra! h
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_pos⟩ := h
  obtain ⟨ξm, hξm_mem, hξm_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha.le) (hw.continuousOn.mono fun _ ht ↦ ht.2)
  have hξm_pos : 0 < w ξm := hξ₀_pos.trans_le (hξm_max hξ₀_mem)
  have hξm_lt0 : ξm < 0 := lt_of_le_of_ne hξm_mem.2 fun heq ↦ by linarith [heq ▸ hξm_pos]
  have hξm_gta : a < ξm := lt_of_le_of_ne hξm_mem.1 fun heq ↦ by linarith [heq ▸ hξm_pos]
  obtain ⟨hd1, hd2⟩ := second_deriv_nonpos_of_isLocalMax hw hξm_lt0
    (Filter.mem_of_superset (Ioo_mem_nhds hξm_gta hξm_lt0) fun t ht ↦ hξm_max ⟨ht.1.le, ht.2.le⟩)
  have hstrict := hmp ξm ⟨hξm_gta, hξm_lt0⟩ hξm_pos hd1
  rw [hd1, mul_zero, add_zero] at hstrict; linarith

/-- At `ξ < 0`, `derivWithin` agrees with `deriv` for `η` and `η'`. -/
theorem nutrientODE_interior {c : ℝ} {η β : ℝ → ℝ}
    (hη : IsNutrientODE c (Iic 0) η β) {ξ : ℝ} (hξ : ξ < 0) :
    derivWithin η (Iic 0) ξ = deriv η ξ ∧
      derivWithin (derivWithin η (Iic 0)) (Iic 0) ξ = deriv (deriv η) ξ ∧
      deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ := by
  rw [isNutrientODE_iff] at hη
  have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ := Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self
  have hd1 : derivWithin η (Iic 0) ξ = deriv η ξ := derivWithin_of_mem_nhds hmem
  have heq : derivWithin η (Iic 0) =ᶠ[𝓝 ξ] deriv η := by
    filter_upwards [Iio_mem_nhds hξ] with t ht
    exact derivWithin_of_mem_nhds (Filter.mem_of_superset (Iio_mem_nhds ht) Iio_subset_Iic_self)
  have hd2 : derivWithin (derivWithin η (Iic 0)) (Iic 0) ξ = deriv (deriv η) ξ := by
    rw [derivWithin_of_mem_nhds hmem]; exact heq.deriv_eq
  have hode := hη.2 ξ hξ.le
  rw [hd1, hd2] at hode
  exact ⟨hd1, hd2, by linarith⟩

/-- Uniqueness of bounded solutions to the nutrient ODE `η'' + c η' - η β = 0` on `(-∞, 0]`. -/
theorem nutrient_negHalfLine_unique {c : ℝ} {β η₁ η₂ : ℝ → ℝ}
    (hβ_pos : ∀ ξ ≤ 0, 0 < β ξ)
    (hη₁ : IsNutrientODE c (Iic 0) η₁ β) (hη₂ : IsNutrientODE c (Iic 0) η₂ β)
    (h0 : η₁ 0 = η₂ 0)
    (hbot₁ : Tendsto η₁ atBot (𝓝 0)) (hbot₂ : Tendsto η₂ atBot (𝓝 0)) :
    EqOn η₁ η₂ (Iic 0) := by
  have hle : ∀ {u v : ℝ → ℝ}, IsNutrientODE c (Iic 0) u β → IsNutrientODE c (Iic 0) v β →
      u 0 = v 0 → Tendsto u atBot (𝓝 0) → Tendsto v atBot (𝓝 0) →
      ∀ ξ ≤ 0, u ξ ≤ v ξ := by
    intro u v hu hv huv hu_bot hv_bot ξ hξ
    have hsub : ∀ s ≤ 0, u s - v s ≤ 0 := by
      refine nonpos_on_Iic_of_ode_max_principle (c := c) (w := fun s ↦ u s - v s)
        ((isNutrientODE_iff.mp hu).1.sub (isNutrientODE_iff.mp hv).1)
        (by linarith) (by simpa using hu_bot.sub hv_bot) ?_
      intro s hs hpos _
      have hds := deriv_sub_C2 (isNutrientODE_iff.mp hu).1 (isNutrientODE_iff.mp hv).1 hs
      rw [hds.1, hds.2]
      have : deriv (deriv u) s - deriv (deriv v) s + c * (deriv u s - deriv v s) =
          (u s - v s) * β s := by
        linarith [(nutrientODE_interior hu hs).2.2, (nutrientODE_interior hv hs).2.2]
      rw [this]; exact mul_pos hpos (hβ_pos s hs.le)
    linarith [hsub ξ hξ]
  intro ξ hξ
  exact le_antisymm (hle hη₁ hη₂ h0 hbot₁ hbot₂ ξ hξ) (hle hη₂ hη₁ h0.symm hbot₂ hbot₁ ξ hξ)

/-- Auxiliary exponential profile `ξ ↦ η₀ * exp (sigmaRate c r * ξ)` solves `S'' + c S' = r S`. -/
private theorem exp_profile_ode {c r η₀ : ℝ} (hc : 0 < c) (hr : 0 < r) :
    let S : ℝ → ℝ := fun ξ ↦ η₀ * Real.exp (sigmaRate c r * ξ)
    ContDiff ℝ 2 S ∧
      (∀ ξ, deriv S ξ = η₀ * sigmaRate c r * Real.exp (sigmaRate c r * ξ)) ∧
      (∀ ξ, deriv (deriv S) ξ + c * deriv S ξ = r * S ξ) := by
  intro S
  set ν := sigmaRate c r
  have hS : ContDiff ℝ 2 S :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hd1 : ∀ ξ, deriv S ξ = η₀ * ν * Real.exp (ν * ξ) := fun ξ ↦ by
    have h : HasDerivAt S (η₀ * (Real.exp (ν * ξ) * (ν * 1))) ξ :=
      (((hasDerivAt_id ξ).const_mul ν).exp).const_mul η₀
    rw [h.deriv]; ring
  have hd2 : ∀ ξ, deriv (deriv S) ξ = η₀ * ν ^ 2 * Real.exp (ν * ξ) := fun ξ ↦ by
    rw [(funext hd1 : deriv S = fun t ↦ η₀ * ν * Real.exp (ν * t))]
    have h : HasDerivAt (fun t ↦ η₀ * ν * Real.exp (ν * t))
        (η₀ * ν * (Real.exp (ν * ξ) * (ν * 1))) ξ :=
      (((hasDerivAt_id ξ).const_mul ν).exp).const_mul (η₀ * ν)
    rw [h.deriv]; ring
  refine ⟨hS, hd1, fun ξ ↦ ?_⟩
  rw [hd1, hd2]
  have hquad : ν ^ 2 + c * ν = r := sigmaRate_sq_add_mul hc hr.le
  linear_combination η₀ * Real.exp (ν * ξ) * hquad

/-- Comparison, positivity, monotonicity, derivative decay, and integral tail estimates for any
solution `η` of `IsNutrientODE c (Iic 0) η β` with `η 0 = η₀ > 0` and `η(-∞) = 0`. -/
theorem nutrient_negHalfLine_bounds {c m M η₀ : ℝ} (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M)
    (hη₀ : 0 < η₀) {β η : ℝ → ℝ} (hβ_bd : ∀ ξ ≤ 0, m ≤ β ξ ∧ β ξ ≤ M)
    (hη : IsNutrientODE c (Iic 0) η β) (hη0 : η 0 = η₀) (hbot : Tendsto η atBot (𝓝 0)) :
    (∀ ξ ≤ 0, 0 < η ξ) ∧
      (∀ ξ ≤ 0, η₀ * Real.exp (sigmaRate c M * ξ) ≤ η ξ ∧
        η ξ ≤ η₀ * Real.exp (sigmaRate c m * ξ)) ∧
      η₀ * sigmaRate c m ≤ derivWithin η (Iic 0) 0 ∧
      derivWithin η (Iic 0) 0 ≤ η₀ * sigmaRate c M ∧
      Tendsto (deriv η) atBot (𝓝 0) ∧
      (∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) ∧
      (∀ ξ < 0, 0 < deriv η ξ) ∧
      (∀ ξ ≤ 0, derivWithin η (Iic 0) ξ + c * η ξ ≤
        (M * η₀ / sigmaRate c m) * Real.exp (sigmaRate c m * ξ)) := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hη_C2 : ContDiffOn ℝ 2 η (Iic 0) := (isNutrientODE_iff.mp hη).1
  have hνm_pos : 0 < sigmaRate c m := sigmaRate_pos hc hm
  have hνM_pos : 0 < sigmaRate c M := sigmaRate_pos hc hM
  have hη_nonneg : ∀ ξ ≤ 0, 0 ≤ η ξ := by
    have hneg : ∀ ξ ≤ 0, -η ξ ≤ 0 := by
      refine nonpos_on_Iic_of_ode_max_principle (c := c) (w := fun s ↦ -η s) hη_C2.neg
        (by linarith) (by simpa using hbot.neg) ?_
      intro s hs hpos _
      rw [(funext fun _ ↦ deriv.neg : deriv (fun t ↦ -η t) = fun t ↦ -deriv η t)]
      have hd2 : deriv (fun t ↦ -deriv η t) s = -deriv (deriv η) s := deriv.neg
      rw [hd2]; nlinarith [(nutrientODE_interior hη hs).2.2, hm.trans_le (hβ_bd s hs.le).1]
    exact fun ξ hξ ↦ by linarith [hneg ξ hξ]
  let S₁ : ℝ → ℝ := fun ξ ↦ η₀ * Real.exp (sigmaRate c m * ξ)
  let S₂ : ℝ → ℝ := fun ξ ↦ η₀ * Real.exp (sigmaRate c M * ξ)
  have hS₁ := exp_profile_ode (η₀ := η₀) hc hm
  have hS₂ := exp_profile_ode (η₀ := η₀) hc hM
  have hS₁_bot : Tendsto S₁ atBot (𝓝 0) := by
    simpa [S₁] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot hνm_pos tendsto_id)).const_mul η₀
  have hS₂_bot : Tendsto S₂ atBot (𝓝 0) := by
    simpa [S₂] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot hνM_pos tendsto_id)).const_mul η₀
  have hη_le_S₁ : ∀ ξ ≤ 0, η ξ ≤ S₁ ξ := fun ξ hξ ↦ by
    have hsub : ∀ s ≤ 0, η s - S₁ s ≤ 0 := by
      refine nonpos_on_Iic_of_ode_max_principle (c := c) (w := fun s ↦ η s - S₁ s)
        (hη_C2.sub hS₁.1.contDiffOn) (by simp [S₁, hη0])
        (by simpa using hbot.sub hS₁_bot) ?_
      intro s hs hpos _
      have hds := deriv_sub_C2 hη_C2 hS₁.1.contDiffOn hs
      rw [hds.1, hds.2]
      nlinarith [(nutrientODE_interior hη hs).2.2, hS₁.2.2 s, (hβ_bd s hs.le).1,
        hη_nonneg s hs.le]
    linarith [hsub ξ hξ]
  have hS₂_le_η : ∀ ξ ≤ 0, S₂ ξ ≤ η ξ := fun ξ hξ ↦ by
    have hsub : ∀ s ≤ 0, S₂ s - η s ≤ 0 := by
      refine nonpos_on_Iic_of_ode_max_principle (c := c) (w := fun s ↦ S₂ s - η s)
        (hS₂.1.contDiffOn.sub hη_C2) (by simp [S₂, hη0])
        (by simpa using hS₂_bot.sub hbot) ?_
      intro s hs hpos _
      have hds := deriv_sub_C2 hS₂.1.contDiffOn hη_C2 hs
      rw [hds.1, hds.2]
      nlinarith [(nutrientODE_interior hη hs).2.2, hS₂.2.2 s, (hβ_bd s hs.le).2,
        hη_nonneg s hs.le]
    linarith [hsub ξ hξ]
  have hη_pos : ∀ ξ ≤ 0, 0 < η ξ := fun ξ hξ ↦
    lt_of_lt_of_le (mul_pos hη₀ (Real.exp_pos _)) (hS₂_le_η ξ hξ)
  have hderiv0_le : ∀ {f g : ℝ → ℝ} {df dg : ℝ}, f 0 = g 0 → (∀ t < 0, f t ≤ g t) →
      HasDerivWithinAt f df (Iic 0) 0 → HasDerivWithinAt g dg (Iic 0) 0 → dg ≤ df := by
    intro f g df dg h0 hle hdf hdg
    refine le_of_tendsto_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope.mp hdg).mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ⟨(mem_Iio.mp ht).le, ne_of_lt ht⟩))
      ((hasDerivWithinAt_iff_tendsto_slope.mp hdf).mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ⟨(mem_Iio.mp ht).le, ne_of_lt ht⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_lt : t < 0 := mem_Iio.mp ht
    simp only [slope_def_field, sub_zero, h0, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (by linarith [hle t ht_lt]) (inv_nonpos.mpr ht_lt.le)
  have hdη0 := (hη_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
  have hdS10 : HasDerivWithinAt S₁ (η₀ * sigmaRate c m) (Iic 0) 0 := by
    have h := ((hS₁.1.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    rw [hS₁.2.1 0, mul_zero, Real.exp_zero, mul_one] at h; exact h.hasDerivWithinAt
  have hdS20 : HasDerivWithinAt S₂ (η₀ * sigmaRate c M) (Iic 0) 0 := by
    have h := ((hS₂.1.differentiable (by norm_num)).differentiableAt (x := 0)).hasDerivAt
    rw [hS₂.2.1 0, mul_zero, Real.exp_zero, mul_one] at h; exact h.hasDerivWithinAt
  have hd0_lo : η₀ * sigmaRate c m ≤ derivWithin η (Iic 0) 0 :=
    hderiv0_le (by simp [S₁, hη0]) (fun t ht ↦ hη_le_S₁ t ht.le) hdη0 hdS10
  have hd0_hi : derivWithin η (Iic 0) 0 ≤ η₀ * sigmaRate c M :=
    hderiv0_le (by simp [S₂, hη0]) (fun t ht ↦ hS₂_le_η t ht.le) hdS20 hdη0
  let F : ℝ → ℝ := fun ξ ↦ derivWithin η (Iic 0) ξ + c * η ξ
  have hη'_C1 : ContDiffOn ℝ 1 (derivWithin η (Iic 0)) (Iic 0) :=
    hη_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
  have hF_deriv : ∀ ξ ≤ 0, HasDerivWithinAt F (η ξ * β ξ) (Iic 0) ξ := fun ξ hξ ↦
    ((hη'_C1.differentiableOn one_ne_zero ξ hξ).hasDerivWithinAt.add
      ((hη_C2.differentiableOn (by norm_num) ξ hξ).hasDerivWithinAt.const_mul c)).congr_deriv
      (by linarith [(isNutrientODE_iff.mp hη).2 ξ hξ])
  have hF_strictMono : StrictMonoOn F (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0)
      (hη'_C1.continuousOn.add (hη_C2.continuousOn.const_mul c)) ?_
    rw [interior_Iic]; intro ξ hξ
    rw [((hF_deriv ξ hξ.le).hasDerivAt
      (Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self)).deriv]
    exact mul_pos (hη_pos ξ hξ.le) (hm.trans_le (hβ_bd ξ hξ.le).1)
  have hF_diff_bound : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      F b - F a ≤ (M * η₀ / sigmaRate c m) *
        (Real.exp (sigmaRate c m * b) - Real.exp (sigmaRate c m * a)) := by
    intro a b hab hb0
    let G : ℝ → ℝ := fun ξ ↦ (M * η₀ / sigmaRate c m) * Real.exp (sigmaRate c m * ξ) - F ξ
    have hG_deriv : ∀ ξ ∈ Ioo a b,
        HasDerivAt G (M * η₀ * Real.exp (sigmaRate c m * ξ) - η ξ * β ξ) ξ := fun ξ hξ ↦ by
      have hdexp : HasDerivAt (fun t ↦ (M * η₀ / sigmaRate c m) * Real.exp (sigmaRate c m * t))
          (M * η₀ * Real.exp (sigmaRate c m * ξ)) ξ :=
        ((((hasDerivAt_id ξ).const_mul (sigmaRate c m)).exp).const_mul _).congr_deriv
          (by simp only [id_eq]; field_simp [hνm_pos.ne'])
      exact hdexp.sub ((hF_deriv ξ (hξ.2.le.trans hb0)).hasDerivAt
        (Filter.mem_of_superset (Iio_mem_nhds (hξ.2.trans_le hb0)) Iio_subset_Iic_self))
    have hG_mono : MonotoneOn G (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _
        |>.continuousOn).sub
        ((hη'_C1.continuousOn.add (hη_C2.continuousOn.const_mul c)).mono fun _ ht ↦ ht.2.trans hb0))
      (by rw [interior_Icc]; exact fun ξ hξ ↦
        (hG_deriv ξ hξ).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro ξ hξ; rw [(hG_deriv ξ hξ).deriv]
          nlinarith [hη_le_S₁ ξ (hξ.2.le.trans hb0), (hβ_bd ξ (hξ.2.le.trans hb0)).2,
            hη_nonneg ξ (hξ.2.le.trans hb0)])
    have hle := hG_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp [G] at hle; linarith
  have hF_bddBelow : BddBelow (F '' Iio 0) := ⟨F 0 - M * η₀ / sigmaRate c m, by
    rintro _ ⟨ξ, hξ, rfl⟩
    have h1 := hF_diff_bound ξ 0 (mem_Iio.mp hξ).le le_rfl
    rw [mul_zero, Real.exp_zero] at h1
    nlinarith [Real.exp_pos (sigmaRate c m * ξ), show 0 < M * η₀ / sigmaRate c m by positivity]⟩
  let L : ℝ := sInf (F '' Iio 0)
  have hF_bot : Tendsto F atBot (𝓝 L) :=
    tendsto_atBot_sInf_of_monotoneOn (hF_strictMono.monotoneOn.mono Iio_subset_Iic_self) hF_bddBelow
  have hd_bot_L : Tendsto (deriv η) atBot (𝓝 L) := by
    have h1 : Tendsto (fun ξ ↦ F ξ - c * η ξ) atBot (𝓝 (L - c * 0)) := hF_bot.sub (hbot.const_mul c)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with ξ hξ
    dsimp [F]; rw [(nutrientODE_interior hη hξ).1]; ring
  have hL_zero : L = 0 := by
    by_contra hne
    have hposL : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
    have hdiff : Tendsto (fun ξ ↦ η ξ - η (ξ - 1)) atBot (𝓝 0) := by
      simpa [sub_eq_add_neg] using
        hbot.sub (hbot.comp (tendsto_atBot_add_const_right atBot (-1) tendsto_id))
    obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hd_bot_L (|L| / 2) hposL)
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hdiff (|L| / 2) hposL)
    set x : ℝ := min (min R₁ R₂) (-1)
    have hx0 : x < 0 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope η (deriv η) (by linarith : x - 1 < x)
      (hη_C2.continuousOn.mono fun t ht ↦ ht.2.trans hx0.le)
      (fun t ht ↦ ((hη_C2.differentiableOn (by norm_num) t (ht.2.le.trans hx0.le)).differentiableAt
        (Filter.mem_of_superset (Iio_mem_nhds (ht.2.trans hx0)) Iio_subset_Iic_self)).hasDerivAt)
    have h1 : |deriv η ξ - L| < |L| / 2 :=
      hR₁ ξ (hξ.2.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : |η x - η (x - 1)| < |L| / 2 := by
      simpa [Real.dist_eq] using hR₂ x ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : deriv η ξ = η x - η (x - 1) := by
      have : (η x - η (x - 1)) / (x - (x - 1)) = η x - η (x - 1) := by ring
      linarith
    have htri := abs_sub_abs_le_abs_sub L (deriv η ξ)
    rw [abs_sub_comm] at htri; linarith [h3 ▸ h2]
  rw [hL_zero] at hF_bot hd_bot_L
  have hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ := by
    let E : ℝ → ℝ := fun ξ ↦ Real.exp (c * ξ) * derivWithin η (Iic 0) ξ
    have hE_strictMono : StrictMonoOn E (Iic 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic 0)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          hη'_C1.continuousOn) ?_
      rw [interior_Iic]; intro ξ hξ
      have hd1 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * ξ)) ξ :=
        (((hasDerivAt_id ξ).const_mul c).exp).congr_deriv (by simp only [id_eq]; ring)
      have hd2 := (hη'_C1.differentiableOn one_ne_zero ξ hξ.le).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self)
      have hmul : HasDerivAt E (Real.exp (c * ξ) * (η ξ * β ξ)) ξ := (hd1.mul hd2).congr_deriv
        (by linear_combination Real.exp (c * ξ) * (isNutrientODE_iff.mp hη).2 ξ hξ.le)
      rw [hmul.deriv]
      exact mul_pos (Real.exp_pos _) (mul_pos (hη_pos ξ hξ.le) (hm.trans_le (hβ_bd ξ hξ.le).1))
    have hE_bot : Tendsto E atBot (𝓝 0) := by
      have hprod :=
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc tendsto_id)).mul hd_bot_L
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Iio_mem_atBot (0 : ℝ)] with ξ hξ
      simp [E, (nutrientODE_interior hη hξ).1]
    intro ξ hξ
    have hξ1 : ξ - 1 ≤ 0 := by linarith
    have hE_pos : 0 < E ξ := (le_of_tendsto_of_tendsto hE_bot tendsto_const_nhds
      (Filter.Eventually.mono (Iic_mem_atBot (ξ - 1)) fun t ht ↦
        hE_strictMono.monotoneOn (ht.trans hξ1) hξ1 ht)).trans_lt
      (hE_strictMono hξ1 hξ (by linarith))
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (c * ξ))).mp hE_pos
  have hF_tail : ∀ ξ ≤ 0, F ξ ≤ (M * η₀ / sigmaRate c m) * Real.exp (sigmaRate c m * ξ) := by
    intro ξ hξ
    have hlim_lhs : Tendsto (fun a ↦ F ξ - F a) atBot (𝓝 (F ξ)) := by
      simpa using tendsto_const_nhds.sub hF_bot
    have hlim_rhs : Tendsto (fun a ↦ (M * η₀ / sigmaRate c m) *
        (Real.exp (sigmaRate c m * ξ) - Real.exp (sigmaRate c m * a))) atBot
        (𝓝 ((M * η₀ / sigmaRate c m) * Real.exp (sigmaRate c m * ξ))) := by
      simpa using (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hνm_pos tendsto_id))).const_mul (M * η₀ / sigmaRate c m)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.mono (Iic_mem_atBot ξ) fun a ha ↦ hF_diff_bound a ξ ha hξ)
  exact ⟨hη_pos, fun ξ hξ ↦ ⟨hS₂_le_η ξ hξ, hη_le_S₁ ξ hξ⟩, hd0_lo, hd0_hi, hd_bot_L,
    hη'_pos, fun ξ hξ ↦ (nutrientODE_interior hη hξ).1 ▸ hη'_pos ξ hξ.le, hF_tail⟩

/-- Global existence on `Iic 0` for the linear 2nd-order ODE `u'' + c u' - β u = 0`. -/
private theorem exists_linear_nutrient_ivp {c m M : ℝ} (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Iic 0)) (hβ_bd : ∀ ξ ≤ 0, m ≤ β ξ ∧ β ξ ≤ M)
    (x₀ : ℝ × ℝ) :
    ∃ u : ℝ → ℝ, IsNutrientODE c (Iic 0) u β ∧ u 0 = x₀.1 ∧ derivWithin u (Iic 0) 0 = x₀.2 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun ξ p ↦ (p.2, β ξ * p.1 - c * p.2)
  set K : ℝ≥0 := Real.toNNReal (max 1 (M + c))
  have hK_val : (K : ℝ) = max 1 (M + c) := Real.coe_toNNReal _ (by positivity)
  have hK_pos : (0 : ℝ) < K := by rw [hK_val]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLip : ∀ ξ ≤ 0, LipschitzWith K (F ξ) := fun ξ hξ ↦ by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, hK_val]
    have hβ_abs : |β ξ| ≤ M := by
      rw [abs_of_pos (hm.trans_le (hβ_bd ξ hξ).1)]; exact (hβ_bd ξ hξ).2
    refine ⟨(le_max_right _ _).trans (le_mul_of_one_le_left
      (le_max_of_le_left dist_nonneg) (le_max_left _ _)), ?_⟩
    rw [Real.dist_eq, show β ξ * p.1 - c * p.2 - (β ξ * q.1 - c * q.2) =
      β ξ * (p.1 - q.1) - c * (p.2 - q.2) by ring]
    calc |β ξ * (p.1 - q.1) - c * (p.2 - q.2)|
        ≤ |β ξ| * dist p.1 q.1 + c * dist p.2 q.2 := by
          simpa [abs_mul, abs_of_pos hc, Real.dist_eq] using
            abs_sub (β ξ * (p.1 - q.1)) (c * (p.2 - q.2))
      _ ≤ (M + c) * max (dist p.1 q.1) (dist p.2 q.2) := by
          nlinarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
            le_max_right (dist p.1 q.1) (dist p.2 q.2), dist_nonneg (x := p.1) (y := q.1)]
      _ ≤ max 1 (M + c) * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr; exact le_max_right _ _
  have hnorm : ∀ ξ ≤ 0, ∀ p : ℝ × ℝ, ‖F ξ p‖ ≤ (K : ℝ) * ‖p‖ := fun ξ hξ p ↦ by
    have h0 : F ξ 0 = 0 := by simp [F]
    simpa [dist_zero_right, h0] using (hLip ξ hξ).dist_le_mul p 0
  set h : ℝ := 1 / (4 * (K : ℝ))
  have hh_pos : 0 < h := by positivity
  have hstep : ∀ t ≤ 0, ∀ p₀ : ℝ × ℝ,
      ∃ Y : ℝ → ℝ × ℝ, Y t = p₀ ∧
        ∀ ξ ∈ Icc (t - h) t, HasDerivWithinAt Y (F ξ (Y ξ)) (Icc (t - h) t) ξ := by
    intro t ht p₀
    set a_rad : ℝ≥0 := Real.toNNReal (‖p₀‖ + 1)
    set L_bd : ℝ≥0 := Real.toNNReal ((K : ℝ) * (2 * ‖p₀‖ + 1))
    have ha_val : (a_rad : ℝ) = ‖p₀‖ + 1 := Real.coe_toNNReal _ (by positivity)
    have hL_val : (L_bd : ℝ) = (K : ℝ) * (2 * ‖p₀‖ + 1) := Real.coe_toNNReal _ (by positivity)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (f := F)
      (t₀ := (⟨t, by linarith, le_rfl⟩ : Icc (t - h) t)) (x₀ := p₀)
      (a := a_rad) (L := L_bd) (K := K)
      { lipschitzOnWith := fun ξ hξ ↦ (hLip ξ (hξ.2.trans ht)).lipschitzOnWith
        continuousOn := fun p _ ↦ continuousOn_const.prodMk
          (((hβ_cont.mono fun (_ : ℝ) (hs : _ ∈ Icc (t - h) t) ↦ hs.2.trans ht).mul
            continuousOn_const).sub continuousOn_const)
        norm_le := fun ξ hξ p hp ↦ by
          rw [mem_closedBall, dist_eq_norm, ha_val] at hp
          have hp_le : ‖p‖ ≤ 2 * ‖p₀‖ + 1 := by
            simpa [sub_add_cancel] using (norm_add_le (p - p₀) p₀).trans (by linarith)
          exact (hnorm ξ (hξ.2.trans ht) p).trans (by rw [hL_val]; gcongr)
        mul_max_le := by
          rw [sub_self, sub_sub_cancel, max_eq_right hh_pos.le, hL_val, ha_val,
            NNReal.coe_zero, sub_zero]
          have h1 : (K : ℝ) * (2 * ‖p₀‖ + 1) * h = (2 * ‖p₀‖ + 1) / 4 := by
            dsimp [h]; field_simp [hK_pos.ne']
          linarith [norm_nonneg p₀] }
  have hseq : ∀ n : ℕ, ∃ X : ℝ → ℝ × ℝ, X 0 = x₀ ∧
      ∀ ξ ∈ Icc (0 - (n : ℝ) * h) 0,
        HasDerivWithinAt X (F ξ (X ξ)) (Icc (0 - (n : ℝ) * h) 0) ξ := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, fun ξ hξ ↦ ?_⟩
      have hξ0 : ξ = 0 := by
        simp only [Nat.cast_zero, zero_mul, sub_zero, Icc_self, mem_singleton_iff] at hξ
        exact hξ
      subst hξ0
      rw [show Icc ((0 : ℝ) - (0 : ℕ) * h) 0 = {0} by simp, hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ n ih =>
      obtain ⟨X, hX0, hX⟩ := ih
      set t : ℝ := 0 - (n : ℝ) * h
      have ht_le : t ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨Y, hYt, hY⟩ := hstep t ht_le (X t)
      have hgl := ode_glue_Icc (by linarith : t - h ≤ t) ht_le hYt hY hX
      rw [show (0 : ℝ) - ((n + 1 : ℕ) : ℝ) * h = t - h by push_cast; ring]
      exact ⟨fun ξ ↦ if ξ ≤ t then Y ξ else X ξ, (hgl.2.1 0 ⟨ht_le, le_rfl⟩).trans hX0, hgl.2.2⟩
  choose Xseq hXseq0 hXseqD using hseq
  have hcompat : ∀ n m : ℕ, n ≤ m → EqOn (Xseq n) (Xseq m) (Icc (0 - (n : ℝ) * h) 0) := by
    intro n m hnm
    have hle : 0 - (m : ℝ) * h ≤ 0 - (n : ℝ) * h := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      nlinarith
    refine ODE_solution_unique_of_mem_Icc_left (K := K) (v := F) (s := fun _ ↦ univ)
      (fun t ht ↦ (hLip t ht.2).lipschitzOnWith)
      (fun t ht ↦ (hXseqD n t ht).continuousWithinAt)
      (fun t ht ↦ (hXseqD n t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds ht.1))
          fun s hs ↦ ⟨hs.2.le, hs.1.trans ht.2⟩))
      (fun _ _ ↦ mem_univ _)
      (fun t ht ↦ (hXseqD m t ⟨hle.trans ht.1, ht.2⟩).continuousWithinAt.mono
        fun _ hs ↦ ⟨hle.trans hs.1, hs.2⟩)
      (fun t ht ↦ (hXseqD m t ⟨hle.trans ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds ht.1))
          fun s hs ↦ ⟨hle.trans hs.2.le, hs.1.trans ht.2⟩))
      (fun _ _ ↦ mem_univ _) (by rw [hXseq0, hXseq0])
  have hglued := glue_Icc_seq_to_Iic hh_pos Xseq hXseqD hcompat
  let X : ℝ → ℝ × ℝ := fun ξ ↦ Xseq (Nat.ceil ((0 - ξ) / h) + 1) ξ
  have hX0 : X 0 = x₀ := hXseq0 _
  let u : ℝ → ℝ := fun ξ ↦ (X ξ).1
  let v : ℝ → ℝ := fun ξ ↦ (X ξ).2
  have huD : ∀ ξ ≤ 0, HasDerivWithinAt u (v ξ) (Iic 0) ξ := fun ξ hξ ↦
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt ξ (hglued.2 ξ hξ)
  have hvD : ∀ ξ ≤ 0, HasDerivWithinAt v (β ξ * u ξ - c * v ξ) (Iic 0) ξ := fun ξ hξ ↦
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt ξ (hglued.2 ξ hξ)
  have hu_deriv : EqOn (derivWithin u (Iic 0)) v (Iic 0) := fun ξ hξ ↦
    (huD ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
  have hv_deriv : EqOn (derivWithin v (Iic 0)) (fun ξ ↦ β ξ * u ξ - c * v ξ) (Iic 0) := fun ξ hξ ↦
    (hvD ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
  have hu_cont : ContinuousOn u (Iic 0) := fun ξ hξ ↦ (huD ξ hξ).continuousWithinAt
  have hv_cont : ContinuousOn v (Iic 0) := fun ξ hξ ↦ (hvD ξ hξ).continuousWithinAt
  have hu_C2 : ContDiffOn ℝ 2 u (Iic 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iic 0)]
    refine ⟨fun ξ hξ ↦ (huD ξ hξ).differentiableWithinAt, by simp, ContDiffOn.congr ?_ hu_deriv⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iic 0)]
    refine ⟨fun ξ hξ ↦ (hvD ξ hξ).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((hβ_cont.mul hu_cont).sub (hv_cont.const_mul c)).congr hv_deriv
  refine ⟨u, isNutrientODE_iff.mpr ⟨hu_C2, fun ξ hξ ↦ ?_⟩,
    by simp [u, hX0], by rw [hu_deriv le_rfl]; simp [v, hX0]⟩
  rw [derivWithin_congr hu_deriv (hu_deriv hξ), hu_deriv hξ, hv_deriv hξ]; ring

/-- Existence, exponential comparison bounds, positivity, and derivative estimates for the
nutrient ODE on `(-∞, 0]` (`prop-EXUN`). -/
theorem exists_unique_nutrient_negHalfLine {c m M η₀ : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M) (hη₀ : η₀ ∈ Ioo 0 1)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Iic 0))
    (hβ_bd : ∀ ξ ≤ 0, m ≤ β ξ ∧ β ξ ≤ M) :
    ∃ η : ℝ → ℝ,
      IsNutrientODE c (Iic 0) η β ∧
      η 0 = η₀ ∧
      Tendsto η atBot (𝓝 0) ∧
      Tendsto (deriv η) atBot (𝓝 0) ∧
      (∀ ξ ≤ 0, 0 < η ξ) ∧
      (∀ ξ < 0, 0 < deriv η ξ) ∧
      0 < derivWithin η (Iic 0) 0 ∧
      (∀ ξ ≤ 0, η₀ * Real.exp (sigmaRate c M * ξ) ≤ η ξ ∧
        η ξ ≤ η₀ * Real.exp (sigmaRate c m * ξ)) ∧
      η₀ * sigmaRate c m ≤ derivWithin η (Iic 0) 0 ∧
      derivWithin η (Iic 0) 0 ≤ η₀ * sigmaRate c M := by
  obtain ⟨u₁, hu₁_ode, hu₁_0, hu₁'_0⟩ := exists_linear_nutrient_ivp hc hm hmM hβ_cont hβ_bd (1, 0)
  obtain ⟨u₂, hu₂_ode, hu₂_0, hu₂'_0⟩ := exists_linear_nutrient_ivp hc hm hmM hβ_cont hβ_bd (0, 1)
  dsimp only at hu₁_0 hu₁'_0 hu₂_0 hu₂'_0
  have hu₁_C2 := (isNutrientODE_iff.mp hu₁_ode).1
  have hu₂_C2 := (isNutrientODE_iff.mp hu₂_ode).1
  have hlin_ode : ∀ a b : ℝ, IsNutrientODE c (Iic 0) (fun ξ ↦ a * u₁ ξ + b * u₂ ξ) β := by
    intro a b
    rw [isNutrientODE_iff]
    refine ⟨(contDiffOn_const.mul hu₁_C2).add (contDiffOn_const.mul hu₂_C2), fun ξ hξ ↦ ?_⟩
    have hd1 : EqOn (derivWithin (fun t ↦ a * u₁ t + b * u₂ t) (Iic 0))
        (fun s ↦ a * derivWithin u₁ (Iic 0) s + b * derivWithin u₂ (Iic 0) s) (Iic 0) :=
      fun s hs ↦ (((hu₁_C2.differentiableOn (by norm_num) s hs).hasDerivWithinAt.const_mul a).add
        ((hu₂_C2.differentiableOn (by norm_num) s hs).hasDerivWithinAt.const_mul b)).derivWithin
        (uniqueDiffOn_Iic 0 s hs)
    have hd2 : derivWithin (derivWithin (fun t ↦ a * u₁ t + b * u₂ t) (Iic 0)) (Iic 0) ξ =
        a * derivWithin (derivWithin u₁ (Iic 0)) (Iic 0) ξ +
          b * derivWithin (derivWithin u₂ (Iic 0)) (Iic 0) ξ := by
      rw [derivWithin_congr hd1 (hd1 hξ)]
      exact ((((hu₁_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).differentiableOn
        one_ne_zero ξ hξ).hasDerivWithinAt.const_mul a).add
        (((hu₂_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).differentiableOn
        one_ne_zero ξ hξ).hasDerivWithinAt.const_mul b)).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)
    rw [hd2, hd1 hξ]; dsimp only
    linear_combination a * (isNutrientODE_iff.mp hu₁_ode).2 ξ hξ +
      b * (isNutrientODE_iff.mp hu₂_ode).2 ξ hξ
  have hnonneg_Icc : ∀ {u : ℝ → ℝ}, IsNutrientODE c (Iic 0) u β →
      ∀ {a : ℝ}, a < 0 → 0 ≤ u a → 0 ≤ u 0 → ∀ ξ ∈ Icc a 0, 0 ≤ u ξ := by
    intro u hu a ha hua hu0 ξ hξ
    have hneg : ∀ s ∈ Icc a 0, -u s ≤ 0 := by
      refine nonpos_on_Icc_of_ode_max_principle (c := c) (w := fun s ↦ -u s) ha
        (isNutrientODE_iff.mp hu).1.neg (by linarith) (by linarith) ?_
      intro s hs hpos _
      rw [(funext fun _ ↦ deriv.neg : deriv (fun t ↦ -u t) = fun t ↦ -deriv u t)]
      have hd2 : deriv (fun t ↦ -deriv u t) s = -deriv (deriv u) s := deriv.neg
      rw [hd2]; nlinarith [(nutrientODE_interior hu hs.2).2.2, hm.trans_le (hβ_bd s hs.2.le).1]
    linarith [hneg ξ hξ]
  have hu₂_neg : ∀ ξ < 0, u₂ ξ < 0 := by
    have hd0 : HasDerivWithinAt u₂ 1 (Iic 0) 0 :=
      hu₂'_0 ▸ (hu₂_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono _ fun _ ht ↦ ⟨(mem_Iio.mp ht).le, ne_of_lt ht⟩))
        (Ioi_mem_nhds zero_lt_one))
    have hneg_near : ∀ s ∈ Ioo (-δ) 0, u₂ s < 0 := fun s hs ↦ by
      have hpos : 0 < slope u₂ 0 s := hball ⟨mem_ball_zero_iff.mpr (by
        rw [Real.norm_eq_abs, abs_of_neg hs.2]; linarith [hs.1]), hs.2⟩
      rw [slope_def_field, hu₂_0, sub_zero, sub_zero] at hpos
      have hmul := mul_neg_of_pos_of_neg hpos hs.2
      rwa [div_mul_cancel₀ _ hs.2.ne] at hmul
    by_contra! h
    obtain ⟨ξ₀, hξ₀_lt, hξ₀_nn⟩ := h
    have hξ₀_le : ξ₀ ≤ -δ / 2 := by
      by_contra! hgt; exact absurd hξ₀_nn (not_le.mpr (hneg_near ξ₀ ⟨by linarith, hξ₀_lt⟩))
    let S : Set ℝ := Icc ξ₀ (-δ / 2) ∩ u₂ ⁻¹' Ici 0
    have hS_closed : IsClosed S :=
      (hu₂_C2.continuousOn.mono fun (_ : ℝ) (ht : _ ∈ Icc ξ₀ (-δ / 2)) ↦
      ht.2.trans (by linarith)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hs₀_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨ξ₀, ⟨le_rfl, hξ₀_le⟩, hξ₀_nn⟩
      ⟨-δ / 2, fun _ hs ↦ hs.1.2⟩
    have hs₀_lt : sSup S < 0 := hs₀_mem.1.2.trans_lt (by linarith)
    set mpt : ℝ := max (sSup S) (-δ / 2)
    have hmpt_lt : mpt < 0 := max_lt hs₀_lt (by linarith)
    have hge0 := hnonneg_Icc hu₂_ode hs₀_lt hs₀_mem.2 (by rw [hu₂_0]) (mpt / 2)
      ⟨by linarith [le_max_left (sSup S) (-δ / 2)], by linarith⟩
    have hneg_mid := hneg_near (mpt / 2) ⟨by linarith [le_max_right (sSup S) (-δ / 2)], by linarith⟩
    linarith
  have hu₁_pos : ∀ ξ ≤ 0, 0 < u₁ ξ := by
    by_contra! h
    obtain ⟨ξ₀, hξ₀_le, hξ₀_np⟩ := h
    let S : Set ℝ := Icc ξ₀ 0 ∩ u₁ ⁻¹' Iic 0
    have hS_closed : IsClosed S := (hu₁_C2.continuousOn.mono fun (_ : ℝ) (ht : _ ∈ Icc ξ₀ 0) ↦
      ht.2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1.2⟩
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨ξ₀, ⟨le_rfl, hξ₀_le⟩, hξ₀_np⟩ hS_bdd
    have hs₀_lt : s₀ < 0 := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
      have : u₁ 0 ≤ 0 := heq ▸ hs₀_mem.2; linarith [hu₁_0]
    have hu₁_pos_right : ∀ s ∈ Ioc s₀ 0, 0 < u₁ s := fun s hs ↦ by
      by_contra! hle; exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
    let E : ℝ → ℝ := fun s ↦ Real.exp (c * s) * derivWithin u₁ (Iic 0) s
    have hu₁'_C1 : ContDiffOn ℝ 1 (derivWithin u₁ (Iic 0)) (Iic 0) :=
      hu₁_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
    have hE_deriv : ∀ s ∈ Ioo s₀ 0,
        HasDerivAt E (Real.exp (c * s) * (u₁ s * β s)) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s :=
        (((hasDerivAt_id s).const_mul c).exp).congr_deriv (by simp only [id_eq]; ring)
      have hd2 := (hu₁'_C1.differentiableOn one_ne_zero s hs.2.le).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Iio_mem_nhds hs.2) Iio_subset_Iic_self)
      exact (hd1.mul hd2).congr_deriv
        (by linear_combination Real.exp (c * s) * (isNutrientODE_iff.mp hu₁_ode).2 s hs.2.le)
    have hE_mono : MonotoneOn E (Icc s₀ 0) := monotoneOn_of_deriv_nonneg (convex_Icc s₀ 0)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hu₁'_C1.continuousOn).mono fun _ ht ↦ ht.2)
      (by rw [interior_Icc]; exact fun s hs ↦
        (hE_deriv s hs).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hE_deriv s hs).deriv]
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (hu₁_pos_right s ⟨hs.1, hs.2.le⟩).le (hm.trans_le (hβ_bd s hs.2.le).1).le))
    have hu₁_anti : AntitoneOn u₁ (Icc s₀ 0) := antitoneOn_of_deriv_nonpos (convex_Icc s₀ 0)
      (hu₁_C2.continuousOn.mono fun _ ht ↦ ht.2)
      (by rw [interior_Icc]; intro s hs
          exact ((hu₁_C2.differentiableOn (by norm_num) s hs.2.le).differentiableAt
            (Filter.mem_of_superset (Iio_mem_nhds hs.2)
              Iio_subset_Iic_self)).differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs
          rw [← (nutrientODE_interior hu₁_ode hs.2).1]
          have hEs : E s ≤ E 0 := hE_mono ⟨hs.1.le, hs.2.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs.2.le
          rw [show E 0 = 0 by simp [E, hu₁'_0]] at hEs
          exact nonpos_of_mul_nonpos_right hEs (Real.exp_pos _))
    have hge1 : u₁ 0 ≤ u₁ s₀ := hu₁_anti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
    have hs₀_le : u₁ s₀ ≤ 0 := hs₀_mem.2
    linarith [hu₁_0]
  let α : ℝ → ℝ := fun N ↦ -(η₀ * u₁ N) / u₂ N
  let ηN : ℝ → ℝ → ℝ := fun N ξ ↦ η₀ * u₁ ξ + α N * u₂ ξ
  have hηN_0 : ∀ N, ηN N 0 = η₀ := fun N ↦ by simp [ηN, hu₁_0, hu₂_0]
  have hηN_N : ∀ N < 0, ηN N N = 0 := fun N hN ↦ by
    dsimp [ηN, α]; field_simp [(hu₂_neg N hN).ne]; ring
  have hηN_nonneg : ∀ N < 0, ∀ ξ ∈ Icc N 0, 0 ≤ ηN N ξ := fun N hN ↦
    hnonneg_Icc (u := ηN N) (hlin_ode η₀ (α N)) hN (by rw [hηN_N N hN])
      (by rw [hηN_0 N]; exact hη₀.1.le)
  let S₁ : ℝ → ℝ := fun ξ ↦ η₀ * Real.exp (sigmaRate c m * ξ)
  have hS₁ := exp_profile_ode (η₀ := η₀) hc hm
  have hηN_le_S₁ : ∀ N < 0, ∀ ξ ∈ Icc N 0, ηN N ξ ≤ S₁ ξ := fun N hN ξ hξ ↦ by
    have hodeN : IsNutrientODE c (Iic 0) (ηN N) β := hlin_ode η₀ (α N)
    have hC2N := (isNutrientODE_iff.mp hodeN).1
    have hsub : ∀ s ∈ Icc N 0, ηN N s - S₁ s ≤ 0 := by
      refine nonpos_on_Icc_of_ode_max_principle (c := c) (w := fun s ↦ ηN N s - S₁ s) hN
        (hC2N.sub hS₁.1.contDiffOn)
        (by dsimp [S₁]; rw [hηN_N N hN, zero_sub, neg_nonpos]
            exact mul_nonneg hη₀.1.le (Real.exp_pos _).le)
        (by simp [hηN_0 N, S₁]) ?_
      intro s hs hpos _
      have hds := deriv_sub_C2 hC2N hS₁.1.contDiffOn hs.2
      rw [hds.1, hds.2]
      nlinarith [(nutrientODE_interior hodeN hs.2).2.2, hS₁.2.2 s, (hβ_bd s hs.2.le).1,
        hηN_nonneg N hN s ⟨hs.1.le, hs.2.le⟩]
    linarith [hsub ξ hξ]
  have hα_mono : MonotoneOn α (Iio 0) := fun N₁ hN₁ N₂ hN₂ hle ↦ by
    have h0 := hηN_nonneg N₁ hN₁ N₂ ⟨hle, hN₂.le⟩
    have h1 := hηN_N N₂ hN₂
    have hdiff : ηN N₁ N₂ - ηN N₂ N₂ = (α N₁ - α N₂) * u₂ N₂ := by dsimp [ηN]; ring
    nlinarith [hu₂_neg N₂ hN₂]
  let αstar : ℝ := sInf (α '' Iio 0)
  have hα_bot : Tendsto α atBot (𝓝 αstar) := tendsto_atBot_sInf_of_monotoneOn hα_mono
    ⟨0, by rintro _ ⟨N, hN, rfl⟩
           exact (div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hη₀.1 (hu₁_pos N hN.le)))
             (hu₂_neg N hN)).le⟩
  let η : ℝ → ℝ := fun ξ ↦ η₀ * u₁ ξ + αstar * u₂ ξ
  have hη_ode : IsNutrientODE c (Iic 0) η β := hlin_ode η₀ αstar
  have hη_0 : η 0 = η₀ := by simp [η, hu₁_0, hu₂_0]
  have hη_between : ∀ ξ ≤ 0, 0 ≤ η ξ ∧ η ξ ≤ S₁ ξ := fun ξ hξ ↦ by
    have hlim : Tendsto (fun N ↦ ηN N ξ) atBot (𝓝 (η ξ)) :=
      tendsto_const_nhds.add (hα_bot.mul_const (u₂ ξ))
    refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
    · filter_upwards [Iic_mem_atBot (min ξ (-1))] with N hN
      exact hηN_nonneg N ((hN.trans (min_le_right _ _)).trans_lt (by norm_num)) ξ
        ⟨hN.trans (min_le_left _ _), hξ⟩
    · filter_upwards [Iic_mem_atBot (min ξ (-1))] with N hN
      exact hηN_le_S₁ N ((hN.trans (min_le_right _ _)).trans_lt (by norm_num)) ξ
        ⟨hN.trans (min_le_left _ _), hξ⟩
  have hS₁_bot : Tendsto S₁ atBot (𝓝 0) := by
    simpa [S₁] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (sigmaRate_pos hc hm) tendsto_id)).const_mul η₀
  have hη_bot : Tendsto η atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS₁_bot
      (Filter.Eventually.mono (Iic_mem_atBot (0 : ℝ)) fun ξ hξ ↦ (hη_between ξ hξ).1)
      (Filter.Eventually.mono (Iic_mem_atBot (0 : ℝ)) fun ξ hξ ↦ (hη_between ξ hξ).2)
  have hbds := nutrient_negHalfLine_bounds hc hm hmM hη₀.1 hβ_bd hη_ode hη_0 hη_bot
  exact ⟨η, hη_ode, hη_0, hη_bot, hbds.2.2.2.2.1, hbds.1, hbds.2.2.2.2.2.2.1,
    hbds.2.2.2.2.2.1 0 le_rfl, hbds.2.1, hbds.2.2.1, hbds.2.2.2.1⟩

/-- Canonical nutrient profile on `(-∞, 0]` solving `η'' + c η' - η β = 0` with `η(0) = η₀`
and `η(-∞) = 0`. -/
noncomputable def nutrientProfile (c m M η₀ : ℝ)
    (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M) (hη₀ : η₀ ∈ Ioo 0 1)
    (β : ℝ → ℝ) (hβ_cont : ContinuousOn β (Iic 0))
    (hβ_bd : ∀ ξ ≤ 0, m ≤ β ξ ∧ β ξ ≤ M) : ℝ → ℝ :=
  (exists_unique_nutrient_negHalfLine hc hm hmM hη₀ hβ_cont hβ_bd).choose

/-- Specification of `nutrientProfile`: satisfies the nutrient ODE, boundary values, positivity,
derivative decay, and exponential comparison bounds on `(-∞, 0]`. -/
theorem nutrientProfile_spec {c m M η₀ : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hmM : m ≤ M) (hη₀ : η₀ ∈ Ioo 0 1)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Iic 0))
    (hβ_bd : ∀ ξ ≤ 0, m ≤ β ξ ∧ β ξ ≤ M) :
    let η := nutrientProfile c m M η₀ hc hm hmM hη₀ β hβ_cont hβ_bd
    IsNutrientODE c (Iic 0) η β ∧
      η 0 = η₀ ∧
      Tendsto η atBot (𝓝 0) ∧
      Tendsto (deriv η) atBot (𝓝 0) ∧
      (∀ ξ ≤ 0, 0 < η ξ) ∧
      (∀ ξ < 0, 0 < deriv η ξ) ∧
      0 < derivWithin η (Iic 0) 0 ∧
      (∀ ξ ≤ 0, η₀ * Real.exp (sigmaRate c M * ξ) ≤ η ξ ∧
        η ξ ≤ η₀ * Real.exp (sigmaRate c m * ξ)) ∧
      η₀ * sigmaRate c m ≤ derivWithin η (Iic 0) 0 ∧
      derivWithin η (Iic 0) 0 ≤ η₀ * sigmaRate c M :=
  (exists_unique_nutrient_negHalfLine hc hm hmM hη₀ hβ_cont hβ_bd).choose_spec

end NutrientHalfLine


end Papers.arxiv_2407_10218
