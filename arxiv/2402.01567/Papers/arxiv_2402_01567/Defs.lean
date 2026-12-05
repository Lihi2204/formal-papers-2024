module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v1), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.OnlineConvex.DynamicRegret

/-!
# Core Definitions for Online Learning of Updates and Discounted FTRL (`arXiv:2402.01567v1`)

Core definitions and canonical carrier interfaces for Online Linear Optimization (OLO), Online
Learning of Updates (OLU), quadratic Follow-the-Regularized-Leader (FTRL), scale-free FTRL,
discounted FTRL (`β`-FTRL and `β`-FTRL`_D`), interval partitions, comparator variation, and causal
OLU optimization trajectories from Ahn, Zhang, Kook, and Dai (`arXiv:2402.01567v1`), proved under
standard Lean axioms.

## Main declarations

- **Regret and OLU metrics**: `dynamicRegret`, `dynamicRegret1D`, `staticRegret1D`,
  `discountedRegret`, `oluObjective`, `oluObjective1D`.
- **Clipping and FTRL**: `clip`, `quadReg`, `ftrlObj`, `ftrlUpdate`, `scaleFreeFtrl`, `dftrl`,
  `dftrlClip`, `dftrlClipVec`.
- **Causal OLU optimization rollouts**: `OnlineLearner`, `oluRollout`, `oluIter`, `oluUpdate`,
  `oluGrad`.

## Source correspondence

- `main_ICML.tex` `\label{exp:update}` (L131–133), `\label{exp:dynamic_regret}` (L189–192),
  `\label{olu}` (L196–198): `oluIter`, `dynamicRegret`, `dynamicRegret1D`, `staticRegret1D`,
  `OnlineLearner`, `oluRollout`.
- `main_ICML.tex` `\label{ftrl}` (L228–234), `\label{soloftrl}` (L238–244): `quadReg`, `ftrlObj`,
  `ftrlUpdate`, `ftrlUpdate_isMinOn_univ_iff`, `scaleFreeFtrl`.
- `main_ICML.tex` `\label{dftrl}` (L309–312), `\label{dftrl-clip}` (L347–350): `dftrl`, `clip`,
  `dftrlClip`, `dftrlClipVec`, `neg_clip_ftrlObj_isMinOn_Icc_iff`.
- `main_ICML.tex` `\label{def:discounted_regret}` (L466–471 and L832–837), `\label{rhs}` (L530),
  `\label{rhs-1d}` (L631): `discountedRegret`, `oluObjective`, `oluObjective1D`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream modules).
-/

public section

namespace Papers.arxiv_2402_01567

open scoped BigOperators InnerProductSpace NNReal

/-! ### Dynamic, static, and discounted regret -/

/-- Dynamic regret `∑_{t = 1}^T ⟪v_t, Δ_{t - 1} - u_{t - 1}⟫` in `d`-dimensional online linear
optimization over `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dynamicRegret {d : ℕ}
    (v Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ⟪v t, Δ (t - 1) - u (t - 1)⟫_ℝ

theorem dynamicRegret_def {d : ℕ} :
    dynamicRegret (d := d) = fun v Δ u T ↦
      ∑ t ∈ Finset.Icc 1 T, ⟪v t, Δ (t - 1) - u (t - 1)⟫_ℝ := by rfl

theorem dynamicRegret_eq_sum {d : ℕ} (v Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dynamicRegret v Δ u T = ∑ t ∈ Finset.Icc 1 T, ⟪v t, Δ (t - 1) - u (t - 1)⟫_ℝ := by rfl

@[simp, grind =]
theorem dynamicRegret_zero {d : ℕ} (v Δ u : ℕ → EuclideanSpace ℝ (Fin d)) :
    dynamicRegret v Δ u 0 = 0 := by
  simp [dynamicRegret]

theorem dynamicRegret_succ {d : ℕ} (v Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dynamicRegret v Δ u (T + 1) =
      dynamicRegret v Δ u T + ⟪v (T + 1), Δ T - u T⟫_ℝ := by
  rw [dynamicRegret, dynamicRegret, Finset.sum_Icc_succ_top (Nat.le_add_left 1 T)]
  simp

/-- One-dimensional dynamic regret `∑_{t = 1}^T v_t (Δ_{t - 1} - u_{t - 1})`. -/
noncomputable def dynamicRegret1D (v Δ u : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u (t - 1))

theorem dynamicRegret1D_def :
    dynamicRegret1D = fun v Δ u T ↦
      ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u (t - 1)) := by rfl

theorem dynamicRegret1D_eq_sum (v Δ u : ℕ → ℝ) (T : ℕ) :
    dynamicRegret1D v Δ u T = ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u (t - 1)) := by rfl

@[simp, grind =]
theorem dynamicRegret1D_zero (v Δ u : ℕ → ℝ) :
    dynamicRegret1D v Δ u 0 = 0 := by
  simp [dynamicRegret1D]

theorem dynamicRegret1D_succ (v Δ u : ℕ → ℝ) (T : ℕ) :
    dynamicRegret1D v Δ u (T + 1) =
      dynamicRegret1D v Δ u T + v (T + 1) * (Δ T - u T) := by
  rw [dynamicRegret1D, dynamicRegret1D, Finset.sum_Icc_succ_top (Nat.le_add_left 1 T)]
  simp

/-- Coordinate-wise decomposition of `d`-dimensional dynamic regret into the sum of 1D dynamic
regrets across coordinates `i : Fin d`. -/
theorem dynamicRegret_eq_sum_coords {d : ℕ}
    (v Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    dynamicRegret v Δ u T =
      ∑ i : Fin d, dynamicRegret1D (fun t ↦ v t i) (fun t ↦ Δ t i) (fun t ↦ u t i) T := by
  simp only [dynamicRegret, dynamicRegret1D, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- One-dimensional static regret `∑_{t = 1}^T v_t (Δ_{t - 1} - u)` against a fixed comparator
`u ∈ ℝ`. -/
noncomputable def staticRegret1D (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u)

theorem staticRegret1D_def :
    staticRegret1D = fun v Δ u T ↦ ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u) := by rfl

theorem staticRegret1D_eq_sum (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    staticRegret1D v Δ u T = ∑ t ∈ Finset.Icc 1 T, v t * (Δ (t - 1) - u) := by rfl

@[simp, grind =]
theorem staticRegret1D_zero (v Δ : ℕ → ℝ) (u : ℝ) :
    staticRegret1D v Δ u 0 = 0 := by
  simp [staticRegret1D]

theorem staticRegret1D_eq_dynamicRegret1D (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    staticRegret1D v Δ u T = dynamicRegret1D v Δ (fun _ ↦ u) T := by rfl

/-- The `β`-discounted regret `R_{T; β}(u) = ∑_{t = 1}^T β^{T - t} v_t (Δ_{t - 1} - u)` for a
discounting factor `β` and fixed comparator `u ∈ ℝ`. -/
noncomputable def discountedRegret (β : ℝ) (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, β ^ (T - t) * v t * (Δ (t - 1) - u)

theorem discountedRegret_def :
    discountedRegret = fun β v Δ u T ↦
      ∑ t ∈ Finset.Icc 1 T, β ^ (T - t) * v t * (Δ (t - 1) - u) := by rfl

theorem discountedRegret_eq_sum (β : ℝ) (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    discountedRegret β v Δ u T =
      ∑ t ∈ Finset.Icc 1 T, β ^ (T - t) * v t * (Δ (t - 1) - u) := by rfl

@[simp, grind =]
theorem discountedRegret_zero (β : ℝ) (v Δ : ℕ → ℝ) (u : ℝ) :
    discountedRegret β v Δ u 0 = 0 := by
  simp [discountedRegret]

@[simp, grind =]
theorem discountedRegret_one_beta (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    discountedRegret 1 v Δ u T = staticRegret1D v Δ u T := by
  simp [discountedRegret, staticRegret1D]

/-- One-step recurrence `R_{t + 1; β}(u) = β R_{t; β}(u) + v_{t + 1} (Δ_t - u)` for `β`-discounted
regret. -/
theorem discountedRegret_succ (β : ℝ) (v Δ : ℕ → ℝ) (u : ℝ) (t : ℕ) :
    discountedRegret β v Δ u (t + 1) =
      β * discountedRegret β v Δ u t + v (t + 1) * (Δ t - u) := by
  rw [discountedRegret, discountedRegret, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
    Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
  have hsub : t + 1 - s = (t - s) + 1 := by omega
  rw [hsub, pow_succ']
  ring

/-- Optimization guarantee functional `∑_{t = 1}^T ⟪g_t, u_{t - 1}⟫ + R_T(u_{0 : T - 1})`. -/
noncomputable def oluObjective {d : ℕ}
    (g Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ⟪g t, u (t - 1)⟫_ℝ) + dynamicRegret g Δ u T

theorem oluObjective_def {d : ℕ} :
    oluObjective (d := d) = fun g Δ u T ↦
      (∑ t ∈ Finset.Icc 1 T, ⟪g t, u (t - 1)⟫_ℝ) + dynamicRegret g Δ u T := by rfl

theorem oluObjective_eq {d : ℕ} (g Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    oluObjective g Δ u T =
      (∑ t ∈ Finset.Icc 1 T, ⟪g t, u (t - 1)⟫_ℝ) + dynamicRegret g Δ u T := by rfl

/-- Pointwise algebraic identity `∑_{t = 1}^T ⟪g_t, u_{t - 1}⟫ + R_T(u_{0 : T - 1}) =
∑_{t = 1}^T ⟪g_t, Δ_{t - 1}⟫`. -/
theorem oluObjective_eq_sum_inner {d : ℕ}
    (g Δ u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    oluObjective g Δ u T = ∑ t ∈ Finset.Icc 1 T, ⟪g t, Δ (t - 1)⟫_ℝ := by
  rw [oluObjective, dynamicRegret, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_sub_right]
  ring

/-- One-dimensional OLU total loss `∑_{t = 1}^T g_t u_{t - 1} + R_T(u_{0 : T - 1})`. -/
noncomputable def oluObjective1D (g Δ u : ℕ → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, g t * u (t - 1)) + dynamicRegret1D g Δ u T

theorem oluObjective1D_def :
    oluObjective1D = fun g Δ u T ↦
      (∑ t ∈ Finset.Icc 1 T, g t * u (t - 1)) + dynamicRegret1D g Δ u T := by rfl

/-- One-dimensional algebraic identity `∑_{t = 1}^T g_t u_{t - 1} + R_T(u_{0 : T - 1}) =
∑_{t = 1}^T g_t Δ_{t - 1}`. -/
theorem oluObjective1D_eq_sum_mul (g Δ u : ℕ → ℝ) (T : ℕ) :
    oluObjective1D g Δ u T = ∑ t ∈ Finset.Icc 1 T, g t * Δ (t - 1) := by
  rw [oluObjective1D, dynamicRegret1D, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-! ### Symmetric scalar clipping -/

/-- Symmetric interval clipping `clip_D(x) = x * min(D / |x|, 1)` onto `[-D, D]`. -/
noncomputable def clip (D x : ℝ) : ℝ :=
  x * min (D / |x|) 1

theorem clip_def : clip = fun D x ↦ x * min (D / |x|) 1 := by rfl

theorem clip_eq (D x : ℝ) : clip D x = x * min (D / |x|) 1 := by rfl

@[simp, grind =]
theorem clip_zero_right (D : ℝ) : clip D 0 = 0 := by
  simp [clip]

@[simp, grind =]
theorem clip_zero_left (x : ℝ) : clip 0 x = 0 := by
  simp [clip]

@[simp, grind =]
theorem clip_neg (D x : ℝ) : clip D (-x) = -clip D x := by
  simp [clip]

/-- When `|x| ≤ D`, `clip D x = x`. -/
theorem clip_eq_self_of_abs_le {D x : ℝ} (hx : |x| ≤ D) : clip D x = x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < |x| := abs_pos.mpr hx0
    have hdiv : 1 ≤ D / |x| := (one_le_div hpos).mpr hx
    simp [clip, min_eq_right hdiv]

/-- Equivalent `max`/`min` clamping representation of `clip D x` for `D ≥ 0`. -/
theorem clip_eq_max_min {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    clip D x = max (-D) (min D x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [min_eq_right hD, max_eq_right (neg_nonpos.mpr hD)]
  · rcases lt_trichotomy x (-D) with hlt | heq | hgt
    · have hxneg : x < 0 := by linarith
      have habs : |x| = -x := abs_of_neg hxneg
      have hdiv : D / |x| ≤ 1 := by
        rw [habs, div_le_one (by linarith)]
        linarith
      rw [clip, min_eq_left hdiv, habs]
      have hne : -x ≠ 0 := by linarith
      have h1 : x * (D / -x) = -D := by field_simp [hne]
      have hmin : min D x = x := min_eq_right (by linarith)
      rw [h1, hmin, max_eq_left (le_of_lt hlt)]
    · subst heq
      rw [clip_eq_self_of_abs_le (by rw [abs_neg, abs_of_nonneg hD])]
      have hmin : min D (-D) = -D := min_eq_right (by linarith)
      rw [hmin, max_self]
    · rcases le_or_gt x D with hle | hgtD
      · have habs : |x| ≤ D := abs_le.mpr ⟨by linarith, hle⟩
        rw [clip_eq_self_of_abs_le habs, min_eq_right hle, max_eq_right (le_of_lt hgt)]
      · have hxpos : 0 < x := by linarith
        have habs : |x| = x := abs_of_pos hxpos
        have hdiv : D / |x| ≤ 1 := by
          rw [habs, div_le_one hxpos]
          exact le_of_lt hgtD
        rw [clip, min_eq_left hdiv, habs, mul_div_cancel₀ _ (ne_of_gt hxpos),
          min_eq_left (le_of_lt hgtD), max_eq_right (by linarith)]

/-- Membership of `clip D x` in `[-D, D]` for `D ≥ 0`. -/
theorem clip_mem_Icc {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    clip D x ∈ Set.Icc (-D) D := by
  rw [clip_eq_max_min hD]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Magnitude bound `|clip D x| ≤ D` for `D ≥ 0`. -/
theorem abs_clip_le {D : ℝ} (hD : 0 ≤ D) (x : ℝ) : |clip D x| ≤ D :=
  abs_le.mpr (clip_mem_Icc hD x)

/-- Contraction bound `|clip D x| ≤ |x|` for `D ≥ 0`. -/
theorem abs_clip_le_abs {D : ℝ} (hD : 0 ≤ D) (x : ℝ) : |clip D x| ≤ |x| := by
  rw [clip, abs_mul]
  have h0 : 0 ≤ min (D / |x|) 1 := le_min (div_nonneg hD (abs_nonneg x)) zero_le_one
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg x) (min_le_right _ _)

/-- Exact residual formula `|x - clip D x| = max 0 (|x| - D)` for `D ≥ 0`. -/
theorem abs_sub_clip_eq {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    |x - clip D x| = max 0 (|x| - D) := by
  rw [clip_eq_max_min hD]
  rcases le_or_gt |x| D with hle | hgt
  · rcases abs_le.mp hle with ⟨hlo, hhi⟩
    rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero, max_eq_left (by linarith)]
  · rcases lt_or_ge x 0 with hxneg | hxnonneg
    · have hxlt : x < -D := by rw [abs_of_neg hxneg] at hgt; linarith
      rw [min_eq_right (by linarith), max_eq_left (le_of_lt hxlt), abs_of_neg hxneg,
        abs_of_neg (by linarith), max_eq_right (by rw [abs_of_neg hxneg] at hgt; linarith)]
      ring
    · have hxgt : D < x := by rw [abs_of_nonneg hxnonneg] at hgt; exact hgt
      rw [min_eq_left (le_of_lt hxgt), max_eq_right (by linarith), abs_of_nonneg hxnonneg,
        abs_of_pos (by linarith), max_eq_right (by linarith)]

/-! ### Quadratic FTRL, scale-free FTRL, and discounted FTRL -/

/-- Canonical 1D quadratic regularizer `Φ(x) = |x|^2 / 2 = x^2 / 2`. -/
noncomputable def quadReg (x : ℝ) : ℝ := |x| ^ 2 / 2

theorem quadReg_def : quadReg = fun x ↦ |x| ^ 2 / 2 := by rfl

@[simp, grind =]
theorem quadReg_eq_sq_div_two (x : ℝ) : quadReg x = x ^ 2 / 2 := by
  rw [quadReg, sq_abs]

/-- Round-`t` 1D quadratic FTRL objective `(1 / η) Φ(x) + ∑_{s = 1}^t v_s x`. -/
noncomputable def ftrlObj (η : ℝ) (v : ℕ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  (1 / η) * quadReg x + ∑ s ∈ Finset.Icc 1 t, v s * x

theorem ftrlObj_def :
    ftrlObj = fun η v t x ↦ (1 / η) * quadReg x + ∑ s ∈ Finset.Icc 1 t, v s * x := by rfl

theorem ftrlObj_apply (η : ℝ) (v : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    ftrlObj η v t x = (1 / (2 * η)) * x ^ 2 + (∑ s ∈ Finset.Icc 1 t, v s) * x := by
  rw [ftrlObj, quadReg_eq_sq_div_two, Finset.sum_mul]
  ring

/-- Unconstrained 1D quadratic FTRL update `Δ_t = -η_t ∑_{s = 1}^t v_s` (with `Δ_0 = 0`). -/
noncomputable def ftrlUpdate (η : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  -η t * ∑ s ∈ Finset.Icc 1 t, v s

theorem ftrlUpdate_def :
    ftrlUpdate = fun η v t ↦ -η t * ∑ s ∈ Finset.Icc 1 t, v s := by rfl

theorem ftrlUpdate_eq (η : ℕ → ℝ) (v : ℕ → ℝ) (t : ℕ) :
    ftrlUpdate η v t = -η t * ∑ s ∈ Finset.Icc 1 t, v s := by rfl

@[simp, grind =]
theorem ftrlUpdate_zero (η : ℕ → ℝ) (v : ℕ → ℝ) : ftrlUpdate η v 0 = 0 := by
  simp [ftrlUpdate]

/-- Exact completing-the-square identity `(2 η_t) (F_t(x) - F_t(Δ_t)) = (x - Δ_t)^2`. -/
theorem two_mul_ftrlObj_sub_ftrlUpdate {η : ℕ → ℝ} (v : ℕ → ℝ) {t : ℕ}
    (hη : η t ≠ 0) (x : ℝ) :
    2 * η t * (ftrlObj (η t) v t x - ftrlObj (η t) v t (ftrlUpdate η v t)) =
      (x - ftrlUpdate η v t) ^ 2 := by
  rw [ftrlObj_apply, ftrlObj_apply, ftrlUpdate]
  field_simp [hη]
  ring

/-- Exact completing-the-square identity for `ftrlObj` around `ftrlUpdate`. -/
theorem ftrlObj_sub_ftrlObj_ftrlUpdate {η : ℕ → ℝ} (v : ℕ → ℝ) {t : ℕ}
    (hη : η t ≠ 0) (x : ℝ) :
    ftrlObj (η t) v t x - ftrlObj (η t) v t (ftrlUpdate η v t) =
      (x - ftrlUpdate η v t) ^ 2 / (2 * η t) := by
  have h2 : 2 * η t ≠ 0 := mul_ne_zero two_ne_zero hη
  rw [eq_div_iff h2, mul_comm, two_mul_ftrlObj_sub_ftrlUpdate v hη x]

/-- For `η_t > 0`, `ftrlUpdate η v t` is the unique global minimizer of `ftrlObj (η t) v t` on
`ℝ`. -/
theorem ftrlUpdate_isMinOn_univ_iff {η : ℕ → ℝ} (v : ℕ → ℝ) {t : ℕ}
    (hη : 0 < η t) (x : ℝ) :
    IsMinOn (ftrlObj (η t) v t) Set.univ x ↔ x = ftrlUpdate η v t := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hle := hmin (ftrlUpdate η v t) (Set.mem_univ _)
    have hsq := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hη) x
    nlinarith
  · rintro rfl y _
    have hsq := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hη) y
    nlinarith [sq_nonneg (y - ftrlUpdate η v t)]

/-- Variational strong-convexity inequality for the `[-D, D]`-clipped quadratic FTRL iterate:
for every `y ∈ [-D, D]`, `(y - xProj)^2 ≤ 2 η_t (F_t(y) - F_t(xProj))`. -/
theorem sq_sub_le_two_mul_ftrlObj_sub_neg_clip {D : ℝ} (hD : 0 ≤ D)
    {η : ℕ → ℝ} (v : ℕ → ℝ) {t : ℕ} (hη : 0 < η t) {y : ℝ} (hy : y ∈ Set.Icc (-D) D) :
    let xProj := -clip D (η t * ∑ s ∈ Finset.Icc 1 t, v s)
    (y - xProj) ^ 2 ≤ 2 * η t * (ftrlObj (η t) v t y - ftrlObj (η t) v t xProj) := by
  intro xProj
  have hxProj_eq : xProj = clip D (ftrlUpdate η v t) := by
    simp only [xProj, ftrlUpdate, neg_mul, clip_neg]
  have hvi : 0 ≤ (xProj - ftrlUpdate η v t) * (y - xProj) := by
    rw [hxProj_eq, clip_eq_max_min hD]
    rcases hy with ⟨hy1, hy2⟩
    rcases lt_trichotomy (ftrlUpdate η v t) (-D) with hlt | heq | hgt
    · rw [min_eq_right (by linarith), max_eq_left (le_of_lt hlt)]
      nlinarith
    · rw [heq, min_eq_right (by linarith), max_self]
      ring_nf; rfl
    · rcases le_or_gt (ftrlUpdate η v t) D with hle | hgtD
      · rw [min_eq_right hle, max_eq_right (le_of_lt hgt)]
        ring_nf; rfl
      · rw [min_eq_left (le_of_lt hgtD), max_eq_right (by linarith)]
        nlinarith
  have h1 := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hη) y
  have h2 := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hη) xProj
  nlinarith

/-- For `D ≥ 0` and `η_t > 0`, `-clip D (η_t ∑_{s = 1}^t v_s)` is the unique constrained minimizer
of `ftrlObj (η t) v t` on `[-D, D]`. -/
theorem neg_clip_ftrlObj_isMinOn_Icc_iff {D : ℝ} (hD : 0 ≤ D) {η : ℕ → ℝ} (v : ℕ → ℝ)
    {t : ℕ} (hη : 0 < η t) (x : ℝ) :
    (x ∈ Set.Icc (-D) D ∧ IsMinOn (ftrlObj (η t) v t) (Set.Icc (-D) D) x) ↔
      x = -clip D (η t * ∑ s ∈ Finset.Icc 1 t, v s) := by
  rw [isMinOn_iff]
  have hxProj_mem : -clip D (η t * ∑ s ∈ Finset.Icc 1 t, v s) ∈ Set.Icc (-D) D := by
    have h := clip_mem_Icc hD (-(η t * ∑ s ∈ Finset.Icc 1 t, v s))
    rwa [clip_neg] at h
  constructor
  · rintro ⟨hx_mem, hmin⟩
    have hle := hmin _ hxProj_mem
    have hst := sq_sub_le_two_mul_ftrlObj_sub_neg_clip hD v hη hx_mem
    dsimp only at hst
    nlinarith
  · rintro rfl
    refine ⟨hxProj_mem, fun y hy ↦ ?_⟩
    have hst := sq_sub_le_two_mul_ftrlObj_sub_neg_clip hD v hη hy
    dsimp only at hst
    nlinarith [sq_nonneg (y - -clip D (η t * ∑ s ∈ Finset.Icc 1 t, v s))]

/-- Scale-free FTRL update `Δ_t = -α (∑_{s = 1}^t v_s) / √(∑_{s = 1}^t v_s^2)` (evaluating to `0`
at `t = 0` or when the denominator vanishes). -/
noncomputable def scaleFreeFtrl (α : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  -α * (∑ s ∈ Finset.Icc 1 t, v s) / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)

theorem scaleFreeFtrl_def :
    scaleFreeFtrl = fun α v t ↦
      -α * (∑ s ∈ Finset.Icc 1 t, v s) / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) := by rfl

theorem scaleFreeFtrl_eq (α : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    scaleFreeFtrl α v t =
      -α * (∑ s ∈ Finset.Icc 1 t, v s) / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) := by rfl

@[simp, grind =]
theorem scaleFreeFtrl_zero (α : ℝ) (v : ℕ → ℝ) : scaleFreeFtrl α v 0 = 0 := by
  simp [scaleFreeFtrl]

/-- Discounted scale-free FTRL (`β`-FTRL):
`Δ_t = -α (∑_{s = 1}^t β^{t - s} v_s) / √(∑_{s = 1}^t (β^{t - s} v_s)^2)`. -/
noncomputable def dftrl (α β : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  -α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
    Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2)

theorem dftrl_def :
    dftrl = fun α β v t ↦
      -α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2) := by rfl

theorem dftrl_eq (α β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    dftrl α β v t =
      -α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2) := by rfl

@[simp, grind =]
theorem dftrl_zero (α β : ℝ) (v : ℕ → ℝ) : dftrl α β v 0 = 0 := by
  simp [dftrl]

@[simp, grind =]
theorem dftrl_one_beta (α : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    dftrl α 1 v t = scaleFreeFtrl α v t := by
  simp [dftrl, scaleFreeFtrl]

/-- Projected/clipped discounted scale-free FTRL (`β`-FTRL`_D`) on the bounded domain `[-D, D]`. -/
noncomputable def dftrlClip (D α β : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  -clip D (α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
    Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2))

theorem dftrlClip_def :
    dftrlClip = fun D α β v t ↦
      -clip D (α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2)) := by rfl

theorem dftrlClip_eq (D α β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    dftrlClip D α β v t =
      -clip D (α * (∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * v s) /
        Real.sqrt (∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * v s) ^ 2)) := by rfl

@[simp, grind =]
theorem dftrlClip_zero (D α β : ℝ) (v : ℕ → ℝ) : dftrlClip D α β v 0 = 0 := by
  simp [dftrlClip]

/-- `dftrlClip D α β v t = clip D (dftrl α β v t)`. -/
theorem dftrlClip_eq_clip_dftrl (D α β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    dftrlClip D α β v t = clip D (dftrl α β v t) := by
  rw [dftrlClip, dftrl, neg_mul, neg_div, clip_neg]

/-- Uniform bound `|dftrlClip D α β v t| ≤ D` for `D ≥ 0`. -/
theorem abs_dftrlClip_le {D : ℝ} (hD : 0 ≤ D) (α β : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    |dftrlClip D α β v t| ≤ D := by
  rw [dftrlClip_eq_clip_dftrl]
  exact abs_clip_le hD _

/-- Coordinate-wise `d`-dimensional `β`-FTRL`_D` update on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dftrlClipVec {d : ℕ} (D α β : ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ dftrlClip D α β (fun s ↦ v s i) t

theorem dftrlClipVec_def {d : ℕ} :
    dftrlClipVec (d := d) = fun D α β v t ↦
      WithLp.toLp 2 fun i ↦ dftrlClip D α β (fun s ↦ v s i) t := by rfl

@[simp, grind =]
theorem dftrlClipVec_apply {d : ℕ} (D α β : ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    dftrlClipVec D α β v t i = dftrlClip D α β (fun s ↦ v s i) t := by rfl

@[simp, grind =]
theorem dftrlClipVec_zero {d : ℕ} (D α β : ℝ) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    dftrlClipVec D α β v 0 = 0 := by
  ext i; simp [dftrlClipVec]

/-! ### Causal Online Learning of Updates (OLU) optimization rollout -/

/-- Causal online learner in `ℝ^d`: at round `t ≥ 0`, maps the past gradient history
`g_1, ..., g_t` (`Fin t → EuclideanSpace ℝ (Fin d)`) to the update increment `Δ_t`. -/
abbrev OnlineLearner (d : ℕ) : Type :=
  (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)

/-- Samplewise state `(w_t, g_{1 : t})` after `t` steps of the causal OLU optimization algorithm
with query rule `g_{k + 1} = gradOracle(w_k + s_{k + 1} Δ_k, z_{k + 1})` and iterate update
`w_{k + 1} = w_k + Δ_k`. -/
noncomputable def oluRollout {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) :
    (t : ℕ) → EuclideanSpace ℝ (Fin d) × (Fin t → EuclideanSpace ℝ (Fin d))
  | 0 => (w₀, Fin.elim0)
  | t + 1 =>
    let prev := oluRollout gradOracle learner w₀ s z t
    let w_t := prev.1
    let hist_t := prev.2
    let Δ_t := learner t hist_t
    let g_next := gradOracle (w_t + s (t + 1) • Δ_t) (z (t + 1))
    (w_t + Δ_t, Fin.snoc hist_t g_next)

/-- Iterate `w_t` of the OLU optimization algorithm along a sample path `(s, z)`. -/
noncomputable def oluIter {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (oluRollout gradOracle learner w₀ s z t).1

/-- Update/increment `Δ_t` chosen by `learner` based on `g_{1 : t}` along a sample path `(s, z)`. -/
noncomputable def oluUpdate {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  learner t (oluRollout gradOracle learner w₀ s z t).2

/-- Stochastic gradient `g_t` (`t ≥ 1`; `0` at `t = 0`) collected during the `t`-th OLU iteration:
`g_{t + 1} = gradOracle(w_t + s_{t + 1} • Δ_t, z_{t + 1})`. -/
noncomputable def oluGrad {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    gradOracle
      (oluIter gradOracle learner w₀ s z t + s (t + 1) • oluUpdate gradOracle learner w₀ s z t)
      (z (t + 1))

@[simp, grind =]
theorem oluIter_zero {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) :
    oluIter gradOracle learner w₀ s z 0 = w₀ := by rfl

@[simp, grind =]
theorem oluIter_succ {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    oluIter gradOracle learner w₀ s z (t + 1) =
      oluIter gradOracle learner w₀ s z t + oluUpdate gradOracle learner w₀ s z t := by rfl

@[simp, grind =]
theorem oluUpdate_zero {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) :
    oluUpdate gradOracle learner w₀ s z 0 = learner 0 Fin.elim0 := by rfl

@[simp, grind =]
theorem oluGrad_zero {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) :
    oluGrad gradOracle learner w₀ s z 0 = 0 := by rfl

@[simp, grind =]
theorem oluGrad_succ {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    oluGrad gradOracle learner w₀ s z (t + 1) =
      gradOracle
        (oluIter gradOracle learner w₀ s z t + s (t + 1) • oluUpdate gradOracle learner w₀ s z t)
        (z (t + 1)) := by rfl

/-- The recorded gradient history in `oluRollout` agrees entrywise with `oluGrad`:
`(oluRollout ... t).2 j = oluGrad ... (j.val + 1)`. -/
theorem oluRollout_hist_eq_oluGrad {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) :
    ∀ (t : ℕ) (j : Fin t),
      (oluRollout gradOracle learner w₀ s z t).2 j =
        oluGrad gradOracle learner w₀ s z (j.val + 1)
  | 0, j => Fin.elim0 j
  | t + 1, j => by
    dsimp [oluRollout]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [oluGrad, oluIter, oluUpdate]
    · simp [Fin.snoc_castSucc, oluRollout_hist_eq_oluGrad gradOracle learner w₀ s z t i]

/-- Causal OLU update rule: `Δ_t = learner t (g_1, ..., g_t)`. -/
theorem oluUpdate_eq_learner_oluGrad {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ) :
    oluUpdate gradOracle learner w₀ s z t =
      learner t (fun j : Fin t ↦ oluGrad gradOracle learner w₀ s z (j.val + 1)) := by
  rw [oluUpdate]
  congr 1
  ext j i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (oluRollout_hist_eq_oluGrad gradOracle learner w₀ s z t j)

/-- Locality of `oluRollout`: `oluRollout ... t` depends on `s` and `z` only at indices
`1, ..., t`. -/
theorem oluRollout_congr {d : ℕ} {Z : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (learner : OnlineLearner d) (w₀ : EuclideanSpace ℝ (Fin d))
    {s₁ s₂ : ℕ → ℝ} {z₁ z₂ : ℕ → Z} :
    ∀ {t : ℕ}, (∀ k ∈ Finset.Icc 1 t, s₁ k = s₂ k) → (∀ k ∈ Finset.Icc 1 t, z₁ k = z₂ k) →
      oluRollout gradOracle learner w₀ s₁ z₁ t = oluRollout gradOracle learner w₀ s₂ z₂ t
  | 0, _, _ => rfl
  | t + 1, hs, hz => by
    have ih := oluRollout_congr gradOracle learner w₀
      (fun k hk ↦ hs k (Finset.Icc_subset_Icc_right (Nat.le_succ t) hk))
      (fun k hk ↦ hz k (Finset.Icc_subset_Icc_right (Nat.le_succ t) hk))
    have hs_top := hs (t + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 t, le_rfl⟩)
    have hz_top := hz (t + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 t, le_rfl⟩)
    dsimp [oluRollout]
    rw [ih, hs_top, hz_top]

end Papers.arxiv_2402_01567
