module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Zhiyu Zhang, Yunbum Kook, Yan
   Dai, "Understanding Adam Optimizer via Online Learning of Updates: Adam is FTRL in Disguise",
   arXiv:2402.01567 (v2), https://arxiv.org/abs/2402.01567. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01567.Partitions
import Papers.arxiv_2402_01567.AdamFtrl

/-!
# Static and Discounted Regret of Scale-Free FTRL (`arXiv:2402.01567v2`)

Self-contained static regret analysis of 1D scale-free Follow-the-Regularized-Leader (both
unconstrained and `[-D, D]`-clipped) via Cutkosky-style auxiliary gradient clipping, together with
the resulting `β`-discounted regret bounds for `β`-FTRL and `β`-FTRL`_D` from Ahn, Zhang, Kook, and
Dai (`arXiv:2402.01567v2`), proved under standard Lean axioms.

## Main declarations

- **Update bound and Cutkosky clipping**: `abs_scaleFreeFtrl_le_mul_sqrt`, `clippedLoss`,
  `clippedLoss_sq_div_sqrt_le`, `abs_sub_clippedLoss_le`, `sum_abs_sub_clippedLoss_le`.
- **Static regret of scale-free FTRL**: `thm_adagrad_ftrl`, `scaleFreeFtrlClip_staticRegret_le`.
- **Discounted regret of `β`-FTRL and `β`-FTRL`_D`**: `thm_dftrl_discount_regret`,
  `thm_dftrl_clip_discount_regret`.

## Source correspondence

- `main_ICML.tex` `\label{pf:thm:dftrl_discount_regret}` (L740): `abs_scaleFreeFtrl_le_mul_sqrt`.
- `main_ICML.tex` L772–820: `clippedLoss`, `clippedLoss_sq_div_sqrt_le`, `abs_sub_clippedLoss_le`,
  `sum_abs_sub_clippedLoss_le`.
- `main_ICML.tex` `\label{thm:adagrad-ftrl}` (L723–728, L750–820): `thm_adagrad_ftrl`.
- `main_ICML.tex` `\label{sec:dftrl-clip}` (L1025–1031): `scaleFreeFtrlClip_staticRegret_le`.
- `main_ICML.tex` `\label{thm:dftrl_discount_regret}` (L844–849, L911–918):
  `thm_dftrl_discount_regret`.
- `main_ICML.tex` `\label{thm:dftrl-clip_discount_regret}` (L1032–1037):
  `thm_dftrl_clip_discount_regret`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01567

open scoped BigOperators

/-! ### Cauchy–Schwarz update bound and Cutkosky gradient-clipping lemmas -/

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

/-- Pointwise Cauchy–Schwarz update bound `|scaleFreeFtrl α v t| ≤ α * √t` for `α ≥ 0`. -/
theorem abs_scaleFreeFtrl_le_mul_sqrt {α : ℝ} (hα : 0 ≤ α) (v : ℕ → ℝ) (t : ℕ) :
    |scaleFreeFtrl α v t| ≤ α * Real.sqrt (t : ℝ) := by
  rw [scaleFreeFtrl_eq, neg_mul, neg_div, abs_neg, abs_div, abs_mul, abs_of_nonneg hα,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  set S := ∑ s ∈ Finset.Icc 1 t, v s ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0, Real.sqrt_zero, div_zero]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.Icc 1 t) v
    have hcard : (Finset.Icc 1 t).card = t := by simp
    rw [hcard] at hcs
    have habs : |∑ s ∈ Finset.Icc 1 t, v s| ≤ Real.sqrt (t : ℝ) * Real.sqrt S := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg t)]
      exact Real.sqrt_le_sqrt hcs
    calc
      α * |∑ s ∈ Finset.Icc 1 t, v s|
          ≤ α * (Real.sqrt (t : ℝ) * Real.sqrt S) := mul_le_mul_of_nonneg_left habs hα
      _ = α * Real.sqrt (t : ℝ) * Real.sqrt S := by ring

/-- Cutkosky-clipped gradient `ṽ_t = clip_{√(∑_{s = 1}^{t - 1} v_s^2)}(v_t)` used in the analysis
of scale-free FTRL. -/
noncomputable def clippedLoss (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  clip (Real.sqrt (∑ s ∈ Finset.Icc 1 (t - 1), v s ^ 2)) (v t)

theorem clippedLoss_def :
    clippedLoss = fun v t ↦ clip (Real.sqrt (∑ s ∈ Finset.Icc 1 (t - 1), v s ^ 2)) (v t) := by
  rfl

theorem clippedLoss_eq (v : ℕ → ℝ) (t : ℕ) :
    clippedLoss v t = clip (Real.sqrt (∑ s ∈ Finset.Icc 1 (t - 1), v s ^ 2)) (v t) := by
  rfl

/-- One-step square-root telescoping bound for the squared Cutkosky-clipped gradient: whenever
`0 < ∑_{s = 1}^t v_s^2`,
`ṽ_{t + 1}^2 / √(∑_{s = 1}^t v_s^2) ≤ 2 √2 (√(∑_{s = 1}^{t + 1} v_s^2) - √(∑_{s = 1}^t v_s^2))`. -/
theorem clippedLoss_sq_div_sqrt_le (v : ℕ → ℝ) {t : ℕ}
    (hpos : 0 < ∑ s ∈ Finset.Icc 1 t, v s ^ 2) :
    clippedLoss v (t + 1) ^ 2 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) ≤
      2 * Real.sqrt 2 *
        (Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2) -
          Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) := by
  set A := ∑ s ∈ Finset.Icc 1 t, v s ^ 2
  set c := clippedLoss v (t + 1)
  have hA_nn : 0 ≤ A := le_of_lt hpos
  have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hpos
  have hc_def : c = clip (Real.sqrt A) (v (t + 1)) := by
    dsimp [c]
    rw [clippedLoss_eq, Nat.add_sub_cancel]
  have hc_le_sqrtA : |c| ≤ Real.sqrt A := by
    rw [hc_def]
    exact abs_clip_le (Real.sqrt_nonneg A) (v (t + 1))
  have hc_le_v : |c| ≤ |v (t + 1)| := by
    rw [hc_def]
    exact abs_clip_le_abs (Real.sqrt_nonneg A) (v (t + 1))
  have hc2_le_A : c ^ 2 ≤ A := by
    calc
      c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      _ ≤ Real.sqrt A ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc_le_sqrtA 2
      _ = A := Real.sq_sqrt hA_nn
  have hc2_le_v2 : c ^ 2 ≤ v (t + 1) ^ 2 := by
    calc
      c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      _ ≤ |v (t + 1)| ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc_le_v 2
      _ = v (t + 1) ^ 2 := sq_abs (v (t + 1))
  have hsqrt2_ge_one : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_Ac_le : Real.sqrt (A + c ^ 2) ≤ Real.sqrt 2 * Real.sqrt A := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_diff_nn : 0 ≤ Real.sqrt (A + c ^ 2) - Real.sqrt A :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg c]))
  have hdiff_sq :
      (Real.sqrt (A + c ^ 2) - Real.sqrt A) * (Real.sqrt (A + c ^ 2) + Real.sqrt A) = c ^ 2 := by
    have h1 : Real.sqrt (A + c ^ 2) ^ 2 = A + c ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
    nlinarith
  have hsum_sqrt_le :
      Real.sqrt (A + c ^ 2) + Real.sqrt A ≤ 2 * Real.sqrt 2 * Real.sqrt A := by
    nlinarith [Real.sqrt_nonneg A]
  have hc2_bound :
      c ^ 2 ≤ (Real.sqrt (A + c ^ 2) - Real.sqrt A) * (2 * Real.sqrt 2 * Real.sqrt A) := by
    calc
      c ^ 2 = (Real.sqrt (A + c ^ 2) - Real.sqrt A) * (Real.sqrt (A + c ^ 2) + Real.sqrt A) :=
        hdiff_sq.symm
      _ ≤ (Real.sqrt (A + c ^ 2) - Real.sqrt A) * (2 * Real.sqrt 2 * Real.sqrt A) :=
        mul_le_mul_of_nonneg_left hsum_sqrt_le hsqrt_diff_nn
  have hstep1 : c ^ 2 / Real.sqrt A ≤
      2 * Real.sqrt 2 * (Real.sqrt (A + c ^ 2) - Real.sqrt A) := by
    rw [div_le_iff₀ hsqrtA_pos]
    linarith
  have hA_succ : ∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2 = A + v (t + 1) ^ 2 :=
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 t) (fun s ↦ v s ^ 2)
  have hsqrt_mono :
      Real.sqrt (A + c ^ 2) ≤ Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2) := by
    rw [hA_succ]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2sqrt2_nn : 0 ≤ 2 * Real.sqrt 2 := by positivity
  exact hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) h2sqrt2_nn)

private lemma maxAbsOn_le_sqrt_sum_sq (v : ℕ → ℝ) (k : ℕ) :
    maxAbsOn v k ≤ Real.sqrt (∑ s ∈ Finset.Icc 1 k, v s ^ 2) := by
  rw [maxAbsOn_le_iff (Real.sqrt_nonneg _)]
  intro s hs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun r ↦ v r ^ 2) (fun r _ ↦ sq_nonneg (v r)) hs)

/-- Pointwise Cutkosky clipping residual bound
`|v_t - ṽ_t| ≤ max_{s ∈ [1, t]} |v_s| - max_{s ∈ [1, t - 1]} |v_s|` for `t ≥ 1`. -/
theorem abs_sub_clippedLoss_le (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    |v t - clippedLoss v t| ≤ maxAbsOn v t - maxAbsOn v (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  rw [clippedLoss_eq, Nat.add_sub_cancel, abs_sub_clip_eq (Real.sqrt_nonneg _), maxAbsOn_succ]
  have hmax_le : maxAbsOn v k ≤ Real.sqrt (∑ s ∈ Finset.Icc 1 k, v s ^ 2) :=
    maxAbsOn_le_sqrt_sum_sq v k
  refine max_le ?_ ?_
  · linarith [le_max_left (maxAbsOn v k) |v (k + 1)|]
  · linarith [le_max_right (maxAbsOn v k) |v (k + 1)|]

/-- Telescoping bound `∑_{t = 1}^T |v_t - ṽ_t| ≤ max_{t ∈ [1, T]} |v_t|` on cumulative Cutkosky
clipping residuals. -/
theorem sum_abs_sub_clippedLoss_le (v : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, |v t - clippedLoss v t| ≤ maxAbsOn v T := by
  have htel : ∑ t ∈ Finset.Icc 1 T, (maxAbsOn v t - maxAbsOn v (t - 1)) = maxAbsOn v T := by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
      simp
  calc
    ∑ t ∈ Finset.Icc 1 T, |v t - clippedLoss v t|
        ≤ ∑ t ∈ Finset.Icc 1 T, (maxAbsOn v t - maxAbsOn v (t - 1)) :=
          Finset.sum_le_sum fun t ht ↦ abs_sub_clippedLoss_le v (Finset.mem_Icc.mp ht).1
    _ = maxAbsOn v T := htel

/-! ### Static regret of unconstrained and clipped scale-free FTRL -/

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc a (b - 1), (f t - f (t + 1)) = f a - f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    have hlt : a - 1 < a := Nat.sub_lt ha zero_lt_one
    simp [Finset.Icc_eq_empty_of_lt hlt]
  | succ k ih =>
    have hle : a ≤ a + k := Nat.le_add_right a k
    have htop : a + (k + 1) - 1 = (a + k - 1) + 1 := by omega
    have ha_le : a ≤ (a + k - 1) + 1 := by omega
    rw [htop, Finset.sum_Icc_succ_top ha_le, ih hle]
    have hk : a + k - 1 + 1 = a + k := by omega
    rw [hk]
    ring

private lemma ftrl_one_step_clipped_le {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη_le : 1 / η₁ ≤ 1 / η₂)
    (v : ℕ → ℝ) (t : ℕ) {Δ₁ Δ₂ : ℝ}
    (hsc : (Δ₂ - Δ₁) ^ 2 ≤ 2 * η₁ * (ftrlObj η₁ v t Δ₂ - ftrlObj η₁ v t Δ₁)) :
    ftrlObj η₁ v t Δ₁ - ftrlObj η₂ v (t + 1) Δ₂ + v (t + 1) * Δ₁ ≤
      (η₁ / 2) * clippedLoss v (t + 1) ^ 2 +
        |v (t + 1) - clippedLoss v (t + 1)| * (|Δ₁| + |Δ₂|) := by
  have hdiff_obj :
      ftrlObj η₁ v t Δ₂ - ftrlObj η₂ v (t + 1) Δ₂ =
        (1 / η₁ - 1 / η₂) * (Δ₂ ^ 2 / 2) - v (t + 1) * Δ₂ := by
    rw [ftrlObj_apply, ftrlObj_apply, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]
    ring
  have hpen_np : (1 / η₁ - 1 / η₂) * (Δ₂ ^ 2 / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη_le) (by positivity)
  set w := clippedLoss v (t + 1)
  have hquad :
      ftrlObj η₁ v t Δ₁ - ftrlObj η₁ v t Δ₂ + w * (Δ₁ - Δ₂) ≤ (η₁ / 2) * w ^ 2 := by
    have hη_ne : η₁ ≠ 0 := ne_of_gt hη₁
    have hsq_nn : 0 ≤ ((Δ₁ - Δ₂) - η₁ * w) ^ 2 := sq_nonneg _
    have hexp :
        2 * η₁ * ((η₁ / 2) * w ^ 2 - (ftrlObj η₁ v t Δ₁ - ftrlObj η₁ v t Δ₂ + w * (Δ₁ - Δ₂))) =
          2 * η₁ * (ftrlObj η₁ v t Δ₂ - ftrlObj η₁ v t Δ₁) - (Δ₂ - Δ₁) ^ 2 +
            ((Δ₁ - Δ₂) - η₁ * w) ^ 2 := by
      ring
    nlinarith
  have hv_split :
      v (t + 1) * (Δ₁ - Δ₂) ≤ w * (Δ₁ - Δ₂) + |v (t + 1) - w| * (|Δ₁| + |Δ₂|) := by
    have h1 : (v (t + 1) - w) * (Δ₁ - Δ₂) ≤ |(v (t + 1) - w) * (Δ₁ - Δ₂)| := le_abs_self _
    rw [abs_mul] at h1
    have h2 : |Δ₁ - Δ₂| ≤ |Δ₁| + |Δ₂| := by
      simpa [sub_eq_add_neg] using abs_add_le Δ₁ (-Δ₂)
    have h3 : |v (t + 1) - w| * |Δ₁ - Δ₂| ≤ |v (t + 1) - w| * (|Δ₁| + |Δ₂|) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  linarith

/-- Shared FTRL + Cutkosky-clipping core bound for any iterate sequence `Δ` satisfying zero
initialization on zero prefixes, terminal optimality at `u`, and one-step strong convexity. -/
private theorem staticRegret1D_ftrl_core_le {α : ℝ} (hα : 0 < α) {T : ℕ} (hT : 1 ≤ T)
    (v Δ : ℕ → ℝ) (u : ℝ)
    (hΔ_zero : Δ 0 = 0)
    (hΔ_prefix_zero : ∀ t, (∀ s ∈ Finset.Icc 1 t, v s = 0) → Δ t = 0)
    (hmin_T : 0 < ∑ s ∈ Finset.Icc 1 T, v s ^ 2 →
      ftrlObj (α / Real.sqrt (∑ s ∈ Finset.Icc 1 T, v s ^ 2)) v T (Δ T) ≤
        ftrlObj (α / Real.sqrt (∑ s ∈ Finset.Icc 1 T, v s ^ 2)) v T u)
    (hsc : ∀ t, 0 < ∑ s ∈ Finset.Icc 1 t, v s ^ 2 →
      (Δ (t + 1) - Δ t) ^ 2 ≤
        2 * (α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) *
          (ftrlObj (α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) v t (Δ (t + 1)) -
            ftrlObj (α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) v t (Δ t))) :
    staticRegret1D v Δ u T ≤
      (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) +
        2 * maxAbsOn Δ T * maxAbsOn v T := by
  classical
  by_cases hex : ∃ t, t ∈ Finset.Icc 1 T ∧ v t ≠ 0
  · let t₁ := Nat.find hex
    rcases Nat.find_spec hex with ⟨ht₁_mem, hvt₁⟩
    rcases Finset.mem_Icc.mp ht₁_mem with ⟨ht₁_ge, ht₁_le⟩
    let τ := t₁ - 1
    have hτ1_le : τ + 1 ≤ T := by omega
    have hzero_prefix : ∀ s ∈ Finset.Icc 1 τ, v s = 0 := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsτ⟩
      have hslt : s < t₁ := by omega
      by_contra hne
      exact Nat.find_min hex hslt ⟨Finset.mem_Icc.mpr ⟨hs1, (le_of_lt hslt).trans ht₁_le⟩, hne⟩
    have hΔτ : Δ τ = 0 := hΔ_prefix_zero τ hzero_prefix
    have hsum_sq_pos : ∀ t, τ + 1 ≤ t → 0 < ∑ s ∈ Finset.Icc 1 t, v s ^ 2 := by
      intro t ht
      have hmem : t₁ ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht₁_ge, by omega⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hvt₁)
        (Finset.single_le_sum (f := fun s ↦ v s ^ 2) (fun s _ ↦ sq_nonneg _) hmem)
    let η : ℕ → ℝ := fun t ↦ α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)
    have hη_pos : ∀ t, τ + 1 ≤ t → 0 < η t := fun t ht ↦
      div_pos hα (Real.sqrt_pos.mpr (hsum_sq_pos t ht))
    have hinv_η : ∀ t, τ + 1 ≤ t → 1 / η t = Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) / α := by
      intro t ht
      have hs : Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hsum_sq_pos t ht))
      dsimp [η]
      field_simp [ne_of_gt hα, hs]
    have hreg_trim :
        staticRegret1D v Δ u T = ∑ t ∈ Finset.Icc (τ + 1) T, v t * (Δ (t - 1) - u) := by
      rw [staticRegret1D_eq_sum]
      have hunion : Finset.Icc 1 T = Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) T := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
      rw [hunion, Finset.sum_union hdisj]
      have hz : ∑ t ∈ Finset.Icc 1 τ, v t * (Δ (t - 1) - u) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp [hzero_prefix t ht]
      linarith
    have hsum_vu :
        ∑ t ∈ Finset.Icc (τ + 1) T, v t * u =
          ftrlObj (η T) v T u - (u ^ 2 / (2 * α)) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) := by
      have hunion : Finset.Icc 1 T = Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) T := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
      have hfull : ∑ t ∈ Finset.Icc 1 T, v t * u = ∑ t ∈ Finset.Icc (τ + 1) T, v t * u := by
        rw [hunion, Finset.sum_union hdisj]
        have hz : ∑ t ∈ Finset.Icc 1 τ, v t * u = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by simp [hzero_prefix t ht]
        linarith
      rw [← hfull, ftrlObj_apply, Finset.sum_mul]
      have h1T : 1 / (2 * η T) * u ^ 2 =
          (u ^ 2 / (2 * α)) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) := by
        have hinv := hinv_η T hτ1_le
        calc
          1 / (2 * η T) * u ^ 2 = (1 / η T) * (u ^ 2 / 2) := by ring
          _ = (Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) / α) * (u ^ 2 / 2) := by rw [hinv]
          _ = (u ^ 2 / (2 * α)) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) := by ring
      linarith
    have hshift_vΔ :
        ∑ t ∈ Finset.Icc (τ + 1) T, v t * Δ (t - 1) =
          ∑ t ∈ Finset.Icc (τ + 1) (T - 1), v (t + 1) * Δ t := by
      have hbij : ∑ t ∈ Finset.Icc (τ + 1) T, v t * Δ (t - 1) =
          ∑ k ∈ Finset.Icc τ (T - 1), v (k + 1) * Δ k := by
        refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
        · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; have := (Finset.mem_Icc.mp ht).1
          rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
      rw [hbij]
      have hmem_τ : τ ∈ Finset.Icc τ (T - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have herase : (Finset.Icc τ (T - 1)).erase τ = Finset.Icc (τ + 1) (T - 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hmem_τ, herase, hΔτ, mul_zero, zero_add]
    have htel_F :
        ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
          (ftrlObj (η t) v t (Δ t) - ftrlObj (η (t + 1)) v (t + 1) (Δ (t + 1))) =
          ftrlObj (η (τ + 1)) v (τ + 1) (Δ (τ + 1)) - ftrlObj (η T) v T (Δ T) :=
      sum_Icc_sub_succ (fun t ↦ ftrlObj (η t) v t (Δ t)) (Nat.le_add_left 1 τ) hτ1_le
    have hdecomp :
        staticRegret1D v Δ u T =
          (u ^ 2 / (2 * α)) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) +
            (-ftrlObj (η (τ + 1)) v (τ + 1) (Δ (τ + 1))) +
            (∑ t ∈ Finset.Icc (τ + 1) (T - 1),
              (ftrlObj (η t) v t (Δ t) - ftrlObj (η (t + 1)) v (t + 1) (Δ (t + 1)) +
                v (t + 1) * Δ t)) +
            (ftrlObj (η T) v T (Δ T) - ftrlObj (η T) v T u) := by
      rw [hreg_trim, Finset.sum_congr rfl (fun t _ ↦ mul_sub _ _ _),
        Finset.sum_sub_distrib, hshift_vΔ, hsum_vu]
      have hadd := Finset.sum_add_distrib (s := Finset.Icc (τ + 1) (T - 1))
        (f := fun t ↦ ftrlObj (η t) v t (Δ t) - ftrlObj (η (t + 1)) v (t + 1) (Δ (t + 1)))
        (g := fun t ↦ v (t + 1) * Δ t)
      linarith
    have hinit :
        -ftrlObj (η (τ + 1)) v (τ + 1) (Δ (τ + 1)) ≤
          |v (τ + 1) - clippedLoss v (τ + 1)| * (|Δ τ| + |Δ (τ + 1)|) := by
      have hclip0 : clippedLoss v (τ + 1) = 0 := by
        rw [clippedLoss_eq, Nat.add_sub_cancel]
        have hz : ∑ s ∈ Finset.Icc 1 τ, v s ^ 2 = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by simp [hzero_prefix s hs]
        rw [hz, Real.sqrt_zero, clip_zero_left]
      have hsum_τ1 : ∑ s ∈ Finset.Icc 1 (τ + 1), v s = v (τ + 1) := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 τ), Finset.sum_eq_zero hzero_prefix,
          zero_add]
      rw [ftrlObj_apply, hsum_τ1, hclip0, sub_zero, hΔτ, abs_zero, zero_add]
      have hη_τ1 : 0 < η (τ + 1) := hη_pos (τ + 1) le_rfl
      have hquad_nn : 0 ≤ 1 / (2 * η (τ + 1)) * Δ (τ + 1) ^ 2 := by positivity
      have hmul_le : -(v (τ + 1) * Δ (τ + 1)) ≤ |v (τ + 1)| * |Δ (τ + 1)| := by
        have h := le_abs_self (-(v (τ + 1) * Δ (τ + 1)))
        rwa [abs_neg, abs_mul] at h
      linarith
    have hstep_sum :
        ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
          (ftrlObj (η t) v t (Δ t) - ftrlObj (η (t + 1)) v (t + 1) (Δ (t + 1)) +
            v (t + 1) * Δ t) ≤
          (α / 2) * (∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            clippedLoss v (t + 1) ^ 2 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) +
          ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            |v (t + 1) - clippedLoss v (t + 1)| * (|Δ t| + |Δ (t + 1)|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_ge : τ + 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hη_le : 1 / η t ≤ 1 / η (t + 1) := by
        rw [hinv_η t ht_ge, hinv_η (t + 1) (by omega)]
        refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (le_of_lt hα)
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]
        linarith [sq_nonneg (v (t + 1))]
      have hstep := ftrl_one_step_clipped_le (hη_pos t ht_ge) hη_le v t
        (hsc t (hsum_sq_pos t ht_ge))
      have hη_rewrite :
          (η t / 2) * clippedLoss v (t + 1) ^ 2 =
            (α / 2) * (clippedLoss v (t + 1) ^ 2 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) := by
        dsimp [η]; ring
      linarith
    have hvar_sum :
        (α / 2) * (∑ t ∈ Finset.Icc (τ + 1) (T - 1),
          clippedLoss v (t + 1) ^ 2 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) ≤
          Real.sqrt 2 * α * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) := by
      have hle1 :
          ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            clippedLoss v (t + 1) ^ 2 / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) ≤
            ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
              2 * Real.sqrt 2 *
                (Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2) -
                  Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) :=
        Finset.sum_le_sum fun t ht ↦
          clippedLoss_sq_div_sqrt_le v (hsum_sq_pos t (Finset.mem_Icc.mp ht).1)
      have htel_sqrt :
          ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            2 * Real.sqrt 2 *
              (Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2) -
                Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) =
            2 * Real.sqrt 2 *
              (Real.sqrt (∑ s ∈ Finset.Icc 1 T, v s ^ 2) -
                Real.sqrt (∑ s ∈ Finset.Icc 1 (τ + 1), v s ^ 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have h := sum_Icc_sub_succ
          (fun t ↦ Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2))
          (Nat.le_add_left 1 τ) hτ1_le
        have hneg :
            ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
              (Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2) -
                Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)) =
              -∑ t ∈ Finset.Icc (τ + 1) (T - 1),
                (Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2) -
                  Real.sqrt (∑ s ∈ Finset.Icc 1 (t + 1), v s ^ 2)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
        linarith
      have hle2 :
          2 * Real.sqrt 2 *
            (Real.sqrt (∑ s ∈ Finset.Icc 1 T, v s ^ 2) -
              Real.sqrt (∑ s ∈ Finset.Icc 1 (τ + 1), v s ^ 2)) ≤
            2 * Real.sqrt 2 * Real.sqrt (∑ s ∈ Finset.Icc 1 T, v s ^ 2) := by
        have hnn : 0 ≤ Real.sqrt (∑ s ∈ Finset.Icc 1 (τ + 1), v s ^ 2) := Real.sqrt_nonneg _
        have h2nn : 0 ≤ 2 * Real.sqrt 2 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) h2nn
      have hcomb := hle1.trans (htel_sqrt.trans_le hle2)
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ α / 2)
      linarith
    have hclip_sum :
        |v (τ + 1) - clippedLoss v (τ + 1)| * (|Δ τ| + |Δ (τ + 1)|) +
          (∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            |v (t + 1) - clippedLoss v (t + 1)| * (|Δ t| + |Δ (t + 1)|)) ≤
          2 * maxAbsOn Δ T * maxAbsOn v T := by
      have hreindex :
          ∑ t ∈ Finset.Icc (τ + 1) (T - 1),
            |v (t + 1) - clippedLoss v (t + 1)| * (|Δ t| + |Δ (t + 1)|) =
          ∑ k ∈ Finset.Icc (τ + 2) T,
            |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|) := by
        refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
        · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; omega
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
          exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t _; simp
      rw [hreindex]
      have hmerge :
          |v (τ + 1) - clippedLoss v (τ + 1)| * (|Δ τ| + |Δ (τ + 1)|) +
            (∑ k ∈ Finset.Icc (τ + 2) T,
              |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|)) =
          ∑ k ∈ Finset.Icc (τ + 1) T,
            |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|) := by
        have hmem : τ + 1 ∈ Finset.Icc (τ + 1) T :=
          Finset.mem_Icc.mpr ⟨le_rfl, hτ1_le⟩
        have herase : (Finset.Icc (τ + 1) T).erase (τ + 1) = Finset.Icc (τ + 2) T := by
          ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [← Finset.add_sum_erase _ _ hmem, herase, Nat.add_sub_cancel]
      rw [hmerge]
      have hsub_le :
          ∑ k ∈ Finset.Icc (τ + 1) T, |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|) ≤
            ∑ k ∈ Finset.Icc 1 T, |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hterm_le :
          ∑ k ∈ Finset.Icc 1 T, |v k - clippedLoss v k| * (|Δ (k - 1)| + |Δ k|) ≤
            ∑ k ∈ Finset.Icc 1 T, |v k - clippedLoss v k| * (2 * maxAbsOn Δ T) := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkT⟩
        have hk_le : |Δ k| ≤ maxAbsOn Δ T := abs_le_maxAbsOn Δ hk
        have hkm1_le : |Δ (k - 1)| ≤ maxAbsOn Δ T := by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · simp [hΔ_zero, maxAbsOn_nonneg]
          · exact abs_le_maxAbsOn Δ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        linarith
      have htot :
          ∑ k ∈ Finset.Icc 1 T, |v k - clippedLoss v k| * (2 * maxAbsOn Δ T) ≤
            2 * maxAbsOn Δ T * maxAbsOn v T := by
        rw [← Finset.sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (sum_abs_sub_clippedLoss_le v T)
          (mul_nonneg zero_le_two (maxAbsOn_nonneg Δ T))
      exact hsub_le.trans (hterm_le.trans htot)
    have hterm_T : ftrlObj (η T) v T (Δ T) - ftrlObj (η T) v T u ≤ 0 :=
      sub_nonpos.mpr (hmin_T (hsum_sq_pos T hτ1_le))
    linarith [hdecomp, hinit, hstep_sum, hvar_sum, hclip_sum, hterm_T]
  · push Not at hex
    have hreg0 : staticRegret1D v Δ u T = 0 := by
      rw [staticRegret1D_eq_sum]
      exact Finset.sum_eq_zero fun t ht ↦ by simp [hex t ht]
    rw [hreg0]
    have hnn1 : 0 ≤ (u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) := by positivity
    have hnn2 : 0 ≤ 2 * maxAbsOn Δ T * maxAbsOn v T :=
      mul_nonneg (mul_nonneg zero_le_two (maxAbsOn_nonneg Δ T)) (maxAbsOn_nonneg v T)
    linarith

/-- Static regret bound for unconstrained 1D scale-free FTRL: for `α > 0`, `T ≥ 1`, any loss
sequence `v`, and any comparator `u ∈ ℝ`,
`∑_{t = 1}^T v_t (Δ_{t - 1} - u) ≤ (u^2 / (2 α) + √2 α) √(∑_{t = 1}^T v_t^2) +
2 (max_{t ∈ [1, T]} |Δ_t|) (max_{t ∈ [1, T]} |v_t|)`. -/
theorem thm_adagrad_ftrl {α : ℝ} (hα : 0 < α) {T : ℕ} (hT : 1 ≤ T) (v : ℕ → ℝ) (u : ℝ) :
    staticRegret1D v (scaleFreeFtrl α v) u T ≤
      (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) +
        2 * maxAbsOn (scaleFreeFtrl α v) T * maxAbsOn v T := by
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)
  have hsf_eq : ∀ t, scaleFreeFtrl α v t = ftrlUpdate η v t := by
    intro t
    rw [scaleFreeFtrl_eq, ftrlUpdate_eq]
    dsimp [η]
    ring
  refine staticRegret1D_ftrl_core_le hα hT v (scaleFreeFtrl α v) u
    (scaleFreeFtrl_zero α v) ?_ ?_ ?_
  · intro t hz
    rw [scaleFreeFtrl_eq, Finset.sum_eq_zero hz, mul_zero, zero_div]
  · intro hpos
    have hηT : 0 < η T := div_pos hα (Real.sqrt_pos.mpr hpos)
    have hsq := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hηT) u
    rw [← hsf_eq T] at hsq
    nlinarith [sq_nonneg (u - scaleFreeFtrl α v T)]
  · intro t hpos
    have hηt : 0 < η t := div_pos hα (Real.sqrt_pos.mpr hpos)
    have hsq := two_mul_ftrlObj_sub_ftrlUpdate v (ne_of_gt hηt) (scaleFreeFtrl α v (t + 1))
    rw [← hsf_eq t] at hsq
    linarith

/-- Static regret bound for `[-D, D]`-clipped 1D scale-free FTRL (`D ≥ 0`, `α > 0`, `T ≥ 1`)
against any bounded comparator `|u| ≤ D`. -/
theorem scaleFreeFtrlClip_staticRegret_le {D α : ℝ} (hD : 0 ≤ D) (hα : 0 < α)
    {T : ℕ} (hT : 1 ≤ T) (v : ℕ → ℝ) {u : ℝ} (hu : |u| ≤ D) :
    staticRegret1D v (fun t ↦ clip D (scaleFreeFtrl α v t)) u T ≤
      (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v t ^ 2) +
        2 * D * maxAbsOn v T := by
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt (∑ s ∈ Finset.Icc 1 t, v s ^ 2)
  let Δ_D : ℕ → ℝ := fun t ↦ clip D (scaleFreeFtrl α v t)
  have hΔ_eq : ∀ t, Δ_D t = -clip D (η t * ∑ s ∈ Finset.Icc 1 t, v s) := by
    intro t
    have harg : scaleFreeFtrl α v t = -(η t * ∑ s ∈ Finset.Icc 1 t, v s) := by
      rw [scaleFreeFtrl_eq]; dsimp [η]; ring
    dsimp [Δ_D]
    rw [harg, clip_neg]
  have hcore := staticRegret1D_ftrl_core_le hα hT v Δ_D u
    (by simp [Δ_D])
    (fun t hz ↦ by dsimp [Δ_D]; rw [scaleFreeFtrl_eq, Finset.sum_eq_zero hz]; simp)
    (fun hpos ↦ by
      have hηT : 0 < η T := div_pos hα (Real.sqrt_pos.mpr hpos)
      have hu_mem : u ∈ Set.Icc (-D) D := abs_le.mp hu
      have hst := sq_sub_le_two_mul_ftrlObj_sub_neg_clip hD v hηT hu_mem
      dsimp only at hst
      rw [← hΔ_eq T] at hst
      nlinarith [sq_nonneg (u - Δ_D T)])
    (fun t hpos ↦ by
      have hηt : 0 < η t := div_pos hα (Real.sqrt_pos.mpr hpos)
      have hmem : Δ_D (t + 1) ∈ Set.Icc (-D) D := clip_mem_Icc hD _
      have hst := sq_sub_le_two_mul_ftrlObj_sub_neg_clip hD v hηt hmem
      dsimp only at hst
      rwa [← hΔ_eq t] at hst)
  have hmax_le : maxAbsOn Δ_D T ≤ D :=
    (maxAbsOn_le_iff hD).mpr fun t _ ↦ abs_clip_le hD _
  have hpen : 2 * maxAbsOn Δ_D T * maxAbsOn v T ≤ 2 * D * maxAbsOn v T := by
    refine mul_le_mul_of_nonneg_right ?_ (maxAbsOn_nonneg v T)
    linarith
  exact hcore.trans (by linarith)

/-! ### Discounted regret bounds for `β`-FTRL and `β`-FTRL`_D` -/

private lemma pow_mul_inv_pow_eq {β : ℝ} (hβ : 0 < β) {t T : ℕ} (ht : t ≤ T) :
    β ^ T * (β⁻¹) ^ t = β ^ (T - t) := by
  have hT : T = (T - t) + t := (Nat.sub_add_cancel ht).symm
  conv_lhs => rw [hT]
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hβ), one_pow, mul_one]

private lemma discountedRegret_eq_pow_mul_staticRegret1D {β : ℝ} (hβ : 0 < β)
    (v Δ : ℕ → ℝ) (u : ℝ) (T : ℕ) :
    discountedRegret β v Δ u T =
      β ^ T * staticRegret1D (fun s ↦ (β⁻¹) ^ s * v s) Δ u T := by
  rw [discountedRegret_eq_sum, staticRegret1D_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hsplit := pow_mul_inv_pow_eq hβ (Finset.mem_Icc.mp ht).2
  calc
    β ^ (T - t) * v t * (Δ (t - 1) - u)
        = (β ^ T * (β⁻¹) ^ t) * v t * (Δ (t - 1) - u) := by rw [hsplit]
    _ = β ^ T * ((β⁻¹) ^ t * v t * (Δ (t - 1) - u)) := by ring

private lemma pow_mul_sqrt_rescaled_eq_sqrt_discountedVariance {β : ℝ} (hβ : 0 < β)
    (v : ℕ → ℝ) (T : ℕ) :
    β ^ T * Real.sqrt (∑ t ∈ Finset.Icc 1 T, ((β⁻¹) ^ t * v t) ^ 2) =
      Real.sqrt (discountedVariance β v T) := by
  have hpow_pos : 0 < β ^ T := pow_pos hβ T
  rw [← Real.sqrt_sq (le_of_lt hpow_pos), ← Real.sqrt_mul (sq_nonneg (β ^ T)),
    discountedVariance_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hsplit := pow_mul_inv_pow_eq hβ (Finset.mem_Icc.mp ht).2
  calc
    (β ^ T) ^ 2 * ((β⁻¹) ^ t * v t) ^ 2
        = (β ^ T * (β⁻¹) ^ t * v t) ^ 2 := by ring
    _ = (β ^ (T - t) * v t) ^ 2 := by rw [hsplit]

private lemma pow_mul_maxAbsOn_rescaled_eq {β : ℝ} (hβ : 0 < β) (v : ℕ → ℝ) (T : ℕ) :
    β ^ T * maxAbsOn (fun s ↦ (β⁻¹) ^ s * v s) T =
      maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
  have hpow_pos : 0 < β ^ T := pow_pos hβ T
  apply le_antisymm
  · rw [← le_div_iff₀' hpow_pos]
    refine (maxAbsOn_le_iff (div_nonneg (maxAbsOn_nonneg _ T) (le_of_lt hpow_pos))).mpr ?_
    intro t ht
    rw [le_div_iff₀' hpow_pos]
    have hsplit := pow_mul_inv_pow_eq hβ (Finset.mem_Icc.mp ht).2
    have habs : β ^ T * |(β⁻¹) ^ t * v t| = |β ^ (T - t) * v t| := by
      rw [← abs_of_pos hpow_pos, ← abs_mul, ← mul_assoc, hsplit]
    rw [habs]
    exact abs_le_maxAbsOn (fun s ↦ β ^ (T - s) * v s) ht
  · refine (maxAbsOn_le_iff
      (mul_nonneg (le_of_lt hpow_pos) (maxAbsOn_nonneg _ T))).mpr ?_
    intro t ht
    have hsplit := pow_mul_inv_pow_eq hβ (Finset.mem_Icc.mp ht).2
    have habs : |β ^ (T - t) * v t| = β ^ T * |(β⁻¹) ^ t * v t| := by
      rw [← abs_of_pos hpow_pos, ← abs_mul, ← mul_assoc, hsplit]
    rw [habs]
    exact mul_le_mul_of_nonneg_left (abs_le_maxAbsOn (fun s ↦ (β⁻¹) ^ s * v s) ht)
      (le_of_lt hpow_pos)

/-- Discounted regret bound for `β`-FTRL (`α > 0`, `β ∈ (0, 1]`, `T ≥ 1`):
`R_{T; β}(u) ≤ (u^2 / (2 α) + √2 α) √(V_β(v_{1 : T})) +
2 (max_{t ∈ [1, T]} |Δ_t|) (max_{t ∈ [1, T]} |β^{T - t} v_t|)`. -/
theorem thm_dftrl_discount_regret {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (v : ℕ → ℝ) (u : ℝ) :
    discountedRegret β v (dftrl α β v) u T ≤
      (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
        2 * maxAbsOn (dftrl α β v) T * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
  let v' : ℕ → ℝ := fun s ↦ (β⁻¹) ^ s * v s
  have hdftrl : dftrl α β v = scaleFreeFtrl α v' :=
    funext (dftrl_eq_scaleFreeFtrl_rescaled α hβ0 v)
  have hbase := thm_adagrad_ftrl hα hT v' u
  have hpow_pos : 0 < β ^ T := pow_pos hβ0 T
  have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hpow_pos)
  rw [← hdftrl, ← discountedRegret_eq_pow_mul_staticRegret1D hβ0 v (dftrl α β v) u T] at hmul
  have hrhs :
      β ^ T * ((u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2) +
          2 * maxAbsOn (dftrl α β v) T * maxAbsOn v' T) =
        (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
          2 * maxAbsOn (dftrl α β v) T * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
    calc
      β ^ T * ((u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2) +
            2 * maxAbsOn (dftrl α β v) T * maxAbsOn v' T)
          = (u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
              (β ^ T * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2)) +
            2 * maxAbsOn (dftrl α β v) T * (β ^ T * maxAbsOn v' T) := by ring
      _ = (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
            2 * maxAbsOn (dftrl α β v) T * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
          rw [pow_mul_sqrt_rescaled_eq_sqrt_discountedVariance hβ0 v T,
            pow_mul_maxAbsOn_rescaled_eq hβ0 v T]
  exact hmul.trans_eq hrhs

/-- Discounted regret bound for `[-D, D]`-clipped `β`-FTRL`_D` (`D ≥ 0`, `α > 0`, `β ∈ (0, 1]`,
`T ≥ 1`) against any comparator `|u| ≤ D`. -/
theorem thm_dftrl_clip_discount_regret {D α β : ℝ} (hD : 0 ≤ D) (hα : 0 < α)
    (hβ0 : 0 < β) (_hβ1 : β ≤ 1) {T : ℕ} (hT : 1 ≤ T) (v : ℕ → ℝ) {u : ℝ} (hu : |u| ≤ D) :
    discountedRegret β v (dftrlClip D α β v) u T ≤
      (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
        2 * D * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
  let v' : ℕ → ℝ := fun s ↦ (β⁻¹) ^ s * v s
  have hdftrl : dftrlClip D α β v = fun t ↦ clip D (scaleFreeFtrl α v' t) :=
    funext (dftrlClip_eq_scaleFreeFtrl_rescaled_clip D α hβ0 v)
  have hbase := scaleFreeFtrlClip_staticRegret_le hD hα hT v' hu
  have hpow_pos : 0 < β ^ T := pow_pos hβ0 T
  have hmul := mul_le_mul_of_nonneg_left hbase (le_of_lt hpow_pos)
  rw [← hdftrl,
    ← discountedRegret_eq_pow_mul_staticRegret1D hβ0 v (dftrlClip D α β v) u T] at hmul
  have hrhs :
      β ^ T * ((u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
        Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2) + 2 * D * maxAbsOn v' T) =
        (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
          2 * D * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
    calc
      β ^ T * ((u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
          Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2) + 2 * D * maxAbsOn v' T)
          = (u ^ 2 / (2 * α) + Real.sqrt 2 * α) *
              (β ^ T * Real.sqrt (∑ t ∈ Finset.Icc 1 T, v' t ^ 2)) +
            2 * D * (β ^ T * maxAbsOn v' T) := by ring
      _ = (u ^ 2 / (2 * α) + Real.sqrt 2 * α) * Real.sqrt (discountedVariance β v T) +
            2 * D * maxAbsOn (fun t ↦ β ^ (T - t) * v t) T := by
          rw [pow_mul_sqrt_rescaled_eq_sqrt_discountedVariance hβ0 v T,
            pow_mul_maxAbsOn_rescaled_eq hβ0 v T]
  exact hmul.trans_eq hrhs

end Papers.arxiv_2402_01567
