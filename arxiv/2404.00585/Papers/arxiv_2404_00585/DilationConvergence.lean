module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.WienerAlgebra

import Mathlib.Topology.MetricSpace.Basic

/-!
# Class `C` Windows and Wiener-Norm Convergence under Dilation

Formalization of Definition 1 (the class `C` of continuous functions vanishing near `0` and
constant outside `[-Δ, Δ]`) and the Section 2 Wiener-norm convergence estimates
`‖(A(x) - A(sx)) |x|^γ‖_W → 0` and `‖h(x) - s^{-γ} h(sx)‖_W → 0` as `s → 1` from
Aleksei Kulikov, *Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`).

## Main declarations

- `Papers.arxiv_2404_00585.IsRealClassC`: Definition 1 with real asymptotic values `A₁, A₂ ∈ ℝ`.
- `Papers.arxiv_2404_00585.IsClassC`: Definition 1 allowing complex asymptotic values
  `A₁, A₂ ∈ ℂ` (generalizing `IsRealClassC` and covering complex rational functions).
- `Papers.arxiv_2404_00585.memContinuousWienerAlgebra_of_support_bound`: compactly supported
  continuous functions belong to `W₀` with explicit Wiener norm bound.
- `Papers.arxiv_2404_00585.classC_dilation_tendsto_zero`:
  `‖(A x - A (s * x)) * |x| ^ γ‖_W → 0` as `s → 1`.
- `Papers.arxiv_2404_00585.wienerZero_dilation_tendsto_zero`:
  `‖h x - h (s * x)‖_W → 0` as `s → 1` for `h ∈ W₀`.
- `Papers.arxiv_2404_00585.singular_plus_wienerZero_diff_tendsto_zero`:
  `‖g x - s ^ (-γ) * g (s * x)‖_W → 0` as `s → 1` for `g(x) = A(x) |x|^γ + h(x)`.

## Source correspondence

From `main.tex`:
- Definition 1 (`main.tex:205-207`): `IsRealClassC`, `IsClassC`.
- Section 2 dilation norm estimates (`main.tex:254-275`, `W continuity`):
  `classC_dilation_tendsto_zero`, `wienerZero_dilation_tendsto_zero`,
  `singular_plus_wienerZero_diff_tendsto_zero`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00585

/-! ### Class `C` (`Definition 1`) -/

/-- Definition 1 (`main.tex:205-207`): a continuous function `A : ℝ → ℂ` belongs to the real class
`C` if there exist `0 < δ < Δ` and `A₁, A₂ ∈ ℝ` such that `A(x) = 0` for `|x| < δ`,
`A(x) = A₁` for `x < -Δ`, and `A(x) = A₂` for `x > Δ`. -/
def IsRealClassC (A : ℝ → ℂ) : Prop :=
  Continuous A ∧ ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∃ A₁ A₂ : ℝ,
    (∀ x : ℝ, |x| < δ → A x = 0) ∧
    (∀ x : ℝ, x < -Δ → A x = (A₁ : ℂ)) ∧
    (∀ x : ℝ, Δ < x → A x = (A₂ : ℂ))

/-- Definitional equation for `IsRealClassC`. -/
theorem isRealClassC_def (A : ℝ → ℂ) :
    IsRealClassC A = (Continuous A ∧ ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∃ A₁ A₂ : ℝ,
      (∀ x : ℝ, |x| < δ → A x = 0) ∧
      (∀ x : ℝ, x < -Δ → A x = (A₁ : ℂ)) ∧
      (∀ x : ℝ, Δ < x → A x = (A₂ : ℂ))) := by
  rfl

/-- Complex-valued class `C`: continuous functions `A : ℝ → ℂ` vanishing for `|x| < δ` and equal
to constants `A₁, A₂ ∈ ℂ` for `x < -Δ` and `x > Δ` (`0 < δ < Δ`). -/
def IsClassC (A : ℝ → ℂ) : Prop :=
  Continuous A ∧ ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∃ A₁ A₂ : ℂ,
    (∀ x : ℝ, |x| < δ → A x = 0) ∧
    (∀ x : ℝ, x < -Δ → A x = A₁) ∧
    (∀ x : ℝ, Δ < x → A x = A₂)

/-- Definitional equation for `IsClassC`. -/
theorem isClassC_def (A : ℝ → ℂ) :
    IsClassC A = (Continuous A ∧ ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∃ A₁ A₂ : ℂ,
      (∀ x : ℝ, |x| < δ → A x = 0) ∧
      (∀ x : ℝ, x < -Δ → A x = A₁) ∧
      (∀ x : ℝ, Δ < x → A x = A₂)) := by
  rfl

/-- Every function in `IsRealClassC` belongs to `IsClassC`. -/
theorem IsRealClassC.toIsClassC {A : ℝ → ℂ} (hA : IsRealClassC A) : IsClassC A := by
  obtain ⟨hcont, δ, Δ, hδ, hδΔ, A₁, A₂, h0, h1, h2⟩ := hA
  exact ⟨hcont, δ, Δ, hδ, hδΔ, (A₁ : ℂ), (A₂ : ℂ), h0, h1, h2⟩

/-! ### Compactly Supported Continuous Functions in `W₀` -/

/-- A continuous function `f : ℝ → ℂ` supported in `[-(N : ℝ), N]` (`N : ℕ`) with `‖f x‖ ≤ M`
belongs to `W₀` and satisfies `wienerNorm f ≤ (2 * N + 2) * M`. -/
theorem memContinuousWienerAlgebra_of_support_bound {f : ℝ → ℂ} (hf : Continuous f)
    (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ x : ℝ, (N : ℝ) < |x| → f x = 0)
    (hbound : ∀ x : ℝ, |x| ≤ (N : ℝ) → ‖f x‖ ≤ M) :
    MemContinuousWienerAlgebra f ∧ wienerNorm f ≤ (2 * (N : ℝ) + 2) * M := by
  classical
  let w : ℤ → ℝ := fun n ↦ if (-(N : ℤ) - 1 ≤ n ∧ n ≤ (N : ℤ)) then M else 0
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by dsimp only [w]; split_ifs <;> [exact hM; exact le_rfl]
  have hwsum : Summable w := by
    refine ⟨∑ n ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ), w n,
      hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_⟩
    simp only [w, Finset.mem_Icc] at hn ⊢
    rw [ite_eq_right_iff]; intro h; exact absurd h hn
  have hdom : ∀ (n : ℤ) (x : ℝ), x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) → ‖f x‖ ≤ w n := fun n x hx ↦ by
    dsimp only [w]
    split_ifs with hn
    · by_cases hNx : |x| ≤ (N : ℝ)
      · exact hbound x hNx
      · rw [hsupp x (lt_of_not_ge hNx), norm_zero]; exact hM
    · have hgt : (N : ℝ) < |x| := by
        rw [not_and_or] at hn
        rcases hn with hlt | hgt
        · have h1 : (n : ℝ) + 1 ≤ -((N : ℝ) + 1) := by
            have : n + 1 ≤ -((N + 1 : ℕ) : ℤ) := by omega
            exact_mod_cast this
          rw [abs_of_neg (by linarith [hx.2, (Nat.cast_nonneg (α := ℝ) N)])]
          linarith [hx.2]
        · have h1 : (N : ℝ) + 1 ≤ (n : ℝ) := by
            have : (N : ℤ) + 1 ≤ n := by omega
            exact_mod_cast this
          rw [abs_of_nonneg (by linarith [hx.1, (Nat.cast_nonneg (α := ℝ) N)])]
          linarith [hx.1]
      rw [hsupp x hgt, norm_zero]
  obtain ⟨hW, hnorm⟩ := memWienerAlgebra_of_dom hf.measurable hw0 hwsum hdom
  rw [memContinuousWienerAlgebra_iff]
  refine ⟨⟨hW, hf⟩, hnorm.trans ?_⟩
  have htsum : ∑' n : ℤ, w n = ∑ n ∈ Finset.Icc (-(N : ℤ) - 1) (N : ℤ), M := by
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ) - 1) (N : ℤ))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [w, Finset.mem_Icc.mp hn, and_self, ↓reduceIte]
    · intro n hn
      simp only [w, Finset.mem_Icc] at hn ⊢
      rw [ite_eq_right_iff]; intro h; exact absurd h hn
  rw [htsum, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have hcard : (((N : ℤ) + 1 - (-(N : ℤ) - 1)).toNat : ℝ) = 2 * (N : ℝ) + 2 := by
    have heq : (N : ℤ) + 1 - (-(N : ℤ) - 1) = ((2 * N + 2 : ℕ) : ℤ) := by omega
    rw [heq, Int.toNat_natCast]
    push_cast; ring
  rw [hcard]

/-! ### Convergence of the Class `C` Singular Term (`main.tex:258-261`) -/

/-- For `A` in class `C` and any `γ : ℝ`, the dilated difference `(A(x) - A(sx)) |x|^γ` belongs
to `W₀` for `1/2 < s < 2`, and its Wiener norm tends to `0` as `s → 1`. -/
theorem classC_dilation_tendsto_zero {A : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ) :
    (∀ s : ℝ, 1 / 2 < s → s < 2 →
      MemContinuousWienerAlgebra (fun x : ℝ ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ))) ∧
    Tendsto (fun s : ℝ ↦ wienerNorm (fun x : ℝ ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)))
      (𝓝 1) (𝓝 0) := by
  obtain ⟨hcontA, δ, Δ, hδ, hδΔ, A₁, A₂, hA0, hA1, hA2⟩ := hA
  let N : ℕ := ⌈2 * Δ⌉₊ + 2
  have hN_ge : 2 * Δ + 1 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (2 * Δ)
    dsimp only [N]; push_cast; linarith
  have hvanish_small : ∀ {s x : ℝ}, 1 / 2 < s → s < 2 → |x| < δ / 2 →
      (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) = 0 := by
    intro s x hs1 hs2 hx
    have hs0 : 0 < s := by linarith
    have hx1 : |x| < δ := by linarith
    have hx2 : |s * x| < δ := by
      rw [abs_mul, abs_of_pos hs0]; nlinarith [abs_nonneg x]
    rw [hA0 x hx1, hA0 (s * x) hx2, sub_self, zero_mul]
  have hvanish_large : ∀ {s x : ℝ}, 1 / 2 < s → s < 2 → 2 * Δ < |x| →
      (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) = 0 := by
    intro s x hs1 hs2 hx
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      have h1 : Δ < x := by linarith
      have h2 : Δ < s * x := by nlinarith
      rw [hA2 x h1, hA2 (s * x) h2, sub_self, zero_mul]
    · rw [abs_of_neg hx0] at hx
      have h1 : x < -Δ := by linarith
      have h2 : s * x < -Δ := by nlinarith
      rw [hA1 x h1, hA1 (s * x) h2, sub_self, zero_mul]
  have hcont_term : ∀ {s : ℝ}, 1 / 2 < s → s < 2 →
      Continuous (fun x : ℝ ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) := by
    intro s hs1 hs2
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : |x| < δ / 2
    · have hev : (fun y : ℝ ↦ (A y - A (s * y)) * ((|y| ^ γ : ℝ) : ℂ)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
        exact hvanish_small hs1 hs2 hy
      exact continuousAt_const.congr hev.symm
    · have hx_ne : x ≠ 0 := by
        rintro rfl; simp only [abs_zero] at hx; linarith
      have hA_diff : ContinuousAt (fun y : ℝ ↦ A y - A (s * y)) x :=
        (hcontA.sub (hcontA.comp (continuous_const.mul continuous_id))).continuousAt
      have hrpow : ContinuousAt (fun y : ℝ ↦ ((|y| ^ γ : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp
          (continuous_abs.continuousAt.rpow continuousAt_const (Or.inl (abs_ne_zero.mpr hx_ne)))
      exact hA_diff.mul hrpow
  let Mγ : ℝ := max ((δ / 2) ^ γ) ((2 * Δ) ^ γ)
  have hMγ0 : 0 ≤ Mγ := le_trans (Real.rpow_nonneg (by positivity) γ) (le_max_left _ _)
  have hrpow_bound : ∀ x : ℝ, δ / 2 ≤ |x| → |x| ≤ 2 * Δ → |x| ^ γ ≤ Mγ := by
    intro x hlo hhi
    rcases le_total 0 γ with hγ | hγ
    · exact (Real.rpow_le_rpow (abs_nonneg x) hhi hγ).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hγ).trans (le_max_left _ _)
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ)), ‖A y‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy ↦ (hB y hy).trans (le_max_left _ _)⟩
  obtain ⟨B, hB0, hB⟩ := hB
  have hpointwise : ∀ {s x : ℝ} {η : ℝ}, 1 / 2 < s → s < 2 → 0 ≤ η →
      (|x| ≤ (N : ℝ) → ‖A x - A (s * x)‖ ≤ η) →
      ‖(A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)‖ ≤ η * Mγ := by
    intro s x η hs1 hs2 hη hAd
    by_cases h1 : |x| < δ / 2
    · rw [hvanish_small hs1 hs2 h1, norm_zero]; exact mul_nonneg hη hMγ0
    · by_cases h2 : 2 * Δ < |x|
      · rw [hvanish_large hs1 hs2 h2, norm_zero]; exact mul_nonneg hη hMγ0
      · push Not at h1 h2
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) γ)]
        exact mul_le_mul (hAd (h2.trans (by linarith))) (hrpow_bound x h1 h2)
          (Real.rpow_nonneg (abs_nonneg x) γ) hη
  have hmem : ∀ s : ℝ, 1 / 2 < s → s < 2 →
      MemContinuousWienerAlgebra (fun x : ℝ ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) := by
    intro s hs1 hs2
    refine (memContinuousWienerAlgebra_of_support_bound (hcont_term hs1 hs2) N
      (M := (2 * B) * Mγ) (mul_nonneg (by positivity) hMγ0)
      (fun x hx ↦ hvanish_large hs1 hs2 (by linarith))
      (fun x hxN ↦ hpointwise hs1 hs2 (by positivity) fun _ ↦ ?_)).1
    have hxI : x ∈ Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ)) :=
      abs_le.mp (hxN.trans (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    have hsxI : s * x ∈ Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ)) := by
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg x]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hB x hxI) (hB (s * x) hsxI)).trans_eq (by ring))
  refine ⟨hmem, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C₀ : ℝ := (2 * (N : ℝ) + 2) * (Mγ + 1)
  have hC₀ : 0 < C₀ := by positivity
  let η : ℝ := ε / (2 * C₀)
  have hη : 0 < η := by positivity
  have huc : UniformContinuousOn A (Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ))) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcontA.continuousOn
  obtain ⟨δu, hδu0, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let r : ℝ := min (1 / 2) (δu / ((N : ℝ) + 1))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hr0] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs_abs := abs_lt.mp hs
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hs1 : 1 / 2 < s := by linarith [hs_abs.1]
  have hs2 : s < 2 := by linarith [hs_abs.2]
  have hdist_s : |s - 1| * ((N : ℝ) + 1) < δu := by
    have h1 : |s - 1| < δu / ((N : ℝ) + 1) := hs.trans_le (min_le_right _ _)
    exact (lt_div_iff₀ (by positivity)).mp h1
  have hAd : ∀ x : ℝ, |x| ≤ (N : ℝ) → ‖A x - A (s * x)‖ ≤ η := by
    intro x hxN
    have hxI : x ∈ Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ)) :=
      abs_le.mp (hxN.trans (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    have hsxI : s * x ∈ Set.Icc (-(2 * (N : ℝ))) (2 * (N : ℝ)) := by
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg x]
    have hdist_x : dist x (s * x) < δu := by
      rw [Real.dist_eq, show x - s * x = -(s - 1) * x by ring, abs_mul, abs_neg]
      calc |s - 1| * |x| ≤ |s - 1| * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hxN (abs_nonneg _)
        _ ≤ |s - 1| * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δu := hdist_s
    have h_near := hδu x hxI (s * x) hsxI hdist_x
    rw [dist_eq_norm] at h_near
    exact h_near.le
  have hwnorm := (memContinuousWienerAlgebra_of_support_bound (hcont_term hs1 hs2) N
    (mul_nonneg hη.le hMγ0)
    (fun x hx ↦ hvanish_large hs1 hs2 (by linarith))
    (fun x _ ↦ hpointwise hs1 hs2 hη.le (hAd x))).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (wienerNorm_nonneg _)]
  calc wienerNorm (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ))
      ≤ (2 * (N : ℝ) + 2) * (η * Mγ) := hwnorm
    _ ≤ C₀ * η := by
        dsimp only [C₀]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = ε / 2 := by
        dsimp only [η]; field_simp [hC₀.ne']
    _ < ε := half_lt_self hε

/-! ### Convergence of the `W₀` Dilation Term (`main.tex:262-275`) -/

private lemma wienerBlock_dilate_le_ofReal {h : ℝ → ℂ} (hh : MemContinuousWienerAlgebra h)
    {s : ℝ} (hs1 : 1 / 2 < s) (n : ℤ) :
    wienerBlock (fun x ↦ h (s * x)) n ≤
      ENNReal.ofReal (∑ k ∈ Finset.Icc ⌊s * (n : ℝ)⌋ ⌊s * ((n : ℝ) + 1)⌋,
        (wienerBlock h k).toReal) := by
  let I : Finset ℤ := Finset.Icc ⌊s * (n : ℝ)⌋ ⌊s * ((n : ℝ) + 1)⌋
  rw [wienerBlock_def]
  refine essSup_le_of_ae_le _ ?_
  refine Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioo) fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq]; dsimp only
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  let k : ℤ := ⌊s * x⌋
  have hkI : k ∈ I := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (by nlinarith [hx.1]), Int.floor_mono (by nlinarith [hx.2])⟩
  have hkx : s * x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    ⟨Int.floor_le (s * x), (Int.lt_floor_add_one (s * x)).le⟩
  exact (hh.norm_le_wienerBlock_toReal hkx).trans
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hkI)

private lemma wienerBlock_dilate_le {h : ℝ → ℂ} (hh : MemContinuousWienerAlgebra h)
    {s : ℝ} (hs1 : 1 / 2 < s) (_hs2 : s < 2) (n : ℤ) :
    (wienerBlock (fun x ↦ h (s * x)) n).toReal ≤
      ∑ k ∈ Finset.Icc ⌊s * (n : ℝ)⌋ ⌊s * ((n : ℝ) + 1)⌋, (wienerBlock h k).toReal :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wienerBlock_dilate_le_ofReal hh hs1 n)).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))

private lemma memWienerAlgebra_dilate {h : ℝ → ℂ} (hh : MemContinuousWienerAlgebra h)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 2) :
    MemContinuousWienerAlgebra (fun x ↦ h (s * x)) := by
  let I : ℤ → Finset ℤ := fun n ↦ Finset.Icc ⌊s * (n : ℝ)⌋ ⌊s * ((n : ℝ) + 1)⌋
  let w : ℤ → ℝ := fun k ↦ (wienerBlock h k).toReal
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hwsum : Summable w := (memContinuousWienerAlgebra_iff.mp hh).1.summable_wienerBlock_toReal
  have hcard : ∀ (F : Finset ℤ) (k : ℤ), (F.filter fun n ↦ k ∈ I n).card ≤ 3 := fun F k ↦ by
    let lo : ℤ := ⌈((k : ℝ) - s) / s⌉
    let hi : ℤ := ⌊((k : ℝ) + 1) / s⌋
    have hs0 : 0 < s := by linarith
    have hsub : (F.filter fun n ↦ k ∈ I n) ⊆ Finset.Icc lo hi := fun n hn ↦ by
      simp only [Finset.mem_filter, I, Finset.mem_Icc] at hn
      have h1 : s * (n : ℝ) - 1 < (k : ℝ) :=
        (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hn.2.1)
      have h2 : (k : ℝ) ≤ s * ((n : ℝ) + 1) :=
        (by exact_mod_cast hn.2.2 : (k : ℝ) ≤ ⌊s * ((n : ℝ) + 1)⌋).trans (Int.floor_le _)
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by rw [div_le_iff₀ hs0]; nlinarith),
        Int.le_floor.mpr (by rw [le_div_iff₀ hs0]; nlinarith)⟩
    refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Icc]
    have hlt : hi + 1 - lo < 4 := by
      exact_mod_cast (show ((hi + 1 - lo : ℤ) : ℝ) < (4 : ℝ) by
        have hhi : (hi : ℝ) ≤ ((k : ℝ) + 1) / s := Int.floor_le _
        have hlo : ((k : ℝ) - s) / s ≤ (lo : ℝ) := Int.le_ceil _
        have hdiff : ((k : ℝ) + 1) / s - ((k : ℝ) - s) / s = s⁻¹ + 1 := by
          field_simp [hs0.ne']; ring
        have hsinv : s⁻¹ < 2 := by
          rw [inv_lt_comm₀ hs0 (by norm_num)]; linarith
        push_cast; linarith)
    omega
  have hfin : ∀ F : Finset ℤ,
      ∑ n ∈ F, (wienerBlock (fun x ↦ h (s * x)) n).toReal ≤ 3 * ∑' k : ℤ, w k := fun F ↦ by
    calc ∑ n ∈ F, (wienerBlock (fun x ↦ h (s * x)) n).toReal
        ≤ ∑ n ∈ F, ∑ k ∈ I n, w k := Finset.sum_le_sum fun n _ ↦ wienerBlock_dilate_le hh hs1 hs2 n
      _ = ∑ n ∈ F, ∑ k ∈ F.biUnion I, if k ∈ I n then w k else 0 :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem I hn)]
      _ = ∑ k ∈ F.biUnion I, ∑ n ∈ F, if k ∈ I n then w k else 0 := Finset.sum_comm
      _ = ∑ k ∈ F.biUnion I, ((F.filter fun n ↦ k ∈ I n).card : ℝ) * w k :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ F.biUnion I, 3 * w k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard F k) (hw0 k)
      _ = 3 * ∑ k ∈ F.biUnion I, w k := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * ∑' k : ℤ, w k := mul_le_mul_of_nonneg_left
          (hwsum.sum_le_tsum _ fun k _ ↦ hw0 k) (by norm_num)
  have hcont_hs : Continuous (fun x : ℝ ↦ h (s * x)) :=
    (memContinuousWienerAlgebra_iff.mp hh).2.comp (continuous_const.mul continuous_id)
  rw [memContinuousWienerAlgebra_iff, memWienerAlgebra_iff]
  refine ⟨⟨hcont_hs.measurable, ?_⟩, hcont_hs⟩
  have hblock_ne : ∀ n : ℤ, wienerBlock (fun x ↦ h (s * x)) n ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wienerBlock_dilate_le_ofReal hh hs1 n)
  have hsum_real : Summable (fun n : ℤ ↦ (wienerBlock (fun x ↦ h (s * x)) n).toReal) :=
    summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hfin
  have htsum_eq : ∑' n : ℤ, wienerBlock (fun x ↦ h (s * x)) n =
      ENNReal.ofReal (∑' n : ℤ, (wienerBlock (fun x ↦ h (s * x)) n).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_real]
    exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (hblock_ne n)).symm
  rw [wienerENorm_def, htsum_eq]
  exact ENNReal.ofReal_lt_top

/-- For `h ∈ W₀`, `‖h(x) - h(sx)‖_W → 0` as `s → 1` (`main.tex:265-275`). -/
theorem wienerZero_dilation_tendsto_zero {h : ℝ → ℂ} (hh : MemContinuousWienerAlgebra h) :
    Tendsto (fun s : ℝ ↦ wienerNorm (fun x : ℝ ↦ h x - h (s * x))) (𝓝 1) (𝓝 0) := by
  let w : ℤ → ℝ := fun k ↦ (wienerBlock h k).toReal
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hwsum : Summable w := (memContinuousWienerAlgebra_iff.mp hh).1.summable_wienerBlock_toReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hwsum.hasSum (ε / 16) (by positivity))
  let N : ℕ := S.sup Int.natAbs
  have htail_N : ∀ F : Finset ℤ, (∀ k ∈ F, (N : ℤ) < |k|) → ∑ k ∈ F, w k ≤ ε / 16 := by
    intro F hF
    have hdisj : Disjoint S F := Finset.disjoint_left.mpr fun k hkS hkF ↦ by
      have hle : (k.natAbs : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast Finset.le_sup (f := Int.natAbs) hkS
      have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
      linarith [hF k hkF]
    have hsub : S ⊆ S ∪ F := Finset.subset_union_left
    have hSF := hS (S ∪ F) hsub
    have hSF_nn : 0 ≤ ∑' b : ℤ, w b - (∑ x ∈ S, w x + ∑ x ∈ F, w x) := by
      rw [← Finset.sum_union hdisj]
      exact sub_nonneg.mpr (hwsum.sum_le_tsum (S ∪ F) fun _ _ ↦ hw0 _)
    rw [Real.dist_eq, Finset.sum_union hdisj, abs_sub_comm, abs_of_nonneg hSF_nn] at hSF
    have hS0 := hS S (Finset.Subset.refl S)
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hwsum.sum_le_tsum S fun _ _ ↦ hw0 _))] at hS0
    linarith [Finset.sum_nonneg (s := S) fun k _ ↦ hw0 k]
  let M_idx : ℤ := 4 * (N : ℤ) + 4
  let B_box : ℝ := 8 * (N : ℝ) + 12
  have hB_box0 : 0 < B_box := by positivity
  let K_cnt : ℝ := 8 * (N : ℝ) + 9
  have hK_cnt0 : 0 < K_cnt := by positivity
  let η : ℝ := ε / (2 * K_cnt)
  have hη : 0 < η := by positivity
  have huc : UniformContinuousOn h (Set.Icc (-B_box) B_box) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (memContinuousWienerAlgebra_iff.mp hh).2.continuousOn
  obtain ⟨δu, hδu0, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let r : ℝ := min (1 / 2) (δu / B_box)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hr0] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs_abs := abs_lt.mp hs
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hs1 : 1 / 2 < s := by linarith [hs_abs.1]
  have hs2 : s < 2 := by linarith [hs_abs.2]
  have hs0 : 0 < s := by linarith
  have hdist_s : |s - 1| * B_box < δu :=
    (lt_div_iff₀ hB_box0).mp (hs.trans_le (min_le_right _ _))
  have hhs_mem : MemContinuousWienerAlgebra (fun x ↦ h (s * x)) :=
    memWienerAlgebra_dilate hh hs1 hs2
  have hdiff_mem : MemContinuousWienerAlgebra (fun x ↦ h x - h (s * x)) := hh.sub hhs_mem
  have hfin_box : ∀ n ∈ Finset.Icc (-M_idx) M_idx,
      (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤ η := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hb : wienerBlock (fun x ↦ h x - h (s * x)) n ≤ ENNReal.ofReal η := by
      rw [wienerBlock_def]
      refine essSup_le_of_ae_le _ ?_
      refine Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioo) fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq]; dsimp only
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_abs : |x| ≤ B_box := by
        rw [abs_le]
        have hn1 : -B_box ≤ (n : ℝ) := by
          have : -(4 * (N : ℝ) + 4) ≤ (n : ℝ) := by exact_mod_cast hn.1
          dsimp only [B_box]; linarith
        have hn2 : (n : ℝ) + 1 ≤ B_box := by
          have : (n : ℝ) ≤ 4 * (N : ℝ) + 4 := by exact_mod_cast hn.2
          dsimp only [B_box]; linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxI : x ∈ Set.Icc (-B_box) B_box := abs_le.mp hx_abs
      have hsxI : s * x ∈ Set.Icc (-B_box) B_box := by
        refine abs_le.mp ?_
        rw [abs_mul, abs_of_pos hs0]
        have hx_small : |x| ≤ 4 * (N : ℝ) + 5 := by
          rw [abs_le]
          have hn1 : -(4 * (N : ℝ) + 4) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hn2 : (n : ℝ) ≤ 4 * (N : ℝ) + 4 := by exact_mod_cast hn.2
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        dsimp only [B_box]; nlinarith
      have hdist_x : dist x (s * x) < δu := by
        rw [Real.dist_eq, show x - s * x = -(s - 1) * x by ring, abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _)).trans_lt hdist_s
      have h_near := hδu x hxI (s * x) hsxI hdist_x
      rw [dist_eq_norm] at h_near
      exact h_near.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hη.le)
  let I : ℤ → Finset ℤ := fun n ↦ Finset.Icc ⌊s * (n : ℝ)⌋ ⌊s * ((n : ℝ) + 1)⌋
  have hI_far : ∀ {n k : ℤ}, M_idx < |n| → k ∈ I n → (N : ℤ) < |k| := by
    intro n k hn hk
    simp only [I, Finset.mem_Icc] at hk
    have h1 : s * (n : ℝ) - 1 < (k : ℝ) :=
      (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hk.1)
    have h2 : (k : ℝ) ≤ s * ((n : ℝ) + 1) :=
      (by exact_mod_cast hk.2 : (k : ℝ) ≤ ⌊s * ((n : ℝ) + 1)⌋).trans (Int.floor_le _)
    rcases le_or_gt 0 n with hn0 | hn0
    · rw [abs_of_nonneg hn0] at hn
      have hn' : 4 * (N : ℝ) + 5 ≤ (n : ℝ) := by
        have : 4 * (N : ℤ) + 5 ≤ n := by omega
        exact_mod_cast this
      have hk_gt : (N : ℝ) < (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hk_int : (N : ℤ) < k := by exact_mod_cast hk_gt
      exact hk_int.trans_le (le_abs_self k)
    · rw [abs_of_neg hn0] at hn
      have hn' : (n : ℝ) + 1 ≤ -(4 * (N : ℝ) + 4) := by
        have : n + 1 ≤ -(4 * (N : ℤ) + 4) := by omega
        exact_mod_cast this
      have hk_lt : (k : ℝ) < -(N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hk_int : k < -(N : ℤ) := by exact_mod_cast hk_lt
      have hk_neg : (N : ℤ) < -k := by omega
      exact hk_neg.trans_le (neg_le_abs k)
  have hcard : ∀ (F : Finset ℤ) (k : ℤ), (F.filter fun n ↦ k ∈ I n).card ≤ 3 := fun F k ↦ by
    let lo : ℤ := ⌈((k : ℝ) - s) / s⌉
    let hi : ℤ := ⌊((k : ℝ) + 1) / s⌋
    have hsub : (F.filter fun n ↦ k ∈ I n) ⊆ Finset.Icc lo hi := fun n hn ↦ by
      simp only [Finset.mem_filter, I, Finset.mem_Icc] at hn
      have h1 : s * (n : ℝ) - 1 < (k : ℝ) :=
        (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hn.2.1)
      have h2 : (k : ℝ) ≤ s * ((n : ℝ) + 1) :=
        (by exact_mod_cast hn.2.2 : (k : ℝ) ≤ ⌊s * ((n : ℝ) + 1)⌋).trans (Int.floor_le _)
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by rw [div_le_iff₀ hs0]; nlinarith),
        Int.le_floor.mpr (by rw [le_div_iff₀ hs0]; nlinarith)⟩
    refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Icc]
    have hlt : hi + 1 - lo < 4 := by
      exact_mod_cast (show ((hi + 1 - lo : ℤ) : ℝ) < (4 : ℝ) by
        have hhi : (hi : ℝ) ≤ ((k : ℝ) + 1) / s := Int.floor_le _
        have hlo : ((k : ℝ) - s) / s ≤ (lo : ℝ) := Int.le_ceil _
        have hdiff : ((k : ℝ) + 1) / s - ((k : ℝ) - s) / s = s⁻¹ + 1 := by
          field_simp [hs0.ne']; ring
        have hsinv : s⁻¹ < 2 := by
          rw [inv_lt_comm₀ hs0 (by norm_num)]; linarith
        push_cast; linarith)
    omega
  have hpart_bound : ∀ L : ℕ, M_idx ≤ (L : ℤ) →
      ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤ 3 * ε / 4 := by
    intro L hL
    let F_all : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
    let F_in : Finset ℤ := F_all.filter fun n ↦ |n| ≤ M_idx
    let F_out : Finset ℤ := F_all.filter fun n ↦ ¬(|n| ≤ M_idx)
    have hsplit : ∑ n ∈ F_all, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal =
        (∑ n ∈ F_in, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal) +
        (∑ n ∈ F_out, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal) :=
      (Finset.sum_filter_add_sum_filter_not F_all (fun n ↦ |n| ≤ M_idx) _).symm
    have hFin_sub : F_in ⊆ Finset.Icc (-M_idx) M_idx := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      exact Finset.mem_Icc.mpr (abs_le.mp hn.2)
    have hsum_in : ∑ n ∈ F_in, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤ ε / 2 := by
      calc ∑ n ∈ F_in, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal
          ≤ ∑ n ∈ Finset.Icc (-M_idx) M_idx,
              (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hFin_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
        _ ≤ ∑ _n ∈ Finset.Icc (-M_idx) M_idx, η := Finset.sum_le_sum hfin_box
        _ = ((Finset.Icc (-M_idx) M_idx).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = K_cnt * η := by
            congr 1; rw [Int.card_Icc]
            have heq : M_idx + 1 - -M_idx = ((8 * N + 9 : ℕ) : ℤ) := by
              dsimp only [M_idx]; omega
            rw [heq, Int.toNat_natCast]; dsimp only [K_cnt]; push_cast; ring
        _ = ε / 2 := by
            dsimp only [η]; field_simp [hK_cnt0.ne']
    have hterm_out : ∀ n ∈ F_out,
        (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤
          w n + ∑ k ∈ I n, w k := by
      intro n _
      have hsub_eq : (fun x ↦ h x - h (s * x)) = (fun x ↦ h x + (-1 : ℂ) * h (s * x)) := by
        funext x; ring
      have h1 : (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤
          w n + (wienerBlock (fun x ↦ h (s * x)) n).toReal := by
        rw [hsub_eq]
        have hle := wienerBlock_add_le h (fun x ↦ (-1 : ℂ) * h (s * x)) n
        rw [wienerBlock_const_mul] at hle
        simp only [nnNorm_neg, nnNorm_one, ENNReal.coe_one, one_mul] at hle
        have htop1 := (memContinuousWienerAlgebra_iff.mp hh).1.wienerBlock_ne_top n
        have htop2 := (memContinuousWienerAlgebra_iff.mp hhs_mem).1.wienerBlock_ne_top n
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) hle).trans_eq
          (ENNReal.toReal_add htop1 htop2)
      exact h1.trans (add_le_add le_rfl (wienerBlock_dilate_le hh hs1 hs2 n))
    have hF_out_far : ∀ n ∈ F_out, (N : ℤ) < |n| := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      have hgt : M_idx < |n| := lt_of_not_ge hn.2
      dsimp only [M_idx] at hgt; linarith [Nat.cast_nonneg (α := ℤ) N]
    have hsum_out1 : ∑ n ∈ F_out, w n ≤ ε / 16 := htail_N F_out hF_out_far
    have hsum_out2 : ∑ n ∈ F_out, ∑ k ∈ I n, w k ≤ 3 * (ε / 16) := by
      calc ∑ n ∈ F_out, ∑ k ∈ I n, w k
          = ∑ n ∈ F_out, ∑ k ∈ F_out.biUnion I, if k ∈ I n then w k else 0 :=
            Finset.sum_congr rfl fun n hn ↦ by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem I hn)]
        _ = ∑ k ∈ F_out.biUnion I, ∑ n ∈ F_out, if k ∈ I n then w k else 0 := Finset.sum_comm
        _ = ∑ k ∈ F_out.biUnion I, ((F_out.filter fun n ↦ k ∈ I n).card : ℝ) * w k :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ F_out.biUnion I, 3 * w k := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard F_out k) (hw0 k)
        _ = 3 * ∑ k ∈ F_out.biUnion I, w k := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * (ε / 16) := by
            refine mul_le_mul_of_nonneg_left (htail_N (F_out.biUnion I) fun k hk ↦ ?_) (by norm_num)
            obtain ⟨n, hn, hkI⟩ := Finset.mem_biUnion.mp hk
            rw [Finset.mem_filter] at hn
            exact hI_far (lt_of_not_ge hn.2) hkI
    have hsum_out : ∑ n ∈ F_out, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal ≤
        ε / 16 + 3 * (ε / 16) :=
      (Finset.sum_le_sum hterm_out).trans
        ((Finset.sum_add_distrib).le.trans (add_le_add hsum_out1 hsum_out2))
    linarith
  have hwnorm_le : wienerNorm (fun x ↦ h x - h (s * x)) ≤ 3 * ε / 4 := by
    rw [(memContinuousWienerAlgebra_iff.mp hdiff_mem).1.wienerNorm_eq_tsum]
    have ht : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal) atTop
        (nhds (∑' n : ℤ, (wienerBlock (fun x ↦ h x - h (s * x)) n).toReal)) := by
      refine (memContinuousWienerAlgebra_iff.mp hdiff_mem).1.summable_wienerBlock_toReal.hasSum.comp
        (Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup Int.natAbs, fun L hL n hn ↦ ?_⟩)
      have h1 : n.natAbs ≤ L := (Finset.le_sup (f := Int.natAbs) hn).trans hL
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (4 * N + 4)] with L hL
    exact hpart_bound L (by dsimp only [M_idx]; exact_mod_cast hL)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (wienerNorm_nonneg _)]
  linarith

/-- For `h ∈ W₀` and any `γ : ℝ`, `‖h(x) - s^{-γ} h(sx)‖_W → 0` as `s → 1` (`main.tex:262-264`). -/
theorem wienerZero_scaled_dilation_tendsto_zero {h : ℝ → ℂ} (hh : MemContinuousWienerAlgebra h)
    (γ : ℝ) :
    Tendsto (fun s : ℝ ↦ wienerNorm (fun x : ℝ ↦ h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)))
      (𝓝 1) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm h) (𝓝 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm h) 1 :=
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)))).norm.mul continuousAt_const)
    simpa using hcont.tendsto
  have h2 : Tendsto (fun s : ℝ ↦
      ‖((s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm (fun x : ℝ ↦ h x - h (s * x))) (𝓝 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ‖((s ^ (-γ) : ℝ) : ℂ)‖) 1 :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.rpow_const (Or.inl one_ne_zero))).norm
    simpa using hcont.tendsto.mul (wienerZero_dilation_tendsto_zero hh)
  refine squeeze_zero_norm' ?_ (by simpa using h1.add h2)
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with s ⟨hs1, hs2⟩
  rw [Real.norm_of_nonneg (wienerNorm_nonneg _)]
  have hsplit : (fun x : ℝ ↦ h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) =
      fun x : ℝ ↦ ((1 - s ^ (-γ) : ℝ) : ℂ) * h x +
        ((s ^ (-γ) : ℝ) : ℂ) * (h x - h (s * x)) := by
    funext x; push_cast; ring
  have hhs : MemContinuousWienerAlgebra (fun x ↦ h (s * x)) := memWienerAlgebra_dilate hh hs1 hs2
  rw [hsplit]
  calc wienerNorm (fun x ↦ ((1 - s ^ (-γ) : ℝ) : ℂ) * h x +
          ((s ^ (-γ) : ℝ) : ℂ) * (h x - h (s * x)))
      ≤ wienerNorm (fun x ↦ ((1 - s ^ (-γ) : ℝ) : ℂ) * h x) +
          wienerNorm (fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * (h x - h (s * x))) :=
        ((memContinuousWienerAlgebra_iff.mp hh).1.const_mul _).wienerNorm_add_le
          ((memContinuousWienerAlgebra_iff.mp (hh.sub hhs)).1.const_mul _)
    _ = ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm h +
          ‖((s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm (fun x ↦ h x - h (s * x)) := by
        rw [wienerNorm_const_mul, wienerNorm_const_mul]
    _ = ‖1 - ((s ^ (-γ) : ℝ) : ℂ)‖ * wienerNorm h +
          |s ^ (-γ)| * wienerNorm (fun x ↦ h x - h (s * x)) := by
        push_cast; simp only [Complex.norm_real, Real.norm_eq_abs]

/-- Combined dilation convergence (`main.tex:254-275`): for `A` in class `C`, `γ : ℝ`, `h ∈ W₀`,
and `g(x) = A(x) |x|^γ + h(x)`, the difference `g^s(x) = g(x) - s^{-γ} g(sx)` belongs to `W₀` for
`1/2 < s < 2`, satisfies `g^s(x) = (h(x) - s^{-γ} h(sx)) + (A(x) - A(sx)) |x|^γ`, and satisfies
`‖g^s‖_W → 0` as `s → 1`. -/
theorem singular_plus_wienerZero_diff_tendsto_zero {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) :
    let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
    let gDiff : ℝ → ℝ → ℂ := fun s x ↦ g x - ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    (∀ s : ℝ, 1 / 2 < s → s < 2 →
      gDiff s = fun x ↦ (h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) +
        (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) ∧
    (∀ s : ℝ, 1 / 2 < s → s < 2 → MemContinuousWienerAlgebra (gDiff s)) ∧
    Tendsto (fun s : ℝ ↦ wienerNorm (gDiff s)) (𝓝 1) (𝓝 0) := by
  intro g gDiff
  have hdecomp : ∀ s : ℝ, 1 / 2 < s → s < 2 →
      gDiff s = fun x ↦ (h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) +
        (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) := by
    intro s hs1 _
    have hs0 : 0 < s := by linarith
    funext x
    dsimp only [gDiff, g]
    have hpow : |s * x| ^ γ = s ^ γ * |x| ^ γ := by
      rw [abs_mul, abs_of_pos hs0, Real.mul_rpow hs0.le (abs_nonneg x)]
    have hcancel : s ^ (-γ) * s ^ γ = 1 := by
      rw [Real.rpow_neg hs0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hs0 γ).ne']
    have hc : ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ)) =
        A (s * x) * ((|x| ^ γ : ℝ) : ℂ) := by
      rw [hpow]
      push_cast
      calc ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * (((s ^ γ : ℝ) : ℂ) * ((|x| ^ γ : ℝ) : ℂ)))
          = (((s ^ (-γ) * s ^ γ : ℝ) : ℂ)) * (A (s * x) * ((|x| ^ γ : ℝ) : ℂ)) := by
              push_cast; ring
        _ = A (s * x) * ((|x| ^ γ : ℝ) : ℂ) := by rw [hcancel, Complex.ofReal_one, one_mul]
    calc A x * ((|x| ^ γ : ℝ) : ℂ) + h x -
          ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ) + h (s * x))
        = (h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) +
            (A x * ((|x| ^ γ : ℝ) : ℂ) -
              ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ))) := by ring
      _ = (h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) +
            (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) := by rw [hc]; ring
  obtain ⟨hAmem, hAtend⟩ := classC_dilation_tendsto_zero hA γ
  have hmem : ∀ s : ℝ, 1 / 2 < s → s < 2 → MemContinuousWienerAlgebra (gDiff s) := by
    intro s hs1 hs2
    rw [hdecomp s hs1 hs2]
    exact (hh.sub ((memWienerAlgebra_dilate hh hs1 hs2).const_mul _)).add (hAmem s hs1 hs2)
  refine ⟨hdecomp, hmem, ?_⟩
  refine squeeze_zero_norm' ?_
    (by simpa using (wienerZero_scaled_dilation_tendsto_zero hh γ).add hAtend)
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with s ⟨hs1, hs2⟩
  rw [Real.norm_of_nonneg (wienerNorm_nonneg _), hdecomp s hs1 hs2]
  exact (memContinuousWienerAlgebra_iff.mp
    (hh.sub ((memWienerAlgebra_dilate hh hs1 hs2).const_mul _))).1.wienerNorm_add_le
    (memContinuousWienerAlgebra_iff.mp (hAmem s hs1 hs2)).1

end Papers.arxiv_2404_00585
