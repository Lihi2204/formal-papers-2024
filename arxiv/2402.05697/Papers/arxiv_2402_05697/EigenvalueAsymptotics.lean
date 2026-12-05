module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.EigenvalueBranches
public import Papers.arxiv_2402_05697.ZeroLocalization
public import Papers.arxiv_2402_05697.ParameterRecovery
public import Papers.arxiv_2402_05697.BranchIsolation

/-!
# Eigenvalue Asymptotics, `G_δ` Circles, and Parameter Recovery (Eqs. (2.6), (2.12)–(2.13))

This module completes the Section 2 spectral-asymptotics and parameter-recovery pipeline for
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`), re-exporting all Section 2
results and proving the Theorem 3.1 zero-set uniqueness bridge `eq_b_a2_d1_of_zeroSet_eq`:

* **Branch centers and canonical branches (`EigenvalueCenters.lean`)**: `asympRhoBranch1`,
  `asympRhoBranch2`, `rhoBranch1`, `rhoBranch2`, `lambdaBranch1`, `lambdaBranch2`.
* **Eq. (2.6) two-branch asymptotics and eventual simplicity (`EigenvalueBranches.lean`)**:
  `rhoBranch1_asymptotics`, `rhoBranch2_asymptotics`.
* **Complete large-zero exhaustion (`ZeroLocalization.lean`)**:
  `charDelta_large_zero_near_asymp`.
* **Expanding `G_δ` circles and Eqs. (2.12)–(2.13) recovery (`ParameterRecovery.lean`)**:
  `exists_offSpectrum_circle_seq`, `exists_joint_offSpectrum_circle_seq`,
  `recover_b_from_rhoBranch1`, `recover_a2_from_rhoBranch2`,
  `recover_omegaRatioA_from_rhoBranch2`, `recover_d1_from_omegaRatioA`.
* **Tail order and branch isolation (`BranchIsolation.lean`)**:
  `eventually_shift_eq_of_strictMono_range_eq`, `branch1_tail_properties`,
  `mem_branch1_of_bounded_im_large_neg_re`, `branch2_tail_properties_im`,
  `mem_branch2_of_large_im`.
* **Theorem 3.1 zero-set uniqueness bridge (`eq_b_a2_d1_of_zeroSet_eq`)**:
  if two regular operators `L₁, L₂` satisfy `L₁.T = L₂.T`, `L₁.a₁ = L₂.a₁`, and have identical
  characteristic zero sets `{z | L₁.charDelta z = 0} = {z | L₂.charDelta z = 0}`, then
  `L₁.b = L₂.b ∧ L₁.a₂ = L₂.a₂ ∧ L₁.d₁ = L₂.d₁`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 206–218, 235–241
  (Eqs. (2.6)–(2.7) and eventual simplicity).
* `main.tex` (`arXiv:2402.05697v1`), lines 273–280
  (Eqs. (2.12)–(2.13)) and lines 296–306 (Theorem 3.1).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Helper: `(n : ℂ) / ((n + s : ℕ) : ℂ) → 1` as `n → ∞`. -/
private lemma tendsto_natCast_div_add_natCast (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) / ((n + s : ℕ) : ℂ)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (s : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hreal
  have hreal_inv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (s : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1⁻¹) :=
    hreal.inv₀ one_ne_zero
  rw [inv_one] at hreal_inv
  have hc : Tendsto (fun n : ℕ ↦ ((((1 : ℝ) + (s : ℝ) / (n : ℝ))⁻¹ : ℝ) : ℂ))
      atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hreal_inv
  refine hc.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hns_pos : (0 : ℝ) < (n : ℝ) + (s : ℝ) := by positivity
  have hid : ((1 : ℝ) + (s : ℝ) / (n : ℝ))⁻¹ = (n : ℝ) / ((n : ℝ) + (s : ℝ)) := by
    field_simp [hn_pos.ne', hns_pos.ne']
  rw [hid]
  push_cast
  rfl

/-- **Theorem 3.1 Zero-Set Uniqueness Bridge**: if two regular operators `L₁, L₂` satisfy
`L₁.T = L₂.T`, `L₁.a₁ = L₂.a₁`, and have identical characteristic zero sets
`∀ z : ℂ, L₁.charDelta z = 0 ↔ L₂.charDelta z = 0`, then
`L₁.b = L₂.b ∧ L₁.a₂ = L₂.a₂ ∧ L₁.d₁ = L₂.d₁`. -/
theorem eq_b_a2_d1_of_zeroSet_eq (L₁ L₂ : JumpSturmLiouville)
    [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (F₁ : HasBirkhoffSectorFSS L₁) (F₂ : HasBirkhoffSectorFSS L₂)
    (hT : L₁.T = L₂.T) (ha₁ : L₁.a₁ = L₂.a₁)
    (hzero : ∀ z : ℂ, L₁.charDelta z = 0 ↔ L₂.charDelta z = 0) :
    L₁.b = L₂.b ∧ L₁.a₂ = L₂.a₂ ∧ L₁.d₁ = L₂.d₁ := by
  -- Step 1: Recover `L₁.b = L₂.b` by comparing Branch 1 zero chains along `x ↦ -(x * L₁.a₁).re`.
  have hb_eq : L₁.b = L₂.b := by
    obtain ⟨k₁, M₁, hM₁, him₁, hmono₁, htend₁, huniq₁⟩ :=
      branch1_tail_properties L₁ F₁ (rfl : L₁.a₁ = L₁.a₁)
    obtain ⟨k₂, M₂, hM₂, him₂, hmono₂, htend₂, huniq₂⟩ :=
      branch1_tail_properties L₂ F₂ ha₁.symm
    obtain ⟨R₁₂, hR₁₂⟩ := mem_branch1_of_bounded_im_large_neg_re L₂ F₂ ha₁.symm k₂ huniq₂ M₁ hM₁
    obtain ⟨R₂₁, hR₂₁⟩ := mem_branch1_of_bounded_im_large_neg_re L₁ F₁
      (rfl : L₁.a₁ = L₁.a₁) k₁ huniq₁ M₂ hM₂
    obtain ⟨k₀₁, _, _, hasymp₁⟩ := rhoBranch1_asymptotics L₁ F₁
    obtain ⟨k₀₂, _, _, hasymp₂⟩ := rhoBranch1_asymptotics L₂ F₂
    let f : ℕ → ℝ := fun n ↦ -(L₁.rhoBranch1 (n + k₁) * L₁.a₁).re
    let g : ℕ → ℝ := fun m ↦ -(L₂.rhoBranch1 (m + k₂) * L₁.a₁).re
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp htend₁ (max R₁₂ R₂₁)
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp htend₂ (max R₁₂ R₂₁)
    set M_th : ℝ := max (max (f (N₁ + k₀₁)) (g (N₂ + k₀₂))) (max R₁₂ R₂₁)
    have hfg : ∀ n : ℕ, M_th ≤ f n → ∃ m : ℕ, g m = f n := by
      intro n hn
      have hn_ge : N₁ + k₀₁ ≤ n := by
        by_contra hlt
        push Not at hlt
        have hlt_f : f n < f (N₁ + k₀₁) := hmono₁ hlt
        have h1 : f (N₁ + k₀₁) ≤ M_th := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hk_zero : L₁.charDelta ((L₁.rhoBranch1 (n + k₁)) ^ 2) = 0 :=
        (hasymp₁ (n + k₁) (by omega)).2.1
      have hk_zero₂ : L₂.charDelta ((L₁.rhoBranch1 (n + k₁)) ^ 2) = 0 :=
        (hzero _).mp hk_zero
      have hR_le : R₁₂ ≤ -(L₁.rhoBranch1 (n + k₁) * L₁.a₁).re :=
        ((le_max_left R₁₂ R₂₁).trans (le_max_right _ _)).trans hn
      obtain ⟨m, hm_ge, hm_eq⟩ :=
        hR₁₂ (L₁.rhoBranch1 (n + k₁)) hR_le (him₁ (n + k₁)) hk_zero₂
      refine ⟨m - k₂, ?_⟩
      dsimp only [g]
      rw [Nat.sub_add_cancel hm_ge, hm_eq]
    have hgf : ∀ m : ℕ, M_th ≤ g m → ∃ n : ℕ, f n = g m := by
      intro m hm
      have hm_ge : N₂ + k₀₂ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hlt_g : g m < g (N₂ + k₀₂) := hmono₂ hlt
        have h1 : g (N₂ + k₀₂) ≤ M_th := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      have hm_zero : L₂.charDelta ((L₂.rhoBranch1 (m + k₂)) ^ 2) = 0 :=
        (hasymp₂ (m + k₂) (by omega)).2.1
      have hm_zero₁ : L₁.charDelta ((L₂.rhoBranch1 (m + k₂)) ^ 2) = 0 :=
        (hzero _).mpr hm_zero
      have hR_le : R₂₁ ≤ -(L₂.rhoBranch1 (m + k₂) * L₁.a₁).re :=
        ((le_max_right R₁₂ R₂₁).trans (le_max_right _ _)).trans hm
      obtain ⟨n, hn_ge, hn_eq⟩ :=
        hR₂₁ (L₂.rhoBranch1 (m + k₂)) hR_le (him₂ (m + k₂)) hm_zero₁
      refine ⟨n - k₁, ?_⟩
      dsimp only [f]
      rw [Nat.sub_add_cancel hn_ge, hn_eq]
    obtain ⟨n₀, m₀, hshift⟩ :=
      eventually_shift_eq_of_strictMono_range_eq hmono₁ hmono₂ htend₁ htend₂ hfg hgf
    -- For large `n`, `L₁.rhoBranch1 (n + n₀ + k₁) = L₂.rhoBranch1 (n + m₀ + k₂)` by uniqueness.
    obtain ⟨N_eq, hN_eq⟩ := tendsto_atTop_atTop.mp htend₂ R₂₁
    have hrho_eq : ∀ᶠ n : ℕ in atTop,
        L₁.rhoBranch1 (n + n₀ + k₁) = L₂.rhoBranch1 (n + m₀ + k₂) := by
      refine eventually_atTop.mpr ⟨max N_eq k₀₂, fun n hn ↦ ?_⟩
      have hn1 : N_eq ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : k₀₂ ≤ n := le_trans (le_max_right _ _) hn
      have hR_le : R₂₁ ≤ -(L₂.rhoBranch1 (n + m₀ + k₂) * L₁.a₁).re := by
        have hmono_le : g n ≤ g (n + m₀) := hmono₂.monotone (Nat.le_add_right n m₀)
        have h1 : R₂₁ ≤ g n := hN_eq n hn1
        exact h1.trans hmono_le
      have him_le : |(L₂.rhoBranch1 (n + m₀ + k₂) * L₁.a₁).im| ≤ M₂ := him₂ (n + m₀ + k₂)
      have hz2 : L₁.charDelta ((L₂.rhoBranch1 (n + m₀ + k₂)) ^ 2) = 0 :=
        (hzero _).mpr (hasymp₂ (n + m₀ + k₂) (by omega)).2.1
      obtain ⟨m, hm_ge, hm_eq⟩ := hR₂₁ (L₂.rhoBranch1 (n + m₀ + k₂)) hR_le him_le hz2
      have hfm_eq : f (m - k₁) = f (n + n₀) := by
        dsimp only [f]
        rw [Nat.sub_add_cancel hm_ge, hm_eq]
        simpa [f, g, Nat.add_assoc] using (hshift n).symm
      have hm_idx : m - k₁ = n + n₀ := hmono₁.injective hfm_eq
      have hm_val : m = n + n₀ + k₁ := by omega
      rw [← hm_eq, hm_val]
    have hb₁ : Tendsto
        (fun n : ℕ ↦ -(((n + (n₀ + k₁) : ℕ) : ℂ) * Real.pi) /
          (L₁.a₁ * L₁.rhoBranch1 (n + n₀ + k₁)))
        atTop (𝓝 (L₁.b : ℂ)) := by
      have hcomp := (recover_b_from_rhoBranch1 L₁ F₁).comp (tendsto_add_atTop_nat (n₀ + k₁))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have hb₂ : Tendsto
        (fun n : ℕ ↦ -(((n + (m₀ + k₂) : ℕ) : ℂ) * Real.pi) /
          (L₂.a₁ * L₂.rhoBranch1 (n + m₀ + k₂)))
        atTop (𝓝 (L₂.b : ℂ)) := by
      have hcomp := (recover_b_from_rhoBranch1 L₂ F₂).comp (tendsto_add_atTop_nat (m₀ + k₂))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have hratio₁ : Tendsto
        (fun n : ℕ ↦ -((n : ℂ) * Real.pi) / (L₁.a₁ * L₁.rhoBranch1 (n + n₀ + k₁)))
        atTop (𝓝 (L₁.b : ℂ)) := by
      have hmul := (tendsto_natCast_div_add_natCast (n₀ + k₁)).mul hb₁
      rw [one_mul] at hmul
      refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hns_ne : ((n + (n₀ + k₁) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        field_simp [hns_ne]
    have hratio₂ : Tendsto
        (fun n : ℕ ↦ -((n : ℂ) * Real.pi) / (L₁.a₁ * L₁.rhoBranch1 (n + n₀ + k₁)))
        atTop (𝓝 (L₂.b : ℂ)) := by
      have hmul := (tendsto_natCast_div_add_natCast (m₀ + k₂)).mul hb₂
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hrho_eq] with n hn
      rw [← ha₁, ← hn]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hns_ne : ((n + (m₀ + k₂) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        field_simp [hns_ne]
    have hbc_eq : (L₁.b : ℂ) = (L₂.b : ℂ) := tendsto_nhds_unique hratio₁ hratio₂
    exact Complex.ofReal_injective hbc_eq
  -- Consequence: `L₁.l₂ = L₂.l₂`.
  have hl₂_eq : L₁.l₂ = L₂.l₂ := by
    rw [L₁.l₂_def, L₂.l₂_def, hT, hb_eq]
  -- Step 2: Project Branch 2 along `x ↦ (x * L₁.a₁).im` to equate shifted Branch 2 sequences.
  obtain ⟨k₁, hmono₁, htend₁, huniq₁⟩ :=
    branch2_tail_properties_im L₁ F₁ (rfl : L₁.a₁ = L₁.a₁)
  obtain ⟨k₂, hmono₂, htend₂, huniq₂⟩ :=
    branch2_tail_properties_im L₂ F₂ ha₁.symm
  obtain ⟨M₁₂, hM₁₂⟩ := mem_branch2_of_large_im L₂ F₂ ha₁.symm k₂ huniq₂
  obtain ⟨M₂₁, hM₂₁⟩ := mem_branch2_of_large_im L₁ F₁ (rfl : L₁.a₁ = L₁.a₁) k₁ huniq₁
  obtain ⟨k₀₁, _, _, hasymp₁⟩ := rhoBranch2_asymptotics L₁ F₁
  obtain ⟨k₀₂, _, _, hasymp₂⟩ := rhoBranch2_asymptotics L₂ F₂
  let f2 : ℕ → ℝ := fun n ↦ (L₁.rhoBranch2 (n + k₁) * L₁.a₁).im
  let g2 : ℕ → ℝ := fun m ↦ (L₂.rhoBranch2 (m + k₂) * L₁.a₁).im
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp htend₁ (max M₁₂ M₂₁)
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp htend₂ (max M₁₂ M₂₁)
  set M_th2 : ℝ := max (max (f2 (N₁ + k₀₁)) (g2 (N₂ + k₀₂))) (max M₁₂ M₂₁)
  have hfg2 : ∀ n : ℕ, M_th2 ≤ f2 n → ∃ m : ℕ, g2 m = f2 n := by
    intro n hn
    have hn_ge : N₁ + k₀₁ ≤ n := by
      by_contra hlt
      push Not at hlt
      have hlt_f : f2 n < f2 (N₁ + k₀₁) := hmono₁ hlt
      have h1 : f2 (N₁ + k₀₁) ≤ M_th2 := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have hk_zero : L₁.charDelta ((L₁.rhoBranch2 (n + k₁)) ^ 2) = 0 :=
      (hasymp₁ (n + k₁) (by omega)).2.1
    have hk_zero₂ : L₂.charDelta ((L₁.rhoBranch2 (n + k₁)) ^ 2) = 0 :=
      (hzero _).mp hk_zero
    have hM_le : M₁₂ ≤ (L₁.rhoBranch2 (n + k₁) * L₁.a₁).im :=
      ((le_max_left M₁₂ M₂₁).trans (le_max_right _ _)).trans hn
    obtain ⟨m, hm_ge, hm_eq⟩ := hM₁₂ (L₁.rhoBranch2 (n + k₁)) hM_le hk_zero₂
    refine ⟨m - k₂, ?_⟩
    dsimp only [g2]
    rw [Nat.sub_add_cancel hm_ge, hm_eq]
  have hgf2 : ∀ m : ℕ, M_th2 ≤ g2 m → ∃ n : ℕ, f2 n = g2 m := by
    intro m hm
    have hm_ge : N₂ + k₀₂ ≤ m := by
      by_contra hlt
      push Not at hlt
      have hlt_g : g2 m < g2 (N₂ + k₀₂) := hmono₂ hlt
      have h1 : g2 (N₂ + k₀₂) ≤ M_th2 := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hm_zero : L₂.charDelta ((L₂.rhoBranch2 (m + k₂)) ^ 2) = 0 :=
      (hasymp₂ (m + k₂) (by omega)).2.1
    have hm_zero₁ : L₁.charDelta ((L₂.rhoBranch2 (m + k₂)) ^ 2) = 0 :=
      (hzero _).mpr hm_zero
    have hM_le : M₂₁ ≤ (L₂.rhoBranch2 (m + k₂) * L₁.a₁).im :=
      ((le_max_right M₁₂ M₂₁).trans (le_max_right _ _)).trans hm
    obtain ⟨n, hn_ge, hn_eq⟩ := hM₂₁ (L₂.rhoBranch2 (m + k₂)) hM_le hm_zero₁
    refine ⟨n - k₁, ?_⟩
    dsimp only [f2]
    rw [Nat.sub_add_cancel hn_ge, hn_eq]
  obtain ⟨n₂, m₂, hshift2⟩ :=
    eventually_shift_eq_of_strictMono_range_eq hmono₁ hmono₂ htend₁ htend₂ hfg2 hgf2
  obtain ⟨N_eq2, hN_eq2⟩ := tendsto_atTop_atTop.mp htend₂ M₂₁
  have hrho2_eq : ∀ᶠ n : ℕ in atTop,
      L₁.rhoBranch2 (n + n₂ + k₁) = L₂.rhoBranch2 (n + m₂ + k₂) := by
    refine eventually_atTop.mpr ⟨max N_eq2 k₀₂, fun n hn ↦ ?_⟩
    have hn1 : N_eq2 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : k₀₂ ≤ n := le_trans (le_max_right _ _) hn
    have hM_le : M₂₁ ≤ (L₂.rhoBranch2 (n + m₂ + k₂) * L₁.a₁).im := by
      have hmono_le : g2 n ≤ g2 (n + m₂) := hmono₂.monotone (Nat.le_add_right n m₂)
      have h1 : M₂₁ ≤ g2 n := hN_eq2 n hn1
      exact h1.trans hmono_le
    have hz2 : L₁.charDelta ((L₂.rhoBranch2 (n + m₂ + k₂)) ^ 2) = 0 :=
      (hzero _).mpr (hasymp₂ (n + m₂ + k₂) (by omega)).2.1
    obtain ⟨m, hm_ge, hm_eq⟩ := hM₂₁ (L₂.rhoBranch2 (n + m₂ + k₂)) hM_le hz2
    have hfm_eq : f2 (m - k₁) = f2 (n + n₂) := by
      dsimp only [f2]
      rw [Nat.sub_add_cancel hm_ge, hm_eq]
      simpa [f2, g2, Nat.add_assoc] using (hshift2 n).symm
    have hm_idx : m - k₁ = n + n₂ := hmono₁.injective hfm_eq
    have hm_val : m = n + n₂ + k₁ := by omega
    rw [← hm_eq, hm_val]
  -- Recover `L₁.a₂ = L₂.a₂` via Eq. (2.12b).
  have ha₂_eq : L₁.a₂ = L₂.a₂ := by
    have ha2₁ : Tendsto
        (fun n : ℕ ↦ (((n + (n₂ + k₁) : ℕ) : ℂ) * Real.pi) /
          ((L₁.l₂ : ℂ) * L₁.rhoBranch2 (n + n₂ + k₁)))
        atTop (𝓝 L₁.a₂) := by
      have hcomp := (recover_a2_from_rhoBranch2 L₁ F₁).comp (tendsto_add_atTop_nat (n₂ + k₁))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have ha2₂ : Tendsto
        (fun n : ℕ ↦ (((n + (m₂ + k₂) : ℕ) : ℂ) * Real.pi) /
          ((L₂.l₂ : ℂ) * L₂.rhoBranch2 (n + m₂ + k₂)))
        atTop (𝓝 L₂.a₂) := by
      have hcomp := (recover_a2_from_rhoBranch2 L₂ F₂).comp (tendsto_add_atTop_nat (m₂ + k₂))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have hlim₁ : Tendsto
        (fun n : ℕ ↦ ((n : ℂ) * Real.pi) / ((L₁.l₂ : ℂ) * L₁.rhoBranch2 (n + n₂ + k₁)))
        atTop (𝓝 L₁.a₂) := by
      have hmul := (tendsto_natCast_div_add_natCast (n₂ + k₁)).mul ha2₁
      rw [one_mul] at hmul
      refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hns_ne : ((n + (n₂ + k₁) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        field_simp [hns_ne]
    have hlim₂ : Tendsto
        (fun n : ℕ ↦ ((n : ℂ) * Real.pi) / ((L₁.l₂ : ℂ) * L₁.rhoBranch2 (n + n₂ + k₁)))
        atTop (𝓝 L₂.a₂) := by
      have hmul := (tendsto_natCast_div_add_natCast (m₂ + k₂)).mul ha2₂
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hrho2_eq] with n hn
      rw [← hl₂_eq, ← hn]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hns_ne : ((n + (m₂ + k₂) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        field_simp [hns_ne]
    exact tendsto_nhds_unique hlim₁ hlim₂
  -- Step 3: Recover `L₁.d₁ = L₂.d₁` via Eq. (2.13a) and Eq. (2.13b).
  have hd₁_eq : L₁.d₁ = L₂.d₁ := by
    have hA₁ : Tendsto
        (fun n : ℕ ↦ Complex.exp
          (2 * Complex.I * L₁.rhoBranch2 (n + n₂ + k₁) * L₁.a₂ * (L₁.l₂ : ℂ)))
        atTop (𝓝 (omegaRatioA L₁.a₁ L₁.a₂ L₁.d₁)) := by
      have hcomp :=
        (recover_omegaRatioA_from_rhoBranch2 L₁ F₁).comp (tendsto_add_atTop_nat (n₂ + k₁))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have hA₂ : Tendsto
        (fun n : ℕ ↦ Complex.exp
          (2 * Complex.I * L₂.rhoBranch2 (n + m₂ + k₂) * L₂.a₂ * (L₂.l₂ : ℂ)))
        atTop (𝓝 (omegaRatioA L₂.a₁ L₂.a₂ L₂.d₁)) := by
      have hcomp :=
        (recover_omegaRatioA_from_rhoBranch2 L₂ F₂).comp (tendsto_add_atTop_nat (m₂ + k₂))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [Nat.add_assoc]
    have hA₁' : Tendsto
        (fun n : ℕ ↦ Complex.exp
          (2 * Complex.I * L₁.rhoBranch2 (n + n₂ + k₁) * L₁.a₂ * (L₁.l₂ : ℂ)))
        atTop (𝓝 (omegaRatioA L₂.a₁ L₂.a₂ L₂.d₁)) := by
      refine hA₂.congr' ?_
      filter_upwards [hrho2_eq] with n hn
      rw [← hn, ← ha₂_eq, ← hl₂_eq]
    have hA_eq : omegaRatioA L₁.a₁ L₁.a₂ L₁.d₁ = omegaRatioA L₂.a₁ L₂.a₂ L₂.d₁ :=
      tendsto_nhds_unique hA₁ hA₁'
    have hd1_1 := recover_d1_from_omegaRatioA L₁
    have hd1_2 := recover_d1_from_omegaRatioA L₂
    dsimp only at hd1_1 hd1_2
    rw [← ha₁, ← ha₂_eq] at hA_eq hd1_2
    rw [← hd1_1, ← hd1_2, hA_eq]
  exact ⟨hb_eq, ha₂_eq, hd₁_eq⟩

end Papers.arxiv_2402_05697
