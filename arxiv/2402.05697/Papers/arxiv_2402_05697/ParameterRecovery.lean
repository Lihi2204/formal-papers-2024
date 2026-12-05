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

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Expanding `G_δ` Circles and Parameter Recovery (Eqs. (2.12)–(2.13))

This module completes the Section 2 spectral-asymptotics and parameter-recovery pipeline for
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`):

1. **Expanding off-spectrum circles in `G_δ` (Eq. (2.7) circles)**: constructs explicit strictly
   increasing radius sequences `r n → +∞` (`R n = (r n)^2 → +∞`) such that the entire circle
   `{ρ : ℂ | ‖ρ‖ = r n}` lies inside `offSpectrumGDelta L δ` (for a single regular operator `L`
   and jointly for any two regular operators `L₁, L₂`).
2. **Parameter recovery (Eqs. (2.12)–(2.13))**: proves the limit formulas
   * `recover_b_from_rhoBranch1`: `l₁ = b = -lim_{k → ∞} (k π / (a₁ ρ_{k1}))`,
   * `recover_a2_from_rhoBranch2`: `a₂ = lim_{k → ∞} (k π / (l₂ ρ_{k2}))` with `l₂ = T - b`,
   * `recover_omegaRatioA_from_rhoBranch2`: `A = ω₊ / ω₋ = lim_{k → ∞} exp(2 i ρ_{k2} a₂ l₂)`,
   * `recover_d1_from_omegaRatioA`: `d₁ = sqrtUpperHalf ((a₁ (A + 1)) / (a₂ (A - 1)))`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 215–218, 235 (Eq. (2.7)):
  expanding circles `C(0, R_N)` in `G_δ`.
* `main.tex` (`arXiv:2402.05697v1`), lines 273–280
  (Eqs. (2.12)–(2.13)): asymptotic recovery of `l₁ = b`, `l₂ = T - l₁`, `a₂`, `A = ω₊/ω₋`,
  and `d₁`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Expanding `G_δ` Circle Sequences via Pigeonhole Principle -/

/-- Pigeonhole interval-avoidance lemma: for any finite set `S : Finset ℝ`, every unit interval
`[N, N + 1]` contains a point `r` at distance at least `1 / (2 * (S.card + 1))` from every
element of `S`. -/
private lemma exists_mem_Icc_dist_ge_of_finset (S : Finset ℝ) (N : ℝ) :
    ∃ r ∈ Icc N (N + 1), ∀ s ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |r - s| := by
  let M : ℕ := S.card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := 1 / (2 * (M : ℝ))
  let mid : Fin M → ℝ := fun i ↦ N + ((i : ℝ) + 1 / 2) / (M : ℝ)
  have hmid_mem : ∀ i : Fin M, mid i ∈ Icc N (N + 1) := by
    intro i
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi_lt : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
    have hdiv_nonneg : 0 ≤ ((i : ℝ) + 1 / 2) / (M : ℝ) := by positivity
    have hdiv_le : ((i : ℝ) + 1 / 2) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; linarith
    exact ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  have hmid_sep : ∀ i j : Fin M, i ≠ j → 2 * δ ≤ |mid i - mid j| := by
    intro i j hij
    have hdiff : mid i - mid j = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) / (M : ℝ) := by
      dsimp only [mid]
      push_cast
      field_simp [hM_pos.ne']
      ring
    have hne_int : (i : ℤ) - (j : ℤ) ≠ 0 := by
      intro h0
      exact hij (Fin.ext (by omega))
    have habs_int : (1 : ℝ) ≤ |(((i : ℤ) - (j : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne_int
    rw [hdiff, abs_div, abs_of_pos hM_pos]
    dsimp only [δ]
    calc
      2 * (1 / (2 * (M : ℝ))) = 1 / (M : ℝ) := by ring
      _ ≤ |(((i : ℤ) - (j : ℤ) : ℤ) : ℝ)| / (M : ℝ) :=
        div_le_div_of_nonneg_right habs_int hM_pos.le
  have h_not_all : ¬ ∀ i : Fin M, ∃ s ∈ S, |mid i - s| < δ := by
    intro hall
    choose f hf_mem hf_lt using hall
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hsep := hmid_sep i j hne
      have h1 := hf_lt i
      have h2 := hf_lt j
      rw [hij] at h1
      have htri : |mid i - mid j| ≤ |mid i - f j| + |mid j - f j| := by
        have hid : mid i - mid j = (mid i - f j) - (mid j - f j) := by ring
        rw [hid]
        exact abs_sub _ _
      linarith
    have hcard_le : Fintype.card (Fin M) ≤ S.card :=
      Finset.card_le_card_of_injOn f (fun i _ ↦ hf_mem i) (fun i _ j _ h ↦ hf_inj h)
    rw [Fintype.card_fin] at hcard_le
    omega
  push Not at h_not_all
  obtain ⟨i, hi⟩ := h_not_all
  refine ⟨mid i, hmid_mem i, fun s hs ↦ ?_⟩
  simpa only [δ, M, Nat.cast_add, Nat.cast_one] using hi s hs

/-- Bounding the count of natural numbers `k` whose norm `‖c k‖` falls in `[N - 1, N + 2]`. -/
private lemma exists_finset_norm_mem_Icc_card_le (c : ℕ → ℂ) {s : ℝ} (hs : 0 < s)
    {C_shift : ℝ} (hC_shift : 0 ≤ C_shift)
    (hc_lower : ∀ k : ℕ, s * (k : ℝ) - C_shift ≤ ‖c k‖)
    (hc_upper : ∀ k : ℕ, ‖c k‖ ≤ s * (k : ℝ) + C_shift) :
    ∃ K_max : ℕ, ∀ N : ℝ, ∃ F_N : Finset ℕ, F_N.card ≤ K_max ∧
      ∀ k : ℕ, ‖c k‖ ∈ Icc (N - 1) (N + 2) → k ∈ F_N := by
  set K_max : ℕ := Nat.ceil ((3 + 2 * C_shift) / s) + 3
  refine ⟨K_max, fun N ↦ ?_⟩
  rcases lt_or_ge (N + 2 + C_shift) 0 with hneg | hnonneg
  · refine ⟨∅, by simp, fun k hk ↦ ?_⟩
    exfalso
    have hk_le : ‖c k‖ ≤ N + 2 := hk.2
    have h1 : s * (k : ℝ) ≤ N + 2 + C_shift := by linarith [hc_lower k]
    have h2 : (0 : ℝ) ≤ s * (k : ℝ) := by positivity
    linarith
  · set k_hi : ℕ := Nat.ceil ((N + 2 + C_shift) / s) + 1
    set k_lo : ℕ := Nat.floor (max ((N - 1 - C_shift) / s) 0)
    refine ⟨Finset.Icc k_lo k_hi, ?_, fun k hk ↦ ?_⟩
    · rw [Nat.card_Icc]
      by_cases hlo : N - 1 - C_shift ≤ 0
      · have hk_lo0 : k_lo = 0 :=
          Nat.floor_eq_zero.mpr (lt_of_le_of_lt (max_le (div_nonpos_of_nonpos_of_nonneg hlo hs.le)
            le_rfl) zero_lt_one)
        have h1 : N + 2 + C_shift ≤ 3 + 2 * C_shift := by linarith
        have h2 : (N + 2 + C_shift) / s ≤ (3 + 2 * C_shift) / s :=
          div_le_div_of_nonneg_right h1 hs.le
        have h3 : Nat.ceil ((N + 2 + C_shift) / s) ≤ Nat.ceil ((3 + 2 * C_shift) / s) :=
          Nat.ceil_le.mpr (h2.trans (Nat.le_ceil _))
        omega
      · push Not at hlo
        have hceil_lt : (Nat.ceil ((N + 2 + C_shift) / s) : ℝ) <
            (N + 2 + C_shift) / s + 1 :=
          Nat.ceil_lt_add_one (div_nonneg hnonneg hs.le)
        have hfloor_gt : (N - 1 - C_shift) / s - 1 < (k_lo : ℝ) := by
          have h1 : max ((N - 1 - C_shift) / s) 0 - 1 < (k_lo : ℝ) :=
            Nat.sub_one_lt_floor _
          linarith [le_max_left ((N - 1 - C_shift) / s) 0]
        have hle : k_lo ≤ k_hi := by
          have hmax_le : max ((N - 1 - C_shift) / s) 0 ≤ (N + 2 + C_shift) / s :=
            max_le (div_le_div_of_nonneg_right (by linarith) hs.le)
              (div_nonneg hnonneg hs.le)
          have h1 : (k_lo : ℝ) ≤ (Nat.ceil ((N + 2 + C_shift) / s) : ℝ) :=
            (Nat.floor_le (le_max_right _ _)).trans (hmax_le.trans (Nat.le_ceil _))
          have h2 : k_lo ≤ Nat.ceil ((N + 2 + C_shift) / s) := Nat.cast_le.mp h1
          omega
        have hdiff_real : ((k_hi - k_lo : ℕ) : ℝ) < (3 + 2 * C_shift) / s + 3 := by
          rw [Nat.cast_sub hle]
          dsimp only [k_hi]
          push_cast
          have hdiv_eq : (N + 2 + C_shift) / s - (N - 1 - C_shift) / s =
              (3 + 2 * C_shift) / s := by ring
          linarith
        have hdiff_nat : k_hi - k_lo ≤ Nat.ceil ((3 + 2 * C_shift) / s) + 2 := by
          have h1 : (3 + 2 * C_shift) / s ≤ (Nat.ceil ((3 + 2 * C_shift) / s) : ℝ) :=
            Nat.le_ceil _
          have h2 : ((k_hi - k_lo : ℕ) : ℝ) <
              ((Nat.ceil ((3 + 2 * C_shift) / s) + 3 : ℕ) : ℝ) := by
            push_cast; linarith
          exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp h2)
        dsimp only [K_max]
        omega
    · rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have hmax_le : max ((N - 1 - C_shift) / s) 0 ≤ (k : ℝ) := by
          refine max_le ?_ (Nat.cast_nonneg k)
          rw [div_le_iff₀ hs]
          have h1 : ‖c k‖ ≤ s * (k : ℝ) + C_shift := hc_upper k
          have h2 : N - 1 ≤ ‖c k‖ := hk.1
          nlinarith
        have hcast_le : (k_lo : ℝ) ≤ (k : ℝ) :=
          (Nat.floor_le (le_max_right _ _)).trans hmax_le
        exact Nat.cast_le.mp hcast_le
      · have h1 : (k : ℝ) ≤ (N + 2 + C_shift) / s := by
          rw [le_div_iff₀ hs]
          have h2 : s * (k : ℝ) - C_shift ≤ ‖c k‖ := hc_lower k
          have h3 : ‖c k‖ ≤ N + 2 := hk.2
          nlinarith
        have h2 : k ≤ Nat.ceil ((N + 2 + C_shift) / s) :=
          Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
        omega

/-- Linear lower and upper bounds on `‖L.asympRhoBranch1 k‖` for all `k : ℕ`. -/
private lemma norm_asympRhoBranch1_linear_bounds (L : JumpSturmLiouville) :
    ∃ s₁ > (0 : ℝ), ∃ C₁ ≥ (0 : ℝ),
      (∀ k : ℕ, s₁ * (k : ℝ) - C₁ ≤ ‖L.asympRhoBranch1 k‖) ∧
      (∀ k : ℕ, ‖L.asympRhoBranch1 k‖ ≤ s₁ * (k : ℝ) + C₁) := by
  set s₁ : ℝ := Real.pi / (‖L.a₁‖ * L.l₁)
  have hs₁ : 0 < s₁ := by have := norm_pos_iff.mpr L.ha₁_ne; have := L.hl₁_pos; positivity
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  have hlead_norm : ∀ k : ℕ, ‖(k : ℂ) * Real.pi / (L.a₁ * L.l₁)‖ = s₁ * (k : ℝ) := by
    intro k
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg L.hl₁_pos.le]
    dsimp only [s₁]; ring
  refine ⟨s₁, hs₁, ‖C₁‖, norm_nonneg _, fun k ↦ ?_, fun k ↦ ?_⟩
  · have htri := norm_sub_norm_le (-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))) (-C₁)
    rw [sub_neg_eq_add, norm_neg, norm_neg, hlead_norm k] at htri
    rw [L.asympRhoBranch1_def]
    linarith
  · have htri := norm_add_le (-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))) C₁
    rw [norm_neg, hlead_norm k] at htri
    rw [L.asympRhoBranch1_def]
    exact htri

private lemma norm_asympRhoBranch2_linear_bounds (L : JumpSturmLiouville) :
    ∃ s₂ > (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      (∀ k : ℕ, s₂ * (k : ℝ) - C₂ ≤ ‖L.asympRhoBranch2 k‖) ∧
      (∀ k : ℕ, ‖L.asympRhoBranch2 k‖ ≤ s₂ * (k : ℝ) + C₂) := by
  set s₂ : ℝ := Real.pi / (‖L.a₂‖ * L.l₂)
  have hs₂ : 0 < s₂ := by have := norm_pos_iff.mpr L.ha₂_ne; have := L.hl₂_pos; positivity
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  have hlead_norm : ∀ k : ℕ, ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ = s₂ * (k : ℝ) := by
    intro k
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg L.hl₂_pos.le]
    dsimp only [s₂]; ring
  refine ⟨s₂, hs₂, ‖C₂‖, norm_nonneg _, fun k ↦ ?_, fun k ↦ ?_⟩
  · have htri := norm_sub_norm_le ((k : ℂ) * Real.pi / (L.a₂ * L.l₂)) (-C₂)
    rw [sub_neg_eq_add, norm_neg, hlead_norm k] at htri
    rw [L.asympRhoBranch2_def]
    linarith
  · have htri := norm_add_le ((k : ℂ) * Real.pi / (L.a₂ * L.l₂)) C₂
    rw [hlead_norm k] at htri
    rw [L.asympRhoBranch2_def]
    exact htri

/-- Joint expanding `offSpectrumGDelta` circle sequence for two regular operators `L₁, L₂`:
there exist `δ > 0` and a strictly increasing sequence `r : ℕ → ℝ` with `r n → +∞` (and
`1 ≤ r 0`) such that for every `n : ℕ` and every `ρ : ℂ` with `‖ρ‖ = r n`,
`ρ ∈ offSpectrumGDelta L₁ δ ∩ offSpectrumGDelta L₂ δ`. -/
theorem exists_joint_offSpectrum_circle_seq (L₁ L₂ : JumpSturmLiouville)
    [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (F₁ : HasBirkhoffSectorFSS L₁) (F₂ : HasBirkhoffSectorFSS L₂) :
    ∃ δ > (0 : ℝ), ∃ r : ℕ → ℝ, StrictMono r ∧ Tendsto r atTop atTop ∧ 1 ≤ r 0 ∧
      ∀ n : ℕ, ∀ ρ : ℂ, ‖ρ‖ = r n →
        ρ ∈ offSpectrumGDelta L₁ δ ∩ offSpectrumGDelta L₂ δ := by
  obtain ⟨R₀₁, hR₀₁, C₁, hC₁, hex₁⟩ := charDelta_large_zero_near_asymp L₁ F₁
  obtain ⟨R₀₂, hR₀₂, C₂, hC₂, hex₂⟩ := charDelta_large_zero_near_asymp L₂ F₂
  obtain ⟨s₁₁, hs₁₁, B₁₁, hB₁₁, hlo₁₁, hhi₁₁⟩ := norm_asympRhoBranch1_linear_bounds L₁
  obtain ⟨s₁₂, hs₁₂, B₁₂, hB₁₂, hlo₁₂, hhi₁₂⟩ := norm_asympRhoBranch2_linear_bounds L₁
  obtain ⟨s₂₁, hs₂₁, B₂₁, hB₂₁, hlo₂₁, hhi₂₁⟩ := norm_asympRhoBranch1_linear_bounds L₂
  obtain ⟨s₂₂, hs₂₂, B₂₂, hB₂₂, hlo₂₂, hhi₂₂⟩ := norm_asympRhoBranch2_linear_bounds L₂
  obtain ⟨K₁₁, hcard₁₁⟩ :=
    exists_finset_norm_mem_Icc_card_le L₁.asympRhoBranch1 hs₁₁ hB₁₁ hlo₁₁ hhi₁₁
  obtain ⟨K₁₂, hcard₁₂⟩ :=
    exists_finset_norm_mem_Icc_card_le L₁.asympRhoBranch2 hs₁₂ hB₁₂ hlo₁₂ hhi₁₂
  obtain ⟨K₂₁, hcard₂₁⟩ :=
    exists_finset_norm_mem_Icc_card_le L₂.asympRhoBranch1 hs₂₁ hB₂₁ hlo₂₁ hhi₂₁
  obtain ⟨K₂₂, hcard₂₂⟩ :=
    exists_finset_norm_mem_Icc_card_le L₂.asympRhoBranch2 hs₂₂ hB₂₂ hlo₂₂ hhi₂₂
  set K_tot : ℕ := K₁₁ + K₁₂ + K₂₁ + K₂₂
  set δ : ℝ := 1 / (4 * ((K_tot : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  set R_cut : ℝ := max (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ)) + 2
  let r : ℕ → ℝ := fun n ↦
    let N : ℝ := R_cut + 2 * (n : ℝ)
    let F₁₁ := (hcard₁₁ N).choose
    let F₁₂ := (hcard₁₂ N).choose
    let F₂₁ := (hcard₂₁ N).choose
    let F₂₂ := (hcard₂₂ N).choose
    let S : Finset ℝ :=
      (F₁₁.image fun k ↦ ‖L₁.asympRhoBranch1 k‖) ∪
      (F₁₂.image fun k ↦ ‖L₁.asympRhoBranch2 k‖) ∪
      (F₂₁.image fun k ↦ ‖L₂.asympRhoBranch1 k‖) ∪
      (F₂₂.image fun k ↦ ‖L₂.asympRhoBranch2 k‖)
    (exists_mem_Icc_dist_ge_of_finset S N).choose
  have hr_spec : ∀ n : ℕ,
      let N : ℝ := R_cut + 2 * (n : ℝ)
      r n ∈ Icc N (N + 1) ∧
      (∀ k, ‖L₁.asympRhoBranch1 k‖ ∈ Icc (N - 1) (N + 2) →
        2 * δ ≤ |r n - ‖L₁.asympRhoBranch1 k‖|) ∧
      (∀ k, ‖L₁.asympRhoBranch2 k‖ ∈ Icc (N - 1) (N + 2) →
        2 * δ ≤ |r n - ‖L₁.asympRhoBranch2 k‖|) ∧
      (∀ k, ‖L₂.asympRhoBranch1 k‖ ∈ Icc (N - 1) (N + 2) →
        2 * δ ≤ |r n - ‖L₂.asympRhoBranch1 k‖|) ∧
      (∀ k, ‖L₂.asympRhoBranch2 k‖ ∈ Icc (N - 1) (N + 2) →
        2 * δ ≤ |r n - ‖L₂.asympRhoBranch2 k‖|) := by
    intro n N
    set F₁₁ := (hcard₁₁ N).choose
    set F₁₂ := (hcard₁₂ N).choose
    set F₂₁ := (hcard₂₁ N).choose
    set F₂₂ := (hcard₂₂ N).choose
    set S : Finset ℝ :=
      (F₁₁.image fun k ↦ ‖L₁.asympRhoBranch1 k‖) ∪
      (F₁₂.image fun k ↦ ‖L₁.asympRhoBranch2 k‖) ∪
      (F₂₁.image fun k ↦ ‖L₂.asympRhoBranch1 k‖) ∪
      (F₂₂.image fun k ↦ ‖L₂.asympRhoBranch2 k‖)
    have hS_card : S.card ≤ K_tot := by
      have h1 := (hcard₁₁ N).choose_spec.1
      have h2 := (hcard₁₂ N).choose_spec.1
      have h3 := (hcard₂₁ N).choose_spec.1
      have h4 := (hcard₂₂ N).choose_spec.1
      have hu1 : ((F₁₁.image fun k ↦ ‖L₁.asympRhoBranch1 k‖) ∪
          (F₁₂.image fun k ↦ ‖L₁.asympRhoBranch2 k‖)).card ≤ K₁₁ + K₁₂ :=
        (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans h1)
          (Finset.card_image_le.trans h2))
      have hu2 : (((F₁₁.image fun k ↦ ‖L₁.asympRhoBranch1 k‖) ∪
          (F₁₂.image fun k ↦ ‖L₁.asympRhoBranch2 k‖)) ∪
          (F₂₁.image fun k ↦ ‖L₂.asympRhoBranch1 k‖)).card ≤ K₁₁ + K₁₂ + K₂₁ :=
        (Finset.card_union_le _ _).trans (add_le_add hu1 (Finset.card_image_le.trans h3))
      exact (Finset.card_union_le _ _).trans (add_le_add hu2 (Finset.card_image_le.trans h4))
    have hδ_le : 2 * δ ≤ 1 / (2 * ((S.card : ℝ) + 1)) := by
      have hSc : (S.card : ℝ) + 1 ≤ (K_tot : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hS_card
      calc
        2 * δ = 1 / (2 * ((K_tot : ℝ) + 1)) := by
          dsimp only [δ]
          have hk0 : (K_tot : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk0]
          ring
        _ ≤ 1 / (2 * ((S.card : ℝ) + 1)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    obtain ⟨hr_mem, hr_dist⟩ := (exists_mem_Icc_dist_ge_of_finset S N).choose_spec
    refine ⟨hr_mem, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hkF : k ∈ F₁₁ := (hcard₁₁ N).choose_spec.2 k hk
      have hkS : ‖L₁.asympRhoBranch1 k‖ ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hkF)))
      exact hδ_le.trans (hr_dist _ hkS)
    · intro k hk
      have hkF : k ∈ F₁₂ := (hcard₁₂ N).choose_spec.2 k hk
      have hkS : ‖L₁.asympRhoBranch2 k‖ ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hkF)))
      exact hδ_le.trans (hr_dist _ hkS)
    · intro k hk
      have hkF : k ∈ F₂₁ := (hcard₂₁ N).choose_spec.2 k hk
      have hkS : ‖L₂.asympRhoBranch1 k‖ ∈ S :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkF))
      exact hδ_le.trans (hr_dist _ hkS)
    · intro k hk
      have hkF : k ∈ F₂₂ := (hcard₂₂ N).choose_spec.2 k hk
      have hkS : ‖L₂.asympRhoBranch2 k‖ ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hkF)
      exact hδ_le.trans (hr_dist _ hkS)
  have hr_mono : StrictMono r := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h1 := (hr_spec n).1.2
    have h2 := (hr_spec (n + 1)).1.1
    push_cast at h2
    linarith
  have hr_tend : Tendsto r atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max M 0), fun n hn ↦ ?_⟩
    have h1 := (hr_spec n).1.1
    have h2 : M ≤ (n : ℝ) := (le_max_left M 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have h3 : (0 : ℝ) ≤ (n : ℝ) := (le_max_right M 0).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast hn))
    have hR1 : 1 ≤ R_cut := by
      have h0 : 1 ≤ max R₀₁ R₀₂ := le_trans hR₀₁ (le_max_left _ _)
      linarith [le_max_left (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
    linarith
  have hr_0 : 1 ≤ r 0 := by
    have h1 := (hr_spec 0).1.1
    have h0 : 1 ≤ max R₀₁ R₀₂ := le_trans hR₀₁ (le_max_left _ _)
    have hR1 : 1 ≤ R_cut := by linarith [le_max_left (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
    linarith
  have hsingle : ∀ (L : JumpSturmLiouville) (R₀ C : ℝ), 1 ≤ R₀ → 0 ≤ C →
      (∀ z : ℂ, R₀ ≤ ‖z‖ → L.charDelta (z ^ 2) = 0 →
        (∃ k : ℕ, ‖z - L.asympRhoBranch1 k‖ ≤ C / ‖z‖) ∨
        (∃ k : ℕ, ‖z - (-L.asympRhoBranch1 k)‖ ≤ C / ‖z‖) ∨
        (∃ k : ℕ, ‖z - L.asympRhoBranch2 k‖ ≤ C / ‖z‖) ∨
        (∃ k : ℕ, ‖z - (-L.asympRhoBranch2 k)‖ ≤ C / ‖z‖)) →
      ∀ n : ℕ,
        let N : ℝ := R_cut + 2 * (n : ℝ)
        R₀ + 1 ≤ N → C / δ + 1 ≤ N →
        (∀ k, ‖L.asympRhoBranch1 k‖ ∈ Icc (N - 1) (N + 2) →
          2 * δ ≤ |r n - ‖L.asympRhoBranch1 k‖|) →
        (∀ k, ‖L.asympRhoBranch2 k‖ ∈ Icc (N - 1) (N + 2) →
          2 * δ ≤ |r n - ‖L.asympRhoBranch2 k‖|) →
        ∀ ρ : ℂ, ‖ρ‖ = r n → ρ ∈ offSpectrumGDelta L δ := by
    intro L R₀ C hR₀ hC hex n N hN_R hN_C hsep1 hsep2 ρ hρ_norm
    rw [mem_offSpectrumGDelta]
    intro z hΔz
    have hrn_mem := (hr_spec n).1
    have hδ_le1 : δ ≤ 1 := by
      dsimp only [δ]
      rw [div_le_one (by positivity)]
      have hnonneg : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
      linarith
    rcases lt_or_ge ‖z‖ R₀ with hz_lt | hz_ge
    · have htri := norm_sub_norm_le ρ z
      rw [hρ_norm] at htri
      have h1 : N ≤ r n := hrn_mem.1
      linarith
    · have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (hR₀.trans hz_ge)
      have hbranch_dist : ∀ c : ℂ, ‖z - c‖ ≤ C / ‖z‖ →
          (‖c‖ ∈ Icc (N - 1) (N + 2) → 2 * δ ≤ |r n - ‖c‖|) →
          δ ≤ ‖ρ - z‖ := by
        intro c hzc hsep_c
        by_cases hz_far : ‖z‖ < N - 1 / 2
        · have htri := norm_sub_norm_le ρ z
          rw [hρ_norm] at htri
          have h1 : N ≤ r n := hrn_mem.1
          have h2 : δ ≤ 1 / 2 := by
            dsimp only [δ]
            have hnonneg : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]
            linarith
          linarith
        · push Not at hz_far
          have hC_le : C / ‖z‖ ≤ δ := by
            rcases eq_or_lt_of_le hC with rfl | _
            · simp [hδ_pos.le]
            · have hN_le : C / δ ≤ ‖z‖ := by linarith
              rw [div_le_iff₀ hz_pos]
              exact (div_le_iff₀ hδ_pos).mp hN_le |>.trans_eq (mul_comm _ _)
          have hzc_δ : ‖z - c‖ ≤ δ := hzc.trans hC_le
          have htri_ρ : |‖ρ‖ - ‖c‖| ≤ ‖ρ - c‖ := abs_norm_sub_norm_le ρ c
          have htri_c : ‖ρ - c‖ ≤ ‖ρ - z‖ + ‖z - c‖ := by
            have hid : ρ - c = (ρ - z) + (z - c) := by ring
            rw [hid]
            exact norm_add_le _ _
          rcases le_or_gt (N - 1) ‖c‖ with hc_lo | hc_lo
          · rcases le_or_gt ‖c‖ (N + 2) with hc_hi | hc_hi
            · have hsep := hsep_c ⟨hc_lo, hc_hi⟩
              rw [hρ_norm] at htri_ρ
              linarith
            · have htri_rz : ‖c‖ - ‖ρ‖ ≤ ‖ρ - c‖ := by
                rw [norm_sub_rev]
                exact norm_sub_norm_le c ρ
              rw [hρ_norm] at htri_rz
              have h1 : r n ≤ N + 1 := hrn_mem.2
              have h2 : δ ≤ 1 / 2 := by
                dsimp only [δ]
                have hnonneg : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
                rw [div_le_div_iff₀ (by positivity) zero_lt_two]
                linarith
              linarith
          · have htri_rz : ‖ρ‖ - ‖c‖ ≤ ‖ρ - c‖ := norm_sub_norm_le ρ c
            rw [hρ_norm] at htri_rz
            have h1 : N ≤ r n := hrn_mem.1
            have h2 : δ ≤ 1 / 2 := by
              dsimp only [δ]
              have hnonneg : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
              rw [div_le_div_iff₀ (by positivity) zero_lt_two]
              linarith
            linarith
      rcases hex z hz_ge hΔz with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · exact hbranch_dist (L.asympRhoBranch1 k) hk (hsep1 k)
      · exact hbranch_dist (-L.asympRhoBranch1 k) hk (fun hmem ↦ by
          rw [norm_neg] at hmem ⊢
          exact hsep1 k hmem)
      · exact hbranch_dist (L.asympRhoBranch2 k) hk (hsep2 k)
      · exact hbranch_dist (-L.asympRhoBranch2 k) hk (fun hmem ↦ by
          rw [norm_neg] at hmem ⊢
          exact hsep2 k hmem)
  refine ⟨δ, hδ_pos, r, hr_mono, hr_tend, hr_0, fun n ρ hρ_norm ↦ ⟨?_, ?_⟩⟩
  · have hN1 : R₀₁ + 1 ≤ R_cut + 2 * (n : ℝ) := by
      have h1 : R₀₁ ≤ max R₀₁ R₀₂ := le_max_left _ _
      have h2 : max R₀₁ R₀₂ + 2 ≤ R_cut := by
        dsimp only [R_cut]; linarith [le_max_left (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
      have hn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      linarith
    have hN2 : C₁ / δ + 1 ≤ R_cut + 2 * (n : ℝ) := by
      have h1 : C₁ / δ ≤ max (C₁ / δ) (C₂ / δ) := le_max_left _ _
      have h2 : max (C₁ / δ) (C₂ / δ) + 2 ≤ R_cut := by
        dsimp only [R_cut]; linarith [le_max_right (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
      have hn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      linarith
    exact hsingle L₁ R₀₁ C₁ hR₀₁ hC₁ hex₁ n hN1 hN2 (hr_spec n).2.1 (hr_spec n).2.2.1 ρ hρ_norm
  · have hN1 : R₀₂ + 1 ≤ R_cut + 2 * (n : ℝ) := by
      have h1 : R₀₂ ≤ max R₀₁ R₀₂ := le_max_right _ _
      have h2 : max R₀₁ R₀₂ + 2 ≤ R_cut := by
        dsimp only [R_cut]; linarith [le_max_left (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
      have hn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      linarith
    have hN2 : C₂ / δ + 1 ≤ R_cut + 2 * (n : ℝ) := by
      have h1 : C₂ / δ ≤ max (C₁ / δ) (C₂ / δ) := le_max_right _ _
      have h2 : max (C₁ / δ) (C₂ / δ) + 2 ≤ R_cut := by
        dsimp only [R_cut]; linarith [le_max_right (max R₀₁ R₀₂) (max (C₁ / δ) (C₂ / δ))]
      have hn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      linarith
    exact hsingle L₂ R₀₂ C₂ hR₀₂ hC₂ hex₂ n hN1 hN2 (hr_spec n).2.2.2.1 (hr_spec n).2.2.2.2
      ρ hρ_norm

/-- Single-operator expanding `offSpectrumGDelta` circle sequence. -/
theorem exists_offSpectrum_circle_seq (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ δ > (0 : ℝ), ∃ r : ℕ → ℝ, StrictMono r ∧ Tendsto r atTop atTop ∧ 1 ≤ r 0 ∧
      ∀ n : ℕ, ∀ ρ : ℂ, ‖ρ‖ = r n → ρ ∈ offSpectrumGDelta L δ := by
  obtain ⟨δ, hδ, r, hmono, htend, hr0, hmem⟩ := exists_joint_offSpectrum_circle_seq L L F F
  exact ⟨δ, hδ, r, hmono, htend, hr0, fun n ρ hρ ↦ (hmem n ρ hρ).1⟩

/-! ### Part 2: Eqs. (2.12)–(2.13) Parameter Recovery -/

/-- **Eq. (2.12a)**: `-(k π) / (a₁ ρ_{k1}) → b` as `k → ∞`. -/
theorem recover_b_from_rhoBranch1 (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    Tendsto (fun k : ℕ ↦ -((k : ℂ) * Real.pi) / (L.a₁ * L.rhoBranch1 k))
      atTop (𝓝 (L.b : ℂ)) := by
  obtain ⟨k₀, C, hC, hasymp⟩ := rhoBranch1_asymptotics L F
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  have hdiv_tend : Tendsto (fun k : ℕ ↦ (L.a₁ * L.rhoBranch1 k) / (k : ℂ))
      atTop (𝓝 (-Real.pi / (L.b : ℂ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := ‖L.a₁‖ * (‖C₁‖ + C)
    have hB : 0 ≤ B := by positivity
    set K : ℕ := max (max k₀ 1) (Nat.ceil (B / ε) + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨_, _, _, hdist, _⟩ := hasymp k hk₀
    have hlead : L.a₁ * L.asympRhoBranch1 k =
        -((k : ℂ) * Real.pi) / (L.b : ℂ) + L.a₁ * C₁ := by
      rw [L.asympRhoBranch1_def, ← L.l₁_def]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      field_simp [L.ha₁_ne, hl₁_ne]
      ring
    have hdiff : (L.a₁ * L.rhoBranch1 k) / (k : ℂ) - (-Real.pi / (L.b : ℂ)) =
        (L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k) + L.a₁ * C₁) / (k : ℂ) := by
      have hb_ne : (L.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hb_pos.ne'
      have h1 : L.a₁ * L.rhoBranch1 k =
          L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k) + L.a₁ * L.asympRhoBranch1 k := by ring
      rw [h1, hlead]
      field_simp [hk_ne, hb_ne]
      ring
    have hC_le : C / (k : ℝ) ≤ C := div_le_self hC (by exact_mod_cast hk1)
    have hnum_le : ‖L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k) + L.a₁ * C₁‖ ≤ B := by
      calc
        ‖L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k) + L.a₁ * C₁‖
            ≤ ‖L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k)‖ + ‖L.a₁ * C₁‖ := norm_add_le _ _
        _ = ‖L.a₁‖ * ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ + ‖L.a₁‖ * ‖C₁‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ ‖L.a₁‖ * (C / (k : ℝ)) + ‖L.a₁‖ * ‖C₁‖ := by gcongr
        _ ≤ ‖L.a₁‖ * C + ‖L.a₁‖ * ‖C₁‖ := by gcongr
        _ = B := by dsimp only [B]; ring
    have hk_eps : B / ε + 1 ≤ (k : ℝ) := by
      have hnat : Nat.ceil (B / ε) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (B / ε) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (B / ε)]
    rw [dist_eq_norm, hdiff, norm_div, Complex.norm_natCast]
    calc
      ‖L.a₁ * (L.rhoBranch1 k - L.asympRhoBranch1 k) + L.a₁ * C₁‖ / (k : ℝ)
          ≤ B / (k : ℝ) := div_le_div_of_nonneg_right hnum_le hk_pos.le
      _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have h1 : B ≤ ε * (B / ε) := by
          have h2 : B / ε ≤ B / ε := le_rfl
          exact (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm _ _)
        nlinarith
  have hlim_ne : (-Real.pi / (L.b : ℂ)) ≠ 0 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hb_ne : (L.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hb_pos.ne'
    exact div_ne_zero (neg_ne_zero.mpr hpi_ne) hb_ne
  have hinv_tend := hdiv_tend.inv₀ hlim_ne
  have hconst_tend := hinv_tend.const_mul (-Real.pi : ℂ)
  have hlim_eq : (-Real.pi : ℂ) * (-Real.pi / (L.b : ℂ))⁻¹ = (L.b : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hb_ne : (L.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hb_pos.ne'
    field_simp [hpi_ne, hb_ne]
  rw [hlim_eq] at hconst_tend
  refine hconst_tend.congr' (Eventually.of_forall fun k ↦ ?_)
  rw [inv_div]
  ring

/-- **Eq. (2.12b)**: `(k π) / (l₂ ρ_{k2}) → a₂` as `k → ∞` (with `l₂ = T - b`). -/
theorem recover_a2_from_rhoBranch2 (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    Tendsto (fun k : ℕ ↦ ((k : ℂ) * Real.pi) / ((L.l₂ : ℂ) * L.rhoBranch2 k))
      atTop (𝓝 L.a₂) := by
  obtain ⟨k₀, C, hC, hasymp⟩ := rhoBranch2_asymptotics L F
  have hl₂_nn : 0 ≤ L.l₂ := L.hl₂_pos.le
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  have hdiv_tend : Tendsto (fun k : ℕ ↦ ((L.l₂ : ℂ) * L.rhoBranch2 k) / (k : ℂ))
      atTop (𝓝 ((Real.pi : ℂ) / L.a₂)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := L.l₂ * (‖C₂‖ + C)
    have hB : 0 ≤ B := by positivity
    set K : ℕ := max (max k₀ 1) (Nat.ceil (B / ε) + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨_, _, _, hdist, _⟩ := hasymp k hk₀
    have hlead : (L.l₂ : ℂ) * L.asympRhoBranch2 k =
        ((k : ℂ) * Real.pi) / L.a₂ + (L.l₂ : ℂ) * C₂ := by
      rw [L.asympRhoBranch2_def]
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      field_simp [L.ha₂_ne, hl₂_ne]
      ring
    have hdiff : ((L.l₂ : ℂ) * L.rhoBranch2 k) / (k : ℂ) - ((Real.pi : ℂ) / L.a₂) =
        ((L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k) + (L.l₂ : ℂ) * C₂) / (k : ℂ) := by
      have h1 : (L.l₂ : ℂ) * L.rhoBranch2 k =
          (L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k) +
            (L.l₂ : ℂ) * L.asympRhoBranch2 k := by ring
      rw [h1, hlead]
      field_simp [hk_ne, L.ha₂_ne]
      ring
    have hC_le : C / (k : ℝ) ≤ C := div_le_self hC (by exact_mod_cast hk1)
    have hl₂_norm : ‖(L.l₂ : ℂ)‖ = L.l₂ := Complex.norm_real _ |>.trans
      (Real.norm_of_nonneg hl₂_nn)
    have hnum_le : ‖(L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k) + (L.l₂ : ℂ) * C₂‖ ≤ B := by
      calc
        ‖(L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k) + (L.l₂ : ℂ) * C₂‖
            ≤ ‖(L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k)‖ + ‖(L.l₂ : ℂ) * C₂‖ :=
          norm_add_le _ _
        _ = L.l₂ * ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ + L.l₂ * ‖C₂‖ := by
          rw [norm_mul, norm_mul, hl₂_norm]
        _ ≤ L.l₂ * (C / (k : ℝ)) + L.l₂ * ‖C₂‖ := by gcongr
        _ ≤ L.l₂ * C + L.l₂ * ‖C₂‖ := by gcongr
        _ = B := by dsimp only [B]; ring
    have hk_eps : B / ε + 1 ≤ (k : ℝ) := by
      have hnat : Nat.ceil (B / ε) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (B / ε) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (B / ε)]
    rw [dist_eq_norm, hdiff, norm_div, Complex.norm_natCast]
    calc
      ‖(L.l₂ : ℂ) * (L.rhoBranch2 k - L.asympRhoBranch2 k) + (L.l₂ : ℂ) * C₂‖ / (k : ℝ)
          ≤ B / (k : ℝ) := div_le_div_of_nonneg_right hnum_le hk_pos.le
      _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have h1 : B ≤ ε * (B / ε) := by
          have h2 : B / ε ≤ B / ε := le_rfl
          exact (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm _ _)
        nlinarith
  have hlim_ne : ((Real.pi : ℂ) / L.a₂) ≠ 0 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact div_ne_zero hpi_ne L.ha₂_ne
  have hinv_tend := hdiv_tend.inv₀ hlim_ne
  have hconst_tend := hinv_tend.const_mul (Real.pi : ℂ)
  have hlim_eq : (Real.pi : ℂ) * ((Real.pi : ℂ) / L.a₂)⁻¹ = L.a₂ := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi_ne, L.ha₂_ne]
  rw [hlim_eq] at hconst_tend
  refine hconst_tend.congr' (Eventually.of_forall fun k ↦ ?_)
  rw [inv_div]
  ring

/-- **Eq. (2.13a)**: `exp(2 i ρ_{k2} a₂ l₂) → A = ω₊ / ω₋` as `k → ∞`. -/
theorem recover_omegaRatioA_from_rhoBranch2 (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    Tendsto (fun k : ℕ ↦ Complex.exp (2 * Complex.I * L.rhoBranch2 k * L.a₂ * (L.l₂ : ℂ)))
      atTop (𝓝 (omegaRatioA L.a₁ L.a₂ L.d₁)) := by
  obtain ⟨k₀, C, _, hasymp⟩ := rhoBranch2_asymptotics L F
  have hl₂_nn : 0 ≤ L.l₂ := L.hl₂_pos.le
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  have hexp_asymp : ∀ k : ℕ,
      Complex.exp (2 * Complex.I * L.asympRhoBranch2 k * L.a₂ * (L.l₂ : ℂ)) =
        omegaRatioA L.a₁ L.a₂ L.d₁ := by
    intro k
    have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
    have harg : 2 * Complex.I * L.asympRhoBranch2 k * L.a₂ * (L.l₂ : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) +
          (2 * Complex.I * C₂ * L.a₂ * (L.l₂ : ℂ)) := by
      rw [L.asympRhoBranch2_def]
      dsimp only [C₂]
      field_simp [L.ha₂_ne, hl₂_ne]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, omegaRatioA_def]
    exact exp_two_I_mul_shiftConstC2 L.ha₂_ne L.hl₂_pos.ne' IsRegularJumpSL.omegaPlus_ne
      IsRegularJumpSL.omegaMinus_ne
  have hdiff_tend : Tendsto
      (fun k : ℕ ↦ 2 * Complex.I * (L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂ * (L.l₂ : ℂ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := 2 * ‖L.a₂‖ * L.l₂ * C
    have hB : 0 ≤ B := by positivity
    set K : ℕ := max (max k₀ 1) (Nat.ceil (B / ε) + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans ((le_max_left _ _).trans hk)
      exact_mod_cast Nat.pos_of_ne_zero (by omega)
    obtain ⟨_, _, _, hdist, _⟩ := hasymp k hk₀
    have hk_eps : B / ε + 1 ≤ (k : ℝ) := by
      have hnat : Nat.ceil (B / ε) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (B / ε) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (B / ε)]
    rw [dist_zero_right, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hl₂_nn]
    calc
      2 * ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ * ‖L.a₂‖ * L.l₂
          ≤ 2 * (C / (k : ℝ)) * ‖L.a₂‖ * L.l₂ := by gcongr
      _ = B / (k : ℝ) := by dsimp only [B]; ring
      _ < ε := by
        rw [div_lt_iff₀ hk_pos]
        have h1 : B ≤ ε * (B / ε) := by
          have h2 : B / ε ≤ B / ε := le_rfl
          exact (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm _ _)
        nlinarith
  have hexp_zero := (Complex.continuous_exp.tendsto 0).comp hdiff_tend
  rw [Complex.exp_zero] at hexp_zero
  have hprod := hexp_zero.const_mul (omegaRatioA L.a₁ L.a₂ L.d₁)
  rw [mul_one] at hprod
  refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
  change omegaRatioA L.a₁ L.a₂ L.d₁ *
      Complex.exp (2 * Complex.I * (L.rhoBranch2 k - L.asympRhoBranch2 k) * L.a₂ * (L.l₂ : ℂ)) =
    Complex.exp (2 * Complex.I * L.rhoBranch2 k * L.a₂ * (L.l₂ : ℂ))
  rw [← hexp_asymp k, ← Complex.exp_add]
  congr 1
  ring

/-- **Eq. (2.13b)**: exact algebraic recovery of `d₁` from the limit `A = ω₊ / ω₋`. -/
theorem recover_d1_from_omegaRatioA (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    let A := omegaRatioA L.a₁ L.a₂ L.d₁
    sqrtUpperHalf ((L.a₁ * (A + 1)) / (L.a₂ * (A - 1))) = L.d₁ :=
  sqrtUpperHalf_recovery_d1 L.ha₁_ne L.ha₂_ne L.hd₁_arg IsRegularJumpSL.omegaMinus_ne

end Papers.arxiv_2402_05697
