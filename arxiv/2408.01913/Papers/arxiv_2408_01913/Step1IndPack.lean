module

public import Papers.arxiv_2408_01913.Step1Helpers
public import Papers.arxiv_2408_01913.Step23Patch

/-!
# Inductive Step-1 Constants and Smallness Bundle

Defines the scale-independent Diophantine separation constants (`bC1Ind`, `bY2Ind`, `bFar`),
Green's function prefactors (`cX0`, `cXα`, `cY1`, `cY2`, `cDecay`), and smallness bundle
`IndEpsPack` used across inductive Step 1 (`s → s + 1`, `s ≥ 1`) in `arXiv:2408.01913v2`
(`ShiWen-manuscript.tex`, Section 4.3 Step 1, lines 1621–2292).

## Main declarations

- `bC1Ind`, `bY2Ind`, `bFar`, `cX0`, `cXα`, `cY1`, `cY2`, `cDecay`: inductive Step-1 constants.
- `IndEpsPack` and `exists_ind_eps_pack`: uniform smallness threshold bundle for inductive Step 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1IndPackSection

variable {d : ℕ}

/-- Diophantine separation constant `γ^(9/10) / (2 * 3^τ)` at scale `3 N_{s+1}^3` in `(C1)_s`. -/
@[expose] def bC1Ind (γ τ : ℝ) : ℝ := γ ^ ((9 : ℝ) / 10) / (2 * (3 : ℝ) ^ τ)

theorem bC1Ind_def (γ τ : ℝ) : bC1Ind γ τ = γ ^ ((9 : ℝ) / 10) / (2 * (3 : ℝ) ^ τ) := rfl

/-- Diophantine separation constant `γ^(5/6) / (2 * 3^τ)` at scale `3 N_{s+1}^5` in `(C2)_s`. -/
@[expose] def bY2Ind (γ τ : ℝ) : ℝ := γ ^ ((5 : ℝ) / 6) / (2 * (3 : ℝ) ^ τ)

theorem bY2Ind_def (γ τ : ℝ) : bY2Ind γ τ = γ ^ ((5 : ℝ) / 6) / (2 * (3 : ℝ) ^ τ) := rfl

/-- Diophantine separation constant `γ^(9/10)/(2*100^τ)` at scale `100 N_{s+1}^3` in `(C2)_s`. -/
@[expose] def bFar (γ τ : ℝ) : ℝ := γ ^ ((9 : ℝ) / 10) / (2 * (100 : ℝ) ^ τ)

theorem bFar_def (γ τ : ℝ) : bFar γ τ = γ ^ ((9 : ℝ) / 10) / (2 * (100 : ℝ) ^ τ) := rfl

/-- Base `(s - 1)`-good `0`-Sobolev constant `max 1 (zeroGoodConst 0 * κ₁⁻¹)`. -/
@[expose] def cX0 (κ₁ : ℝ) : ℝ := max 1 (zeroGoodConst 0 * κ₁⁻¹)

theorem cX0_def (κ₁ : ℝ) : cX0 κ₁ = max 1 (zeroGoodConst 0 * κ₁⁻¹) := rfl

/-- Base `(s - 1)`-good `α₁`-Sobolev constant `max 1 (zeroGoodConst α₁ * κ₁⁻¹) * 201 ^ α₁`. -/
@[expose] def cXα (κ₁ α₁ : ℝ) : ℝ := max 1 (zeroGoodConst α₁ * κ₁⁻¹) * (201 : ℝ) ^ α₁

theorem cXα_def (κ₁ α₁ : ℝ) :
    cXα κ₁ α₁ = max 1 (zeroGoodConst α₁ * κ₁⁻¹) * (201 : ℝ) ^ α₁ := rfl

/-- Perturbed `s`-good `0`-Sobolev prefactor `2 * max 1 (bC1Ind γ τ)⁻¹` in `(C1)_s`. -/
@[expose] def cY1 (γ τ : ℝ) : ℝ := 2 * max 1 (bC1Ind γ τ)⁻¹

theorem cY1_def (γ τ : ℝ) : cY1 γ τ = 2 * max 1 (bC1Ind γ τ)⁻¹ := rfl

/-- Perturbed `s`-good `0`-Sobolev prefactor `2 * max 1 ((bY2Ind γ τ)⁻¹ ^ 2)` in `(C2)_s`. -/
@[expose] def cY2 (γ τ : ℝ) : ℝ := 2 * max 1 ((bY2Ind γ τ)⁻¹ ^ 2)

theorem cY2_def (γ τ : ℝ) : cY2 γ τ = 2 * max 1 ((bY2Ind γ τ)⁻¹ ^ 2) := rfl

/-- Combined resolvent-comparison prefactor matching `resolvent_decay_bound_five`. -/
@[expose] def cDecay (γ τ κ₁ α₁ : ℝ) : ℝ :=
  (600 : ℝ) ^ α₁ * (1 + max (cY1 γ τ) (cY2 γ τ)) *
    (3 + 4 * cX0 κ₁ * γ ^ (-(32 : ℝ) / 15) +
      (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ * γ ^ (-(14 : ℝ) / 3))

/-- Scale-independent small-`ε₀` parameter bundle for inductive Step 1 (`s → s + 1`, `s ≥ 1`). -/
@[expose] def IndEpsPack (τ γ ε₀ α₁ R κ₁ κ₂ W : ℝ) (v : ℂ → ℂ) : Prop :=
  deltaSeq γ ε₀ 0 < min γ (1 / 64) ∧
  (∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10) ∧
  (2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ) < deltaSeq γ ε₀ 0 ∧
    4 * deltaSeq γ ε₀ 0 < 2 * stripSupNorm R v) ∧
  2 * tameConst 2 α₁ * ((deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W) * κ₁⁻¹ *
    (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤ 1 / 2 ∧
  (∀ s : ℕ, 2 * (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) ≤ R / 2) ∧
  (∀ s : ℕ, 2 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) ≤ R / 2) ∧
  (∀ s : ℕ, (3 / 2) * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) ≤ 1 / 2) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ≤ (1 / 2) * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) + deltaSeq γ ε₀ s <
    4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) ∧
  (∀ s : ℕ, 3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) < (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) + deltaSeq γ ε₀ s ≤
    (1 / 2) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) ∧
  (∀ s : ℕ, 2 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) < (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2)) ∧
  (∀ s : ℕ, (1 / 2) * (γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ) <
      γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ - deltaSeq γ ε₀ s ∧
    bC1Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10) ≤
      (1 / 2) * (γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ)) ∧
  (∀ s : ℕ, (1 / 2) * (γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ) <
      γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ - 4 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ∧
    bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) ≤
      (1 / 2) * (γ / (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ)) ∧
  (∀ s : ℕ, (1 / 2) * (γ / (100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ) <
      γ / (100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ -
        (3 / 2) * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) ∧
    bFar γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10) ≤
      (1 / 2) * (γ / (100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ)) ∧
  (∀ s : ℕ, κ₂ * (1 / 2 + 2 * R) * (4 * (deltaSeq γ ε₀ (s + 1)) ^ ((5 : ℝ) / 8)) *
    (cX0 κ₁ * (deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15)) ≤ 1 / 2) ∧
  (∀ s : ℕ, κ₂ * (1 / 2 + 2 * R) * (2 * (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19)) *
    ((cY1 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)) ≤ 1 / 2) ∧
  (∀ s : ℕ, κ₂ * (1 / 2 + 2 * R) * (4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) *
    ((cY2 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15)) ≤ 1 / 2) ∧
  (∀ s : ℕ, cDecay γ τ κ₁ α₁ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-(3 * α₁)) *
    (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(19 : ℝ) / 18) <
    (deltaSeq γ ε₀ (s + 1)) ^ (5 : ℝ)) ∧
  (∀ s : ℕ, ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
    (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) < 1) ∧
  (∀ s : ℕ, (4 : ℝ) * (deltaSeq γ ε₀ s) ^ (4 : ℝ) /
    ((1 / 2) * (deltaSeq γ ε₀ s) ^ ((52 : ℝ) / 75)) ≤ (deltaSeq γ ε₀ s) ^ (3 : ℝ)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ s) ^ (4 : ℝ) /
    ((deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150) * min 1 (bFar γ τ ^ 2)) ≤ (deltaSeq γ ε₀ s) ^ (3 : ℝ)) ∧
  (∀ s : ℕ, 10 * (deltaSeq γ ε₀ s) ^ (3 : ℝ) < (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ s) ^ (3 : ℝ) ≤ (1 / 6) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) ∧
  (∀ s : ℕ, 16 * (deltaSeq γ ε₀ s) ^ (3 : ℝ) < ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) ^ 2) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 2) + (deltaSeq γ ε₀ s) ^ (3 : ℝ) <
    (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 2) + (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) +
    (deltaSeq γ ε₀ s) ^ ((3 : ℝ) / 2) < (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 75) ≤
    (1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) ∧
  (∀ s : ℕ, (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 75) ≤
    (1 / 8) * (min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150))) ∧
  ((∀ s : ℕ, 4 * (1 + cY1 γ τ * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)) ^ 2 *
      (1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75))) ≤
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15)) ∧
    (∀ s : ℕ, 4 * (1 + cY2 γ τ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15)) ^ 2 *
      (1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150))) ≤
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15))) ∧
  (∀ s : ℕ, 10 * (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 3) +
    (deltaSeq γ ε₀ s) ^ ((3 : ℝ) / 2) ≤ deltaSeq γ ε₀ s)

/-- Uniform smallness threshold `ε_bound > 0` for `IndEpsPack`, depending only on
`(d, τ, γ, α₀, α₁, R, κ₁, κ₂, stripSupNorm R v, W_norm)`. -/
theorem exists_ind_eps_pack (hd : 1 ≤ d) {τ γ α₀ α₁ R κ₁ κ₂ W_norm : ℝ}
    (hd_α₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ)
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε_bound →
      IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ (W_norm + 1) v := by
  have hτ : 0 < τ := ((by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d).trans hd_α₀).trans hα₀
  have hα₁_pos : 0 < α₁ := by linarith
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, hκ₂, _, _, _⟩
  have hv_pos := stripSupNorm_pos hv
  let W : ℝ := W_norm + 1; have hW_pos : 0 < W := by linarith
  have hb1_pos : 0 < bC1Ind γ τ := by dsimp only [bC1Ind]; positivity
  have hb2_pos : 0 < bY2Ind γ τ := by dsimp only [bY2Ind]; positivity
  have hbf_pos : 0 < bFar γ τ := by dsimp only [bFar]; positivity
  have hcX0_nn : 0 ≤ cX0 κ₁ := zero_le_one.trans (le_max_left _ _)
  have hcXα_nn : 0 ≤ cXα κ₁ α₁ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hcY1_pos : 0 < cY1 γ τ := by
    dsimp only [cY1]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hcY2_pos : 0 < cY2 γ τ := by
    dsimp only [cY2]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hmin_bf_pos : 0 < min 1 (bFar γ τ ^ 2) := lt_min one_pos (by positivity)
  have hcD_pos : 0 < cDecay γ τ κ₁ α₁ := by
    dsimp only [cDecay]
    have h1 : 0 < 1 + max (cY1 γ τ) (cY2 γ τ) :=
      add_pos_of_pos_of_nonneg one_pos (hcY1_pos.le.trans (le_max_left _ _))
    have h2 : 0 < 3 + 4 * cX0 κ₁ * γ ^ (-(32 : ℝ) / 15) +
        (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ * γ ^ (-(14 : ℝ) / 3) := by positivity
    exact mul_pos (mul_pos (by positivity) h1) h2
  have h1 := exists_eps_geom_bounds hτ hγ
  have h2 := combine_eps_bounds
    (exists_eps_d0_lt_d0 (A := 2 * W) (B := 1) (p := 30) (q := 1) hτ hγ (by positivity) one_pos
      (by norm_num))
    (exists_eps_d0_lt (A := 4) (B := 2 * stripSupNorm R v) (p := 1) hτ hγ (by norm_num)
      (by positivity) one_pos)
  have h3 := exists_eps_d0_lt (A := 2 * tameConst 2 α₁ * W * κ₁⁻¹) (B := 1 / 2) (p := 28) hτ hγ
    (mul_pos (mul_pos (mul_pos two_pos (tameConst_pos (by omega) α₁)) hW_pos) (inv_pos.mpr hκ₁))
    (by norm_num) (by norm_num)
  have h4 := exists_eps_delta_rpow_lt (A := 2) (B := R / 2) (p := 18 / 19) (q := 0) (r := 0) hτ hγ
    two_pos (by positivity) (by norm_num)
  have h5 := exists_eps_delta_rpow_lt (A := 2) (B := R / 2) (p := 5 / 8) (q := 0) (r := 0) hτ hγ
    two_pos (by positivity) (by norm_num)
  have h6 := exists_eps_delta_rpow_lt (A := 3 / 2) (B := 1 / 2) (p := 5 / 8) (q := 0) (r := 0)
    hτ hγ (by norm_num) (by norm_num) (by norm_num)
  have h7 := exists_eps_delta_rpow_lt (A := 1) (B := 1 / 2) (p := 2 / 3) (q := 5 / 8) (r := 0)
    hτ hγ one_pos (by norm_num) (by norm_num)
  have h8 := exists_eps_delta_rpow_lt (A := 2) (B := 4) (p := 18 / 19) (q := 5 / 8) (r := 0)
    hτ hγ two_pos (by norm_num) (by norm_num)
  have h9 := exists_eps_delta_rpow_lt (A := 3) (B := 1) (p := 2 / 3) (q := 5 / 8) (r := 0)
    hτ hγ (by norm_num) one_pos (by norm_num)
  have h10 := exists_eps_delta_rpow_lt (A := 2) (B := 1 / 2) (p := 18 / 19) (q := 2 / 3) (r := 0)
    hτ hγ two_pos (by norm_num) (by norm_num)
  have h11 := exists_eps_delta_rpow_lt (A := 2) (B := 1) (p := 5 / 8) (q := 1 / 2) (r := 0)
    hτ hγ two_pos one_pos (by norm_num)
  have h12 := diophantine_lower_bound_cube (K := 3) (A := 1) (r := 1) hτ hγ (by norm_num) one_pos
    (by norm_num)
  have h13 := diophantine_lower_bound_fifth (K := 3) (A := 4) (r := 2 / 3) hτ hγ (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := diophantine_lower_bound_cube (K := 100) (A := 3 / 2) (r := 5 / 8) hτ hγ
    (by norm_num) (by norm_num) (by norm_num)
  have h15_nn : 0 ≤ 4 * κ₂ * (1 / 2 + 2 * R) * cX0 κ₁ := by positivity
  have h15 := exists_eps_delta_rpow_lt
    (A := 4 * κ₂ * (1 / 2 + 2 * R) * cX0 κ₁ + 1) (B := 1 / 2) (p := -32 / 15) (q := 0) (r := -5 / 8)
    hτ hγ (by positivity) (by norm_num) (by norm_num)
  have h16 := exists_eps_delta_rpow_lt
    (A := 2 * κ₂ * (1 / 2 + 2 * R) * (cY1 γ τ / 2) + 1) (B := 1 / 2)
    (p := 9 / 190) (q := 0) (r := 0) hτ hγ (by positivity) (by norm_num) (by norm_num)
  have h17 := exists_eps_delta_rpow_lt
    (A := 4 * κ₂ * (1 / 2 + 2 * R) * (cY2 γ τ / 2) + 1) (B := 1 / 2)
    (p := 19 / 120) (q := 0) (r := 0) hτ hγ (by positivity) (by norm_num) (by norm_num)
  have h18 := resolvent_decay_bound_five (C := cDecay γ τ κ₁ α₁) hτ hα₁ hγ hcD_pos
  have h19 := superexp_delta_lt_one (C := 1) (M := stripSupNorm R v + 1) (η := 1 / 12) hγ one_pos
    (by linarith) (by norm_num)
  have h20 := exists_eps_delta_rpow_lt (A := 8) (B := 1) (p := 248 / 75) (q := 3) (r := 0)
    hτ hγ (by norm_num) one_pos (by norm_num)
  have h21 := exists_eps_delta_rpow_lt (A := (min 1 (bFar γ τ ^ 2))⁻¹) (B := 1)
    (p := 562 / 150) (q := 3) (r := 0) hτ hγ (by positivity) one_pos (by norm_num)
  have h22 := exists_eps_delta_rpow_lt (A := 10) (B := 1) (p := 3) (q := 18 / 19) (r := 0)
    hτ hγ (by norm_num) one_pos (by norm_num)
  have h23 := exists_eps_delta_rpow_lt (A := 1) (B := 1 / 6) (p := 3) (q := 2 / 3) (r := 0)
    hτ hγ one_pos (by norm_num) (by norm_num)
  have h24 := exists_eps_delta_rpow_lt (A := 16) (B := 1) (p := 3) (q := 5 / 4) (r := 0)
    hτ hγ (by norm_num) one_pos (by norm_num)
  have h25 := combine_eps_bounds
    (exists_eps_delta_succ_rpow_lt (A := 1) (B := 1 / 2) (p := 1 / 2) (q := 18 / 19) hτ hγ one_pos
      (by norm_num) (by norm_num))
    (exists_eps_delta_rpow_lt (A := 1) (B := 1 / 2) (p := 3) (q := 18 / 19) (r := 0) hτ hγ one_pos
      (by norm_num) (by norm_num))
  have h26 := combine_eps_bounds
    (exists_eps_delta_succ_rpow_lt (A := 1) (B := 1 / 3) (p := 1 / 2) (q := 5 / 8) hτ hγ one_pos
      (by norm_num) (by norm_num))
    (combine_eps_bounds
      (exists_eps_delta_rpow_lt (A := 1) (B := 1 / 3) (p := 2 / 3) (q := 5 / 8) (r := 0) hτ hγ
        one_pos (by norm_num) (by norm_num))
      (exists_eps_delta_rpow_lt (A := 1) (B := 1 / 3) (p := 3 / 2) (q := 5 / 8) (r := 0) hτ hγ
        one_pos (by norm_num) (by norm_num)))
  have h27 := exists_eps_delta_succ_rpow_lt (A := 1) (B := 1 / 8) (p := 2 / 75) (q := 2 / 75)
    hτ hγ one_pos (by norm_num) (by norm_num)
  have h28 := exists_eps_delta_succ_rpow_lt (A := 1) (B := (1 / 8) * min 1 (bFar γ τ ^ 2))
    (p := 2 / 75) (q := 38 / 150) hτ hγ one_pos (by positivity) (by norm_num)
  let C_gr1 := 4 * (1 + cY1 γ τ) ^ 2 * (1 + (8 : ℝ))
  let C_gr2 := 4 * (1 + cY2 γ τ) ^ 2 * (1 + 1 / ((1 / 8) * min 1 (bFar γ τ ^ 2)))
  have h29 := combine_eps_bounds
    (exists_eps_delta_rpow_lt (A := C_gr1) (B := 1) (p := -(1719 : ℝ) / 900)
      (q := 0) (r := -1 / 15) hτ hγ (by positivity) one_pos (by norm_num))
    (exists_eps_delta_rpow_lt (A := C_gr2) (B := 1) (p := -(127 : ℝ) / 100)
      (q := 0) (r := -1 / 15) hτ hγ (by positivity) one_pos (by norm_num))
  have h30 := combine_eps_bounds
    (exists_eps_delta_succ_rpow_lt (A := 10) (B := 1 / 2) (p := 2 / 3) (q := 1) hτ hγ (by norm_num)
      (by norm_num) (by norm_num))
    (exists_eps_delta_rpow_lt (A := 1) (B := 1 / 2) (p := 3 / 2) (q := 1) (r := 0) hτ hγ one_pos
      (by norm_num) (by norm_num))
  obtain ⟨ε_b, hε_b, hall⟩ := combine_eps_bounds h1 (combine_eps_bounds h2 (combine_eps_bounds h3
    (combine_eps_bounds h4 (combine_eps_bounds h5 (combine_eps_bounds h6 (combine_eps_bounds h7
    (combine_eps_bounds h8 (combine_eps_bounds h9 (combine_eps_bounds h10 (combine_eps_bounds h11
    (combine_eps_bounds h12 (combine_eps_bounds h13 (combine_eps_bounds h14 (combine_eps_bounds h15
    (combine_eps_bounds h16 (combine_eps_bounds h17 (combine_eps_bounds h18 (combine_eps_bounds h19
    (combine_eps_bounds h20 (combine_eps_bounds h21 (combine_eps_bounds h22 (combine_eps_bounds h23
    (combine_eps_bounds h24 (combine_eps_bounds h25 (combine_eps_bounds h26 (combine_eps_bounds h27
    (combine_eps_bounds h28 (combine_eps_bounds h29 h30))))))))))))))))))))))))))))
  refine ⟨ε_b, hε_b, fun {ε₀} hε₀ hle ↦ ?_⟩
  rcases hall ε₀ hε₀ hle with ⟨⟨hb_g0, hb_Ng, _⟩, ⟨hb_2a, hb_2b⟩, hb_3, hb_4, hb_5, hb_6, hb_7,
    hb_8, hb_9, hb_10, hb_11, hb_12, hb_13, hb_14, hb_15, hb_16, hb_17, hb_18, hb_19, hb_20, hb_21,
    hb_22, hb_23, hb_24, ⟨hb_25a, hb_25b⟩, ⟨hb_26a, hb_26b, hb_26c⟩, hb_27, hb_28, ⟨hb_29a, hb_29b⟩,
    ⟨hb_30a, hb_30b⟩⟩
  have hδ0_pos := deltaSeq_pos hγ hε₀ 0
  have hδ_pos (s : ℕ) := deltaSeq_pos hγ hε₀ s
  have hδ_lt1 (s : ℕ) : deltaSeq γ ε₀ s < 1 := by
    have h := hb_6 s; simp only [Real.rpow_zero, mul_one] at h
    by_contra hge; push Not at hge
    have : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) := Real.one_le_rpow hge (by positivity)
    linarith
  refine ⟨hb_g0, hb_Ng, ⟨by simpa [Real.rpow_natCast, Real.rpow_one] using hb_2a,
    by simpa [Real.rpow_one] using hb_2b⟩, ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, hb_14, fun s ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, hb_18, fun s ↦ by simpa using hb_19 s, fun s ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    ⟨fun s ↦ ?_, fun s ↦ ?_⟩, fun s ↦ ?_⟩
  · refine (le_of_eq ?_).trans hb_3.le
    rw [inv_pow, ← Real.rpow_natCast _ 30, ← Real.rpow_natCast _ 2, ← Real.rpow_neg hδ0_pos.le]
    calc 2 * tameConst 2 α₁ * ((deltaSeq γ ε₀ 0) ^ ((30 : ℕ) : ℝ) * W) * κ₁⁻¹ *
          (deltaSeq γ ε₀ 0) ^ (-((2 : ℕ) : ℝ))
        = (2 * tameConst 2 α₁ * W * κ₁⁻¹) *
            ((deltaSeq γ ε₀ 0) ^ ((30 : ℕ) : ℝ) * (deltaSeq γ ε₀ 0) ^ (-((2 : ℕ) : ℝ))) := by ring
      _ = 2 * tameConst 2 α₁ * W * κ₁⁻¹ * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
          rw [← Real.rpow_add hδ0_pos]; congr 2; norm_num
  · simpa using (hb_4 s).le
  · simpa using (hb_5 s).le
  · simpa using (hb_6 s).le
  · simpa using (hb_7 s).le
  · have hds_le : deltaSeq γ ε₀ s ≤ (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) :=
      (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num))
    have h := hb_8 s; simp only [Real.rpow_zero, mul_one] at h; linarith
  · simpa using hb_9 s
  · have hds_le : deltaSeq γ ε₀ s ≤ (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) :=
      (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num))
    have h := hb_10 s; simp only [Real.rpow_zero, mul_one] at h; linarith
  · simpa using hb_11 s
  · simpa [bC1Ind, Real.rpow_one] using hb_12 s
  · simpa [bY2Ind] using hb_13 s
  · have h := hb_15 s; simp only [Real.rpow_zero, mul_one] at h
    have hle_plus : 4 * κ₂ * (1 / 2 + 2 * R) * cX0 κ₁ * (deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15) ≤
        (4 * κ₂ * (1 / 2 + 2 * R) * cX0 κ₁ + 1) * (deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (hδ_pos s).le _)
    have hm := mul_lt_mul_of_pos_right (hle_plus.trans_lt h)
      (Real.rpow_pos_of_pos (hδ_pos (s + 1)) (5 / 8))
    rw [mul_assoc (1 / 2 : ℝ), ← Real.rpow_add (hδ_pos (s + 1)),
      show -(5 : ℝ) / 8 + 5 / 8 = 0 by norm_num, Real.rpow_zero, mul_one] at hm
    exact (le_of_eq (by ring)).trans hm.le
  · have h := hb_16 s; simp only [Real.rpow_zero, mul_one] at h
    have hle_plus : 2 * κ₂ * (1 / 2 + 2 * R) * (cY1 γ τ / 2) * (deltaSeq γ ε₀ s) ^ ((9 : ℝ) / 190) ≤
        (2 * κ₂ * (1 / 2 + 2 * R) * (cY1 γ τ / 2) + 1) * (deltaSeq γ ε₀ s) ^ ((9 : ℝ) / 190) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (hδ_pos s).le _)
    refine (le_of_eq ?_).trans (hle_plus.trans_lt h).le
    calc κ₂ * (1 / 2 + 2 * R) * (2 * (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19)) *
          ((cY1 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10))
        = (2 * κ₂ * (1 / 2 + 2 * R) * (cY1 γ τ / 2)) *
            ((deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)) := by ring
      _ = 2 * κ₂ * (1 / 2 + 2 * R) * (cY1 γ τ / 2) * (deltaSeq γ ε₀ s) ^ ((9 : ℝ) / 190) := by
          rw [← Real.rpow_add (hδ_pos s)]; congr 2; norm_num
  · have h := hb_17 s; simp only [Real.rpow_zero, mul_one] at h
    have hle_plus : 4 * κ₂ * (1 / 2 + 2 * R) * (cY2 γ τ / 2) *
          (deltaSeq γ ε₀ s) ^ ((19 : ℝ) / 120) ≤
        (4 * κ₂ * (1 / 2 + 2 * R) * (cY2 γ τ / 2) + 1) *
          (deltaSeq γ ε₀ s) ^ ((19 : ℝ) / 120) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (hδ_pos s).le _)
    refine (le_of_eq ?_).trans (hle_plus.trans_lt h).le
    calc κ₂ * (1 / 2 + 2 * R) * (4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) *
          ((cY2 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15))
        = (4 * κ₂ * (1 / 2 + 2 * R) * (cY2 γ τ / 2)) *
            ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15)) := by ring
      _ = 4 * κ₂ * (1 / 2 + 2 * R) * (cY2 γ τ / 2) * (deltaSeq γ ε₀ s) ^ ((19 : ℝ) / 120) := by
          rw [← Real.rpow_add (hδ_pos s)]; congr 2; norm_num
  · have h := hb_20 s; simp only [Real.rpow_zero, mul_one, one_mul] at h
    refine (le_of_eq ?_).trans h.le
    rw [show 4 * (deltaSeq γ ε₀ s) ^ (4 : ℝ) / ((1 / 2) * (deltaSeq γ ε₀ s) ^ ((52 : ℝ) / 75)) =
        8 * ((deltaSeq γ ε₀ s) ^ (4 : ℝ) / (deltaSeq γ ε₀ s) ^ ((52 : ℝ) / 75)) by ring,
      ← Real.rpow_sub (hδ_pos s)]
    congr 2; norm_num
  · have h := hb_21 s; simp only [Real.rpow_zero, mul_one, one_mul] at h
    refine (le_of_eq ?_).trans h.le
    rw [show (deltaSeq γ ε₀ s) ^ (4 : ℝ) /
          ((deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150) * min 1 (bFar γ τ ^ 2)) =
        (min 1 (bFar γ τ ^ 2))⁻¹ *
          ((deltaSeq γ ε₀ s) ^ (4 : ℝ) / (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) by
      ring, ← Real.rpow_sub (hδ_pos s)]
    congr 2; norm_num
  · simpa using hb_22 s
  · simpa using (hb_23 s).le
  · have h := hb_24 s; simp only [Real.rpow_zero, mul_one, one_mul] at h
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hδ_pos s).le,
      show (5 : ℝ) / 8 * ((2 : ℕ) : ℝ) = 5 / 4 by norm_num]
  · have hb := hb_25b s; simp only [Real.rpow_zero, mul_one] at hb; linarith [hb_25a s]
  · have hb_b := hb_26b s; have hb_c := hb_26c s
    simp only [Real.rpow_zero, mul_one, one_mul] at hb_26a hb_b hb_c
    linarith [hb_26a s]
  · simpa using (hb_27 s).le
  · simpa only [one_mul] using (hb_28 s).le.trans_eq (by ring)
  · have hsup := hb_19 s
    have hnum_le : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) ≤
        (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) := by
      have hm := mul_lt_mul_of_pos_right hsup (Real.rpow_pos_of_pos (hδ_pos s) (-(1 : ℝ) / 12))
      rw [one_mul, one_mul, mul_assoc, ← Real.rpow_add (hδ_pos s),
        show (1 : ℝ) / 12 + -(1 : ℝ) / 12 = 0 by ring, Real.rpow_zero, mul_one] at hm
      exact hm.le
    have hsq_le := sq_one_add_div_mul_rpow_le (A := cY1 γ τ) (B := 1) hcY1_pos.le
      one_pos (hδ_pos s) (hδ_lt1 s) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    simp only [div_one, one_mul] at hsq_le
    have hpow_rw : (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10) =
        ((deltaSeq γ ε₀ s) ^ ((9 : ℝ) / 10))⁻¹ := by
      rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring, Real.rpow_neg (hδ_pos s).le]
    rw [hpow_rw]
    simp_rw [← div_eq_mul_inv] at hsq_le ⊢
    have hbr_le : 1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) ≤
        (1 + (8 : ℝ)) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75) := by
      have hdiv : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
          ((1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) ≤
          (8 : ℝ) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75) := by
        calc _ ≤ (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) /
              ((1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) :=
              div_le_div_of_nonneg_right hnum_le
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos s).le _))
          _ = 8 * ((deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) /
                (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) := by ring
          _ = _ := by rw [← Real.rpow_sub (hδ_pos s)]
      have hd_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75) := by
        rw [show -(1 : ℝ) / 12 - (2 : ℝ) / 75 = -((33 : ℝ) / 300) by norm_num,
          Real.rpow_neg (hδ_pos s).le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
          (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
      linarith
    have hbr_nn : 0 ≤ 1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75)) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg (mul_pos (by norm_num) (add_pos hv_pos one_pos)).le _))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos s).le _)))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 4))
      hbr_le hbr_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hδ_pos s).le _)))
    have hprod_eq : 4 * ((1 + cY1 γ τ) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(2 * ((9 : ℝ) / 10)))) *
        ((1 + (8 : ℝ)) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75)) =
        C_gr1 * (deltaSeq γ ε₀ s) ^ (-(1719 : ℝ) / 900) := by
      dsimp only [C_gr1]
      rw [show (4 : ℝ) * ((1 + cY1 γ τ) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(2 * ((9 : ℝ) / 10)))) *
          ((1 + (8 : ℝ)) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75)) =
          4 * (1 + cY1 γ τ) ^ 2 * (1 + (8 : ℝ)) *
            ((deltaSeq γ ε₀ s) ^ (-(2 * ((9 : ℝ) / 10))) *
              (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (2 : ℝ) / 75)) by ring,
        ← Real.rpow_add (hδ_pos s)]
      congr 2; norm_num
    have h29s := hb_29a s; simp only [Real.rpow_zero, mul_one, one_mul] at h29s
    exact (hprod.trans_eq hprod_eq).trans h29s.le
  · have hsup := hb_19 s
    have hnum_le : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) ≤
        (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) := by
      have hm := mul_lt_mul_of_pos_right hsup (Real.rpow_pos_of_pos (hδ_pos s) (-(1 : ℝ) / 12))
      rw [one_mul, one_mul, mul_assoc, ← Real.rpow_add (hδ_pos s),
        show (1 : ℝ) / 12 + -(1 : ℝ) / 12 = 0 by ring, Real.rpow_zero, mul_one] at hm
      exact hm.le
    have hsq_le := sq_one_add_div_mul_rpow_le (A := cY2 γ τ) (B := 1) hcY2_pos.le
      one_pos (hδ_pos s) (hδ_lt1 s) (by norm_num : (0 : ℝ) ≤ 7 / 15)
    simp only [div_one, one_mul] at hsq_le
    have hpow_rw : (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15) =
        ((deltaSeq γ ε₀ s) ^ ((7 : ℝ) / 15))⁻¹ := by
      rw [show -(7 : ℝ) / 15 = -((7 : ℝ) / 15) by ring, Real.rpow_neg (hδ_pos s).le]
    rw [hpow_rw]
    simp_rw [← div_eq_mul_inv] at hsq_le ⊢
    have hbr_le : 1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) ≤
        (1 + 1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
          (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150) := by
      have hdiv : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
          ((1 / 8) * min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) ≤
          (1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
            (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150) := by
        calc _ ≤ (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) /
              ((1 / 8) * min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) :=
              div_le_div_of_nonneg_right hnum_le
                (mul_nonneg (mul_nonneg (by norm_num) hmin_bf_pos.le)
                  (Real.rpow_nonneg (hδ_pos s).le _))
          _ = (1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
                ((deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12) / (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) := by
              ring
          _ = _ := by rw [← Real.rpow_sub (hδ_pos s)]
      have hd_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150) := by
        rw [show -(1 : ℝ) / 12 - (38 : ℝ) / 150 = -((101 : ℝ) / 300) by norm_num,
          Real.rpow_neg (hδ_pos s).le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
          (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
      linarith
    have hbr_nn : 0 ≤ 1 + ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
        ((1 / 8) * min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150)) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg (mul_pos (by norm_num) (add_pos hv_pos one_pos)).le _))
        (mul_nonneg (mul_nonneg (by norm_num) hmin_bf_pos.le)
          (Real.rpow_nonneg (hδ_pos s).le _)))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 4))
      hbr_le hbr_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hδ_pos s).le _)))
    have hprod_eq : 4 * ((1 + cY2 γ τ) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(2 * ((7 : ℝ) / 15)))) *
        ((1 + 1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
          (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150)) =
        C_gr2 * (deltaSeq γ ε₀ s) ^ (-(127 : ℝ) / 100) := by
      dsimp only [C_gr2]
      rw [show (4 : ℝ) * ((1 + cY2 γ τ) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(2 * ((7 : ℝ) / 15)))) *
          ((1 + 1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
            (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150)) =
          4 * (1 + cY2 γ τ) ^ 2 * (1 + 1 / ((1 / 8) * min 1 (bFar γ τ ^ 2))) *
            ((deltaSeq γ ε₀ s) ^ (-(2 * ((7 : ℝ) / 15))) *
              (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 12 - (38 : ℝ) / 150)) by ring,
        ← Real.rpow_add (hδ_pos s)]
      congr 2; norm_num
    have h29s := hb_29b s; simp only [Real.rpow_zero, mul_one, one_mul] at h29s
    exact (hprod.trans_eq hprod_eq).trans h29s.le
  · have hb_a := hb_30a s; have hb_b := hb_30b s
    simp only [Real.rpow_zero, mul_one, Real.rpow_one] at hb_a hb_b
    linarith

end Step1IndPackSection

end Papers.arxiv_2408_01913
