module

public import Papers.arxiv_2408_01913.Step23Patch

/-!
# Scale-Uniform Parameter Envelopes and Gluing Cover Assembly

Establishes the scale-, energy-, and phase-uniform smallness threshold `exists_step23_eps_threshold`
(`Step23EpsBounds`) and the generic multiscale gluing cover assembly theorem
`gluing_good_subset_bounds` on `m`-good subsets `Λ ⊆ X`, uniting `0`-good `(N₁ / 2)`-ball patches
and non-resonant multiscale block patches `Ω̃_j^t` (`1 ≤ t ≤ m`, `j ∈ P_t \ Q_t`).

## Main declarations

- **Sobolev norm envelopes**: `step23KPos`, `step23LPos`, `step23L0`, `step23L0_def`,
  `one_le_step23KPos`, `step23KPos_nonneg`, `step23L0_nonneg`, `step23LPos_nonneg`.
- **Uniform smallness bundle and threshold**: `Step23EpsBounds`, `exists_step23_eps_threshold`,
  `delta_neg_ge_one`, `eps0_mul_delta0_inv_sq`, `delta0_to_scale0_le`, `step23L0_le_step23LPos`.
- **Cross-scale monotonicity and gluing cover assembly**: `mono_scale_cap`, `mono_caseB_L0_le`,
  `mono_caseB_Kp_le`, `mono_caseB_Lp_le`, `Step23Ctx`, `gluing_good_subset_bounds`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 4.2 Step 2 & Step 3
(`\eqref{eq1}`–`\eqref{eq3}`, lines 1200–1600) and Section 4.3 Step 2 & Step 3
(`\eqref{eql1}`–`\eqref{eql3}`, lines 2295–2680) of Yunfeng Shi and Li Wen, *Green's function
estimates for quasi-periodic operators on `ℤ^d` with power-law long-range hopping*
(`arXiv:2408.01913v2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section GluingCoverAssembly

variable {d : ℕ}

/-- Upper-bound envelope `K_+(s)` for positive-order Sobolev norms of glued error operators. -/
@[expose] def step23KPos (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) : ℝ :=
  max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ *
    ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * 2 * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3))

/-- Upper-bound envelope `L_+(s)` for positive-order Sobolev norms of glued approximate inverses. -/
@[expose] def step23LPos (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
    (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3)

/-- Upper-bound envelope `L_0(s)` for `0`-Sobolev norms of glued approximate inverses. -/
@[expose] def step23L0 (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
    (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15)

/-- Definitional unfolding of `step23L0`. -/
theorem step23L0_def (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) :
    step23L0 d τ γ α₀ ε₀ s =
      (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
        (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15) := rfl

/-- Lower bound `1 ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s`. -/
lemma one_le_step23KPos (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    1 ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s := le_max_left 1 _

/-- Nonnegativity of `step23KPos`. -/
lemma step23KPos_nonneg (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    0 ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s := zero_le_one.trans (le_max_left 1 _)

/-- Bundle of scale-, energy-, and phase-uniform numerical inequalities satisfied for all
sufficiently small `ε₀ > 0`. -/
structure Step23EpsBounds (d : ℕ) (τ γ α₀ α₁ κ₁ W_norm R : ℝ)
    (v : ℂ → ℂ) (ε₀ : ℝ) : Prop where
  /-- Base threshold bound `δ_0 < min γ (1 / 64)`. -/
  δ0_lt : deltaSeq γ ε₀ 0 < min γ (1 / 64)
  /-- Super-exponential scale growth `50 * N_t^5 < N_{t+1} / 10`. -/
  N_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10
  /-- Diophantine separation lower bound against `1000 * N_{t+1}^5`. -/
  sep_dio : ∀ t : ℕ, 1000 * (scaleN τ γ ε₀ (t + 1) : ℝ) ^ 5 <
    (γ / (20 * (deltaSeq γ ε₀ t) ^ ((2 : ℝ) / 3))) ^ (1 / τ)
  /-- Base-scale `0`-good Neumann series smallness condition. -/
  zeroGood_small : 2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ *
    (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2
  /-- Normalization `ε₀ ≤ 1`. -/
  eps_le_one : ε₀ ≤ 1
  /-- Base-patch `0`-Sobolev error bound `≤ 1 / 2`. -/
  caseA_K0_small : (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) *
    (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀)) ≤ 1 / 2
  /-- Base-patch positive-order Sobolev error bound `≤ 1`. -/
  caseA_Kpos_small : (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)) ≤ 1
  /-- Base-scale collar residual `0`-Sobolev coefficient bound `≤ 1`. -/
  caseA_N0_le_one : 2 * (rowsConst d α₀).toReal * rowBoundConstA α₁ α₀ * W_norm *
    zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (2 : ℝ) ^ (α₁ - α₀) * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) ≤ 1
  /-- Base-patch `0`-Sobolev inverse bound `≤ δ_0^{-31/15}`. -/
  caseA_L0_collar_lt : (rowsConst d α₀).toReal *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) ≤
    (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15)
  /-- Non-resonant block patch `0`-Sobolev error bound in regime `(C1)`. -/
  caseB_c1_small : ∀ t : ℕ, (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm *
    (11 / 5 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) *
    ((scaleN τ γ ε₀ (t + 1) : ℝ) ^ α₁ * ((scaleN τ γ ε₀ (t + 1) : ℝ) ^ 3) ^ (-α₁ + α₀)) *
    (deltaSeq γ ε₀ (t + 1)) ^ (-(7 : ℝ) / 3) ≤ 1 / 4
  /-- Non-resonant block patch `0`-Sobolev error bound in regime `(C2)`. -/
  caseB_c2_small : ∀ t : ℕ, (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm *
    (201 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) *
    (((scaleN τ γ ε₀ (t + 1) : ℝ) ^ 3) ^ α₁ * ((scaleN τ γ ε₀ (t + 1) : ℝ) ^ 5) ^ (-α₁ + α₀)) *
    (deltaSeq γ ε₀ (t + 1)) ^ (-(7 : ℝ) / 3) ≤ 1 / 4
  /-- Cross-scale ratio bound `(201 N_s^3)^{α₁} N_{s+1}^{-α₁} δ_{s+1}^{-13/6} < 1`. -/
  remt_delta_ratio_lt : ∀ s : ℕ, (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
    (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6) < 1
  /-- Truncated left-inverse smallness factor `< 1`. -/
  remt_leftInv_lt : ∀ s : ℕ, 2 * constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) *
    (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) * (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 10) < 1
  /-- Constructive block-inverse Sobolev bound `< δ_{s+1}^{-1/3}`. -/
  remt_sobolev_lt : ∀ s : ℕ, constructiveBlockConst α₁ * (1 + W_norm + 2 * stripSupNorm R v) *
    (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) *
    (1 + step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
      step23LPos d τ γ α₀ ε₀ s) * 2 * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) <
    (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3)
  /-- Good-set positive-order Sobolev Green's function bound `< δ_{s+1}^{-14/3}`. -/
  good_alpha_lt : ∀ s : ℕ, gluingCoverConst α₁ *
    (step23L0 d τ γ α₀ ε₀ (s + 1) * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) +
      step23LPos d τ γ α₀ ε₀ (s + 1)) < (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)
  /-- Good-set current-scale `0`-Sobolev Green's function bound `< δ_{s+1}^{-2/15}`. -/
  good_zero_curr_lt : ∀ s : ℕ,
    2 * (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) < (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15)
  /-- Good-set previous-scale `0`-Sobolev Green's function bound `< δ_{s+1}^{-2/15}`. -/
  good_zero_prev_lt : ∀ s : ℕ,
    2 * step23L0 d τ γ α₀ ε₀ s < (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15)
  /-- Good-set base-scale `0`-Sobolev Green's function bound `< δ_{s+1}^{-2/15}`. -/
  good_zero_base_lt : ∀ s : ℕ,
    2 * (rowsConst d α₀).toReal * (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) <
      (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15)

private lemma exists_eps_delta0_power_bound {γ C p : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hp : 0 < p) :
    ∃ ε_b > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_b → C * (deltaSeq γ ε₀ 0) ^ p < 1 := by
  let B : ℝ := (C + 1) ^ (1 / p)
  have hB : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨ε_b, hε_b, h⟩ := exists_eps_bound_of_ratio_bound hγ (B * γ)
  refine ⟨ε_b, hε_b, fun ε₀ hε₀ hle ↦ ?_⟩
  have ⟨hgt, _⟩ := h ε₀ hε₀ hle; have hd0 := deltaSeq_pos hγ hε₀ 0
  have h1 : B * deltaSeq γ ε₀ 0 < 1 := by rw [lt_div_iff₀ hd0] at hgt; nlinarith
  have hd_lt : deltaSeq γ ε₀ 0 < (C + 1) ^ (-(1 / p)) := by
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ C + 1), ← one_div, lt_div_iff₀ hB]; linarith
  calc C * (deltaSeq γ ε₀ 0) ^ p < (C + 1) * ((C + 1) ^ (-(1 / p))) ^ p :=
        mul_lt_mul' (by linarith) (Real.rpow_lt_rpow hd0.le hd_lt hp)
          (Real.rpow_nonneg hd0.le _) (by linarith)
    _ = 1 := by
      rw [← Real.rpow_mul (by linarith), show -(1 / p) * p = -1 by field_simp [hp.ne'],
        Real.rpow_neg_one, mul_inv_cancel₀ (by linarith)]

/-- Lower bound `1 ≤ δ_s^r` for nonpositive exponents `r ≤ 0` when `δ_0 < γ ≤ 1`. -/
lemma delta_neg_ge_one {γ ε₀ r : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (hr : r ≤ 0) (s : ℕ) : 1 ≤ (deltaSeq γ ε₀ s) ^ r := by
  have hds := deltaSeq_pos hγ hε₀ s; rw [show r = -(-r) by ring, Real.rpow_neg hds.le]
  exact (one_le_inv₀ (Real.rpow_pos_of_pos hds (-r))).mpr
    (Real.rpow_le_one hds.le (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s).le (by linarith))

/-- Algebraic identity `ε₀ * δ_0⁻¹ ^ 2 = δ_0 ^ 28` from `δ_0 = ε₀ ^ (1 / 30)`. -/
lemma eps0_mul_delta0_inv_sq {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) :
    ε₀ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 = (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
  have hd0 := deltaSeq_pos hγ hε₀ 0
  have hε₀_pow : ε₀ = (deltaSeq γ ε₀ 0) ^ (30 : ℕ) := by
    rw [deltaSeq_zero, ← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]; norm_num
  calc ε₀ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 = (deltaSeq γ ε₀ 0) ^ (30 : ℕ) * ((deltaSeq γ ε₀ 0) ^ 2)⁻¹ := by
        rw [inv_pow, ← hε₀_pow]
    _ = (deltaSeq γ ε₀ 0) ^ (28 : ℕ) := by field_simp [hd0.ne']
    _ = (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
        rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_half_box_le {α₀ α₁ c r r' : ℝ} (hα₀ : α₀ ≤ α₁) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hr' : 0 < r') :
    (c * r) ^ α₁ * (1 + (1 / 2) * r') ^ (-α₁ + α₀) ≤
      c ^ α₁ * 2 ^ (α₁ - α₀) * (r ^ α₁ * r' ^ (-α₁ + α₀)) := by
  have hr1 : (1 + (1 / 2) * r') ^ (-α₁ + α₀) ≤ (2 : ℝ) ^ (α₁ - α₀) * r' ^ (-α₁ + α₀) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hr')
      (by linarith : (1 / 2) * r' ≤ 1 + (1 / 2) * r') (by linarith : -α₁ + α₀ ≤ 0)
    have h2 : ((1 / 2 : ℝ) * r') ^ (-α₁ + α₀) = (2 : ℝ) ^ (α₁ - α₀) * r' ^ (-α₁ + α₀) := by
      rw [Real.mul_rpow (by norm_num) hr'.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (-1 : ℝ) * (-α₁ + α₀) = α₁ - α₀ by ring]
    exact h1.trans_eq h2
  rw [Real.mul_rpow hc hr]
  exact (mul_le_mul_of_nonneg_left hr1
    (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hr _))).trans_eq (by ring)

/-- Monotonicity bound `δ_0 ^ (-31 / 15) ≤ step23L0 d τ γ α₀ ε₀ s`. -/
lemma delta0_to_scale0_le {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) ≤ step23L0 d τ γ α₀ ε₀ s := by
  have hα₀ : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hNs : (1 : ℝ) ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ := Real.one_le_rpow
    (one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 s)) (n := 5)) hα₀.le
  have hd_s := Real.rpow_le_rpow_of_nonpos (deltaSeq_pos hγ hε₀ s)
    (deltaSeq_antitone hγ hε₀ hδ0 (Nat.zero_le s)) (by norm_num : -(31 : ℝ) / 15 ≤ 0)
  dsimp only [step23L0]
  have h1 : 1 ≤ (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_rowsConst_toReal d hdα₀)
      (Real.one_le_rpow (by norm_num) hα₀.le)) hNs
  exact hd_s.trans (le_mul_of_one_le_left (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ s).le _) h1)

/-- Comparison `step23L0 d τ γ α₀ ε₀ s ≤ step23LPos d τ γ α₀ ε₀ s` when `δ_0 < γ ≤ 1`. -/
lemma step23L0_le_step23LPos {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    step23L0 d τ γ α₀ ε₀ s ≤ step23LPos d τ γ α₀ ε₀ s := by
  have h1 := Real.rpow_le_rpow_of_exponent_ge (deltaSeq_pos hγ hε₀ s)
    (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s).le (by norm_num : -(7 : ℝ) / 3 ≤ -(31 : ℝ) / 15)
  have hnn : 0 ≤ (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) _)
  dsimp only [step23L0, step23LPos]; exact mul_le_mul_of_nonneg_left h1 hnn

/-- Nonnegativity of `step23L0`. -/
lemma step23L0_nonneg {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    0 ≤ step23L0 d τ γ α₀ ε₀ s :=
  (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ 0).le _).trans (delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s)

/-- Nonnegativity of `step23LPos`. -/
lemma step23LPos_nonneg {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    0 ≤ step23LPos d τ γ α₀ ε₀ s :=
  (step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s).trans (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 s)

private lemma combine_eps_bounds {P Q : ℝ → Prop}
    (hP : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → P ε₀)
    (hQ : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → Q ε₀) :
    ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → P ε₀ ∧ Q ε₀ := by
  obtain ⟨b₁, hb₁, h₁⟩ := hP; obtain ⟨b₂, hb₂, h₂⟩ := hQ
  exact ⟨min b₁ b₂, lt_min hb₁ hb₂, fun ε₀ h0 hle ↦
    ⟨h₁ ε₀ h0 (hle.trans (min_le_left _ _)), h₂ ε₀ h0 (hle.trans (min_le_right _ _))⟩⟩

private lemma one_add_step23KPos_le {d : ℕ} {τ γ α₀ α₁ W_norm ε₀ : ℝ}
    (hτ : 0 < τ) (hα₀ : 0 < α₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
      (1 + max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)) *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by
  let K_s := max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)
  have hNs5 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ := Real.one_le_rpow
    (one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 s)) (n := 5)) hα₀.le
  have hδ7 := delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(7 : ℝ) / 3) (by norm_num) s
  have h1 := one_le_mul_of_one_le_of_one_le hNs5 hδ7
  have hprod_nn : 0 ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) :=
    zero_le_one.trans h1
  have hK_le : (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ * 2 ≤ K_s := by
    have hnn := mul_nonneg (ENNReal.toReal_nonneg (a := rowsConst d α₀))
      (rowBoundConstB_pos α₁ α₀).le
    refine le_trans ?_ (le_max_right 1 _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left W_norm 1) hnn)
        (Real.rpow_nonneg (by norm_num) α₀))
      zero_le_two
  have hK : step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
      K_s * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) := by
    dsimp only [step23KPos]
    refine max_le (h1.trans ((le_mul_of_one_le_left hprod_nn (le_max_left 1 _)).trans_eq (by ring)))
      ?_
    have h2 : (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * 2 * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) =
        ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm * 4 ^ α₀ * 2) *
          (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3)) := by ring
    rw [h2]; exact (mul_le_mul_of_nonneg_right hK_le hprod_nn).trans_eq (by ring)
  exact (add_le_add h1 hK).trans_eq (by dsimp only [K_s]; ring)

private lemma step23_remt_sobolev_of_psqs {d : ℕ} {τ γ α₀ α₁ W_norm R ε₀ : ℝ} {v : ℂ → ℂ}
    (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ)
    (hpsq : constructiveBlockConst α₁ * (1 + (max W_norm 1 + 2 * stripSupNorm R v)) *
        (1 + max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)) *
        (2 * ((rowsConst d α₀).toReal * 4 ^ α₀) *
          (1 + max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)) +
          (rowsConst d α₀).toReal * 4 ^ α₀) * 2 *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (3 * α₀) * (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) <
      (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3)) :
    constructiveBlockConst α₁ * (1 + W_norm + 2 * stripSupNorm R v) *
      (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) *
      (1 + step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
        step23LPos d τ γ α₀ ε₀ s) * 2 * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) <
    (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) := by
  have hα₀ : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hds := deltaSeq_pos hγ hε₀ s; have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hpsq_m := mul_lt_mul_of_pos_right hpsq (Real.rpow_pos_of_pos hds1 (2 : ℝ))
  rw [mul_assoc _ ((deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15)), ← Real.rpow_add hds1,
    ← Real.rpow_add hds1, show -(31 : ℝ) / 15 + 2 = -(1 : ℝ) / 15 by norm_num,
    show -(7 : ℝ) / 3 + 2 = -(1 : ℝ) / 3 by norm_num] at hpsq_m
  refine lt_of_le_of_lt ?_ hpsq_m
  let W1 := max W_norm 1; let R_c := (rowsConst d α₀).toReal
  let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * W1 * 4 ^ α₀ * 2); let L_s := R_c * 4 ^ α₀
  have hLs1 : 1 ≤ L_s := one_le_mul_of_one_le_of_one_le (one_le_rowsConst_toReal d hdα₀)
    (Real.one_le_rpow (by norm_num) hα₀.le)
  have hKs1 : 1 ≤ K_s := le_max_left 1 _
  have hNs5 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ := Real.one_le_rpow
    (one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 s)) (n := 5)) hα₀.le
  have hNs_sq : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ ≤ (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hNs5) hNs5
  have hδ7_66 : (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) ≤ (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) :=
    Real.rpow_le_rpow_of_exponent_ge hds (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s).le (by norm_num)
  have hδ31_7 : (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) =
      (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) := by rw [← Real.rpow_add hds]; congr 1; norm_num
  have hδ101 : (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) * (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) =
      (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) := by rw [← Real.rpow_add hds]; congr 1; norm_num
  have h1K : 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
      (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) :=
    one_add_step23KPos_le hτ hα₀ hγ hγ1 hε₀ hδ0 s
  have h1_le : 1 ≤ L_s * (1 + K_s) * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 *
      (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) :=
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hLs1 (by linarith [hKs1] : 1 ≤ 1 + K_s))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hNs5 (n := 2))
        (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(66 : ℝ) / 15) (by norm_num) s))).trans_eq
      (by ring)
  have h0L0 : 0 ≤ step23L0 d τ γ α₀ ε₀ s :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hLs1) (zero_le_one.trans hNs5))
      (Real.rpow_nonneg hds.le _)
  have h0Lp : 0 ≤ step23LPos d τ γ α₀ ε₀ s :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hLs1) (zero_le_one.trans hNs5))
      (Real.rpow_nonneg hds.le _)
  have h0K : 0 ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s := zero_le_one.trans (le_max_left 1 _)
  have hL_term : 1 + step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
      step23LPos d τ γ α₀ ε₀ s ≤ (2 * L_s * (1 + K_s) + L_s) *
        (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) := by
    have hm1 : step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) ≤
        L_s * (1 + K_s) * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 *
          (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) :=
      (mul_le_mul_of_nonneg_left h1K h0L0).trans_eq
        (by dsimp only [step23L0, L_s, R_c]; rw [← hδ31_7]; ring)
    have hm2 : step23LPos d τ γ α₀ ε₀ s ≤
        L_s * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 * (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15) := by
      dsimp only [step23LPos, L_s, R_c]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hNs_sq (zero_le_one.trans hLs1)) hδ7_66
        (Real.rpow_nonneg hds.le _) (mul_nonneg (zero_le_one.trans hLs1) (sq_nonneg _))
    exact (add_le_add (add_le_add h1_le hm1) hm2).trans_eq (by ring)
  have hN3_rew : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2 =
      ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (3 * α₀) := by
    calc _ = (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      _ = _ := by
        rw [← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) 5)]
        congr 1; push_cast; ring
  have hCb := (constructiveBlockConst_pos α₁).le
  have h1T : 1 + W_norm + 2 * stripSupNorm R v ≤ 1 + (W1 + 2 * stripSupNorm R v) := by
    dsimp only [W1]; linarith [le_max_left W_norm 1]
  have h1T_nn : 0 ≤ 1 + (W1 + 2 * stripSupNorm R v) := by
    dsimp only [W1]; linarith [le_max_right W_norm 1, stripSupNorm_nonneg R v]
  have hp1 := mul_le_mul (mul_le_mul_of_nonneg_left h1T hCb) h1K
    (add_nonneg zero_le_one h0K) (mul_nonneg hCb h1T_nn)
  have hp2 := mul_le_mul hp1 hL_term
    (add_nonneg (add_nonneg zero_le_one (mul_nonneg h0L0 (add_nonneg zero_le_one h0K))) h0Lp)
    (mul_nonneg (mul_nonneg hCb h1T_nn)
      (mul_nonneg (mul_nonneg (by linarith [hKs1]) (zero_le_one.trans hNs5))
        (Real.rpow_nonneg hds.le _)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 zero_le_two)
    (Real.rpow_nonneg hds1.le _)).trans_eq (by
      calc _ = constructiveBlockConst α₁ * (1 + (W1 + 2 * stripSupNorm R v)) * (1 + K_s) *
              (2 * L_s * (1 + K_s) + L_s) * 2 *
              (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀) ^ 2) *
              ((deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) * (deltaSeq γ ε₀ s) ^ (-(66 : ℝ) / 15)) *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) := by dsimp only [W1, K_s, L_s, R_c]; ring
        _ = _ := by dsimp only [W1, K_s, L_s, R_c]; rw [hN3_rew, hδ101])

private lemma step23_good_alpha_of_bound {d : ℕ} {τ γ α₀ α₁ W_norm ε₀ : ℝ}
    (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ)
    (hga : gluingCoverConst α₁ * (((rowsConst d α₀).toReal * 4 ^ α₀) *
        (1 + max 1 ((rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)) +
        (rowsConst d α₀).toReal * 4 ^ α₀) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ (2 * α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) <
      (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) :
    gluingCoverConst α₁ *
      (step23L0 d τ γ α₀ ε₀ (s + 1) * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) +
        step23LPos d τ γ α₀ ε₀ (s + 1)) < (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
  refine lt_of_le_of_lt ?_ hga
  have hα₀ : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  let R_c := (rowsConst d α₀).toReal; let L_s := R_c * 4 ^ α₀
  let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)
  have hLs : 1 ≤ L_s := one_le_mul_of_one_le_of_one_le (one_le_rowsConst_toReal d hdα₀)
    (Real.one_le_rpow (by norm_num) hα₀.le)
  have hNs5 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ := Real.one_le_rpow
    (one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 (s + 1))) (n := 5)) hα₀.le
  have hNsq : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ ≤
      (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hNs5) hNs5
  have hδ31_7 : (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) *
      (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) = (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) := by
    rw [← Real.rpow_add hds1]; congr 1; norm_num
  have hδ7_22 : (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) ≤
      (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_ge hds1 (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 (s + 1)).le (by norm_num)
  have hN2 : (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀) ^ 2 =
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ (2 * α₀) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) 5)]
    congr 1; push_cast; ring
  have h0L0 : 0 ≤ step23L0 d τ γ α₀ ε₀ (s + 1) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hLs) (zero_le_one.trans hNs5))
      (Real.rpow_nonneg hds1.le _)
  have h1K : 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1) ≤
      (1 + K_s) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) :=
    one_add_step23KPos_le hτ hα₀ hγ hγ1 hε₀ hδ0 (s + 1)
  have hm1 : step23L0 d τ γ α₀ ε₀ (s + 1) * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) ≤
      L_s * (1 + K_s) * (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀) ^ 2 *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) :=
    (mul_le_mul_of_nonneg_left h1K h0L0).trans_eq
      (by dsimp only [step23L0, L_s, R_c]; rw [← hδ31_7]; ring)
  have hm2 : step23LPos d τ γ α₀ ε₀ (s + 1) ≤
      L_s * (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀) ^ 2 *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) := by
    dsimp only [step23LPos, L_s, R_c]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNsq (zero_le_one.trans hLs)) hδ7_22
      (Real.rpow_nonneg hds1.le _) (mul_nonneg (zero_le_one.trans hLs) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (gluingCoverConst_pos α₁).le).trans_eq
    (by dsimp only [L_s, K_s, R_c]; rw [← hN2]; ring)

private lemma exists_step23_eps_bounds {d : ℕ} {τ γ α₀ α₁ κ₁ W_norm R : ℝ}
    (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁) (v : ℂ → ℂ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound →
      Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀ := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  let W1 := max W_norm 1; let R_c := (rowsConst d α₀).toReal
  let B0 := zeroGoodConst (α₁ + α₀) * κ₁⁻¹
  have hW1 : 0 < W1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRc : 1 ≤ R_c := one_le_rowsConst_toReal d hdα₀
  have hRc_pos : 0 < R_c := zero_lt_one.trans_le hRc
  have hB0 : 0 < B0 := mul_pos (zeroGoodConst_pos _) (inv_pos.mpr hκ₁)
  let C_z := 2 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W1
  let C_a0 := R_c * rowBoundConstA α₁ α₀ * W1 * B0; let C_aL := R_c * B0
  let M_base := 2 * C_a0 * (1 + (2 : ℝ) ^ (α₁ - α₀))
  let T_max := W1 + 2 * stripSupNorm R v
  let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * W1 * 4 ^ α₀ * 2); let L_s := R_c * 4 ^ α₀
  have hCa0 : 0 < C_a0 := mul_pos (mul_pos (mul_pos hRc_pos (rowBoundConstA_pos _ _)) hW1) hB0
  have hCaL : 0 < C_aL := mul_pos hRc_pos hB0
  have hT_pos : 0 < T_max := by linarith [stripSupNorm_nonneg R v]
  have hLs : 0 < L_s := mul_pos hRc_pos (Real.rpow_pos_of_pos (by norm_num) α₀)
  have hKs_pos : 0 < K_s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCbB : 0 < rowBoundConstB α₁ α₀ := rowBoundConstB_pos α₁ α₀
  have hCs_sm : 0 < constructiveSmallConst α₁ := constructiveSmallConst_pos α₁
  have hCb_bl : 0 < constructiveBlockConst α₁ := constructiveBlockConst_pos α₁
  have hCz_pos : 0 < C_z := mul_pos (mul_pos (mul_pos two_pos
    (tameConst_pos (n := 2) (by omega) (α₁ + α₀))) (inv_pos.mpr hκ₁)) hW1
  have h2α : 0 < (2 : ℝ) ^ (α₁ - α₀) := Real.rpow_pos_of_pos zero_lt_two _
  have hexp_rat : (3 * α₁) / (900 * τ) + (-α₁) / (30 * τ) - 0 - 30 * (-(13 : ℝ) / 6) < 0 := by
    rw [show (3 * α₁) / (900 * τ) + (-α₁) / (30 * τ) - 0 - 30 * (-(13 : ℝ) / 6) =
      (6500 * τ - 3 * α₁) / (100 * τ) by field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hexp_li : (5 * α₀) / (900 * τ) + 0 / (30 * τ) - (-(7 : ℝ) / 3) -
      30 * ((1 : ℝ) / 10) < 0 := by
    rw [show (5 * α₀) / (900 * τ) + 0 / (30 * τ) - (-(7 : ℝ) / 3) - 30 * ((1 : ℝ) / 10) =
      (5 * α₀ - 600 * τ) / (900 * τ) by field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, hAll⟩ :=
    combine_eps_bounds (exists_eps_geom_bounds hτ hγ) <|
    combine_eps_bounds (exists_eps_delta0_power_bound (C := 2 * C_z) (p := 28)
      hγ (mul_pos two_pos hCz_pos) (by norm_num)) <|
    combine_eps_bounds (exists_eps_delta0_power_bound (C := M_base) (p := 28)
      hγ (mul_pos (mul_pos two_pos hCa0) (by linarith)) (by norm_num)) <|
    combine_eps_bounds (exists_eps_delta0_power_bound
      (C := 2 * C_aL * γ ^ ((2 : ℝ) / 15 - 4)) (p := 2) hγ
      (mul_pos (mul_pos two_pos hCaL) (Real.rpow_pos_of_pos hγ _)) (by norm_num)) <|
    combine_eps_bounds (exists_eps_delta0_power_bound (C := C_aL)
      (p := 1 / 15) hγ hCaL (by norm_num)) <|
    combine_eps_bounds (step2_perturbation_bound_c1 hτ hα₀ hα₁ hγ
      (C := R_c * rowBoundConstB α₁ α₀ * W1 * (11 / 5 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀))
      (mul_pos (mul_pos (mul_pos (mul_pos hRc_pos hCbB) hW1)
        (Real.rpow_pos_of_pos (by norm_num) _)) h2α)) <|
    combine_eps_bounds (step2_perturbation_bound_c2 hτ hα₀ hα₁ hγ
      (C := R_c * rowBoundConstB α₁ α₀ * W1 * (201 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀))
      (mul_pos (mul_pos (mul_pos (mul_pos hRc_pos hCbB) hW1)
        (Real.rpow_pos_of_pos (by norm_num) _)) h2α)) <|
    combine_eps_bounds (exists_delta_scale_ineq hτ hγ (C := (201 : ℝ) ^ α₁)
      (Real.rpow_pos_of_pos (by norm_num) _) (mul_nonneg (by norm_num) hα₁_pos.le) hexp_rat) <|
    combine_eps_bounds (exists_delta_scale_ineq hτ hγ
      (C := 2 * constructiveSmallConst α₁ * T_max * (1 + K_s))
      (mul_pos (mul_pos (mul_pos two_pos hCs_sm) hT_pos) (by linarith))
      (mul_nonneg (by norm_num) hα₀_pos.le) hexp_li) <|
    combine_eps_bounds (psqs_sobolev_bound hτ hα₀_pos hα₀ hγ
      (C := constructiveBlockConst α₁ * (1 + T_max) * (1 + K_s) * (2 * L_s * (1 + K_s) + L_s) * 2)
      (mul_pos (mul_pos (mul_pos (mul_pos hCb_bl (by linarith)) (by linarith))
        (add_pos (mul_pos (mul_pos two_pos hLs) (by linarith)) hLs)) two_pos)) <|
    combine_eps_bounds (good_sobolev_bound hτ hα₀ hγ
      (C := gluingCoverConst α₁ * (L_s * (1 + K_s) + L_s))
      (mul_pos (gluingCoverConst_pos α₁) (add_pos (mul_pos hLs (by linarith)) hLs))) <|
    combine_eps_bounds (good_zero_bound hτ hα₀ hγ (C := 2 * L_s) (mul_pos zero_lt_two hLs))
      (good_prev_zero_bound hτ hα₀_pos hα₀ hγ (C := 2 * L_s) (mul_pos zero_lt_two hLs))
  refine ⟨min ε_bound 1, lt_min hεb zero_lt_one, fun ε₀ hε₀ hle ↦ ?_⟩
  rcases hAll ε₀ hε₀ (hle.trans (min_le_left _ _)) with ⟨⟨hδ0_m, hNg, hSep⟩, hz, hM_lt, haL1,
    haL0, hb1, hb2, hrat, hli, hpsq, hga, hgz, hgp⟩
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_m.trans_le (min_le_left _ _)
  have hd0 := deltaSeq_pos hγ hε₀ 0; have hd0_inv_sq := eps0_mul_delta0_inv_sq hγ hε₀
  have hW_le : W_norm ≤ W1 := le_max_left _ _
  have hN1_le (s : ℕ) : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) :=
    Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 s)
  have hneg2 : (deltaSeq γ ε₀ 0)⁻¹ ^ 2 = (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
    rw [inv_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd0.le,
      Real.rpow_natCast]
  have hap' : R_c * (rowBoundConstA α₁ α₀ * ε₀ * W_norm * (B0 * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)) ≤
      C_a0 * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
    have hpre := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW_le (mul_nonneg hRc_pos.le (rowBoundConstA_pos α₁ α₀).le)) hB0.le
    calc _ = (R_c * rowBoundConstA α₁ α₀ * W_norm * B0) * (ε₀ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) := by ring
      _ ≤ C_a0 * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
          rw [hd0_inv_sq]; exact mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg hd0.le _)
  have hCa0_lt : 2 * C_a0 * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by dsimp only [M_base]; nlinarith)
      (Real.rpow_nonneg hd0.le _)) hM_lt
  refine ⟨hδ0_m, hNg, hSep, ?_, hle.trans (min_le_right _ _), ?_, by linarith, ?_, ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun s ↦ by simpa using hrat.2 s, fun s ↦ ?_,
    fun s ↦ step23_remt_sobolev_of_psqs hτ hdα₀ hγ hγ1 hε₀ hδ0 s (hpsq s),
    fun s ↦ step23_good_alpha_of_bound hτ hdα₀ hγ hγ1 hε₀ hδ0 s (hga s),
    fun s ↦ by simpa only [L_s, R_c, mul_assoc] using hgz s,
    fun s ↦ by simpa only [step23L0, L_s, R_c, mul_assoc] using hgp s, fun s ↦ ?_⟩
  · have htc := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
    have hpre := mul_le_mul_of_nonneg_left hW_le (mul_nonneg (mul_nonneg zero_le_two htc)
      (inv_nonneg.mpr hκ₁.le))
    have hle_Cz : 2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤
        C_z * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
      calc _ = (2 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W_norm) *
              (ε₀ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) := by ring
        _ ≤ C_z * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
            rw [hd0_inv_sq]; exact mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg hd0.le _)
    linarith
  · have hrp1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [hN1_le 1] : (1 : ℝ) ≤ 1 + (scaleN τ γ ε₀ 1 : ℝ) / 2)
      (by linarith : -α₁ + α₀ ≤ 0)
    have hrp_nn := Real.rpow_nonneg
      (by linarith [hN1_le 1] : (0 : ℝ) ≤ 1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) (-α₁ + α₀)
    calc R_c * (rowBoundConstA α₁ α₀ * ε₀ * W_norm * (B0 * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) *
            (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀))
        = (R_c * (rowBoundConstA α₁ α₀ * ε₀ * W_norm * (B0 * (deltaSeq γ ε₀ 0)⁻¹ ^ 2))) *
            (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀) := by ring
      _ ≤ (C_a0 * (deltaSeq γ ε₀ 0) ^ (28 : ℝ)) * 1 :=
          mul_le_mul hap' hrp1 hrp_nn (mul_nonneg hCa0.le (Real.rpow_nonneg hd0.le _))
      _ ≤ 1 / 2 := by linarith
  · refine le_trans ?_ hM_lt.le
    have hW_mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW_le (mul_nonneg hRc_pos.le (rowBoundConstA_pos α₁ α₀).le)) hB0.le
    have h1 : 2 * R_c * rowBoundConstA α₁ α₀ * W_norm * B0 * (2 : ℝ) ^ (α₁ - α₀) ≤ M_base := by
      dsimp only [M_base]; nlinarith
    calc _ = (2 * R_c * rowBoundConstA α₁ α₀ * W_norm * B0 * (2 : ℝ) ^ (α₁ - α₀)) *
            (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by dsimp only [B0]; ring
      _ ≤ M_base * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd0.le _)
  · have hpow : (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) =
        (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * (deltaSeq γ ε₀ 0) ^ (-(1 : ℝ) / 15) := by
      rw [hneg2, ← Real.rpow_add hd0]; congr 1; norm_num
    have h1 : C_aL ≤ (deltaSeq γ ε₀ 0) ^ (-(1 : ℝ) / 15) := by
      rw [show -(1 : ℝ) / 15 = -((1 : ℝ) / 15) by ring, Real.rpow_neg hd0.le, ← one_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hd0 ((1 : ℝ) / 15))]
      exact haL0.le
    rw [show R_c * (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) =
      C_aL * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 by dsimp only [C_aL, B0]; ring, hpow]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (mul_comm _ _)
  · have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by linarith [hN1_le (t + 1)] :
        (scaleN τ γ ε₀ (t + 1) : ℝ) ≤ 3 * (scaleN τ γ ε₀ (t + 1) : ℝ)) hα₁_pos.le
    have h2 : R_c * rowBoundConstB α₁ α₀ * W_norm * (11 / 5 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) ≤
        R_c * rowBoundConstB α₁ α₀ * W1 * (11 / 5 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW_le (mul_nonneg hRc_pos.le hCbB.le))
        (Real.rpow_nonneg (by norm_num) _)) h2α.le
    have hnn3 :=
      Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg (scaleN τ γ ε₀ (t + 1))) 3) (-α₁ + α₀)
    have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hnn3)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hnn3)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hRc_pos.le hCbB.le) hW1.le)
        (Real.rpow_nonneg (by norm_num) _)) h2α.le)
    exact (mul_le_mul_of_nonneg_right h3
      (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t + 1)).le _)).trans
      (by rw [← mul_assoc]; exact hb1 t)
  · have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 3)
      (by linarith [one_le_pow₀ (hN1_le (t + 1)) (n := 3)] :
        (scaleN τ γ ε₀ (t + 1) : ℝ) ^ 3 ≤ 3 * (scaleN τ γ ε₀ (t + 1) : ℝ) ^ 3) hα₁_pos.le
    have h2 : R_c * rowBoundConstB α₁ α₀ * W_norm * (201 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) ≤
        R_c * rowBoundConstB α₁ α₀ * W1 * (201 : ℝ) ^ α₁ * 2 ^ (α₁ - α₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW_le (mul_nonneg hRc_pos.le hCbB.le))
        (Real.rpow_nonneg (by norm_num) _)) h2α.le
    have hnn5 :=
      Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg (scaleN τ γ ε₀ (t + 1))) 5) (-α₁ + α₀)
    have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hnn5)
      (mul_nonneg (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) _) hnn5)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hRc_pos.le hCbB.le) hW1.le)
        (Real.rpow_nonneg (by norm_num) _)) h2α.le)
    exact (mul_le_mul_of_nonneg_right h3
      (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t + 1)).le _)).trans
      (by rw [← mul_assoc]; exact hb2 t)
  · have hl := hli.2 s; rw [Real.rpow_zero, mul_one] at hl; refine lt_of_le_of_lt ?_ hl
    have hT_le : W_norm + 2 * stripSupNorm R v ≤ T_max := by dsimp only [T_max]; linarith
    have hN5_eq : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ = (scaleN τ γ ε₀ s : ℝ) ^ (5 * α₀) := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (Nat.cast_nonneg _)]; push_cast; rfl
    have h1Ks : 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s ≤
        (1 + K_s) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) :=
      one_add_step23KPos_le hτ hα₀_pos hγ hγ1 hε₀ hδ0 s
    have hmid := mul_le_mul (mul_le_mul_of_nonneg_left hT_le (mul_nonneg zero_le_two hCs_sm.le))
      h1Ks (add_nonneg zero_le_one (zero_le_one.trans (le_max_left 1 _)))
      (mul_nonneg (mul_nonneg zero_le_two hCs_sm.le) hT_pos.le)
    exact (mul_le_mul_of_nonneg_right hmid
      (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (s + 1)).le _)).trans_eq
      (by dsimp only [T_max, K_s, R_c, W1]; rw [hN5_eq]; ring)
  · have hds1_eq : deltaSeq γ ε₀ 1 = γ ^ (-29 : ℝ) * (deltaSeq γ ε₀ 0) ^ (30 : ℝ) := by
      rw [deltaSeq_succ, div_pow, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (-29 : ℝ) = 1 - ((30 : ℕ) : ℝ) by norm_num, Real.rpow_sub hγ, Real.rpow_one,
        Real.rpow_natCast]; field_simp [hγ.ne']
    have hδ1_eq : (deltaSeq γ ε₀ 1) ^ (-(2 : ℝ) / 15) =
        γ ^ (4 - (2 : ℝ) / 15) * ((deltaSeq γ ε₀ 0)⁻¹ ^ 2 * (deltaSeq γ ε₀ 0) ^ (-2 : ℝ)) := by
      rw [hneg2, ← Real.rpow_add hd0, hds1_eq, Real.mul_rpow (Real.rpow_nonneg hγ.le _)
        (Real.rpow_nonneg hd0.le _), ← Real.rpow_mul hγ.le, ← Real.rpow_mul hd0.le]
      congr 1 <;> (congr 1; norm_num)
    have h1 : 2 * C_aL * γ ^ ((2 : ℝ) / 15 - 4) < (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right haL1 (Real.rpow_pos_of_pos hd0 (-2 : ℝ))
      rwa [mul_assoc _ ((deltaSeq γ ε₀ 0) ^ (2 : ℝ)), ← Real.rpow_add hd0,
        show (2 : ℝ) + -2 = 0 by norm_num, Real.rpow_zero, mul_one, one_mul] at hmul
    have h2 : 2 * C_aL < γ ^ (4 - (2 : ℝ) / 15) * (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hγ (4 - (2 : ℝ) / 15))
      rw [mul_assoc (2 * C_aL), ← Real.rpow_add hγ,
        show (2 : ℝ) / 15 - 4 + (4 - (2 : ℝ) / 15) = 0 by ring, Real.rpow_zero, mul_one] at hmul
      exact hmul.trans_eq (mul_comm _ _)
    have hBase1 : 2 * C_aL * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 < (deltaSeq γ ε₀ 1) ^ (-(2 : ℝ) / 15) := by
      rw [hδ1_eq]; exact (mul_lt_mul_of_pos_right h2 (sq_pos_of_pos (inv_pos.mpr hd0))).trans_eq
        (by ring)
    rw [show 2 * R_c * (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) =
      2 * C_aL * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 by dsimp only [C_aL, B0]; ring]
    exact hBase1.trans_le (Real.rpow_le_rpow_of_nonpos (deltaSeq_pos hγ hε₀ (s + 1))
      (deltaSeq_antitone hγ hε₀ hδ0 (show 1 ≤ s + 1 by omega)) (by norm_num))

/-- Scale-, energy-, and phase-uniform smallness threshold `ε_bound > 0` establishing
`Step23EpsBounds` whenever `0 < ε₀ ≤ ε_bound` and `γ ≤ 1`. -/
lemma exists_step23_eps_threshold {d : ℕ} {τ γ α₀ α₁ κ₁ W_norm R : ℝ}
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (v : ℂ → ℂ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → γ ≤ 1 →
      Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀ := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  by_cases hγ1 : γ ≤ 1
  · obtain ⟨b, hb, h⟩ := exists_step23_eps_bounds hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ v
    exact ⟨b, hb, fun ε₀ h0 hle _ ↦ h ε₀ h0 hle⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ h ↦ absurd h hγ1⟩

private lemma nonres_phase_inv_le {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ}
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) {t : ℕ} {θ : ℝ} {j : Fin d → ℝ}
    (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t) :
    (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ ≤
    (deltaSeq γ ε₀ t) ^ (-(31 : ℝ) / 15) := by
  have hq := hjQ
  simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or, not_lt] at hq
  have hds := deltaSeq_pos hγ hε₀ t
  have hneg : (deltaSeq γ ε₀ t)⁻¹ = (deltaSeq γ ε₀ t) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hds hq.2) (by positivity))
    (inv_anti₀ hds hq.1) (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (by positivity)).trans_eq
    (by rw [hneg, ← Real.rpow_add hds, ← Real.rpow_add hds]; congr 1; norm_num)

private lemma caseB_patch_green_bounds {R τ γ ε₀ α₁ : ℝ} {v : ℂ → ℂ}
    (hd : 1 ≤ d) (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ}
    {t : ℕ} (ht1 : 1 ≤ t) (hAt : ScalePropA H ω τ γ ε₀ t) (hDt : ScalePropD H R v ω φ ε E γ ε₀ t)
    {θ : ℝ} {j : Fin d → ℝ} (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t)
    (hEt : ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3))) :
    let Bz := (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹
    sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E)) ≤ ENNReal.ofReal Bz ∧
    Bz ≤ (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3) ∧
    (∀ x ∈ omegaTildeBlock H t j, ∀ y ∈ omegaTildeBlock H t j, ‖x - y‖ ≤ zetaTildeSeq H t) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
        ENNReal.ofReal ((zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) := by
  intro Bz
  have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow ht1 hAt
  have hq := hjQ
  simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or, not_lt] at hq
  have hds := deltaSeq_pos hγ hε₀ t
  refine ⟨(hDt.green_zero θ j hjP (ne_of_gt (lt_of_lt_of_le hds hq.2))
      (ne_of_gt (lt_of_lt_of_le hds hq.1))).2.le,
    (nonres_phase_inv_le hγ hε₀ hjP hjQ).trans (Real.rpow_le_rpow_of_exponent_ge hds
      (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 t).le (by norm_num)),
    fun x hx y hy ↦ ?_, fun α hα ↦ (hEt α hα).le⟩
  have hsub : (intToReal x - j) - (intToReal y - j) = intToReal x - intToReal y := by abel
  rw [← norm_intToReal_sub, ← hsub]
  exact hgu.2.2.2.2.2.2 _ (mem_omegaTildeBlock.mp hx) _ (mem_omegaTildeBlock.mp hy)

/-- Scale monotonicity bounds for `zetaSeq`, `(1 + zetaTildeSeq)^α₀`, and `δ_t^{-7/3}` across
`1 ≤ t ≤ m`. -/
lemma mono_scale_cap {τ γ α₀ ε₀ : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ) (hα₀ : 0 < α₀)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {t m : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAm : ScalePropA H ω τ γ ε₀ m) :
    zetaSeq H t ≤ zetaSeq H m ∧
    (1 + zetaTildeSeq H t) ^ α₀ ≤ 4 ^ α₀ * ((scaleN τ γ ε₀ m : ℝ) ^ 5) ^ α₀ ∧
    (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3) ≤ (deltaSeq γ ε₀ m) ^ (-(7 : ℝ) / 3) := by
  refine ⟨zetaSeq_mono_of_propA hd hτ hγ hε₀ hδ0 hN_grow ht1 htm hAt hAm, ?_,
    Real.rpow_le_rpow_of_nonpos (deltaSeq_pos hγ hε₀ m) (deltaSeq_antitone hγ hε₀ hδ0 htm)
      (by norm_num)⟩
  have h1 := one_add_zetaTildeSeq_le hd hτ hγ hε₀ hδ0 hN_grow ht1 hAt
  have h2 : (scaleN τ γ ε₀ t : ℝ) ^ 5 ≤ (scaleN τ γ ε₀ m : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (scaleN_mono_of_five_lt hτ hγ hε₀ hδ0 hN_grow htm)) 5
  have h3 : 1 + zetaTildeSeq H t ≤ 4 * (scaleN τ γ ε₀ m : ℝ) ^ 5 := h1.trans (by linarith)
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by linarith [zetaTildeSeq_nonneg H t]) h3 hα₀.le

/-- Uniform bound by `step23L0` at scale `m` for non-resonant block row `0`-norms at scale
`t ≤ m`. -/
lemma mono_caseB_L0_le {τ γ α₀ ε₀ : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ) (hα₀ : 0 < α₀)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {t m : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAm : ScalePropA H ω τ γ ε₀ m)
    {θ : ℝ} {j : Fin d → ℝ} (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t) :
    (rowsConst d α₀).toReal * ((1 + zetaTildeSeq H t) ^ α₀ *
      ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹)) ≤
      step23L0 d τ γ α₀ ε₀ m := by
  obtain ⟨_, hzt, _⟩ := mono_scale_cap hd hτ hα₀ hγ hε₀ hδ0 hN_grow ht1 htm hAt hAm
  have hBz := (nonres_phase_inv_le hγ hε₀ hjP hjQ).trans (Real.rpow_le_rpow_of_nonpos
    (deltaSeq_pos hγ hε₀ m) (deltaSeq_antitone hγ hε₀ hδ0 htm) (by norm_num))
  have hBz_nn : 0 ≤ (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ t).le _)
      (inv_nonneg.mpr (torusComplexNorm_nonneg _))) (inv_nonneg.mpr (torusComplexNorm_nonneg _))
  dsimp only [step23L0]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hzt hBz hBz_nn (by positivity))
    ENNReal.toReal_nonneg).trans_eq (by ring)

/-- Uniform bound by `zetaSeq H m ^ α * step23KPos d τ γ α₀ α₁ W_norm ε₀ m` for block error row
`α`-norms at scale `t ≤ m`. -/
lemma mono_caseB_Kp_le {τ γ α₀ α₁ W_norm ε₀ : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ) (hα₀ : 0 < α₀)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (hW0 : 0 ≤ W_norm)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {t m : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAm : ScalePropA H ω τ γ ε₀ m)
    {α : ℝ} (hα : 0 < α) :
    (rowsConst d α₀).toReal * (rowBoundConstB α₁ α₀ * W_norm * (zetaSeq H t) ^ α *
      (1 + zetaTildeSeq H t) ^ α₀ * (2 * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3))) ≤
      (zetaSeq H m) ^ α * step23KPos d τ γ α₀ α₁ W_norm ε₀ m := by
  obtain ⟨hζ, hzt, hδ⟩ := mono_scale_cap hd hτ hα₀ hγ hε₀ hδ0 hN_grow ht1 htm hAt hAm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 _)
    (Real.rpow_nonneg (zetaSeq_nonneg H m) α))
  have hCbB := (rowBoundConstB_pos α₁ α₀).le
  have hζα := Real.rpow_le_rpow (zetaSeq_nonneg H t) hζ hα.le
  have h1 := mul_le_mul_of_nonneg_left hζα (mul_nonneg hCbB hW0)
  have h2 := mul_le_mul h1 hzt (Real.rpow_nonneg (by linarith [zetaTildeSeq_nonneg H t]) _)
    (mul_nonneg (mul_nonneg hCbB hW0) (Real.rpow_nonneg (zetaSeq_nonneg H m) _))
  have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_left hδ zero_le_two)
    (mul_nonneg zero_le_two (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ t).le _))
    (mul_nonneg (mul_nonneg (mul_nonneg hCbB hW0) (Real.rpow_nonneg (zetaSeq_nonneg H m) _))
      (by positivity))
  exact (mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg).trans_eq (by ring)

/-- Uniform bound by `zetaSeq H m ^ α * step23LPos d τ γ α₀ ε₀ m` for block inverse row `α`-norms
at scale `t ≤ m`. -/
lemma mono_caseB_Lp_le {τ γ α₀ ε₀ : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ) (hα₀ : 0 < α₀)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ n, 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 < (scaleN τ γ ε₀ (n + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {t m : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hAt : ScalePropA H ω τ γ ε₀ t) (hAm : ScalePropA H ω τ γ ε₀ m)
    {α : ℝ} (hα : 0 < α) :
    (rowsConst d α₀).toReal * ((1 + zetaTildeSeq H t) ^ α₀ *
      (zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) ≤
      (zetaSeq H m) ^ α * step23LPos d τ γ α₀ ε₀ m := by
  obtain ⟨hζ, hzt, hδ⟩ := mono_scale_cap hd hτ hα₀ hγ hε₀ hδ0 hN_grow ht1 htm hAt hAm
  have hζα := Real.rpow_le_rpow (zetaSeq_nonneg H t) hζ hα.le
  have h1 := mul_le_mul hzt hζα (Real.rpow_nonneg (zetaSeq_nonneg H t) _) (by positivity)
  have h2 := mul_le_mul h1 hδ (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ t).le _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (zetaSeq_nonneg H m) _))
  dsimp only [step23LPos]
  exact (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg).trans_eq (by ring)

private lemma caseB_K0_box_le {d : ℕ} {α₀ α₁ W_norm z c r r' del : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₀ : α₀ ≤ α₁) (hW0 : 0 ≤ W_norm) (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : 0 < r')
    (hdel : 0 ≤ del) (hz_nn : 0 ≤ z) (hz_le : z ≤ c * r) :
    (rowsConst d α₀).toReal * (rowBoundConstB α₁ α₀ * W_norm * z ^ α₁ *
      (1 + (1 / 2) * r') ^ (-α₁ + α₀) * del) ≤
    (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm *
      c ^ α₁ * 2 ^ (α₁ - α₀) * (r ^ α₁ * r' ^ (-α₁ + α₀)) * del := by
  have hRc : 0 ≤ (rowsConst d α₀).toReal := ENNReal.toReal_nonneg
  have hCbB := (rowBoundConstB_pos α₁ α₀).le
  have hz_pow : z ^ α₁ ≤ (c * r) ^ α₁ := Real.rpow_le_rpow hz_nn hz_le hα₁
  have hbox := rpow_half_box_le hα₀ hc hr hr'
  have hpre : 0 ≤ (rowsConst d α₀).toReal * (rowBoundConstB α₁ α₀ * W_norm) :=
    mul_nonneg hRc (mul_nonneg hCbB hW0)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hz_pow (by positivity)).trans hbox) hdel) hpre
  linarith

/-- Multiscale inductive context up to scale `m` packaging the Diophantine frequency, hopping norm
bound, uniform smallness `Step23EpsBounds`, and properties `A`, `B`, `D`, and non-resonant block
bounds across `1 ≤ t ≤ m`. -/
structure Step23Ctx {d : ℕ} {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v)
    (hd : 1 ≤ d) (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm)
    (H : ScaleHierarchy d) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε E θ₀ : ℂ) (ε₀ : ℝ) (m : ℕ) : Prop where
  /-- Diophantine frequency assumption on `ω`. -/
  hω : IsDiophantine τ γ ω
  /-- Hopping operator Sobolev norm bound of order `α₁ + α₀`. -/
  hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm
  /-- Positivity of `ε₀`. -/
  hε₀ : 0 < ε₀
  /-- Scale-uniform smallness inequalities at `ε₀`. -/
  hb : Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀
  /-- Perturbation parameter bound `‖ε‖ ≤ ε₀`. -/
  hε : ‖ε‖ ≤ ε₀
  /-- Base complex phase `θ₀ ∈ complexStrip (R / 2)`. -/
  hθ₀ : θ₀ ∈ complexStrip (R / 2)
  /-- Spectral parameter representation `E = v θ₀`. -/
  hE : E = v θ₀
  /-- Geometric block hierarchy property `ScalePropA` across `1 ≤ t ≤ m`. -/
  hA : ∀ t ∈ Finset.Icc 1 m, ScalePropA H ω τ γ ε₀ t
  /-- Resonant block containment property `ScalePropB` across `1 ≤ t ≤ m`. -/
  hB : ∀ t ∈ Finset.Icc 1 m, ScalePropB H ω γ ε₀ t
  /-- Enlarged block `0`-Sobolev Green's function property `ScalePropD` across `1 ≤ t ≤ m`. -/
  hD : ∀ t ∈ Finset.Icc 1 m, ScalePropD H R v ω φ ε E γ ε₀ t
  /-- Non-resonant enlarged block invertibility and `α`-Sobolev bounds across `1 ≤ t ≤ m`. -/
  hE_blk : ∀ t ∈ Finset.Icc 1 m, ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' t, j ∉ QSet H ω γ ε₀ θ' t →
    IsInvertibleOn (omegaTildeBlock H t j : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ' : ℂ) E) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ' : ℂ) E)) <
      ENNReal.ofReal ((zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3))

private lemma sobolevNorm_le_of_rows_inv {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp B C M) {α α₀ cap : ℝ} (hdα₀ : (d : ℝ) < α₀)
    (hrows : ∀ l ∈ B, sobolevNorm (α + α₀) (rowRestrict M l) ≤
      ENNReal.ofReal ((rowsConst d α₀).toReal⁻¹ * cap)) :
    sobolevNorm α M ≤ ENNReal.ofReal cap := by
  have hRc : (rowsConst d α₀).toReal ≠ 0 :=
    (zero_lt_one.trans_le (one_le_rowsConst_toReal d hdα₀)).ne'
  simpa only [mul_inv_cancel_left₀ hRc] using gluing_sobolevNorm_bounds hM hdα₀ hrows

/-- Gluing cover assembly on any `m`-good subset `Λ ⊆ X`: constructs `K_op, L_op ∈ InBlockOp Λ X`
satisfying `L_op ∘L T_X = R_Λ + K_op` with explicit `0`- and `α`-Sobolev bounds. -/
lemma gluing_good_subset_bounds {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} {hv : IsCosineTypePotentialOn R κ₁ κ₂ v}
    {hd : 1 ≤ d} {hτ : 0 < τ} {hdα₀ : (d : ℝ) < α₀} {hα₀ : α₀ < τ} {hα₁ : 2200 * τ < α₁}
    {hγ : 0 < γ} {hγ1 : γ ≤ 1} {hκ₁ : 0 < κ₁} {hW0 : 0 ≤ W_norm}
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ} {m : ℕ}
    (ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ m)
    (hθ0_eq : H.θ_seq 0 = θ₀)
    {θ : ℝ} {Λ X : Finset (Fin d → ℤ)} (hΛX : Λ ⊆ X)
    (hgood : IsGoodAtScale H ω γ ε₀ m θ Λ)
    (hStay : ∀ l ∈ Λ, ∀ q ∈ X, ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ Λ)
    {ζ_cap K0_cap L0_cap K_pos_cap L_pos_cap : ℝ}
    (hK0_A : (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) *
      (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀)) ≤ K0_cap)
    (hK0_B : ∀ t ∈ Finset.Icc 1 m, 1 / 4 ≤ K0_cap)
    (hL0_A : (rowsConst d α₀).toReal *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) ≤ L0_cap)
    (hL0_B : ∀ t ∈ Finset.Icc 1 m, ∀ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t →
      omegaTildeBlock H t j ⊆ Λ → (rowsConst d α₀).toReal * ((1 + zetaTildeSeq H t) ^ α₀ *
        ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹)) ≤ L0_cap)
    (hKp_A : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
        (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)) ≤ ζ_cap ^ α * K_pos_cap)
    (hKp_B : ∀ t ∈ Finset.Icc 1 m, ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (rowBoundConstB α₁ α₀ * W_norm * (zetaSeq H t) ^ α * (1 + zetaTildeSeq H t) ^ α₀ *
        (2 * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3))) ≤ ζ_cap ^ α * K_pos_cap)
    (hLp_A : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) ≤ ζ_cap ^ α * L_pos_cap)
    (hLp_B : ∀ t ∈ Finset.Icc 1 m, ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      ((1 + zetaTildeSeq H t) ^ α₀ * (zetaSeq H t) ^ α *
        (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) ≤ ζ_cap ^ α * L_pos_cap) :
    ∃ K_op L_op : L2Op d,
      InBlockOp (Λ : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op ∧
      InBlockOp (Λ : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op ∧
      L_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E) (X : Set (Fin d → ℤ)) =
        restrictOp (Λ : Set (Fin d → ℤ)) + K_op ∧
      sobolevNorm 0 K_op ≤ ENNReal.ofReal K0_cap ∧
      sobolevNorm 0 L_op ≤ ENNReal.ofReal L0_cap ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ_cap ^ α * K_pos_cap)) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ_cap ^ α * L_pos_cap)) := by
  classical
  obtain ⟨hω, hW, hε₀, hb, hε, hθ₀, hE, hA, hB, hD, hE_blk⟩ := ctx; subst hE
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hε1 : ‖ε‖ ≤ 1 := hε.trans hb.eps_le_one
  have hRc_pos : 0 < (rowsConst d α₀).toReal :=
    zero_lt_one.trans_le (one_le_rowsConst_toReal d hdα₀)
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hθ_mem : (θ : ℂ) ∈ complexStrip (R / 2) := mem_complexStrip.mpr (by simp; linarith)
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hana.continuousOn
        (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
  have hU_ex (l : Fin d → ℤ) (hl : l ∈ Λ) : ∃ U : Finset (Fin d → ℤ),
      l ∈ U ∧ U ⊆ X ∧
      ((U = X.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ X \ U, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 m, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U = omegaTildeBlock H t j ∧ U ⊆ Λ)) := by
    rcases exists_good_patch_of_isGoodAtScale hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow (hb.sep_dio 0)
        (fun t ht ↦ ⟨hA t ht, hB t ht⟩) hΛX hgood hStay hl with
      ⟨hlU, hUX, hzg, hdist⟩ | ⟨t, htm, j, hjP, hjQ, _, hlB, hsubΛ, hsubX⟩
    · exact ⟨X.filter fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2, hlU, hUX,
        Or.inl ⟨rfl, hθ0_eq ▸ hzg, hdist⟩⟩
    · exact ⟨omegaTildeBlock H t j, intBlockOfTemplate_mono (hA t htm).B_sub_Btilde j hlB,
        hsubX, Or.inr ⟨t, htm, j, hjP, hjQ, hlB, rfl, hsubΛ⟩⟩
  let U : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun l ↦
    if hl : l ∈ Λ then Classical.choose (hU_ex l hl) else ∅
  have hU_spec {l : Fin d → ℤ} (hl : l ∈ Λ) :
      l ∈ U l ∧ U l ⊆ X ∧
      ((U l = X.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U l : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ X \ U l, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 m, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U l = omegaTildeBlock H t j ∧ U l ⊆ Λ)) := by
    simpa only [U, hl, ↓reduceDIte] using Classical.choose_spec (hU_ex l hl)
  let T : L2Op d := shiftedOp v ω φ ε (θ : ℂ) (v θ₀)
  let K_op : L2Op d := gluingKOp Λ X U φ ε T; let L_op : L2Op d := gluingLOp Λ U T
  have hzm : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ *
      (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2 := by
    have hc := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
    have h1 : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤
        2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_right h1 hW0).trans hb.zeroGood_small
  have hU_inv : ∀ l ∈ Λ, IsInvertibleOn (U l : Set (Fin d → ℤ)) T := fun l hl ↦ by
    rcases (hU_spec hl).2.2 with ⟨_, hU_zg, _⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · exact (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
        (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).1
    · rw [hU_eq]; exact (hE_blk t htm θ j hjP hjQ).1
  have hB0 : 0 ≤ zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by
    have := (zeroGoodConst_pos (α₁ + α₀)).le; positivity
  have hN1_nn : 0 ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 := by positivity
  have hrowA {l : Fin d → ℤ} (hl : l ∈ Λ)
      (hU_zg : zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U l : Set (Fin d → ℤ)))
      (hU_dist : ∀ l' ∈ X \ U l, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) :=
    gluing_row_bounds_zeroGood (U := U) (ε := ε) (T := T) hα₀_pos (by linarith) hW0 hB0 hN1_nn
      hW hl (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
        (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).2 hU_dist
  have hrowB {l : Fin d → ℤ} (hl : l ∈ Λ) {t : ℕ} (htm : t ∈ Finset.Icc 1 m) {j : Fin d → ℝ}
      (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t)
      (hU_eq : U l = omegaTildeBlock H t j) {r_in : ℝ} (hr : 0 ≤ r_in)
      (hdist : ∀ l' ∈ X \ U l, r_in ≤ ‖l - l'‖) := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htm).1
    have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow ht1 (hA t htm)
    obtain ⟨hg0, hBz_le, hdiam, hgα⟩ := caseB_patch_green_bounds hd hτ hγ hγ1 hε₀ hδ0 hb.N_grow
      ht1 (hA t htm) (hD t htm) hjP hjQ ((hE_blk t htm θ j hjP hjQ).2)
    have hBz_nn : 0 ≤ (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ t).le _)
        (inv_nonneg.mpr (torusComplexNorm_nonneg _))) (inv_nonneg.mpr (torusComplexNorm_nonneg _))
    exact And.intro hBz_le (gluing_row_bounds_block (U := U) (T := T)
      (B_pos := (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) hα₀_pos (by linarith) hε1
      hW0 hgu.2.1 (zetaTildeSeq_nonneg H _) hr hBz_nn
      (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ t).le _) hW hl
      (by simpa [hU_eq] using hdiam) hdist
      (by simpa [hU_eq] using hg0) (by simpa [hU_eq] using hgα))
  refine ⟨K_op, L_op, inBlockOp_gluingKOp Λ X U φ ε T,
    inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T,
    gluing_L_comp_T_eq hΛX (fun l hl ↦ (hU_spec hl).1) (fun l hl ↦ (hU_spec hl).2.1) hvbdd hU_inv,
    sobolevNorm_le_of_rows_inv (inBlockOp_gluingKOp Λ X U φ ε T) hdα₀ (fun l hl ↦ ?_),
    sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hdα₀ (fun l hl ↦ ?_),
    fun α hα ↦ sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingKOp Λ X U φ ε T) hdα₀ (fun l hl ↦ ?_),
    fun α hα ↦ sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hdα₀ (fun l hl ↦ ?_)⟩
  · have hl' := Finset.mem_coe.mp hl; rw [zero_add]
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, hlB, hU_eq, _⟩
    · refine (hrowA hl' hU_zg hU_dist).1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hc := (rowBoundConstA_pos α₁ α₀).le
      exact (mul_le_mul_of_nonneg_left (by gcongr) hRc_pos.le).trans hK0_A
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp htm).1)
      have hAt := hA (t' + 1) htm
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 t'
      · obtain ⟨_, hz2, _, _, hdist⟩ :=
          block_geom_c2 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt hc2
        refine ((hrowB hl' htm hjP hjQ hU_eq (r_in := (1 / 2) * (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 5)
          (by positivity) fun x hx ↦ hdist θ j hjP l hlB x
          (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2)).2.1).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (caseB_K0_box_le (c := 201) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 3)
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 5)
          (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t' + 1)).le _)
          (zetaSeq_nonneg H _) hz2).trans ((hb.caseB_c2_small t').trans (hK0_B (t' + 1) htm))
      · obtain ⟨_, hz2, _, _, hdist⟩ := block_geom_c1 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt
          ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 t').mp hc2)
        refine ((hrowB hl' htm hjP hjQ hU_eq (r_in := (1 / 2) * (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 3)
          (by positivity) fun x hx ↦ hdist θ j hjP l hlB x
          (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2)).2.1).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (caseB_K0_box_le (c := 11 / 5) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ))
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 3)
          (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t' + 1)).le _)
          (zetaSeq_nonneg H _) hz2).trans ((hb.caseB_c1_small t').trans (hK0_B (t' + 1) htm))
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, hU_sub⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.2 0 ⟨le_rfl, hα₁_pos.le⟩).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hL0_A
    · rw [zero_add]
      refine ((hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _).2.2.2.1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hL0_B t htm j hjP hjQ (hU_eq ▸ hU_sub)
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.1 α ⟨hα.1.le, hα.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hc := (rowBoundConstA_pos α₁ α₀).le
      exact (mul_le_mul_of_nonneg_left (by gcongr) hRc_pos.le).trans (hKp_A α hα)
    · obtain ⟨hBz_le, hrb⟩ := hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _
      refine (hrb.2.1 α hα).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hCbB := (rowBoundConstB_pos α₁ α₀).le
      have hfac : 0 ≤ rowBoundConstB α₁ α₀ * W_norm * (zetaSeq H t) ^ α *
          (1 + zetaTildeSeq H t) ^ α₀ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCbB hW0) (Real.rpow_nonneg (zetaSeq_nonneg H t) _))
          (Real.rpow_nonneg (by linarith [zetaTildeSeq_nonneg H t]) _)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hfac)
        hRc_pos.le).trans (hKp_B t htm α hα)
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.2 α ⟨hα.1.le, hα.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hLp_A α hα
    · refine ((hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _).2.2.2.2 α hα).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hLp_B t htm α hα

end GluingCoverAssembly

end Papers.arxiv_2408_01913
