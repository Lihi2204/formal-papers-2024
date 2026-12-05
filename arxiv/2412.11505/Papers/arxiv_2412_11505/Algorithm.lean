module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The Fast Reflected Forward-Backward Algorithm

Formalization of the Fast Reflected Forward-Backward (Fast RFB) algorithm for solving monotone
inclusions $0 \in M(z) + F(z)$ in a real Hilbert space, where $M$ is maximally monotone and $F$
is single-valued, monotone, and $L$-Lipschitz continuous, together with its equivalent
dual-inclusion formulation, auxiliary sequence $v_k$, Lipschitz error estimate, and second-order
difference identity.

## Main declarations

- `Papers.arxiv_2412_11505.FastRFBParams`: admissible parameter tuple $(\alpha, c, \gamma, L)$
  with positivity, ordering, and step-size bounds.
- `Papers.arxiv_2412_11505.fastRFBQuad`, `fastRFB_z`, `fastRFB_y`, `fastRFB_w`: recursive state
  tuple and iterate sequences $(z_k, y_k, w_k)_{k \ge 0}$.
- `Papers.arxiv_2412_11505.fastRFB_xi`, `fastRFB_xi_mem`, `fastRFB_eq_of_xi_scheme`,
  `fastRFB_scheme_iff`: inclusion witnesses $\xi_k \in M(z_k)$ and the equivalent
  dual-inclusion iterative formulation.
- `Papers.arxiv_2412_11505.fastRFB_v`, `fastRFB_w_eq_v`, `fastRFB_z_succ_eq_v`,
  `fastRFB_lip_bound`, `fastRFB_lip_bound_of_lipschitzWith`, `fastRFB_diff_z_eq`: auxiliary
  sequence $v_k = F(w_{k-1}) + \xi_k$, simplified update identities, Lipschitz bound, and
  difference identity.

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- `\label{algo:im}`, `\label{algo:z-y}` (Algorithm 1): `FastRFBParams`, `fastRFBQuad`,
  `fastRFB_z`, `fastRFB_y`, `fastRFB_w`, `fastRFB_z_zero`, `fastRFB_y_zero`, `fastRFB_w_zero`,
  `fastRFB_z_one`, `fastRFB_y_eq`, `fastRFB_w_eq`, `fastRFB_z_succ_eq`.
- `\label{rmk:sub}`, `\label{ouralg1}`
  (Proposition 2.1): `fastRFB_xi`, `fastRFB_xi_mem`, `fastRFB_y_eq_xi`, `fastRFB_w_eq_sub_xi`,
  `fastRFB_w_eq_xi`, `fastRFB_z_succ_resolvent_xi`, `fastRFB_xi_succ_eq`,
  `fastRFB_eq_of_xi_scheme`, `fastRFB_scheme_iff`.
- `\label{eq:vk}`, `\label{algo:im:z}`: `fastRFB_v`, `fastRFB_v_eq`, `fastRFB_w_eq_v`,
  `fastRFB_z_succ_eq_v`.
- `\label{split:Lip}`: `fastRFB_lip_norm_sub_eq`, `fastRFB_norm_z_succ_sub_w`,
  `fastRFB_lip_bound_mul_gamma_L`, `fastRFB_lip_bound_half`, `fastRFB_lip_bound`,
  `fastRFB_lip_bound_of_lipschitzWith`.
- `\label{split:d-u}`: `fastRFB_diff_z_eq`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2412_11505

/-! ### Algorithm Parameters -/

/-- Parameter configuration for the Fast Reflected Forward-Backward algorithm:
$\alpha > 2$, $\alpha / 2 < c < \alpha - 1$, $L > 0$, and $0 < \gamma < 1 / (2 L)$. -/
@[ext]
structure FastRFBParams where
  /-- Inertial momentum parameter $\alpha > 2$. -/
  alpha : ℝ
  /-- Correction parameter $c \in (\alpha / 2, \alpha - 1)$. -/
  c : ℝ
  /-- Step size $\gamma \in (0, 1 / (2 L))$. -/
  gamma : ℝ
  /-- Lipschitz constant $L > 0$ of the single-valued operator. -/
  L : ℝ
  /-- Condition $\alpha > 2$. -/
  alpha_gt_two : 2 < alpha
  /-- Condition $\alpha / 2 < c$. -/
  c_gt : alpha / 2 < c
  /-- Condition $c < \alpha - 1$. -/
  c_lt : c < alpha - 1
  /-- Positivity of the Lipschitz constant $L > 0$. -/
  L_pos : 0 < L
  /-- Positivity of the step size $\gamma > 0$. -/
  gamma_pos : 0 < gamma
  /-- Step-size upper bound $\gamma < 1 / (2 L)$. -/
  gamma_lt : gamma < 1 / (2 * L)

namespace FastRFBParams

/-- Strict lower bound `2 < p.alpha`. -/
theorem two_lt_alpha (p : FastRFBParams) : 2 < p.alpha := p.alpha_gt_two

/-- Positivity `0 < p.alpha`. -/
theorem alpha_pos (p : FastRFBParams) : 0 < p.alpha := by linarith [p.alpha_gt_two]

/-- Nonvanishing `p.alpha ≠ 0`. -/
theorem alpha_ne_zero (p : FastRFBParams) : p.alpha ≠ 0 := p.alpha_pos.ne'

/-- Strict lower bound `1 < p.c`. -/
theorem one_lt_c (p : FastRFBParams) : 1 < p.c := by linarith [p.alpha_gt_two, p.c_gt]

/-- Positivity `0 < p.c`. -/
theorem c_pos (p : FastRFBParams) : 0 < p.c := by linarith [p.one_lt_c]

/-- Nonvanishing `p.c ≠ 0`. -/
theorem c_ne_zero (p : FastRFBParams) : p.c ≠ 0 := p.c_pos.ne'

/-- Strict lower bound `1 < p.alpha - p.c`. -/
theorem one_lt_alpha_sub_c (p : FastRFBParams) : 1 < p.alpha - p.c := by linarith [p.c_lt]

/-- Positivity `0 < p.alpha - p.c`. -/
theorem alpha_sub_c_pos (p : FastRFBParams) : 0 < p.alpha - p.c := by linarith [p.c_lt]

/-- Positivity `0 < p.alpha - 1 - p.c`. -/
theorem alpha_sub_one_sub_c_pos (p : FastRFBParams) : 0 < p.alpha - 1 - p.c := by
  linarith [p.c_lt]

/-- Positivity `0 < 2 * p.c - p.alpha`. -/
theorem two_mul_c_sub_alpha_pos (p : FastRFBParams) : 0 < 2 * p.c - p.alpha := by
  linarith [p.c_gt]

/-- Positivity `0 < p.c - 1`. -/
theorem c_sub_one_pos (p : FastRFBParams) : 0 < p.c - 1 := by linarith [p.one_lt_c]

/-- Positivity `0 < p.alpha - 1`. -/
theorem alpha_sub_one_pos (p : FastRFBParams) : 0 < p.alpha - 1 := by linarith [p.alpha_gt_two]

/-- Positivity `0 < p.alpha - 2`. -/
theorem alpha_sub_two_pos (p : FastRFBParams) : 0 < p.alpha - 2 := by linarith [p.alpha_gt_two]

/-- Positivity `0 < 4 * p.c - p.alpha`. -/
theorem four_mul_c_sub_alpha_pos (p : FastRFBParams) : 0 < 4 * p.c - p.alpha := by
  linarith [p.alpha_gt_two, p.c_gt]

/-- Parameter interval admissibility `1 + p.alpha / (4 * p.c - p.alpha) < 2`. -/
theorem one_add_alpha_div_lt_two (p : FastRFBParams) :
    1 + p.alpha / (4 * p.c - p.alpha) < 2 := by
  have hden : 0 < 4 * p.c - p.alpha := p.four_mul_c_sub_alpha_pos
  have hnum : p.alpha < 4 * p.c - p.alpha := by linarith [p.c_gt]
  linarith [(div_lt_one hden).mpr hnum]

/-- Nonvanishing `p.gamma ≠ 0`. -/
theorem gamma_ne_zero (p : FastRFBParams) : p.gamma ≠ 0 := p.gamma_pos.ne'

/-- Nonvanishing `p.L ≠ 0`. -/
theorem L_ne_zero (p : FastRFBParams) : p.L ≠ 0 := p.L_pos.ne'

/-- Step-size product bound `2 * p.gamma * p.L < 1`. -/
theorem two_mul_gamma_mul_L_lt_one (p : FastRFBParams) : 2 * p.gamma * p.L < 1 := by
  have h := (lt_div_iff₀ (mul_pos two_pos p.L_pos)).mp p.gamma_lt
  linarith

/-- Step-size product bound `p.gamma * p.L < 1 / 2`. -/
theorem gamma_mul_L_lt_half (p : FastRFBParams) : p.gamma * p.L < 1 / 2 := by
  linarith [p.two_mul_gamma_mul_L_lt_one]

/-- Positivity `0 < p.gamma * p.L`. -/
theorem gamma_mul_L_pos (p : FastRFBParams) : 0 < p.gamma * p.L :=
  mul_pos p.gamma_pos p.L_pos

/-- Upper bound `p.gamma * p.L ≤ 1`. -/
theorem gamma_mul_L_le_one (p : FastRFBParams) : p.gamma * p.L ≤ 1 := by
  linarith [p.gamma_mul_L_lt_half]

/-- Positivity `0 < 1 - 2 * p.gamma * p.L`. -/
theorem one_sub_two_mul_gamma_mul_L_pos (p : FastRFBParams) : 0 < 1 - 2 * p.gamma * p.L := by
  linarith [p.two_mul_gamma_mul_L_lt_one]

/-- Positivity `0 < (k : ℝ) + p.alpha` for every `k : ℕ`. -/
theorem k_add_alpha_pos (p : FastRFBParams) (k : ℕ) : 0 < (k : ℝ) + p.alpha := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith [p.alpha_pos]

/-- Nonvanishing `(k : ℝ) + p.alpha ≠ 0` for every `k : ℕ`. -/
theorem k_add_alpha_ne_zero (p : FastRFBParams) (k : ℕ) : (k : ℝ) + p.alpha ≠ 0 :=
  (p.k_add_alpha_pos k).ne'

/-- Nonnegative real representation of the Lipschitz constant `p.L`. -/
def Lnn (p : FastRFBParams) : ℝ≥0 := ⟨p.L, p.L_pos.le⟩

/-- Coercion of `p.Lnn` to `ℝ` equals `p.L`. -/
@[simp] theorem coe_Lnn (p : FastRFBParams) : (p.Lnn : ℝ) = p.L := rfl

/-- Canonical admissible parameter configuration witnessing joint consistency of the bounds. -/
noncomputable instance : Inhabited FastRFBParams where
  default :=
    { alpha := 3
      c := 7 / 4
      gamma := 1 / 4
      L := 1
      alpha_gt_two := by norm_num
      c_gt := by norm_num
      c_lt := by norm_num
      L_pos := by norm_num
      gamma_pos := by norm_num
      gamma_lt := by norm_num }

end FastRFBParams

/-! ### Algorithm Iterates -/

section Iterates

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Recursive 4-tuple `(z_{k+1}, z_k, y_k, w_k)` generating the iterates of the Fast RFB
algorithm from initial points `z₀ y₀ w₀ : H`. -/
noncomputable def fastRFBQuad (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) : ℕ → H × H × H × H
  | 0 => (MonotoneOperator.resolvent M p.gamma (y₀ - p.gamma • F w₀), z₀, y₀, w₀)
  | k + 1 =>
    let prev := fastRFBQuad M F p z₀ y₀ w₀ k
    let zCurr := prev.1
    let zPrev := prev.2.1
    let yPrev := prev.2.2.1
    let n : ℝ := ((k + 1 : ℕ) : ℝ)
    let yCurr := zCurr + (1 - p.alpha / (n + p.alpha)) • (zCurr - zPrev) +
      (1 - p.c / (n + p.alpha)) • (yPrev - zCurr)
    let wCurr := zCurr + (yCurr - yPrev)
    let zNext := MonotoneOperator.resolvent M p.gamma (yCurr - p.gamma • F wCurr)
    (zNext, zCurr, yCurr, wCurr)

/-- Base case of `fastRFBQuad` at index `0`. -/
theorem fastRFBQuad_zero (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFBQuad M F p z₀ y₀ w₀ 0 =
      (MonotoneOperator.resolvent M p.gamma (y₀ - p.gamma • F w₀), z₀, y₀, w₀) := rfl

/-- Primary iterate sequence `(z_k)_{k ≥ 0}` of the Fast RFB algorithm. -/
noncomputable def fastRFB_z (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => (fastRFBQuad M F p z₀ y₀ w₀ k).1

/-- Extrapolated sequence `(y_k)_{k ≥ 0}` of the Fast RFB algorithm. -/
noncomputable def fastRFB_y (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) : H :=
  (fastRFBQuad M F p z₀ y₀ w₀ k).2.2.1

/-- Reflected evaluation sequence `(w_k)_{k ≥ 0}` of the Fast RFB algorithm. -/
noncomputable def fastRFB_w (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) : H :=
  (fastRFBQuad M F p z₀ y₀ w₀ k).2.2.2

/-- Initial value `z_0 = z₀`. -/
@[simp] theorem fastRFB_z_zero (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFB_z M F p z₀ y₀ w₀ 0 = z₀ := rfl

/-- Initial value `y_0 = y₀`. -/
@[simp] theorem fastRFB_y_zero (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFB_y M F p z₀ y₀ w₀ 0 = y₀ := rfl

/-- Initial value `w_0 = w₀`. -/
@[simp] theorem fastRFB_w_zero (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFB_w M F p z₀ y₀ w₀ 0 = w₀ := rfl

/-- First resolvent step `z_1 = J_{γ M}(y₀ - γ F(w₀))`. -/
@[simp] theorem fastRFB_z_one (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFB_z M F p z₀ y₀ w₀ 1 =
      MonotoneOperator.resolvent M p.gamma (y₀ - p.gamma • F w₀) := rfl

private theorem fastRFBQuad_snd_fst (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    (fastRFBQuad M F p z₀ y₀ w₀ k).2.1 = fastRFB_z M F p z₀ y₀ w₀ k := by
  cases k <;> rfl

/-- Successor identity for `y_{k+1}` for all `k : ℕ`. -/
theorem fastRFB_y_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_y M F p z₀ y₀ w₀ (k + 1) =
      fastRFB_z M F p z₀ y₀ w₀ (k + 1) +
        (1 - p.alpha / (((k + 1 : ℕ) : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k) +
        (1 - p.c / (((k + 1 : ℕ) : ℝ) + p.alpha)) •
          (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) := by
  change (fastRFBQuad M F p z₀ y₀ w₀ (k + 1)).2.2.1 = _
  rw [fastRFBQuad, fastRFBQuad_snd_fst]
  rfl

/-- Update identity for `y_k` for all `k ≥ 1`. -/
theorem fastRFB_y_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_y M F p z₀ y₀ w₀ k =
      fastRFB_z M F p z₀ y₀ w₀ k +
        (1 - p.alpha / ((k : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (1 - p.c / ((k : ℝ) + p.alpha)) •
          (fastRFB_y M F p z₀ y₀ w₀ (k - 1) - fastRFB_z M F p z₀ y₀ w₀ k) := by
  cases k with
  | zero => contradiction
  | succ m => simpa using fastRFB_y_succ M F p z₀ y₀ w₀ m

/-- Successor identity for `w_{k+1}` for all `k : ℕ`. -/
theorem fastRFB_w_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_w M F p z₀ y₀ w₀ (k + 1) =
      fastRFB_z M F p z₀ y₀ w₀ (k + 1) +
        (fastRFB_y M F p z₀ y₀ w₀ (k + 1) - fastRFB_y M F p z₀ y₀ w₀ k) :=
  rfl

/-- Update identity for `w_k` for all `k ≥ 1`. -/
theorem fastRFB_w_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_w M F p z₀ y₀ w₀ k =
      fastRFB_z M F p z₀ y₀ w₀ k +
        (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_y M F p z₀ y₀ w₀ (k - 1)) := by
  cases k with
  | zero => contradiction
  | succ m => exact fastRFB_w_succ M F p z₀ y₀ w₀ m

/-- Resolvent update identity `z_{k+1} = J_{γ M}(y_k - γ F(w_k))` for all `k : ℕ`. -/
theorem fastRFB_z_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
      MonotoneOperator.resolvent M p.gamma
        (fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k)) := by
  cases k <;> rfl

/-- Resolvent update identity `z_{k+1} = J_{γ M}(y_k - γ F(w_k))` for `k ≥ 1`. -/
theorem fastRFB_z_succ_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (_ : 1 ≤ k) :
    fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
      MonotoneOperator.resolvent M p.gamma
        (fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k)) :=
  fastRFB_z_succ M F p z₀ y₀ w₀ k

/-! ### Dual-Inclusion Formulation -/

/-- Dual selection sequence `ξ_k = γ⁻¹ (y_{k-1} - z_k) - F(w_{k-1})` for `k ≥ 1` (and `0` at
`k = 0`). -/
noncomputable def fastRFB_xi (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 =>
    p.gamma⁻¹ • (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
      F (fastRFB_w M F p z₀ y₀ w₀ k)

/-- Initial dual selection `ξ_1 = γ⁻¹ (y₀ - z_1) - F(w₀)`. -/
theorem fastRFB_xi_one (M : H → Set H) (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) :
    fastRFB_xi M F p z₀ y₀ w₀ 1 =
      p.gamma⁻¹ • (y₀ - fastRFB_z M F p z₀ y₀ w₀ 1) - F w₀ := rfl

/-- Successor formula for `ξ_{k+1}`. -/
theorem fastRFB_xi_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_xi M F p z₀ y₀ w₀ (k + 1) =
      p.gamma⁻¹ • (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        F (fastRFB_w M F p z₀ y₀ w₀ k) := rfl

/-- Formula for `ξ_k` for all `k ≥ 1`. -/
theorem fastRFB_xi_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_xi M F p z₀ y₀ w₀ k =
      p.gamma⁻¹ • (fastRFB_y M F p z₀ y₀ w₀ (k - 1) - fastRFB_z M F p z₀ y₀ w₀ k) -
        F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)) := by
  cases k with
  | zero => contradiction
  | succ m => rfl

/-- Relation `γ (ξ_k + F(w_{k-1})) = y_{k-1} - z_k` for all `k ≥ 1`. -/
theorem fastRFB_gamma_smul_xi_add_F (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) =
      fastRFB_y M F p z₀ y₀ w₀ (k - 1) - fastRFB_z M F p z₀ y₀ w₀ k := by
  rw [fastRFB_xi_eq M F p z₀ y₀ w₀ hk, sub_add_cancel, smul_inv_smul₀ p.gamma_ne_zero]

/-- Rewriting `y_k` in terms of `ξ_k + F(w_{k-1})` for `k ≥ 1`. -/
theorem fastRFB_y_eq_xi (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_y M F p z₀ y₀ w₀ k =
      fastRFB_z M F p z₀ y₀ w₀ k +
        (1 - p.alpha / ((k : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
        (1 - p.c / ((k : ℝ) + p.alpha)) •
          (p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)))) := by
  rw [fastRFB_y_eq M F p z₀ y₀ w₀ hk, fastRFB_gamma_smul_xi_add_F M F p z₀ y₀ w₀ hk]

/-- Rewriting `w_k = y_k - γ (ξ_k + F(w_{k-1}))` for `k ≥ 1`. -/
theorem fastRFB_w_eq_sub_xi (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_w M F p z₀ y₀ w₀ k =
      fastRFB_y M F p z₀ y₀ w₀ k -
        p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) := by
  rw [fastRFB_w_eq M F p z₀ y₀ w₀ hk, fastRFB_gamma_smul_xi_add_F M F p z₀ y₀ w₀ hk]
  abel

/-- First update identity of the dual-inclusion scheme for `w_k` (`k ≥ 1`). -/
theorem fastRFB_w_eq_xi (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_w M F p z₀ y₀ w₀ k =
      fastRFB_z M F p z₀ y₀ w₀ k +
        (1 - p.alpha / ((k : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) -
        ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) •
          (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) := by
  rw [fastRFB_w_eq_sub_xi M F p z₀ y₀ w₀ hk, fastRFB_y_eq_xi M F p z₀ y₀ w₀ hk]
  rw [sub_smul (1 : ℝ) (p.c / ((k : ℝ) + p.alpha)), one_smul, mul_smul]
  abel

/-- Second update identity of the dual-inclusion scheme for `z_{k+1}` (`k ≥ 1`). -/
theorem fastRFB_z_succ_resolvent_xi (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
      MonotoneOperator.resolvent M p.gamma
        (fastRFB_w M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k) +
          p.gamma • (F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)) + fastRFB_xi M F p z₀ y₀ w₀ k)) := by
  rw [fastRFB_z_succ M F p z₀ y₀ w₀ k]
  congr 1
  calc
    fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k)
        = (fastRFB_y M F p z₀ y₀ w₀ k -
            p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)))) -
          p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k) +
          p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) := by
      abel
    _ = _ := by
      rw [← fastRFB_w_eq_sub_xi M F p z₀ y₀ w₀ hk, add_comm (fastRFB_xi M F p z₀ y₀ w₀ k)]

/-- Third update identity of the dual-inclusion scheme for `ξ_{k+1}` (`k ≥ 1`). -/
theorem fastRFB_xi_succ_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_xi M F p z₀ y₀ w₀ (k + 1) =
      p.gamma⁻¹ • (fastRFB_w M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        F (fastRFB_w M F p z₀ y₀ w₀ k) + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)) +
        fastRFB_xi M F p z₀ y₀ w₀ k := by
  rw [fastRFB_xi_succ, fastRFB_w_eq_sub_xi M F p z₀ y₀ w₀ hk]
  have hinv :
      p.gamma⁻¹ •
          (fastRFB_y M F p z₀ y₀ w₀ k -
              p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) -
              fastRFB_z M F p z₀ y₀ w₀ (k + 1)) =
        p.gamma⁻¹ • (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
          (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) := by
    rw [show fastRFB_y M F p z₀ y₀ w₀ k -
          p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) -
          fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
        (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
          p.gamma • (fastRFB_xi M F p z₀ y₀ w₀ k + F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))) by abel,
      smul_sub, inv_smul_smul₀ p.gamma_ne_zero]
  rw [hinv]
  abel

/-- Uniqueness / converse direction of the dual-inclusion equivalence: any triple of sequences
`(z', w', ξ')` satisfying the dual-inclusion recurrences and initial values agrees with
`(fastRFB_z, fastRFB_w, fastRFB_xi)`. -/
theorem fastRFB_eq_of_xi_scheme (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {z' w' xi' : ℕ → H}
    (hz0 : z' 0 = z₀) (hw0 : w' 0 = w₀)
    (hz1 : z' 1 = MonotoneOperator.resolvent M p.gamma (y₀ - p.gamma • F w₀))
    (hxi1 : xi' 1 = p.gamma⁻¹ • (y₀ - z' 1) - F w₀)
    (hw_rec : ∀ k, 1 ≤ k →
      w' k = z' k + (1 - p.alpha / ((k : ℝ) + p.alpha)) • (z' k - z' (k - 1)) -
        ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) • (xi' k + F (w' (k - 1))))
    (hz_rec : ∀ k, 1 ≤ k →
      z' (k + 1) = MonotoneOperator.resolvent M p.gamma
        (w' k - p.gamma • F (w' k) + p.gamma • (F (w' (k - 1)) + xi' k)))
    (hxi_rec : ∀ k, 1 ≤ k →
      xi' (k + 1) = p.gamma⁻¹ • (w' k - z' (k + 1)) - F (w' k) + F (w' (k - 1)) + xi' k) :
    (∀ k, z' k = fastRFB_z M F p z₀ y₀ w₀ k) ∧
      (∀ k, w' k = fastRFB_w M F p z₀ y₀ w₀ k) ∧
      (∀ k, 1 ≤ k → xi' k = fastRFB_xi M F p z₀ y₀ w₀ k) := by
  have hmain : ∀ k : ℕ,
      z' k = fastRFB_z M F p z₀ y₀ w₀ k ∧
        z' (k + 1) = fastRFB_z M F p z₀ y₀ w₀ (k + 1) ∧
        w' k = fastRFB_w M F p z₀ y₀ w₀ k ∧
        xi' (k + 1) = fastRFB_xi M F p z₀ y₀ w₀ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hz0, hz1, hw0, ?_⟩
      rw [hxi1, hz1, fastRFB_xi_one, fastRFB_z_one]
    | succ k ih =>
      rcases ih with ⟨hzk, hzk1, hwk, hxik1⟩
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hw_next : w' (k + 1) = fastRFB_w M F p z₀ y₀ w₀ (k + 1) := by
        rw [hw_rec (k + 1) hk1, Nat.succ_sub_one, hzk, hzk1, hwk, hxik1,
          fastRFB_w_eq_xi M F p z₀ y₀ w₀ hk1, Nat.succ_sub_one]
      have hz_next : z' (k + 2) = fastRFB_z M F p z₀ y₀ w₀ (k + 2) := by
        rw [hz_rec (k + 1) hk1, Nat.succ_sub_one, hw_next, hwk, hxik1,
          fastRFB_z_succ_resolvent_xi M F p z₀ y₀ w₀ hk1, Nat.succ_sub_one]
      have hxi_next : xi' (k + 2) = fastRFB_xi M F p z₀ y₀ w₀ (k + 2) := by
        rw [hxi_rec (k + 1) hk1, Nat.succ_sub_one, hw_next, hz_next, hwk, hxik1,
          fastRFB_xi_succ_eq M F p z₀ y₀ w₀ hk1, Nat.succ_sub_one]
      exact ⟨hzk1, hz_next, hw_next, hxi_next⟩
  refine ⟨fun k ↦ (hmain k).1, fun k ↦ (hmain k).2.2.1, fun k hk ↦ ?_⟩
  cases k with
  | zero => contradiction
  | succ m => exact (hmain m).2.2.2

/-- Bidirectional equivalence between the primal `(z, y, w)` Fast RFB iterates and the
dual-inclusion scheme `(z', w', ξ')`. -/
theorem fastRFB_scheme_iff (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (z' w' xi' : ℕ → H) :
    (z' 0 = z₀ ∧ w' 0 = w₀ ∧
      z' 1 = MonotoneOperator.resolvent M p.gamma (y₀ - p.gamma • F w₀) ∧
      xi' 1 = p.gamma⁻¹ • (y₀ - z' 1) - F w₀ ∧
      (∀ k, 1 ≤ k →
        w' k = z' k + (1 - p.alpha / ((k : ℝ) + p.alpha)) • (z' k - z' (k - 1)) -
          ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) • (xi' k + F (w' (k - 1)))) ∧
      (∀ k, 1 ≤ k →
        z' (k + 1) = MonotoneOperator.resolvent M p.gamma
          (w' k - p.gamma • F (w' k) + p.gamma • (F (w' (k - 1)) + xi' k))) ∧
      (∀ k, 1 ≤ k →
        xi' (k + 1) =
          p.gamma⁻¹ • (w' k - z' (k + 1)) - F (w' k) + F (w' (k - 1)) + xi' k)) ↔
    ((∀ k, z' k = fastRFB_z M F p z₀ y₀ w₀ k) ∧
      (∀ k, w' k = fastRFB_w M F p z₀ y₀ w₀ k) ∧
      (∀ k, 1 ≤ k → xi' k = fastRFB_xi M F p z₀ y₀ w₀ k)) := by
  constructor
  · rintro ⟨hz0, hw0, hz1, hxi1, hw_rec, hz_rec, hxi_rec⟩
    exact fastRFB_eq_of_xi_scheme M F p z₀ y₀ w₀ hz0 hw0 hz1 hxi1 hw_rec hz_rec hxi_rec
  · rintro ⟨hz_eq, hw_eq, hxi_eq⟩
    refine ⟨by simp [hz_eq 0], by simp [hw_eq 0], by simp [hz_eq 1], ?_, ?_, ?_, ?_⟩
    · rw [hxi_eq 1 le_rfl, hz_eq 1, fastRFB_xi_one]
    · intro k hk
      rw [hw_eq k, hz_eq k, hz_eq (k - 1), hxi_eq k hk, hw_eq (k - 1),
        fastRFB_w_eq_xi M F p z₀ y₀ w₀ hk]
    · intro k hk
      rw [hz_eq (k + 1), hw_eq k, hw_eq (k - 1), hxi_eq k hk,
        fastRFB_z_succ_resolvent_xi M F p z₀ y₀ w₀ hk]
    · intro k hk
      rw [hxi_eq (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), hw_eq k, hz_eq (k + 1),
        hw_eq (k - 1), hxi_eq k hk, fastRFB_xi_succ_eq M F p z₀ y₀ w₀ hk]

/-! ### Auxiliary Sequence `v_k` and Algebraic Identities -/

/-- Auxiliary sequence `v_k = F(w_{k-1}) + ξ_k` for `k ≥ 1` (and `0` at `k = 0`). -/
noncomputable def fastRFB_v (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1)

/-- Successor formula `v_{k+1} = F(w_k) + ξ_{k+1}` for all `k : ℕ`. -/
theorem fastRFB_v_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_v M F p z₀ y₀ w₀ (k + 1) =
      F (fastRFB_w M F p z₀ y₀ w₀ k) + fastRFB_xi M F p z₀ y₀ w₀ (k + 1) := rfl

/-- Formula `v_k = F(w_{k-1}) + ξ_k` for all `k ≥ 1`. -/
theorem fastRFB_v_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_v M F p z₀ y₀ w₀ k =
      F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)) + fastRFB_xi M F p z₀ y₀ w₀ k := by
  cases k with
  | zero => contradiction
  | succ m => rfl

/-- Expression `v_{k+1} = γ⁻¹ (y_k - z_{k+1})` for all `k : ℕ`. -/
theorem fastRFB_v_succ_eq_inv_smul_sub (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_v M F p z₀ y₀ w₀ (k + 1) =
      p.gamma⁻¹ • (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) := by
  rw [fastRFB_v_succ, fastRFB_xi_succ]
  abel

/-- Relation `γ v_{k+1} = y_k - z_{k+1}` for all `k : ℕ`. -/
theorem fastRFB_gamma_smul_v_succ (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    p.gamma • fastRFB_v M F p z₀ y₀ w₀ (k + 1) =
      fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1) := by
  rw [fastRFB_v_succ_eq_inv_smul_sub, smul_inv_smul₀ p.gamma_ne_zero]

/-- Relation `γ v_k = y_{k-1} - z_k` for all `k ≥ 1`. -/
theorem fastRFB_gamma_smul_v_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    p.gamma • fastRFB_v M F p z₀ y₀ w₀ k =
      fastRFB_y M F p z₀ y₀ w₀ (k - 1) - fastRFB_z M F p z₀ y₀ w₀ k := by
  cases k with
  | zero => contradiction
  | succ m => exact fastRFB_gamma_smul_v_succ M F p z₀ y₀ w₀ m

/-- Simplified update for `w_k` in terms of `v_k` (`k ≥ 1`):
`w_k = z_k + (k / (k + α)) (z_k - z_{k-1}) - (c / (k + α)) γ v_k`. -/
theorem fastRFB_w_eq_v (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_w M F p z₀ y₀ w₀ k =
      fastRFB_z M F p z₀ y₀ w₀ k +
        ((k : ℝ) / ((k : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) -
        ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k := by
  rw [fastRFB_w_eq_xi M F p z₀ y₀ w₀ hk, fastRFB_v_eq M F p z₀ y₀ w₀ hk,
    add_comm (F (fastRFB_w M F p z₀ y₀ w₀ (k - 1)))]
  have hcoeff : 1 - p.alpha / ((k : ℝ) + p.alpha) = (k : ℝ) / ((k : ℝ) + p.alpha) := by
    have hne : (k : ℝ) + p.alpha ≠ 0 := p.k_add_alpha_ne_zero k
    field_simp
    ring
  rw [hcoeff]

/-- Simplified update `z_{k+1} = w_k - γ (v_{k+1} - v_k)` for all `k ≥ 1`. -/
theorem fastRFB_z_succ_eq_v (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
      fastRFB_w M F p z₀ y₀ w₀ k -
        p.gamma • (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) := by
  rw [fastRFB_w_eq M F p z₀ y₀ w₀ hk, smul_sub,
    fastRFB_gamma_smul_v_succ, fastRFB_gamma_smul_v_eq M F p z₀ y₀ w₀ hk]
  abel

/-- Identity `ξ_{k+1} + F(z_{k+1}) - v_{k+1} = F(z_{k+1}) - F(w_k)` for all `k : ℕ`. -/
theorem fastRFB_xi_add_F_sub_v (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1) =
      F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k) := by
  rw [fastRFB_v_succ]
  abel

/-- Second-order difference identity (`k ≥ 1`):
`(k + α)(z_{k+1} - z_k) - k(z_k - z_{k-1}) = -c γ v_{k+1} - γ(k + α - c)(v_{k+1} - v_k)`. -/
theorem fastRFB_diff_z_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + p.alpha) •
        (fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k) -
      (k : ℝ) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) =
      -(p.c * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ (k + 1) -
        (p.gamma * ((k : ℝ) + p.alpha - p.c)) •
          (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) := by
  have hne : (k : ℝ) + p.alpha ≠ 0 := p.k_add_alpha_ne_zero k
  have hzk1 :
      fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k =
        ((k : ℝ) / ((k : ℝ) + p.alpha)) •
          (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) -
        ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) • fastRFB_v M F p z₀ y₀ w₀ k -
        p.gamma • (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) := by
    rw [fastRFB_z_succ_eq_v M F p z₀ y₀ w₀ hk, fastRFB_w_eq_v M F p z₀ y₀ w₀ hk]
    abel
  rw [hzk1, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : ((k : ℝ) + p.alpha) * ((k : ℝ) / ((k : ℝ) + p.alpha)) = (k : ℝ) := by
    field_simp
  have hc2 :
      ((k : ℝ) + p.alpha) * ((p.c / ((k : ℝ) + p.alpha)) * p.gamma) = p.c * p.gamma := by
    field_simp
  have hrhs_coeff :
      ((k : ℝ) + p.alpha) * p.gamma = p.c * p.gamma + p.gamma * ((k : ℝ) + p.alpha - p.c) := by
    ring
  have hvk1 :
      fastRFB_v M F p z₀ y₀ w₀ (k + 1) =
        fastRFB_v M F p z₀ y₀ w₀ k +
          (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) := by
    abel
  rw [hc1, hc2, hrhs_coeff, add_smul]
  simp only [neg_smul]
  conv_rhs => rw [hvk1, smul_add]
  abel_nf

end Iterates

/-! ### Inclusion and Lipschitz Estimates -/

section MaximalMonotoneInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Inclusion `ξ_{k+1} ∈ M(z_{k+1})` for all `k : ℕ` when `M` is maximally monotone on a
real Hilbert space. -/
theorem fastRFB_xi_succ_mem {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) (k : ℕ) :
    fastRFB_xi M F p z₀ y₀ w₀ (k + 1) ∈ M (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) := by
  have hmem := hM.sub_resolvent_mem p.gamma_pos
    (fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k))
  rw [← fastRFB_z_succ M F p z₀ y₀ w₀ k] at hmem
  have heq :
      p.gamma⁻¹ •
          ((fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k)) -
            fastRFB_z M F p z₀ y₀ w₀ (k + 1)) =
        fastRFB_xi M F p z₀ y₀ w₀ (k + 1) := by
    have h1 :
        fastRFB_y M F p z₀ y₀ w₀ k - p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k) -
            fastRFB_z M F p z₀ y₀ w₀ (k + 1) =
          (fastRFB_y M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
            p.gamma • F (fastRFB_w M F p z₀ y₀ w₀ k) := by
      abel
    rw [h1, smul_sub, inv_smul_smul₀ p.gamma_ne_zero, fastRFB_xi_succ]
  exact heq ▸ hmem

/-- Inclusion `ξ_k ∈ M(z_k)` for all `k ≥ 1` when `M` is maximally monotone on a real Hilbert
space. -/
theorem fastRFB_xi_mem {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    (F : H → H) (p : FastRFBParams) (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    fastRFB_xi M F p z₀ y₀ w₀ k ∈ M (fastRFB_z M F p z₀ y₀ w₀ k) := by
  cases k with
  | zero => contradiction
  | succ m => exact fastRFB_xi_succ_mem hM F p z₀ y₀ w₀ m

end MaximalMonotoneInclusion

section LipschitzEstimates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Norm identity `‖ξ_{k+1} + F(z_{k+1}) - v_{k+1}‖ = ‖F(z_{k+1}) - F(w_k)‖` for all `k`. -/
theorem fastRFB_lip_norm_sub_eq (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) (k : ℕ) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ =
      ‖F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)‖ := by
  rw [fastRFB_xi_add_F_sub_v]

/-- Step difference norm identity `‖z_{k+1} - w_k‖ = γ ‖v_{k+1} - v_k‖` for `k ≥ 1`. -/
theorem fastRFB_norm_z_succ_sub_w (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_w M F p z₀ y₀ w₀ k‖ =
      p.gamma * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ := by
  rw [fastRFB_z_succ_eq_v M F p z₀ y₀ w₀ hk]
  have hsub :
      fastRFB_w M F p z₀ y₀ w₀ k -
          p.gamma • (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k) -
          fastRFB_w M F p z₀ y₀ w₀ k =
        -(p.gamma • (fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k)) := by
    abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg p.gamma_pos.le]

/-- Quantitative Lipschitz estimate
`‖ξ_{k+1} + F(z_{k+1}) - v_{k+1}‖ ≤ γ L ‖v_{k+1} - v_k‖` for `k ≥ 1`. -/
theorem fastRFB_lip_bound_mul_gamma_L (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖) (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      p.gamma * p.L * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ := by
  rw [fastRFB_lip_norm_sub_eq]
  calc
    ‖F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) - F (fastRFB_w M F p z₀ y₀ w₀ k)‖
        ≤ p.L * ‖fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_w M F p z₀ y₀ w₀ k‖ :=
      hF _ _
    _ = p.L * (p.gamma * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖) := by
      rw [fastRFB_norm_z_succ_sub_w M F p z₀ y₀ w₀ hk]
    _ = p.gamma * p.L * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ := by
      ring

/-- Half-contraction bound
`‖ξ_{k+1} + F(z_{k+1}) - v_{k+1}‖ ≤ (1 / 2) ‖v_{k+1} - v_k‖` for `k ≥ 1`. -/
theorem fastRFB_lip_bound_half (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖) (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      (1 / 2 : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ := by
  refine (fastRFB_lip_bound_mul_gamma_L M p hF z₀ y₀ w₀ hk).trans ?_
  exact mul_le_mul_of_nonneg_right p.gamma_mul_L_lt_half.le (norm_nonneg _)

/-- Coarse bound `‖ξ_{k+1} + F(z_{k+1}) - v_{k+1}‖ ≤ ‖v_{k+1} - v_k‖` for `k ≥ 1`. -/
theorem fastRFB_lip_bound (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖) (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ := by
  refine (fastRFB_lip_bound_half M p hF z₀ y₀ w₀ hk).trans ?_
  have hnn : 0 ≤ ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ :=
    norm_nonneg _
  linarith

/-- Quantitative Lipschitz estimate from `LipschitzWith`. -/
theorem fastRFB_lip_bound_mul_gamma_L_of_lipschitzWith (M : H → Set H) {F : H → H}
    (p : FastRFBParams) {L_nn : ℝ≥0} (hL : (L_nn : ℝ) = p.L) (hF : LipschitzWith L_nn F)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      p.gamma * p.L * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ :=
  fastRFB_lip_bound_mul_gamma_L M p
    (fun x y ↦ by simpa only [dist_eq_norm, hL] using hF.dist_le_mul x y) z₀ y₀ w₀ hk

/-- Half-contraction bound from `LipschitzWith`. -/
theorem fastRFB_lip_bound_half_of_lipschitzWith (M : H → Set H) {F : H → H}
    (p : FastRFBParams) {L_nn : ℝ≥0} (hL : (L_nn : ℝ) = p.L) (hF : LipschitzWith L_nn F)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      (1 / 2 : ℝ) * ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ :=
  fastRFB_lip_bound_half M p
    (fun x y ↦ by simpa only [dist_eq_norm, hL] using hF.dist_le_mul x y) z₀ y₀ w₀ hk

/-- Coarse Lipschitz bound from `LipschitzWith`. -/
theorem fastRFB_lip_bound_of_lipschitzWith (M : H → Set H) {F : H → H}
    (p : FastRFBParams) {L_nn : ℝ≥0} (hL : (L_nn : ℝ) = p.L) (hF : LipschitzWith L_nn F)
    (z₀ y₀ w₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ‖fastRFB_xi M F p z₀ y₀ w₀ (k + 1) + F (fastRFB_z M F p z₀ y₀ w₀ (k + 1)) -
        fastRFB_v M F p z₀ y₀ w₀ (k + 1)‖ ≤
      ‖fastRFB_v M F p z₀ y₀ w₀ (k + 1) - fastRFB_v M F p z₀ y₀ w₀ k‖ :=
  fastRFB_lip_bound M p
    (fun x y ↦ by simpa only [dist_eq_norm, hL] using hF.dist_le_mul x y) z₀ y₀ w₀ hk

end LipschitzEstimates

section Witnesses

/-- Non-vacuity benchmark on `ℝ`: the default parameter tuple, the maximally monotone identity
operator, and the `1`-Lipschitz identity operator satisfy all standing algorithm inclusion and
Lipschitz error estimates simultaneously for nontrivial initial data. -/
theorem fastRFB_witness_real :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (id : ℝ → ℝ)) ∧
      LipschitzWith (default : FastRFBParams).Lnn (id : ℝ → ℝ) ∧
      (∀ k, 1 ≤ k →
        fastRFB_xi (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 k ∈
          MonotoneOperator.ofFun (id : ℝ → ℝ)
            (fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 k)) ∧
      (∀ k, 1 ≤ k →
        ‖fastRFB_xi (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 (k + 1) +
              (fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 (k + 1)) -
            fastRFB_v (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 (k + 1)‖ ≤
          ‖fastRFB_v (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 (k + 1) -
            fastRFB_v (MonotoneOperator.ofFun (id : ℝ → ℝ)) id default 1 2 3 k‖) := by
  have hM : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (id : ℝ → ℝ)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_id
  have hL : ((default : FastRFBParams).Lnn : ℝ) = 1 := rfl
  have hF : LipschitzWith (default : FastRFBParams).Lnn (id : ℝ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hL, one_mul]
    rfl
  exact ⟨hM, hF, fun k hk ↦ fastRFB_xi_mem hM id default 1 2 3 hk,
    fun k hk ↦ fastRFB_lip_bound_of_lipschitzWith _ default rfl hF 1 2 3 hk⟩

end Witnesses

end Papers.arxiv_2412_11505
