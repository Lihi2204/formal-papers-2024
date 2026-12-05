module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger,
"Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths",
arXiv:2405.03079 (v1), https://arxiv.org/abs/2405.03079v1. Original paper copyright (c) 2024
AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_03079.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Expansion and Raw Scaling Limits of Motzkin Area Moments

Algebraic-differential singular expansion of the generating series for `r`-th power sums of areas
under Motzkin excursions in products of `(1 - 3 X)⁻ᵃ/²` and `(1 + X)⁻ᵇ/²`, and asymptotic
convergence of the scaled raw Motzkin area moments to Janson's Brownian excursion area moments for
all moment orders `r : ℕ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03079.tendsto_motzkinRawMoment_div_rpow`: for every `r : ℕ`, the raw `r`-th
  moment of the area under a uniformly random Motzkin excursion of length `n`, divided by
  `((2 / 3) ^ (1 / 2) * n ^ (3 / 2)) ^ r`, converges as `n → ∞` to `brownianExcursionMoment r`.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 112–125):
- Raw Motzkin moment scaling limits to Janson's Brownian excursion area moments:
  `Papers.arxiv_2405_03079.tendsto_motzkinRawMoment_div_rpow`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2405_03079

open Combinatorics Filter
open scoped Topology

/-! ### Euler differential operators and finite-sum utilities -/

private noncomputable def eulerOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.X * d⁄dX f

private lemma coeff_eulerOp (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerOp f) = (n : ℚ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [eulerOp, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [eulerOp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma eulerOp_zero : eulerOp 0 = 0 := by
  ext n; simp [coeff_eulerOp]

private lemma eulerOp_one : eulerOp 1 = 0 := by
  ext n; cases n <;> simp [coeff_eulerOp]

private lemma eulerOp_add (f g : ℚ⟦X⟧) : eulerOp (f + g) = eulerOp f + eulerOp g := by
  ext n; simp [coeff_eulerOp, mul_add]

private lemma eulerOp_smul (q : ℚ) (f : ℚ⟦X⟧) : eulerOp (q • f) = q • eulerOp f := by
  ext n; simp [coeff_eulerOp, mul_left_comm]

private lemma eulerOp_mul (f g : ℚ⟦X⟧) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  dsimp [eulerOp]
  rw [Derivation.leibniz]
  ring

private lemma eulerOp_pow (f : ℚ⟦X⟧) (m : ℕ) :
    eulerOp (f ^ m) = (m : ℚ) • (f ^ (m - 1) * eulerOp f) := by
  induction m with
  | zero => simp [eulerOp_one]
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ, eulerOp_mul, ih, Nat.add_sub_cancel, smul_mul_assoc]
      have hcomm : f ^ k * eulerOp f * f = f ^ (k + 1) * eulerOp f := by
        rw [pow_succ]
        ring
      ext n
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hcomm]
      push_cast
      ring

private lemma tendsto_add_div_rpow_one (c : ℕ) (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n + c : ℕ) : ℝ) / (n : ℝ)) ^ α) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rwa [add_zero] at h0
  have h2 : Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    push_cast
    field_simp [hn_pos.ne']
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp h2

private lemma sum_range_split_ends {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 1 ≤ r)
    (g : ℕ → M) :
    ∑ i ∈ Finset.range (r + 1), g i = g 0 + (∑ i ∈ Finset.Ico 1 r, g i) + g r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Finset.sum_range_succ, Finset.sum_range_succ',
    add_comm (∑ i ∈ Finset.range k, g (i + 1)) (g 0)]
  congr 2
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
      by have := Finset.mem_Ico.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Motzkin generating-series singular expansion and raw moment limits -/

private noncomputable def u3Unit : (ℚ⟦X⟧)ˣ where
  val := PowerSeries.invSqrtOneSubThreeX
  inv := PowerSeries.posSqrt (1 - 3 * PowerSeries.X)
  val_inv := by
    rw [mul_comm]
    exact PowerSeries.posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX
  inv_val := PowerSeries.posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX

private lemma val_u3Unit_zpow_neg (k : ℕ) :
    ((u3Unit ^ (-(k : ℤ)) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      PowerSeries.posSqrt (1 - 3 * PowerSeries.X) ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rfl

private noncomputable def motzMono (a : ℤ) (b : ℕ) : ℚ⟦X⟧ :=
  ((u3Unit ^ a : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) * PowerSeries.invSqrtOneAddX ^ b

private lemma motzMono_mul (a₁ a₂ : ℤ) (b₁ b₂ : ℕ) :
    motzMono a₁ b₁ * motzMono a₂ b₂ = motzMono (a₁ + a₂) (b₁ + b₂) := by
  dsimp [motzMono]
  rw [zpow_add, Units.val_mul, pow_add]
  ring

private lemma eulerOp_rescale (c : ℚ) (f : ℚ⟦X⟧) :
    eulerOp (PowerSeries.rescale c f) = PowerSeries.rescale c (eulerOp f) := by
  ext n
  rw [coeff_eulerOp, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, coeff_eulerOp]
  ring

private lemma eulerOp_invSqrtOneSubThreeX :
    eulerOp PowerSeries.invSqrtOneSubThreeX =
      (1 / 2 : ℚ) • (PowerSeries.invSqrtOneSubThreeX ^ 3 - PowerSeries.invSqrtOneSubThreeX) := by
  rw [PowerSeries.invSqrtOneSubThreeX_def, eulerOp_rescale]
  dsimp [eulerOp]
  rw [PowerSeries.X_mul_derivative_invSqrtOneSubFourX]
  ext n
  simp [PowerSeries.coeff_rescale, ← map_pow]
  ring

private lemma eulerOp_invSqrtOneAddX :
    eulerOp PowerSeries.invSqrtOneAddX =
      (1 / 2 : ℚ) • (PowerSeries.invSqrtOneAddX ^ 3 - PowerSeries.invSqrtOneAddX) := by
  rw [PowerSeries.invSqrtOneAddX_def, eulerOp_rescale]
  dsimp [eulerOp]
  rw [PowerSeries.X_mul_derivative_invSqrtOneSubFourX]
  ext n
  simp [PowerSeries.coeff_rescale, ← map_pow]
  ring

private lemma eulerOp_u3Unit_zpow (a : ℤ) :
    eulerOp ((u3Unit ^ a : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      ((a : ℚ) / 2) •
        (((u3Unit ^ (a + 2) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) - ((u3Unit ^ a : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) := by
  have hnat : ∀ m : ℕ,
      eulerOp ((u3Unit ^ (m : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
        ((m : ℚ) / 2) •
          (((u3Unit ^ ((m : ℤ) + 2) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) -
            ((u3Unit ^ (m : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) := fun m ↦ by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rcases m with _ | k
    · simp [eulerOp_one]
    · rw [eulerOp_pow, Nat.add_sub_cancel]
      change ((k + 1 : ℕ) : ℚ) •
          (PowerSeries.invSqrtOneSubThreeX ^ k * eulerOp PowerSeries.invSqrtOneSubThreeX) = _
      rw [eulerOp_invSqrtOneSubThreeX, mul_smul_comm, smul_smul,
        show PowerSeries.invSqrtOneSubThreeX ^ k *
          (PowerSeries.invSqrtOneSubThreeX ^ 3 - PowerSeries.invSqrtOneSubThreeX) =
          PowerSeries.invSqrtOneSubThreeX ^ (k + 3) -
            PowerSeries.invSqrtOneSubThreeX ^ (k + 1) by rw [mul_sub, ← pow_add, ← pow_succ]]
      have hz1 : ((u3Unit ^ (((k + 1 : ℕ) : ℤ) + 2) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
          PowerSeries.invSqrtOneSubThreeX ^ (k + 3) := by
        rw [show (((k + 1 : ℕ) : ℤ) + 2) = ((k + 3 : ℕ) : ℤ) by omega,
          zpow_natCast, Units.val_pow_eq_pow_val]; rfl
      rw [hz1]
      ext n
      simp only [u3Unit, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
      ring
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · exact hnat m
  · set um : ℚ⟦X⟧ := ((u3Unit ^ (m : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)
    set un : ℚ⟦X⟧ := ((u3Unit ^ (-(m : ℤ)) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)
    set up : ℚ⟦X⟧ := ((u3Unit ^ ((m : ℤ) + 2) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)
    set uq : ℚ⟦X⟧ := ((u3Unit ^ (-(m : ℤ) + 2) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)
    have hprod : um * un = 1 := by
      dsimp [um, un]; rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hp1 : un * up * un = uq := by
      dsimp [un, up, uq]
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; omega
    have hd := congrArg eulerOp hprod
    rw [eulerOp_mul, eulerOp_one, hnat m] at hd
    have hmul := congrArg (un * ·) hd
    have hcancel1 : un * (um * eulerOp un) = eulerOp un := by linear_combination eulerOp un * hprod
    have hcancel2 : un * ((up - um) * un) = uq - un := by linear_combination hp1 - un * hprod
    rw [mul_add, smul_mul_assoc, mul_smul_comm, hcancel2, hcancel1, mul_zero] at hmul
    ext n
    have hn := congrArg (PowerSeries.coeff n) hmul
    simp only [map_add, map_sub, map_zero, PowerSeries.coeff_smul, smul_eq_mul, Int.cast_neg,
      Int.cast_natCast] at hn ⊢
    linarith

private noncomputable def motzkinOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  eulerOp f + f

private lemma coeff_motzkinOp_iter (s : ℕ) (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (motzkinOp^[s] f) =
      ((n : ℚ) + 1) ^ s * PowerSeries.coeff n f := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    dsimp [motzkinOp]
    rw [map_add, coeff_eulerOp, ih, pow_succ']
    ring

private noncomputable def tildeE (h : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  eulerOp h - h

private lemma tildeE_zero : tildeE 0 = 0 := by
  simp [tildeE, eulerOp_zero]

private lemma tildeE_add (f g : ℚ⟦X⟧) : tildeE (f + g) = tildeE f + tildeE g := by
  dsimp [tildeE]
  rw [eulerOp_add]
  ring

private lemma tildeE_smul (q : ℚ) (f : ℚ⟦X⟧) : tildeE (q • f) = q • tildeE f := by
  ext n
  simp only [tildeE, map_sub, PowerSeries.coeff_smul, smul_eq_mul, eulerOp_smul]
  ring

private lemma tildeE_X_sq_mul (f : ℚ⟦X⟧) :
    tildeE (PowerSeries.X ^ 2 * f) = PowerSeries.X ^ 2 * motzkinOp f := by
  ext n
  rcases n with _ | _ | k
  · rw [tildeE, map_sub, coeff_eulerOp]
    simp
  · rw [tildeE, map_sub, coeff_eulerOp]
    simp [PowerSeries.coeff_X_pow_mul']
  · rw [show k + 1 + 1 = k + 2 from rfl, tildeE, map_sub, coeff_eulerOp,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul]
    dsimp [motzkinOp]
    rw [map_add, coeff_eulerOp]
    push_cast
    ring

private lemma tildeE_iter_X_sq_mul (s : ℕ) (f : ℚ⟦X⟧) :
    tildeE^[s] (PowerSeries.X ^ 2 * f) = PowerSeries.X ^ 2 * (motzkinOp^[s] f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tildeE_X_sq_mul]

private lemma tildeE_motzMono (a : ℤ) (b : ℕ) :
    tildeE (motzMono a b) =
      ((a : ℚ) / 2) • motzMono (a + 2) b +
        ((b : ℚ) / 2) • motzMono a (b + 2) -
        (1 + ((a : ℚ) + (b : ℚ)) / 2) • motzMono a b := by
  have hw_pow : eulerOp (PowerSeries.invSqrtOneAddX ^ b) =
      ((b : ℚ) / 2) •
        (PowerSeries.invSqrtOneAddX ^ (b + 2) - PowerSeries.invSqrtOneAddX ^ b) := by
    rcases b with _ | k
    · simp [eulerOp_one]
    · rw [eulerOp_pow, Nat.add_sub_cancel, eulerOp_invSqrtOneAddX, mul_smul_comm, smul_smul,
        show PowerSeries.invSqrtOneAddX ^ k *
          (PowerSeries.invSqrtOneAddX ^ 3 - PowerSeries.invSqrtOneAddX) =
          PowerSeries.invSqrtOneAddX ^ (k + 3) - PowerSeries.invSqrtOneAddX ^ (k + 1) by
          rw [mul_sub, ← pow_add, ← pow_succ],
        show k + 1 + 2 = k + 3 from rfl]
      congr 1
      ring
  dsimp [tildeE, motzMono]
  rw [eulerOp_mul, eulerOp_u3Unit_zpow, hw_pow, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  ring

private def motzkinGF (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (motzkinAreaPowerSum r n : ℚ)

private noncomputable def motzkinH (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.X ^ 2 * motzkinGF r

private lemma coeff_add_two_motzkinH (r n : ℕ) :
    PowerSeries.coeff (n + 2) (motzkinH r) = (motzkinAreaPowerSum r n : ℚ) := by
  rw [motzkinH, PowerSeries.coeff_X_pow_mul, motzkinGF, PowerSeries.coeff_mk]

private lemma motzkinGF_zero : motzkinGF 0 = PowerSeries.motzkinSeries ℚ := by
  ext n
  simp [motzkinGF, motzkinAreaPowerSum_zero]

private lemma motzkinGF_eq_sum {r : ℕ} (hr : 1 ≤ r) :
    motzkinGF r = PowerSeries.X * motzkinGF r +
      PowerSeries.X ^ 2 * ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
          (motzkinOp^[s] (motzkinGF i) * motzkinGF (r - s - i)) := by
  ext n
  rcases n with _ | _ | m
  · simp [motzkinGF, motzkinAreaPowerSum_zero_right hr]
  · simp [motzkinGF, motzkinAreaPowerSum_zero_right hr, motzkinAreaPowerSum_one_right hr,
      PowerSeries.coeff_X_pow_mul']
  · rw [motzkinGF, PowerSeries.coeff_mk, motzkinAreaPowerSum_succ r (m + 1), Nat.add_sub_cancel,
      map_add, PowerSeries.coeff_succ_X_mul, show m + 1 + 1 = m + 2 from rfl,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, Nat.cast_add]
    congr 1
    rw [map_sum]
    have hrhs : ∑ s ∈ Finset.range (r + 1),
        PowerSeries.coeff m (∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
            (motzkinOp^[s] (motzkinGF i) * motzkinGF (r - s - i))) =
        ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1), ∑ k ∈ Finset.range (m + 1),
          (r.choose s : ℚ) * ((r - s).choose i : ℚ) * ((k : ℚ) + 1) ^ s *
            (motzkinAreaPowerSum i k : ℚ) *
              (motzkinAreaPowerSum (r - s - i) (m - k) : ℚ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ PowerSeries.coeff x (motzkinOp^[s] (motzkinGF i)) *
            PowerSeries.coeff y (motzkinGF (r - s - i))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_motzkinOp_iter, motzkinGF, motzkinGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      push_cast
      ring
    rw [hrhs, Finset.sum_comm]
    simp_rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

private lemma motzkinH_rec {r : ℕ} (hr : 1 ≤ r) :
    motzkinH r =
      (∑ i ∈ Finset.Ico 1 r,
          (r.choose i : ℚ) • (motzMono 1 1 * motzkinH i * motzkinH (r - i))) +
        ∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - 1 - s + 1),
          ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) •
            (motzMono 1 1 * (tildeE^[s + 1] (motzkinH i)) * motzkinH (r - 1 - s - i)) := by
  have hsum := motzkinGF_eq_sum hr
  rw [Finset.sum_range_succ'] at hsum
  have hs0 : ∑ i ∈ Finset.range (r - 0 + 1),
      ((r.choose 0 * (r - 0).choose i : ℕ) : ℚ) •
        (motzkinOp^[0] (motzkinGF i) * motzkinGF (r - 0 - i)) =
      2 * motzkinGF 0 * motzkinGF r +
        ∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ) • (motzkinGF i * motzkinGF (r - i)) := by
    simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul, Function.iterate_zero, id_eq]
    rw [sum_range_split_ends hr]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_smul]
    linear_combination
  rw [hs0] at hsum
  have hsub : (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * motzkinGF 0) * motzkinGF r =
      PowerSeries.X ^ 2 *
          (∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ) • (motzkinGF i * motzkinGF (r - i))) +
        PowerSeries.X ^ 2 * ∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - (s + 1) + 1),
          ((r.choose (s + 1) * (r - (s + 1)).choose i : ℕ) : ℚ) •
            (motzkinOp^[s + 1] (motzkinGF i) * motzkinGF (r - (s + 1) - i)) := by
    linear_combination hsum
  have hinv : motzMono 1 1 * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * motzkinGF 0) = 1 := by
    rw [motzkinGF_zero, PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt,
      PowerSeries.posSqrt_motzkinDiscriminant]
    dsimp [motzMono, u3Unit]
    rw [zpow_one, pow_one]
    change (PowerSeries.invSqrtOneSubThreeX * PowerSeries.invSqrtOneAddX) *
      (PowerSeries.posSqrt (1 - 3 * PowerSeries.X) * PowerSeries.posSqrt (1 + PowerSeries.X)) = 1
    calc
      (PowerSeries.invSqrtOneSubThreeX * PowerSeries.invSqrtOneAddX) *
          (PowerSeries.posSqrt (1 - 3 * PowerSeries.X) *
            PowerSeries.posSqrt (1 + PowerSeries.X))
          = (PowerSeries.posSqrt (1 - 3 * PowerSeries.X) * PowerSeries.invSqrtOneSubThreeX) *
              (PowerSeries.posSqrt (1 + PowerSeries.X) * PowerSeries.invSqrtOneAddX) := by ring
      _ = 1 := by
        rw [PowerSeries.posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX,
          PowerSeries.posSqrt_one_add_X_mul_invSqrtOneAddX, mul_one]
  have hGr : motzkinGF r =
      motzMono 1 1 *
        ((1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * motzkinGF 0) * motzkinGF r) := by
    rw [← mul_assoc, hinv, one_mul]
  rw [motzkinH, hGr, hsub]
  have hsmul : ∀ (c : ℚ) (A B : ℚ⟦X⟧),
      PowerSeries.X ^ 2 * (motzMono 1 1 * (PowerSeries.X ^ 2 * (c • (A * B)))) =
        c • (motzMono 1 1 * (PowerSeries.X ^ 2 * A) * (PowerSeries.X ^ 2 * B)) := fun c A B ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    ring
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [motzkinH] using hsmul (r.choose i : ℚ) (motzkinGF i) (motzkinGF (r - i))
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub_eq : r - (s + 1) = r - 1 - s := by omega
    rw [hsub_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [motzkinH, tildeE_iter_X_sq_mul] using
      hsmul ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ)
        (motzkinOp^[s + 1] (motzkinGF i)) (motzkinGF (r - 1 - s - i))

private lemma motzkinH_zero_eq :
    motzkinH 0 =
      (1 / 3 : ℚ) • motzMono 0 0 + (1 / 6 : ℚ) • motzMono (-2) 0 +
        (-2 / 3 : ℚ) • motzMono (-1) 1 + (1 / 6 : ℚ) • motzMono (-3) 1 := by
  set v3 : ℚ⟦X⟧ := PowerSeries.posSqrt (1 - 3 * PowerSeries.X)
  set v1 : ℚ⟦X⟧ := PowerSeries.posSqrt (1 + PowerSeries.X)
  set w : ℚ⟦X⟧ := PowerSeries.invSqrtOneAddX
  have hv3_sq : v3 ^ 2 = 1 - 3 * PowerSeries.X := PowerSeries.posSqrt_sq (by simp)
  have hv1_sq : v1 ^ 2 = 1 + PowerSeries.X := PowerSeries.posSqrt_sq (by simp)
  have hv1_w : v1 * w = 1 := PowerSeries.posSqrt_one_add_X_mul_invSqrtOneAddX
  have h3v1 : 3 * v1 = (4 - v3 ^ 2) * w := by
    have hsq3 : 3 * v1 ^ 2 = 4 - v3 ^ 2 := by rw [hv1_sq, hv3_sq]; ring
    calc
      3 * v1 = 3 * v1 * (v1 * w) := by rw [hv1_w, mul_one]
      _ = (3 * v1 ^ 2) * w := by ring
      _ = (4 - v3 ^ 2) * w := by rw [hsq3]
  have h2H0 : 2 * motzkinH 0 = 1 - PowerSeries.X - v3 * v1 := by
    rw [motzkinH, motzkinGF_zero, ← mul_assoc,
      PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt,
      PowerSeries.posSqrt_motzkinDiscriminant]
  have h6H0 : 6 * motzkinH 0 = 2 + v3 ^ 2 - 4 * (v3 * w) + v3 ^ 3 * w := by
    have h1X : 3 * (1 - PowerSeries.X) = 2 + v3 ^ 2 := by rw [hv3_sq]; ring
    calc
      6 * motzkinH 0 = 3 * (2 * motzkinH 0) := by ring
      _ = 3 * (1 - PowerSeries.X) - v3 * (3 * v1) := by rw [h2H0]; ring
      _ = (2 + v3 ^ 2) - v3 * ((4 - v3 ^ 2) * w) := by rw [h1X, h3v1]
      _ = 2 + v3 ^ 2 - 4 * (v3 * w) + v3 ^ 3 * w := by ring
  have hm0 : motzMono 0 0 = 1 := by simp [motzMono]
  have hm2 : motzMono (-2) 0 = v3 ^ 2 := by
    rw [motzMono, pow_zero, mul_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, val_u3Unit_zpow_neg]
  have hm1 : motzMono (-1) 1 = v3 * w := by
    rw [motzMono, pow_one, show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, val_u3Unit_zpow_neg, pow_one]
  have hm3 : motzMono (-3) 1 = v3 ^ 3 * w := by
    rw [motzMono, pow_one, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, val_u3Unit_zpow_neg]
  rw [hm0, hm2, hm1, hm3]
  ext n
  have hn := congrArg (PowerSeries.coeff n) h6H0
  have hcmul : ∀ (k : ℕ) (g : ℚ⟦X⟧),
      PowerSeries.coeff n ((k : ℚ⟦X⟧) * g) = (k : ℚ) * PowerSeries.coeff n g := fun k g ↦ by
    rw [show (k : ℚ⟦X⟧) * g = (k : ℚ) • g by rw [Algebra.smul_def, map_natCast],
      PowerSeries.coeff_smul, smul_eq_mul]
  have h6 : PowerSeries.coeff n (6 * motzkinH 0) = 6 * PowerSeries.coeff n (motzkinH 0) :=
    hcmul 6 (motzkinH 0)
  have h4 : PowerSeries.coeff n (4 * (v3 * w)) = 4 * PowerSeries.coeff n (v3 * w) :=
    hcmul 4 (v3 * w)
  have htwo : PowerSeries.coeff n (2 : ℚ⟦X⟧) = 2 * PowerSeries.coeff n (1 : ℚ⟦X⟧) := by
    simpa using hcmul 2 1
  rw [h6] at hn
  simp only [map_add, map_sub, h4, htwo, PowerSeries.coeff_smul, smul_eq_mul] at hn ⊢
  linarith

private inductive MotzkinSpan : ℤ → ℝ → ℚ⟦X⟧ → Prop
  | zero (d : ℤ) : MotzkinSpan d 0 0
  | mono_lt {a d : ℤ} (b : ℕ) (h : a < d) : MotzkinSpan d 0 (motzMono a b)
  | mono_eq (d : ℤ) (b : ℕ) : MotzkinSpan d ((Real.sqrt 3 / 2) ^ b) (motzMono d b)
  | add {d : ℤ} {α₁ α₂ : ℝ} {S₁ S₂ : ℚ⟦X⟧} :
      MotzkinSpan d α₁ S₁ → MotzkinSpan d α₂ S₂ → MotzkinSpan d (α₁ + α₂) (S₁ + S₂)
  | smul {d : ℤ} {α : ℝ} {S : ℚ⟦X⟧} (q : ℚ) :
      MotzkinSpan d α S → MotzkinSpan d ((q : ℝ) * α) (q • S)

private lemma MotzkinSpan.sub {d : ℤ} {α₁ α₂ : ℝ} {S₁ S₂ : ℚ⟦X⟧}
    (h₁ : MotzkinSpan d α₁ S₁) (h₂ : MotzkinSpan d α₂ S₂) :
    MotzkinSpan d (α₁ - α₂) (S₁ - S₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℚ S₂,
    show -α₂ = ((-1 : ℚ) : ℝ) * α₂ by push_cast; ring]
  exact h₁.add (h₂.smul (-1))

private lemma MotzkinSpan.of_lt {d d' : ℤ} {α : ℝ} {S : ℚ⟦X⟧}
    (h : MotzkinSpan d α S) (hlt : d < d') : MotzkinSpan d' 0 S := by
  induction h with
  | zero _ => exact .zero d'
  | mono_lt b hm => exact .mono_lt b (hm.trans hlt)
  | mono_eq _ b => exact .mono_lt b hlt
  | add _ _ ih₁ ih₂ => simpa using (ih₁ hlt).add (ih₂ hlt)
  | smul q _ ih => simpa using (ih hlt).smul q

private lemma MotzkinSpan.sum {ι : Type*} (s : Finset ι) {d : ℤ} {α : ι → ℝ} {S : ι → ℚ⟦X⟧}
    (h : ∀ i ∈ s, MotzkinSpan d (α i) (S i)) :
    MotzkinSpan d (∑ i ∈ s, α i) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MotzkinSpan.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma MotzkinSpan.mono_mul_lt {a d₁ d₂ : ℤ} (b₁ : ℕ) {α₂ : ℝ} {S₂ : ℚ⟦X⟧}
    (ha : a < d₁) (h₂ : MotzkinSpan d₂ α₂ S₂) :
    MotzkinSpan (d₁ + d₂) 0 (motzMono a b₁ * S₂) := by
  induction h₂ with
  | zero _ => rw [mul_zero]; exact .zero _
  | @mono_lt a₂ _ b₂ ha₂ => rw [motzMono_mul]; exact .mono_lt (b₁ + b₂) (by omega)
  | mono_eq _ b₂ => rw [motzMono_mul]; exact .mono_lt (b₁ + b₂) (by omega)
  | add _ _ ih₁ ih₂ => rw [mul_add]; simpa using ih₁.add ih₂
  | smul q _ ih => rw [mul_smul_comm]; simpa using ih.smul q

private lemma MotzkinSpan.mono_mul_eq (d₁ : ℤ) (b₁ : ℕ) {d₂ : ℤ} {α₂ : ℝ} {S₂ : ℚ⟦X⟧}
    (h₂ : MotzkinSpan d₂ α₂ S₂) :
    MotzkinSpan (d₁ + d₂) ((Real.sqrt 3 / 2) ^ b₁ * α₂) (motzMono d₁ b₁ * S₂) := by
  induction h₂ with
  | zero _ => rw [mul_zero, mul_zero]; exact .zero _
  | @mono_lt a₂ _ b₂ ha₂ =>
    rw [motzMono_mul, mul_zero]
    exact .mono_lt (b₁ + b₂) (by omega)
  | mono_eq _ b₂ =>
    rw [motzMono_mul, ← pow_add]
    exact .mono_eq _ (b₁ + b₂)
  | add _ _ ih₁ ih₂ => rw [mul_add, mul_add]; exact ih₁.add ih₂
  | smul q _ ih => rw [mul_smul_comm, mul_left_comm]; exact ih.smul q

private lemma MotzkinSpan.mul {d₁ d₂ : ℤ} {α₁ α₂ : ℝ} {S₁ S₂ : ℚ⟦X⟧}
    (h₁ : MotzkinSpan d₁ α₁ S₁) (h₂ : MotzkinSpan d₂ α₂ S₂) :
    MotzkinSpan (d₁ + d₂) (α₁ * α₂) (S₁ * S₂) := by
  induction h₁ with
  | zero _ => rw [zero_mul, zero_mul]; exact .zero _
  | @mono_lt a₁ _ b₁ ha₁ => rw [zero_mul]; exact MotzkinSpan.mono_mul_lt b₁ ha₁ h₂
  | mono_eq d₁ b₁ => exact MotzkinSpan.mono_mul_eq d₁ b₁ h₂
  | add _ _ ih₁ ih₂ => rw [add_mul, add_mul]; exact ih₁.add ih₂
  | smul q _ ih => rw [smul_mul_assoc, mul_assoc]; exact ih.smul q

private lemma MotzkinSpan.tildeE_apply {d : ℤ} {α : ℝ} {S : ℚ⟦X⟧} (h : MotzkinSpan d α S) :
    MotzkinSpan (d + 2) (((d : ℝ) / 2) * α) (tildeE S) := by
  induction h with
  | zero d =>
    rw [tildeE_zero, mul_zero]
    exact .zero (d + 2)
  | @mono_lt a d b ha =>
    rw [tildeE_motzMono, mul_zero]
    have h1 : MotzkinSpan (d + 2) 0 (((a : ℚ) / 2) • motzMono (a + 2) b) := by
      simpa using (MotzkinSpan.mono_lt b (by omega : a + 2 < d + 2)).smul ((a : ℚ) / 2)
    have h2 : MotzkinSpan (d + 2) 0 (((b : ℚ) / 2) • motzMono a (b + 2)) := by
      simpa using (MotzkinSpan.mono_lt (b + 2) (by omega : a < d + 2)).smul ((b : ℚ) / 2)
    have h3 : MotzkinSpan (d + 2) 0 ((1 + ((a : ℚ) + (b : ℚ)) / 2) • motzMono a b) := by
      simpa using
        (MotzkinSpan.mono_lt b (by omega : a < d + 2)).smul (1 + ((a : ℚ) + (b : ℚ)) / 2)
    simpa using (h1.add h2).sub h3
  | mono_eq d b =>
    rw [tildeE_motzMono]
    have h1 : MotzkinSpan (d + 2) (((d : ℝ) / 2) * (Real.sqrt 3 / 2) ^ b)
        (((d : ℚ) / 2) • motzMono (d + 2) b) := by
      simpa using (MotzkinSpan.mono_eq (d + 2) b).smul ((d : ℚ) / 2)
    have h2 : MotzkinSpan (d + 2) 0 (((b : ℚ) / 2) • motzMono d (b + 2)) := by
      simpa using (MotzkinSpan.mono_lt (b + 2) (by omega : d < d + 2)).smul ((b : ℚ) / 2)
    have h3 : MotzkinSpan (d + 2) 0 ((1 + ((d : ℚ) + (b : ℚ)) / 2) • motzMono d b) := by
      simpa using
        (MotzkinSpan.mono_lt b (by omega : d < d + 2)).smul (1 + ((d : ℚ) + (b : ℚ)) / 2)
    simpa using (h1.add h2).sub h3
  | add _ _ ih₁ ih₂ => rw [tildeE_add, mul_add]; exact ih₁.add ih₂
  | smul q _ ih => rw [tildeE_smul, mul_left_comm]; exact ih.smul q

private lemma MotzkinSpan.tildeE_iter {d : ℤ} {α : ℝ} {S : ℚ⟦X⟧}
    (h : MotzkinSpan d α S) (s : ℕ) :
    ∃ β : ℝ, MotzkinSpan (d + 2 * (s : ℤ)) β (tildeE^[s] S) := by
  induction s with
  | zero => simpa using ⟨α, h⟩
  | succ s ih =>
    obtain ⟨β, hβ⟩ := ih
    refine ⟨(((d + 2 * (s : ℤ) : ℤ) : ℝ) / 2) * β, ?_⟩
    rw [Function.iterate_succ_apply',
      show d + 2 * ((s + 1 : ℕ) : ℤ) = d + 2 * (s : ℤ) + 2 by omega]
    exact hβ.tildeE_apply

private lemma motzkinSpan_H_zero : MotzkinSpan 0 (1 / 3) (motzkinH 0) := by
  rw [motzkinH_zero_eq]
  have h1 : MotzkinSpan 0 (1 / 3) ((1 / 3 : ℚ) • motzMono 0 0) := by
    simpa using (MotzkinSpan.mono_eq 0 0).smul (1 / 3)
  have h2 : MotzkinSpan 0 0 ((1 / 6 : ℚ) • motzMono (-2) 0) := by
    simpa using (MotzkinSpan.mono_lt 0 (by omega : (-2 : ℤ) < 0)).smul (1 / 6)
  have h3 : MotzkinSpan 0 0 ((-2 / 3 : ℚ) • motzMono (-1) 1) := by
    simpa using (MotzkinSpan.mono_lt 1 (by omega : (-1 : ℤ) < 0)).smul (-2 / 3)
  have h4 : MotzkinSpan 0 0 ((1 / 6 : ℚ) • motzMono (-3) 1) := by
    simpa using (MotzkinSpan.mono_lt 1 (by omega : (-3 : ℤ) < 0)).smul (1 / 6)
  simpa using ((h1.add h2).add h3).add h4

private lemma motzkinSpan_tildeE_H_zero :
    MotzkinSpan 1 (Real.sqrt 3 / 6) (tildeE (motzkinH 0)) := by
  rw [motzkinH_zero_eq, tildeE_add, tildeE_add, tildeE_add,
    tildeE_smul, tildeE_smul, tildeE_smul, tildeE_smul]
  have h1 : MotzkinSpan 1 0 ((1 / 3 : ℚ) • tildeE (motzMono 0 0)) := by
    rw [tildeE_motzMono]
    simp only [Int.cast_zero, Nat.cast_zero, zero_div, zero_smul, add_zero, one_smul, zero_sub,
      ← neg_one_smul ℚ (motzMono 0 0)]
    simpa using ((MotzkinSpan.mono_lt 0 (by omega : (0 : ℤ) < 1)).smul (-1)).smul (1 / 3)
  have h2 : MotzkinSpan 1 0 ((1 / 6 : ℚ) • tildeE (motzMono (-2) 0)) := by
    have hp := (MotzkinSpan.mono_lt 0 (by omega : (-2 : ℤ) < -1)).tildeE_apply
    rw [show (-1 : ℤ) + 2 = 1 by omega, mul_zero] at hp
    simpa using hp.smul (1 / 6)
  have h3 : MotzkinSpan 1 (Real.sqrt 3 / 6) ((-2 / 3 : ℚ) • tildeE (motzMono (-1) 1)) := by
    have hp := (MotzkinSpan.mono_eq (-1) 1).tildeE_apply
    rw [show (-1 : ℤ) + 2 = 1 by omega] at hp
    have hp' := hp.smul (-2 / 3)
    have hval : ((-2 / 3 : ℚ) : ℝ) * ((((-1 : ℤ) : ℝ) / 2) * (Real.sqrt 3 / 2) ^ 1) =
        Real.sqrt 3 / 6 := by
      push_cast
      ring
    rwa [hval] at hp'
  have h4 : MotzkinSpan 1 0 ((1 / 6 : ℚ) • tildeE (motzMono (-3) 1)) := by
    have hp := (MotzkinSpan.mono_lt 1 (by omega : (-3 : ℤ) < -1)).tildeE_apply
    rw [show (-1 : ℤ) + 2 = 1 by omega, mul_zero] at hp
    simpa using hp.smul (1 / 6)
  simpa using ((h1.add h2).add h3).add h4

private noncomputable def motzkinLead (r : ℕ) : ℝ :=
  (2 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ r * (r ! : ℝ) * (jansonK r : ℝ)

private lemma motzkinSpan_motzkinH {r : ℕ} (hr : 1 ≤ r) :
    MotzkinSpan (3 * (r : ℤ) - 1) (motzkinLead r) (motzkinH r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hm11 : MotzkinSpan 1 (Real.sqrt 3 / 2) (motzMono 1 1) := by
      simpa using MotzkinSpan.mono_eq 1 1
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [motzkinH_rec le_rfl, show Finset.Ico 1 1 = ∅ from rfl, Finset.sum_empty, zero_add,
        Finset.sum_range_one, Nat.sub_self, Finset.sum_range_one]
      simp only [Nat.choose_self, Nat.sub_zero, one_mul, Nat.cast_one, one_smul]
      have hp := (hm11.mul motzkinSpan_tildeE_H_zero).mul motzkinSpan_H_zero
      have hdeg : (1 : ℤ) + 1 + 0 = 3 * ((1 : ℕ) : ℤ) - 1 := by omega
      have hval : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 6) * (1 / 3) = motzkinLead 1 := by
        dsimp [motzkinLead]
        rw [pow_one, Nat.cast_one, jansonK_one]
        push_cast
        field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rwa [hdeg, hval] at hp
    · rw [motzkinH_rec hr]
      have hquad : MotzkinSpan (3 * (r : ℤ) - 1)
          (∑ i ∈ Finset.Ico 1 r,
            (r.choose i : ℝ) * ((Real.sqrt 3 / 2) * motzkinLead i * motzkinLead (r - i)))
          (∑ i ∈ Finset.Ico 1 r,
            (r.choose i : ℚ) • (motzMono 1 1 * motzkinH i * motzkinH (r - i))) := by
        refine MotzkinSpan.sum _ fun i hi ↦ ?_
        obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
        have h1 := ih i hir hi1
        have h2 := ih (r - i) (by omega) (by omega)
        have hdeg : (1 : ℤ) + (3 * (i : ℤ) - 1) + (3 * ((r - i : ℕ) : ℤ) - 1) =
            3 * (r : ℤ) - 1 := by omega
        have hp := (hm11.mul h1).mul h2
        rw [hdeg] at hp
        simpa using hp.smul (r.choose i : ℚ)
      have hterm_s_pos : ∀ s ∈ Finset.Ico 1 r,
          MotzkinSpan (3 * (r : ℤ) - 1) 0
            (∑ i ∈ Finset.range (r - 1 - s + 1),
              ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) •
                (motzMono 1 1 *
                  (tildeE^[s + 1] (motzkinH i)) * motzkinH (r - 1 - s - i))) := by
        intro s hs
        obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
        simpa using MotzkinSpan.sum _ (α := fun _ ↦ 0) fun i hi ↦ by
          have hi_le : i ≤ r - 1 - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          set j : ℕ := r - 1 - s - i
          have hA : ∃ dA βA,
              dA = (if i = 0 then 2 * (s : ℤ) + 1 else 3 * (i : ℤ) + 2 * (s : ℤ) + 1) ∧
              MotzkinSpan dA βA (tildeE^[s + 1] (motzkinH i)) := by
            rcases i.eq_zero_or_pos with rfl | hi_pos
            · rw [Function.iterate_succ_apply]
              obtain ⟨β, hβ⟩ := motzkinSpan_tildeE_H_zero.tildeE_iter s
              exact ⟨1 + 2 * (s : ℤ), β, by simp; ring, hβ⟩
            · obtain ⟨β, hβ⟩ := (ih i (by omega) hi_pos).tildeE_iter (s + 1)
              exact ⟨(3 * (i : ℤ) - 1) + 2 * ((s + 1 : ℕ) : ℤ), β,
                by simp [hi_pos.ne']; omega, hβ⟩
          have hB : ∃ dB βB, dB = (if j = 0 then (0 : ℤ) else 3 * (j : ℤ) - 1) ∧
              MotzkinSpan dB βB (motzkinH j) := by
            rcases eq_or_ne j 0 with hj0 | hj_ne
            · rw [hj0]
              exact ⟨0, 1 / 3, by simp, motzkinSpan_H_zero⟩
            · have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj_ne
              exact ⟨3 * (j : ℤ) - 1, motzkinLead j, by simp [hj_ne],
                ih j (by omega) hj_pos⟩
          obtain ⟨dA, βA, hdA, hspanA⟩ := hA
          obtain ⟨dB, βB, hdB, hspanB⟩ := hB
          have hlt : 1 + dA + dB < 3 * (r : ℤ) - 1 := by
            rw [hdA, hdB]
            split_ifs <;> omega
          have hprod := ((hm11.mul hspanA).mul hspanB).of_lt hlt
          simpa using hprod.smul (((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ))
      have hs0_sum : MotzkinSpan (3 * (r : ℤ) - 1)
          (((r : ℝ) * (3 * (r : ℝ) - 4) * Real.sqrt 3 / 12) * motzkinLead (r - 1))
          (∑ i ∈ Finset.range (r - 1 - 0 + 1),
            ((r.choose (0 + 1) * (r - 1 - 0).choose i : ℕ) : ℚ) •
              (motzMono 1 1 * (tildeE^[0 + 1] (motzkinH i)) * motzkinH (r - 1 - 0 - i))) := by
        simp only [Nat.sub_zero, zero_add, Function.iterate_one]
        rw [show r - 1 + 1 = (r - 1) + 1 from rfl, Finset.sum_range_succ]
        have hsub_low : MotzkinSpan (3 * (r : ℤ) - 1) 0
            (∑ i ∈ Finset.range (r - 1),
              ((r.choose 1 * (r - 1).choose i : ℕ) : ℚ) •
                (motzMono 1 1 * tildeE (motzkinH i) * motzkinH (r - 1 - i))) := by
          simpa using MotzkinSpan.sum _ (α := fun _ ↦ 0) fun i hi ↦ by
            have hi_lt : i < r - 1 := Finset.mem_range.mp hi
            set j : ℕ := r - 1 - i
            have hj_pos : 1 ≤ j := by omega
            have hB := ih j (by omega) hj_pos
            have hA : ∃ dA βA, dA = (if i = 0 then (1 : ℤ) else 3 * (i : ℤ) + 1) ∧
                MotzkinSpan dA βA (tildeE (motzkinH i)) := by
              rcases i.eq_zero_or_pos with rfl | hi_pos
              · exact ⟨1, Real.sqrt 3 / 6, by simp, motzkinSpan_tildeE_H_zero⟩
              · have hp := (ih i (by omega) hi_pos).tildeE_apply
                rw [show 3 * (i : ℤ) - 1 + 2 = 3 * (i : ℤ) + 1 by omega] at hp
                exact ⟨3 * (i : ℤ) + 1, _, by simp [hi_pos.ne'], hp⟩
            obtain ⟨dA, βA, hdA, hspanA⟩ := hA
            have hlt : 1 + dA + (3 * (j : ℤ) - 1) < 3 * (r : ℤ) - 1 := by
              rw [hdA]
              split_ifs <;> omega
            have hprod := ((hm11.mul hspanA).mul hB).of_lt hlt
            simpa using hprod.smul (((r.choose 1 * (r - 1).choose i : ℕ) : ℚ))
        have htop : MotzkinSpan (3 * (r : ℤ) - 1)
            (((r : ℝ) * (3 * (r : ℝ) - 4) * Real.sqrt 3 / 12) * motzkinLead (r - 1))
            (((r.choose 1 * (r - 1).choose (r - 1) : ℕ) : ℚ) •
              (motzMono 1 1 * tildeE (motzkinH (r - 1)) * motzkinH (r - 1 - (r - 1)))) := by
          rw [Nat.sub_self, Nat.choose_one_right, Nat.choose_self, mul_one]
          have hd_prev := (ih (r - 1) (by omega) (by omega)).tildeE_apply
          rw [show 3 * ((r - 1 : ℕ) : ℤ) - 1 + 2 = 3 * (r : ℤ) - 2 by omega] at hd_prev
          have hprod := ((hm11.mul hd_prev).mul motzkinSpan_H_zero).smul (r : ℚ)
          have hdeg : 1 + (3 * (r : ℤ) - 2) + 0 = 3 * (r : ℤ) - 1 := by omega
          have hval : ((r : ℚ) : ℝ) * ((Real.sqrt 3 / 2) *
              ((((3 * ((r - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / 2) * motzkinLead (r - 1)) *
                (1 / 3)) =
              ((r : ℝ) * (3 * (r : ℝ) - 4) * Real.sqrt 3 / 12) * motzkinLead (r - 1) := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]
            push_cast
            ring
          rwa [hdeg, hval] at hprod
        simpa only [zero_add] using hsub_low.add htop
      have hlin_all : MotzkinSpan (3 * (r : ℤ) - 1)
          (((r : ℝ) * (3 * (r : ℝ) - 4) * Real.sqrt 3 / 12) * motzkinLead (r - 1))
          (∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - 1 - s + 1),
            ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) •
              (motzMono 1 1 * (tildeE^[s + 1] (motzkinH i)) * motzkinH (r - 1 - s - i))) := by
        have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
          ext s
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htail : MotzkinSpan (3 * (r : ℤ) - 1) 0
            (∑ s ∈ Finset.Ico 1 r, ∑ i ∈ Finset.range (r - 1 - s + 1),
              ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) •
                (motzMono 1 1 * (tildeE^[s + 1] (motzkinH i)) * motzkinH (r - 1 - s - i))) := by
          simpa using MotzkinSpan.sum _ (α := fun _ ↦ 0) hterm_s_pos
        simpa only [add_zero] using hs0_sum.add htail
      have hcomb := hquad.add hlin_all
      have hlead_eq :
          (∑ i ∈ Finset.Ico 1 r,
            (r.choose i : ℝ) * ((Real.sqrt 3 / 2) * motzkinLead i * motzkinLead (r - i))) +
            ((r : ℝ) * (3 * (r : ℝ) - 4) * Real.sqrt 3 / 12) * motzkinLead (r - 1) =
            motzkinLead r := by
        have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
        have hfac1 : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp [Nat.factorial_succ]
        have hpow1 :
            (1 / Real.sqrt 3) ^ r = (1 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ (r - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp [pow_succ']
        have hq_eq : ∑ i ∈ Finset.Ico 1 r,
            (r.choose i : ℝ) * ((Real.sqrt 3 / 2) * motzkinLead i * motzkinLead (r - i)) =
            (2 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ r * (r ! : ℝ) *
              ∑ i ∈ Finset.Ico 1 r, (jansonK i : ℝ) * (jansonK (r - i) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
          have hch : (r.choose i : ℝ) * (i ! : ℝ) * ((r - i)! : ℝ) = (r ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir.le
          have hp3 : (1 / Real.sqrt 3) ^ i * (1 / Real.sqrt 3) ^ (r - i) =
              (1 / Real.sqrt 3) ^ r := by
            rw [← pow_add, Nat.add_sub_cancel' hir.le]
          dsimp [motzkinLead]
          calc
            (r.choose i : ℝ) * ((Real.sqrt 3 / 2) *
                ((2 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ i * (i ! : ℝ) * (jansonK i : ℝ)) *
                ((2 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ (r - i) * ((r - i)! : ℝ) *
                  (jansonK (r - i) : ℝ)))
                = ((Real.sqrt 3 / 2) * (2 / Real.sqrt 3) * (2 / Real.sqrt 3)) *
                    ((1 / Real.sqrt 3) ^ i * (1 / Real.sqrt 3) ^ (r - i)) *
                    ((r.choose i : ℝ) * (i ! : ℝ) * ((r - i)! : ℝ)) *
                    ((jansonK i : ℝ) * (jansonK (r - i) : ℝ)) := by ring
            _ = (2 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ r * (r ! : ℝ) *
                  ((jansonK i : ℝ) * (jansonK (r - i) : ℝ)) := by
              rw [hp3, hch]
              field_simp [hs3_ne]
        rw [hq_eq]
        dsimp [motzkinLead]
        rw [jansonK_eq_rec hr]
        push_cast
        rw [hfac1, hpow1]
        field_simp [hs3_ne]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      rwa [hlead_eq] at hcomb

private lemma exists_poly_bound_mul {A B : ℚ⟦X⟧}
    (hA : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ,
      |((PowerSeries.coeff k A : ℚ) : ℝ)| ≤ C * ((k : ℝ) + 1) ^ D)
    (hB : ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ,
      |((PowerSeries.coeff k B : ℚ) : ℝ)| ≤ C * ((k : ℝ) + 1) ^ D) :
    ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ,
      |((PowerSeries.coeff k (A * B) : ℚ) : ℝ)| ≤ C * ((k : ℝ) + 1) ^ D := by
  obtain ⟨CA, hCA, DA, hDA⟩ := hA
  obtain ⟨CB, hCB, DB, hDB⟩ := hB
  refine ⟨CA * CB, mul_nonneg hCA hCB, DA + DB + 1, fun k ↦ ?_⟩
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j B), Rat.cast_sum]
  calc
    |∑ i ∈ Finset.range (k + 1),
        ((PowerSeries.coeff i A * PowerSeries.coeff (k - i) B : ℚ) : ℝ)|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |((PowerSeries.coeff i A : ℚ) : ℝ)| *
              |((PowerSeries.coeff (k - i) B : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Rat.cast_mul, abs_mul]
    _ ≤ ∑ _i ∈ Finset.range (k + 1), CA * CB * ((k : ℝ) + 1) ^ (DA + DB) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1
      have hki_le : ((k - i : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.sub_le k i) 1
      have h1 := (hDA i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hi_le DA) hCA)
      have h2 := (hDB (k - i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hki_le DB) hCB)
      calc
        |((PowerSeries.coeff i A : ℚ) : ℝ)| *
            |((PowerSeries.coeff (k - i) B : ℚ) : ℝ)|
            ≤ (CA * ((k : ℝ) + 1) ^ DA) * (CB * ((k : ℝ) + 1) ^ DB) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = CA * CB * ((k : ℝ) + 1) ^ (DA + DB) := by rw [pow_add]; ring
    _ = CA * CB * ((k : ℝ) + 1) ^ (DA + DB + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        pow_succ']
      ring

private lemma exists_poly_bound_one_sub_three_X_pow (m : ℕ) :
    ∃ C ≥ 0, ∃ D : ℕ, ∀ k : ℕ,
      |((PowerSeries.coeff k ((1 - 3 * PowerSeries.X : ℚ⟦X⟧) ^ m) : ℚ) : ℝ)| ≤
        C * ((k : ℝ) + 1) ^ D := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, 0, fun k ↦ ?_⟩
    rw [pow_zero, pow_zero, mul_one, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    refine exists_poly_bound_mul ih ⟨3, by norm_num, 0, fun k ↦ ?_⟩
    rw [pow_zero, mul_one]
    rcases k with _ | _ | k <;> simp [PowerSeries.coeff_X]

private lemma tendsto_coeff_motzMono_pos {m : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    Tendsto (fun n : ℕ ↦ ((PowerSeries.coeff n (motzMono (m : ℤ) b) : ℚ) : ℝ) /
        ((3 : ℝ) ^ n * (n : ℝ) ^ ((m : ℝ) / 2 - 1)))
      atTop (𝓝 ((Real.sqrt 3 / 2) ^ b / Real.Gamma ((m : ℝ) / 2))) := by
  have hconv := Real.tendsto_convolution_div_pow_mul_rpow (by norm_num : (1 : ℝ) < 3)
    (PowerSeries.tendsto_coeff_invSqrtOneSubThreeX_pow hm)
    (PowerSeries.exists_poly_bound_coeff_invSqrtOneAddX_pow b)
  rw [PowerSeries.tsum_coeff_invSqrtOneAddX_pow_div_three_pow, one_div_mul_eq_div] at hconv
  refine hconv.congr fun n ↦ ?_
  congr 1
  symm
  dsimp [motzMono]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  change ((PowerSeries.coeff n
    (PowerSeries.invSqrtOneSubThreeX ^ m * PowerSeries.invSqrtOneAddX ^ b) : ℚ) : ℝ) = _
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j ↦ PowerSeries.coeff j (PowerSeries.invSqrtOneSubThreeX ^ m) *
      PowerSeries.coeff k (PowerSeries.invSqrtOneAddX ^ b)),
    Rat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Rat.cast_mul _ _

private lemma tendsto_coeff_motzMono_nonpos (k b : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun n : ℕ ↦ ((PowerSeries.coeff n (motzMono (-(k : ℤ)) b) : ℚ) : ℝ) /
        ((3 : ℝ) ^ n * (n : ℝ) ^ γ))
      atTop (𝓝 0) := by
  set v3 : ℚ⟦X⟧ := PowerSeries.posSqrt (1 - 3 * PowerSeries.X)
  have hmono : motzMono (-(k : ℤ)) b = v3 ^ k * PowerSeries.invSqrtOneAddX ^ b := by
    rw [motzMono, val_u3Unit_zpow_neg]
  rw [hmono]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hv3_even : v3 ^ (m + m) = (1 - 3 * PowerSeries.X) ^ m := by
      rw [← two_mul, pow_mul, PowerSeries.posSqrt_sq (by simp)]
    rw [hv3_even]
    have hpoly := exists_poly_bound_mul (exists_poly_bound_one_sub_three_X_pow m)
      (PowerSeries.exists_poly_bound_coeff_invSqrtOneAddX_pow b)
    have hzero := (Real.summable_abs_div_pow_of_poly_bound (by norm_num : (1 : ℝ) < 3)
      hpoly).tendsto_atTop_zero
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ n),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ γ)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (le_mul_of_one_le_right (by positivity) hrpow1)
  · have hv3_odd : v3 ^ (2 * m + 1) * PowerSeries.invSqrtOneAddX ^ b =
        v3 * ((1 - 3 * PowerSeries.X) ^ m * PowerSeries.invSqrtOneAddX ^ b) := by
      rw [pow_succ, pow_mul, PowerSeries.posSqrt_sq (by simp)]
      ring
    rw [hv3_odd]
    set B : ℚ⟦X⟧ := (1 - 3 * PowerSeries.X) ^ m * PowerSeries.invSqrtOneAddX ^ b
    have hB := exists_poly_bound_mul (exists_poly_bound_one_sub_three_X_pow m)
      (PowerSeries.exists_poly_bound_coeff_invSqrtOneAddX_pow b)
    have hconv := Real.tendsto_convolution_div_pow_mul_rpow (by norm_num : (1 : ℝ) < 3)
      PowerSeries.tendsto_coeff_posSqrt_one_sub_three_mul_X hB
    have hdec : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 : ℝ) / 2 - γ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(-(3 : ℝ) / 2 - γ))).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ by
          simp only [Function.comp_def, neg_neg]
    have hprod := hconv.mul hdec
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcoeff_eq : ((PowerSeries.coeff n (v3 * B) : ℚ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          ((PowerSeries.coeff (n - j) v3 : ℚ) : ℝ) * ((PowerSeries.coeff j B : ℚ) : ℝ) := by
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      dsimp only [Prod.swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j i ↦ PowerSeries.coeff i v3 * PowerSeries.coeff j B), Rat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Rat.cast_mul _ _
    have hrpow : (n : ℝ) ^ γ =
        (n : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(-(3 : ℝ) / 2 - γ)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    rw [← hcoeff_eq, hrpow, Real.rpow_neg hn_pos.le]
    field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0),
      (Real.rpow_pos_of_pos hn_pos (-(3 : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hn_pos (-(3 : ℝ) / 2 - γ)).ne']

private lemma MotzkinSpan.tendsto_coeff {d : ℤ} (hd : 2 ≤ d) {α : ℝ} {S : ℚ⟦X⟧}
    (h : MotzkinSpan d α S) :
    Tendsto (fun n : ℕ ↦ ((PowerSeries.coeff n S : ℚ) : ℝ) /
        ((3 : ℝ) ^ n * (n : ℝ) ^ ((d : ℝ) / 2 - 1)))
      atTop (𝓝 (α / Real.Gamma ((d : ℝ) / 2))) := by
  induction h with
  | zero _ =>
    simp only [map_zero, Rat.cast_zero, zero_div]
    exact tendsto_const_nhds
  | @mono_lt a d b ha =>
    rw [zero_div]
    rcases le_or_gt a 0 with ha0 | ha_pos
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, -(k : ℤ) = a := ⟨(-a).toNat, by omega⟩
      have hγ : 0 ≤ (d : ℝ) / 2 - 1 := by
        have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      exact tendsto_coeff_motzMono_nonpos k b hγ
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = a := ⟨a.toNat, Int.toNat_of_nonneg ha_pos.le⟩
      have hm1 : 1 ≤ m := by omega
      have hbase := tendsto_coeff_motzMono_pos hm1 b
      have hexp_neg : ((m : ℝ) - (d : ℝ)) / 2 < 0 := by
        have hlt_real : ((m : ℤ) : ℝ) < (d : ℝ) := Int.cast_lt.mpr ha
        push_cast at hlt_real
        linarith
      have hdec : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((m : ℝ) - (d : ℝ)) / 2)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(((m : ℝ) - (d : ℝ)) / 2))).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ by
            simp only [Function.comp_def, neg_neg]
      have hprod := hbase.mul hdec
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hrpow : (n : ℝ) ^ ((d : ℝ) / 2 - 1) =
          (n : ℝ) ^ ((m : ℝ) / 2 - 1) * (n : ℝ) ^ (-(((m : ℝ) - (d : ℝ)) / 2)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      rw [hrpow, Real.rpow_neg hn_pos.le]
      field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0),
        (Real.rpow_pos_of_pos hn_pos ((m : ℝ) / 2 - 1)).ne',
        (Real.rpow_pos_of_pos hn_pos (((m : ℝ) - (d : ℝ)) / 2)).ne']
  | mono_eq d b =>
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = d := ⟨d.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hm1 : 1 ≤ m := by omega
    simpa only [Int.cast_natCast] using tendsto_coeff_motzMono_pos hm1 b
  | add _ _ ih₁ ih₂ =>
    rw [add_div]
    refine ((ih₁ hd).add (ih₂ hd)).congr fun n ↦ ?_
    rw [map_add, Rat.cast_add, add_div]
  | smul q _ ih =>
    rw [mul_div_assoc]
    refine ((ih hd).const_mul (q : ℝ)).congr fun n ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, Rat.cast_mul, mul_div_assoc]

/-- **Raw scaled Motzkin area moment limit**: for every `r : ℕ`, the raw `r`-th moment of the area
under a uniformly random Motzkin excursion of length `n`, divided by
`((2 / 3) ^ (1 / 2) * n ^ (3 / 2)) ^ r`, converges as `n → ∞` to `brownianExcursionMoment r`. -/
theorem tendsto_motzkinRawMoment_div_rpow (r : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (motzkinRawMoment r n : ℝ) /
          (((2 / 3 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ r))
      atTop (𝓝 (brownianExcursionMoment r)) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [brownianExcursionMoment_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [motzkinRawMoment_zero]
  · have hd : (2 : ℤ) ≤ 3 * (r : ℤ) - 1 := by omega
    have hH := ((motzkinSpan_motzkinH hr).tendsto_coeff hd).comp (tendsto_add_atTop_nat 2)
    have hd_real : ((3 * (r : ℤ) - 1 : ℤ) : ℝ) / 2 = (3 * (r : ℝ) - 1) / 2 := by
      push_cast
      rfl
    rw [hd_real] at hH
    set γ : ℝ := (3 * (r : ℝ) - 1) / 2 - 1
    set cScale : ℝ := ((2 / 3 : ℝ) ^ ((1 : ℝ) / 2)) ^ r
    have hcScale_pos : 0 < cScale := by dsimp [cScale]; positivity
    have hprod := (((hH.const_mul 9).mul (tendsto_add_div_rpow_one 2 γ)).mul
      Nat.tendsto_three_pow_div_motzkin_mul_rpow).const_mul cScale⁻¹
    have hlim : cScale⁻¹ * (((9 * (motzkinLead r / Real.Gamma ((3 * (r : ℝ) - 1) / 2))) * 1) *
        (2 * Real.sqrt Real.pi / (3 * Real.sqrt 3))) = brownianExcursionMoment r := by
      rw [brownianExcursionMoment_def]
      dsimp [motzkinLead, cScale]
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
      have hG : Real.Gamma ((3 * (r : ℝ) - 1) / 2) ≠ 0 :=
        Real.Gamma_three_mul_sub_one_div_two_ne_zero r
      have hc_eq : ((2 / 3 : ℝ) ^ ((1 : ℝ) / 2)) ^ r =
          (Real.sqrt 2) ^ r / (Real.sqrt 3) ^ r := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two, div_pow]
      have hs2_pow : ((Real.sqrt 2) ^ r)⁻¹ = (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_neg zero_le_two]
        congr 1
        ring
      rw [hc_eq, inv_div, one_div, inv_pow]
      calc
        ((Real.sqrt 3) ^ r / (Real.sqrt 2) ^ r) *
            (9 * ((2 / Real.sqrt 3) * ((Real.sqrt 3) ^ r)⁻¹ * (r ! : ℝ) * (jansonK r : ℝ) /
              Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * 1 *
              (2 * Real.sqrt Real.pi / (3 * Real.sqrt 3)))
            = (4 * Real.sqrt Real.pi * ((Real.sqrt 2) ^ r)⁻¹ * (r ! : ℝ) /
                Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * (jansonK r : ℝ) *
                (3 / (Real.sqrt 3 * Real.sqrt 3)) := by
              field_simp [hs2_ne, hs3_ne, hG]
              ring
        _ = (4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(r : ℝ) / 2) * (r ! : ℝ) /
              Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * (jansonK r : ℝ) := by
              rw [hs2_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3),
                div_self (by norm_num : (3 : ℝ) ≠ 0), mul_one]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmot_ne : (Nat.motzkin n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.motzkin_pos n).ne'
    have hnr_eq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ r = (n : ℝ) ^ γ * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) r, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1
      dsimp [γ]
      ring
    change cScale⁻¹ * (((9 * (((PowerSeries.coeff (n + 2) (motzkinH r) : ℚ) : ℝ) /
        ((3 : ℝ) ^ (n + 2) * ((n + 2 : ℕ) : ℝ) ^ γ))) *
        (((n + 2 : ℕ) : ℝ) / (n : ℝ)) ^ γ) *
        ((3 : ℝ) ^ n / ((Nat.motzkin n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)))) = _
    rw [coeff_add_two_motzkinH, motzkinRawMoment_def, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, mul_pow, hnr_eq, pow_add (3 : ℝ) n 2, show (3 : ℝ) ^ 2 = 9 by norm_num,
      Real.div_rpow hn2_pos.le hn_pos.le]
    have hn2_ne : ((n + 2 : ℕ) : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn2_pos _).ne'
    have hnγ_ne : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hn3_ne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h3_ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hmot_ne, hcScale_pos.ne', hn2_ne, hnγ_ne, hn3_ne, h3_ne]
    ring

end Papers.arxiv_2405_03079
