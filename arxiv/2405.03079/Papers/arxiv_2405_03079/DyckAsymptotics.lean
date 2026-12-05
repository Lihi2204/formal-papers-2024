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
# Singular Expansion and Raw Scaling Limits of Dyck Area Moments

Algebraic-differential singular expansion of the generating series for `r`-th power sums of areas
under Dyck excursions in powers of `(1 - 4 X)⁻¹/²`, and asymptotic convergence of the scaled raw
Dyck area moments to Janson's Brownian excursion area moments for all moment orders `r : ℕ` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03079.tendsto_dyckRawMoment_div_rpow`: for every `r : ℕ`, the raw `r`-th
  moment of the area under a uniformly random Dyck excursion of semilength `n`, divided by
  `(2 * n) ^ (3 * r / 2)`, converges as `n → ∞` to `brownianExcursionMoment r`.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 110–125):
- Raw Dyck moment scaling limits to Janson's Brownian excursion area moments:
  `Papers.arxiv_2405_03079.tendsto_dyckRawMoment_div_rpow`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2405_03079

open Combinatorics Filter
open scoped Topology

/-! ### Euler differential operators on formal power series over `ℚ` -/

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

/-! ### Dyck generating-series singular expansion and raw moment limits -/

private noncomputable def dyckOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  2 * eulerOp f + f

private lemma coeff_two_mul (g : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (2 * g) = 2 * PowerSeries.coeff n g := by
  rw [show (2 : ℚ⟦X⟧) * g = (2 : ℚ) • g by rw [Algebra.smul_def, map_ofNat],
    PowerSeries.coeff_smul, smul_eq_mul]

private lemma coeff_dyckOp_iter (s : ℕ) (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dyckOp^[s] f) =
      (2 * (n : ℚ) + 1) ^ s * PowerSeries.coeff n f := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    dsimp [dyckOp]
    rw [map_add, coeff_two_mul, coeff_eulerOp, ih, pow_succ']
    ring

private noncomputable def tildeD (g : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  2 * eulerOp g - g

private lemma tildeD_zero : tildeD 0 = 0 := by
  simp [tildeD, eulerOp_zero]

private lemma tildeD_add (f g : ℚ⟦X⟧) : tildeD (f + g) = tildeD f + tildeD g := by
  dsimp [tildeD]
  rw [eulerOp_add]
  ring

private lemma tildeD_smul (q : ℚ) (f : ℚ⟦X⟧) : tildeD (q • f) = q • tildeD f := by
  ext n
  simp only [tildeD, map_sub, PowerSeries.coeff_smul, smul_eq_mul, coeff_two_mul, eulerOp_smul]
  ring

private lemma tildeD_two_mul_X (f : ℚ⟦X⟧) :
    tildeD (2 * PowerSeries.X * f) = 2 * PowerSeries.X * dyckOp f := by
  have hcoeff : ∀ g : ℚ⟦X⟧, ∀ k : ℕ,
      PowerSeries.coeff (k + 1) (2 * PowerSeries.X * g) = 2 * PowerSeries.coeff k g :=
    fun g k ↦ by rw [mul_assoc, coeff_two_mul, PowerSeries.coeff_succ_X_mul]
  have hzero : ∀ g : ℚ⟦X⟧, PowerSeries.coeff 0 (2 * PowerSeries.X * g) = 0 := fun g ↦ by
    rw [mul_assoc, coeff_two_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  ext n
  cases n with
  | zero =>
    rw [tildeD, map_sub, coeff_two_mul, coeff_eulerOp, hzero, hzero]
    ring
  | succ k =>
    rw [tildeD, map_sub, coeff_two_mul, coeff_eulerOp, hcoeff, hcoeff]
    dsimp [dyckOp]
    rw [map_add, coeff_two_mul, coeff_eulerOp]
    push_cast
    ring

private lemma tildeD_iter_two_mul_X (s : ℕ) (f : ℚ⟦X⟧) :
    tildeD^[s] (2 * PowerSeries.X * f) = 2 * PowerSeries.X * (dyckOp^[s] f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tildeD_two_mul_X]

private lemma tildeD_invSqrtOneSubFourX_pow (m : ℕ) :
    tildeD (PowerSeries.invSqrtOneSubFourX ^ m) =
      (m : ℚ) • PowerSeries.invSqrtOneSubFourX ^ (m + 2) -
        ((m : ℚ) + 1) • PowerSeries.invSqrtOneSubFourX ^ m := by
  set u : ℚ⟦X⟧ := PowerSeries.invSqrtOneSubFourX
  have hu : 2 * eulerOp u = u ^ 3 - u := by
    ext n
    rw [coeff_two_mul, eulerOp, PowerSeries.X_mul_derivative_invSqrtOneSubFourX,
      PowerSeries.coeff_smul, smul_eq_mul]
    ring
  rcases m with _ | k
  · simp [tildeD, eulerOp_one]
  · dsimp [tildeD]
    rw [eulerOp_pow, Nat.add_sub_cancel,
      show 2 * (((k + 1 : ℕ) : ℚ) • (u ^ k * eulerOp u)) =
        ((k + 1 : ℕ) : ℚ) • (u ^ k * (2 * eulerOp u)) by
        rw [Algebra.smul_def, Algebra.smul_def]; ring,
      hu, show u ^ k * (u ^ 3 - u) = u ^ (k + 3) - u ^ (k + 1) by
        rw [mul_sub, ← pow_add, ← pow_succ],
      smul_sub]
    ext n
    simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring

private def dyckGF (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dyckAreaPowerSum r n : ℚ)

private noncomputable def dyckPhi (r : ℕ) : ℚ⟦X⟧ :=
  2 * PowerSeries.X * dyckGF r

private lemma coeff_succ_dyckPhi (r n : ℕ) :
    PowerSeries.coeff (n + 1) (dyckPhi r) = 2 * (dyckAreaPowerSum r n : ℚ) := by
  rw [dyckPhi, mul_assoc, coeff_two_mul, PowerSeries.coeff_succ_X_mul, dyckGF,
    PowerSeries.coeff_mk]

private lemma dyckGF_zero :
    dyckGF 0 = PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) := by
  ext n
  simp [dyckGF, dyckAreaPowerSum_zero]

private lemma dyckGF_eq_sum {r : ℕ} (hr : 1 ≤ r) :
    dyckGF r = PowerSeries.X * ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
      ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
        (dyckOp^[s] (dyckGF i) * dyckGF (r - s - i)) := by
  ext n
  cases n with
  | zero =>
    rw [dyckGF, PowerSeries.coeff_mk, dyckAreaPowerSum_zero_right hr, Nat.cast_zero,
      PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [dyckGF, PowerSeries.coeff_mk, dyckAreaPowerSum_succ, PowerSeries.coeff_succ_X_mul,
      map_sum]
    have hrhs : ∑ s ∈ Finset.range (r + 1),
        PowerSeries.coeff m (∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
            (dyckOp^[s] (dyckGF i) * dyckGF (r - s - i))) =
        ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1), ∑ k ∈ Finset.range (m + 1),
          (r.choose s : ℚ) * ((r - s).choose i : ℚ) * (2 * (k : ℚ) + 1) ^ s *
            (dyckAreaPowerSum i k : ℚ) * (dyckAreaPowerSum (r - s - i) (m - k) : ℚ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ PowerSeries.coeff x (dyckOp^[s] (dyckGF i)) *
            PowerSeries.coeff y (dyckGF (r - s - i))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_dyckOp_iter, dyckGF, dyckGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      push_cast
      ring
    rw [hrhs, Finset.sum_comm]
    simp_rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring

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

private lemma dyckPhi_rec {r : ℕ} (hr : 1 ≤ r) :
    dyckPhi r =
      (∑ i ∈ Finset.Ico 1 r,
          ((r.choose i : ℚ) / 2) •
            (PowerSeries.invSqrtOneSubFourX * dyckPhi i * dyckPhi (r - i))) +
        ∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - 1 - s + 1),
          (((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) / 2) •
            (PowerSeries.invSqrtOneSubFourX *
              (tildeD^[s + 1] (dyckPhi i)) * dyckPhi (r - 1 - s - i)) := by
  set u : ℚ⟦X⟧ := PowerSeries.invSqrtOneSubFourX
  have hsum := dyckGF_eq_sum hr
  rw [Finset.sum_range_succ'] at hsum
  have hs0 : ∑ i ∈ Finset.range (r - 0 + 1),
      ((r.choose 0 * (r - 0).choose i : ℕ) : ℚ) •
        (dyckOp^[0] (dyckGF i) * dyckGF (r - 0 - i)) =
      2 * dyckGF 0 * dyckGF r +
        ∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ) • (dyckGF i * dyckGF (r - i)) := by
    simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul, Function.iterate_zero, id_eq]
    rw [sum_range_split_ends hr]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_smul]
    linear_combination
  rw [hs0] at hsum
  have hsub : (1 - 2 * PowerSeries.X * dyckGF 0) * dyckGF r =
      PowerSeries.X * (∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ) • (dyckGF i * dyckGF (r - i))) +
        PowerSeries.X * ∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - (s + 1) + 1),
          ((r.choose (s + 1) * (r - (s + 1)).choose i : ℕ) : ℚ) •
            (dyckOp^[s + 1] (dyckGF i) * dyckGF (r - (s + 1) - i)) := by
    linear_combination hsum
  have hinv : u * (1 - 2 * PowerSeries.X * dyckGF 0) = 1 := by
    rw [mul_comm, dyckGF_zero]
    exact PowerSeries.one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX
  have hFr : dyckGF r = u * ((1 - 2 * PowerSeries.X * dyckGF 0) * dyckGF r) := by
    rw [← mul_assoc, hinv, one_mul]
  rw [dyckPhi, hFr, hsub]
  have hsmul_half : ∀ (c : ℚ) (A B : ℚ⟦X⟧),
      2 * PowerSeries.X * (u * (PowerSeries.X * (c • (A * B)))) =
        (c / 2) • (u * (2 * PowerSeries.X * A) * (2 * PowerSeries.X * B)) := fun c A B ↦ by
    ext n
    rw [show 2 * PowerSeries.X * (u * (PowerSeries.X * (c • (A * B)))) =
        c • (2 * (PowerSeries.X ^ 2 * u * A * B)) by
        rw [Algebra.smul_def, Algebra.smul_def]; ring,
      show (c / 2) • (u * (2 * PowerSeries.X * A) * (2 * PowerSeries.X * B)) =
        (c / 2) • (2 * (2 * (PowerSeries.X ^ 2 * u * A * B))) by
        congr 1; ring,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      coeff_two_mul, coeff_two_mul, coeff_two_mul]
    ring
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [dyckPhi] using hsmul_half (r.choose i : ℚ) (dyckGF i) (dyckGF (r - i))
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub_eq : r - (s + 1) = r - 1 - s := by omega
    rw [hsub_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [dyckPhi, tildeD_iter_two_mul_X] using
      hsmul_half ((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ)
        (dyckOp^[s + 1] (dyckGF i)) (dyckGF (r - 1 - s - i))

private lemma invSqrtOneSubFourX_mul_dyckPhi_zero :
    PowerSeries.invSqrtOneSubFourX * dyckPhi 0 = PowerSeries.invSqrtOneSubFourX - 1 := by
  have h := PowerSeries.one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX
  rw [← dyckGF_zero, ← dyckPhi] at h
  linear_combination -h

private lemma tildeD_dyckPhi_zero :
    tildeD (dyckPhi 0) = PowerSeries.invSqrtOneSubFourX - 1 := by
  set u : ℚ⟦X⟧ := PowerSeries.invSqrtOneSubFourX
  have hu : u = eulerOp (dyckGF 0) + dyckGF 0 := by
    dsimp [u, eulerOp]
    rw [dyckGF_zero]
    exact PowerSeries.invSqrtOneSubFourX_eq_X_mul_derivative_add_catalanSeries
  have hop : dyckOp (dyckGF 0) = 2 * u - dyckGF 0 := by
    dsimp [dyckOp]
    linear_combination -2 * hu
  have h4Xu : 4 * PowerSeries.X * u = u - 1 + 2 * PowerSeries.X * dyckGF 0 := by
    have h1 : (1 - 2 * PowerSeries.X * dyckGF 0) * u = 1 := by
      rw [dyckGF_zero]
      exact PowerSeries.one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX
    have h2 : (1 - 4 * PowerSeries.X) * u ^ 2 = 1 :=
      PowerSeries.one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq
    have h3 : (1 - 4 * PowerSeries.X) * u = 1 - 2 * PowerSeries.X * dyckGF 0 := by
      calc
        (1 - 4 * PowerSeries.X) * u
            = ((1 - 4 * PowerSeries.X) * u ^ 2) * (1 - 2 * PowerSeries.X * dyckGF 0) := by
              linear_combination -(1 - 4 * PowerSeries.X) * u * h1
        _ = 1 - 2 * PowerSeries.X * dyckGF 0 := by rw [h2, one_mul]
    linear_combination -h3
  rw [dyckPhi, tildeD_two_mul_X, hop]
  linear_combination h4Xu

private inductive DyckSpan : ℕ → ℚ → ℚ⟦X⟧ → Prop
  | zero (d : ℕ) : DyckSpan d 0 0
  | mono_lt {m d : ℕ} (h : m < d) : DyckSpan d 0 (PowerSeries.invSqrtOneSubFourX ^ m)
  | mono_eq (d : ℕ) : DyckSpan d 1 (PowerSeries.invSqrtOneSubFourX ^ d)
  | add {d : ℕ} {α₁ α₂ : ℚ} {S₁ S₂ : ℚ⟦X⟧} :
      DyckSpan d α₁ S₁ → DyckSpan d α₂ S₂ → DyckSpan d (α₁ + α₂) (S₁ + S₂)
  | smul {d : ℕ} {α : ℚ} {S : ℚ⟦X⟧} (q : ℚ) :
      DyckSpan d α S → DyckSpan d (q * α) (q • S)

private lemma DyckSpan.sub {d : ℕ} {α₁ α₂ : ℚ} {S₁ S₂ : ℚ⟦X⟧}
    (h₁ : DyckSpan d α₁ S₁) (h₂ : DyckSpan d α₂ S₂) :
    DyckSpan d (α₁ - α₂) (S₁ - S₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℚ S₂, show -α₂ = (-1 : ℚ) * α₂ by ring]
  exact h₁.add (h₂.smul (-1))

private lemma DyckSpan.of_lt {d d' : ℕ} {α : ℚ} {S : ℚ⟦X⟧}
    (h : DyckSpan d α S) (hlt : d < d') : DyckSpan d' 0 S := by
  induction h with
  | zero _ => exact .zero d'
  | mono_lt hm => exact .mono_lt (hm.trans hlt)
  | mono_eq _ => exact .mono_lt hlt
  | add _ _ ih₁ ih₂ => simpa using (ih₁ hlt).add (ih₂ hlt)
  | smul q _ ih => simpa using (ih hlt).smul q

private lemma DyckSpan.sum {ι : Type*} (s : Finset ι) {d : ℕ} {α : ι → ℚ} {S : ι → ℚ⟦X⟧}
    (h : ∀ i ∈ s, DyckSpan d (α i) (S i)) :
    DyckSpan d (∑ i ∈ s, α i) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DyckSpan.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma DyckSpan.pow_mul_lt {m d₁ d₂ : ℕ} {α₂ : ℚ} {S₂ : ℚ⟦X⟧}
    (hm : m < d₁) (h₂ : DyckSpan d₂ α₂ S₂) :
    DyckSpan (d₁ + d₂) 0 (PowerSeries.invSqrtOneSubFourX ^ m * S₂) := by
  induction h₂ with
  | zero _ => rw [mul_zero]; exact .zero _
  | @mono_lt m₂ _ hm₂ => rw [← pow_add]; exact .mono_lt (by omega)
  | mono_eq _ => rw [← pow_add]; exact .mono_lt (by omega)
  | add _ _ ih₁ ih₂ => rw [mul_add]; simpa using ih₁.add ih₂
  | smul q _ ih => rw [mul_smul_comm]; simpa using ih.smul q

private lemma DyckSpan.pow_mul_eq (d₁ : ℕ) {d₂ : ℕ} {α₂ : ℚ} {S₂ : ℚ⟦X⟧}
    (h₂ : DyckSpan d₂ α₂ S₂) :
    DyckSpan (d₁ + d₂) α₂ (PowerSeries.invSqrtOneSubFourX ^ d₁ * S₂) := by
  induction h₂ with
  | zero _ => rw [mul_zero]; exact .zero _
  | @mono_lt m₂ _ hm₂ => rw [← pow_add]; exact .mono_lt (by omega)
  | mono_eq _ => rw [← pow_add]; exact .mono_eq _
  | add _ _ ih₁ ih₂ => rw [mul_add]; exact ih₁.add ih₂
  | smul q _ ih => rw [mul_smul_comm]; exact ih.smul q

private lemma DyckSpan.mul {d₁ d₂ : ℕ} {α₁ α₂ : ℚ} {S₁ S₂ : ℚ⟦X⟧}
    (h₁ : DyckSpan d₁ α₁ S₁) (h₂ : DyckSpan d₂ α₂ S₂) :
    DyckSpan (d₁ + d₂) (α₁ * α₂) (S₁ * S₂) := by
  induction h₁ with
  | zero _ =>
    rw [zero_mul, zero_mul]
    exact .zero _
  | @mono_lt m₁ _ hm₁ =>
    rw [zero_mul]
    exact DyckSpan.pow_mul_lt hm₁ h₂
  | mono_eq d₁ =>
    rw [one_mul]
    exact DyckSpan.pow_mul_eq d₁ h₂
  | add _ _ ih₁ ih₂ =>
    rw [add_mul, add_mul]
    exact ih₁.add ih₂
  | smul q _ ih =>
    rw [smul_mul_assoc, mul_assoc]
    exact ih.smul q

private lemma DyckSpan.tildeD_apply {d : ℕ} {α : ℚ} {S : ℚ⟦X⟧} (h : DyckSpan d α S) :
    DyckSpan (d + 2) ((d : ℚ) * α) (tildeD S) := by
  induction h with
  | zero d =>
    rw [tildeD_zero, mul_zero]
    exact .zero (d + 2)
  | @mono_lt m d hm =>
    rw [tildeD_invSqrtOneSubFourX_pow, mul_zero]
    have h1 : DyckSpan (d + 2) 0 ((m : ℚ) • PowerSeries.invSqrtOneSubFourX ^ (m + 2)) := by
      simpa using (DyckSpan.mono_lt (d := d + 2) (by omega : m + 2 < d + 2)).smul (m : ℚ)
    have h2 : DyckSpan (d + 2) 0 (((m : ℚ) + 1) • PowerSeries.invSqrtOneSubFourX ^ m) := by
      simpa using (DyckSpan.mono_lt (d := d + 2) (by omega : m < d + 2)).smul ((m : ℚ) + 1)
    simpa using h1.sub h2
  | mono_eq d =>
    rw [tildeD_invSqrtOneSubFourX_pow, mul_one]
    have h1 : DyckSpan (d + 2) (d : ℚ) ((d : ℚ) • PowerSeries.invSqrtOneSubFourX ^ (d + 2)) := by
      simpa using (DyckSpan.mono_eq (d + 2)).smul (d : ℚ)
    have h2 : DyckSpan (d + 2) 0 (((d : ℚ) + 1) • PowerSeries.invSqrtOneSubFourX ^ d) := by
      simpa using (DyckSpan.mono_lt (d := d + 2) (by omega : d < d + 2)).smul ((d : ℚ) + 1)
    simpa using h1.sub h2
  | add _ _ ih₁ ih₂ =>
    rw [tildeD_add, mul_add]
    exact ih₁.add ih₂
  | smul q _ ih =>
    rw [tildeD_smul, mul_left_comm]
    exact ih.smul q

private lemma DyckSpan.tildeD_iter {d : ℕ} {α : ℚ} {S : ℚ⟦X⟧} (h : DyckSpan d α S) (s : ℕ) :
    ∃ β : ℚ, DyckSpan (d + 2 * s) β (tildeD^[s] S) := by
  induction s with
  | zero => exact ⟨α, h⟩
  | succ s ih =>
    obtain ⟨β, hβ⟩ := ih
    refine ⟨((d + 2 * s : ℕ) : ℚ) * β, ?_⟩
    rw [Function.iterate_succ_apply', show d + 2 * (s + 1) = d + 2 * s + 2 by omega]
    exact hβ.tildeD_apply

private lemma dyckSpan_u_sub_one : DyckSpan 1 1 (PowerSeries.invSqrtOneSubFourX - 1) := by
  have h0 : DyckSpan 1 0 (1 : ℚ⟦X⟧) := by
    simpa using DyckSpan.mono_lt (m := 0) (d := 1) zero_lt_one
  have h1 : DyckSpan 1 1 PowerSeries.invSqrtOneSubFourX := by
    simpa using DyckSpan.mono_eq 1
  simpa using h1.sub h0

private def dyckLead (r : ℕ) : ℚ :=
  2 * (2 : ℚ) ^ r * (r ! : ℚ) * jansonK r

private lemma dyckSpan_dyckPhi {r : ℕ} (hr : 1 ≤ r) :
    DyckSpan (3 * r - 1) (dyckLead r) (dyckPhi r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have hu1 : DyckSpan 1 1 PowerSeries.invSqrtOneSubFourX := by
      simpa using DyckSpan.mono_eq 1
    have hu_phi0 : DyckSpan 1 1 (PowerSeries.invSqrtOneSubFourX * dyckPhi 0) := by
      rw [invSqrtOneSubFourX_mul_dyckPhi_zero]
      exact dyckSpan_u_sub_one
    have hd_phi0 : DyckSpan 1 1 (tildeD (dyckPhi 0)) := by
      rw [tildeD_dyckPhi_zero]
      exact dyckSpan_u_sub_one
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [dyckPhi_rec le_rfl, show Finset.Ico 1 1 = ∅ from rfl, Finset.sum_empty, zero_add,
        Finset.sum_range_one, Nat.sub_self, Finset.sum_range_one]
      simp only [Nat.choose_self, Nat.sub_zero, one_mul, Nat.cast_one]
      have hmul : DyckSpan 2 1
          (PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi 0) * dyckPhi 0) := by
        rw [show PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi 0) * dyckPhi 0 =
          tildeD (dyckPhi 0) * (PowerSeries.invSqrtOneSubFourX * dyckPhi 0) by ring]
        simpa using hd_phi0.mul hu_phi0
      have hlead : (1 / 2 : ℚ) * 1 = dyckLead 1 := by
        simp [dyckLead]
        norm_num
      have hp := hmul.smul (1 / 2 : ℚ)
      rwa [hlead] at hp
    · rw [dyckPhi_rec hr]
      have hquad : DyckSpan (3 * r - 1)
          (∑ i ∈ Finset.Ico 1 r, ((r.choose i : ℚ) / 2) * (dyckLead i * dyckLead (r - i)))
          (∑ i ∈ Finset.Ico 1 r, ((r.choose i : ℚ) / 2) •
            (PowerSeries.invSqrtOneSubFourX * dyckPhi i * dyckPhi (r - i))) := by
        refine DyckSpan.sum _ fun i hi ↦ ?_
        obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
        have h1 := ih i hir hi1
        have h2 := ih (r - i) (by omega) (by omega)
        have hdeg : 1 + (3 * i - 1) + (3 * (r - i) - 1) = 3 * r - 1 := by omega
        have hp := (hu1.mul h1).mul h2
        rw [hdeg, one_mul] at hp
        exact hp.smul ((r.choose i : ℚ) / 2)
      have hterm_s_pos : ∀ s ∈ Finset.Ico 1 r,
          DyckSpan (3 * r - 1) 0
            (∑ i ∈ Finset.range (r - 1 - s + 1),
              (((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) / 2) •
                (PowerSeries.invSqrtOneSubFourX *
                  (tildeD^[s + 1] (dyckPhi i)) * dyckPhi (r - 1 - s - i))) := by
        intro s hs
        obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
        simpa using DyckSpan.sum _ (α := fun _ ↦ 0) fun i hi ↦ by
          have hi_le : i ≤ r - 1 - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          set j : ℕ := r - 1 - s - i
          have hA : ∃ dA βA, dA = (if i = 0 then 2 * s + 1 else 3 * i + 2 * s + 1) ∧
              DyckSpan dA βA (tildeD^[s + 1] (dyckPhi i)) := by
            rcases i.eq_zero_or_pos with rfl | hi_pos
            · rw [Function.iterate_succ_apply]
              obtain ⟨β, hβ⟩ := hd_phi0.tildeD_iter s
              exact ⟨1 + 2 * s, β, by simp; omega, hβ⟩
            · obtain ⟨β, hβ⟩ := (ih i (by omega) hi_pos).tildeD_iter (s + 1)
              exact ⟨(3 * i - 1) + 2 * (s + 1), β, by simp [hi_pos.ne']; omega, hβ⟩
          have hB : ∃ dB βB, dB = (if j = 0 then 1 else 3 * j) ∧
              DyckSpan dB βB (PowerSeries.invSqrtOneSubFourX * dyckPhi j) := by
            rcases eq_or_ne j 0 with hj0 | hj_ne
            · rw [hj0]
              exact ⟨1, 1, by simp, hu_phi0⟩
            · have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj_ne
              exact ⟨1 + (3 * j - 1), dyckLead j, by simp [hj_ne]; omega,
                by simpa using hu1.mul (ih j (by omega) hj_pos)⟩
          obtain ⟨dA, βA, hdA, hspanA⟩ := hA
          obtain ⟨dB, βB, hdB, hspanB⟩ := hB
          have hlt : dA + dB < 3 * r - 1 := by
            rw [hdA, hdB]
            split_ifs <;> omega
          have hprod : DyckSpan (3 * r - 1) 0
              (PowerSeries.invSqrtOneSubFourX * (tildeD^[s + 1] (dyckPhi i)) * dyckPhi j) := by
            rw [show PowerSeries.invSqrtOneSubFourX * (tildeD^[s + 1] (dyckPhi i)) * dyckPhi j =
              (tildeD^[s + 1] (dyckPhi i)) * (PowerSeries.invSqrtOneSubFourX * dyckPhi j) by ring]
            exact (hspanA.mul hspanB).of_lt hlt
          simpa using hprod.smul ((((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) / 2))
      have hs0_sum : DyckSpan (3 * r - 1)
          (((r : ℚ) * (3 * (r : ℚ) - 4) / 2) * dyckLead (r - 1))
          (∑ i ∈ Finset.range (r - 1 - 0 + 1),
            (((r.choose (0 + 1) * (r - 1 - 0).choose i : ℕ) : ℚ) / 2) •
              (PowerSeries.invSqrtOneSubFourX *
                (tildeD^[0 + 1] (dyckPhi i)) * dyckPhi (r - 1 - 0 - i))) := by
        simp only [Nat.sub_zero, zero_add, Function.iterate_one]
        rw [show r - 1 + 1 = (r - 1) + 1 from rfl, Finset.sum_range_succ]
        have hsub_low : DyckSpan (3 * r - 1) 0
            (∑ i ∈ Finset.range (r - 1),
              (((r.choose 1 * (r - 1).choose i : ℕ) : ℚ) / 2) •
                (PowerSeries.invSqrtOneSubFourX *
                  tildeD (dyckPhi i) * dyckPhi (r - 1 - i))) := by
          simpa using DyckSpan.sum _ (α := fun _ ↦ 0) fun i hi ↦ by
            have hi_lt : i < r - 1 := Finset.mem_range.mp hi
            set j : ℕ := r - 1 - i
            have hj_pos : 1 ≤ j := by omega
            have hB : DyckSpan (3 * j) (dyckLead j)
                (PowerSeries.invSqrtOneSubFourX * dyckPhi j) := by
              have hp := hu1.mul (ih j (by omega) hj_pos)
              rwa [show 1 + (3 * j - 1) = 3 * j by omega, one_mul] at hp
            have hA : ∃ dA βA, dA = (if i = 0 then 1 else 3 * i + 1) ∧
                DyckSpan dA βA (tildeD (dyckPhi i)) := by
              rcases i.eq_zero_or_pos with rfl | hi_pos
              · exact ⟨1, 1, by simp, hd_phi0⟩
              · have hp := (ih i (by omega) hi_pos).tildeD_apply
                rw [show 3 * i - 1 + 2 = 3 * i + 1 by omega] at hp
                exact ⟨3 * i + 1, _, by simp [hi_pos.ne'], hp⟩
            obtain ⟨dA, βA, hdA, hspanA⟩ := hA
            have hlt : dA + 3 * j < 3 * r - 1 := by
              rw [hdA]
              split_ifs <;> omega
            have hprod : DyckSpan (3 * r - 1) 0
                (PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi i) * dyckPhi j) := by
              rw [show PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi i) * dyckPhi j =
                tildeD (dyckPhi i) * (PowerSeries.invSqrtOneSubFourX * dyckPhi j) by ring]
              exact (hspanA.mul hB).of_lt hlt
            simpa using hprod.smul ((((r.choose 1 * (r - 1).choose i : ℕ) : ℚ) / 2))
        have htop : DyckSpan (3 * r - 1)
            (((r : ℚ) * (3 * (r : ℚ) - 4) / 2) * dyckLead (r - 1))
            ((((r.choose 1 * (r - 1).choose (r - 1) : ℕ) : ℚ) / 2) •
              (PowerSeries.invSqrtOneSubFourX *
                tildeD (dyckPhi (r - 1)) * dyckPhi (r - 1 - (r - 1)))) := by
          rw [Nat.sub_self, Nat.choose_one_right, Nat.choose_self, mul_one]
          have hd_prev := (ih (r - 1) (by omega) (by omega)).tildeD_apply
          rw [show 3 * (r - 1) - 1 + 2 = 3 * r - 2 by omega] at hd_prev
          have hprod : DyckSpan (3 * r - 1) (((3 * (r - 1) - 1 : ℕ) : ℚ) * dyckLead (r - 1))
              (PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi (r - 1)) * dyckPhi 0) := by
            rw [show PowerSeries.invSqrtOneSubFourX * tildeD (dyckPhi (r - 1)) * dyckPhi 0 =
              tildeD (dyckPhi (r - 1)) * (PowerSeries.invSqrtOneSubFourX * dyckPhi 0) by ring]
            have hp := hd_prev.mul hu_phi0
            rwa [show 3 * r - 2 + 1 = 3 * r - 1 by omega, mul_one] at hp
          have hcast : ((r : ℚ) / 2) * (((3 * (r - 1) - 1 : ℕ) : ℚ) * dyckLead (r - 1)) =
              ((r : ℚ) * (3 * (r : ℚ) - 4) / 2) * dyckLead (r - 1) := by
            rw [show (3 * (r - 1) - 1 : ℕ) = 3 * r - 4 by omega,
              Nat.cast_sub (by omega : 4 ≤ 3 * r)]
            push_cast
            ring
          simpa [hcast] using hprod.smul ((r : ℚ) / 2)
        simpa only [zero_add] using hsub_low.add htop
      have hlin_all : DyckSpan (3 * r - 1)
          (((r : ℚ) * (3 * (r : ℚ) - 4) / 2) * dyckLead (r - 1))
          (∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - 1 - s + 1),
            (((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) / 2) •
              (PowerSeries.invSqrtOneSubFourX *
                (tildeD^[s + 1] (dyckPhi i)) * dyckPhi (r - 1 - s - i))) := by
        have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
          ext s
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htail : DyckSpan (3 * r - 1) 0
            (∑ s ∈ Finset.Ico 1 r, ∑ i ∈ Finset.range (r - 1 - s + 1),
              (((r.choose (s + 1) * (r - 1 - s).choose i : ℕ) : ℚ) / 2) •
                (PowerSeries.invSqrtOneSubFourX *
                  (tildeD^[s + 1] (dyckPhi i)) * dyckPhi (r - 1 - s - i))) := by
          simpa using DyckSpan.sum _ (α := fun _ ↦ 0) hterm_s_pos
        simpa only [add_zero] using hs0_sum.add htail
      have hcomb := hquad.add hlin_all
      have hlead_eq :
          (∑ i ∈ Finset.Ico 1 r, ((r.choose i : ℚ) / 2) * (dyckLead i * dyckLead (r - i))) +
            ((r : ℚ) * (3 * (r : ℚ) - 4) / 2) * dyckLead (r - 1) = dyckLead r := by
        have hfac1 : (r ! : ℚ) = (r : ℚ) * ((r - 1)! : ℚ) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp [Nat.factorial_succ]
        have hpow1 : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
          simp [pow_succ']
        have hq_eq : ∑ i ∈ Finset.Ico 1 r,
            ((r.choose i : ℚ) / 2) * (dyckLead i * dyckLead (r - i)) =
            2 * (2 : ℚ) ^ r * (r ! : ℚ) *
              ∑ i ∈ Finset.Ico 1 r, jansonK i * jansonK (r - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, hir⟩ := Finset.mem_Ico.mp hi
          have hch : (r.choose i : ℚ) * (i ! : ℚ) * ((r - i)! : ℚ) = (r ! : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir.le
          have hp2 : (2 : ℚ) ^ i * (2 : ℚ) ^ (r - i) = (2 : ℚ) ^ r := by
            rw [← pow_add, Nat.add_sub_cancel' hir.le]
          dsimp [dyckLead]
          calc
            ((r.choose i : ℚ) / 2) *
                (2 * (2 : ℚ) ^ i * (i ! : ℚ) * jansonK i *
                  (2 * (2 : ℚ) ^ (r - i) * ((r - i)! : ℚ) * jansonK (r - i)))
                = 2 * ((2 : ℚ) ^ i * (2 : ℚ) ^ (r - i)) *
                    ((r.choose i : ℚ) * (i ! : ℚ) * ((r - i)! : ℚ)) *
                    (jansonK i * jansonK (r - i)) := by ring
            _ = 2 * (2 : ℚ) ^ r * (r ! : ℚ) * (jansonK i * jansonK (r - i)) := by rw [hp2, hch]
        rw [hq_eq]
        dsimp [dyckLead]
        rw [jansonK_eq_rec hr, hfac1, hpow1]
        ring
      rwa [hlead_eq] at hcomb

private lemma DyckSpan.tendsto_coeff_succ {d : ℕ} (hd : 1 ≤ d) {α : ℚ} {S : ℚ⟦X⟧}
    (h : DyckSpan d α S) :
    Tendsto (fun n : ℕ ↦ ((PowerSeries.coeff (n + 1) S : ℚ) : ℝ) /
        ((4 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2 - 1)))
      atTop (𝓝 ((α : ℝ) / Real.Gamma ((d : ℝ) / 2))) := by
  induction h with
  | zero _ =>
    simp only [map_zero, Rat.cast_zero, zero_div]
    exact tendsto_const_nhds
  | @mono_lt m d hm =>
    rw [Rat.cast_zero, zero_div]
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [PowerSeries.coeff_one]
    · have hbase :=
        (PowerSeries.tendsto_coeff_invSqrtOneSubFourX_pow hm_pos).comp (tendsto_add_atTop_nat 1)
      have hexp_neg : ((m : ℝ) - (d : ℝ)) / 2 < 0 := by
        have hlt_real : (m : ℝ) < d := Nat.cast_lt.mpr hm
        linarith
      have hdecay : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (((m : ℝ) - (d : ℝ)) / 2)))
          atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(((m : ℝ) - (d : ℝ)) / 2))).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)) |>.congr
          fun n ↦ by simp [Function.comp_def]
      have hprod := hbase.mul hdecay
      rw [mul_zero] at hprod
      refine hprod.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hrpow : ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2 - 1) =
          ((n + 1 : ℕ) : ℝ) ^ ((m : ℝ) / 2 - 1) *
            ((n + 1 : ℕ) : ℝ) ^ (-(((m : ℝ) - (d : ℝ)) / 2)) := by
        rw [← Real.rpow_add hn1_pos]
        congr 1
        ring
      rw [hrpow, Real.rpow_neg hn1_pos.le]
      field_simp [(by positivity : (4 : ℝ) ^ (n + 1) ≠ 0),
        (Real.rpow_pos_of_pos hn1_pos ((m : ℝ) / 2 - 1)).ne',
        (Real.rpow_pos_of_pos hn1_pos (((m : ℝ) - (d : ℝ)) / 2)).ne']
  | mono_eq d =>
    rw [Rat.cast_one]
    exact (PowerSeries.tendsto_coeff_invSqrtOneSubFourX_pow hd).comp (tendsto_add_atTop_nat 1)
  | add _ _ ih₁ ih₂ =>
    rw [Rat.cast_add, add_div]
    refine ((ih₁ hd).add (ih₂ hd)).congr fun n ↦ ?_
    rw [map_add, Rat.cast_add, add_div]
  | smul q _ ih =>
    rw [Rat.cast_mul, mul_div_assoc]
    refine ((ih hd).const_mul (q : ℝ)).congr fun n ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, Rat.cast_mul, mul_div_assoc]

/-- **Raw scaled Dyck area moment limit**: for every `r : ℕ`, the raw `r`-th moment of the area
under a uniformly random Dyck excursion of semilength `n`, divided by `(2 * n) ^ (3 * r / 2)`,
converges as `n → ∞` to `brownianExcursionMoment r`. -/
theorem tendsto_dyckRawMoment_div_rpow (r : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (dyckRawMoment r n : ℝ) / ((2 * (n : ℝ)) ^ ((3 * (r : ℝ)) / 2)))
      atTop (𝓝 (brownianExcursionMoment r)) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [brownianExcursionMoment_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [dyckRawMoment_zero]
  · have hd : 1 ≤ 3 * r - 1 := by omega
    have hphi := (dyckSpan_dyckPhi hr).tendsto_coeff_succ hd
    have hd_real : ((3 * r - 1 : ℕ) : ℝ) / 2 = (3 * (r : ℝ) - 1) / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * r)]
      push_cast
      rfl
    rw [hd_real] at hphi
    set γ : ℝ := (3 * (r : ℝ) - 1) / 2 - 1
    have hprod := (((hphi.const_mul 2).mul (tendsto_add_div_rpow_one 1 γ)).mul
      Nat.tendsto_four_pow_div_catalan_mul_rpow).const_mul ((2 : ℝ) ^ (-((3 * (r : ℝ)) / 2)))
    have hlim : (2 : ℝ) ^ (-((3 * (r : ℝ)) / 2)) *
        (((2 * ((dyckLead r : ℝ) / Real.Gamma ((3 * (r : ℝ) - 1) / 2))) * 1) *
          Real.sqrt Real.pi) = brownianExcursionMoment r := by
      rw [brownianExcursionMoment_def]
      dsimp [dyckLead]
      push_cast
      have h2pow : (2 : ℝ) ^ (-((3 * (r : ℝ)) / 2)) * (2 : ℝ) ^ r =
          (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add zero_lt_two]
        congr 1
        ring
      have hG : Real.Gamma ((3 * (r : ℝ) - 1) / 2) ≠ 0 :=
        Real.Gamma_three_mul_sub_one_div_two_ne_zero r
      calc
        (2 : ℝ) ^ (-((3 * (r : ℝ)) / 2)) *
            (2 * (2 * (2 : ℝ) ^ r * (r ! : ℝ) * (jansonK r : ℝ) /
              Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * 1 * Real.sqrt Real.pi)
            = (4 * Real.sqrt Real.pi * ((2 : ℝ) ^ (-((3 * (r : ℝ)) / 2)) * (2 : ℝ) ^ r) *
                (r ! : ℝ) / Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * (jansonK r : ℝ) := by
              field_simp [hG]
              ring
        _ = (4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(r : ℝ) / 2) * (r ! : ℝ) /
              Real.Gamma ((3 * (r : ℝ) - 1) / 2)) * (jansonK r : ℝ) := by rw [h2pow]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hcat_pos : 0 < catalan n :=
      Nat.pos_of_mul_pos_left (succ_mul_catalan_eq_centralBinom n ▸ n.centralBinom_pos)
    rw [coeff_succ_dyckPhi, dyckRawMoment_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, pow_succ (4 : ℝ) n,
      Real.div_rpow hn1_pos.le hn_pos.le, Real.mul_rpow zero_le_two hn_pos.le,
      Real.rpow_neg zero_le_two]
    have hrpow_n : (n : ℝ) ^ γ * (n : ℝ) ^ ((3 : ℝ) / 2) =
        (n : ℝ) ^ ((3 * (r : ℝ)) / 2) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp [γ]
      ring
    have hcat_ne : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcat_pos.ne'
    have h2r_ne : (2 : ℝ) ^ ((3 * (r : ℝ)) / 2) ≠ 0 := by positivity
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
    have hnγ_ne : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hn3_ne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [← hrpow_n]
    field_simp [hcat_ne, h2r_ne, hn1_ne, hnγ_ne, hn3_ne, h4_ne]
    ring

end Papers.arxiv_2405_03079
