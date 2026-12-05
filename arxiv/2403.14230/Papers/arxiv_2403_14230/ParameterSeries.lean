module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Oguchi, Mao Shinoda, "Hausdorff
   dimension of the parameters for $(\alpha,\beta)$-transformations with the specification
   property", arXiv:2403.14230 (v1), https://arxiv.org/abs/2403.14230. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parameter Series and Analytic Realization of $(\alpha,\beta)$-Parameters

This module formalizes the analytic series infrastructure for the parameter curve
$\alpha(\beta) = (\beta - 1) \sum_{j = 0}^{\infty} u_j / \beta^{j + 1}$, its derivative and
monotonicity bounds, and unique analytic inverse realization for $(\underline{u}, \underline{v})$,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14230.alphaParam`: parameter curve $\alpha(\beta)$ attached to a sequence
  $\underline{u}$.
- `Papers.arxiv_2403_14230.hasDerivAt_alphaParam`,
  `Papers.arxiv_2403_14230.deriv_alphaParam_nonpos`,
  `Papers.arxiv_2403_14230.strictAntiOn_alphaParam`: derivative formula and monotonicity of
  $\alpha(\beta)$.
- `Papers.arxiv_2403_14230.existsUnique_beta_realizing_series`,
  `Papers.arxiv_2403_14230.eq_of_hasSum_realizing_series`: unique analytic realization of
  $\beta > N - 2$ for $(\underline{u}, \underline{v})$, with orbit recurrence identities.

## Source correspondence

- `240321alpha_beta_Hausdorff.tex` (`arXiv:2403.14230v1`):
  - Main theorem parameter curve and derivative/monotonicity bounds: Section 1 and Section 3.
  - Analytic inverse realization and orbit recurrences: Section 3.

## Formalization Notes

See `README.md#formalization-notes` for source formula discrepancies documented separately.
-/

@[expose] public section

namespace Papers.arxiv_2403_14230

open Filter
open scoped Topology

section AlphaParam

/-- Parameter curve $\alpha(\beta) = (\beta - 1) \sum_{j=0}^{\infty} u_j / \beta^{j+1}$
determined by the lower expansion sequence $\underline{u} : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def alphaParam (u : ℕ → ℕ) (β : ℝ) : ℝ :=
  (β - 1) * ∑' j : ℕ, (u j : ℝ) / β ^ (j + 1)

/-- Explicit unfolding equation for `alphaParam`. -/
lemma alphaParam_def :
    alphaParam = fun (u : ℕ → ℕ) (β : ℝ) ↦ (β - 1) * ∑' j : ℕ, (u j : ℝ) / β ^ (j + 1) :=
  rfl

/-- Pointwise evaluation formula for `alphaParam`. -/
@[simp, grind =]
lemma alphaParam_apply (u : ℕ → ℕ) (β : ℝ) :
    alphaParam u β = (β - 1) * ∑' j : ℕ, (u j : ℝ) / β ^ (j + 1) :=
  rfl

/-- Geometric series $\sum_{j=0}^{\infty} \beta^{-(j+1)} = (\beta - 1)^{-1}$ for $\beta > 1$. -/
private lemma hasSum_inv_pow_succ {β : ℝ} (hβ : 1 < β) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / β ^ (j + 1)) ((β - 1)⁻¹) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hr : 0 ≤ β⁻¹ := by positivity
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hgeom := (hasSum_geometric_of_lt_one hr hr1).mul_left β⁻¹
  have hsum : β⁻¹ * (1 - β⁻¹)⁻¹ = (β - 1)⁻¹ := by
    have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
    have h1sub : 1 - β⁻¹ = (β - 1) / β := by
      field_simp [hβ0.ne']
    rw [h1sub, inv_div]
    field_simp [hβ0.ne', hsub]
  rw [hsum] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [pow_succ', one_div, inv_pow, mul_inv]

/-- Closed-form sum $\sum_{j=0}^{\infty} c / \beta^{j+1} = c / (\beta - 1)$ for $\beta > 1$. -/
lemma tsum_const_div_pow_succ (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    ∑' j : ℕ, c / β ^ (j + 1) = c / (β - 1) := by
  have h := (hasSum_inv_pow_succ hβ).mul_left c
  have h_eq : ∑' j : ℕ, c / β ^ (j + 1) = ∑' j : ℕ, c * (1 / β ^ (j + 1)) := by
    refine tsum_congr fun j ↦ ?_; rw [mul_one_div]
  rw [h_eq, h.tsum_eq, div_eq_mul_inv]

/-- Summability of `j ↦ c / β ^ (j + 1)` for `1 < β`. -/
private lemma summable_const_div_pow_succ (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    Summable fun j : ℕ ↦ c / β ^ (j + 1) := by
  simpa only [mul_one_div] using (hasSum_inv_pow_succ hβ).summable.mul_left c

/-- Geometric series $\sum_{j=0}^{\infty} \beta^{-(j+2)} = (\beta(\beta - 1))^{-1}$ for
$\beta > 1$. -/
private lemma hasSum_inv_pow_add_two {β : ℝ} (hβ : 1 < β) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / β ^ (j + 2)) ((β * (β - 1))⁻¹) := by
  have hgeom := (hasSum_inv_pow_succ hβ).mul_left β⁻¹
  rw [← mul_inv] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [pow_succ', one_div, one_div, mul_inv]

/-- Closed-form sum $\sum_{j=0}^{\infty} c / \beta^{j+2} = c / (\beta (\beta - 1))$ for
$\beta > 1$. -/
lemma tsum_const_div_pow_add_two (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    ∑' j : ℕ, c / β ^ (j + 2) = c / (β * (β - 1)) := by
  have h := (hasSum_inv_pow_add_two hβ).mul_left c
  have h_eq : ∑' j : ℕ, c / β ^ (j + 2) = ∑' j : ℕ, c * (1 / β ^ (j + 2)) := by
    refine tsum_congr fun j ↦ ?_; rw [mul_one_div]
  rw [h_eq, h.tsum_eq, div_eq_mul_inv]

/-- Summability of `j ↦ c / β ^ (j + 2)` for `1 < β`. -/
private lemma summable_const_div_pow_add_two (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    Summable fun j : ℕ ↦ c / β ^ (j + 2) := by
  simpa only [mul_one_div] using (hasSum_inv_pow_add_two hβ).summable.mul_left c

/-- Summability of `j ↦ (u j : ℝ) / β ^ (j + 1)` when `u` is bounded and `1 < β`. -/
lemma summable_u_div_pow {u : ℕ → ℕ} {K : ℕ} (huK : ∀ i, u i ≤ K) {β : ℝ} (hβ : 1 < β) :
    Summable fun j : ℕ ↦ (u j : ℝ) / β ^ (j + 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine (summable_const_div_pow_succ (K : ℝ) hβ).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
  gcongr
  exact Nat.cast_le.mpr (huK j)

/-- Nonnegativity of `alphaParam u β` for `1 < β`. -/
lemma alphaParam_nonneg (u : ℕ → ℕ) {β : ℝ} (hβ : 1 < β) : 0 ≤ alphaParam u β := by
  rw [alphaParam_apply]
  refine mul_nonneg (sub_nonneg.mpr hβ.le) (tsum_nonneg fun j ↦ ?_)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  positivity

/-- Positivity of `alphaParam u β` when `u` is bounded, `1 < β`, and some `u i ≠ 0`. -/
lemma alphaParam_pos_of_exists_ne_zero {u : ℕ → ℕ} {K : ℕ} (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) (hne : ∃ i, u i ≠ 0) :
    0 < alphaParam u β := by
  obtain ⟨i, hi⟩ := hne
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hpos_term : 0 < (u i : ℝ) / β ^ (i + 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (pow_pos hβ0 _)
  exact mul_pos (sub_pos.mpr hβ)
    ((summable_u_div_pow huK hβ).tsum_pos (fun j ↦ by positivity) i hpos_term)

/-- Vanishing of `alphaParam u β` when `u` is identically zero. -/
lemma alphaParam_eq_zero_of_forall_eq_zero {u : ℕ → ℕ} (hu0 : ∀ i, u i = 0) (β : ℝ) :
    alphaParam u β = 0 := by
  simp [alphaParam_apply, hu0]

/-- Upper bound `alphaParam u β ≤ K / β` when `u 0 = 0`, `∀ i, u i ≤ K`, and `1 < β`. -/
lemma alphaParam_le_div {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) :
    alphaParam u β ≤ (K : ℝ) / β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hs := summable_u_div_pow huK hβ
  have hs1 : Summable fun j : ℕ ↦ (u (j + 1) : ℝ) / β ^ (j + 2) :=
    (summable_nat_add_iff 1).mpr hs
  have hsplit : ∑' j : ℕ, (u j : ℝ) / β ^ (j + 1) =
      ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 2) := by
    rw [hs.tsum_eq_zero_add, hu0, Nat.cast_zero, zero_div, zero_add]
  have hle_tsum : ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 2) ≤ (K : ℝ) / (β * (β - 1)) := by
    rw [← tsum_const_div_pow_add_two (K : ℝ) hβ]
    refine hs1.tsum_le_tsum (fun j ↦ ?_) (summable_const_div_pow_add_two (K : ℝ) hβ)
    gcongr
    exact Nat.cast_le.mpr (huK (j + 1))
  rw [alphaParam_apply, hsplit]
  calc
    (β - 1) * ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 2)
        ≤ (β - 1) * ((K : ℝ) / (β * (β - 1))) := mul_le_mul_of_nonneg_left hle_tsum hsub.le
    _ = (K : ℝ) / β := by field_simp [hβ0.ne', hsub.ne']

/-- Strict bound `alphaParam u β < 1` when `u 0 = 0`, `∀ i, u i ≤ K`, `1 < β`, and `(K : ℝ) < β`.
-/
lemma alphaParam_lt_one {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) (hKβ : (K : ℝ) < β) :
    alphaParam u β < 1 :=
  (alphaParam_le_div hu0 huK hβ).trans_lt ((div_lt_one (zero_lt_one.trans hβ)).mpr hKβ)

/-- Zero-expansion identity `HasSum (fun i ↦ ((u i : ℝ) - alphaParam u β) / β ^ (i + 1)) 0`
for bounded `u` and `1 < β`. -/
lemma hasSum_u_sub_alphaParam {u : ℕ → ℕ} {K : ℕ} (huK : ∀ i, u i ≤ K) {β : ℝ} (hβ : 1 < β) :
    HasSum (fun i : ℕ ↦ ((u i : ℝ) - alphaParam u β) / β ^ (i + 1)) 0 := by
  have hu := (summable_u_div_pow huK hβ).hasSum
  have ha := (hasSum_inv_pow_succ hβ).mul_left (alphaParam u β)
  have hdiff := hu.sub ha
  have hzero : (∑' j : ℕ, (u j : ℝ) / β ^ (j + 1)) - alphaParam u β * (β - 1)⁻¹ = 0 := by
    rw [alphaParam_apply]
    have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
    field_simp [hsub]
    ring
  rw [hzero] at hdiff
  refine hdiff.congr_fun fun i ↦ ?_
  rw [mul_one_div, sub_div]

/-- Zero-sum form `0 = ∑' i : ℕ, ((u i : ℝ) - alphaParam u β) / β ^ (i + 1)`. -/
lemma tsum_u_sub_alphaParam {u : ℕ → ℕ} {K : ℕ} (huK : ∀ i, u i ≤ K) {β : ℝ} (hβ : 1 < β) :
    0 = ∑' i : ℕ, ((u i : ℝ) - alphaParam u β) / β ^ (i + 1) :=
  (hasSum_u_sub_alphaParam huK hβ).tsum_eq.symm

/-- Telescoping series representation of `alphaParam u β` when `u 0 = 0`, `∀ i, u i ≤ K`, and
`1 < β`. -/
lemma alphaParam_eq_tsum_sub {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) :
    alphaParam u β = ∑' j : ℕ, (u (j + 1) : ℝ) * (β ^ (-(j + 1 : ℤ)) - β ^ (-(j + 2 : ℤ))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hs := summable_u_div_pow huK hβ
  have hs1 : Summable fun j : ℕ ↦ (u (j + 1) : ℝ) / β ^ (j + 1) := by
    refine ((summable_nat_add_iff 1).mpr (hs.mul_left β)).congr fun j ↦ ?_
    rw [pow_succ']
    field_simp [hβ0.ne']
  have hs2 : Summable fun j : ℕ ↦ (u (j + 1) : ℝ) / β ^ (j + 2) :=
    (summable_nat_add_iff 1).mpr hs
  have hsplit : ∑' j : ℕ, (u j : ℝ) / β ^ (j + 1) =
      ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 2) := by
    rw [hs.tsum_eq_zero_add, hu0, Nat.cast_zero, zero_div, zero_add]
  have hmulβ : β * ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 2) =
      ∑' j : ℕ, (u (j + 1) : ℝ) / β ^ (j + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ']
    field_simp [hβ0.ne']
  rw [alphaParam_apply, hsplit, sub_one_mul, hmulβ, ← hs1.tsum_sub hs2]
  refine tsum_congr fun j ↦ ?_
  have h1 : β ^ (-(j + 1 : ℤ)) = (β ^ (j + 1))⁻¹ := by
    rw [← zpow_natCast β (j + 1), ← zpow_neg]; norm_cast
  have h2 : β ^ (-(j + 2 : ℤ)) = (β ^ (j + 2))⁻¹ := by
    rw [← zpow_natCast β (j + 2), ← zpow_neg]; norm_cast
  rw [h1, h2, mul_sub, div_eq_mul_inv, div_eq_mul_inv]

/-- Explicit derivative of each telescoping summand of `alphaParam`. -/
private lemma hasDerivAt_alphaTerm (u : ℕ → ℕ) (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun x : ℝ ↦ (u (j + 1) : ℝ) * (x ^ (-(j + 1 : ℤ)) - x ^ (-(j + 2 : ℤ))))
      (((u (j + 1) : ℝ) / β ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / β)) β := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(j + 1 : ℤ)))
      (((-(j + 1 : ℤ) : ℤ) : ℝ) * β ^ (-(j + 1 : ℤ) - 1)) β :=
    hasDerivAt_zpow (-(j + 1 : ℤ)) β (Or.inl hβ.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (-(j + 2 : ℤ)))
      (((-(j + 2 : ℤ) : ℤ) : ℝ) * β ^ (-(j + 2 : ℤ) - 1)) β :=
    hasDerivAt_zpow (-(j + 2 : ℤ)) β (Or.inl hβ.ne')
  convert (h1.sub h2).const_mul (u (j + 1) : ℝ) using 1
  have hz1 : β ^ (-(j + 1 : ℤ) - 1) = (β ^ (j + 2))⁻¹ := by
    have hexp : (-(j + 1 : ℤ) - 1 : ℤ) = -((j + 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  have hz2 : β ^ (-(j + 2 : ℤ) - 1) = (β ^ (j + 2) * β)⁻¹ := by
    have hexp : (-(j + 2 : ℤ) - 1 : ℤ) = -((j + 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, pow_succ]
  rw [hz1, hz2]
  push_cast
  field_simp [hβ.ne']
  ring

/-- Uniform geometric bound for derivatives of telescoping summands on `Ioi β₀` when `1 < β₀`. -/
private lemma summable_alphaTerm_deriv_bound {K : ℕ} {β₀ : ℝ} (hβ₀ : 1 < β₀) :
    Summable fun j : ℕ ↦ (K : ℝ) * (((j + 1 : ℝ) + (j + 2 : ℝ)) / β₀ ^ (j + 2)) := by
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  have hinv_nonneg : 0 ≤ β₀⁻¹ := inv_nonneg.mpr hβ₀_pos.le
  have hinv_lt : β₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ₀
  have hnorm_lt : ‖β₀⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hinv_nonneg]
    exact hinv_lt
  have hgeom0 : Summable fun j : ℕ ↦ (β₀⁻¹) ^ j :=
    summable_geometric_of_lt_one hinv_nonneg hinv_lt
  have hgeom1 : Summable fun j : ℕ ↦ (j : ℝ) * (β₀⁻¹) ^ j :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_lt).summable
  have hcomb : Summable fun j : ℕ ↦
      (K : ℝ) * (β₀⁻¹) ^ 2 * (2 * ((j : ℝ) * (β₀⁻¹) ^ j) + 3 * (β₀⁻¹) ^ j) :=
    ((hgeom1.mul_left 2).add (hgeom0.mul_left 3)).mul_left ((K : ℝ) * (β₀⁻¹) ^ 2)
  refine hcomb.congr fun j ↦ ?_
  rw [div_eq_mul_inv, inv_pow, pow_add, mul_inv]
  ring

/-- Derivative formula for `alphaParam u` at every `β > 1`. -/
lemma hasDerivAt_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) :
    HasDerivAt (alphaParam u)
      (∑' j : ℕ, ((u (j + 1) : ℝ) / β ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / β)) β := by
  let β₀ : ℝ := (1 + β) / 2
  have hβ₀ : 1 < β₀ := by dsimp only [β₀]; linarith
  have hβ₀_lt : β₀ < β := by dsimp only [β₀]; linarith
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  let g : ℕ → ℝ → ℝ :=
    fun j x ↦ (u (j + 1) : ℝ) * (x ^ (-(j + 1 : ℤ)) - x ^ (-(j + 2 : ℤ)))
  let g' : ℕ → ℝ → ℝ :=
    fun j x ↦ ((u (j + 1) : ℝ) / x ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / x)
  let bound : ℕ → ℝ := fun j ↦ (K : ℝ) * (((j + 1 : ℝ) + (j + 2 : ℝ)) / β₀ ^ (j + 2))
  have hnorm : ∀ j x, x ∈ Set.Ioi β₀ → ‖g' j x‖ ≤ bound j := by
    intro j x hx
    have hx_pos : 0 < x := hβ₀_pos.trans hx
    have hx1 : 1 < x := hβ₀.trans hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hcoeff : (u (j + 1) : ℝ) / x ^ (j + 2) ≤ (K : ℝ) / β₀ ^ (j + 2) := by
      gcongr
      · exact Nat.cast_le.mpr (huK (j + 1))
      · exact hx.le
    have hlin : |-(j + 1 : ℝ) + (j + 2 : ℝ) / x| ≤ (j + 1 : ℝ) + (j + 2 : ℝ) := by
      calc
        |-(j + 1 : ℝ) + (j + 2 : ℝ) / x| ≤ |-(j + 1 : ℝ)| + |(j + 2 : ℝ) / x| := abs_add_le _ _
        _ = (j + 1 : ℝ) + (j + 2 : ℝ) / x := by
          rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ (j + 1 : ℝ) + (j + 2 : ℝ) := by
          gcongr
          exact div_le_self (by positivity) hx1.le
    simpa only [bound, div_mul_eq_mul_div, mul_div_assoc] using
      mul_le_mul hcoeff hlin (abs_nonneg _) (by positivity)
  have hx₀ : Summable fun j ↦ g j β := by
    have hs := (summable_nat_add_iff 1).mpr (summable_u_div_pow huK hβ)
    have hs_prev : Summable fun j : ℕ ↦ (u (j + 1) : ℝ) / β ^ (j + 1) := by
      refine (hs.mul_left β).congr fun j ↦ ?_
      rw [pow_succ']
      field_simp [(zero_lt_one.trans hβ).ne']
    refine (hs_prev.sub hs).congr fun j ↦ ?_
    have h1 : β ^ (-(j + 1 : ℤ)) = (β ^ (j + 1))⁻¹ := by
      rw [← zpow_natCast β (j + 1), ← zpow_neg]; norm_cast
    have h2 : β ^ (-(j + 2 : ℤ)) = (β ^ (j + 2))⁻¹ := by
      rw [← zpow_natCast β (j + 2), ← zpow_neg]; norm_cast
    simp only [g, h1, h2, mul_sub, div_eq_mul_inv]
  have htsum := hasDerivAt_tsum_of_isPreconnected (summable_alphaTerm_deriv_bound hβ₀)
    isOpen_Ioi isPreconnected_Ioi (fun j x hx ↦ hasDerivAt_alphaTerm u j (hβ₀_pos.trans hx))
    hnorm hβ₀_lt hx₀ hβ₀_lt
  refine htsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hβ₀_lt] with x hx
  exact alphaParam_eq_tsum_sub hu0 huK (hβ₀.trans hx)

/-- Differentiability of `alphaParam u` on `Set.Ioi (1 : ℝ)`. -/
lemma differentiableOn_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) :
    DifferentiableOn ℝ (alphaParam u) (Set.Ioi 1) := fun _ hx ↦
  (hasDerivAt_alphaParam hu0 huK hx).differentiableAt.differentiableWithinAt

/-- Continuity of `alphaParam u` on `Set.Ioi (1 : ℝ)`. -/
lemma continuousOn_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) :
    ContinuousOn (alphaParam u) (Set.Ioi 1) :=
  (differentiableOn_alphaParam hu0 huK).continuousOn

/-- Each derivative term has nonpositive factor `-(j + 1) + (j + 2) / β ≤ 0` when `2 ≤ β`. -/
private lemma neg_add_div_nonpos_of_two_le (j : ℕ) {β : ℝ} (hβ : 2 ≤ β) :
    -(j + 1 : ℝ) + (j + 2 : ℝ) / β ≤ 0 := by
  have hβ0 : 0 < β := by linarith
  rw [add_comm, ← sub_eq_add_neg, sub_nonpos, div_le_iff₀ hβ0]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- Each derivative term has strictly negative factor `-(j + 1) + (j + 2) / β < 0` when `2 < β`. -/
private lemma neg_add_div_neg_of_two_lt (j : ℕ) {β : ℝ} (hβ : 2 < β) :
    -(j + 1 : ℝ) + (j + 2 : ℝ) / β < 0 := by
  have hβ0 : 0 < β := by linarith
  rw [add_comm, ← sub_eq_add_neg, sub_lt_zero, div_lt_iff₀ hβ0]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- Summability of the derivative series of `alphaParam u` at `1 < β`. -/
private lemma summable_alphaParam_deriv {u : ℕ → ℕ} {K : ℕ} (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 1 < β) :
    Summable fun j : ℕ ↦ ((u (j + 1) : ℝ) / β ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine Summable.of_norm_bounded (summable_alphaTerm_deriv_bound (K := K) hβ) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hcoeff : (u (j + 1) : ℝ) / β ^ (j + 2) ≤ (K : ℝ) / β ^ (j + 2) := by
    gcongr
    exact Nat.cast_le.mpr (huK (j + 1))
  have hlin : |-(j + 1 : ℝ) + (j + 2 : ℝ) / β| ≤ (j + 1 : ℝ) + (j + 2 : ℝ) := by
    calc
      |-(j + 1 : ℝ) + (j + 2 : ℝ) / β| ≤ |-(j + 1 : ℝ)| + |(j + 2 : ℝ) / β| := abs_add_le _ _
      _ = (j + 1 : ℝ) + (j + 2 : ℝ) / β := by
        rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (j + 1 : ℝ) + (j + 2 : ℝ) := by
        gcongr
        exact div_le_self (by positivity) hβ.le
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using
    mul_le_mul hcoeff hlin (abs_nonneg _) (by positivity)

/-- Nonpositivity `deriv (alphaParam u) β ≤ 0` for `2 ≤ β`. -/
lemma deriv_alphaParam_nonpos {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 2 ≤ β) :
    deriv (alphaParam u) β ≤ 0 := by
  have h1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  rw [(hasDerivAt_alphaParam hu0 huK h1).deriv]
  exact tsum_nonpos fun j ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_add_div_nonpos_of_two_le j hβ)

/-- Strict negativity `deriv (alphaParam u) β < 0` for `2 < β` when `∃ i, u i ≠ 0`. -/
lemma deriv_alphaParam_lt_zero {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) {β : ℝ}
    (hβ : 2 < β) (hne : ∃ i, u i ≠ 0) :
    deriv (alphaParam u) β < 0 := by
  have h1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  rw [(hasDerivAt_alphaParam hu0 huK h1).deriv]
  obtain ⟨i, hi⟩ := hne
  rcases i with _ | j
  · exact absurd hu0 hi
  have hs_neg := (summable_alphaParam_deriv huK h1).neg
  have hpos_j : 0 < -(((u (j + 1) : ℝ) / β ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / β)) := by
    rw [neg_pos]
    exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (pow_pos hβ0 _))
      (neg_add_div_neg_of_two_lt j hβ)
  have htsum_pos := hs_neg.tsum_pos (fun k ↦ by
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_add_div_nonpos_of_two_le k hβ.le))
    j hpos_j
  rw [tsum_neg] at htsum_pos
  linarith

/-- Antitonicity `AntitoneOn (alphaParam u) (Set.Ioi 2)` unconditionally for bounded `u` with
`u 0 = 0`. -/
lemma antitoneOn_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) :
    AntitoneOn (alphaParam u) (Set.Ioi 2) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 2)
    ((continuousOn_alphaParam hu0 huK).mono (Set.Ioi_subset_Ioi (by norm_num))) ?_ ?_
  · rw [interior_Ioi]
    exact (differentiableOn_alphaParam hu0 huK).mono (Set.Ioi_subset_Ioi (by norm_num))
  · rw [interior_Ioi]
    exact fun x hx ↦ deriv_alphaParam_nonpos hu0 huK (Set.mem_Ioi.mp hx).le

/-- Strict antitonicity `StrictAntiOn (alphaParam u) (Set.Ioi 2)` when `∃ i, u i ≠ 0`. -/
lemma strictAntiOn_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    (hne : ∃ i, u i ≠ 0) :
    StrictAntiOn (alphaParam u) (Set.Ioi 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 2)
    ((continuousOn_alphaParam hu0 huK).mono (Set.Ioi_subset_Ioi (by norm_num))) ?_
  rw [interior_Ioi]
  exact fun x hx ↦ deriv_alphaParam_lt_zero hu0 huK hx hne

/-- Constant sequence `constSeq K` equal to `0` at `0` and `K` at `n + 1`, for comparing
derivatives. -/
private def constSeq (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | _ + 1 => K

/-- On `Set.Ioi 1`, `alphaParam (constSeq K) β = K / β`. -/
private lemma alphaParam_constSeq (K : ℕ) {β : ℝ} (hβ : 1 < β) :
    alphaParam (constSeq K) β = (K : ℝ) / β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hs := summable_u_div_pow (u := constSeq K) (K := K)
    (fun i ↦ by cases i <;> simp [constSeq]) hβ
  have hsplit : ∑' j : ℕ, (constSeq K j : ℝ) / β ^ (j + 1) =
      ∑' j : ℕ, (K : ℝ) / β ^ (j + 2) := by
    rw [hs.tsum_eq_zero_add]
    simp [constSeq]
  rw [alphaParam_apply, hsplit, tsum_const_div_pow_add_two (K : ℝ) hβ]
  field_simp [hβ0.ne', hsub.ne']

/-- Lower bound `-(K : ℝ) / β ^ 2 ≤ deriv (alphaParam u) β` for `2 ≤ β`. -/
lemma neg_div_sq_le_deriv_alphaParam {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    {β : ℝ} (hβ : 2 ≤ β) :
    -(K : ℝ) / β ^ 2 ≤ deriv (alphaParam u) β := by
  have h1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hconst_deriv : HasDerivAt (fun x : ℝ ↦ (K : ℝ) / x) (-(K : ℝ) / β ^ 2) β := by
    have hd := (hasDerivAt_inv hβ0.ne').const_mul (K : ℝ)
    have heq : (K : ℝ) * -(β ^ 2)⁻¹ = -(K : ℝ) / β ^ 2 := by ring
    simpa only [div_eq_mul_inv, heq] using hd
  have hconst_eq : HasDerivAt (alphaParam (constSeq K)) (-(K : ℝ) / β ^ 2) β :=
    hconst_deriv.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx
      exact alphaParam_constSeq K hx
  have hseries_const :
      ∑' j : ℕ, ((constSeq K (j + 1) : ℝ) / β ^ (j + 2)) * (-(j + 1 : ℝ) + (j + 2 : ℝ) / β) =
        -(K : ℝ) / β ^ 2 :=
    (hasDerivAt_alphaParam (u := constSeq K) (K := K) rfl
      (fun i ↦ by cases i <;> simp [constSeq]) h1).unique hconst_eq
  rw [(hasDerivAt_alphaParam hu0 huK h1).deriv, ← hseries_const]
  refine (summable_alphaParam_deriv (u := constSeq K) (K := K)
    (fun i ↦ by cases i <;> simp [constSeq]) h1).tsum_le_tsum (fun j ↦ ?_)
    (summable_alphaParam_deriv huK h1)
  have hnonpos : -(j + 1 : ℝ) + (j + 2 : ℝ) / β ≤ 0 := neg_add_div_nonpos_of_two_le j hβ
  have hle : (u (j + 1) : ℝ) / β ^ (j + 2) ≤ (constSeq K (j + 1) : ℝ) / β ^ (j + 2) := by
    simp only [constSeq]
    gcongr
    exact Nat.cast_le.mpr (huK (j + 1))
  nlinarith

/-- Absolute bound `|deriv (alphaParam u) β| ≤ 1 / 4` when `2 ≤ β` and `(K : ℝ) + 1 ≤ β`. -/
lemma abs_deriv_alphaParam_le_quarter {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    {β : ℝ} (hβ : 2 ≤ β) (hKβ : (K : ℝ) + 1 ≤ β) :
    |deriv (alphaParam u) β| ≤ 1 / 4 := by
  have hnonpos := deriv_alphaParam_nonpos hu0 huK hβ
  have hlow := neg_div_sq_le_deriv_alphaParam hu0 huK hβ
  have hβ0 : 0 < β := by linarith
  have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hsq : 4 * (K : ℝ) ≤ β ^ 2 :=
    (by nlinarith [sq_nonneg ((K : ℝ) - 1)] : 4 * (K : ℝ) ≤ ((K : ℝ) + 1) ^ 2).trans
      (by nlinarith)
  have hdiv : (K : ℝ) / β ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (pow_pos hβ0 2) (by norm_num)]
    linarith
  rw [neg_div] at hlow
  rw [abs_of_nonpos hnonpos]
  linarith

end AlphaParam

section AnalyticRealization

/-- Parameter cutoff $\alpha_N := K / (N - 2)$ for $N \ge K + 3$. -/
noncomputable def alphaBound (K N : ℕ) : ℝ :=
  (K : ℝ) / ((N : ℝ) - 2)

/-- Explicit unfolding equation for `alphaBound`. -/
lemma alphaBound_def (K N : ℕ) : alphaBound K N = (K : ℝ) / ((N : ℝ) - 2) :=
  rfl

/-- Pointwise evaluation formula for `alphaBound`. -/
@[simp, grind =]
lemma alphaBound_apply (K N : ℕ) : alphaBound K N = (K : ℝ) / ((N : ℝ) - 2) :=
  rfl

/-- Strict bound `alphaBound K N < 1` for `K + 3 ≤ N`. -/
lemma alphaBound_lt_one {K N : ℕ} (hN : K + 3 ≤ N) : alphaBound K N < 1 := by
  have hN' : (K : ℝ) + 3 ≤ N := by exact_mod_cast hN
  rw [alphaBound_apply, div_lt_one (by linarith)]
  linarith

/-- Nonnegativity `0 ≤ alphaBound K N` for `K + 3 ≤ N`. -/
lemma alphaBound_nonneg {K N : ℕ} (hN : K + 3 ≤ N) : 0 ≤ alphaBound K N := by
  have hN' : (K : ℝ) + 3 ≤ N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) - 2 := by linarith
  rw [alphaBound_apply]
  exact div_nonneg (Nat.cast_nonneg K) hden.le

/-- Lower bound `2 ≤ (N : ℝ) - 1 - alphaBound K N` for `K + 3 ≤ N`. -/
lemma two_le_sub_one_sub_alphaBound {K N : ℕ} (hN : K + 3 ≤ N) :
    2 ≤ (N : ℝ) - 1 - alphaBound K N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hlt := alphaBound_lt_one hN
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [alphaBound_apply, Nat.cast_zero, zero_div, sub_zero]
    linarith
  · have h4 : (4 : ℝ) ≤ N := by
      have : 1 ≤ K := Nat.pos_of_ne_zero hK
      exact_mod_cast (by omega : 4 ≤ N)
    linarith

/-- Strict bound `(N : ℝ) - 2 < (N : ℝ) - 1 - alphaBound K N` for `K + 3 ≤ N`. -/
lemma sub_two_lt_sub_one_sub_alphaBound {K N : ℕ} (hN : K + 3 ≤ N) :
    (N : ℝ) - 2 < (N : ℝ) - 1 - alphaBound K N := by
  linarith [alphaBound_lt_one hN]

/-- Bound `(K : ℝ) + 1 ≤ (N : ℝ) - 1 - alphaBound K N` for `K + 3 ≤ N`. -/
lemma add_one_le_sub_one_sub_alphaBound {K N : ℕ} (hN : K + 3 ≤ N) :
    (K : ℝ) + 1 ≤ (N : ℝ) - 1 - alphaBound K N := by
  have hN' : (K : ℝ) + 3 ≤ N := by exact_mod_cast hN
  linarith [alphaBound_lt_one hN]

/-- Auxiliary function $F(x) := \sum_{i=0}^\infty (v_i - \alpha(x)) / x^{i+1}$ for analytic root
finding. -/
private noncomputable def seriesEval (u v : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, ((v i : ℝ) - alphaParam u x) / x ^ (i + 1)

/-- `seriesEval` splits into `∑' i, v i / x^(i+1) - alphaParam u x / (x - 1)` for `1 < x`. -/
private lemma seriesEval_eq_sub {u v : ℕ → ℕ} {M : ℕ} (hvM : ∀ i, v i ≤ M) {x : ℝ} (hx : 1 < x) :
    seriesEval u v x = (∑' i : ℕ, (v i : ℝ) / x ^ (i + 1)) - alphaParam u x / (x - 1) := by
  rw [seriesEval, ← tsum_const_div_pow_succ (alphaParam u x) hx,
    ← (summable_u_div_pow hvM hx).tsum_sub (summable_const_div_pow_succ (alphaParam u x) hx)]
  exact tsum_congr fun i ↦ sub_div _ _ _

/-- Equivalent form `seriesEval u v x = ∑' i, (v i - u i) / x^(i+1)` for `1 < x`. -/
private lemma seriesEval_eq_tsum_sub_u {u v : ℕ → ℕ} {K M : ℕ} (huK : ∀ i, u i ≤ K)
    (hvM : ∀ i, v i ≤ M) {x : ℝ} (hx : 1 < x) :
    seriesEval u v x = ∑' i : ℕ, ((v i : ℝ) - (u i : ℝ)) / x ^ (i + 1) := by
  have h1 : Summable fun i : ℕ ↦ ((v i : ℝ) - alphaParam u x) / x ^ (i + 1) :=
    ((summable_u_div_pow hvM hx).sub (summable_const_div_pow_succ (alphaParam u x) hx)).congr
      fun i ↦ by rw [sub_div]
  have hsum := h1.hasSum.sub (hasSum_u_sub_alphaParam huK hx)
  rw [sub_zero] at hsum
  rw [seriesEval, ← hsum.tsum_eq]
  exact tsum_congr fun i ↦ by ring

/-- Summability of the series defining `seriesEval` for bounded `v` and `1 < x`. -/
private lemma summable_seriesEval {u v : ℕ → ℕ} {M : ℕ} (hvM : ∀ i, v i ≤ M) {x : ℝ} (hx : 1 < x) :
    Summable fun i : ℕ ↦ ((v i : ℝ) - alphaParam u x) / x ^ (i + 1) :=
  ((summable_u_div_pow hvM hx).sub (summable_const_div_pow_succ (alphaParam u x) hx)).congr
    fun i ↦ by rw [sub_div]

/-- Continuity of `seriesEval u v` on `Set.Ioi (1 : ℝ)`. -/
private lemma continuousOn_seriesEval {u v : ℕ → ℕ} {K M : ℕ} (hu0 : u 0 = 0)
    (huK : ∀ i, u i ≤ K) (hvM : ∀ i, v i ≤ M) :
    ContinuousOn (seriesEval u v) (Set.Ioi 1) := by
  refine ContinuousOn.congr ?_ (fun x hx ↦ seriesEval_eq_sub hvM hx)
  have h_sum_cont : ContinuousOn (fun x : ℝ ↦ ∑' i : ℕ, (v i : ℝ) / x ^ (i + 1)) (Set.Ioi 1) := by
    rw [isOpen_Ioi.continuousOn_iff]
    intro x hx
    let β₀ : ℝ := (1 + x) / 2
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hβ₀ : 1 < β₀ := by dsimp only [β₀]; linarith
    have hβ₀_lt : β₀ < x := by dsimp only [β₀]; linarith
    have hcont_Ioi : ContinuousOn (fun y : ℝ ↦ ∑' i : ℕ, (v i : ℝ) / y ^ (i + 1))
        (Set.Ioi β₀) := by
      refine continuousOn_tsum (fun i ↦ ?_) (summable_const_div_pow_succ (M : ℝ) hβ₀)
        fun i y hy ↦ ?_
      · exact ContinuousOn.div continuousOn_const (continuousOn_pow (i + 1)) fun y hy ↦
          pow_ne_zero _ (zero_lt_one.trans (hβ₀.trans hy)).ne'
      · have hy0 : 0 < y := zero_lt_one.trans (hβ₀.trans hy)
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact Nat.cast_le.mpr (hvM i)
        · exact hy.le
    exact hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hβ₀_lt)
  exact h_sum_cont.sub <|
    (continuousOn_alphaParam hu0 huK).div (continuousOn_id.sub continuousOn_const)
      fun x hx ↦ sub_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'

/-- Strict antitonicity of `seriesEval u v` on `Set.Ioi ((N : ℝ) - 2)`. -/
private lemma seriesEval_strictAntiOn_of_bounds {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (huK : ∀ i, u i ≤ K) (hN : K + 3 ≤ N) (hv0 : v 0 = N - 1)
    (hv_ge : ∀ i, 1 ≤ i → 1 ≤ v i) (hv_le : ∀ i, 1 ≤ i → v i ≤ N - 2) :
    StrictAntiOn (seriesEval u v) (Set.Ioi ((N : ℝ) - 2)) := by
  have hvM : ∀ i, v i ≤ N - 1 := fun i ↦ by
    cases i with
    | zero => rw [hv0]
    | succ k => exact (hv_le (k + 1) (by omega)).trans (by omega)
  have hK3 : (K : ℝ) + 3 ≤ N := by exact_mod_cast hN
  intro x hx y hy hxy
  have hx_gt : (N : ℝ) - 2 < x := Set.mem_Ioi.mp hx
  have hx1 : 1 < x := by linarith
  have hy1 : 1 < y := hx1.trans hxy
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hy0 : 0 < y := zero_lt_one.trans hy1
  rw [seriesEval_eq_tsum_sub_u huK hvM hx1, seriesEval_eq_tsum_sub_u huK hvM hy1]
  have hsx : Summable fun i : ℕ ↦ ((v i : ℝ) - (u i : ℝ)) / x ^ (i + 1) :=
    ((summable_u_div_pow hvM hx1).sub (summable_u_div_pow huK hx1)).congr fun i ↦ by rw [sub_div]
  have hsy : Summable fun i : ℕ ↦ ((v i : ℝ) - (u i : ℝ)) / y ^ (i + 1) :=
    ((summable_u_div_pow hvM hy1).sub (summable_u_div_pow huK hy1)).congr fun i ↦ by rw [sub_div]
  rw [hsx.tsum_eq_zero_add, hsy.tsum_eq_zero_add, hv0, hu0, Nat.cast_zero, sub_zero, zero_add,
    pow_one, pow_one]
  have hterm0 : ((N - 1 : ℕ) : ℝ) / y < ((N - 1 : ℕ) : ℝ) / x :=
    div_lt_div_of_pos_left (by exact_mod_cast (by omega : 1 ≤ N - 1)) hx0 hxy
  have hx_sub :
      (∑' b : ℕ, ((v (b + 1) : ℝ) - (u (b + 1) : ℝ)) / x ^ (b + 1 + 1)) =
        ∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / x ^ (i + 2) := rfl
  have hy_sub :
      (∑' b : ℕ, ((v (b + 1) : ℝ) - (u (b + 1) : ℝ)) / y ^ (b + 1 + 1)) =
        ∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / y ^ (i + 2) := rfl
  rw [hx_sub, hy_sub]
  rcases le_or_gt K 1 with hK1 | hK2
  · have htail : ∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / y ^ (i + 2) ≤
        ∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / x ^ (i + 2) := by
      refine ((summable_nat_add_iff 1).mpr hsy).tsum_le_tsum (fun i ↦ ?_)
        ((summable_nat_add_iff 1).mpr hsx)
      have hvu : (0 : ℝ) ≤ (v (i + 1) : ℝ) - (u (i + 1) : ℝ) := by
        have h1 : 1 ≤ v (i + 1) := hv_ge (i + 1) (by omega)
        have h2 : u (i + 1) ≤ K := huK (i + 1)
        have hle_real : (u (i + 1) : ℝ) ≤ v (i + 1) := by
          exact_mod_cast (by omega : u (i + 1) ≤ v (i + 1))
        linarith
      exact div_le_div_of_nonneg_left hvu (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hxy.le _)
    linarith
  · have hK2_real : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hxK : (K : ℝ) + 1 < x := by linarith
    have hyK : (K : ℝ) + 1 < y := hxK.trans hxy
    have hx_sub_pos : 0 < x - 1 := sub_pos.mpr hx1
    have hy_sub_pos : 0 < y - 1 := sub_pos.mpr hy1
    have hdiff_tail :
        -((K : ℝ) - 1) * (1 / (x * (x - 1)) - 1 / (y * (y - 1))) ≤
          (∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / x ^ (i + 2)) -
          (∑' i : ℕ, ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / y ^ (i + 2)) := by
      rw [← ((summable_nat_add_iff 1).mpr hsx).tsum_sub ((summable_nat_add_iff 1).mpr hsy)]
      have hlow_sum : -((K : ℝ) - 1) * (1 / (x * (x - 1)) - 1 / (y * (y - 1))) =
          ∑' i : ℕ, (-(K - 1 : ℝ)) * (1 / x ^ (i + 2) - 1 / y ^ (i + 2)) := by
        rw [tsum_mul_left,
          (summable_const_div_pow_add_two 1 hx1).tsum_sub (summable_const_div_pow_add_two 1 hy1),
          tsum_const_div_pow_add_two 1 hx1, tsum_const_div_pow_add_two 1 hy1]
      rw [hlow_sum]
      have hsumm_low :
          Summable fun i : ℕ ↦ (-(K - 1 : ℝ)) * (1 / x ^ (i + 2) - 1 / y ^ (i + 2)) :=
        ((summable_const_div_pow_add_two 1 hx1).sub
          (summable_const_div_pow_add_two 1 hy1)).mul_left _
      refine hsumm_low.tsum_le_tsum (fun i ↦ ?_)
        (((summable_nat_add_iff 1).mpr hsx).sub ((summable_nat_add_iff 1).mpr hsy))
      have hpow_nonneg : 0 ≤ 1 / x ^ (i + 2) - 1 / y ^ (i + 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hxy.le _)
      have hcoef : -((K : ℝ) - 1) ≤ (v (i + 1) : ℝ) - (u (i + 1) : ℝ) := by
        have h1 : (1 : ℝ) ≤ v (i + 1) := by exact_mod_cast hv_ge (i + 1) (by omega)
        have h2 : (u (i + 1) : ℝ) ≤ K := by exact_mod_cast huK (i + 1)
        linarith
      calc
        (-(K - 1 : ℝ)) * (1 / x ^ (i + 2) - 1 / y ^ (i + 2))
            ≤ ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) * (1 / x ^ (i + 2) - 1 / y ^ (i + 2)) :=
          mul_le_mul_of_nonneg_right hcoef hpow_nonneg
        _ = ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / x ^ (i + 2) -
              ((v (i + 1) : ℝ) - (u (i + 1) : ℝ)) / y ^ (i + 2) := by ring
    have hid : 1 / (x * (x - 1)) - 1 / (y * (y - 1)) =
        (1 / x - 1 / y) * (1 / (y - 1) + 1 / (x - 1) + 1 / ((x - 1) * (y - 1))) := by
      field_simp [hx0.ne', hy0.ne', hx_sub_pos.ne', hy_sub_pos.ne']
      ring
    have hcoeff_lt : ((K : ℝ) - 1) * (1 / (y - 1) + 1 / (x - 1) + 1 / ((x - 1) * (y - 1))) <
        ((N - 1 : ℕ) : ℝ) := by
      have h1 : ((K : ℝ) - 1) / (y - 1) < 1 := (div_lt_one hy_sub_pos).mpr (by linarith)
      have h2 : ((K : ℝ) - 1) / (x - 1) < 1 := (div_lt_one hx_sub_pos).mpr (by linarith)
      have h3 : ((K : ℝ) - 1) / ((x - 1) * (y - 1)) < 1 := by
        rw [div_lt_one (mul_pos hx_sub_pos hy_sub_pos)]; nlinarith
      have hN1_ge : (4 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ N - 1)
      calc
        ((K : ℝ) - 1) * (1 / (y - 1) + 1 / (x - 1) + 1 / ((x - 1) * (y - 1)))
            = ((K : ℝ) - 1) / (y - 1) + ((K : ℝ) - 1) / (x - 1) +
                ((K : ℝ) - 1) / ((x - 1) * (y - 1)) := by ring
        _ < 3 := by linarith
        _ < ((N - 1 : ℕ) : ℝ) := by linarith
    have hinv_pos : 0 < 1 / x - 1 / y := sub_pos.mpr (one_div_lt_one_div_of_lt hx0 hxy)
    have hcastN1 : ((N - 1 : ℕ) : ℝ) / x - ((N - 1 : ℕ) : ℝ) / y =
        ((N - 1 : ℕ) : ℝ) * (1 / x - 1 / y) := by ring
    nlinarith [hid, hdiff_tail, hcoeff_lt, hinv_pos, hcastN1]

/-- Lower bound `1 < seriesEval u v ((N : ℝ) - 1 - alphaBound K N)`. -/
private lemma one_lt_seriesEval_left {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (huK : ∀ i, u i ≤ K) (hN : K + 3 ≤ N) (hv0 : v 0 = N - 1)
    (hv_ge : ∀ i, 1 ≤ i → 1 ≤ v i) (hv_le : ∀ i, 1 ≤ i → v i ≤ N - 2) :
    1 < seriesEval u v ((N : ℝ) - 1 - alphaBound K N) := by
  let x₀ : ℝ := (N : ℝ) - 1 - alphaBound K N
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have h2_le : 2 ≤ x₀ := two_le_sub_one_sub_alphaBound hN
  have hx₀_1 : 1 < x₀ := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hvM : ∀ i, v i ≤ N - 1 := fun i ↦ by
    cases i with | zero => rw [hv0] | succ k => exact (hv_le (k + 1) (by omega)).trans (by omega)
  have hα_le : alphaParam u x₀ ≤ alphaBound K N :=
    (alphaParam_le_div hu0 huK hx₀_1).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by linarith)
        (sub_two_lt_sub_one_sub_alphaBound hN).le)
  have hhs := summable_seriesEval (u := u) hvM hx₀_1
  rw [seriesEval, hhs.tsum_eq_zero_add, hv0]
  have htail : (1 - alphaParam u x₀) / (x₀ * (x₀ - 1)) ≤
      ∑' i : ℕ, ((v (i + 1) : ℝ) - alphaParam u x₀) / x₀ ^ (i + 2) := by
    rw [← tsum_const_div_pow_add_two (1 - alphaParam u x₀) hx₀_1]
    refine (summable_const_div_pow_add_two _ hx₀_1).tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff 1).mpr hhs)
    have h1 : (1 : ℝ) ≤ v (i + 1) := by exact_mod_cast hv_ge (i + 1) (by omega)
    gcongr
  have hα_lt1 : alphaParam u x₀ < 1 :=
    alphaParam_lt_one hu0 huK hx₀_1 (by linarith [add_one_le_sub_one_sub_alphaBound hN])
  have htail_pos : 0 < (1 - alphaParam u x₀) / (x₀ * (x₀ - 1)) :=
    div_pos (sub_pos.mpr hα_lt1) (mul_pos hx₀_pos (by linarith))
  have hcastN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcastN1, pow_one]
  have hfirst : 1 ≤ ((N : ℝ) - 1 - alphaParam u x₀) / x₀ :=
    (one_le_div hx₀_pos).mpr (by linarith [hα_le])
  linarith

/-- Upper bound `seriesEval u v (N : ℝ) < 1` for `K + 3 ≤ N` and `1 ≤ v i ≤ N - 2` (`i ≥ 1`). -/
private lemma seriesEval_right_lt_one {u v : ℕ → ℕ} {K N : ℕ} (hN : K + 3 ≤ N) (hv0 : v 0 = N - 1)
    (hv_le : ∀ i, 1 ≤ i → v i ≤ N - 2) :
    seriesEval u v (N : ℝ) < 1 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hN1 : (1 : ℝ) < N := by linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsub_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hvM : ∀ i, v i ≤ N - 1 := fun i ↦ by
    cases i with | zero => rw [hv0] | succ k => exact (hv_le (k + 1) (by omega)).trans (by omega)
  have hhs := summable_seriesEval (u := u) hvM hN1
  rw [seriesEval, hhs.tsum_eq_zero_add, hv0]
  have htail : ∑' i : ℕ, ((v (i + 1) : ℝ) - alphaParam u (N : ℝ)) / (N : ℝ) ^ (i + 2) ≤
      (((N : ℝ) - 2) - alphaParam u (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [← tsum_const_div_pow_add_two (((N : ℝ) - 2) - alphaParam u (N : ℝ)) hN1]
    refine ((summable_nat_add_iff 1).mpr hhs).tsum_le_tsum (fun i ↦ ?_)
      (summable_const_div_pow_add_two _ hN1)
    have hle : (v (i + 1) : ℝ) ≤ (N : ℝ) - 2 := by
      have : (v (i + 1) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hv_le (i + 1) (by omega)
      rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at this
    gcongr
  have hcastN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcastN1, pow_one]
  have hα_nonneg : 0 ≤ alphaParam u (N : ℝ) := alphaParam_nonneg u hN1
  have hcomb : (((N : ℝ) - 1) - alphaParam u (N : ℝ)) / (N : ℝ) +
      (((N : ℝ) - 2) - alphaParam u (N : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) =
      1 - 1 / ((N : ℝ) * ((N : ℝ) - 1)) - alphaParam u (N : ℝ) / ((N : ℝ) - 1) := by
    field_simp [hN_pos.ne', hsub_pos.ne']
    ring
  have hpos_term : 0 < 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by positivity
  have hnonneg_α : 0 ≤ alphaParam u (N : ℝ) / ((N : ℝ) - 1) := div_nonneg hα_nonneg hsub_pos.le
  linarith

/-- Lower orbit sequence $x_n = \sum_{k=0}^\infty (u_{n+k} - \alpha(\beta)) / \beta^{k+1}$. -/
noncomputable def lowerOrbitSeq (u : ℕ → ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, ((u (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1)

/-- Explicit unfolding equation for `lowerOrbitSeq`. -/
lemma lowerOrbitSeq_def :
    lowerOrbitSeq = fun (u : ℕ → ℕ) (β : ℝ) (n : ℕ) ↦
      ∑' k : ℕ, ((u (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
  rfl

/-- Pointwise evaluation formula for `lowerOrbitSeq`. -/
@[simp, grind =]
lemma lowerOrbitSeq_apply (u : ℕ → ℕ) (β : ℝ) (n : ℕ) :
    lowerOrbitSeq u β n = ∑' k : ℕ, ((u (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
  rfl

/-- Upper orbit sequence $y_n = \sum_{k=0}^\infty (v_{n+k} - \alpha(\beta)) / \beta^{k+1}$. -/
noncomputable def upperOrbitSeq (u v : ℕ → ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, ((v (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1)

/-- Explicit unfolding equation for `upperOrbitSeq`. -/
lemma upperOrbitSeq_def :
    upperOrbitSeq = fun (u v : ℕ → ℕ) (β : ℝ) (n : ℕ) ↦
      ∑' k : ℕ, ((v (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
  rfl

/-- Pointwise evaluation formula for `upperOrbitSeq`. -/
@[simp, grind =]
lemma upperOrbitSeq_apply (u v : ℕ → ℕ) (β : ℝ) (n : ℕ) :
    upperOrbitSeq u v β n = ∑' k : ℕ, ((v (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
  rfl

/-- Series positivity from lexicographic inequality `toLex x ≤ toLex y` when `β ≥ K + 1`. -/
private lemma tsum_lex_sub_nonneg {x y : ℕ → ℕ} {K : ℕ} (hx : ∀ i, x i ≤ K) (hy : ∀ i, y i ≤ K)
    (hlex : toLex x ≤ toLex y) {β : ℝ} (hβ : 1 < β) (hKβ : (K : ℝ) + 1 ≤ β) :
    0 ≤ ∑' i : ℕ, ((y i : ℝ) - (x i : ℝ)) / β ^ (i + 1) := by
  rcases eq_or_lt_of_le hlex with heq | hlt
  · rw [toLex_inj] at heq
    simp [heq]
  obtain ⟨m, hm_eq, hm_lt⟩ := hlt
  simp only [Pi.toLex_apply] at hm_eq hm_lt
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hdiff : Summable fun i : ℕ ↦ ((y i : ℝ) - (x i : ℝ)) / β ^ (i + 1) :=
    ((summable_u_div_pow hy hβ).sub (summable_u_div_pow hx hβ)).congr fun i ↦ by rw [sub_div]
  rw [← hdiff.sum_add_tsum_nat_add m]
  have hhead : ∑ i ∈ Finset.range m, ((y i : ℝ) - (x i : ℝ)) / β ^ (i + 1) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hm_eq i (Finset.mem_range.mp hi), sub_self, zero_div]
  rw [hhead, zero_add]
  have htail := (summable_nat_add_iff m).mpr hdiff
  rw [htail.tsum_eq_zero_add, zero_add]
  have hbound : Summable fun k : ℕ ↦ -(K : ℝ) / β ^ (m + k + 2) :=
    ((summable_const_div_pow_add_two 1 hβ).mul_left (-(K : ℝ) / β ^ m)).congr fun k ↦ by
      rw [show m + k + 2 = m + (k + 2) by omega, pow_add]
      field_simp [(pow_pos hβ0 _).ne']
      ring
  have hbound_val : ∑' k : ℕ, -(K : ℝ) / β ^ (m + k + 2) =
      -(K : ℝ) / (β ^ (m + 1) * (β - 1)) := by
    have hcongr : ∑' k : ℕ, (-(K : ℝ) / β ^ m) * (1 / β ^ (k + 2)) =
        ∑' k : ℕ, -(K : ℝ) / β ^ (m + k + 2) := tsum_congr fun k ↦ by
      rw [show m + k + 2 = m + (k + 2) by omega, pow_add]
      field_simp [(pow_pos hβ0 _).ne']
      ring
    rw [← hcongr, tsum_mul_left, tsum_const_div_pow_add_two 1 hβ]
    have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
    field_simp [hβ0.ne', hsub]
    ring
  have htail_shift : Summable fun k : ℕ ↦
      ((y (m + (k + 1)) : ℝ) - (x (m + (k + 1)) : ℝ)) / β ^ (m + (k + 1) + 1) :=
    ((summable_nat_add_iff 1).mpr htail).congr fun k ↦ by simp only [Nat.add_comm]
  have htail_le : ∑' k : ℕ, -(K : ℝ) / β ^ (m + k + 2) ≤
      ∑' k : ℕ, ((y (k + 1 + m) : ℝ) - (x (k + 1 + m) : ℝ)) / β ^ (k + 1 + m + 1) := by
    have h_eq : ∑' k : ℕ, ((y (k + 1 + m) : ℝ) - (x (k + 1 + m) : ℝ)) / β ^ (k + 1 + m + 1) =
        ∑' k : ℕ, ((y (m + (k + 1)) : ℝ) - (x (m + (k + 1)) : ℝ)) / β ^ (m + (k + 1) + 1) :=
      tsum_congr fun k ↦ by rw [show k + 1 + m = m + (k + 1) by omega]
    rw [h_eq]
    refine hbound.tsum_le_tsum (fun k ↦ ?_) htail_shift
    rw [show m + (k + 1) + 1 = m + k + 2 by omega]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hβ0.le _)
    have h1 : (x (m + (k + 1)) : ℝ) ≤ K := by exact_mod_cast hx (m + (k + 1))
    have h2 : (0 : ℝ) ≤ y (m + (k + 1)) := Nat.cast_nonneg _
    linarith
  have hm_ge : (1 : ℝ) ≤ (y m : ℝ) - (x m : ℝ) := by
    have : (x m : ℝ) + 1 ≤ y m := by exact_mod_cast (hm_lt : x m + 1 ≤ y m)
    linarith
  have hfirst_ge : (1 : ℝ) / β ^ (m + 1) ≤ ((y m : ℝ) - (x m : ℝ)) / β ^ (m + 1) :=
    div_le_div_of_nonneg_right hm_ge (pow_nonneg hβ0.le (m + 1))
  have hcomb_nonneg : 0 ≤ (1 : ℝ) / β ^ (m + 1) + -(K : ℝ) / (β ^ (m + 1) * (β - 1)) := by
    have hsub_pos : 0 < β - 1 := sub_pos.mpr hβ
    have h_eq : (1 : ℝ) / β ^ (m + 1) + -(K : ℝ) / (β ^ (m + 1) * (β - 1)) =
        (β - 1 - (K : ℝ)) / (β ^ (m + 1) * (β - 1)) := by
      field_simp [(pow_pos hβ0 _).ne', hsub_pos.ne']
      ring
    rw [h_eq]
    exact div_nonneg (by linarith) (mul_pos (pow_pos hβ0 _) hsub_pos).le
  linarith [htail_le, hbound_val]

/-- Analytic inverse realization theorem for $(\underline{u}, \underline{v})$. -/
theorem existsUnique_beta_realizing_series {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (hu_lex : ∀ n : ℕ, toLex u ≤ toLex (SymbolicDynamics.FullShift.shift n u))
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N)
    (hv0 : v 0 = N - 1) (hv : ∀ i : ℕ, 1 ≤ i → 1 ≤ v i ∧ v i ≤ N - 2) :
    ∃! β : ℝ, (N : ℝ) - 2 < β ∧
      HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β) / β ^ (i + 1)) 1 ∧
      ((N : ℝ) - 1 - alphaBound K N < β ∧ β < (N : ℝ) ∧ 2 < β ∧ (K : ℝ) + 1 < β) ∧
      (lowerOrbitSeq u β 0 = 0 ∧
        (∀ n : ℕ, lowerOrbitSeq u β n ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ n : ℕ, β * lowerOrbitSeq u β n + alphaParam u β =
          (u n : ℝ) + lowerOrbitSeq u β (n + 1))) ∧
      (upperOrbitSeq u v β 0 = 1 ∧
        (∀ n : ℕ, 1 ≤ n → upperOrbitSeq u v β n ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ n : ℕ, β * upperOrbitSeq u v β n + alphaParam u β =
          (v n : ℝ) + upperOrbitSeq u v β (n + 1)) ∧
        Nat.ceil (alphaParam u β + β) = N) := by
  have hv_ge : ∀ i, 1 ≤ i → 1 ≤ v i := fun i hi ↦ (hv i hi).1
  have hv_le : ∀ i, 1 ≤ i → v i ≤ N - 2 := fun i hi ↦ (hv i hi).2
  have hvM : ∀ i, v i ≤ N - 1 := fun i ↦ by
    cases i with | zero => rw [hv0] | succ k => exact (hv_le (k + 1) (by omega)).trans (by omega)
  let a : ℝ := (N : ℝ) - 1 - alphaBound K N
  let b : ℝ := (N : ℝ)
  have ha_lt_b : a < b := by dsimp only [a, b]; linarith [alphaBound_nonneg hN]
  have hN2_lt_a : (N : ℝ) - 2 < a := sub_two_lt_sub_one_sub_alphaBound hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have h1_lt_a : 1 < a := by linarith
  have hcont : ContinuousOn (seriesEval u v) (Set.Icc a b) :=
    (continuousOn_seriesEval hu0 huK hvM).mono fun x hx ↦ h1_lt_a.trans_le hx.1
  have hmem : (1 : ℝ) ∈ Set.Ioo (seriesEval u v b) (seriesEval u v a) :=
    ⟨seriesEval_right_lt_one hN hv0 hv_le, one_lt_seriesEval_left hu0 huK hN hv0 hv_ge hv_le⟩
  obtain ⟨β, hβ_Ioo, hβ_eq⟩ := intermediate_value_Ioo' ha_lt_b.le hcont hmem
  have hβ_gt_N2 : (N : ℝ) - 2 < β := hN2_lt_a.trans hβ_Ioo.1
  have hβ_gt_a : (N : ℝ) - 1 - alphaBound K N < β := hβ_Ioo.1
  have hβ_lt_N : β < (N : ℝ) := hβ_Ioo.2
  have hβ_gt_2 : 2 < β := (two_le_sub_one_sub_alphaBound hN).trans_lt hβ_gt_a
  have hβ_gt_K1 : (K : ℝ) + 1 < β := (add_one_le_sub_one_sub_alphaBound hN).trans_lt hβ_gt_a
  have hβ_gt_1 : 1 < β := by linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt_1
  have hβ_sub_pos : 0 < β - 1 := sub_pos.mpr hβ_gt_1
  have hhasSum : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β) / β ^ (i + 1)) 1 := by
    rw [← hβ_eq]; exact (summable_seriesEval (u := u) hvM hβ_gt_1).hasSum
  have hlow0 : lowerOrbitSeq u β 0 = 0 := by
    rw [lowerOrbitSeq_apply]
    simpa only [zero_add] using (tsum_u_sub_alphaParam huK hβ_gt_1).symm
  have hlow_mem : ∀ n : ℕ, lowerOrbitSeq u β n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    have hs_n : Summable fun k : ℕ ↦ ((u (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
      ((summable_u_div_pow (fun k ↦ huK (n + k)) hβ_gt_1).sub
        (summable_const_div_pow_succ (alphaParam u β) hβ_gt_1)).congr fun k ↦ by rw [sub_div]
    have hlow_nonneg : 0 ≤ lowerOrbitSeq u β n := by
      have hdiff := hs_n.hasSum.sub (hasSum_u_sub_alphaParam huK hβ_gt_1)
      rw [sub_zero] at hdiff
      have h_eq : lowerOrbitSeq u β n =
          ∑' k : ℕ, (((SymbolicDynamics.FullShift.shift n u k : ℕ) : ℝ) - (u k : ℝ)) /
            β ^ (k + 1) := by
        rw [lowerOrbitSeq_apply, ← hdiff.tsum_eq]
        exact tsum_congr fun k ↦ by rw [SymbolicDynamics.FullShift.shift_apply, add_comm n k]; ring
      rw [h_eq]
      exact tsum_lex_sub_nonneg huK (fun k ↦ huK (n + k)) (hu_lex n) hβ_gt_1 hβ_gt_K1.le
    have hlow_lt_one : lowerOrbitSeq u β n < 1 := by
      have hα_nonneg := alphaParam_nonneg u hβ_gt_1
      have hle_sum : lowerOrbitSeq u β n ≤ (K : ℝ) / (β - 1) := by
        rw [lowerOrbitSeq_apply, ← tsum_const_div_pow_succ (K : ℝ) hβ_gt_1]
        refine hs_n.tsum_le_tsum (fun k ↦ ?_) (summable_const_div_pow_succ (K : ℝ) hβ_gt_1)
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hβ_pos.le _)
        have h1 : (u (n + k) : ℝ) ≤ K := by exact_mod_cast huK (n + k)
        linarith
      exact hle_sum.trans_lt ((div_lt_one hβ_sub_pos).mpr (by linarith))
    exact ⟨hlow_nonneg, hlow_lt_one⟩
  have hlow_rec : ∀ n : ℕ,
      β * lowerOrbitSeq u β n + alphaParam u β = (u n : ℝ) + lowerOrbitSeq u β (n + 1) := fun n ↦ by
    have hs_n : Summable fun k : ℕ ↦ ((u (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
      ((summable_u_div_pow (fun k ↦ huK (n + k)) hβ_gt_1).sub
        (summable_const_div_pow_succ (alphaParam u β) hβ_gt_1)).congr fun k ↦ by rw [sub_div]
    rw [lowerOrbitSeq_apply, hs_n.tsum_eq_zero_add, add_zero, pow_one, mul_add]
    have hfirst : β * (((u n : ℝ) - alphaParam u β) / β) = (u n : ℝ) - alphaParam u β := by
      field_simp [hβ_pos.ne']
    have htail :
        β * ∑' k : ℕ, ((u (n + (k + 1)) : ℝ) - alphaParam u β) / β ^ (k + 1 + 1) =
          lowerOrbitSeq u β (n + 1) := by
      rw [← tsum_mul_left, lowerOrbitSeq_apply]
      refine tsum_congr fun k ↦ ?_
      rw [show n + (k + 1) = n + 1 + k by omega, pow_succ']
      field_simp [hβ_pos.ne']
    rw [hfirst, htail]
    ring
  have hup0 : upperOrbitSeq u v β 0 = 1 := by
    rw [upperOrbitSeq_apply]
    simpa only [zero_add] using hhasSum.tsum_eq
  have hup_mem : ∀ n : ℕ, 1 ≤ n → upperOrbitSeq u v β n ∈ Set.Ioo (0 : ℝ) 1 := fun n hn ↦ by
    have hs_vn : Summable fun k : ℕ ↦ ((v (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
      ((summable_u_div_pow (fun k ↦ hvM (n + k)) hβ_gt_1).sub
        (summable_const_div_pow_succ (alphaParam u β) hβ_gt_1)).congr fun k ↦ by rw [sub_div]
    have hup_pos : 0 < upperOrbitSeq u v β n := by
      have hdiff := hs_vn.hasSum.sub (hasSum_u_sub_alphaParam huK hβ_gt_1)
      rw [sub_zero] at hdiff
      have hsum_vu : Summable fun k : ℕ ↦ ((v (n + k) : ℝ) - (u k : ℝ)) / β ^ (k + 1) :=
        ((summable_u_div_pow (fun k ↦ hvM (n + k)) hβ_gt_1).sub
          (summable_u_div_pow huK hβ_gt_1)).congr fun k ↦ by rw [sub_div]
      have h_eq : upperOrbitSeq u v β n =
          ∑' k : ℕ, ((v (n + k) : ℝ) - (u k : ℝ)) / β ^ (k + 1) := by
        rw [upperOrbitSeq_apply, ← hdiff.tsum_eq]
        exact tsum_congr fun k ↦ by ring
      rw [h_eq, hsum_vu.tsum_eq_zero_add, add_zero, pow_one, hu0, Nat.cast_zero, sub_zero]
      have htail : (1 - (K : ℝ)) / (β * (β - 1)) ≤
          ∑' k : ℕ, ((v (n + (k + 1)) : ℝ) - (u (k + 1) : ℝ)) / β ^ (k + 1 + 1) := by
        rw [← tsum_const_div_pow_add_two (1 - (K : ℝ)) hβ_gt_1]
        refine (summable_const_div_pow_add_two _ hβ_gt_1).tsum_le_tsum (fun k ↦ ?_)
          ((summable_nat_add_iff 1).mpr hsum_vu)
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hβ_pos.le _)
        have h1 : (1 : ℝ) ≤ v (n + (k + 1)) := by exact_mod_cast hv_ge (n + (k + 1)) (by omega)
        have h2 : (u (k + 1) : ℝ) ≤ K := by exact_mod_cast huK (k + 1)
        linarith
      have hfirst : 1 / β ≤ (v n : ℝ) / β := by
        have h1 : (1 : ℝ) ≤ v n := by exact_mod_cast hv_ge n hn
        gcongr
      have hpos_rhs : 0 < 1 / β + (1 - (K : ℝ)) / (β * (β - 1)) := by
        have h_comb : 1 / β + (1 - (K : ℝ)) / (β * (β - 1)) =
            (β - (K : ℝ)) / (β * (β - 1)) := by
          field_simp [hβ_pos.ne', hβ_sub_pos.ne']; ring
        rw [h_comb]
        exact div_pos (by linarith) (mul_pos hβ_pos hβ_sub_pos)
      linarith
    have hup_lt : upperOrbitSeq u v β n < 1 := by
      have hdiff := (summable_seriesEval (u := u) hvM hβ_gt_1).hasSum.sub hs_vn.hasSum
      rw [hhasSum.tsum_eq] at hdiff
      have hsum_vv : Summable fun k : ℕ ↦ ((v k : ℝ) - (v (n + k) : ℝ)) / β ^ (k + 1) :=
        ((summable_u_div_pow hvM hβ_gt_1).sub
          (summable_u_div_pow (fun k ↦ hvM (n + k)) hβ_gt_1)).congr fun k ↦ by rw [sub_div]
      have h_eq : 1 - upperOrbitSeq u v β n =
          ∑' k : ℕ, ((v k : ℝ) - (v (n + k) : ℝ)) / β ^ (k + 1) := by
        rw [upperOrbitSeq_apply, ← hdiff.tsum_eq]
        exact tsum_congr fun k ↦ by ring
      have hpos_sub : 0 < 1 - upperOrbitSeq u v β n := by
        rw [h_eq, hsum_vv.tsum_eq_zero_add, hv0, pow_one]
        have htail : (3 - (N : ℝ)) / (β * (β - 1)) ≤
            ∑' k : ℕ, ((v (k + 1) : ℝ) - (v (n + (k + 1)) : ℝ)) / β ^ (k + 1 + 1) := by
          rw [← tsum_const_div_pow_add_two (3 - (N : ℝ)) hβ_gt_1]
          refine (summable_const_div_pow_add_two _ hβ_gt_1).tsum_le_tsum (fun k ↦ ?_)
            ((summable_nat_add_iff 1).mpr hsum_vv)
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hβ_pos.le _)
          have h1 : (1 : ℝ) ≤ v (k + 1) := by exact_mod_cast hv_ge (k + 1) (by omega)
          have h2 : (v (n + (k + 1)) : ℝ) ≤ (N : ℝ) - 2 := by
            have : (v (n + (k + 1)) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
              exact_mod_cast hv_le (n + (k + 1)) (by omega)
            rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at this
          linarith
        have hfirst : 1 / β ≤ ((N - 1 : ℕ) - (v (n + 0) : ℝ)) / β := by
          refine div_le_div_of_nonneg_right ?_ hβ_pos.le
          have hle : (v n : ℝ) ≤ (N : ℝ) - 2 := by
            have : (v n : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hv_le n hn
            rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at this
          have hcastN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [hcastN1, add_zero]
          linarith
        have hpos_rhs : 0 < 1 / β + (3 - (N : ℝ)) / (β * (β - 1)) := by
          have h_comb : 1 / β + (3 - (N : ℝ)) / (β * (β - 1)) =
              (β - ((N : ℝ) - 2)) / (β * (β - 1)) := by
            field_simp [hβ_pos.ne', hβ_sub_pos.ne']; ring
          rw [h_comb]
          exact div_pos (by linarith) (mul_pos hβ_pos hβ_sub_pos)
        linarith
      linarith
    exact ⟨hup_pos, hup_lt⟩
  have hup_rec : ∀ n : ℕ,
      β * upperOrbitSeq u v β n + alphaParam u β =
        (v n : ℝ) + upperOrbitSeq u v β (n + 1) := fun n ↦ by
    have hs_n : Summable fun k : ℕ ↦ ((v (n + k) : ℝ) - alphaParam u β) / β ^ (k + 1) :=
      ((summable_u_div_pow (fun k ↦ hvM (n + k)) hβ_gt_1).sub
        (summable_const_div_pow_succ (alphaParam u β) hβ_gt_1)).congr fun k ↦ by rw [sub_div]
    rw [upperOrbitSeq_apply, hs_n.tsum_eq_zero_add, add_zero, pow_one, mul_add]
    have hfirst : β * (((v n : ℝ) - alphaParam u β) / β) = (v n : ℝ) - alphaParam u β := by
      field_simp [hβ_pos.ne']
    have htail :
        β * ∑' k : ℕ, ((v (n + (k + 1)) : ℝ) - alphaParam u β) / β ^ (k + 1 + 1) =
          upperOrbitSeq u v β (n + 1) := by
      rw [← tsum_mul_left, upperOrbitSeq_apply]
      refine tsum_congr fun k ↦ ?_
      rw [show n + (k + 1) = n + 1 + k by omega, pow_succ']
      field_simp [hβ_pos.ne']
    rw [hfirst, htail]
    ring
  have hceil : Nat.ceil (alphaParam u β + β) = N := by
    have hrec0 := hup_rec 0
    rw [hup0, mul_one, hv0, zero_add] at hrec0
    have h1 := hup_mem 1 le_rfl
    have heq : alphaParam u β + β = ((N - 1 : ℕ) : ℝ) + upperOrbitSeq u v β 1 := by linarith
    have hcastN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    rw [Nat.ceil_eq_iff (by omega : N ≠ 0), heq]
    exact ⟨by linarith [h1.1], by linarith [h1.2, hcastN1]⟩
  refine ⟨β, ⟨hβ_gt_N2, hhasSum, ⟨hβ_gt_a, hβ_lt_N, hβ_gt_2, hβ_gt_K1⟩,
    ⟨hlow0, hlow_mem, hlow_rec⟩, ⟨hup0, hup_mem, hup_rec, hceil⟩⟩, ?_⟩
  rintro β' ⟨hβ'_gt, hhasSum', -⟩
  exact (seriesEval_strictAntiOn_of_bounds hu0 huK hN hv0 hv_ge hv_le).injOn
    hβ'_gt hβ_gt_N2 (hhasSum'.tsum_eq.trans hβ_eq.symm)

/-- Uniqueness of $\beta > N - 2$ realizing the unit-sum series
$1 = \sum_{i=0}^\infty \frac{v_i - \alpha(\beta)}{\beta^{i+1}}$ for fixed $(\underline{u},
\underline{v})$ with $u_0 = 0$, $u_i \le K$, $K + 3 \le N$, $v_0 = N - 1$, and
$1 \le v_i \le N - 2$ ($i \ge 1$). -/
theorem eq_of_hasSum_realizing_series {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0)
    (huK : ∀ i : ℕ, u i ≤ K) (hN : K + 3 ≤ N) (hv0 : v 0 = N - 1)
    (hv : ∀ i : ℕ, 1 ≤ i → 1 ≤ v i ∧ v i ≤ N - 2) {β₁ β₂ : ℝ}
    (hβ₁ : (N : ℝ) - 2 < β₁) (hβ₂ : (N : ℝ) - 2 < β₂)
    (hs₁ : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β₁) / β₁ ^ (i + 1)) 1)
    (hs₂ : HasSum (fun i : ℕ ↦ ((v i : ℝ) - alphaParam u β₂) / β₂ ^ (i + 1)) 1) :
    β₁ = β₂ :=
  (seriesEval_strictAntiOn_of_bounds hu0 huK hN hv0 (fun i hi ↦ (hv i hi).1)
    (fun i hi ↦ (hv i hi).2)).injOn hβ₁ hβ₂ (hs₁.tsum_eq.trans hs₂.tsum_eq.symm)

end AnalyticRealization


end Papers.arxiv_2403_14230
