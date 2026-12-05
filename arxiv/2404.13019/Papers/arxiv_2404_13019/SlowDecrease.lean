module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Angot,
   "An elementary Tauberian proof of the Prime Number Theorem", arXiv:2404.13019 (v1),
   https://arxiv.org/abs/2404.13019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Slow Decrease at Infinity

This module formalizes the pointwise and uniform slow-decrease Tauberian conditions at `+∞` for
real-valued functions `u : ℝ → ℝ` from Section 2.1 of Philippe Angot, *An elementary Tauberian
proof of the Prime Number Theorem* (`arXiv:2404.13019v1`).

To avoid real-valued infimum and limit-inferior truncation conventions on unbounded families, all
inner lower and upper limits (`liminf`, `limsup`, interval infima and suprema) take values in the
complete linear order `EReal`, while outer right-hand limits as `λ → 1⁺` are expressed via
`Filter.Tendsto` along `𝓝[>] (1 : ℝ)`.

## Main declarations

* `Papers.arxiv_2404_13019.slowDecreaseLiminf`, `Papers.arxiv_2404_13019.slowDecreaseLimsup`:
  the inner lower limit of `u (lam * x) - u x` and upper limit of `u x - u (lam * x)` in `EReal`
  as `x → +∞`.
* `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`: Angot's pointwise right-hand slow-decrease
  condition requiring `slowDecreaseLiminf u` to converge in `EReal` along `𝓝[>] 1` to a limit
  `L ≥ 0`.
* `Papers.arxiv_2404_13019.uniformSlowDecreaseLiminf`,
  `Papers.arxiv_2404_13019.uniformSlowDecreaseLimsup`,
  `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop`: Schmidt's uniform slow-decrease
  condition taking the infimum of `u s - u x` over `s ∈ [x, lam * x]` inside `liminf_{x → +∞}`.
* `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_limsup_le_zero`,
  `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_iff_limsup_le_zero`: negation
  dualities between the `liminf` and `limsup` formulations.
* `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop`:
  unconditional proof that Schmidt's uniform slow-decrease condition implies
  `IsSlowlyDecreasingAtTop` (establishing that the outer right-hand limit
  `lim_{lam → 1⁺} slowDecreaseLiminf u lam` exists in `EReal`).
* `Papers.arxiv_2404_13019.exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform`:
  counterexample showing that `IsSlowlyDecreasingAtTop u` does not imply
  `IsUniformlySlowlyDecreasingAtTop u`, even for continuous, nonnegative, locally integrable
  functions on `[0, +∞)`.
* `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation`: sharp
  repaired equivalence under controlled right-endpoint upper oscillation on `[x, lam * x]`.
* `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn`: functions
  `x ↦ F x / x` with `F` monotone on `[1, +∞)` and `F x ≤ C * x` are uniformly slowly decreasing
  with limit `0`.

## Source correspondence

* `crmath_pnt_psd.tex`, Section 2.1, Definition 1 (`\label{def:sdi}`, Eq. `\label{eq:sdi}`):
  `Papers.arxiv_2404_13019.slowDecreaseLiminf`,
  `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`.
* `crmath_pnt_psd.tex`, Section 2.1, Footnote 2:
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_of_monotoneOn`,
  `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_of_monotoneOn`.
* `crmath_pnt_psd.tex`, Section 2.1, Proposition 1 (`\label{prop:sdi}`, Eqs. `\label{eq:sdi_inf}`):
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_limsup_le_zero`,
  `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_iff_limsup_le_zero`,
  `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop`,
  `Papers.arxiv_2404_13019.exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform`,
  `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation`.

## Formalization Notes

* In `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`), Section 2.1, Proposition 1 (`\label{prop:sdi}`,
  lines 436–484), Eqs. `\label{eq:sdi}` ↔ `\label{eq:sdi_sup}`,
  `\label{eq:sdi_inf}` ↔ `\label{eq:sdi_limsup}`, and `\label{eq:sdi_inf}` → `\label{eq:sdi}`
  hold unconditionally, whereas `\label{eq:sdi}` → `\label{eq:sdi_inf}` has a statement
  discrepancy: lines 469–480 choose a single sequence `(x_n)` independent of `λ` and bound
  `u(λ x_n) - u(x_n) ≥ inf_{x_n ≤ s ≤ λ x_n} (u(s) - u(x_n))`, which bounds the interval infimum
  from above rather than from below. Narrow downward spikes of width `1 / (k + 2)` and depth `1`
  yield a continuous, nonnegative, locally integrable `u` with `slowDecreaseLiminf u → 0` and
  `uniformSlowDecreaseLiminf u → -1` as `λ → 1⁺`
  (`Papers.arxiv_2404_13019.exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform`).
  Equivalence holds under right-endpoint upper oscillation control
  (`Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation`), and
  `x ↦ ψ(x) / x` satisfies `IsUniformlySlowlyDecreasingAtTop` directly via
  `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn`.
-/

public section

namespace Papers.arxiv_2404_13019

open Filter Set Topology

/-! ### Pointwise and uniform slow-decrease definitions -/

/-- For `u : ℝ → ℝ` and dilation factor `lam : ℝ`, the lower limit in `EReal` of
`u (lam * x) - u x` as `x → +∞`. -/
noncomputable def slowDecreaseLiminf (u : ℝ → ℝ) (lam : ℝ) : EReal :=
  Filter.liminf (fun x : ℝ ↦ ((u (lam * x) - u x : ℝ) : EReal)) atTop

/-- Definitional expansion of `slowDecreaseLiminf`. -/
theorem slowDecreaseLiminf_def (u : ℝ → ℝ) (lam : ℝ) :
    slowDecreaseLiminf u lam =
      Filter.liminf (fun x : ℝ ↦ ((u (lam * x) - u x : ℝ) : EReal)) atTop := by rfl

/-- For `u : ℝ → ℝ` and dilation factor `lam : ℝ`, the upper limit in `EReal` of
`u x - u (lam * x)` as `x → +∞`. -/
noncomputable def slowDecreaseLimsup (u : ℝ → ℝ) (lam : ℝ) : EReal :=
  Filter.limsup (fun x : ℝ ↦ ((u x - u (lam * x) : ℝ) : EReal)) atTop

/-- Definitional expansion of `slowDecreaseLimsup`. -/
theorem slowDecreaseLimsup_def (u : ℝ → ℝ) (lam : ℝ) :
    slowDecreaseLimsup u lam =
      Filter.limsup (fun x : ℝ ↦ ((u x - u (lam * x) : ℝ) : EReal)) atTop := by rfl

/-- `slowDecreaseLimsup u lam` is the negation of `slowDecreaseLiminf u lam` in `EReal`. -/
@[simp, grind =]
theorem slowDecreaseLimsup_eq_neg_slowDecreaseLiminf (u : ℝ → ℝ) (lam : ℝ) :
    slowDecreaseLimsup u lam = -slowDecreaseLiminf u lam := by
  rw [slowDecreaseLimsup_def, slowDecreaseLiminf_def, ← EReal.limsup_neg]
  congr 1; ext x
  change ((u x - u (lam * x) : ℝ) : EReal) = -((u (lam * x) - u x : ℝ) : EReal)
  rw [← EReal.coe_neg, neg_sub]

/-- A function `u : ℝ → ℝ` is slowly decreasing at `+∞` if `slowDecreaseLiminf u lam` converges in
`EReal` as `lam → 1⁺` to a nonnegative limit `L ≥ 0`. -/
def IsSlowlyDecreasingAtTop (u : ℝ → ℝ) : Prop :=
  ∃ L : EReal, 0 ≤ L ∧ Tendsto (slowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L)

/-- Definitional equality for `IsSlowlyDecreasingAtTop`. -/
theorem isSlowlyDecreasingAtTop_def (u : ℝ → ℝ) :
    IsSlowlyDecreasingAtTop u =
      ∃ L : EReal, 0 ≤ L ∧ Tendsto (slowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L) := by rfl

/-- Equivalence unfolding `IsSlowlyDecreasingAtTop`. -/
@[grind =]
theorem isSlowlyDecreasingAtTop_iff {u : ℝ → ℝ} :
    IsSlowlyDecreasingAtTop u ↔
      ∃ L : EReal, 0 ≤ L ∧ Tendsto (slowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L) := by rfl

/-- For `u : ℝ → ℝ` and dilation factor `lam : ℝ`, the lower limit in `EReal` as `x → +∞` of the
interval infimum `⨅ s ∈ [x, lam * x], (u s - u x)`. -/
noncomputable def uniformSlowDecreaseLiminf (u : ℝ → ℝ) (lam : ℝ) : EReal :=
  Filter.liminf (fun x : ℝ ↦ ⨅ s ∈ Set.Icc x (lam * x), ((u s - u x : ℝ) : EReal)) atTop

/-- Definitional expansion of `uniformSlowDecreaseLiminf`. -/
theorem uniformSlowDecreaseLiminf_def (u : ℝ → ℝ) (lam : ℝ) :
    uniformSlowDecreaseLiminf u lam =
      Filter.liminf (fun x : ℝ ↦ ⨅ s ∈ Set.Icc x (lam * x), ((u s - u x : ℝ) : EReal)) atTop := by
  rfl

/-- For `u : ℝ → ℝ` and dilation factor `lam : ℝ`, the upper limit in `EReal` as `x → +∞` of the
interval supremum `⨆ s ∈ [x, lam * x], (u x - u s)`. -/
noncomputable def uniformSlowDecreaseLimsup (u : ℝ → ℝ) (lam : ℝ) : EReal :=
  Filter.limsup (fun x : ℝ ↦ ⨆ s ∈ Set.Icc x (lam * x), ((u x - u s : ℝ) : EReal)) atTop

/-- Definitional expansion of `uniformSlowDecreaseLimsup`. -/
theorem uniformSlowDecreaseLimsup_def (u : ℝ → ℝ) (lam : ℝ) :
    uniformSlowDecreaseLimsup u lam =
      Filter.limsup (fun x : ℝ ↦ ⨆ s ∈ Set.Icc x (lam * x), ((u x - u s : ℝ) : EReal)) atTop := by
  rfl

/-- `uniformSlowDecreaseLimsup u lam` is the negation of `uniformSlowDecreaseLiminf u lam`. -/
@[simp, grind =]
theorem uniformSlowDecreaseLimsup_eq_neg_uniformSlowDecreaseLiminf (u : ℝ → ℝ) (lam : ℝ) :
    uniformSlowDecreaseLimsup u lam = -uniformSlowDecreaseLiminf u lam := by
  rw [uniformSlowDecreaseLimsup_def, uniformSlowDecreaseLiminf_def, ← EReal.limsup_neg]
  congr 1; ext x
  change (⨆ s ∈ Set.Icc x (lam * x), ((u x - u s : ℝ) : EReal)) =
    EReal.negOrderIso (⨅ s ∈ Set.Icc x (lam * x), ((u s - u x : ℝ) : EReal))
  rw [EReal.negOrderIso.map_iInf]
  congr 1; ext s; rw [OrderIso.map_iInf]; congr 1; ext _
  change ((u x - u s : ℝ) : EReal) = -((u s - u x : ℝ) : EReal)
  rw [← EReal.coe_neg, neg_sub]

/-- A function `u : ℝ → ℝ` is uniformly slowly decreasing at `+∞` (in Schmidt's sense) if
`uniformSlowDecreaseLiminf u lam` converges in `EReal` as `lam → 1⁺` to a limit `L ≥ 0`. -/
def IsUniformlySlowlyDecreasingAtTop (u : ℝ → ℝ) : Prop :=
  ∃ L : EReal, 0 ≤ L ∧ Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L)

/-- Definitional equality for `IsUniformlySlowlyDecreasingAtTop`. -/
theorem isUniformlySlowlyDecreasingAtTop_def (u : ℝ → ℝ) :
    IsUniformlySlowlyDecreasingAtTop u =
      ∃ L : EReal, 0 ≤ L ∧ Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L) := by rfl

/-- Equivalence unfolding `IsUniformlySlowlyDecreasingAtTop`. -/
@[grind =]
theorem isUniformlySlowlyDecreasingAtTop_iff {u : ℝ → ℝ} :
    IsUniformlySlowlyDecreasingAtTop u ↔
      ∃ L : EReal, 0 ≤ L ∧ Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 L) := by rfl

/-! ### Basic algebraic invariance and congruence -/

/-- Evaluating `slowDecreaseLiminf u` at `lam = 1` gives `0`. -/
@[simp, grind =]
theorem slowDecreaseLiminf_one (u : ℝ → ℝ) : slowDecreaseLiminf u 1 = 0 := by
  simp [slowDecreaseLiminf_def]

/-- Subtracting a constant from `u` leaves `slowDecreaseLiminf` unchanged. -/
@[simp]
theorem slowDecreaseLiminf_sub_const (u : ℝ → ℝ) (c : ℝ) (lam : ℝ) :
    slowDecreaseLiminf (fun x ↦ u x - c) lam = slowDecreaseLiminf u lam := by
  simp [slowDecreaseLiminf_def, sub_sub_sub_cancel_right]

/-- Adding a constant to `u` leaves `slowDecreaseLiminf` unchanged. -/
@[simp]
theorem slowDecreaseLiminf_add_const (u : ℝ → ℝ) (c : ℝ) (lam : ℝ) :
    slowDecreaseLiminf (fun x ↦ u x + c) lam = slowDecreaseLiminf u lam := by
  simp [slowDecreaseLiminf_def, add_sub_add_right_eq_sub]

/-- `slowDecreaseLiminf` depends only on the eventual behavior of `u` at `+∞` when `0 < lam`. -/
theorem slowDecreaseLiminf_congr {u₁ u₂ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (h : u₁ =ᶠ[atTop] u₂) : slowDecreaseLiminf u₁ lam = slowDecreaseLiminf u₂ lam := by
  rw [slowDecreaseLiminf_def, slowDecreaseLiminf_def]
  refine Filter.liminf_congr ?_
  filter_upwards [h, (Tendsto.const_mul_atTop hlam tendsto_id).eventually h] with x hx₁ hx₂
  dsimp only [id_eq] at hx₂; rw [hx₁, hx₂]

/-- Evaluating `uniformSlowDecreaseLiminf u` at `lam = 1` gives `0`. -/
@[simp, grind =]
theorem uniformSlowDecreaseLiminf_one (u : ℝ → ℝ) : uniformSlowDecreaseLiminf u 1 = 0 := by
  rw [uniformSlowDecreaseLiminf_def, show (fun x : ℝ ↦ ⨅ s ∈ Set.Icc x (1 * x),
    ((u s - u x : ℝ) : EReal)) = fun _ : ℝ ↦ (0 : EReal) by ext x; simp, Filter.liminf_const]

/-- Subtracting a constant from `u` leaves `uniformSlowDecreaseLiminf` unchanged. -/
@[simp]
theorem uniformSlowDecreaseLiminf_sub_const (u : ℝ → ℝ) (c : ℝ) (lam : ℝ) :
    uniformSlowDecreaseLiminf (fun x ↦ u x - c) lam = uniformSlowDecreaseLiminf u lam := by
  simp [uniformSlowDecreaseLiminf_def, sub_sub_sub_cancel_right]

/-- Adding a constant to `u` leaves `uniformSlowDecreaseLiminf` unchanged. -/
@[simp]
theorem uniformSlowDecreaseLiminf_add_const (u : ℝ → ℝ) (c : ℝ) (lam : ℝ) :
    uniformSlowDecreaseLiminf (fun x ↦ u x + c) lam = uniformSlowDecreaseLiminf u lam := by
  simp [uniformSlowDecreaseLiminf_def, add_sub_add_right_eq_sub]

/-- `uniformSlowDecreaseLiminf` depends only on the eventual behavior of `u` at `+∞`. -/
theorem uniformSlowDecreaseLiminf_congr {u₁ u₂ : ℝ → ℝ} (lam : ℝ) (h : u₁ =ᶠ[atTop] u₂) :
    uniformSlowDecreaseLiminf u₁ lam = uniformSlowDecreaseLiminf u₂ lam := by
  rw [uniformSlowDecreaseLiminf_def, uniformSlowDecreaseLiminf_def]
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine Filter.liminf_congr ?_
  filter_upwards [eventually_ge_atTop X] with x hx
  exact iInf_congr fun s ↦ iInf_congr fun hs ↦ by rw [hX x hx, hX s (hx.trans hs.1)]

/-- `IsSlowlyDecreasingAtTop` is invariant under subtracting a constant. -/
@[simp]
theorem isSlowlyDecreasingAtTop_sub_const {u : ℝ → ℝ} (c : ℝ) :
    IsSlowlyDecreasingAtTop (fun x ↦ u x - c) ↔ IsSlowlyDecreasingAtTop u := by
  rw [isSlowlyDecreasingAtTop_iff, isSlowlyDecreasingAtTop_iff,
    show slowDecreaseLiminf (fun x ↦ u x - c) = slowDecreaseLiminf u from
      funext (slowDecreaseLiminf_sub_const u c)]

/-- `IsSlowlyDecreasingAtTop` is invariant under adding a constant. -/
@[simp]
theorem isSlowlyDecreasingAtTop_add_const {u : ℝ → ℝ} (c : ℝ) :
    IsSlowlyDecreasingAtTop (fun x ↦ u x + c) ↔ IsSlowlyDecreasingAtTop u := by
  rw [isSlowlyDecreasingAtTop_iff, isSlowlyDecreasingAtTop_iff,
    show slowDecreaseLiminf (fun x ↦ u x + c) = slowDecreaseLiminf u from
      funext (slowDecreaseLiminf_add_const u c)]

/-- `IsUniformlySlowlyDecreasingAtTop` is invariant under subtracting a constant. -/
@[simp]
theorem isUniformlySlowlyDecreasingAtTop_sub_const {u : ℝ → ℝ} (c : ℝ) :
    IsUniformlySlowlyDecreasingAtTop (fun x ↦ u x - c) ↔ IsUniformlySlowlyDecreasingAtTop u := by
  rw [isUniformlySlowlyDecreasingAtTop_iff, isUniformlySlowlyDecreasingAtTop_iff,
    show uniformSlowDecreaseLiminf (fun x ↦ u x - c) = uniformSlowDecreaseLiminf u from
      funext (uniformSlowDecreaseLiminf_sub_const u c)]

/-- `IsUniformlySlowlyDecreasingAtTop` is invariant under adding a constant. -/
@[simp]
theorem isUniformlySlowlyDecreasingAtTop_add_const {u : ℝ → ℝ} (c : ℝ) :
    IsUniformlySlowlyDecreasingAtTop (fun x ↦ u x + c) ↔ IsUniformlySlowlyDecreasingAtTop u := by
  rw [isUniformlySlowlyDecreasingAtTop_iff, isUniformlySlowlyDecreasingAtTop_iff,
    show uniformSlowDecreaseLiminf (fun x ↦ u x + c) = uniformSlowDecreaseLiminf u from
      funext (uniformSlowDecreaseLiminf_add_const u c)]

/-- `IsSlowlyDecreasingAtTop` transfers across eventual equality at `+∞`. -/
theorem IsSlowlyDecreasingAtTop.congr {u₁ u₂ : ℝ → ℝ} (hu : IsSlowlyDecreasingAtTop u₁)
    (h : u₁ =ᶠ[atTop] u₂) : IsSlowlyDecreasingAtTop u₂ := by
  rcases hu with ⟨L, hL, hT⟩
  refine ⟨L, hL, hT.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact slowDecreaseLiminf_congr (zero_lt_one.trans hlam) h

/-- `IsUniformlySlowlyDecreasingAtTop` transfers across eventual equality at `+∞`. -/
theorem IsUniformlySlowlyDecreasingAtTop.congr {u₁ u₂ : ℝ → ℝ}
    (hu : IsUniformlySlowlyDecreasingAtTop u₁) (h : u₁ =ᶠ[atTop] u₂) :
    IsUniformlySlowlyDecreasingAtTop u₂ := by
  rcases hu with ⟨L, hL, hT⟩
  exact ⟨L, hL, hT.congr fun lam ↦ uniformSlowDecreaseLiminf_congr lam h⟩

/-- Nonnegative scalar multiples preserve `IsSlowlyDecreasingAtTop`. -/
theorem IsSlowlyDecreasingAtTop.const_mul {u : ℝ → ℝ} (hu : IsSlowlyDecreasingAtTop u) {c : ℝ}
    (hc : 0 ≤ c) : IsSlowlyDecreasingAtTop (fun x ↦ c * u x) := by
  rcases hu with ⟨L, hL, hT⟩
  have hc_ereal : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 hc
  refine ⟨(c : EReal) * L, mul_nonneg hc_ereal hL, ?_⟩
  have hmul :
      slowDecreaseLiminf (fun x ↦ c * u x) = fun lam ↦ (c : EReal) * slowDecreaseLiminf u lam := by
    ext lam
    rw [slowDecreaseLiminf_def, slowDecreaseLiminf_def,
      ← EReal.liminf_const_mul_of_nonneg_of_ne_top hc_ereal (EReal.coe_ne_top c)]
    congr 1; ext x; rw [← EReal.coe_mul, mul_sub]
  rw [hmul]
  exact EReal.Tendsto.const_mul hT (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))

/-! ### Negation dualities (`liminf` ↔ `limsup`) -/

/-- `IsSlowlyDecreasingAtTop u` is equivalent to `slowDecreaseLimsup u` converging in `EReal` along
`𝓝[>] 1` to a nonpositive limit `M ≤ 0`. -/
theorem isSlowlyDecreasingAtTop_iff_limsup_le_zero {u : ℝ → ℝ} :
    IsSlowlyDecreasingAtTop u ↔
      ∃ M : EReal, M ≤ 0 ∧ Tendsto (slowDecreaseLimsup u) (𝓝[>] 1) (𝓝 M) := by
  refine ⟨fun ⟨L, hL, hT⟩ ↦ ⟨-L, by simpa using EReal.neg_le_neg_iff.2 hL,
      hT.neg.congr fun lam ↦ (slowDecreaseLimsup_eq_neg_slowDecreaseLiminf u lam).symm⟩,
    fun ⟨M, hM, hT⟩ ↦ ⟨-M, by simpa using EReal.neg_le_neg_iff.2 hM,
      hT.neg.congr fun lam ↦ by rw [slowDecreaseLimsup_eq_neg_slowDecreaseLiminf, neg_neg]⟩⟩

/-- `IsUniformlySlowlyDecreasingAtTop u` is equivalent to `uniformSlowDecreaseLimsup u` converging
in `EReal` along `𝓝[>] 1` to a nonpositive limit `M ≤ 0`. -/
theorem isUniformlySlowlyDecreasingAtTop_iff_limsup_le_zero {u : ℝ → ℝ} :
    IsUniformlySlowlyDecreasingAtTop u ↔
      ∃ M : EReal, M ≤ 0 ∧ Tendsto (uniformSlowDecreaseLimsup u) (𝓝[>] 1) (𝓝 M) := by
  refine ⟨fun ⟨L, hL, hT⟩ ↦ ⟨-L, by simpa using EReal.neg_le_neg_iff.2 hL,
      hT.neg.congr fun lam ↦
        (uniformSlowDecreaseLimsup_eq_neg_uniformSlowDecreaseLiminf u lam).symm⟩,
    fun ⟨M, hM, hT⟩ ↦ ⟨-M, by simpa using EReal.neg_le_neg_iff.2 hM,
      hT.neg.congr fun lam ↦ by rw [uniformSlowDecreaseLimsup_eq_neg_uniformSlowDecreaseLiminf,
        neg_neg]⟩⟩

/-! ### Order properties and epsilon-delta characterizations -/

/-- For `1 ≤ lam`, the uniform interval `liminf` is bounded above by the pointwise `liminf`. -/
theorem uniformSlowDecreaseLiminf_le_slowDecreaseLiminf (u : ℝ → ℝ) {lam : ℝ} (hlam : 1 ≤ lam) :
    uniformSlowDecreaseLiminf u lam ≤ slowDecreaseLiminf u lam := by
  rw [uniformSlowDecreaseLiminf_def, slowDecreaseLiminf_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact biInf_le _ ⟨le_mul_of_one_le_left hx hlam, le_rfl⟩

/-- For `1 ≤ lam`, evaluating the interval infimum at `s = x` shows
`uniformSlowDecreaseLiminf u lam ≤ 0`. -/
theorem uniformSlowDecreaseLiminf_le_zero (u : ℝ → ℝ) {lam : ℝ} (hlam : 1 ≤ lam) :
    uniformSlowDecreaseLiminf u lam ≤ 0 := by
  rw [uniformSlowDecreaseLiminf_def]
  refine (Filter.liminf_le_liminf ?_).trans (Filter.liminf_const (0 : EReal)).le
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hle : (⨅ s ∈ Set.Icc x (lam * x), ((u s - u x : ℝ) : EReal)) ≤ ((u x - u x : ℝ) : EReal) :=
    biInf_le _ ⟨le_rfl, le_mul_of_one_le_left hx hlam⟩
  simpa using hle

/-- `uniformSlowDecreaseLiminf u` is antitone on `(1, +∞)` because enlarging `lam` enlarges the
interval `[x, lam * x]` for `x ≥ 0`. -/
theorem antitoneOn_uniformSlowDecreaseLiminf (u : ℝ → ℝ) :
    AntitoneOn (uniformSlowDecreaseLiminf u) (Set.Ioi 1) := fun _ _ _ _ hle ↦ by
  rw [uniformSlowDecreaseLiminf_def, uniformSlowDecreaseLiminf_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact biInf_mono fun s hs ↦ ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_right hle hx)⟩

/-- Because `uniformSlowDecreaseLiminf u` is antitone on `(1, +∞)` with values in the complete
linear order `EReal`, its right-hand limit along `𝓝[>] 1` always exists. -/
theorem tendsto_uniformSlowDecreaseLiminf_nhdsGT (u : ℝ → ℝ) :
    Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1)
      (𝓝 (sSup (uniformSlowDecreaseLiminf u '' Set.Ioi 1))) :=
  (antitoneOn_uniformSlowDecreaseLiminf u).tendsto_nhdsGT (OrderTop.bddAbove _)

/-- Since `uniformSlowDecreaseLiminf u lam ≤ 0` for `lam > 1`, uniform slow decrease is equivalent
to convergence of `uniformSlowDecreaseLiminf u` to `0` along `𝓝[>] 1`. -/
theorem isUniformlySlowlyDecreasingAtTop_iff_tendsto_zero {u : ℝ → ℝ} :
    IsUniformlySlowlyDecreasingAtTop u ↔
      Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 0) := by
  refine ⟨fun ⟨L, hL, hT⟩ ↦ ?_, fun hT ↦ ⟨0, le_rfl, hT⟩⟩
  have hle : L ≤ 0 := le_of_tendsto hT <| by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact uniformSlowDecreaseLiminf_le_zero u (le_of_lt hlam)
  exact le_antisymm hle hL ▸ hT

/-- Pointwise epsilon-delta consequence of `IsSlowlyDecreasingAtTop`. -/
theorem IsSlowlyDecreasingAtTop.eventually_sub_ge {u : ℝ → ℝ} (hu : IsSlowlyDecreasingAtTop u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℝ in 𝓝[>] 1, ∀ᶠ x : ℝ in atTop, -ε ≤ u (lam * x) - u x := by
  rcases hu with ⟨L, hL, hT⟩
  intro ε hε
  have hlt : ((-ε : ℝ) : EReal) < L := lt_of_lt_of_le (by exact_mod_cast neg_lt_zero.2 hε) hL
  filter_upwards [hT.eventually (eventually_gt_nhds hlt)] with lam hlam
  filter_upwards [eventually_lt_of_lt_liminf hlam] with x hx
  exact le_of_lt (EReal.coe_lt_coe_iff.1 hx)

/-- Epsilon-delta characterization of Schmidt's uniform slow-decrease property. -/
theorem isUniformlySlowlyDecreasingAtTop_iff_eventually {u : ℝ → ℝ} :
    IsUniformlySlowlyDecreasingAtTop u ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℝ in 𝓝[>] 1, ∀ᶠ x : ℝ in atTop,
        ∀ s ∈ Set.Icc x (lam * x), -ε ≤ u s - u x := by
  constructor
  · intro hu ε hε
    have hT := isUniformlySlowlyDecreasingAtTop_iff_tendsto_zero.1 hu
    have hlt : ((-ε : ℝ) : EReal) < 0 := by exact_mod_cast neg_lt_zero.2 hε
    filter_upwards [hT.eventually (eventually_gt_nhds hlt)] with lam hlam
    filter_upwards [eventually_lt_of_lt_liminf hlam] with x hx s hs
    have hs_lt : ((-ε : ℝ) : EReal) < ((u s - u x : ℝ) : EReal) :=
      lt_of_lt_of_le hx (biInf_le _ hs)
    exact le_of_lt (EReal.coe_lt_coe_iff.1 hs_lt)
  · intro hev
    have hT := tendsto_uniformSlowDecreaseLiminf_nhdsGT u
    refine ⟨sSup (uniformSlowDecreaseLiminf u '' Set.Ioi 1), ?_, hT⟩
    by_contra! hneg
    obtain ⟨q, hqL, hq0⟩ := EReal.exists_rat_btwn_of_lt hneg
    have hq_neg : (q : ℝ) < 0 := EReal.coe_lt_coe_iff.1 (by simpa using hq0)
    obtain ⟨lam, hlam_ev, hlam_gt⟩ :=
      ((hev (-(q : ℝ)) (neg_pos.2 hq_neg)).and self_mem_nhdsWithin).exists
    have hge : ((q : ℝ) : EReal) ≤ uniformSlowDecreaseLiminf u lam := by
      rw [uniformSlowDecreaseLiminf_def]
      refine Filter.le_liminf_of_le (h := ?_)
      filter_upwards [hlam_ev] with x hx
      exact le_iInf₂ fun s hs ↦ EReal.coe_le_coe_iff.2 (by linarith [hx s hs])
    exact not_le_of_gt hqL (hge.trans (le_sSup (mem_image_of_mem _ hlam_gt)))

/-- Nonnegative scalar multiples preserve `IsUniformlySlowlyDecreasingAtTop`. -/
theorem IsUniformlySlowlyDecreasingAtTop.const_mul {u : ℝ → ℝ}
    (hu : IsUniformlySlowlyDecreasingAtTop u) {c : ℝ} (hc : 0 ≤ c) :
    IsUniformlySlowlyDecreasingAtTop (fun x ↦ c * u x) := by
  rw [isUniformlySlowlyDecreasingAtTop_iff_eventually] at hu ⊢
  intro ε hε
  rcases hc.eq_or_lt with rfl | hc_pos
  · filter_upwards with lam; filter_upwards with x s _; simp [le_of_lt hε]
  · filter_upwards [hu (ε / c) (div_pos hε hc_pos)] with lam hlam
    filter_upwards [hlam] with x hx s hs
    have h := mul_le_mul_of_nonneg_left (hx s hs) hc
    rw [mul_neg, mul_div_cancel₀ _ hc_pos.ne'] at h; linarith

/-! ### Bounded functions and geometric telescoping squeeze -/

/-- If `u` is eventually bounded at `+∞`, geometric telescoping along `lam ^ k * X` forces
`slowDecreaseLiminf u lam ≤ 0` for every `lam > 1`. -/
theorem slowDecreaseLiminf_le_zero_of_eventually_bdd {u : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |u x| ≤ B) {lam : ℝ} (hlam : 1 < lam) :
    slowDecreaseLiminf u lam ≤ 0 := by
  by_contra! hpos
  obtain ⟨q, hq0, hqL⟩ := EReal.exists_rat_btwn_of_lt hpos
  set δ : ℝ := (q : ℝ)
  have hδ : 0 < δ := EReal.coe_pos.1 (by simpa [δ] using hq0)
  have hlt : (δ : EReal) < slowDecreaseLiminf u lam := by simpa [δ] using hqL
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt)
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hB
  set X : ℝ := max (max X₀ X₁) 1
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_ge₀ : X₀ ≤ X := (le_max_left X₀ X₁).trans (le_max_left _ _)
  have hX_ge₁ : X₁ ≤ X := (le_max_right X₀ X₁).trans (le_max_left _ _)
  have hpow_ge : ∀ k : ℕ, X ≤ lam ^ k * X := fun k ↦
    le_mul_of_one_le_left hX_pos.le (one_le_pow₀ hlam.le)
  have htele : ∀ k : ℕ, (k : ℝ) * δ ≤ u (lam ^ k * X) - u X := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := EReal.coe_lt_coe_iff.1 (hX₀ (lam ^ k * X) (hX_ge₀.trans (hpow_ge k)))
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        show lam ^ (k + 1) * X = lam * (lam ^ k * X) by ring]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |B| / δ)
  have huX : |u X| ≤ |B| := (hX₁ X hX_ge₁).trans (le_abs_self B)
  have hu_pow : |u (lam ^ k * X)| ≤ |B| :=
    (hX₁ (lam ^ k * X) (hX_ge₁.trans (hpow_ge k))).trans (le_abs_self B)
  linarith [htele k, (div_lt_iff₀ hδ).1 hk, le_abs_self (u (lam ^ k * X)), neg_abs_le (u X)]

/-- If `u` is eventually bounded and slowly decreasing at `+∞`, then `slowDecreaseLiminf u`
converges to `0` along `𝓝[>] 1`. -/
theorem IsSlowlyDecreasingAtTop.tendsto_nhds_zero_of_eventually_bdd {u : ℝ → ℝ}
    (hu : IsSlowlyDecreasingAtTop u) (hbdd : ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |u x| ≤ B) :
    Tendsto (slowDecreaseLiminf u) (𝓝[>] 1) (𝓝 0) := by
  rcases hu with ⟨L, hL, hT⟩
  have hle : L ≤ 0 := le_of_tendsto hT <| by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact slowDecreaseLiminf_le_zero_of_eventually_bdd hbdd hlam
  exact le_antisymm hle hL ▸ hT

/-- For eventually bounded functions `u`, `IsSlowlyDecreasingAtTop u` is equivalent to the
epsilon-delta lower oscillation condition (with limit `0`). -/
theorem isSlowlyDecreasingAtTop_iff_eventually_of_bdd {u : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |u x| ≤ B) :
    IsSlowlyDecreasingAtTop u ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℝ in 𝓝[>] 1, ∀ᶠ x : ℝ in atTop, -ε ≤ u (lam * x) - u x := by
  refine ⟨fun hu ↦ hu.eventually_sub_ge, fun hev ↦ ⟨0, le_rfl, tendsto_order.2 ⟨?_, ?_⟩⟩⟩
  · intro a ha
    obtain ⟨q, hqa, hq0⟩ := EReal.exists_rat_btwn_of_lt ha
    have hq_neg : (q : ℝ) < 0 := EReal.coe_lt_coe_iff.1 (by simpa using hq0)
    filter_upwards [hev (-(q : ℝ)) (neg_pos.2 hq_neg)] with lam hlam
    refine lt_of_lt_of_le hqa ?_
    rw [slowDecreaseLiminf_def]
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [hlam] with x hx
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (slowDecreaseLiminf_le_zero_of_eventually_bdd hbdd hlam).trans_lt hb

/-! ### Unconditional implication: uniform slow decrease implies pointwise slow decrease -/

/-- Every uniformly slowly decreasing function `u : ℝ → ℝ` is slowly decreasing at `+∞`: in
particular, `slowDecreaseLiminf u` converges in `EReal` along `𝓝[>] 1` to a limit `L ≥ 0`. -/
theorem IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop {u : ℝ → ℝ}
    (hu : IsUniformlySlowlyDecreasingAtTop u) : IsSlowlyDecreasingAtTop u := by
  let f : ℝ → EReal := slowDecreaseLiminf u
  let A : EReal := Filter.liminf f (𝓝[>] 1)
  let B : EReal := Filter.limsup f (𝓝[>] 1)
  have hT_unif : Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 0) :=
    isUniformlySlowlyDecreasingAtTop_iff_tendsto_zero.1 hu
  have hA_nonneg : 0 ≤ A := by
    have h0 : Filter.liminf (uniformSlowDecreaseLiminf u) (𝓝[>] 1) = 0 := hT_unif.liminf_eq
    rw [← h0]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact uniformSlowDecreaseLiminf_le_slowDecreaseLiminf u (le_of_lt hlam)
  have hBA : B ≤ A := by
    by_cases hA_top : A = ⊤
    · simp [hA_top]
    have hA_bot : A ≠ ⊥ := fun hbot ↦ not_lt_of_ge (hbot ▸ hA_nonneg) EReal.bot_lt_zero
    lift A to ℝ using ⟨hA_top, hA_bot⟩ with a ha_eq
    have hB_le_add : ∀ ε : ℝ, 0 < ε → B ≤ ((a + 2 * ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨μ, hμ_ev, hμ_gt⟩ :=
        ((isUniformlySlowlyDecreasingAtTop_iff_eventually.1 hu ε hε).and self_mem_nhdsWithin).exists
      have hA_lt : Filter.liminf f (𝓝[>] 1) < ((a + ε : ℝ) : EReal) := by
        change A < ((a + ε : ℝ) : EReal)
        exact ha_eq ▸ EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right a hε)
      obtain ⟨lam₂, hlam₂_lt, hlam₂_Ioo⟩ :=
        ((frequently_lt_of_liminf_lt (h := hA_lt)).and_eventually (Ioo_mem_nhdsGT hμ_gt)).exists
      have hfreq_x : ∃ᶠ x : ℝ in atTop, u (lam₂ * x) - u x < a + ε :=
        (frequently_lt_of_liminf_lt (h := hlam₂_lt)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.1 hx
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [Ioo_mem_nhdsGT hlam₂_Ioo.1] with lam₁ hlam₁
      have hlam₁_top : Tendsto (fun x : ℝ ↦ lam₁ * x) atTop atTop :=
        Tendsto.const_mul_atTop (zero_lt_one.trans hlam₁.1) tendsto_id
      have hev_step : ∀ᶠ x : ℝ in atTop, u (lam₁ * x) - u x ≤ u (lam₂ * x) - u x + ε := by
        filter_upwards [eventually_ge_atTop (0 : ℝ), hlam₁_top.eventually hμ_ev] with x hx hstep
        have hlam₂_le : lam₂ ≤ μ * lam₁ :=
          hlam₂_Ioo.2.le.trans (le_mul_of_one_le_right (zero_lt_one.trans hμ_gt).le hlam₁.1.le)
        have hmem_s : lam₂ * x ∈ Set.Icc (lam₁ * x) (μ * (lam₁ * x)) :=
          ⟨mul_le_mul_of_nonneg_right hlam₁.2.le hx,
            by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hlam₂_le hx⟩
        linarith [hstep (lam₂ * x) hmem_s]
      exact Filter.liminf_le_of_frequently_le' <|
        (hfreq_x.and_eventually hev_step).mono fun _ ⟨hx₁, hx₂⟩ ↦
          EReal.coe_le_coe_iff.2 (by linarith)
    by_contra! hlt
    obtain ⟨q, hqa, hqB⟩ := EReal.exists_rat_btwn_of_lt hlt
    have ha_lt_q : a < (q : ℝ) := EReal.coe_lt_coe_iff.1 (by simpa using hqa)
    have hle := hB_le_add (((q : ℝ) - a) / 3) (by linarith)
    have hlt_q : ((a + 2 * (((q : ℝ) - a) / 3) : ℝ) : EReal) < ((q : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    exact not_le_of_gt (lt_trans hlt_q hqB) hle
  exact ⟨A, hA_nonneg, tendsto_of_le_liminf_of_limsup_le le_rfl hBA⟩

/-! ### Monotone and convergent functions -/

/-- Any function `u` monotone on `[0, +∞)` is uniformly slowly decreasing at `+∞`. -/
theorem isUniformlySlowlyDecreasingAtTop_of_monotoneOn {u : ℝ → ℝ}
    (hu : MonotoneOn u (Set.Ici 0)) : IsUniformlySlowlyDecreasingAtTop u := by
  rw [isUniformlySlowlyDecreasingAtTop_iff_eventually]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin] with lam _
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx s hs
  linarith [hu hx (hx.trans hs.1) hs.1]

/-- Any function `u` monotone on `[0, +∞)` is slowly decreasing at `+∞`. -/
theorem isSlowlyDecreasingAtTop_of_monotoneOn {u : ℝ → ℝ} (hu : MonotoneOn u (Set.Ici 0)) :
    IsSlowlyDecreasingAtTop u :=
  (isUniformlySlowlyDecreasingAtTop_of_monotoneOn hu).isSlowlyDecreasingAtTop

/-- Any monotone function `u : ℝ → ℝ` is uniformly slowly decreasing at `+∞`. -/
theorem isUniformlySlowlyDecreasingAtTop_of_monotone {u : ℝ → ℝ} (hu : Monotone u) :
    IsUniformlySlowlyDecreasingAtTop u :=
  isUniformlySlowlyDecreasingAtTop_of_monotoneOn (hu.monotoneOn _)

/-- Any monotone function `u : ℝ → ℝ` is slowly decreasing at `+∞`. -/
theorem isSlowlyDecreasingAtTop_of_monotone {u : ℝ → ℝ} (hu : Monotone u) :
    IsSlowlyDecreasingAtTop u :=
  (isUniformlySlowlyDecreasingAtTop_of_monotone hu).isSlowlyDecreasingAtTop

/-- Any function `u : ℝ → ℝ` converging to a finite real limit at `+∞` is uniformly slowly
decreasing at `+∞`. -/
theorem IsUniformlySlowlyDecreasingAtTop.of_tendsto {u : ℝ → ℝ} {ℓ : ℝ}
    (hu : Tendsto u atTop (𝓝 ℓ)) : IsUniformlySlowlyDecreasingAtTop u := by
  rw [isUniformlySlowlyDecreasingAtTop_iff_eventually]
  intro ε hε
  have hball : ∀ᶠ y : ℝ in atTop, |u y - ℓ| < ε / 2 :=
    Metric.tendsto_nhds.1 hu (ε / 2) (half_pos hε)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hball
  filter_upwards [self_mem_nhdsWithin] with lam _
  filter_upwards [eventually_ge_atTop X] with x hx s hs
  linarith [(abs_lt.1 (hX x hx)).2, (abs_lt.1 (hX s (hx.trans hs.1))).1]

/-- Any function `u : ℝ → ℝ` converging to a finite real limit at `+∞` is slowly decreasing at
`+∞`. -/
theorem IsSlowlyDecreasingAtTop.of_tendsto {u : ℝ → ℝ} {ℓ : ℝ} (hu : Tendsto u atTop (𝓝 ℓ)) :
    IsSlowlyDecreasingAtTop u :=
  (IsUniformlySlowlyDecreasingAtTop.of_tendsto hu).isSlowlyDecreasingAtTop

/-! ### Repaired equivalence and `F(x) / x` criterion -/

/-- Under controlled right-endpoint upper oscillation `u (lam * x) - u s ≤ ε` for
`s ∈ [x, lam * x]`, pointwise slow decrease and Schmidt's uniform slow decrease are equivalent. -/
theorem isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation {u : ℝ → ℝ}
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ᶠ lam : ℝ in 𝓝[>] 1, ∀ᶠ x : ℝ in atTop,
      ∀ s ∈ Set.Icc x (lam * x), u (lam * x) - u s ≤ ε) :
    IsSlowlyDecreasingAtTop u ↔ IsUniformlySlowlyDecreasingAtTop u := by
  refine ⟨fun hu ↦ ?_, IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop⟩
  rw [isUniformlySlowlyDecreasingAtTop_iff_eventually]
  intro ε hε
  filter_upwards [hu.eventually_sub_ge (ε / 2) (half_pos hε),
    hosc (ε / 2) (half_pos hε)] with lam hlam₁ hlam₂
  filter_upwards [hlam₁, hlam₂] with x hx₁ hx₂ s hs
  linarith [hx₂ s hs]

/-- If `F : ℝ → ℝ` is monotone on `[1, +∞)` and linearly bounded above (`F x ≤ C * x` for
`x ≥ 1` with `C > 0`), then `uniformSlowDecreaseLiminf (fun x ↦ F x / x)` tends to `0` along
`𝓝[>] 1`. -/
theorem tendsto_uniformSlowDecreaseLiminf_div_self_of_monotoneOn {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1)) (hbdd : ∃ C > 0, ∀ x ≥ 1, F x ≤ C * x) :
    Tendsto (uniformSlowDecreaseLiminf (fun x ↦ F x / x)) (𝓝[>] 1) (𝓝 0) := by
  rw [← isUniformlySlowlyDecreasingAtTop_iff_tendsto_zero,
    isUniformlySlowlyDecreasingAtTop_iff_eventually]
  obtain ⟨C, hC_pos, hC⟩ := hbdd
  intro ε hε
  have h_lim : Tendsto (fun lam : ℝ ↦ C * (lam - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hcont : Continuous (fun lam : ℝ ↦ C * (lam - 1)) := by fun_prop
    have hcwa : Tendsto (fun lam : ℝ ↦ C * (lam - 1)) (𝓝[>] 1) (𝓝 (C * (1 - 1))) :=
      hcont.continuousWithinAt
    rwa [sub_self, mul_zero] at hcwa
  filter_upwards [self_mem_nhdsWithin,
    h_lim.eventually (eventually_lt_nhds hε)] with lam hlam hClam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx s hs
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hs_ge_one : 1 ≤ s := hx.trans hs.1
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge_one
  have hF_mono : 0 ≤ F s - F x := sub_nonneg.2 (hmono hx hs_ge_one hs.1)
  have hFx_le : F x / x ≤ C := (div_le_iff₀ hx_pos).2 (hC x hx)
  have h_ident : F s / s - F x / x = (F s - F x) / s - ((s - x) / s) * (F x / x) := by
    field_simp; ring
  have h_ratio_nonneg : 0 ≤ (s - x) / s := div_nonneg (sub_nonneg.2 hs.1) hs_pos.le
  have h_ratio_le : (s - x) / s ≤ lam - 1 := by
    have hdiv : (s - x) / s ≤ ((lam - 1) * x) / s :=
      div_le_div_of_nonneg_right (by linarith [hs.2]) hs_pos.le
    calc
      (s - x) / s ≤ (lam - 1) * (x / s) := by simpa [mul_div_assoc] using hdiv
      _ ≤ (lam - 1) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs_pos).2 hs.1)
          (sub_nonneg.2 hlam.le)
      _ = lam - 1 := mul_one _
  have h_prod_le : ((s - x) / s) * (F x / x) ≤ C * (lam - 1) := by
    calc
      ((s - x) / s) * (F x / x) ≤ ((s - x) / s) * C :=
        mul_le_mul_of_nonneg_left hFx_le h_ratio_nonneg
      _ ≤ (lam - 1) * C := mul_le_mul_of_nonneg_right h_ratio_le hC_pos.le
      _ = C * (lam - 1) := mul_comm _ _
  linarith [div_nonneg hF_mono hs_pos.le]

/-- If `F : ℝ → ℝ` is monotone on `[1, +∞)` and satisfies `F x ≤ C * x` for `x ≥ 1` (`C > 0`),
then `fun x ↦ F x / x` is uniformly slowly decreasing at `+∞`. -/
theorem isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1)) (hbdd : ∃ C > 0, ∀ x ≥ 1, F x ≤ C * x) :
    IsUniformlySlowlyDecreasingAtTop (fun x ↦ F x / x) :=
  isUniformlySlowlyDecreasingAtTop_iff_tendsto_zero.2
    (tendsto_uniformSlowDecreaseLiminf_div_self_of_monotoneOn hmono hbdd)

/-- If `F : ℝ → ℝ` is monotone on `[1, +∞)` and satisfies `F x ≤ C * x` for `x ≥ 1` (`C > 0`),
then `fun x ↦ F x / x` is slowly decreasing at `+∞`. -/
theorem isSlowlyDecreasingAtTop_div_self_of_monotoneOn {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1)) (hbdd : ∃ C > 0, ∀ x ≥ 1, F x ≤ C * x) :
    IsSlowlyDecreasingAtTop (fun x ↦ F x / x) :=
  (isUniformlySlowlyDecreasingAtTop_div_self_of_monotoneOn hmono hbdd).isSlowlyDecreasingAtTop

/-- If `F : ℝ → ℝ` is monotone on `[1, +∞)` and satisfies `F x ≤ C * x` for `x ≥ 1` (`C > 0`),
then `slowDecreaseLiminf (fun x ↦ F x / x)` tends to `0` along `𝓝[>] 1`. -/
theorem tendsto_slowDecreaseLiminf_div_self_of_monotoneOn {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1)) (hbdd : ∃ C > 0, ∀ x ≥ 1, F x ≤ C * x) :
    Tendsto (slowDecreaseLiminf (fun x ↦ F x / x)) (𝓝[>] 1) (𝓝 0) := by
  refine (isSlowlyDecreasingAtTop_div_self_of_monotoneOn hmono
    hbdd).tendsto_nhds_zero_of_eventually_bdd ?_
  obtain ⟨C, _, hC⟩ := hbdd
  refine ⟨max C |F 1|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hF1_le : F 1 ≤ F x := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx hx
  have hlower : -max C |F 1| ≤ F x / x := by
    have h2 : -|F 1| / x ≤ F x / x :=
      div_le_div_of_nonneg_right ((neg_abs_le (F 1)).trans hF1_le) hx_pos.le
    have h3 : -|F 1| ≤ -|F 1| / x := by
      rw [neg_div, neg_le_neg_iff]; exact div_le_self (abs_nonneg _) hx
    exact (neg_le_neg (le_max_right C |F 1|)).trans (h3.trans h2)
  exact abs_le.2 ⟨hlower, ((div_le_iff₀ hx_pos).2 (hC x hx)).trans (le_max_left _ _)⟩

/-! ### Counterexample: pointwise slow decrease does not imply uniform slow decrease -/

section Counterexample

private def spikeStep (r : ℝ) : ℝ := max 0 (1 - |r|) + min 1 (max 0 (r - 1))

private lemma continuous_spikeStep : Continuous spikeStep := by unfold spikeStep; fun_prop

private lemma spikeStep_nonneg (r : ℝ) : 0 ≤ spikeStep r :=
  add_nonneg (le_max_left _ _) (le_min zero_le_one (le_max_left _ _))

private lemma spikeStep_le_one (r : ℝ) : spikeStep r ≤ 1 := by
  unfold spikeStep
  rcases le_or_gt r 1 with hr | hr
  · rw [max_eq_left (sub_nonpos.2 hr), min_eq_right zero_le_one, add_zero]
    exact max_le zero_le_one (sub_le_self 1 (abs_nonneg r))
  · rw [max_eq_left (sub_nonpos.2 (hr.le.trans (le_abs_self r))), zero_add]
    exact min_le_left _ _

private lemma spikeStep_of_le_neg_one {r : ℝ} (hr : r ≤ -1) : spikeStep r = 0 := by
  unfold spikeStep
  have habs : 1 ≤ |r| := (by linarith : 1 ≤ -r).trans (neg_le_abs r)
  rw [max_eq_left (sub_nonpos.2 habs), max_eq_left (by linarith : r - 1 ≤ 0),
    min_eq_right zero_le_one, add_zero]

private lemma spikeStep_of_two_le {r : ℝ} (hr : 2 ≤ r) : spikeStep r = 1 := by
  unfold spikeStep
  have habs : 1 ≤ |r| := (by linarith : (1 : ℝ) ≤ r).trans (le_abs_self r)
  rw [max_eq_left (sub_nonpos.2 habs), max_eq_right (by linarith : 0 ≤ r - 1),
    min_eq_left (by linarith : 1 ≤ r - 1), zero_add]

private lemma spikeStep_zero : spikeStep 0 = 1 := by norm_num [spikeStep]
private lemma spikeStep_one : spikeStep 1 = 0 := by norm_num [spikeStep]

private lemma spikeStep_sub_nonneg_of_three_le {r r' : ℝ} (h : 3 ≤ r' - r) :
    0 ≤ spikeStep r' - spikeStep r := by
  rcases le_or_gt r (-1) with hr | hr
  · rw [spikeStep_of_le_neg_one hr, sub_zero]; exact spikeStep_nonneg r'
  · rw [spikeStep_of_two_le (by linarith : 2 ≤ r')]; linarith [spikeStep_le_one r]

private def spikeTerm (n : ℕ) (t : ℝ) : ℝ := spikeStep ((t - (10 * (n : ℝ) + 5)) * ((n : ℝ) + 2))

private lemma spikeTerm_eq_zero_of_le {n : ℕ} {t : ℝ} (ht : t ≤ 10 * (n : ℝ) + 4) :
    spikeTerm n t = 0 :=
  spikeStep_of_le_neg_one (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma spikeTerm_eq_one_of_ge {n : ℕ} {t : ℝ} (ht : 10 * (n : ℝ) + 6 ≤ t) :
    spikeTerm n t = 1 :=
  spikeStep_of_two_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def logSpikeProfile (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊max t 0⌋₊ + 1), spikeTerm n t

private lemma lt_ten_mul_floor_max_add_four (t : ℝ) :
    t < 10 * ((⌊max t 0⌋₊ + 1 : ℕ) : ℝ) + 4 := by
  have hlt : max t 0 < ((⌊max t 0⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  linarith [(le_max_left t 0).trans_lt hlt, Nat.cast_nonneg (α := ℝ) (⌊max t 0⌋₊ + 1)]

private lemma logSpikeProfile_eq_sum_range {t : ℝ} {N : ℕ} (ht : t ≤ 10 * (N : ℝ) + 4) :
    logSpikeProfile t = ∑ n ∈ Finset.range N, spikeTerm n t := by
  unfold logSpikeProfile
  set M := ⌊max t 0⌋₊ + 1
  have htM : t ≤ 10 * (M : ℝ) + 4 := (lt_ten_mul_floor_max_add_four t).le
  have h_sub : ∀ {K : ℕ}, t ≤ 10 * (K : ℝ) + 4 → K ≤ max M N →
      ∑ n ∈ Finset.range K, spikeTerm n t = ∑ n ∈ Finset.range (max M N), spikeTerm n t := by
    intro K htK hK
    refine Finset.sum_subset (Finset.range_mono hK) fun n _ hnK ↦ ?_
    have hn_cast : (K : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_not_lt (Finset.mem_range.not.1 hnK))
    exact spikeTerm_eq_zero_of_le (by linarith)
  exact (h_sub htM (le_max_left M N)).trans (h_sub ht (le_max_right M N)).symm

private lemma continuous_logSpikeProfile : Continuous logSpikeProfile := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set N := ⌊max t₀ 0⌋₊ + 1
  have hcont_sum : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦ ∑ n ∈ s, spikeTerm n t) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n s hns ih =>
      simp_rw [Finset.sum_insert hns]
      exact (continuous_spikeStep.comp (by fun_prop)).add ih
  refine (hcont_sum (Finset.range N)).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_ten_mul_floor_max_add_four t₀)] with t ht
  exact (logSpikeProfile_eq_sum_range (le_of_lt ht)).symm

private lemma logSpikeProfile_nonneg (t : ℝ) : 0 ≤ logSpikeProfile t :=
  Finset.sum_nonneg fun _ _ ↦ spikeStep_nonneg _

private lemma logSpikeProfile_add_sub_nonneg {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, 0 ≤ logSpikeProfile (t + δ) - logSpikeProfile t := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / δ)
  refine ⟨10 * (N₀ : ℝ) + 6, fun t ht ↦ ?_⟩
  set N := ⌊max (t + δ) 0⌋₊ + 1
  have htδ_le : t + δ ≤ 10 * (N : ℝ) + 4 := (lt_ten_mul_floor_max_add_four (t + δ)).le
  rw [logSpikeProfile_eq_sum_range htδ_le,
    logSpikeProfile_eq_sum_range (by linarith : t ≤ 10 * (N : ℝ) + 4), ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rcases le_or_gt n N₀ with hn | hn
  · have hn_cast : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.2 hn
    rw [spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t + δ),
      spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t), sub_self]
  · apply spikeStep_sub_nonneg_of_three_le
    rw [show ((t + δ - (10 * (n : ℝ) + 5)) * ((n : ℝ) + 2)) -
        ((t - (10 * (n : ℝ) + 5)) * ((n : ℝ) + 2)) = ((n : ℝ) + 2) * δ by ring]
    nlinarith [(div_lt_iff₀ hδ).1 hN₀, (Nat.cast_le.2 hn.le : (N₀ : ℝ) ≤ (n : ℝ))]

private lemma logSpikeProfile_sub_ge_neg_one {t t' : ℝ} (hle : t ≤ t') (hgap : t' ≤ t + 2) :
    -1 ≤ logSpikeProfile t' - logSpikeProfile t := by
  classical
  set N := ⌊max t' 0⌋₊ + 1
  have ht'_le : t' ≤ 10 * (N : ℝ) + 4 := (lt_ten_mul_floor_max_add_four t').le
  rw [logSpikeProfile_eq_sum_range ht'_le,
    logSpikeProfile_eq_sum_range (hle.trans ht'_le), ← Finset.sum_sub_distrib]
  by_cases hact : ∃ n₀ ∈ Finset.range N, 10 * (n₀ : ℝ) + 4 < t' ∧ t < 10 * (n₀ : ℝ) + 6
  · rcases hact with ⟨n₀, hn₀_mem, hn₀_lo, hn₀_hi⟩
    have hsum_eq : ∑ n ∈ Finset.range N, (spikeTerm n t' - spikeTerm n t) =
        spikeTerm n₀ t' - spikeTerm n₀ t := by
      refine Finset.sum_eq_single n₀ (fun n _ hne ↦ ?_) (fun h ↦ (h hn₀_mem).elim)
      by_cases hn : 10 * (n : ℝ) + 4 < t' ∧ t < 10 * (n : ℝ) + 6
      · exfalso
        have hn_le : n ≤ n₀ :=
          Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith : (n : ℝ) < n₀ + 1))
        have hn₀_le : n₀ ≤ n :=
          Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith : (n₀ : ℝ) < n + 1))
        exact hne (le_antisymm hn_le hn₀_le)
      · rw [not_and_or, not_lt, not_lt] at hn
        rcases hn with hn_le | hn_ge
        · rw [spikeTerm_eq_zero_of_le hn_le, spikeTerm_eq_zero_of_le (hle.trans hn_le), sub_self]
        · rw [spikeTerm_eq_one_of_ge (hn_ge.trans hle), spikeTerm_eq_one_of_ge hn_ge, sub_self]
    rw [hsum_eq]
    linarith [show 0 ≤ spikeTerm n₀ t' from spikeStep_nonneg _,
      show spikeTerm n₀ t ≤ 1 from spikeStep_le_one _]
  · push Not at hact
    have hsum_zero : ∑ n ∈ Finset.range N, (spikeTerm n t' - spikeTerm n t) = 0 := by
      refine Finset.sum_eq_zero fun n hn_mem ↦ ?_
      rcases lt_or_ge (10 * (n : ℝ) + 4) t' with hlt | hge
      · have hge_t := hact n hn_mem hlt
        rw [spikeTerm_eq_one_of_ge (hge_t.trans hle), spikeTerm_eq_one_of_ge hge_t, sub_self]
      · rw [spikeTerm_eq_zero_of_le hge, spikeTerm_eq_zero_of_le (hle.trans hge), sub_self]
    linarith

private noncomputable def logSpikeCounterexample (x : ℝ) : ℝ :=
  logSpikeProfile (Real.log (max x 1))

private lemma logSpikeCounterexample_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    logSpikeCounterexample x = logSpikeProfile (Real.log x) := by
  simp [logSpikeCounterexample, max_eq_left hx]

private lemma logSpikeCounterexample_exp {t : ℝ} (ht : 0 ≤ t) :
    logSpikeCounterexample (Real.exp t) = logSpikeProfile t := by
  rw [logSpikeCounterexample_of_one_le (Real.one_le_exp ht), Real.log_exp]

private lemma slowDecreaseLiminf_logSpikeCounterexample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 1 (Real.exp 2)) :
    slowDecreaseLiminf logSpikeCounterexample lam = 0 := by
  rcases hlam with ⟨hlam_gt, hlam_lt⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  set δ := Real.log lam
  have hδ_pos : 0 < δ := Real.log_pos hlam_gt
  have hδ_lt : δ < 2 := (Real.log_lt_iff_lt_exp hlam_pos).2 hlam_lt
  apply le_antisymm
  · rw [slowDecreaseLiminf_def]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.2 fun X ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (max X 1))
    set t := 10 * (k : ℝ) + 7
    refine ⟨Real.exp t, ?_, ?_⟩
    · have hmax_pos : 0 < max X 1 := lt_of_lt_of_le zero_lt_one (le_max_right X 1)
      exact (le_max_left X 1).trans ((Real.exp_log hmax_pos).symm.le.trans
        (Real.exp_le_exp.2 (hk.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))))
    · rw [show lam * Real.exp t = Real.exp (t + δ) by
          rw [Real.exp_add t δ, Real.exp_log hlam_pos, mul_comm],
        logSpikeCounterexample_exp (by positivity), logSpikeCounterexample_exp (by positivity)]
      have h1 := logSpikeProfile_eq_sum_range (t := t + δ) (N := k + 1) (by push_cast; linarith)
      have h2 := logSpikeProfile_eq_sum_range (t := t) (N := k + 1) (by push_cast; linarith)
      have h_eq : logSpikeProfile (t + δ) - logSpikeProfile t = 0 := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn_le : (n : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
        rw [spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t + δ),
          spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t), sub_self]
      simp [h_eq]
  · obtain ⟨T₀, hT₀⟩ := logSpikeProfile_add_sub_nonneg hδ_pos
    rw [slowDecreaseLiminf_def]
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (max 1 (Real.exp T₀))] with x hx
    have hx_ge_one : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge_one
    have hlog_ge : T₀ ≤ Real.log x :=
      (Real.le_log_iff_exp_le hx_pos).2 ((le_max_right _ _).trans hx)
    rw [logSpikeCounterexample_of_one_le (one_le_mul_of_one_le_of_one_le hlam_gt.le hx_ge_one),
      logSpikeCounterexample_of_one_le hx_ge_one,
      Real.log_mul hlam_pos.ne' hx_pos.ne', add_comm δ (Real.log x)]
    exact EReal.coe_nonneg.2 (hT₀ (Real.log x) hlog_ge)

private lemma uniformSlowDecreaseLiminf_logSpikeCounterexample {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 1 (Real.exp 2)) :
    uniformSlowDecreaseLiminf logSpikeCounterexample lam = (-1 : EReal) := by
  rcases hlam with ⟨hlam_gt, hlam_lt⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  set δ := Real.log lam
  have hδ_pos : 0 < δ := Real.log_pos hlam_gt
  have hδ_lt : δ < 2 := (Real.log_lt_iff_lt_exp hlam_pos).2 hlam_lt
  apply le_antisymm
  · rw [uniformSlowDecreaseLiminf_def]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.2 fun X ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (Real.log (max X 1)) (1 / δ))
    have hk_log : Real.log (max X 1) < k := (le_max_left _ _).trans_lt hk
    have hk_δ : 1 / δ < k := (le_max_right _ _).trans_lt hk
    set t := 10 * (k : ℝ) + 5
    set d := 1 / ((k : ℝ) + 2)
    have hd_pos : 0 < d := by positivity
    have hd_le_half : d ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hd_le_δ : d ≤ δ := by
      rw [div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2), mul_comm]
      exact ((div_lt_iff₀ hδ_pos).1 (by linarith : 1 / δ < (k : ℝ) + 2)).le
    refine ⟨Real.exp t, ?_, ?_⟩
    · have hmax_pos : 0 < max X 1 := lt_of_lt_of_le zero_lt_one (le_max_right X 1)
      exact (le_max_left X 1).trans ((Real.exp_log hmax_pos).symm.le.trans
        (Real.exp_le_exp.2 (hk_log.le.trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))))
    · have hs_mem : Real.exp (t + d) ∈ Set.Icc (Real.exp t) (lam * Real.exp t) :=
        ⟨Real.exp_le_exp.2 (by linarith), by
          rw [show lam * Real.exp t = Real.exp (t + δ) by
            rw [Real.exp_add t δ, Real.exp_log hlam_pos, mul_comm]]
          exact Real.exp_le_exp.2 (by linarith)⟩
      refine (biInf_le _ hs_mem).trans ?_
      rw [logSpikeCounterexample_exp (by positivity), logSpikeCounterexample_exp (by positivity)]
      have h1 := logSpikeProfile_eq_sum_range (t := t + d) (N := k + 1) (by push_cast; linarith)
      have h2 := logSpikeProfile_eq_sum_range (t := t) (N := k + 1) (by push_cast; linarith)
      have hdiff : logSpikeProfile (t + d) - logSpikeProfile t = -1 := by
        rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have hpre : ∑ n ∈ Finset.range k, spikeTerm n (t + d) =
            ∑ n ∈ Finset.range k, spikeTerm n t :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hn_lt : (n : ℝ) + 1 ≤ k :=
              by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hn)
            rw [spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t + d),
              spikeTerm_eq_one_of_ge (by linarith : 10 * (n : ℝ) + 6 ≤ t)]
        have hk_pos : ((k : ℝ) + 2) ≠ 0 := by positivity
        have hterm_td : spikeTerm k (t + d) = 0 := by
          unfold spikeTerm
          have harg : (t + d - (10 * (k : ℝ) + 5)) * ((k : ℝ) + 2) = 1 := by
            dsimp [t, d]; field_simp; ring
          rw [harg, spikeStep_one]
        have hterm_t : spikeTerm k t = 1 := by
          unfold spikeTerm
          rw [show (t - (10 * (k : ℝ) + 5)) * ((k : ℝ) + 2) = 0 by dsimp [t]; ring, spikeStep_zero]
        linarith
      simp [hdiff]
  · rw [uniformSlowDecreaseLiminf_def]
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    refine le_iInf₂ fun s hs ↦ ?_
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hs_ge_one : 1 ≤ s := hx.trans hs.1
    have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge_one
    rw [logSpikeCounterexample_of_one_le hs_ge_one, logSpikeCounterexample_of_one_le hx]
    have hlog_gap : Real.log s ≤ Real.log x + 2 := by
      have hlog_ub : Real.log s ≤ Real.log (lam * x) := Real.log_le_log hs_pos hs.2
      rw [Real.log_mul hlam_pos.ne' hx_pos.ne', add_comm δ (Real.log x)] at hlog_ub
      linarith
    simpa using EReal.coe_le_coe_iff.2
      (logSpikeProfile_sub_ge_neg_one (Real.log_le_log hx_pos hs.1) hlog_gap)

/-- There exists a continuous, nonnegative, locally integrable function `u : ℝ → ℝ` on `[0, +∞)`
that is slowly decreasing at `+∞` with `slowDecreaseLiminf u → 0` along `𝓝[>] 1`, yet fails
Schmidt's uniform slow-decrease condition because `uniformSlowDecreaseLiminf u → -1` along
`𝓝[>] 1`. -/
theorem exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform :
    ∃ u : ℝ → ℝ,
      Continuous u ∧
      (∀ x, 0 ≤ u x) ∧
      MeasureTheory.LocallyIntegrableOn u (Set.Ici 0) MeasureTheory.volume ∧
      Tendsto (slowDecreaseLiminf u) (𝓝[>] 1) (𝓝 0) ∧
      IsSlowlyDecreasingAtTop u ∧
      Tendsto (uniformSlowDecreaseLiminf u) (𝓝[>] 1) (𝓝 (-1 : EReal)) ∧
      ¬ IsUniformlySlowlyDecreasingAtTop u := by
  have hu_cont : Continuous logSpikeCounterexample :=
    continuous_logSpikeProfile.comp <| Continuous.log (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le zero_lt_one (le_max_right x 1)).ne'
  have hu_nonneg : ∀ x, 0 ≤ logSpikeCounterexample x := fun _ ↦ logSpikeProfile_nonneg _
  have hu_loc : MeasureTheory.LocallyIntegrableOn logSpikeCounterexample (Set.Ici 0)
      MeasureTheory.volume := hu_cont.locallyIntegrable.locallyIntegrableOn _
  have hexp_two_gt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.2 (by norm_num)
  have hsdi_tendsto : Tendsto (slowDecreaseLiminf logSpikeCounterexample) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' <| Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hexp_two_gt) fun _ h ↦
      (slowDecreaseLiminf_logSpikeCounterexample h).symm
  have hunif_tendsto :
      Tendsto (uniformSlowDecreaseLiminf logSpikeCounterexample) (𝓝[>] 1) (𝓝 (-1 : EReal)) :=
    tendsto_const_nhds.congr' <| Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hexp_two_gt) fun _ h ↦
      (uniformSlowDecreaseLiminf_logSpikeCounterexample h).symm
  have hnot_unif : ¬ IsUniformlySlowlyDecreasingAtTop logSpikeCounterexample := fun ⟨_, hL, hT⟩ ↦
    not_lt_of_ge (tendsto_nhds_unique hT hunif_tendsto ▸ hL) (by norm_num : (-1 : EReal) < 0)
  exact ⟨logSpikeCounterexample, hu_cont, hu_nonneg, hu_loc,
    hsdi_tendsto, ⟨0, le_rfl, hsdi_tendsto⟩, hunif_tendsto, hnot_unif⟩

end Counterexample
end Papers.arxiv_2404_13019
