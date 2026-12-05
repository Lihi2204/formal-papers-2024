module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Explicit
   formulas related to Euler's product expansion for cosine function", arXiv:2407.19885 (v1),
   https://arxiv.org/abs/2407.19885. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2407_19885.EulerTangent

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continued Fraction Expansions for `π / 4` and `tanh - tan`

This module formalizes the generalized continued fraction expansions in Section 2 of Taekyun Kim
and Dae San Kim, *Explicit formulas related to Euler's product expansion for cosine function*
(`arXiv:2407.19885v1`), under standard Lean axioms.

## Main declarations

- `altRecipGCF`, `nums_altRecipGCF`, `dens_altRecipGCF`, `convs_altRecipGCF`,
  `tendsto_convs_altRecipGCF`: Euler-type alternating-series reciprocal generalized continued
  fraction `d 0 + K_{j=0}^∞ (d j)^2 / (d (j + 1) - d j)` whose convergents equal the reciprocals
  of the partial sums `∑_{j=0}^N (-1)^j / d j`.
- `piDivFourGCF`, `piDivFourGCF_convs_succ`, `piDivFourGCF_convs_eq_convs'`,
  `eq_24_tendsto_convs`, `eq_24_sub_one_tendsto_convs`, `theorem_2_1_tendsto_convs`,
  `theorem_2_1_tendsto_convs'`: the continued fraction for `π / 4` with both recursive (`convs`)
  and direct (`convs'`) convergents.
- `eq_43_tanh_sub_tan_series`, `eq_44_tanh_sub_tan_series`, `tanh_sub_tan_series_limit_neg`,
  `tanhSubTanDen`, `tanhSubTanGCF`, `tanhSubTanGCF_eq_altRecipGCF`, `eq_45_tendsto_convs`,
  `theorem_2_6_tendsto_convs`: the infinite family of generalized continued fractions for
  `((π / 4) * (tanh (π / (2 (2n + 1))) - tan (π / (2 (2n + 1)))) / (2n + 1))⁻¹` (`n ≥ 1`).

## Source correspondence (`arXiv:2407.19885v1`, `main.tex`)

- Equation `(24)`: `altRecipGCF`, `eq_24_tendsto_convs`, `eq_24_sub_one_tendsto_convs`.
- Theorem 2.1: `piDivFourGCF`, `theorem_2_1_tendsto_convs`, `theorem_2_1_tendsto_convs'`.
- Equations `(43)`–`(45)`: `eq_43_tanh_sub_tan_series`, `eq_44_tanh_sub_tan_series`,
  `eq_45_tendsto_convs`.
- Theorem 2.6: `tanhSubTanGCF`, `theorem_2_6_tendsto_convs`.
-/

public section

namespace Papers.arxiv_2407_19885

open Filter Topology
open scoped Real

/-! ### Alternating-series reciprocal generalized continued fractions -/

/-- The generalized continued fraction
`d 0 + (d 0)^2 / ((d 1 - d 0) + (d 1)^2 / ((d 2 - d 1) + ⋯))` whose `N`-th convergent equals the
reciprocal of the alternating partial sum `∑_{j=0}^N (-1)^j / d j`. -/
noncomputable def altRecipGCF (d : ℕ → ℝ) : GenContFract ℝ :=
  ⟨d 0, Stream'.Seq.ofStream fun j ↦ ⟨(d j) ^ 2, d (j + 1) - d j⟩⟩

/-- Definitional equation for `altRecipGCF`. -/
theorem altRecipGCF_def (d : ℕ → ℝ) :
    altRecipGCF d = ⟨d 0, Stream'.Seq.ofStream fun j ↦ ⟨(d j) ^ 2, d (j + 1) - d j⟩⟩ := by
  rw [altRecipGCF]

/-- Head term of `altRecipGCF d`. -/
@[simp]
theorem altRecipGCF_h (d : ℕ → ℝ) : (altRecipGCF d).h = d 0 := by
  rw [altRecipGCF_def]

/-- Partial numerator-denominator pair of `altRecipGCF d` at index `j`. -/
@[simp]
theorem altRecipGCF_s_get? (d : ℕ → ℝ) (j : ℕ) :
    (altRecipGCF d).s.get? j = some ⟨(d j) ^ 2, d (j + 1) - d j⟩ := by
  rw [altRecipGCF_def]; rfl

/-- Closed form for the `N`-th continuant numerator of `altRecipGCF d`:
`A_N = ∏_{j=0}^N d j`. -/
theorem nums_altRecipGCF (d : ℕ → ℝ) (N : ℕ) :
    (altRecipGCF d).nums N = ∏ j ∈ Finset.range (N + 1), d j := by
  suffices h :
      (altRecipGCF d).nums N = ∏ j ∈ Finset.range (N + 1), d j ∧
        (altRecipGCF d).nums (N + 1) = ∏ j ∈ Finset.range (N + 2), d j from h.1
  induction N with
  | zero =>
    constructor
    · simp [GenContFract.zeroth_num_eq_h]
    · rw [GenContFract.first_num_eq (altRecipGCF_s_get? d 0), altRecipGCF_h]
      simp [Finset.prod_range_succ]
      ring
  | succ N ih =>
    refine ⟨ih.2, ?_⟩
    rw [GenContFract.nums_recurrence (altRecipGCF_s_get? d (N + 1)) ih.1 ih.2]
    rw [Finset.prod_range_succ _ (N + 2), Finset.prod_range_succ _ (N + 1)]
    ring

/-- Closed form for the `N`-th continuant denominator of `altRecipGCF d` when `d` is nowhere zero:
`B_N = (∏_{j=0}^N d j) * ∑_{j=0}^N (-1)^j / d j`. -/
theorem dens_altRecipGCF (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) (N : ℕ) :
    (altRecipGCF d).dens N =
      (∏ j ∈ Finset.range (N + 1), d j) *
        ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j := by
  suffices h :
      (altRecipGCF d).dens N =
        (∏ j ∈ Finset.range (N + 1), d j) *
          ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j ∧
      (altRecipGCF d).dens (N + 1) =
        (∏ j ∈ Finset.range (N + 2), d j) *
          ∑ j ∈ Finset.range (N + 2), (-1 : ℝ) ^ j / d j from h.1
  induction N with
  | zero =>
    constructor
    · simp [GenContFract.zeroth_den_eq_one, hd 0]
    · rw [GenContFract.first_den_eq (altRecipGCF_s_get? d 0)]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have h0 := hd 0
      have h1 := hd 1
      field_simp [h0, h1]
      ring
  | succ N ih =>
    refine ⟨ih.2, ?_⟩
    rw [GenContFract.dens_recurrence (altRecipGCF_s_get? d (N + 1)) ih.1 ih.2]
    set P := ∏ j ∈ Finset.range (N + 1), d j
    set S := ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j
    have hP1 : ∏ j ∈ Finset.range (N + 2), d j = P * d (N + 1) :=
      Finset.prod_range_succ d (N + 1)
    have hP2 : ∏ j ∈ Finset.range (N + 3), d j = P * d (N + 1) * d (N + 2) := by
      rw [Finset.prod_range_succ d (N + 2), hP1]
    have hS1 :
        ∑ j ∈ Finset.range (N + 2), (-1 : ℝ) ^ j / d j = S + (-1 : ℝ) ^ (N + 1) / d (N + 1) :=
      Finset.sum_range_succ _ (N + 1)
    have hS2 :
        ∑ j ∈ Finset.range (N + 3), (-1 : ℝ) ^ j / d j =
          S + (-1 : ℝ) ^ (N + 1) / d (N + 1) + (-1 : ℝ) ^ (N + 2) / d (N + 2) := by
      rw [Finset.sum_range_succ _ (N + 2), hS1]
    have h1 := hd (N + 1)
    have h2 := hd (N + 2)
    rw [hP1, hP2, hS1, hS2]
    have hpow : (-1 : ℝ) ^ (N + 2) = -((-1 : ℝ) ^ (N + 1)) := by rw [pow_succ]; ring
    rw [hpow]
    field_simp [h1, h2]
    ring

/-- The `N`-th convergent of `altRecipGCF d` equals `(∑_{j=0}^N (-1)^j / d j)⁻¹` whenever `d` is
nowhere zero and the `N`-th alternating partial sum is nonzero. -/
theorem convs_altRecipGCF (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) {N : ℕ}
    (hS : ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j ≠ 0) :
    (altRecipGCF d).convs N = (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j)⁻¹ := by
  rw [GenContFract.conv_eq_num_div_den, nums_altRecipGCF, dens_altRecipGCF d hd]
  have hP : ∏ j ∈ Finset.range (N + 1), d j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j
  field_simp [hP, hS]

/-- If `d` is nowhere zero and the alternating partial sums `∑_{j=0}^N (-1)^j / d j` converge to a
nonzero limit `S`, then the convergents of `altRecipGCF d` converge to `S⁻¹`. -/
theorem tendsto_convs_altRecipGCF {d : ℕ → ℝ} (hd : ∀ j, d j ≠ 0) {S : ℝ} (hS : S ≠ 0)
    (hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j) atTop (𝓝 S)) :
    Tendsto (altRecipGCF d).convs atTop (𝓝 S⁻¹) := by
  have hinv :
      Tendsto (fun N ↦ (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j)⁻¹) atTop (𝓝 S⁻¹) :=
    hlim.inv₀ hS
  have hne : ∀ᶠ N in atTop, ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / d j ≠ 0 :=
    hlim.eventually_ne hS
  exact hinv.congr' (hne.mono fun N hN ↦ (convs_altRecipGCF d hd hN).symm)

private lemma nums_and_dens_mk_head_add (g : GenContFract ℝ) (c : ℝ)
    (hnt : ∀ j, ∃ gp, g.s.get? j = some gp) (N : ℕ) :
    (⟨g.h + c, g.s⟩ : GenContFract ℝ).nums N = g.nums N + c * g.dens N ∧
      (⟨g.h + c, g.s⟩ : GenContFract ℝ).dens N = g.dens N := by
  set g' : GenContFract ℝ := ⟨g.h + c, g.s⟩
  suffices h :
      (g'.nums N = g.nums N + c * g.dens N ∧ g'.dens N = g.dens N) ∧
        (g'.nums (N + 1) = g.nums (N + 1) + c * g.dens (N + 1) ∧
          g'.dens (N + 1) = g.dens (N + 1)) from h.1
  induction N with
  | zero =>
    obtain ⟨gp, hgp⟩ := hnt 0
    have hgp' : g'.s.get? 0 = some gp := hgp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [g', GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one]
    · simp [GenContFract.zeroth_den_eq_one]
    · rw [GenContFract.first_num_eq hgp', GenContFract.first_num_eq hgp,
        GenContFract.first_den_eq hgp]
      dsimp only [g']
      ring
    · rw [GenContFract.first_den_eq hgp', GenContFract.first_den_eq hgp]
  | succ N ih =>
    obtain ⟨gp, hgp⟩ := hnt (N + 1)
    have hgp' : g'.s.get? (N + 1) = some gp := hgp
    refine ⟨ih.2, ?_, ?_⟩
    · rw [GenContFract.nums_recurrence hgp' ih.1.1 ih.2.1,
        GenContFract.nums_recurrence hgp rfl rfl,
        GenContFract.dens_recurrence hgp rfl rfl]
      ring
    · rw [GenContFract.dens_recurrence hgp' ih.1.2 ih.2.2,
        GenContFract.dens_recurrence hgp rfl rfl]

private lemma tendsto_convs_mk_head_add {g : GenContFract ℝ} {c L : ℝ}
    (hnt : ∀ j, ∃ gp, g.s.get? j = some gp)
    (hdens : ∀ᶠ N in atTop, g.dens N ≠ 0)
    (hlim : Tendsto g.convs atTop (𝓝 L)) :
    Tendsto (⟨g.h + c, g.s⟩ : GenContFract ℝ).convs atTop (𝓝 (L + c)) := by
  refine (hlim.add_const c).congr' (hdens.mono fun N hN ↦ ?_)
  obtain ⟨hnum, hden⟩ := nums_and_dens_mk_head_add g c hnt N
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, hnum, hden]
  field_simp [hN]

private lemma sum_range_two_mul_alternating (a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a j =
      ∑ k ∈ Finset.range m, (a (2 * k) - a (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven]; norm_num
    rw [heven, hodd]
    ring

private lemma tendsto_alternating_sum_of_hasSum_pairs {a : ℕ → ℝ} {S : ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hsum : HasSum (fun k : ℕ ↦ a (2 * k) - a (2 * k + 1)) S) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * a j) atTop (𝓝 S) := by
  have hdiv2 : Tendsto (fun M : ℕ ↦ M / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun M hM ↦ by omega⟩
  have h2div2 : Tendsto (fun M : ℕ ↦ 2 * (M / 2)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun M hM ↦ by omega⟩
  have hpair :
      Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M / 2), (a (2 * k) - a (2 * k + 1))) atTop (𝓝 S) :=
    hsum.tendsto_sum_nat.comp hdiv2
  have hrem :
      Tendsto
        (fun M : ℕ ↦
          (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a j) -
            ∑ k ∈ Finset.range (M / 2), (a (2 * k) - a (2 * k + 1)))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_) ((tendsto_zero_iff_norm_tendsto_zero.mp ha).comp h2div2)
    rw [← sum_range_two_mul_alternating a (M / 2)]
    rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      rw [hk, sub_self, norm_zero]
      exact norm_nonneg _
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk, Finset.sum_range_succ, add_sub_cancel_left]
      have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [heven, one_mul]
      simp only [Function.comp_apply, hk, le_refl]
  have hM : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a j) atTop (𝓝 S) := by
    simpa [add_sub_cancel] using hpair.add hrem
  exact hM.comp (tendsto_add_atTop_nat 1)

/-! ### Continued fraction for `π / 4` -/

/-- The generalized continued fraction for `π / 4`:
`2 / 3 + 1 / (5 + 5^2 / (2 + 7^2 / (2 + 9^2 / (2 + ⋯))))`. -/
noncomputable def piDivFourGCF : GenContFract ℝ :=
  ⟨2 / 3, Stream'.Seq.ofStream fun j ↦
    match j with
    | 0 => ⟨1, 5⟩
    | k + 1 => ⟨(2 * (k : ℝ) + 5) ^ 2, 2⟩⟩

/-- Definitional equation for `piDivFourGCF`. -/
theorem piDivFourGCF_def :
    piDivFourGCF =
      ⟨2 / 3, Stream'.Seq.ofStream fun j ↦
        match j with
        | 0 => ⟨1, 5⟩
        | k + 1 => ⟨(2 * (k : ℝ) + 5) ^ 2, 2⟩⟩ := by
  rw [piDivFourGCF]
  apply GenContFract.ext rfl
  ext1 j
  cases j <;> rfl

/-- Head term of `piDivFourGCF`. -/
@[simp]
theorem piDivFourGCF_h : piDivFourGCF.h = 2 / 3 := by
  rw [piDivFourGCF_def]

/-- Zeroth partial numerator-denominator pair of `piDivFourGCF`. -/
@[simp]
theorem piDivFourGCF_s_get?_zero : piDivFourGCF.s.get? 0 = some ⟨1, 5⟩ := by
  rw [piDivFourGCF_def]; rfl

/-- Successor partial numerator-denominator pairs of `piDivFourGCF`. -/
@[simp]
theorem piDivFourGCF_s_get?_succ (k : ℕ) :
    piDivFourGCF.s.get? (k + 1) = some ⟨(2 * (k : ℝ) + 5) ^ 2, 2⟩ := by
  rw [piDivFourGCF_def]; rfl

private lemma piDivFourGCF_nums_dens_succ (N : ℕ) :
    piDivFourGCF.nums (N + 1) =
      (2 / 3) * (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).nums N +
        (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).dens N ∧
    piDivFourGCF.dens (N + 1) = (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).nums N := by
  set d : ℕ → ℝ := fun j ↦ 2 * (j : ℝ) + 5
  have hs_d : ∀ j : ℕ, (altRecipGCF d).s.get? j = some ⟨(2 * (j : ℝ) + 5) ^ 2, 2⟩ := by
    intro j
    rw [altRecipGCF_s_get?]
    congr 2
    simp only [d]
    push_cast
    ring
  suffices h :
      (piDivFourGCF.nums (N + 1) =
          (2 / 3) * (altRecipGCF d).nums N + (altRecipGCF d).dens N ∧
        piDivFourGCF.dens (N + 1) = (altRecipGCF d).nums N) ∧
      (piDivFourGCF.nums (N + 2) =
          (2 / 3) * (altRecipGCF d).nums (N + 1) + (altRecipGCF d).dens (N + 1) ∧
        piDivFourGCF.dens (N + 2) = (altRecipGCF d).nums (N + 1)) from h.1
  induction N with
  | zero =>
    have hnum1 : piDivFourGCF.nums 1 = 5 * (2 / 3) + 1 := by
      rw [GenContFract.first_num_eq piDivFourGCF_s_get?_zero, piDivFourGCF_h]
    have hden1 : piDivFourGCF.dens 1 = 5 := by
      rw [GenContFract.first_den_eq piDivFourGCF_s_get?_zero]
    have hnum0_d : (altRecipGCF d).nums 0 = 5 := by
      simp [GenContFract.zeroth_num_eq_h, d]
    have hden0_d : (altRecipGCF d).dens 0 = 1 := GenContFract.zeroth_den_eq_one
    have hnum1_d : (altRecipGCF d).nums 1 = 2 * 5 + 5 ^ 2 := by
      rw [GenContFract.first_num_eq (hs_d 0), altRecipGCF_h]
      simp [d]
    have hden1_d : (altRecipGCF d).dens 1 = 2 := by
      rw [GenContFract.first_den_eq (hs_d 0)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hnum1, hnum0_d, hden0_d]; ring
    · rw [hden1, hnum0_d]
    · rw [GenContFract.nums_recurrence (piDivFourGCF_s_get?_succ 0)
        (GenContFract.zeroth_num_eq_h) hnum1, piDivFourGCF_h, hnum1_d, hden1_d]
      norm_num
    · rw [GenContFract.dens_recurrence (piDivFourGCF_s_get?_succ 0)
        (GenContFract.zeroth_den_eq_one) hden1, hnum1_d]
      norm_num
  | succ N ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · rw [GenContFract.nums_recurrence (piDivFourGCF_s_get?_succ (N + 1)) ih.1.1 ih.2.1,
        GenContFract.nums_recurrence (hs_d (N + 1)) rfl rfl,
        GenContFract.dens_recurrence (hs_d (N + 1)) rfl rfl]
      ring
    · rw [GenContFract.dens_recurrence (piDivFourGCF_s_get?_succ (N + 1)) ih.1.2 ih.2.2,
        GenContFract.nums_recurrence (hs_d (N + 1)) rfl rfl]

/-- Relation between the `(N + 1)`-th continuant numerator of `piDivFourGCF` and the `N`-th
continuants of `altRecipGCF (fun j ↦ 2 * j + 5)`. -/
theorem piDivFourGCF_nums_succ (N : ℕ) :
    piDivFourGCF.nums (N + 1) =
      (2 / 3) * (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).nums N +
        (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).dens N :=
  (piDivFourGCF_nums_dens_succ N).1

/-- Relation between the `(N + 1)`-th continuant denominator of `piDivFourGCF` and the `N`-th
continuant numerator of `altRecipGCF (fun j ↦ 2 * j + 5)`. -/
theorem piDivFourGCF_dens_succ (N : ℕ) :
    piDivFourGCF.dens (N + 1) = (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).nums N :=
  (piDivFourGCF_nums_dens_succ N).2

/-- Exact formula for the `(N + 1)`-th convergent of `piDivFourGCF` as a shifted Leibniz tail
partial sum. -/
theorem piDivFourGCF_convs_succ (N : ℕ) :
    piDivFourGCF.convs (N + 1) =
      2 / 3 + ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 5) := by
  have hd : ∀ j : ℕ, (2 * (j : ℝ) + 5) ≠ 0 := fun j ↦ by positivity
  rw [GenContFract.conv_eq_num_div_den, piDivFourGCF_nums_succ, piDivFourGCF_dens_succ,
    nums_altRecipGCF, dens_altRecipGCF _ hd]
  have hP : ∏ j ∈ Finset.range (N + 1), (2 * (j : ℝ) + 5) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j
  field_simp [hP]

/-- Recursive convergents `convs` and direct convergents `convs'` coincide for `piDivFourGCF`. -/
theorem piDivFourGCF_convs_eq_convs' (N : ℕ) :
    piDivFourGCF.convs N = piDivFourGCF.convs' N := by
  refine GenContFract.convs_eq_convs' fun {gp m} _ hm ↦ ?_
  cases m with
  | zero =>
    rw [piDivFourGCF_s_get?_zero] at hm
    cases hm
    norm_num
  | succ k =>
    rw [piDivFourGCF_s_get?_succ] at hm
    cases hm
    exact ⟨by positivity, by norm_num⟩

/-- Convergence of the alternating Leibniz tail partial sums to `(3 * π - 8) / 12`. -/
theorem tendsto_leibniz_tail_alternating :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 5))
      atTop (𝓝 ((3 * π - 8) / 12)) := by
  have hsumm :
      Summable (fun k : ℕ ↦ 1 / (4 * ((k : ℝ) + 1) + 1) - 1 / (4 * ((k : ℝ) + 1) + 3)) := by
    have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hshift : Summable (fun k : ℕ ↦ ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hshift.mul_left 2)
    · have h1 : (0 : ℝ) < 4 * ((k : ℝ) + 1) + 1 := by positivity
      have h2 : 4 * ((k : ℝ) + 1) + 1 ≤ 4 * ((k : ℝ) + 1) + 3 := by linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    · have h1 : (4 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h2 : (4 * ((k : ℝ) + 1) + 3) ≠ 0 := by positivity
      have hdiff :
          1 / (4 * ((k : ℝ) + 1) + 1) - 1 / (4 * ((k : ℝ) + 1) + 3) =
            2 / ((4 * ((k : ℝ) + 1) + 1) * (4 * ((k : ℝ) + 1) + 3)) := by
        field_simp [h1, h2]
        ring
      rw [hdiff, ← div_eq_mul_inv]
      gcongr
      push_cast
      nlinarith
  have htsum :
      ∑' k : ℕ, (1 / (4 * ((k : ℝ) + 1) + 1) - 1 / (4 * ((k : ℝ) + 1) + 3)) =
        (3 * π - 8) / 12 := by
    rw [tsum_leibniz_tail]
    have h :=
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ 1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have hhasSum :
      HasSum (fun k : ℕ ↦
          (2 * ((2 * k : ℕ) : ℝ) + 5)⁻¹ - (2 * ((2 * k + 1 : ℕ) : ℝ) + 5)⁻¹)
        ((3 * π - 8) / 12) := by
    refine (htsum ▸ hsumm.hasSum).congr_fun fun k ↦ ?_
    simp only [one_div]
    push_cast
    ring_nf
  have ha0 : Tendsto (fun j : ℕ ↦ (2 * (j : ℝ) + 5)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv] using tendsto_alternating_sum_of_hasSum_pairs ha0 hhasSum

/-- Convergence of the alternating reciprocal continued fraction `altRecipGCF (fun j ↦ 2 * j + 5)`
to `12 / (3 * π - 8)`. -/
theorem eq_24_tendsto_convs :
    Tendsto (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).convs atTop (𝓝 (12 / (3 * π - 8))) := by
  have hS : (3 * π - 8) / 12 ≠ 0 := by linarith [Real.pi_gt_three]
  have h :=
    tendsto_convs_altRecipGCF (fun j ↦ by positivity) hS tendsto_leibniz_tail_alternating
  rwa [inv_div] at h

/-- Head-shifted form of the continued fraction for `12 / (3 * π - 8) - 1`:
`4 + 5^2 / (2 + 7^2 / (2 + 9^2 / (2 + ⋯)))`. -/
theorem eq_24_sub_one_tendsto_convs :
    Tendsto (⟨4, (altRecipGCF fun j ↦ 2 * (j : ℝ) + 5).s⟩ : GenContFract ℝ).convs
      atTop (𝓝 (12 / (3 * π - 8) - 1)) := by
  set g := altRecipGCF fun j ↦ 2 * (j : ℝ) + 5
  have hhead : (⟨4, g.s⟩ : GenContFract ℝ) = ⟨g.h + (-1), g.s⟩ := by
    apply GenContFract.ext
    · simp [g]
      norm_num
    · rfl
  have hnt : ∀ j, ∃ gp, g.s.get? j = some gp := fun j ↦ ⟨_, altRecipGCF_s_get? _ j⟩
  have hS : (3 * π - 8) / 12 ≠ 0 := by linarith [Real.pi_gt_three]
  have hdens : ∀ᶠ N in atTop, g.dens N ≠ 0 := by
    refine (tendsto_leibniz_tail_alternating.eventually_ne hS).mono fun N hN ↦ ?_
    rw [dens_altRecipGCF _ (fun j ↦ by positivity)]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity) hN
  rw [hhead, sub_eq_add_neg]
  exact tendsto_convs_mk_head_add hnt hdens eq_24_tendsto_convs

/-- Continued fraction expansion for `π / 4` via recursive convergents (`convs`):
`π / 4 = 2 / 3 + 1 / (5 + 5^2 / (2 + 7^2 / (2 + 9^2 / (2 + ⋯))))`. -/
theorem theorem_2_1_tendsto_convs :
    Tendsto piDivFourGCF.convs atTop (𝓝 (π / 4)) := by
  have hlim :
      Tendsto (fun N : ℕ ↦ 2 / 3 + ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / (2 * (j : ℝ) + 5))
        atTop (𝓝 (π / 4)) := by
    have h := tendsto_leibniz_tail_alternating.const_add (2 / 3 : ℝ)
    rwa [show (2 : ℝ) / 3 + (3 * π - 8) / 12 = π / 4 by ring] at h
  exact (tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun N ↦ (piDivFourGCF_convs_succ N).symm)

/-- Continued fraction expansion for `π / 4` via direct convergents (`convs'`). -/
theorem theorem_2_1_tendsto_convs' :
    Tendsto piDivFourGCF.convs' atTop (𝓝 (π / 4)) :=
  theorem_2_1_tendsto_convs.congr piDivFourGCF_convs_eq_convs'

/-! ### Infinite family of continued fractions for `tanh - tan` -/

private lemma sq_odd_mul_sq_odd_ge_nine {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (9 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hn9 : (9 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  nlinarith

private lemma cos_pi_div_two_mul_odd_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (π / (2 * (2 * (n : ℝ) + 1))) ≠ 0 := by
  have h3 : (3 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpos : 0 < π / (2 * (2 * (n : ℝ) + 1)) := by positivity
  have hlt : π / (2 * (2 * (n : ℝ) + 1)) < π / 2 := by
    have hpi : 0 < π := Real.pi_pos
    have hden : (2 : ℝ) < 2 * (2 * (n : ℝ) + 1) := by linarith
    exact div_lt_div_of_pos_left hpi two_pos hden
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'

/-- Partial fraction series for `tanh - tan` specialized at `x = π / (2 * (2n + 1))` (`n ≥ 1`). -/
theorem eq_43_tanh_sub_tan_series {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦
        1 / ((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + (π / (2 * (n : ℝ) + 1)) ^ 2) -
          1 / ((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 - (π / (2 * (n : ℝ) + 1)) ^ 2))
      ((Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) /
        (4 * π / (2 * (n : ℝ) + 1))) := by
  set x : ℝ := π / (2 * (2 * (n : ℝ) + 1))
  have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hx_ne : x ≠ 0 := by positivity
  have hcos : Real.cos x ≠ 0 := cos_pi_div_two_mul_odd_ne_zero hn
  have h8x : 8 * x = 4 * π / (2 * (n : ℝ) + 1) := by simp only [x]; field_simp [hodd]; ring
  have h4x2 : 4 * x ^ 2 = (π / (2 * (n : ℝ) + 1)) ^ 2 := by simp only [x]; field_simp [hodd]; ring
  have hsub := ((hasSum_tanh_partialFrac x).sub (hasSum_tan_partialFrac hcos)).mul_left (8 * x)⁻¹
  rw [← div_eq_inv_mul, h8x] at hsub
  refine hsub.congr_fun fun k ↦ ?_
  rw [← h8x, ← h4x2]
  have h1 : ((2 * (k : ℝ) + 1) * π) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 := by ring
  rw [h1]
  field_simp [hx_ne]

/-- Rescaled alternating-pair series for `tanh - tan` at `x = π / (2 * (2n + 1))` (`n ≥ 1`):
`(π / (4 (2n + 1))) * (tanh x - tan x) = ∑_{k=0}^∞ (1 / (A_k + 1) - 1 / (A_k - 1))`, where
`A_k = (2k + 1)^2 (2n + 1)^2`. -/
theorem eq_44_tanh_sub_tan_series {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦
        1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) -
          1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1))
      ((π / (4 * (2 * (n : ℝ) + 1))) *
        (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1))))) := by
  have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hmul := (eq_43_tanh_sub_tan_series hn).mul_left ((π / (2 * (n : ℝ) + 1)) ^ 2)
  refine (hmul.congr_fun fun k ↦ ?_).trans_eq ?_
  · have hpos : (2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
    have hneg : (2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
      linarith [sq_odd_mul_sq_odd_ge_nine hn k]
    have hd1 :
        (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + (π / (2 * (n : ℝ) + 1)) ^ 2 =
          ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) * (π / (2 * (n : ℝ) + 1)) ^ 2 := by
      field_simp [hodd]
    have hd2 :
        (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 - (π / (2 * (n : ℝ) + 1)) ^ 2 =
          ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1) * (π / (2 * (n : ℝ) + 1)) ^ 2 := by
      field_simp [hodd]
    have hfac : (π / (2 * (n : ℝ) + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hpi hodd)
    rw [hd1, hd2]
    field_simp [hpos, hneg, hfac]
  · field_simp [hodd, hpi]

/-- The series value `(π / (4 (2n + 1))) * (tanh (π / (2 (2n + 1))) - tan (π / (2 (2n + 1))))`
is strictly negative for all `n ≥ 1`. -/
theorem tanh_sub_tan_series_limit_neg {n : ℕ} (hn : 1 ≤ n) :
    (π / (4 * (2 * (n : ℝ) + 1))) *
      (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) < 0 := by
  have hsum := (eq_44_tanh_sub_tan_series hn).neg
  have hterm_pos : ∀ k : ℕ,
      0 < -(1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) -
            1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1)) := by
    intro k
    have hge9 := sq_odd_mul_sq_odd_ge_nine hn k
    have hlt :
        1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) <
          1 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have hle := hsum.summable.le_tsum (0 : ℕ) fun k _ ↦ (hterm_pos k).le
  rw [hsum.tsum_eq] at hle
  linarith [hterm_pos 0]

/-- Alternating denominator sequence `((2k + 1)^2 (2n + 1)^2 + 1, (2k + 1)^2 (2n + 1)^2 - 1)` for
the `tanh - tan` continued fraction family. -/
noncomputable def tanhSubTanDen (n j : ℕ) : ℝ :=
  if Even j then
    (2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1
  else
    (2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1

/-- Definitional equation for `tanhSubTanDen`. -/
theorem tanhSubTanDen_def (n j : ℕ) :
    tanhSubTanDen n j =
      if Even j then
        (2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1
      else
        (2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1 := by
  rw [tanhSubTanDen]

/-- Evaluation of `tanhSubTanDen n` at even indices `2 * k`. -/
@[simp]
theorem tanhSubTanDen_two_mul (n k : ℕ) :
    tanhSubTanDen n (2 * k) = (2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1 := by
  rw [tanhSubTanDen_def, ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul k)).elim),
    Nat.mul_div_right k two_pos]

/-- Evaluation of `tanhSubTanDen n` at odd indices `2 * k + 1`. -/
@[simp]
theorem tanhSubTanDen_two_mul_add_one (n k : ℕ) :
    tanhSubTanDen n (2 * k + 1) = (2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1 := by
  rw [tanhSubTanDen_def,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim)]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]

/-- Positivity of `tanhSubTanDen n j` for all `n ≥ 1` and all `j : ℕ`. -/
theorem tanhSubTanDen_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 0 < tanhSubTanDen n j := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [tanhSubTanDen_two_mul]; positivity
  · rw [tanhSubTanDen_two_mul_add_one]; linarith [sq_odd_mul_sq_odd_ge_nine hn k]

/-- The generalized continued fraction family for
`((π / 4) * (tanh (π / (2 (2n + 1))) - tan (π / (2 (2n + 1)))) / (2n + 1))⁻¹`:
head `(2n + 1)^2 + 1`, even pairs `⟨((2k + 1)^2 (2n + 1)^2 + 1)^2, -2⟩`, and odd pairs
`⟨((2k + 1)^2 (2n + 1)^2 - 1)^2, 8 (k + 1) (2n + 1)^2 + 2⟩`. -/
noncomputable def tanhSubTanGCF (n : ℕ) : GenContFract ℝ :=
  ⟨(2 * (n : ℝ) + 1) ^ 2 + 1,
    Stream'.Seq.ofStream fun j ↦
      if Even j then
        ⟨((2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) ^ 2, -2⟩
      else
        ⟨((2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1) ^ 2,
          8 * (((j / 2 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2 + 2⟩⟩

/-- Definitional equation for `tanhSubTanGCF`. -/
theorem tanhSubTanGCF_def (n : ℕ) :
    tanhSubTanGCF n =
      ⟨(2 * (n : ℝ) + 1) ^ 2 + 1,
        Stream'.Seq.ofStream fun j ↦
          if Even j then
            ⟨((2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) ^ 2, -2⟩
          else
            ⟨((2 * ((j / 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1) ^ 2,
              8 * (((j / 2 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2 + 2⟩⟩ := by
  rw [tanhSubTanGCF]

/-- Head term of `tanhSubTanGCF n`. -/
@[simp]
theorem tanhSubTanGCF_h (n : ℕ) : (tanhSubTanGCF n).h = (2 * (n : ℝ) + 1) ^ 2 + 1 := by
  rw [tanhSubTanGCF_def]

/-- Even-indexed partial numerator-denominator pairs of `tanhSubTanGCF n`. -/
@[simp]
theorem tanhSubTanGCF_s_get?_two_mul (n k : ℕ) :
    (tanhSubTanGCF n).s.get? (2 * k) =
      some ⟨((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + 1) ^ 2, -2⟩ := by
  rw [tanhSubTanGCF_def]
  change some (if Even (2 * k) then _ else _) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul k)).elim), Nat.mul_div_right k two_pos]

/-- Odd-indexed partial numerator-denominator pairs of `tanhSubTanGCF n`. -/
@[simp]
theorem tanhSubTanGCF_s_get?_two_mul_add_one (n k : ℕ) :
    (tanhSubTanGCF n).s.get? (2 * k + 1) =
      some ⟨((2 * (k : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 - 1) ^ 2,
        8 * ((k : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ 2 + 2⟩ := by
  rw [tanhSubTanGCF_def]
  change some (if Even (2 * k + 1) then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h).elim)]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]

/-- Identification of `tanhSubTanGCF n` with `altRecipGCF (tanhSubTanDen n)`. -/
theorem tanhSubTanGCF_eq_altRecipGCF (n : ℕ) :
    tanhSubTanGCF n = altRecipGCF (tanhSubTanDen n) := by
  apply GenContFract.ext
  · simp only [tanhSubTanGCF_h, altRecipGCF_h]
    have h0 := tanhSubTanDen_two_mul n 0
    simp only [mul_zero, Nat.cast_zero, zero_add, one_pow, one_mul] at h0
    exact h0.symm
  · ext1 j
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [tanhSubTanGCF_s_get?_two_mul, altRecipGCF_s_get?, tanhSubTanDen_two_mul,
        tanhSubTanDen_two_mul_add_one]
      congr 2
      ring
    · rw [tanhSubTanGCF_s_get?_two_mul_add_one, altRecipGCF_s_get?,
        tanhSubTanDen_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        tanhSubTanDen_two_mul]
      congr 2
      push_cast
      ring

private lemma tendsto_tanhSubTanDen_alternating {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j / tanhSubTanDen n j)
      atTop
      (𝓝 ((π / (4 * (2 * (n : ℝ) + 1))) *
        (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))))) := by
  have hhasSum :
      HasSum (fun k : ℕ ↦ (tanhSubTanDen n (2 * k))⁻¹ - (tanhSubTanDen n (2 * k + 1))⁻¹)
        ((π / (4 * (2 * (n : ℝ) + 1))) *
          (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) -
            Real.tan (π / (2 * (2 * (n : ℝ) + 1))))) := by
    refine (eq_44_tanh_sub_tan_series hn).congr_fun fun k ↦ ?_
    simp [tanhSubTanDen_two_mul, tanhSubTanDen_two_mul_add_one, one_div]
  have hden_top : Tendsto (tanhSubTanDen n) atTop atTop := by
    have hdiv2 : Tendsto (fun j : ℕ ↦ ((j / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun j hj ↦ by omega⟩)
    refine tendsto_atTop_mono (fun j ↦ ?_) hdiv2
    have hn9 : (9 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [Nat.mul_div_right k two_pos, tanhSubTanDen_two_mul]
      have hk : (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv, tanhSubTanDen_two_mul_add_one]
      have hk : (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have ha0 : Tendsto (fun j : ℕ ↦ (tanhSubTanDen n j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  simpa [div_eq_mul_inv] using tendsto_alternating_sum_of_hasSum_pairs ha0 hhasSum

/-- Generalized continued fraction expansion for
`((π / 4) * (tanh (π / (2 (2n + 1))) - tan (π / (2 (2n + 1)))) / (2n + 1))⁻¹` (`n ≥ 1`). -/
theorem theorem_2_6_tendsto_convs {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (tanhSubTanGCF n).convs atTop
      (𝓝 (((π / 4) *
        ((Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) /
          (2 * (n : ℝ) + 1)))⁻¹)) := by
  rw [tanhSubTanGCF_eq_altRecipGCF]
  have hS :
      (π / (4 * (2 * (n : ℝ) + 1))) *
        (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) ≠ 0 :=
    (tanh_sub_tan_series_limit_neg hn).ne
  have h := tendsto_convs_altRecipGCF (fun j ↦ (tanhSubTanDen_pos hn j).ne') hS
    (tendsto_tanhSubTanDen_alternating hn)
  have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hlim_eq :
      (π / (4 * (2 * (n : ℝ) + 1))) *
        (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) =
      (π / 4) *
        ((Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) /
          (2 * (n : ℝ) + 1)) := by
    field_simp [hodd]
  rwa [hlim_eq] at h

/-- Head-shifted form of the `tanh - tan` generalized continued fraction family (`n ≥ 1`). -/
theorem eq_45_tendsto_convs {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (⟨(2 * (n : ℝ) + 1) ^ 2, (tanhSubTanGCF n).s⟩ : GenContFract ℝ).convs atTop
      (𝓝 (4 * (2 * (n : ℝ) + 1) /
        (π * (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) -
          Real.tan (π / (2 * (2 * (n : ℝ) + 1))))) - 1)) := by
  set g := tanhSubTanGCF n
  have hhead : (⟨(2 * (n : ℝ) + 1) ^ 2, g.s⟩ : GenContFract ℝ) = ⟨g.h + (-1), g.s⟩ := by
    apply GenContFract.ext
    · simp only [g, tanhSubTanGCF_h]; ring
    · rfl
  have hnt : ∀ j, ∃ gp, g.s.get? j = some gp := by
    intro j
    rw [show g = altRecipGCF (tanhSubTanDen n) from tanhSubTanGCF_eq_altRecipGCF n]
    exact ⟨_, altRecipGCF_s_get? _ j⟩
  have hS :
      (π / (4 * (2 * (n : ℝ) + 1))) *
        (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) ≠ 0 :=
    (tanh_sub_tan_series_limit_neg hn).ne
  have hdens : ∀ᶠ N in atTop, g.dens N ≠ 0 := by
    refine ((tendsto_tanhSubTanDen_alternating hn).eventually_ne hS).mono fun N hN ↦ ?_
    rw [show g = altRecipGCF (tanhSubTanDen n) from tanhSubTanGCF_eq_altRecipGCF n,
      dens_altRecipGCF _ (fun j ↦ (tanhSubTanDen_pos hn j).ne')]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (tanhSubTanDen_pos hn j).ne') hN
  have h := tendsto_convs_mk_head_add (c := -1) hnt hdens (theorem_2_6_tendsto_convs hn)
  have hlim_eq :
      ((π / 4) *
        ((Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1)))) /
          (2 * (n : ℝ) + 1)))⁻¹ + (-1) =
      4 * (2 * (n : ℝ) + 1) /
        (π * (Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) -
          Real.tan (π / (2 * (2 * (n : ℝ) + 1))))) - 1 := by
    have hdiff :
        Real.tanh (π / (2 * (2 * (n : ℝ) + 1))) - Real.tan (π / (2 * (2 * (n : ℝ) + 1))) ≠ 0 := by
      intro h0
      apply hS
      simp [h0]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hdiff, hpi, hodd]
    ring
  rw [hhead, ← hlim_eq]
  exact h

end Papers.arxiv_2407_19885
