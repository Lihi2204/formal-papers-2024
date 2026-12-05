module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Saha, Amit Kumar Pal, Soumon Roy,
   "Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions",
   arXiv:2403.17033, https://arxiv.org/abs/2403.17033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17033.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Papers.arxiv_2403_17033.LogDerivSmall

/-!
# Auxiliary Lemmas, Nevanlinna Second Fundamental Theorem, and Nonvanishing `H` Estimates

This module formalizes under standard Lean axioms the residual derivative zero counting functions,
Nevanlinna's Second Fundamental Theorem for arbitrary non-constant meromorphic functions on `ℂ`
(both with and without the residual derivative ramification term), the local Laurent and divisor
analysis of Lahiri's auxiliary function
`H = (f'' / f' - 2 f' / (f - 1)) - (g'' / g' - 2 g' / (g - 1))`,
Lahiri's counting inequality for `(1, 2)` weighted sharing, and the complete Nevanlinna
characteristic bounds in the non-identically-zero case `H ≢ 0`.

## Main declarations

* `isSmallQuantity_proximity_logDeriv_sub_const`, `isSmallQuantity_proximity_logDeriv`,
  `isSmallQuantity_proximity_deriv_logDeriv`: small-quantity bounds for logarithmic derivatives.
* `residualDerivZeroDivisor`, `residualDerivZeroLogCounting`,
  `reducedResidualDerivZeroLogCounting`: divisor and counting functions of zeros of `deriv f`
  outside `s : Finset ℂ`.
* `unsharedDerivZeroDivisor₀`, `derivZeroLogCounting₀` (`derivZeroLogCounting₀_def`),
  `reducedDerivZeroLogCounting₀` (`reducedDerivZeroLogCounting₀_def`): `N₀(r, 0; f')` and
  `N̄₀(r, 0; f')`.
* `unsharedDerivZeroDivisor₁`, `derivZeroLogCounting₁` (`derivZeroLogCounting₁_def`),
  `reducedDerivZeroLogCounting₁` (`reducedDerivZeroLogCounting₁_def`): `N₁(r, 0; f')` and
  `N̄₁(r, 0; f')`.
* `second_fundamental_theorem_finset_residual`, `second_fundamental_theorem_finset`,
  `second_fundamental_theorem_two`, `second_fundamental_theorem_four`,
  `second_fundamental_theorem_general_four`: Nevanlinna's Second Fundamental Theorem on `ℂ`.
* `lemma_3_1_left`, `lemma_3_1_right`, `lemma_3_1`: simple `1`-point counting bound (`H ≢ 0`).
* `valueDivisor_auxH_top_le`, `lemma_3_2`, `lemma_3_2_eventually`: pole-counting bounds (`H ≢ 0`).
* `lahiri_lemma_4`: Lahiri's counting bound under `(1, 2)` sharing.
* `bound_of_auxH_not_zero_left`, `bound_of_auxH_not_zero_right`, `bound_of_auxH_not_zero`,
  `bound_of_auxH_not_zero_theoB`, `bound_of_auxH_not_zero_theoC`: weight-two bounds (`H ≢ 0`).

## Source correspondence

* `main.tex` (`arXiv:2403.17033v1`):
  - Section 3, Lemma 3.1 (`main.tex:156–162`): `lemma_3_1_left`, `lemma_3_1_right`, `lemma_3_1`.
  - Section 3, Lemma 3.2 (`main.tex:163–196`): `unsharedDerivZeroDivisor₀`,
    `derivZeroLogCounting₀`, `reducedDerivZeroLogCounting₀`, `unsharedDerivZeroDivisor₁`,
    `derivZeroLogCounting₁`, `reducedDerivZeroLogCounting₁`, `valueDivisor_auxH_top_le`,
    `lemma_3_2`, `lemma_3_2_eventually`.
  - Section 4 (`main.tex:200–235, 248–252`): `lahiri_lemma_4`, `second_fundamental_theorem_four`,
    `second_fundamental_theorem_general_four`, `bound_of_auxH_not_zero_left`,
    `bound_of_auxH_not_zero_right`, `bound_of_auxH_not_zero`, `bound_of_auxH_not_zero_theoB`,
    `bound_of_auxH_not_zero_theoC`.
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Small-Quantity Wrappers and Residual Derivative Zero Divisors -/

/-- For every non-constant meromorphic function `f : ℂ → ℂ` and every `a : ℂ`, `m(r, f' / (f - a))`
is a Nevanlinna small error quantity `S(r, f)`. -/
theorem isSmallQuantity_proximity_logDeriv_sub_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (a : ℂ) :
    IsSmallQuantity f (ValueDistribution.proximity (fun z ↦ deriv f z / (f z - a)) ⊤) := by
  rw [isSmallQuantity_iff]
  obtain ⟨E, hE_sub, hE_vol, hbound⟩ :=
    exists_volume_lt_top_proximity_logDeriv_sub_const hf hf_nc a
  refine ⟨E, hE_sub, hE_vol, fun ε hε ↦ (hbound ε hε).mono fun r hr hrE ↦ ?_⟩
  rw [abs_of_nonneg (ValueDistribution.proximity_nonneg r)]; exact hr hrE

/-- For every non-constant meromorphic function `f : ℂ → ℂ`, `m(r, f' / f)` is `S(r, f)`. -/
theorem isSmallQuantity_proximity_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    IsSmallQuantity f (ValueDistribution.proximity (fun z ↦ deriv f z / f z) ⊤) := by
  simpa only [sub_zero] using isSmallQuantity_proximity_logDeriv_sub_const hf hf_nc 0

/-- For every non-constant meromorphic function `f : ℂ → ℂ`, `m(r, f'' / f')` is `S(r, f)`. -/
theorem isSmallQuantity_proximity_deriv_logDeriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    IsSmallQuantity f (ValueDistribution.proximity (fun z ↦ deriv (deriv f) z / deriv f z) ⊤) := by
  rw [isSmallQuantity_iff]
  obtain ⟨E, hE_sub, hE_vol, hbound⟩ := exists_volume_lt_top_proximity_deriv_logDeriv hf hf_nc
  refine ⟨E, hE_sub, hE_vol, fun ε hε ↦ (hbound ε hε).mono fun r hr hrE ↦ ?_⟩
  rw [abs_of_nonneg (ValueDistribution.proximity_nonneg r)]; exact hr hrE

private lemma truncate₁_nonneg {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) :
    0 ≤ D.truncate₁ := fun z ↦ by
  have hz : 0 ≤ D z := hD z
  change 0 ≤ D.truncate₁ z; rw [Function.locallyFinsuppWithin.truncate_apply]; omega

/-- Divisor of zeros of `deriv f` occurring at points `z : ℂ` outside the preimages of `s`. -/
noncomputable def residualDerivZeroDivisor (f : ℂ → ℂ) (s : Finset ℂ) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z :=
    if ∀ c ∈ s, valueDivisor f (c : WithTop ℂ) z = 0 then valueDivisor (deriv f) 0 z else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht_mem, ht_fin⟩ := (valueDivisor (deriv f) 0).supportLocallyFiniteWithinDomain z hz
    refine ⟨t, ht_mem, ht_fin.subset fun w ⟨hwt, hw_supp⟩ ↦ ⟨hwt, ?_⟩⟩
    rw [Function.mem_support] at hw_supp ⊢
    split_ifs at hw_supp with h
    · exact hw_supp
    · exact absurd rfl hw_supp

theorem residualDerivZeroDivisor_def (f : ℂ → ℂ) (s : Finset ℂ) :
    (residualDerivZeroDivisor f s : ℂ → ℤ) = fun z ↦
      if ∀ c ∈ s, valueDivisor f (c : WithTop ℂ) z = 0 then valueDivisor (deriv f) 0 z else 0 := by
  rfl

@[simp, grind =]
theorem residualDerivZeroDivisor_apply (f : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) :
    residualDerivZeroDivisor f s z =
      if ∀ c ∈ s, valueDivisor f (c : WithTop ℂ) z = 0 then valueDivisor (deriv f) 0 z else 0 := by
  rfl

/-- `residualDerivZeroDivisor f s` is nonnegative everywhere on `ℂ`. -/
theorem residualDerivZeroDivisor_nonneg (f : ℂ → ℂ) (s : Finset ℂ) :
    0 ≤ residualDerivZeroDivisor f s := fun z ↦ by
  change 0 ≤ residualDerivZeroDivisor f s z; rw [residualDerivZeroDivisor_apply]
  split_ifs
  · exact valueDivisor_apply_nonneg (deriv f) 0 z
  · exact le_rfl

/-- Unreduced logarithmic counting function of zeros of `deriv f` outside the preimages of `s`. -/
noncomputable def residualDerivZeroLogCounting (f : ℂ → ℂ) (s : Finset ℂ) : ℝ → ℝ :=
  (residualDerivZeroDivisor f s).logCounting

theorem residualDerivZeroLogCounting_def (f : ℂ → ℂ) (s : Finset ℂ) :
    residualDerivZeroLogCounting f s = (residualDerivZeroDivisor f s).logCounting := by rfl

/-- Reduced logarithmic counting function of zeros of `deriv f` outside the preimages of `s`. -/
noncomputable def reducedResidualDerivZeroLogCounting (f : ℂ → ℂ) (s : Finset ℂ) : ℝ → ℝ :=
  (residualDerivZeroDivisor f s).truncate₁.logCounting

theorem reducedResidualDerivZeroLogCounting_def (f : ℂ → ℂ) (s : Finset ℂ) :
    reducedResidualDerivZeroLogCounting f s =
      (residualDerivZeroDivisor f s).truncate₁.logCounting := by rfl

/-- For `1 ≤ r`, `residualDerivZeroLogCounting f s r` is nonnegative. -/
theorem residualDerivZeroLogCounting_nonneg {f : ℂ → ℂ} {s : Finset ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ residualDerivZeroLogCounting f s r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (residualDerivZeroDivisor_nonneg f s) hr

/-- For `1 ≤ r`, `reducedResidualDerivZeroLogCounting f s r` is nonnegative. -/
theorem reducedResidualDerivZeroLogCounting_nonneg {f : ℂ → ℂ} {s : Finset ℂ} {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ reducedResidualDerivZeroLogCounting f s r :=
  Function.locallyFinsuppWithin.logCounting_nonneg
    (truncate₁_nonneg (residualDerivZeroDivisor_nonneg f s)) hr

/-- For `1 ≤ r`, `reducedResidualDerivZeroLogCounting` is bounded by `residualDerivZeroLogCounting`.
-/
theorem reducedResidualDerivZeroLogCounting_le_residualDerivZeroLogCounting
    {f : ℂ → ℂ} {s : Finset ℂ} {r : ℝ} (hr : 1 ≤ r) :
    reducedResidualDerivZeroLogCounting f s r ≤ residualDerivZeroLogCounting f s r :=
  Function.locallyFinsuppWithin.logCounting_le
    ((residualDerivZeroDivisor f s).truncate_le 1 zero_le_one) hr

/-- Divisor of zeros of `deriv f` not coming from zeros of `f (f - 1)`. -/
noncomputable def unsharedDerivZeroDivisor₀ (f : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  residualDerivZeroDivisor f {0, 1}

theorem unsharedDerivZeroDivisor₀_def (f : ℂ → ℂ) :
    unsharedDerivZeroDivisor₀ f = residualDerivZeroDivisor f {0, 1} := by rfl

@[simp, grind =]
theorem unsharedDerivZeroDivisor₀_apply (f : ℂ → ℂ) (z : ℂ) :
    unsharedDerivZeroDivisor₀ f z =
      if valueDivisor f 0 z = 0 ∧ valueDivisor f 1 z = 0 then
        valueDivisor (deriv f) 0 z else 0 := by
  rw [unsharedDerivZeroDivisor₀_def, residualDerivZeroDivisor_apply]; congr 1
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    WithTop.coe_zero, WithTop.coe_one]

/-- `unsharedDerivZeroDivisor₀ f` is nonnegative. -/
theorem unsharedDerivZeroDivisor₀_nonneg (f : ℂ → ℂ) : 0 ≤ unsharedDerivZeroDivisor₀ f :=
  residualDerivZeroDivisor_nonneg f {0, 1}

/-- Unreduced counting function `N₀(r, 0; f')` of zeros of `deriv f` outside `{0, 1}`-points. -/
noncomputable def derivZeroLogCounting₀ (f : ℂ → ℂ) : ℝ → ℝ :=
  (unsharedDerivZeroDivisor₀ f).logCounting

theorem derivZeroLogCounting₀_def (f : ℂ → ℂ) :
    derivZeroLogCounting₀ f = (unsharedDerivZeroDivisor₀ f).logCounting := by rfl

/-- Reduced counting function `N̄₀(r, 0; f')` of zeros of `deriv f` outside `{0, 1}`-points. -/
noncomputable def reducedDerivZeroLogCounting₀ (f : ℂ → ℂ) : ℝ → ℝ :=
  (unsharedDerivZeroDivisor₀ f).truncate₁.logCounting

theorem reducedDerivZeroLogCounting₀_def (f : ℂ → ℂ) :
    reducedDerivZeroLogCounting₀ f = (unsharedDerivZeroDivisor₀ f).truncate₁.logCounting := by rfl

/-- For `1 ≤ r`, `N₀(r, 0; f')` is nonnegative. -/
theorem derivZeroLogCounting₀_nonneg {f : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ derivZeroLogCounting₀ f r := residualDerivZeroLogCounting_nonneg hr

/-- For `1 ≤ r`, `N̄₀(r, 0; f')` is nonnegative. -/
theorem reducedDerivZeroLogCounting₀_nonneg {f : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedDerivZeroLogCounting₀ f r := reducedResidualDerivZeroLogCounting_nonneg hr

/-- For `1 ≤ r`, `N̄₀(r, 0; f') ≤ N₀(r, 0; f')`. -/
theorem reducedDerivZeroLogCounting₀_le_derivZeroLogCounting₀ {f : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r) :
    reducedDerivZeroLogCounting₀ f r ≤ derivZeroLogCounting₀ f r :=
  reducedResidualDerivZeroLogCounting_le_residualDerivZeroLogCounting hr

/-- Divisor of zeros of `deriv f` not coming from zeros of `f (f - 1) (f - a) (f - b)`. -/
noncomputable def unsharedDerivZeroDivisor₁ (f : ℂ → ℂ) (a b : ℂ) :
    Function.locallyFinsupp ℂ ℤ := residualDerivZeroDivisor f {0, 1, a, b}

theorem unsharedDerivZeroDivisor₁_def (f : ℂ → ℂ) (a b : ℂ) :
    unsharedDerivZeroDivisor₁ f a b = residualDerivZeroDivisor f {0, 1, a, b} := by rfl

@[simp, grind =]
theorem unsharedDerivZeroDivisor₁_apply (f : ℂ → ℂ) (a b : ℂ) (z : ℂ) :
    unsharedDerivZeroDivisor₁ f a b z =
      if valueDivisor f 0 z = 0 ∧ valueDivisor f 1 z = 0 ∧
          valueDivisor f (a : WithTop ℂ) z = 0 ∧ valueDivisor f (b : WithTop ℂ) z = 0 then
        valueDivisor (deriv f) 0 z else 0 := by
  rw [unsharedDerivZeroDivisor₁_def, residualDerivZeroDivisor_apply]; congr 1
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    WithTop.coe_zero, WithTop.coe_one]

/-- `unsharedDerivZeroDivisor₁ f a b` is nonnegative. -/
theorem unsharedDerivZeroDivisor₁_nonneg (f : ℂ → ℂ) (a b : ℂ) :
    0 ≤ unsharedDerivZeroDivisor₁ f a b := residualDerivZeroDivisor_nonneg f {0, 1, a, b}

/-- Unreduced counting function `N₁(r, 0; f')` of zeros of `deriv f` outside `{0, 1, a, b}`-points.
-/
noncomputable def derivZeroLogCounting₁ (f : ℂ → ℂ) (a b : ℂ) : ℝ → ℝ :=
  (unsharedDerivZeroDivisor₁ f a b).logCounting

theorem derivZeroLogCounting₁_def (f : ℂ → ℂ) (a b : ℂ) :
    derivZeroLogCounting₁ f a b = (unsharedDerivZeroDivisor₁ f a b).logCounting := by rfl

/-- Reduced counting function `N̄₁(r, 0; f')` of zeros of `deriv f` outside `{0, 1, a, b}`-points.
-/
noncomputable def reducedDerivZeroLogCounting₁ (f : ℂ → ℂ) (a b : ℂ) : ℝ → ℝ :=
  (unsharedDerivZeroDivisor₁ f a b).truncate₁.logCounting

theorem reducedDerivZeroLogCounting₁_def (f : ℂ → ℂ) (a b : ℂ) :
    reducedDerivZeroLogCounting₁ f a b =
      (unsharedDerivZeroDivisor₁ f a b).truncate₁.logCounting := by rfl

/-- For `1 ≤ r`, `N₁(r, 0; f')` is nonnegative. -/
theorem derivZeroLogCounting₁_nonneg {f : ℂ → ℂ} {a b : ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ derivZeroLogCounting₁ f a b r := residualDerivZeroLogCounting_nonneg hr

/-- For `1 ≤ r`, `N̄₁(r, 0; f')` is nonnegative. -/
theorem reducedDerivZeroLogCounting₁_nonneg {f : ℂ → ℂ} {a b : ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedDerivZeroLogCounting₁ f a b r := reducedResidualDerivZeroLogCounting_nonneg hr

/-- For `1 ≤ r`, `N̄₁(r, 0; f') ≤ N₁(r, 0; f')`. -/
theorem reducedDerivZeroLogCounting₁_le_derivZeroLogCounting₁
    {f : ℂ → ℂ} {a b : ℂ} {r : ℝ} (hr : 1 ≤ r) :
    reducedDerivZeroLogCounting₁ f a b r ≤ derivZeroLogCounting₁ f a b r :=
  reducedResidualDerivZeroLogCounting_le_residualDerivZeroLogCounting hr

/-! ### Section 2: Local Divisor Identities and Nevanlinna's Second Fundamental Theorem -/

private lemma meromorphicOrderAt_deriv_nonneg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (h0 : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (deriv f) z := by
  obtain ⟨g, hg_an, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp h0
  rw [meromorphicOrderAt_congr hfg.nhdsNE_deriv]
  exact hg_an.deriv.meromorphicOrderAt_nonneg

/-- For every meromorphic function `f : ℂ → ℂ`, the pole divisor of `deriv f` equals
`valueDivisor f ⊤ + (valueDivisor f ⊤).truncate₁`. -/
theorem valueDivisor_deriv_top {f : ℂ → ℂ} (hf : Meromorphic f) :
    valueDivisor (deriv f) ⊤ = valueDivisor f ⊤ + (valueDivisor f ⊤).truncate₁ := by
  ext z
  have hz : z ∈ (Set.univ : Set ℂ) := Set.mem_univ z
  rw [valueDivisor_top, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, valueDivisor_top]
  change max (-(MeromorphicOn.divisor (deriv f) Set.univ z)) 0 =
    max (-(MeromorphicOn.divisor f Set.univ z)) 0 +
      min (max (-(MeromorphicOn.divisor f Set.univ z)) 0) 1
  rcases le_or_gt 0 (meromorphicOrderAt f z) with h0 | hneg
  · have hd0 : 0 ≤ meromorphicOrderAt (deriv f) z := meromorphicOrderAt_deriv_nonneg (hf z) h0
    have hdf_nn : 0 ≤ MeromorphicOn.divisor (deriv f) Set.univ z := by
      rw [hf.deriv.meromorphicOn.divisor_apply hz]
      cases hm : meromorphicOrderAt (deriv f) z with
      | top => simp
      | coe n => rw [hm] at hd0; simpa using hd0
    have hf_nn : 0 ≤ MeromorphicOn.divisor f Set.univ z := by
      rw [hf.meromorphicOn.divisor_apply hz]
      cases hm : meromorphicOrderAt f z with
      | top => simp
      | coe n => rw [hm] at h0; simpa using h0
    omega
  · lift meromorphicOrderAt f z to ℤ using (fun htop ↦ by simp [htop] at hneg) with n hn
    have hn_lt : n < 0 := WithTop.coe_lt_zero.mp (hn ▸ hneg)
    rw [hf.meromorphicOn.divisor_apply hz, ← hn, hf.deriv.meromorphicOn.divisor_apply hz,
      meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hn_lt.ne) hn.symm]
    simp only [WithTop.untop₀_coe]
    omega

/-- For every meromorphic function `f : ℂ → ℂ`, `N(r, ∞; f') = N(r, ∞; f) + N̄(r, ∞; f)`. -/
theorem logCounting_deriv_top {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    ValueDistribution.logCounting (deriv f) ⊤ r =
      ValueDistribution.logCounting f ⊤ r + ValueDistribution.truncatedLogCounting f ⊤ r := by
  rw [← logCounting_valueDivisor (deriv f) ⊤, valueDivisor_deriv_top hf, map_add, Pi.add_apply,
    logCounting_valueDivisor, logCounting_truncate₁_valueDivisor]

private lemma meromorphicOrderAt_sub_const_of_valueDivisor_pos {f : ℂ → ℂ}
    (hf : Meromorphic f) {c : ℂ} {z : ℂ} (hpos : 0 < valueDivisor f (c : WithTop ℂ) z) :
    meromorphicOrderAt (f · - c) z = (valueDivisor f (c : WithTop ℂ) z : ℤ) := by
  have hm : MeromorphicOn (f · - c) Set.univ := (hf.fun_sub (Meromorphic.const c)).meromorphicOn
  rw [valueDivisor_coe] at hpos ⊢
  change 0 < max (MeromorphicOn.divisor (f · - c) Set.univ z) 0 at hpos
  change meromorphicOrderAt (f · - c) z =
    ((max (MeromorphicOn.divisor (f · - c) Set.univ z) 0 : ℤ) : WithTop ℤ)
  rw [hm.divisor_apply (Set.mem_univ z)] at hpos ⊢
  cases hord : meromorphicOrderAt (f · - c) z with
  | top => simp [hord] at hpos
  | coe n =>
    rw [hord] at hpos
    simp only [WithTop.untop₀_coe] at hpos ⊢
    rw [max_eq_left (by omega)]

private lemma eq_of_valueDivisor_coe_pos {f : ℂ → ℂ} (hf : Meromorphic f) {c d : ℂ} {z : ℂ}
    (hc : 0 < valueDivisor f (c : WithTop ℂ) z) (hd : 0 < valueDivisor f (d : WithTop ℂ) z) :
    c = d := by
  have hord_c : 0 < meromorphicOrderAt (f · - c) z :=
    meromorphicOrderAt_sub_const_of_valueDivisor_pos hf hc ▸ WithTop.coe_pos.mpr hc
  have hord_d : 0 < meromorphicOrderAt (f · - d) z :=
    meromorphicOrderAt_sub_const_of_valueDivisor_pos hf hd ▸ WithTop.coe_pos.mpr hd
  have htc := tendsto_zero_of_meromorphicOrderAt_pos hord_c
  have htd := tendsto_zero_of_meromorphicOrderAt_pos hord_d
  have hdiff : Tendsto (fun _ : ℂ ↦ d - c) (𝓝[≠] z) (𝓝 0) := by simpa using htc.sub htd
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff)).symm

private lemma valueDivisor_deriv_zero_of_valueDivisor_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {c : ℂ} {z : ℂ} (hc : 0 < valueDivisor f (c : WithTop ℂ) z) :
    valueDivisor (deriv f) 0 z = valueDivisor f (c : WithTop ℂ) z - 1 := by
  set m := valueDivisor f (c : WithTop ℂ) z
  have hord_c := meromorphicOrderAt_sub_const_of_valueDivisor_pos hf hc
  have hd_eq : deriv (f · - c) = deriv f := funext fun _ ↦ deriv_sub_const c
  have hord_d : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) := by
    rw [← hd_eq]
    exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hc.ne') hord_c
  rw [valueDivisor_zero]
  change max (MeromorphicOn.divisor (deriv f) Set.univ z) 0 = m - 1
  rw [hf.deriv.meromorphicOn.divisor_apply (Set.mem_univ z), hord_d, WithTop.untop₀_coe]
  omega

/-- Exact ramification identity on divisors: for any meromorphic function `f : ℂ → ℂ` and any
finite target set `s : Finset ℂ`,
`(∑ c ∈ s, valueDivisor f c) + residualDerivZeroDivisor f s =
  (∑ c ∈ s, (valueDivisor f c).truncate₁) + valueDivisor (deriv f) 0`. -/
theorem sum_valueDivisor_add_residualDerivZeroDivisor {f : ℂ → ℂ} (hf : Meromorphic f)
    (s : Finset ℂ) :
    (∑ c ∈ s, valueDivisor f (c : WithTop ℂ)) + residualDerivZeroDivisor f s =
      (∑ c ∈ s, (valueDivisor f (c : WithTop ℂ)).truncate₁) + valueDivisor (deriv f) 0 := by
  ext z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, residualDerivZeroDivisor_apply]
  by_cases hall : ∀ c ∈ s, valueDivisor f (c : WithTop ℂ) z = 0
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot,
      Finset.sum_eq_zero fun c hc ↦ hall c hc,
      Finset.sum_eq_zero fun c hc ↦ by
        rw [Function.locallyFinsuppWithin.truncate_apply, hall c hc]; simp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hall
    have hc₀_pos : 0 < valueDivisor f (c₀ : WithTop ℂ) z :=
      lt_of_le_of_ne (valueDivisor_apply_nonneg f (c₀ : WithTop ℂ) z) (Ne.symm hc₀_ne)
    have hother : ∀ c ∈ s.erase c₀, valueDivisor f (c : WithTop ℂ) z = 0 := fun c hc ↦ by
      by_contra hc_ne
      exact (Finset.mem_erase.mp hc).1 (eq_of_valueDivisor_coe_pos hf
        (lt_of_le_of_ne (valueDivisor_apply_nonneg f (c : WithTop ℂ) z) (Ne.symm hc_ne)) hc₀_pos)
    rw [← Finset.add_sum_erase s _ hc₀_mem, Finset.sum_eq_zero hother,
      ← Finset.add_sum_erase s (fun c ↦ (valueDivisor f (c : WithTop ℂ)).truncate₁ z) hc₀_mem,
      Finset.sum_eq_zero fun c hc ↦ by
        rw [Function.locallyFinsuppWithin.truncate_apply, hother c hc]; simp,
      Function.locallyFinsuppWithin.truncate_apply,
      valueDivisor_deriv_zero_of_valueDivisor_pos hf hc₀_pos]
    omega

/-- Integrated ramification identity: for any meromorphic function `f : ℂ → ℂ`, any finite target
set `s : Finset ℂ`, and any radius `r : ℝ`,
`∑ c ∈ s, N(r, c; f) - N(r, 0; f') = ∑ c ∈ s, N̄(r, c; f) - N_res(r, s; f')`. -/
theorem sum_logCounting_sub_logCounting_deriv_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (s : Finset ℂ) (r : ℝ) :
    (∑ c ∈ s, ValueDistribution.logCounting f (c : WithTop ℂ) r) -
        ValueDistribution.logCounting (deriv f) 0 r =
      (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) -
        residualDerivZeroLogCounting f s r := by
  have hdiv := congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D.logCounting r)
    (sum_valueDivisor_add_residualDerivZeroDivisor hf s)
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply, logCounting_valueDivisor,
    logCounting_truncate₁_valueDivisor, ← residualDerivZeroLogCounting_def] at hdiv
  linarith

/-- **Nevanlinna's Second Fundamental Theorem with residual derivative term**: for any non-constant
meromorphic function `f : ℂ → ℂ` and any finite set `s : Finset ℂ` of complex targets, there exists
a small error quantity `S` (`IsSmallQuantity f S`) such that for all `r : ℝ`,
`((s.card : ℝ) - 1) * T(r, f) ≤ N̄(r, ∞; f) + ∑ c ∈ s, N̄(r, c; f) - N_res(r, s; f') + S(r)`. -/
theorem second_fundamental_theorem_finset_residual {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallQuantity f S ∧
      ∀ r : ℝ, ((s.card : ℝ) - 1) * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) -
          residualDerivZeroLogCounting f s r + S r := by
  have hdf_mero : Meromorphic (deriv f) := hf.deriv
  obtain ⟨C_sep, hsep⟩ := Real.exists_sum_posLog_inv_norm_sub_le s
  let g (c : ℂ) : ℂ → ℂ := fun z ↦ f z - c
  have hg_mero (c : ℂ) : Meromorphic (g c) := hf.fun_sub (Meromorphic.const c)
  let C_inv (c : ℂ) : ℝ := max |Real.log ‖g c 0‖| |Real.log ‖meromorphicTrailingCoeffAt (g c) 0‖|
  let C_1 : ℝ := ∑ c ∈ s, (Real.posLog ‖c‖ + Real.log 2 + C_inv c)
  let C_d : ℝ := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let S₀ (r : ℝ) : ℝ :=
    ValueDistribution.proximity (fun z ↦ deriv f z / f z) ⊤ r +
      ∑ c ∈ s, ValueDistribution.proximity (fun z ↦ deriv f z / (f z - c)) ⊤ r +
      (C_1 + C_sep + C_d + Real.log (s.card : ℝ))
  have hS₀ : IsSmallQuantity f S₀ :=
    ((isSmallQuantity_proximity_logDeriv hf hf_nc).add
      (IsSmallQuantity.sum s fun c _ ↦ isSmallQuantity_proximity_logDeriv_sub_const hf hf_nc c)).add
      (IsSmallQuantity.of_const hf hf_nc (C_1 + C_sep + C_d + Real.log (s.card : ℝ)))
  refine hS₀.exists_forall_of_ge_one fun r hr ↦ ?_
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let F : ℂ → ℂ := ∑ c ∈ s, (g c)⁻¹
  let G : ℂ → ℂ := ∑ c ∈ s, fun z ↦ deriv f z / (f z - c)
  have hF_mero : Meromorphic F := Meromorphic.sum fun c _ ↦ (hg_mero c).inv
  have hG_mero : Meromorphic G := Meromorphic.sum fun c _ ↦ hdf_mero.div (hg_mero c)
  have hlog_gc : ∀ c : ℂ, ValueDistribution.logCounting (g c)⁻¹ ⊤ r =
      ValueDistribution.logCounting f (c : WithTop ℂ) r := fun c ↦ by
    rw [← logCounting_valueDivisor, valueDivisor_inv_top, valueDivisor_zero]; rfl
  have hfmt_sum : (s.card : ℝ) * ValueDistribution.characteristic f ⊤ r ≤
      ∑ c ∈ s, ValueDistribution.proximity (g c)⁻¹ ⊤ r +
        ∑ c ∈ s, ValueDistribution.logCounting f (c : WithTop ℂ) r + C_1 := by
    have hterm : ∀ c ∈ s, ValueDistribution.characteristic f ⊤ r ≤
        (ValueDistribution.proximity (g c)⁻¹ ⊤ r +
          ValueDistribution.logCounting f (c : WithTop ℂ) r) +
          (Real.posLog ‖c‖ + Real.log 2 + C_inv c) := fun c _ ↦ by
      have hsh : ValueDistribution.characteristic f ⊤ r ≤
          ValueDistribution.characteristic (g c) ⊤ r + (Real.posLog ‖c‖ + Real.log 2) := by
        linarith [(abs_le.mp (ValueDistribution.abs_characteristic_sub_characteristic_shift_le
          (a₀ := c) (r := r) hf)).2]
      have hinv : ValueDistribution.characteristic (g c) ⊤ r ≤
          ValueDistribution.characteristic (g c)⁻¹ ⊤ r + C_inv c := by
        linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le
          (hg_mero c) (R := r))).2]
      have hdef : ValueDistribution.characteristic (g c)⁻¹ ⊤ r =
          ValueDistribution.proximity (g c)⁻¹ ⊤ r +
            ValueDistribution.logCounting (g c)⁻¹ ⊤ r := rfl
      rw [hlog_gc c] at hdef
      linarith
    have hsum := Finset.sum_le_sum hterm
    dsimp only [C_1]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum ⊢
    linarith
  have hsep_prox : ∑ c ∈ s, ValueDistribution.proximity (g c)⁻¹ ⊤ r ≤
      ValueDistribution.proximity F ⊤ r + C_sep := by
    have hint_c : ∀ c ∈ s, CircleIntegrable (fun z ↦ Real.posLog ‖(g c)⁻¹ z‖) 0 r :=
      fun c _ ↦ (hg_mero c).inv.meromorphicOn.circleIntegrable_posLog_norm
    have hint_lhs : CircleIntegrable (fun z ↦ ∑ c ∈ s, Real.posLog ‖(g c)⁻¹ z‖) 0 r := by
      rw [show (fun z ↦ ∑ c ∈ s, Real.posLog ‖(g c)⁻¹ z‖) =
        ∑ c ∈ s, fun z ↦ Real.posLog ‖(g c)⁻¹ z‖ by ext z; simp]
      exact CircleIntegrable.sum s hint_c
    have hint_rhs : CircleIntegrable (fun z ↦ Real.posLog ‖F z‖ + C_sep) 0 r :=
      hF_mero.meromorphicOn.circleIntegrable_posLog_norm.add (circleIntegrable_const C_sep 0 r)
    have havg := circleAverage_mono hint_lhs hint_rhs fun z _ ↦ by
      simpa [F, g, Finset.sum_apply, norm_inv] using hsep (f z)
    have hlhs_eq : circleAverage (fun z ↦ ∑ c ∈ s, Real.posLog ‖(g c)⁻¹ z‖) 0 r =
        ∑ c ∈ s, ValueDistribution.proximity (g c)⁻¹ ⊤ r := by
      simp only [ValueDistribution.proximity_top]; exact circleAverage_fun_sum hint_c
    have hrhs_eq : circleAverage (fun z ↦ Real.posLog ‖F z‖ + C_sep) 0 r =
        ValueDistribution.proximity F ⊤ r + C_sep := by
      rw [circleAverage_fun_add hF_mero.meromorphicOn.circleIntegrable_posLog_norm
        (circleIntegrable_const C_sep 0 r), circleAverage_const, ValueDistribution.proximity_top]
    linarith
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * G :=
    (eventually_deriv_ne_zero_codiscrete hf hf_nc).mono fun z hz ↦ by
      simp only [F, G, g, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hz]
  have hF_prox : ValueDistribution.proximity F ⊤ r ≤
      ValueDistribution.proximity (deriv f)⁻¹ ⊤ r + ValueDistribution.proximity G ⊤ r := by
    rw [ValueDistribution.proximity_congr_codiscrete hF_fac hr0]
    exact ValueDistribution.proximity_mul_top_le hdf_mero.inv hG_mero r
  have hG_prox : ValueDistribution.proximity G ⊤ r ≤
      ∑ c ∈ s, ValueDistribution.proximity (fun z ↦ deriv f z / (f z - c)) ⊤ r +
        Real.log (s.card : ℝ) := by
    simpa [G, Finset.sum_apply] using ValueDistribution.proximity_sum_top_le s
      (fun c z ↦ deriv f z / (f z - c)) (fun c _ ↦ hdf_mero.div (hg_mero c)) r
  have hdf_inv : ValueDistribution.proximity (deriv f)⁻¹ ⊤ r +
      ValueDistribution.logCounting (deriv f) 0 r ≤
        ValueDistribution.characteristic f ⊤ r + ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.proximity (fun z ↦ deriv f z / f z) ⊤ r + C_d := by
    have hinv : ValueDistribution.characteristic (deriv f)⁻¹ ⊤ r ≤
        ValueDistribution.characteristic (deriv f) ⊤ r + C_d := by
      linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le
        hdf_mero (R := r))).1]
    have hdef_inv : ValueDistribution.characteristic (deriv f)⁻¹ ⊤ r =
        ValueDistribution.proximity (deriv f)⁻¹ ⊤ r +
          ValueDistribution.logCounting (deriv f) 0 r := by
      rw [← ValueDistribution.logCounting_inv]; rfl
    have hdef_df : ValueDistribution.characteristic (deriv f) ⊤ r =
        ValueDistribution.proximity (deriv f) ⊤ r +
          ValueDistribution.logCounting (deriv f) ⊤ r := rfl
    have hdef_f : ValueDistribution.characteristic f ⊤ r =
        ValueDistribution.proximity f ⊤ r + ValueDistribution.logCounting f ⊤ r := rfl
    have hprox_df : ValueDistribution.proximity (deriv f) ⊤ r ≤
        ValueDistribution.proximity (fun z ↦ deriv f z / f z) ⊤ r +
          ValueDistribution.proximity f ⊤ r := by
      simpa [funext (logDeriv_apply f)] using ValueDistribution.proximity_deriv_top_le hf hr0
    linarith [logCounting_deriv_top hf r]
  have hram := sum_logCounting_sub_logCounting_deriv_zero hf s r
  dsimp only [S₀]; linarith

/-- **Nevanlinna's Second Fundamental Theorem (`Finset ℂ` truncated form)**: for any non-constant
meromorphic function `f : ℂ → ℂ` and `s : Finset ℂ`, `((s.card : ℝ) - 1) * T(r, f) ≤ N̄(r, ∞; f) +
∑ c ∈ s, N̄(r, c; f) + S(r)`. -/
theorem second_fundamental_theorem_finset {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallQuantity f S ∧
      ∀ r : ℝ, ((s.card : ℝ) - 1) * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) + S r := by
  obtain ⟨S₀, hS₀, hbound⟩ := second_fundamental_theorem_finset_residual hf hf_nc s
  refine hS₀.exists_forall_of_ge_one fun r hr ↦ ?_
  linarith [hbound r, residualDerivZeroLogCounting_nonneg (f := f) (s := s) hr]

/-- **Nevanlinna's Second Fundamental Theorem for `{0, 1}` with residual derivative term**. -/
theorem second_fundamental_theorem_two {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ S : ℝ → ℝ, IsSmallQuantity f S ∧
      ∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f 1 r - derivZeroLogCounting₀ f r + S r := by
  obtain ⟨S, hS, hbound⟩ := second_fundamental_theorem_finset_residual hf hf_nc ({0, 1} : Finset ℂ)
  have hcard : (({0, 1} : Finset ℂ).card : ℝ) - 1 = 1 := by norm_num
  refine ⟨S, hS, fun r ↦ ?_⟩
  have hb := hbound r
  have hsum : (∑ c ∈ ({0, 1} : Finset ℂ),
      ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) =
        ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f 1 r := by
    rw [Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one]
  rw [hcard, one_mul, hsum,
    show residualDerivZeroLogCounting f {0, 1} r = derivZeroLogCounting₀ f r from rfl] at hb
  linarith

/-- **Nevanlinna's Second Fundamental Theorem for `{0, 1, a, b}` with residual derivative term**. -/
theorem second_fundamental_theorem_four {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {a b : ℂ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : b ≠ a) :
    ∃ S : ℝ → ℝ, IsSmallQuantity f S ∧
      ∀ r : ℝ, 3 * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting f 1 r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f (a : WithTop ℂ) r +
          ValueDistribution.truncatedLogCounting f (b : WithTop ℂ) r -
          derivZeroLogCounting₁ f a b r + S r := by
  let s : Finset ℂ := {0, 1, a, b}
  obtain ⟨S, hS, hbound⟩ := second_fundamental_theorem_finset_residual hf hf_nc s
  have h0_not : (0 : ℂ) ∉ ({1, a, b} : Finset ℂ) := by simp [ha0.symm, hb0.symm]
  have h1_not : (1 : ℂ) ∉ ({a, b} : Finset ℂ) := by simp [ha1.symm, hb1.symm]
  have ha_not : a ∉ ({b} : Finset ℂ) := by simp [hab.symm]
  have hcard : (s.card : ℝ) - 1 = 3 := by
    dsimp only [s]; rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not,
      Finset.card_insert_of_notMem ha_not, Finset.card_singleton]; norm_num
  refine ⟨S, hS, fun r ↦ ?_⟩; have hb := hbound r
  have hsum : (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) =
      ValueDistribution.truncatedLogCounting f 0 r + ValueDistribution.truncatedLogCounting f 1 r +
        ValueDistribution.truncatedLogCounting f (a : WithTop ℂ) r +
        ValueDistribution.truncatedLogCounting f (b : WithTop ℂ) r := by
    dsimp only [s]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert ha_not,
      Finset.sum_singleton, WithTop.coe_zero, WithTop.coe_one]; ring
  rw [hcard, hsum,
    show residualDerivZeroLogCounting f s r = derivZeroLogCounting₁ f a b r from rfl] at hb
  linarith

/-- **Nevanlinna's Second Fundamental Theorem for four distinct finite targets `0, a, b, w`**. -/
theorem second_fundamental_theorem_general_four {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {a b w : ℂ}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : b ≠ a) (hw0 : w ≠ 0) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ S : ℝ → ℝ, IsSmallQuantity f S ∧
      ∀ r : ℝ, 3 * ValueDistribution.characteristic f ⊤ r ≤
        ValueDistribution.truncatedLogCounting f ⊤ r +
          ValueDistribution.truncatedLogCounting f 0 r +
          ValueDistribution.truncatedLogCounting f (a : WithTop ℂ) r +
          ValueDistribution.truncatedLogCounting f (b : WithTop ℂ) r +
          ValueDistribution.truncatedLogCounting f (w : WithTop ℂ) r + S r := by
  let s : Finset ℂ := {0, a, b, w}
  obtain ⟨S, hS, hbound⟩ := second_fundamental_theorem_finset hf hf_nc s
  have h0_not : (0 : ℂ) ∉ ({a, b, w} : Finset ℂ) := by simp [ha0.symm, hb0.symm, hw0.symm]
  have ha_not : a ∉ ({b, w} : Finset ℂ) := by simp [hab.symm, hwa.symm]
  have hb_not : b ∉ ({w} : Finset ℂ) := by simp [hwb.symm]
  have hcard : (s.card : ℝ) - 1 = 3 := by
    dsimp only [s]; rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem ha_not,
      Finset.card_insert_of_notMem hb_not, Finset.card_singleton]; norm_num
  refine ⟨S, hS, fun r ↦ ?_⟩; have hb := hbound r
  have hsum : (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) =
      ValueDistribution.truncatedLogCounting f 0 r +
        ValueDistribution.truncatedLogCounting f (a : WithTop ℂ) r +
        ValueDistribution.truncatedLogCounting f (b : WithTop ℂ) r +
        ValueDistribution.truncatedLogCounting f (w : WithTop ℂ) r := by
    dsimp only [s]
    rw [Finset.sum_insert h0_not, Finset.sum_insert ha_not, Finset.sum_insert hb_not,
      Finset.sum_singleton, WithTop.coe_zero]; ring
  rw [hcard, hsum] at hb; linarith

/-! ### Section 3: Local Laurent Analysis of `auxH` and Simple `1`-Point Bound -/

private noncomputable def auxTerm (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv f) z / deriv f z - 2 * deriv f z / (f z - 1)

private lemma auxH_eq_sub_auxTerm (f g : ℂ → ℂ) :
    auxH f g = fun z ↦ auxTerm f z - auxTerm g z := funext fun z ↦ by simp [auxH_apply, auxTerm]

private lemma meromorphicAt_auxTerm {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (auxTerm f) z := by unfold auxTerm; fun_prop

private lemma auxTerm_congr_nhdsNE {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝[≠] z] f₂) :
    auxTerm f₁ =ᶠ[𝓝[≠] z] auxTerm f₂ := by
  have hd : deriv f₁ =ᶠ[𝓝[≠] z] deriv f₂ := h.nhdsNE_deriv
  filter_upwards [h, hd, hd.nhdsNE_deriv] with w hw hdw hddw
  simp only [auxTerm, hw, hdw, hddw]

private lemma exists_analyticAt_auxTerm_add_two_div_of_simple_one {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hz : valueDivisor f 1 z = 1) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
      (fun w ↦ auxTerm f w + 2 / (w - z)) =ᶠ[𝓝[≠] z] fun w ↦ (w - z) * R w := by
  have hpos : 0 < valueDivisor f ((1 : ℂ) : WithTop ℂ) z := by simp [hz]
  have hord : meromorphicOrderAt (f · - 1) z = (1 : ℤ) := by
    simpa [hz] using meromorphicOrderAt_sub_const_of_valueDivisor_pos hf hpos
  obtain ⟨F, hFa, hF0, hFeq⟩ :=
    (meromorphicOrderAt_eq_int_iff ((hf z).fun_sub (.const 1 z))).mp hord
  let f₁ : ℂ → ℂ := fun w ↦ 1 + (w - z) * F w
  have hf_eq : f =ᶠ[𝓝[≠] z] f₁ := by
    filter_upwards [hFeq] with w hw
    dsimp only [f₁]
    simp only [zpow_one, smul_eq_mul] at hw
    linear_combination hw
  let d₁ : ℂ → ℂ := fun w ↦ F w + (w - z) * deriv F w
  let d₂ : ℂ → ℂ := fun w ↦ 2 * deriv F w + (w - z) * deriv (deriv F) w
  have hd₁a : AnalyticAt ℂ d₁ z := by unfold d₁; fun_prop
  have hd₁0 : d₁ z ≠ 0 := by simp [d₁, hF0]
  have hdf₁_ev : deriv f₁ =ᶠ[𝓝 z] d₁ := by
    filter_upwards [hFa.eventually_analyticAt] with w hFw
    have hd : HasDerivAt f₁ (0 + (1 * F w + (w - z) * deriv F w)) w :=
      (hasDerivAt_const w (1 : ℂ)).add
        (((hasDerivAt_id w).sub_const z).fun_mul hFw.differentiableAt.hasDerivAt)
    simpa [d₁] using hd.deriv
  have hddf₁_ev : deriv (deriv f₁) =ᶠ[𝓝 z] d₂ := by
    filter_upwards [hdf₁_ev.deriv, hFa.eventually_analyticAt, hFa.deriv.eventually_analyticAt]
      with w heqw hFw hdFw
    rw [heqw]
    have hd : HasDerivAt d₁ (deriv F w + (1 * deriv F w + (w - z) * deriv (deriv F) w)) w :=
      hFw.differentiableAt.hasDerivAt.add
        (((hasDerivAt_id w).sub_const z).fun_mul hdFw.differentiableAt.hasDerivAt)
    simpa [d₂, two_mul, add_assoc] using hd.deriv
  let R : ℂ → ℂ := fun w ↦ (deriv (deriv F) w * F w - 2 * deriv F w ^ 2) / (d₁ w * F w)
  have hden0 : d₁ z * F z ≠ 0 := mul_ne_zero hd₁0 hF0
  have hRa : AnalyticAt ℂ R z := by unfold R; fun_prop (disch := exact hden0)
  refine ⟨R, hRa, ?_⟩
  have hnhds := (hFa.continuousAt.eventually_ne hF0).and (hd₁a.continuousAt.eventually_ne hd₁0)
  filter_upwards [auxTerm_congr_nhdsNE hf_eq, hdf₁_ev.filter_mono nhdsWithin_le_nhds,
    hddf₁_ev.filter_mono nhdsWithin_le_nhds, hnhds.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w haux hd₁w hdd₁w ⟨hFw, hd₁_ne⟩ hw_ne
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw_ne
  have hf₁_sub : f₁ w - 1 = (w - z) * F w := by dsimp [f₁]; ring
  rw [haux]; dsimp only [auxTerm, R]; rw [hd₁w, hdd₁w, hf₁_sub]
  field_simp [hd₁_ne, hFw, hwz]; dsimp only [d₁, d₂]; ring

private lemma one_le_meromorphicOrderAt_auxH_of_simple_one {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) {z : ℂ}
    (hzf : valueDivisor f 1 z = 1) (hzg : valueDivisor g 1 z = 1) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt (auxH f g) z := by
  obtain ⟨Rf, hRfa, hRf_eq⟩ := exists_analyticAt_auxTerm_add_two_div_of_simple_one hf hzf
  obtain ⟨Rg, hRga, hRg_eq⟩ := exists_analyticAt_auxTerm_add_two_div_of_simple_one hg hzg
  have hH_eq : auxH f g =ᶠ[𝓝[≠] z] (fun w ↦ w - z) * (Rf - Rg) := by
    filter_upwards [hRf_eq, hRg_eq] with w hfw hgw
    rw [auxH_eq_sub_auxTerm]; dsimp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination hfw - hgw
  rw [meromorphicOrderAt_congr hH_eq,
    meromorphicOrderAt_mul (by fun_prop) (hRfa.sub hRga).meromorphicAt,
    meromorphicOrderAt_id_sub_const]
  exact le_add_of_nonneg_right (hRfa.sub hRga).meromorphicOrderAt_nonneg

private lemma meromorphicOrderAt_auxH_ne_top {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) (z : ℂ) :
    meromorphicOrderAt (auxH f g) z ≠ ⊤ := fun htop ↦
  hH ((meromorphic_auxH hf hg).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

private lemma simpleDivisor_one_le_valueDivisor_auxH_zero {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hshare : SharesWithWeight f g 1 1) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    simpleDivisor f 1 ≤ valueDivisor (auxH f g) 0 := fun z ↦ by
  change simpleDivisor f 1 z ≤ valueDivisor (auxH f g) 0 z; rw [simpleDivisor_apply]
  split_ifs with hzf
  · have hzg := (valueDivisor_eq_one_iff_of_sharesWithWeight_one hshare z).mp hzf
    have hge1 := one_le_meromorphicOrderAt_auxH_of_simple_one hf hg hzf hzg
    lift meromorphicOrderAt (auxH f g) z to ℤ using meromorphicOrderAt_auxH_ne_top hf hg hH z
      with n hn
    have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ hge1)
    rw [valueDivisor_zero]; change 1 ≤ max (MeromorphicOn.divisor (auxH f g) Set.univ z) 0
    rw [(meromorphic_auxH hf hg).meromorphicOn.divisor_apply (Set.mem_univ z), ← hn,
      WithTop.untop₀_coe]; omega
  · exact valueDivisor_apply_nonneg (auxH f g) 0 z

private lemma proximity_add_top_le {h₁ h₂ : ℂ → ℂ} (hh₁ : Meromorphic h₁) (hh₂ : Meromorphic h₂)
    (r : ℝ) : ValueDistribution.proximity (h₁ + h₂) ⊤ r ≤
      ValueDistribution.proximity h₁ ⊤ r + ValueDistribution.proximity h₂ ⊤ r + Real.log 2 := by
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Meromorphic (![h₁, h₂] i) := by
    simpa using ⟨hh₁, hh₂⟩
  simpa using ValueDistribution.proximity_sum_top_le Finset.univ ![h₁, h₂] hm r

/-- If `f` and `g` are non-constant meromorphic functions sharing `(1, 1)` with `H ≢ 0`, then
`N̄(r, 1; f |= 1) ≤ N(r, ∞; H) + Sf(r) + Sg(r)` for small error quantities `Sf` and `Sg`. -/
theorem lemma_3_1_left {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 1) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, reducedSimpleLogCounting f 1 r ≤
        ValueDistribution.logCounting (auxH f g) ⊤ r + Sf r + Sg r := by
  let H := auxH f g
  have hHm : Meromorphic H := meromorphic_auxH hf hg
  let C_H : ℝ := max |Real.log ‖H 0‖| |Real.log ‖meromorphicTrailingCoeffAt H 0‖|
  let u₀ : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  let u₁ : ℂ → ℂ := fun z ↦ deriv f z / (f z - 1)
  let v₀ : ℂ → ℂ := fun z ↦ deriv (deriv g) z / deriv g z
  let v₁ : ℂ → ℂ := fun z ↦ deriv g z / (g z - 1)
  have hu₀ : Meromorphic u₀ := by unfold u₀; fun_prop
  have hu₁ : Meromorphic u₁ := by unfold u₁; fun_prop
  have hv₀ : Meromorphic v₀ := by unfold v₀; fun_prop
  have hv₁ : Meromorphic v₁ := by unfold v₁; fun_prop
  let Sf₀ (r : ℝ) : ℝ :=
    ValueDistribution.proximity u₀ ⊤ r + 2 * ValueDistribution.proximity u₁ ⊤ r +
      (C_H + 5 * Real.log 2)
  let Sg₀ (r : ℝ) : ℝ :=
    ValueDistribution.proximity v₀ ⊤ r + 2 * ValueDistribution.proximity v₁ ⊤ r
  have hSf₀ : IsSmallQuantity f Sf₀ :=
    ((isSmallQuantity_proximity_deriv_logDeriv hf hf_nc).add
      ((isSmallQuantity_proximity_logDeriv_sub_const hf hf_nc 1).const_mul 2)).add
      (IsSmallQuantity.of_const hf hf_nc (C_H + 5 * Real.log 2))
  have hSg₀ : IsSmallQuantity g Sg₀ :=
    (isSmallQuantity_proximity_deriv_logDeriv hg hg_nc).add
      ((isSmallQuantity_proximity_logDeriv_sub_const hg hg_nc 1).const_mul 2)
  refine IsSmallQuantity.exists_forall_add_of_ge_one hSf₀ hSg₀ fun r hr ↦ ?_
  rw [reducedSimpleLogCounting_eq_simpleLogCounting, simpleLogCounting_apply]
  have hcount_le : (simpleDivisor f 1).logCounting r ≤ ValueDistribution.logCounting H 0 r := by
    rw [← logCounting_valueDivisor H 0]
    exact Function.locallyFinsuppWithin.logCounting_le
      (simpleDivisor_one_le_valueDivisor_auxH_zero hf hg hshare hH) hr
  have hfmt_H : ValueDistribution.logCounting H 0 r ≤
      ValueDistribution.logCounting H ⊤ r + ValueDistribution.proximity H ⊤ r + C_H := by
    have hinv : ValueDistribution.characteristic H⁻¹ ⊤ r ≤
        ValueDistribution.characteristic H ⊤ r + C_H := by
      linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le
        hHm (R := r))).1]
    have hdef_inv : ValueDistribution.characteristic H⁻¹ ⊤ r =
        ValueDistribution.proximity H⁻¹ ⊤ r + ValueDistribution.logCounting H 0 r := by
      rw [← ValueDistribution.logCounting_inv]; rfl
    have hdef_H : ValueDistribution.characteristic H ⊤ r =
        ValueDistribution.proximity H ⊤ r + ValueDistribution.logCounting H ⊤ r := rfl
    have hm_nn : 0 ≤ ValueDistribution.proximity H⁻¹ ⊤ r := ValueDistribution.proximity_nonneg r
    linarith
  have hH_decomp : H = (u₀ + (-u₁ + -u₁)) + (-v₀ + (v₁ + v₁)) := by
    ext z; simp only [H, auxH_apply, Pi.add_apply, Pi.neg_apply, u₀, u₁, v₀, v₁]; ring
  have hp1 := proximity_add_top_le (hu₀.add (hu₁.neg.add hu₁.neg))
    (hv₀.neg.add (hv₁.add hv₁)) r
  have hp2 := proximity_add_top_le hu₀ (hu₁.neg.add hu₁.neg) r
  have hp3 := proximity_add_top_le hu₁.neg hu₁.neg r
  have hp4 := proximity_add_top_le hv₀.neg (hv₁.add hv₁) r
  have hp5 := proximity_add_top_le hv₁ hv₁ r
  have hneg_u₁ : ValueDistribution.proximity (-u₁) ⊤ r = ValueDistribution.proximity u₁ ⊤ r := by
    simp [ValueDistribution.proximity_top]
  have hneg_v₀ : ValueDistribution.proximity (-v₀) ⊤ r = ValueDistribution.proximity v₀ ⊤ r := by
    simp [ValueDistribution.proximity_top]
  rw [← hH_decomp] at hp1; dsimp only [Sf₀, Sg₀]; linarith

/-- Symmetric simple `1`-point bound `N̄(r, 1; g |= 1) ≤ N(r, ∞; H) + Sf(r) + Sg(r)` under `(1, 1)`
sharing and `H ≢ 0`. -/
theorem lemma_3_1_right {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 1) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, reducedSimpleLogCounting g 1 r ≤
        ValueDistribution.logCounting (auxH f g) ⊤ r + Sf r + Sg r := by
  obtain ⟨Sf, Sg, hSf, hSg, hbound⟩ := lemma_3_1_left hf hf_nc hg hg_nc hshare hH
  refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_⟩
  rw [reducedSimpleLogCounting_eq_simpleLogCounting, ← simpleLogCounting_eq_of_sharesWithWeight_one
    hshare, ← reducedSimpleLogCounting_eq_simpleLogCounting]; exact hbound r

/-- Combined simple `1`-point bound for both `f` and `g` under `(1, 1)` weighted sharing and
`H ≢ 0`. -/
theorem lemma_3_1 {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 1) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, reducedSimpleLogCounting f 1 r ≤
        ValueDistribution.logCounting (auxH f g) ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, reducedSimpleLogCounting g 1 r ≤
        ValueDistribution.logCounting (auxH f g) ⊤ r + Sf r + Sg r) := by
  obtain ⟨Sf, Sg, hSf, hSg, hbound⟩ := lemma_3_1_left hf hf_nc hg hg_nc hshare hH
  refine ⟨Sf, Sg, hSf, hSg, hbound, fun r ↦ ?_⟩
  rw [reducedSimpleLogCounting_eq_simpleLogCounting, ← simpleLogCounting_eq_of_sharesWithWeight_one
    hshare, ← reducedSimpleLogCounting_eq_simpleLogCounting]; exact hbound r

/-! ### Section 4: Pole-Order Analysis of `auxH` and Pole-Counting Bound -/

private lemma neg_one_le_meromorphicOrderAt_logDeriv {h : ℂ → ℂ} {z : ℂ} (hh : MeromorphicAt h z) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv h) z := by
  by_cases htop : meromorphicOrderAt h z = ⊤
  · have hzero : logDeriv h =ᶠ[𝓝[≠] z] 0 :=
      (meromorphicOrderAt_eq_top_iff.mp htop).mono fun w hw ↦ by simp [logDeriv_apply, hw]
    rw [meromorphicOrderAt_congr hzero, meromorphicOrderAt_eq_top_iff.mpr (by simp)]
    exact le_top
  · by_cases h0 : meromorphicOrderAt h z = 0
    · exact (WithTop.coe_le_coe.mpr (by omega)).trans (meromorphicOrderAt_logDeriv_nonneg hh h0)
    · rw [meromorphicOrderAt_logDeriv_eq_neg_one h0 htop]
      rfl

private lemma neg_one_le_meromorphicOrderAt_auxTerm {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (auxTerm f) z := by
  have heq : auxTerm f = logDeriv (deriv f) + (-2 : ℂ) • logDeriv (f · - 1) := by
    ext w
    simp only [auxTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, logDeriv_apply, deriv_sub_const]
    ring
  have h1 := neg_one_le_meromorphicOrderAt_logDeriv hf.deriv
  have h2 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt ((-2 : ℂ) • logDeriv (f · - 1)) z := by
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num)]
    exact neg_one_le_meromorphicOrderAt_logDeriv (hf.fun_sub (.const 1 z))
  rw [heq]
  exact (le_min h1 h2).trans (meromorphicOrderAt_add hf.deriv.logDeriv
    ((hf.fun_sub (.const 1 z)).logDeriv.const_smul (-2 : ℂ)))

private lemma neg_one_le_meromorphicOrderAt_auxH {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (auxH f g) z := by
  have heq : auxH f g = auxTerm f + (-auxTerm g) := by
    rw [auxH_eq_sub_auxTerm]; ext w; simp [sub_eq_add_neg]
  have h1 := neg_one_le_meromorphicOrderAt_auxTerm hf
  have h2 : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-auxTerm g) z := by
    rw [← meromorphicOrderAt_neg]; exact neg_one_le_meromorphicOrderAt_auxTerm hg
  rw [heq]
  exact (le_min h1 h2).trans
    (meromorphicOrderAt_add (meromorphicAt_auxTerm hf) (meromorphicAt_auxTerm hg).neg)

private lemma meromorphicOrderAt_auxTerm_nonneg_of_simple_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hz : valueDivisor f ⊤ z = 1) : 0 ≤ meromorphicOrderAt (auxTerm f) z := by
  have hord_f : meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ) := by
    rw [valueDivisor_top] at hz
    change max (-(MeromorphicOn.divisor f Set.univ z)) 0 = 1 at hz
    rw [hf.meromorphicOn.divisor_apply (Set.mem_univ z)] at hz
    cases hm : meromorphicOrderAt f z with
    | top => simp [hm] at hz
    | coe n => rw [hm, WithTop.untop₀_coe] at hz; exact WithTop.coe_inj.mpr (by omega)
  have hord_inv : meromorphicOrderAt f⁻¹ z = (1 : ℤ) := by rw [meromorphicOrderAt_inv, hord_f]; rfl
  obtain ⟨u, hua, hu0, hueq⟩ := (meromorphicOrderAt_eq_int_iff (hf z).inv).mp hord_inv
  let k : ℂ → ℂ := fun w ↦ (w - z) * u w
  have hka : AnalyticAt ℂ k z := by unfold k; fun_prop
  have hkz : k z = 0 := by simp [k]
  have hdk_ev : deriv k =ᶠ[𝓝 z] fun w ↦ u w + (w - z) * deriv u w := by
    filter_upwards [hua.eventually_analyticAt] with w huw
    simpa [k] using (((hasDerivAt_id w).sub_const z).fun_mul huw.differentiableAt.hasDerivAt).deriv
  have hdkz : deriv k z ≠ 0 := by rw [hdk_ev.eq_of_nhds]; simp [hu0]
  have h1kz : 1 - k z ≠ 0 := by simp [hkz]
  have hf_eq : f =ᶠ[𝓝[≠] z] k⁻¹ := by
    filter_upwards [hueq] with w hw
    have hinv_w : (f w)⁻¹ = k w := by simpa [k, zpow_one, smul_eq_mul] using hw
    rw [← inv_inv (f w), hinv_w, Pi.inv_apply]
  have hkw_ne : ∀ᶠ w in 𝓝[≠] z, k w ≠ 0 := by
    filter_upwards [(hua.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with w huw hw_ne
    exact mul_ne_zero (sub_ne_zero.mpr hw_ne) huw
  have hdf_inv : deriv k⁻¹ =ᶠ[𝓝[≠] z] fun w ↦ -deriv k w / k w ^ 2 := by
    filter_upwards [hka.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hkw_ne]
      with w hkw_an hkw
    simpa [neg_div] using (hkw_an.differentiableAt.hasDerivAt.inv hkw).deriv
  have hddf_inv : deriv (deriv k⁻¹) =ᶠ[𝓝[≠] z]
      fun w ↦ (-deriv (deriv k) w * k w ^ 2 - (-deriv k w) * (2 * k w * deriv k w)) /
        (k w ^ 2) ^ 2 := by
    filter_upwards [hdf_inv.nhdsNE_deriv,
      hka.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hka.deriv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hkw_ne]
      with w heqw hkw_an hdkw_an hkw
    rw [heqw]
    have hd_num : HasDerivAt (fun ζ ↦ -deriv k ζ) (-deriv (deriv k) w) w :=
      hdkw_an.differentiableAt.hasDerivAt.neg
    have hd_den : HasDerivAt (fun ζ ↦ k ζ ^ 2) (2 * k w * deriv k w) w := by
      convert hkw_an.differentiableAt.hasDerivAt.fun_mul hkw_an.differentiableAt.hasDerivAt using 1
      · ext ζ; exact sq (k ζ)
      · ring
    exact (hd_num.div hd_den (pow_ne_zero 2 hkw)).deriv
  let Q : ℂ → ℂ := fun w ↦ deriv (deriv k) w / deriv k w + 2 * deriv k w / (1 - k w)
  have hQa : AnalyticAt ℂ Q z := by unfold Q; fun_prop (disch := first | exact hdkz | exact h1kz)
  have haux_eq : auxTerm f =ᶠ[𝓝[≠] z] Q := by
    filter_upwards [auxTerm_congr_nhdsNE hf_eq, hdf_inv, hddf_inv, hkw_ne,
      (hka.deriv.continuousAt.eventually_ne hdkz).filter_mono nhdsWithin_le_nhds,
      ((analyticAt_const.sub hka).continuousAt.eventually_ne h1kz).filter_mono nhdsWithin_le_nhds]
      with w haux hd_w hdd_w hkw hdkw h1kw
    have h1kw' : 1 - k w ≠ 0 := h1kw
    have hk_sub : (k w)⁻¹ - 1 = (1 - k w) / k w := by field_simp [hkw]
    rw [haux]; dsimp only [auxTerm, Q, Pi.inv_apply]; rw [hd_w, hdd_w, hk_sub]
    field_simp [hkw, hdkw, h1kw']; ring
  rw [meromorphicOrderAt_congr haux_eq]; exact hQa.meromorphicOrderAt_nonneg

private lemma meromorphicOrderAt_auxTerm_nonneg_of_regular {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {z : ℂ}
    (hpole : valueDivisor f ⊤ z = 0) (hone : valueDivisor f 1 z = 0)
    (hder : valueDivisor (deriv f) 0 z = 0) : 0 ≤ meromorphicOrderAt (auxTerm f) z := by
  have hord_f_nn : 0 ≤ meromorphicOrderAt f z := by
    rw [valueDivisor_top] at hpole
    change max (-(MeromorphicOn.divisor f Set.univ z)) 0 = 0 at hpole
    rw [hf.meromorphicOn.divisor_apply (Set.mem_univ z)] at hpole
    cases hm : meromorphicOrderAt f z with
    | top => exact le_top
    | coe n => rw [hm, WithTop.untop₀_coe] at hpole; exact WithTop.coe_nonneg.mpr (by omega)
  have hord_f1_nn : 0 ≤ meromorphicOrderAt (f · - 1) z := by
    rw [show (f · - 1) = f + fun _ ↦ (-1 : ℂ) by ext w; simp [sub_eq_add_neg]]
    exact (le_min hord_f_nn analyticAt_const.meromorphicOrderAt_nonneg).trans
      (meromorphicOrderAt_add (hf z) (.const (-1) z))
  have hord_f1_zero : meromorphicOrderAt (f · - 1) z = 0 := by
    lift meromorphicOrderAt (f · - 1) z to ℤ using meromorphicOrderAt_sub_const_ne_top hf hf_nc 1 z
      with n hn
    have hn_nn : 0 ≤ n := WithTop.coe_nonneg.mp (hn ▸ hord_f1_nn)
    rw [← WithTop.coe_one, valueDivisor_coe] at hone
    change max (MeromorphicOn.divisor (f · - 1) Set.univ z) 0 = 0 at hone
    rw [(hf.fun_sub (Meromorphic.const 1)).meromorphicOn.divisor_apply (Set.mem_univ z), ← hn,
      WithTop.untop₀_coe] at hone
    exact WithTop.coe_eq_zero.mpr (by omega)
  have hord_df_nn : 0 ≤ meromorphicOrderAt (deriv f) z :=
    meromorphicOrderAt_deriv_nonneg (hf z) hord_f_nn
  have hord_df_zero : meromorphicOrderAt (deriv f) z = 0 := by
    lift meromorphicOrderAt (deriv f) z to ℤ using meromorphicOrderAt_deriv_ne_top hf hf_nc z
      with n hn
    have hn_nn : 0 ≤ n := WithTop.coe_nonneg.mp (hn ▸ hord_df_nn)
    rw [valueDivisor_zero] at hder
    change max (MeromorphicOn.divisor (deriv f) Set.univ z) 0 = 0 at hder
    rw [hf.deriv.meromorphicOn.divisor_apply (Set.mem_univ z), ← hn, WithTop.untop₀_coe] at hder
    exact WithTop.coe_eq_zero.mpr (by omega)
  have heq : auxTerm f = logDeriv (deriv f) + (-2 : ℂ) • logDeriv (f · - 1) := by
    ext w
    simp only [auxTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, logDeriv_apply, deriv_sub_const]
    ring
  have h1 := meromorphicOrderAt_logDeriv_nonneg (hf z).deriv hord_df_zero
  have h2 : 0 ≤ meromorphicOrderAt ((-2 : ℂ) • logDeriv (f · - 1)) z := by
    rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num)]
    exact meromorphicOrderAt_logDeriv_nonneg ((hf z).fun_sub (.const 1 z)) hord_f1_zero
  rw [heq]
  exact (le_min h1 h2).trans (meromorphicOrderAt_add (hf z).deriv.logDeriv
    (((hf z).fun_sub (.const 1 z)).logDeriv.const_smul (-2 : ℂ)))

private lemma differentiableAt_zpow_sub_const {z w : ℂ} (hwz : w - z ≠ 0) (m : ℤ) :
    DifferentiableAt ℂ (fun u ↦ (u - z) ^ m) w := by
  change DifferentiableAt ℂ ((· ^ m) ∘ (· - z)) w
  exact (differentiableAt_zpow.mpr (Or.inl hwz)).comp w (differentiableAt_id.sub_const z)

private lemma logDeriv_zpow_sub_const {z w : ℂ} (hwz : w - z ≠ 0) (m : ℤ) :
    logDeriv (fun u : ℂ ↦ (u - z) ^ m) w = (m : ℂ) / (w - z) := by
  rw [logDeriv_apply, deriv_comp_sub_const (f := (· ^ m)) z w, deriv_zpow]
  have hpow : (w - z) ^ m = (w - z) ^ (m - 1) * (w - z) := by
    rw [← zpow_add_one₀ hwz, sub_add_cancel]
  have hne : (w - z) ^ (m - 1) ≠ 0 := zpow_ne_zero (m - 1) hwz
  rw [hpow]; field_simp [hwz, hne]

private lemma logDeriv_zpow_smul_eventuallyEq {z : ℂ} (m : ℤ) {G : ℂ → ℂ}
    (hGa : AnalyticAt ℂ G z) (hG0 : G z ≠ 0) :
    logDeriv (fun w ↦ (w - z) ^ m • G w) =ᶠ[𝓝[≠] z]
      fun w ↦ (m : ℂ) / (w - z) + deriv G w / G w := by
  filter_upwards [hGa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hGa.continuousAt.eventually_ne hG0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w hGw_an hGw hw_ne
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw_ne
  have hpow_ne : (fun u : ℂ ↦ (u - z) ^ m) w ≠ 0 := zpow_ne_zero m hwz
  rw [show (fun u ↦ (u - z) ^ m • G u) = (fun u ↦ (u - z) ^ m) * G from rfl,
    logDeriv_mul (f := fun u ↦ (u - z) ^ m) (g := G) w hpow_ne hGw
      (differentiableAt_zpow_sub_const hwz m) hGw_an.differentiableAt,
    logDeriv_zpow_sub_const hwz m, logDeriv_apply]

private lemma exists_analyticAt_auxTerm_add_div_of_one_pos {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hp : 0 < valueDivisor f 1 z) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q z ∧
      (fun w ↦ auxTerm f w + ((valueDivisor f 1 z + 1 : ℤ) : ℂ) / (w - z)) =ᶠ[𝓝[≠] z] Q := by
  set p := valueDivisor f 1 z
  have hp_pos : 0 < valueDivisor f ((1 : ℂ) : WithTop ℂ) z := by simpa using hp
  have hord := meromorphicOrderAt_sub_const_of_valueDivisor_pos hf hp_pos
  obtain ⟨F, hFa, hF0, (hFeq : (f · - 1) =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ p • F w)⟩ :=
    (meromorphicOrderAt_eq_int_iff ((hf z).fun_sub (.const 1 z))).mp hord
  let G : ℂ → ℂ := fun w ↦ (p : ℂ) * F w + (w - z) * deriv F w
  have hp_c : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
  have hGa : AnalyticAt ℂ G z := by unfold G; fun_prop
  have hG0 : G z ≠ 0 := by simp [G, hp_c, hF0]
  have hdf_eq : deriv f =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ (p - 1) • G w := by
    rw [← show deriv (f · - 1) = deriv f from funext fun _ ↦ deriv_sub_const 1]
    filter_upwards [hFa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin, hFeq.nhdsNE_deriv] with w hFw hmem hw
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr hmem
    have hpow : (w - z) ^ p = (w - z) ^ (p - 1) * (w - z) := by
      rw [← zpow_add_one₀ hwz, sub_add_cancel]
    rw [hw, deriv_fun_smul (differentiableAt_zpow_sub_const hwz p) hFw.differentiableAt,
      deriv_comp_sub_const (f := (· ^ p)) z w, deriv_zpow]
    simp only [G, smul_eq_mul, hpow]; ring
  let Q : ℂ → ℂ := fun w ↦ deriv G w / G w - 2 * (deriv F w / F w)
  have hQa : AnalyticAt ℂ Q z := by unfold Q; fun_prop (disch := first | exact hG0 | exact hF0)
  refine ⟨Q, hQa, ?_⟩
  have hld_f1 := (logDeriv_congr_nhdsNE hFeq).trans (logDeriv_zpow_smul_eventuallyEq p hFa hF0)
  have hld_df :=
    (logDeriv_congr_nhdsNE hdf_eq).trans (logDeriv_zpow_smul_eventuallyEq (p - 1) hGa hG0)
  filter_upwards [hld_df, hld_f1, eventually_mem_nhdsWithin] with w h1 h2 hw_ne
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw_ne
  have haux_w : auxTerm f w = logDeriv (deriv f) w - 2 * logDeriv (f · - 1) w := by
    simp only [auxTerm, logDeriv_apply, deriv_sub_const]; ring
  rw [haux_w, h1, h2]; dsimp only [Q]; push_cast; field_simp [hwz]; ring

private lemma meromorphicOrderAt_auxH_nonneg_of_eq_one_mult {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g) {z : ℂ}
    (hp : 0 < valueDivisor f 1 z) (heq : valueDivisor f 1 z = valueDivisor g 1 z) :
    0 ≤ meromorphicOrderAt (auxH f g) z := by
  obtain ⟨Qf, hQfa, hQf_eq⟩ := exists_analyticAt_auxTerm_add_div_of_one_pos hf hp
  obtain ⟨Qg, hQga, hQg_eq⟩ := exists_analyticAt_auxTerm_add_div_of_one_pos hg (heq ▸ hp)
  have hH_eq : auxH f g =ᶠ[𝓝[≠] z] Qf - Qg := by
    filter_upwards [hQf_eq, hQg_eq] with w hfw hgw
    rw [heq] at hfw; rw [auxH_eq_sub_auxTerm]; dsimp only [Pi.sub_apply]
    linear_combination hfw - hgw
  rw [meromorphicOrderAt_congr hH_eq]
  exact (hQfa.sub hQga).meromorphicOrderAt_nonneg

private lemma truncate₁_residualDerivZero_singleton_one {f : ℂ → ℂ} (hf : Meromorphic f)
    {t : Finset ℂ} (h1 : (1 : ℂ) ∉ t) :
    (residualDerivZeroDivisor f {1}).truncate₁ =
      (∑ c ∈ t, reducedGeDivisor f (c : WithTop ℂ) 2) +
        (residualDerivZeroDivisor f (insert 1 t)).truncate₁ := by
  ext z
  simp only [Function.locallyFinsuppWithin.truncate_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
    residualDerivZeroDivisor_apply, Finset.mem_singleton, Finset.mem_insert,
    forall_eq, forall_eq_or_imp, WithTop.coe_one, reducedGeDivisor_apply, Nat.cast_ofNat]
  by_cases hone : valueDivisor f 1 z = 0
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hone hnot]
    by_cases hall : ∀ c ∈ t, valueDivisor f (c : WithTop ℂ) z = 0
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hone, hall⟩ hnot,
        Finset.sum_eq_zero fun c hc ↦ by rw [hall c hc]; simp]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hall]
      push Not at hall
      obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hall
      have hc₀_pos : 0 < valueDivisor f (c₀ : WithTop ℂ) z :=
        lt_of_le_of_ne (valueDivisor_apply_nonneg f (c₀ : WithTop ℂ) z) (Ne.symm hc₀_ne)
      have hother : ∀ c ∈ t.erase c₀,
          (if 0 < valueDivisor f (c : WithTop ℂ) z ∧ 2 ≤ valueDivisor f (c : WithTop ℂ) z
            then (1 : ℤ) else 0) = 0 := fun c hc ↦ by
        split_ifs with hpos
        · exact absurd (eq_of_valueDivisor_coe_pos hf hpos.1 hc₀_pos) (Finset.mem_erase.mp hc).1
        · rfl
      rw [← Finset.add_sum_erase t _ hc₀_mem, Finset.sum_eq_zero hother,
        valueDivisor_deriv_zero_of_valueDivisor_pos hf hc₀_pos]; omega
  · have hone_pos : 0 < valueDivisor f ((1 : ℂ) : WithTop ℂ) z := by
      simpa using lt_of_le_of_ne (valueDivisor_apply_nonneg f 1 z) (Ne.symm hone)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hone,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hone, Finset.sum_eq_zero]
    · omega
    · intro c hc
      split_ifs with hpos
      · exact absurd (eq_of_valueDivisor_coe_pos hf hpos.1 hone_pos) fun h ↦ h1 (h ▸ hc)
      · rfl

private lemma pole_or_residual_of_not_auxTerm_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) {z : ℂ}
    (hone : valueDivisor f 1 z = 0) (hnf : ¬ 0 ≤ meromorphicOrderAt (auxTerm f) z) :
    1 ≤ reducedGeDivisor f ⊤ 2 z + (residualDerivZeroDivisor f {1}).truncate₁ z := by
  have hnn1 : 0 ≤ reducedGeDivisor f ⊤ 2 z := reducedGeDivisor_nonneg f ⊤ 2 z
  have hnn2 : 0 ≤ (residualDerivZeroDivisor f {1}).truncate₁ z :=
    truncate₁_nonneg (residualDerivZeroDivisor_nonneg f {1}) z
  by_cases hpole : valueDivisor f ⊤ z = 0
  · have hder : valueDivisor (deriv f) 0 z ≠ 0 := fun hd0 ↦
      hnf (meromorphicOrderAt_auxTerm_nonneg_of_regular hf hf_nc hpole hone hd0)
    have hder_pos : 1 ≤ valueDivisor (deriv f) 0 z := by
      have h0 := valueDivisor_apply_nonneg (deriv f) 0 z; omega
    have hres1 : (residualDerivZeroDivisor f {1}).truncate₁ z = 1 := by
      simp only [Function.locallyFinsuppWithin.truncate_apply, residualDerivZeroDivisor_apply,
        Finset.mem_singleton, forall_eq, WithTop.coe_one, hone, ↓reduceIte]; omega
    omega
  · have hpole_ne1 : valueDivisor f ⊤ z ≠ 1 := fun hp1 ↦
      hnf (meromorphicOrderAt_auxTerm_nonneg_of_simple_pole hf hp1)
    have hpole_ge2 : 2 ≤ valueDivisor f ⊤ z := by
      have h0 := valueDivisor_apply_nonneg f ⊤ z; omega
    have hge1 : reducedGeDivisor f ⊤ 2 z = 1 := by
      simp only [reducedGeDivisor_apply, Nat.cast_ofNat]; omega
    omega

private lemma valueDivisor_auxH_top_le_core {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesIM f g 1) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    valueDivisor (auxH f g) ⊤ ≤
      reducedGeDivisor f ⊤ 2 + reducedGeDivisor g ⊤ 2 + unequalMultDivisor f g 1 +
        (residualDerivZeroDivisor f {1}).truncate₁ +
        (residualDerivZeroDivisor g {1}).truncate₁ := fun z ↦ by
  change valueDivisor (auxH f g) ⊤ z ≤
    reducedGeDivisor f ⊤ 2 z + reducedGeDivisor g ⊤ 2 z + unequalMultDivisor f g 1 z +
      (residualDerivZeroDivisor f {1}).truncate₁ z +
      (residualDerivZeroDivisor g {1}).truncate₁ z
  have hge_neg1 := neg_one_le_meromorphicOrderAt_auxH (hf z) (hg z)
  lift meromorphicOrderAt (auxH f g) z to ℤ using meromorphicOrderAt_auxH_ne_top hf hg hH z
    with n hn
  have hn_ge : -1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ hge_neg1)
  have hH_top : valueDivisor (auxH f g) ⊤ z = max (-n) 0 := by
    rw [valueDivisor_top]
    change max (-(MeromorphicOn.divisor (auxH f g) Set.univ z)) 0 = max (-n) 0
    rw [(meromorphic_auxH hf hg).meromorphicOn.divisor_apply (Set.mem_univ z), ← hn,
      WithTop.untop₀_coe]
  have hrhs_nn₁ : 0 ≤ reducedGeDivisor f ⊤ 2 z := reducedGeDivisor_nonneg f ⊤ 2 z
  have hrhs_nn₂ : 0 ≤ reducedGeDivisor g ⊤ 2 z := reducedGeDivisor_nonneg g ⊤ 2 z
  have hrhs_nn₃ : 0 ≤ unequalMultDivisor f g 1 z := unequalMultDivisor_nonneg f g 1 z
  have hrhs_nn₄ : 0 ≤ (residualDerivZeroDivisor f {1}).truncate₁ z :=
    truncate₁_nonneg (residualDerivZeroDivisor_nonneg f {1}) z
  have hrhs_nn₅ : 0 ≤ (residualDerivZeroDivisor g {1}).truncate₁ z :=
    truncate₁_nonneg (residualDerivZeroDivisor_nonneg g {1}) z
  by_cases hn0 : 0 ≤ n
  · rw [hH_top]; omega
  · have hn_eq : n = -1 := by omega
    have hord_neg : meromorphicOrderAt (auxH f g) z < 0 := by rw [← hn, hn_eq]; decide
    rw [hH_top, hn_eq]
    by_cases hone_f : valueDivisor f 1 z = 0
    · have hone_g : valueDivisor g 1 z = 0 := (hshare.eq_zero_iff z).mp hone_f
      have hnot_both :
          ¬ (0 ≤ meromorphicOrderAt (auxTerm f) z ∧ 0 ≤ meromorphicOrderAt (auxTerm g) z) := by
        rintro ⟨hf0, hg0⟩
        have heq : auxH f g = auxTerm f + (-auxTerm g) := by
          rw [auxH_eq_sub_auxTerm]; ext w; simp [sub_eq_add_neg]
        have hg0' : 0 ≤ meromorphicOrderAt (-auxTerm g) z := by rwa [← meromorphicOrderAt_neg]
        have hH0 : 0 ≤ meromorphicOrderAt (auxH f g) z := by
          rw [heq]
          exact (le_min hf0 hg0').trans (meromorphicOrderAt_add (meromorphicAt_auxTerm (hf z))
            (meromorphicAt_auxTerm (hg z)).neg)
        exact not_lt_of_ge hH0 hord_neg
      rcases not_and_or.mp hnot_both with hnf | hng
      · have h1 := pole_or_residual_of_not_auxTerm_nonneg hf hf_nc hone_f hnf; omega
      · have h1 := pole_or_residual_of_not_auxTerm_nonneg hg hg_nc hone_g hng; omega
    · have hp : 0 < valueDivisor f 1 z :=
        lt_of_le_of_ne (valueDivisor_apply_nonneg f 1 z) (Ne.symm hone_f)
      have hne_mult : valueDivisor f 1 z ≠ valueDivisor g 1 z := fun heq ↦
        not_lt_of_ge (meromorphicOrderAt_auxH_nonneg_of_eq_one_mult hf hg hp heq) hord_neg
      have huneq : unequalMultDivisor f g 1 z = 1 := by simp [unequalMultDivisor_apply, hne_mult]
      omega

/-- Pointwise pole-divisor bound for `auxH f g` under `(1, 0)` weighted sharing and `H ≢ 0`: for
pairwise distinct `0, 1, a, b : ℂ`, every pole of `auxH f g` is simple and comes from a multiple
pole of `f` or `g`, a multiple zero of `f` or `g`, a multiple `a`- or `b`-point of `f`, an
unequal-multiplicity `1`-point of `f` and `g`, a residual zero of `f'` outside `{0, 1, a, b}`, or a
residual zero of `g'` outside `{0, 1}`. -/
theorem valueDivisor_auxH_top_le {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 0) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : a ≠ b) :
    valueDivisor (auxH f g) ⊤ ≤
      reducedGeDivisor f ⊤ 2 + reducedGeDivisor f 0 2 +
        reducedGeDivisor g ⊤ 2 + reducedGeDivisor g 0 2 +
        reducedGeDivisor f (a : WithTop ℂ) 2 + reducedGeDivisor f (b : WithTop ℂ) 2 +
        unequalMultDivisor f g 1 +
        (unsharedDerivZeroDivisor₁ f a b).truncate₁ +
        (unsharedDerivZeroDivisor₀ g).truncate₁ := by
  have hcore := valueDivisor_auxH_top_le_core hf hf_nc hg hg_nc hshare.sharesIM hH
  have h1_not_f : (1 : ℂ) ∉ ({0, a, b} : Finset ℂ) := by simp [ha1.symm, hb1.symm]
  have hpart_f := truncate₁_residualDerivZero_singleton_one hf h1_not_f
  have h0_not : (0 : ℂ) ∉ ({a, b} : Finset ℂ) := by simp [ha0.symm, hb0.symm]
  have ha_not : a ∉ ({b} : Finset ℂ) := by simp [hab]
  have hsum_f : (∑ c ∈ ({0, a, b} : Finset ℂ), reducedGeDivisor f (c : WithTop ℂ) 2) =
      reducedGeDivisor f 0 2 + reducedGeDivisor f (a : WithTop ℂ) 2 +
        reducedGeDivisor f (b : WithTop ℂ) 2 := by
    rw [Finset.sum_insert h0_not, Finset.sum_insert ha_not, Finset.sum_singleton,
      WithTop.coe_zero, add_assoc]
  have hins_f : insert (1 : ℂ) ({0, a, b} : Finset ℂ) = {0, 1, a, b} := by ext x; simp; tauto
  rw [hsum_f, hins_f, ← unsharedDerivZeroDivisor₁_def] at hpart_f
  have hpart_g :=
    truncate₁_residualDerivZero_singleton_one hg (by simp : (1 : ℂ) ∉ ({0} : Finset ℂ))
  have hins_g : insert (1 : ℂ) ({0} : Finset ℂ) = {0, 1} := by ext x; simp [or_comm]
  rw [Finset.sum_singleton, WithTop.coe_zero, hins_g, ← unsharedDerivZeroDivisor₀_def] at hpart_g
  intro z
  have hz := hcore z
  change valueDivisor (auxH f g) ⊤ z ≤ _ at hz ⊢
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] at hz ⊢
  have hzf := DFunLike.congr_fun hpart_f z
  have hzg := DFunLike.congr_fun hpart_g z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] at hzf hzg
  omega

/-- Pole-counting inequality for `auxH f g` under `(1, 0)` weighted sharing and `H ≢ 0` for `1 ≤ r`
and pairwise distinct `0, 1, a, b : ℂ`. -/
theorem lemma_3_2 {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 0) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : a ≠ b)
    {r : ℝ} (hr : 1 ≤ r) :
    ValueDistribution.logCounting (auxH f g) ⊤ r ≤
      reducedLogCountingGe f ⊤ 2 r + reducedLogCountingGe f 0 2 r +
        reducedLogCountingGe g ⊤ 2 r + reducedLogCountingGe g 0 2 r +
        reducedLogCountingGe f (a : WithTop ℂ) 2 r + reducedLogCountingGe f (b : WithTop ℂ) 2 r +
        reducedUnequalLogCounting f g 1 r + reducedDerivZeroLogCounting₁ f a b r +
        reducedDerivZeroLogCounting₀ g r := by
  have hle := Function.locallyFinsuppWithin.logCounting_le
    (valueDivisor_auxH_top_le hf hf_nc hg hg_nc hshare hH ha0 ha1 hb0 hb1 hab) hr
  simpa only [logCounting_valueDivisor, map_add, Pi.add_apply, ← reducedLogCountingGe_def,
    ← reducedUnequalLogCounting_def, ← reducedDerivZeroLogCounting₁_def,
    ← reducedDerivZeroLogCounting₀_def] using hle

/-- Asymptotic form of the pole-counting inequality for `auxH f g` as `r → ∞` under `(1, 0)`
weighted sharing and `H ≢ 0`. -/
theorem lemma_3_2_eventually {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 0) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : a ≠ b) :
    ∀ᶠ r : ℝ in Filter.atTop, ValueDistribution.logCounting (auxH f g) ⊤ r ≤
      reducedLogCountingGe f ⊤ 2 r + reducedLogCountingGe f 0 2 r +
        reducedLogCountingGe g ⊤ 2 r + reducedLogCountingGe g 0 2 r +
        reducedLogCountingGe f (a : WithTop ℂ) 2 r + reducedLogCountingGe f (b : WithTop ℂ) 2 r +
        reducedUnequalLogCounting f g 1 r + reducedDerivZeroLogCounting₁ f a b r +
        reducedDerivZeroLogCounting₀ g r :=
  (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
    lemma_3_2 hf hf_nc hg hg_nc hshare hH ha0 ha1 hb0 hb1 hab hr

/-! ### Section 5: Lahiri's Counting Inequality and Characteristic Bounds for `H ≢ 0` -/

/-- **Lahiri's Lemma 4**: if `g` is non-constant meromorphic on `ℂ` and `f, g` share `(1, 2)`, then
`N̄_*(r, 1; f, g) + N̄₀(r, 0; g') + N̄(r, 1; g |≥ 2) ≤ N̄(r, ∞; g) + N̄(r, 0; g) + Sg(r)`. -/
theorem lahiri_lemma_4 {f g : ℂ → ℂ} (hg : Meromorphic g)
    (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c) (hshare : SharesWithWeight f g 1 2) :
    ∃ Sg : ℝ → ℝ, IsSmallQuantity g Sg ∧
      ∀ r : ℝ, reducedUnequalLogCounting f g 1 r + reducedDerivZeroLogCounting₀ g r +
        reducedLogCountingGe g 1 2 r ≤
          ValueDistribution.truncatedLogCounting g ⊤ r +
            ValueDistribution.truncatedLogCounting g 0 r + Sg r := by
  obtain ⟨S₂, hS₂, hsft⟩ := second_fundamental_theorem_two hg hg_nc
  let g₁ : ℂ → ℂ := fun z ↦ g z - 1
  have hg₁ : Meromorphic g₁ := hg.fun_sub (Meromorphic.const 1)
  let C_1 : ℝ := Real.posLog ‖(1 : ℂ)‖ + Real.log 2 +
    max |Real.log ‖g₁ 0‖| |Real.log ‖meromorphicTrailingCoeffAt g₁ 0‖|
  refine (hS₂.add (IsSmallQuantity.of_const hg hg_nc C_1)).exists_forall_of_ge_one fun r hr ↦ ?_
  have hfmt_g1 : ValueDistribution.logCounting g 1 r ≤
      ValueDistribution.characteristic g ⊤ r + C_1 := by
    have hsh : ValueDistribution.characteristic g₁ ⊤ r ≤
        ValueDistribution.characteristic g ⊤ r + (Real.posLog ‖(1 : ℂ)‖ + Real.log 2) := by
      linarith [(abs_le.mp (ValueDistribution.abs_characteristic_sub_characteristic_shift_le
        (a₀ := (1 : ℂ)) (r := r) hg)).1]
    have hinv : ValueDistribution.characteristic g₁⁻¹ ⊤ r ≤
        ValueDistribution.characteristic g₁ ⊤ r +
          max |Real.log ‖g₁ 0‖| |Real.log ‖meromorphicTrailingCoeffAt g₁ 0‖| := by
      linarith [(abs_le.mp (ValueDistribution.characteristic_sub_characteristic_inv_le
        hg₁ (R := r))).1]
    have hlog_eq : ValueDistribution.logCounting g₁⁻¹ ⊤ r =
        ValueDistribution.logCounting g 1 r := by
      rw [← logCounting_valueDivisor, valueDivisor_inv_top, valueDivisor_zero]; rfl
    have hdef : ValueDistribution.characteristic g₁⁻¹ ⊤ r =
        ValueDistribution.proximity g₁⁻¹ ⊤ r + ValueDistribution.logCounting g₁⁻¹ ⊤ r := rfl
    have hm_nn : 0 ≤ ValueDistribution.proximity g₁⁻¹ ⊤ r := ValueDistribution.proximity_nonneg r
    dsimp only [C_1]; linarith
  linarith [hsft r, logCounting_bound_of_sharesWithWeight_two hshare hr,
    reducedDerivZeroLogCounting₀_le_derivZeroLogCounting₀ (f := g) hr]

/-- Skew-symmetry preserves codiscrete nonvanishing of `auxH`. -/
theorem auxH_symm_not_zero {f g : ℂ → ℂ} (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    ¬ (auxH g f =ᶠ[codiscrete ℂ] 0) := fun hgf ↦
  hH (hgf.mono fun z hz ↦ by change auxH g f z = 0 at hz; rwa [auxH_symm, neg_eq_zero] at hz)

/-- General finite-target weight-two characteristic bound when `H ≢ 0` and `f, g` share `(1, 2)` for
`t₀ : Finset ℂ` avoiding `0` and `1`. -/
theorem bound_of_auxH_not_zero_finset {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    (t₀ : Finset ℂ) (h0 : (0 : ℂ) ∉ t₀) (h1 : (1 : ℂ) ∉ t₀) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, ((t₀.card : ℝ) + 1) * ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          (∑ c ∈ t₀, logCountingWeightTwo f (c : WithTop ℂ) r) + Sf r + Sg r := by
  have hshare1 : SharesWithWeight f g 1 1 := hshare.mono (by decide)
  let s : Finset ℂ := insert 0 (insert 1 t₀)
  have h0_not_ins : (0 : ℂ) ∉ insert (1 : ℂ) t₀ := by simp [h0]
  have hcard : (s.card : ℝ) - 1 = (t₀.card : ℝ) + 1 := by
    dsimp only [s]; rw [Finset.card_insert_of_notMem h0_not_ins, Finset.card_insert_of_notMem h1]
    push_cast; ring
  obtain ⟨Sf₁, hSf₁, hsft⟩ := second_fundamental_theorem_finset_residual hf hf_nc s
  obtain ⟨Sf₂, Sg₂, hSf₂, hSg₂, hlem31⟩ := lemma_3_1_left hf hf_nc hg hg_nc hshare1 hH
  obtain ⟨Sg₃, hSg₃, hlah⟩ := lahiri_lemma_4 hg hg_nc hshare
  refine IsSmallQuantity.exists_forall_add_of_ge_one (hSf₁.add hSf₂) (hSg₂.add hSg₃) fun r hr ↦ ?_
  have hsft_r := hsft r; rw [hcard] at hsft_r
  have hsum_s : (∑ c ∈ s, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) =
      ValueDistribution.truncatedLogCounting f 0 r + ValueDistribution.truncatedLogCounting f 1 r +
        ∑ c ∈ t₀, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r := by
    dsimp only [s]
    rw [Finset.sum_insert h0_not_ins, Finset.sum_insert h1, WithTop.coe_zero, WithTop.coe_one,
      add_assoc]
  have hdecomp_1 : ValueDistribution.truncatedLogCounting f 1 r =
      reducedSimpleLogCounting f 1 r + reducedLogCountingGe g 1 2 r := by
    rw [truncatedLogCounting_eq_simple_add_reducedGe_two,
      reducedSimpleLogCounting_eq_simpleLogCounting,
      reducedLogCountingGe_two_eq_of_sharesWithWeight_one hshare1]
  have hpart_f :=
    truncate₁_residualDerivZero_singleton_one hf (by simp [h1] : (1 : ℂ) ∉ insert (0 : ℂ) t₀)
  have hins_f : insert (1 : ℂ) (insert (0 : ℂ) t₀) = s := by
    dsimp only [s]; ext x; simp [or_left_comm]
  rw [Finset.sum_insert h0, WithTop.coe_zero, hins_f] at hpart_f
  have hpart_g :=
    truncate₁_residualDerivZero_singleton_one hg (by simp : (1 : ℂ) ∉ ({0} : Finset ℂ))
  rw [Finset.sum_singleton, WithTop.coe_zero,
    show insert (1 : ℂ) ({0} : Finset ℂ) = {0, 1} by ext x; simp [or_comm],
    ← unsharedDerivZeroDivisor₀_def] at hpart_g
  have hH_div : valueDivisor (auxH f g) ⊤ ≤
      reducedGeDivisor f ⊤ 2 + reducedGeDivisor g ⊤ 2 + unequalMultDivisor f g 1 +
        (reducedGeDivisor f 0 2 + ∑ c ∈ t₀, reducedGeDivisor f (c : WithTop ℂ) 2 +
          (residualDerivZeroDivisor f s).truncate₁) +
        (reducedGeDivisor g 0 2 + (unsharedDerivZeroDivisor₀ g).truncate₁) := by
    rw [← hpart_f, ← hpart_g]
    exact valueDivisor_auxH_top_le_core hf hf_nc hg hg_nc hshare.sharesIM hH
  have hH_count : ValueDistribution.logCounting (auxH f g) ⊤ r ≤
      reducedLogCountingGe f ⊤ 2 r + reducedLogCountingGe g ⊤ 2 r +
        reducedUnequalLogCounting f g 1 r + reducedLogCountingGe f 0 2 r +
        (∑ c ∈ t₀, reducedLogCountingGe f (c : WithTop ℂ) 2 r) +
        reducedResidualDerivZeroLogCounting f s r +
        reducedLogCountingGe g 0 2 r + reducedDerivZeroLogCounting₀ g r := by
    have hle := Function.locallyFinsuppWithin.logCounting_le hH_div hr
    simp only [logCounting_valueDivisor, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
      ← reducedLogCountingGe_def, ← reducedUnequalLogCounting_def,
      ← reducedResidualDerivZeroLogCounting_def, ← reducedDerivZeroLogCounting₀_def] at hle
    linarith
  have hsum_w2 : (∑ c ∈ t₀, ValueDistribution.truncatedLogCounting f (c : WithTop ℂ) r) +
      (∑ c ∈ t₀, reducedLogCountingGe f (c : WithTop ℂ) 2 r) =
        ∑ c ∈ t₀, logCountingWeightTwo f (c : WithTop ℂ) r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ (logCountingWeightTwo_def f (c : WithTop ℂ) r).symm
  linarith [hlem31 r, hlah r,
    reducedResidualDerivZeroLogCounting_le_residualDerivZeroLogCounting (f := f) (s := s) hr,
    logCountingWeightTwo_def f ⊤ r, logCountingWeightTwo_def g ⊤ r,
    logCountingWeightTwo_def f 0 r, logCountingWeightTwo_def g 0 r]

/-- Characteristic bound on `f` when `H ≢ 0` and `f, g` share `(1, 2)` for pairwise distinct
`0, 1, a, b : ℂ`. -/
theorem bound_of_auxH_not_zero_left {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : b ≠ a) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f (a : WithTop ℂ) r +
          logCountingWeightTwo f (b : WithTop ℂ) r + Sf r + Sg r := by
  let t₀ : Finset ℂ := {a, b}
  obtain ⟨Sf, Sg, hSf, hSg, hbound⟩ := bound_of_auxH_not_zero_finset hf hf_nc hg hg_nc hshare hH t₀
    (by simp [t₀, ha0.symm, hb0.symm]) (by simp [t₀, ha1.symm, hb1.symm])
  have hcard : (t₀.card : ℝ) + 1 = 3 := by dsimp only [t₀]; rw [Finset.card_pair hab.symm]; norm_num
  refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_⟩
  have hr := hbound r; rw [hcard, Finset.sum_pair hab.symm] at hr; linarith

/-- Symmetric characteristic bound on `g` when `H ≢ 0` and `f, g` share `(1, 2)`. -/
theorem bound_of_auxH_not_zero_right {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : b ≠ a) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo g (a : WithTop ℂ) r +
          logCountingWeightTwo g (b : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨Sg, Sf, hSg, hSf, hbound⟩ := bound_of_auxH_not_zero_left hg hg_nc hf hf_nc
    hshare.symm (auxH_symm_not_zero hH) ha0 ha1 hb0 hb1 hab
  exact ⟨Sf, Sg, hSf, hSg, fun r ↦ by linarith [hbound r]⟩

/-- Combined maximum-characteristic bound when `H ≢ 0` and `f, g` share `(1, 2)` for pairwise
distinct `0, 1, a, b : ℂ`:
`3 * T(r) ≤ N₂(r, ∞; f) + N₂(r, ∞; g) + N₂(r, 0; f) + N₂(r, 0; g) + N₂(r, a) + N₂(r, b) +
  Sf(r) + Sg(r)`. -/
theorem bound_of_auxH_not_zero {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : b ≠ a) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨Sf₁, Sg₁, hSf₁, hSg₁, hbf⟩ :=
    bound_of_auxH_not_zero_left hf hf_nc hg hg_nc hshare hH ha0 ha1 hb0 hb1 hab
  obtain ⟨Sf₂, Sg₂, hSf₂, hSg₂, hbg⟩ :=
    bound_of_auxH_not_zero_right hf hf_nc hg hg_nc hshare hH ha0 ha1 hb0 hb1 hab
  refine ⟨fun r ↦ max (Sf₁ r) (Sf₂ r), fun r ↦ max (Sg₁ r) (Sg₂ r),
    hSf₁.max hSf₂, hSg₁.max hSg₂, fun r ↦ ?_⟩
  rw [maxCharacteristic_apply, maxLogCountingWeightTwo_apply, maxLogCountingWeightTwo_apply]
  rcases le_total (ValueDistribution.characteristic f ⊤ r)
    (ValueDistribution.characteristic g ⊤ r) with hle | hle
  · rw [max_eq_right hle]
    linarith [hbg r, le_max_right (logCountingWeightTwo f (a : WithTop ℂ) r)
      (logCountingWeightTwo g (a : WithTop ℂ) r),
      le_max_right (logCountingWeightTwo f (b : WithTop ℂ) r)
        (logCountingWeightTwo g (b : WithTop ℂ) r),
      le_max_right (Sf₁ r) (Sf₂ r), le_max_right (Sg₁ r) (Sg₂ r)]
  · rw [max_eq_left hle]
    linarith [hbf r, le_max_left (logCountingWeightTwo f (a : WithTop ℂ) r)
      (logCountingWeightTwo g (a : WithTop ℂ) r),
      le_max_left (logCountingWeightTwo f (b : WithTop ℂ) r)
        (logCountingWeightTwo g (b : WithTop ℂ) r),
      le_max_left (Sf₁ r) (Sf₂ r), le_max_left (Sg₁ r) (Sg₂ r)]

/-- Zero-extra-target weight-two characteristic bound when `H ≢ 0` and `f, g` share `(1, 2)`. -/
theorem bound_of_auxH_not_zero_theoB {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0)) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) := by
  obtain ⟨Sf₁, Sg₁, hSf₁, hSg₁, hbf⟩ := bound_of_auxH_not_zero_finset hf hf_nc hg hg_nc hshare hH
    ∅ (Finset.notMem_empty 0) (Finset.notMem_empty 1)
  obtain ⟨Sg₂, Sf₂, hSg₂, hSf₂, hbg⟩ := bound_of_auxH_not_zero_finset hg hg_nc hf hf_nc
    hshare.symm (auxH_symm_not_zero hH) ∅ (Finset.notMem_empty 0) (Finset.notMem_empty 1)
  refine ⟨fun r ↦ max (Sf₁ r) (Sf₂ r), fun r ↦ max (Sg₁ r) (Sg₂ r),
    hSf₁.max hSf₂, hSg₁.max hSg₂, fun r ↦ ?_, fun r ↦ ?_⟩
  · have hr := hbf r
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_add, one_mul, Finset.sum_empty,
      add_zero] at hr; linarith [le_max_left (Sf₁ r) (Sf₂ r), le_max_left (Sg₁ r) (Sg₂ r)]
  · have hr := hbg r
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_add, one_mul, Finset.sum_empty,
      add_zero] at hr; linarith [le_max_right (Sf₁ r) (Sf₂ r), le_max_right (Sg₁ r) (Sg₂ r)]

/-- Single-extra-target weight-two characteristic bound when `H ≢ 0` and `f, g` share `(1, 2)` for
`a ∉ {0, 1}`. -/
theorem bound_of_auxH_not_zero_theoC {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) (hH : ¬ (auxH f g =ᶠ[codiscrete ℂ] 0))
    {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r := by
  let t₀ : Finset ℂ := {a}
  obtain ⟨Sf₁, Sg₁, hSf₁, hSg₁, hbf⟩ := bound_of_auxH_not_zero_finset hf hf_nc hg hg_nc hshare hH
    t₀ (by simp [t₀, ha0.symm]) (by simp [t₀, ha1.symm])
  obtain ⟨Sg₂, Sf₂, hSg₂, hSf₂, hbg⟩ := bound_of_auxH_not_zero_finset hg hg_nc hf hf_nc
    hshare.symm (auxH_symm_not_zero hH) t₀ (by simp [t₀, ha0.symm]) (by simp [t₀, ha1.symm])
  refine ⟨fun r ↦ max (Sf₁ r) (Sf₂ r), fun r ↦ max (Sg₁ r) (Sg₂ r),
    hSf₁.max hSf₂, hSg₁.max hSg₂, fun r ↦ ?_⟩
  rw [maxCharacteristic_apply, maxLogCountingWeightTwo_apply]
  have hrf := hbf r; have hrg := hbg r
  rw [show (t₀.card : ℝ) + 1 = 2 by simp [t₀]; norm_num, Finset.sum_singleton] at hrf hrg
  rcases le_total (ValueDistribution.characteristic f ⊤ r)
    (ValueDistribution.characteristic g ⊤ r) with hle | hle
  · rw [max_eq_right hle]; linarith [le_max_right (logCountingWeightTwo f (a : WithTop ℂ) r)
      (logCountingWeightTwo g (a : WithTop ℂ) r),
      le_max_right (Sf₁ r) (Sf₂ r), le_max_right (Sg₁ r) (Sg₂ r)]
  · rw [max_eq_left hle]; linarith [le_max_left (logCountingWeightTwo f (a : WithTop ℂ) r)
      (logCountingWeightTwo g (a : WithTop ℂ) r),
      le_max_left (Sf₁ r) (Sf₂ r), le_max_left (Sg₁ r) (Sg₂ r)]

end Papers.arxiv_2403_17033
