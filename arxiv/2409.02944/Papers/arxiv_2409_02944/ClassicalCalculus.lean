module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Kiskinov, Milena Petkova, Andrey
   Zahariev, "Why and How the Definition of the Conformable Derivative in the Lower Terminal
   Should be Changed", arXiv:2409.02944 (v1), https://arxiv.org/abs/2409.02944. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02944.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior and Integral Calculus for the Left-Sided Conformable Derivative

Formalizes the interior and integral calculus results from Section 2 (`Preliminaries`) of
Kiskinov, Petkova, and Zahariev (`arXiv:2409.02944v1`):

* Positive-ray equivalence between the interior left-sided conformable derivative on `(a, ∞)`
  and ordinary differentiation (`hasInteriorConformableDerivAt_iff_hasDerivAt`,
  `interiorConformableDifferentiableAt_iff_differentiableAt`,
  `interiorConformableDeriv_eq_rpow_mul_deriv`).
* Continuity at interior points of conformable differentiability (`Theorem 2.4`).
* Algebraic calculus rules on `(a, ∞)`: linearity, product rule, repaired quotient rule,
  derivative of the constant function `1`, and the factorized derivative formula
  (`Theorem 2.5(i)–(v)`), together with a counterexample demonstrating the sign reversal in
  the paper's printed quotient rule `Theorem 2.5(iii)`.
* Order-change relation between conformable derivatives of orders `α, β ∈ (0, 1]` on `(a, ∞)`
  (`Theorem 2.6`).
* Equivalence with ordinary differentiability on `(a, ∞)` (`Corollary 2.7`).
* Right-inverse and left-inverse (fundamental theorem of conformable calculus) relations between
  $I_a^\alpha$ and $T_a^\alpha$ (`Proposition 2.9`, `Proposition 2.10`, and
  `Proposition 2.11`).

## Main declarations

* `hasInteriorConformableDerivAt_iff_hasDerivAt`,
  `interiorConformableDifferentiableAt_iff_differentiableAt`,
  `interiorConformableDeriv_eq_rpow_mul_deriv`: positive-ray bridge on `(a, ∞)`.
* `khalil_continuousAt_of_interior_differentiableAt`: `Theorem 2.4`.
* `khalil_linear_comb`, `khalil_mul`, `khalil_div`, `khalil_div_paper_sign_counterexample`,
  `khalil_const_one`, `khalil_eq_rpow_mul_deriv_of_differentiableAt`: `Theorem 2.5`.
* `khalil_order_change_interior`: `Theorem 2.6`.
* `khalil_iff_hasDerivAt_interior`, `khalil_differentiableAt_iff_interior`,
  `khalil_eq_rpow_mul_deriv_interior`: `Corollary 2.7`.
* `hasConformableIntegral_of_continuousOn`, `khalil_conformableIntegral_right_inverse`:
  `Proposition 2.9`.
* `hasConformableIntegral_khalil_deriv_of_tendsto`, `conformableIntegral_khalil_deriv_of_tendsto`:
  `Proposition 2.10`.
* `hasConformableIntegral_khalil_deriv_of_continuousWithinAt`,
  `conformableIntegral_khalil_deriv_of_continuousWithinAt`: `Proposition 2.11`.

## Source correspondence

* `main.tex` (`arXiv:2409.02944v1`, Section 2):
  * `Theorem 2.4`: `khalil_continuousAt_of_interior_differentiableAt`.
  * `Theorem 2.5`: `khalil_linear_comb` (`(i)`), `khalil_mul` (`(ii)`),
    `khalil_div` (`(iii)`, repaired sign), `khalil_div_paper_sign_counterexample` (counterexample),
    `khalil_const_one` (`(iv)`), `khalil_eq_rpow_mul_deriv_of_differentiableAt` (`(v)`).
  * `Theorem 2.6`: `khalil_order_change_interior`.
  * `Corollary 2.7`: `khalil_iff_hasDerivAt_interior`,
    `khalil_differentiableAt_iff_interior`, `khalil_eq_rpow_mul_deriv_interior`.
  * `Proposition 2.9`: `hasConformableIntegral_of_continuousOn`,
    `khalil_conformableIntegral_right_inverse`.
  * `Proposition 2.10`: `hasConformableIntegral_khalil_deriv_of_tendsto`,
    `conformableIntegral_khalil_deriv_of_tendsto`.
  * `Proposition 2.11`: `hasConformableIntegral_khalil_deriv_of_continuousWithinAt`,
    `conformableIntegral_khalil_deriv_of_continuousWithinAt`.

## Formalization notes

* In `Theorem 2.5(iii)` (`main.tex`, line 228), the numerator
  of the conformable quotient rule is printed with reversed signs as
  $(f\,T_a^\alpha g - g\,T_a^\alpha f) g^{-2}$ instead of
  $(g\,T_a^\alpha f - f\,T_a^\alpha g) g^{-2}$. `khalil_div` proves the corrected identity, and
  `khalil_div_paper_sign_counterexample` refutes the printed sign on $a = 0$, $f(t) = t$, $g(t) = 1$
  at $t = 1$.
* `Proposition 2.10` and `Proposition 2.11` add an explicit local `IntervalIntegrable` hypothesis
  `hint` on `(a, t₀]` required to apply the fundamental theorem of calculus to `deriv f`.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2409_02944

/-! ### 1. Positive-Ray Bridge on `(a, ∞)` -/

section PositiveRayBridge

private lemma hasDerivAt_shift_iff {a d t : ℝ} {f : ℝ → ℝ} :
    HasDerivAt (fun s ↦ f (a + s)) d (t - a) ↔ HasDerivAt f d t := by
  constructor
  · intro h
    have hcomp : HasDerivAt ((fun s ↦ f (a + s)) ∘ fun x : ℝ ↦ x - a) (d * 1) t :=
      HasDerivAt.comp t h ((hasDerivAt_id t).sub_const a)
    rw [mul_one] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  · intro h
    have hft : HasDerivAt f d (a + (t - a)) := by simpa [add_sub_cancel] using h
    have hcomp : HasDerivAt (f ∘ fun s : ℝ ↦ a + s) (d * 1) (t - a) :=
      HasDerivAt.comp (t - a) hft ((hasDerivAt_id (t - a)).const_add a)
    rwa [mul_one] at hcomp

/-- **Positive-ray equivalence on `(a, ∞)`**: for `a < t`, `f : ℝ → ℝ` has interior order-`α`
conformable derivative `f'` at `t` if and only if `f` has ordinary derivative
`(t - a) ^ (α - 1) * f'` at `t`. -/
theorem hasInteriorConformableDerivAt_iff_hasDerivAt {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : a < t) :
    HasInteriorConformableDerivAt a α f f' t ↔ HasDerivAt f ((t - a) ^ (α - 1) * f') t := by
  rw [hasInteriorConformableDerivAt_iff_shift,
    hasConformableDerivAt_iff_hasDerivAt (sub_pos.mpr ht), smul_eq_mul, hasDerivAt_shift_iff]

/-- If `f : ℝ → ℝ` has ordinary derivative `d` at `t > a`, then `f` has interior order-`α`
conformable derivative `(t - a) ^ (1 - α) * d` at `t`. -/
theorem HasDerivAt.hasInteriorConformableDerivAt {a d t : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f d t) (α : ℝ) (ht : a < t) :
    HasInteriorConformableDerivAt a α f ((t - a) ^ (1 - α) * d) t := by
  refine (hasInteriorConformableDerivAt_iff_hasDerivAt ht).mpr ?_
  rwa [← mul_assoc, ← Real.rpow_add (sub_pos.mpr ht), show α - 1 + (1 - α) = 0 by ring,
    Real.rpow_zero, one_mul]

/-- On `(a, ∞)`, interior `α`-conformable differentiability coincides with ordinary
differentiability. -/
theorem interiorConformableDifferentiableAt_iff_differentiableAt {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : a < t) :
    InteriorConformableDifferentiableAt a α f t ↔ DifferentiableAt ℝ f t := by
  constructor
  · rintro ⟨f', hf'⟩
    exact ((hasInteriorConformableDerivAt_iff_hasDerivAt ht).mp hf').differentiableAt
  · intro hf
    have hda : HasDerivAt f (deriv f t) t := hf.hasDerivAt
    exact (HasDerivAt.hasInteriorConformableDerivAt hda α ht).interiorConformableDifferentiableAt

/-- For every `t > a` and every `f : ℝ → ℝ` (including non-differentiable `f` under the
`0`-fallback convention), `interiorConformableDeriv a α f t = (t - a) ^ (1 - α) * deriv f t`. -/
theorem interiorConformableDeriv_eq_rpow_mul_deriv (a α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : a < t) :
    interiorConformableDeriv a α f t = (t - a) ^ (1 - α) * deriv f t := by
  rw [interiorConformableDeriv_eq_shift, conformableDeriv_eq_mul_deriv α _ (sub_pos.mpr ht),
    deriv_comp_const_add, add_sub_cancel]

end PositiveRayBridge

/-! ### 2. Continuity, Algebraic Rules, and Order Change (`Theorems 2.4`–`2.6`) -/

section InteriorCalculus

/-- **`Theorem 2.4`**: for `α ∈ (0, 1]` and `t₀ ∈ (a, ∞)`, if `f` is `α`-conformably
differentiable at `t₀`, then `f` is continuous at `t₀`. -/
theorem khalil_continuousAt_of_interior_differentiableAt {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a)
    (hf : KhalilConformableDifferentiableAt a α f t₀) : ContinuousAt f t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  have hi : InteriorConformableDifferentiableAt a α f t₀ :=
    (khalilConformableDifferentiableAt_of_ne ht₀_gt.ne').mp hf
  exact ((interiorConformableDifferentiableAt_iff_differentiableAt ht₀_gt).mp hi).continuousAt

private lemma khalil_shift_differentiableAt {a α t : ℝ} {f : ℝ → ℝ} (ht : a < t)
    (hf : KhalilConformableDifferentiableAt a α f t) :
    ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) :=
  interiorConformableDifferentiableAt_iff_shift.mp
    ((khalilConformableDifferentiableAt_of_ne ht.ne').mp hf)

private lemma khalil_eq_shift_deriv {a α t : ℝ} {f : ℝ → ℝ} (ht : a < t) :
    khalilConformableDeriv a α f t = conformableDeriv α (fun s ↦ f (a + s)) (t - a) := by
  rw [khalilConformableDeriv_eq_interior ht.ne', interiorConformableDeriv_eq_shift]

/-- **`Theorem 2.5(i)`** (`ℝ`-linearity): for `α ∈ (0, 1]`, `J ⊆ (a, ∞)`, and
`f, g ∈ C_a^\alpha(J, ℝ)`, `T_a^\alpha(c f + d g)(t) = c T_a^\alpha f(t) + d T_a^\alpha g(t)`
for every `t ∈ J`. -/
theorem khalil_linear_comb {a α c d : ℝ} (_hα : α ∈ Set.Ioc 0 1) {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Ioi a) (hf : KhalilConformableDifferentiableOn a α f J)
    (hg : KhalilConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) :
    khalilConformableDeriv a α (fun s ↦ c * f s + d * g s) t =
      c * khalilConformableDeriv a α f t + d * khalilConformableDeriv a α g t := by
  have ht_gt : a < t := hJ ht
  have hf0 := khalil_shift_differentiableAt ht_gt (hf t ht)
  have hg0 := khalil_shift_differentiableAt ht_gt (hg t ht)
  rw [khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt]
  exact conformableDeriv_linear_comb hf0 hg0

/-- **`Theorem 2.5(ii)`** (product rule): for `α ∈ (0, 1]`, `J ⊆ (a, ∞)`, and
`f, g ∈ C_a^\alpha(J, ℝ)`, `T_a^\alpha(f g)(t) = g(t) T_a^\alpha f(t) + f(t) T_a^\alpha g(t)`
for every `t ∈ J`. -/
theorem khalil_mul {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Ioi a) (hf : KhalilConformableDifferentiableOn a α f J)
    (hg : KhalilConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) :
    khalilConformableDeriv a α (fun s ↦ f s * g s) t =
      g t * khalilConformableDeriv a α f t + f t * khalilConformableDeriv a α g t := by
  have ht_gt : a < t := hJ ht
  have hf0 := khalil_shift_differentiableAt ht_gt (hf t ht)
  have hg0 := khalil_shift_differentiableAt ht_gt (hg t ht)
  rw [khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt,
    conformableDeriv_mul (sub_pos.mpr ht_gt) hf0 hg0, add_comm]
  simp only [add_sub_cancel]

/-- **`Theorem 2.5(iii)`** (repaired quotient rule): for `α ∈ (0, 1]`, `J ⊆ (a, ∞)`,
`f, g ∈ C_a^\alpha(J, ℝ)`, and `t ∈ J` with `g t ≠ 0`,
`T_a^\alpha(f g⁻¹)(t) = (g(t) T_a^\alpha f(t) - f(t) T_a^\alpha g(t)) (g(t))⁻²`. -/
theorem khalil_div {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Ioi a) (hf : KhalilConformableDifferentiableOn a α f J)
    (hg : KhalilConformableDifferentiableOn a α g J) {t : ℝ} (ht : t ∈ J) (hg0 : g t ≠ 0) :
    khalilConformableDeriv a α (fun s ↦ f s * (g s)⁻¹) t =
      (g t * khalilConformableDeriv a α f t - f t * khalilConformableDeriv a α g t) *
        (g t)⁻¹ ^ 2 := by
  have ht_gt : a < t := hJ ht
  have hf0 := khalil_shift_differentiableAt ht_gt (hf t ht)
  have hg_shift := khalil_shift_differentiableAt ht_gt (hg t ht)
  have hg_ne : g (a + (t - a)) ≠ 0 := by rwa [add_sub_cancel]
  have heq : (fun s ↦ f (a + s) * (g (a + s))⁻¹) = (fun s ↦ f (a + s) / g (a + s)) := by
    ext s
    rw [div_eq_mul_inv]
  rw [khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt, khalil_eq_shift_deriv ht_gt,
    heq, conformableDeriv_div (sub_pos.mpr ht_gt) hf0 hg_shift hg_ne]
  simp only [add_sub_cancel, div_eq_mul_inv, inv_pow]

/-- **Counterexample for `Theorem 2.5(iii)`**: for `a = 0`, `α ∈ (0, 1]`, `f = id`,
`g = fun _ ↦ 1` (both in $C_0^\alpha((0, \infty), \mathbb{R})$ with $g(1) = 1 \ne 0$), and
`t = 1 ∈ (0, ∞)`, the left-hand side equals `1` whereas the paper's printed formula
`(f(1) T_0^\alpha g(1) - g(1) T_0^\alpha f(1)) (g(1))⁻²` equals `-1`. -/
theorem khalil_div_paper_sign_counterexample {α : ℝ} (_hα : α ∈ Set.Ioc 0 1) :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := fun _ ↦ 1
    KhalilConformableDifferentiableOn 0 α f (Set.Ioi 0) ∧
      KhalilConformableDifferentiableOn 0 α g (Set.Ioi 0) ∧
      g 1 ≠ 0 ∧
      khalilConformableDeriv 0 α (fun s ↦ f s * (g s)⁻¹) 1 ≠
        (f 1 * khalilConformableDeriv 0 α g 1 - g 1 * khalilConformableDeriv 0 α f 1) *
          (g 1)⁻¹ ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, one_ne_zero, ?_⟩
  · intro t (ht : 0 < t)
    exact (khalilConformableDifferentiableAt_of_ne ht.ne').mpr
      ((interiorConformableDifferentiableAt_iff_differentiableAt ht).mpr differentiableAt_id)
  · intro t (ht : 0 < t)
    exact (khalilConformableDifferentiableAt_of_ne ht.ne').mpr
      ((interiorConformableDifferentiableAt_iff_differentiableAt ht).mpr (differentiableAt_const 1))
  · have hfg : (fun s : ℝ ↦ id s * ((fun _ : ℝ ↦ (1 : ℝ)) s)⁻¹) = id := by
      ext s
      simp
    have hid1 : khalilConformableDeriv 0 α id 1 = 1 := by
      rw [khalilConformableDeriv_eq_interior one_ne_zero,
        interiorConformableDeriv_eq_rpow_mul_deriv 0 α id zero_lt_one, deriv_id]
      simp
    have hconst1 : khalilConformableDeriv 0 α (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := by
      rw [khalilConformableDeriv_eq_interior one_ne_zero,
        interiorConformableDeriv_eq_rpow_mul_deriv 0 α _ zero_lt_one, deriv_const]
      simp
    rw [hfg, hid1, hconst1]
    norm_num

/-- **`Theorem 2.5(iv)`**: for `α ∈ (0, 1]`, `J ⊆ (a, ∞)`, and `t ∈ J`, the conformable
derivative of the constant function `1` at `t` is `0`. -/
theorem khalil_const_one {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) {J : Set ℝ} (hJ : J ⊆ Set.Ioi a)
    {t : ℝ} (ht : t ∈ J) :
    khalilConformableDeriv a α (fun _ ↦ 1) t = 0 := by
  have ht_gt : a < t := hJ ht
  rw [khalil_eq_shift_deriv ht_gt, conformableDeriv_const]

/-- **`Theorem 2.5(v)`**: for `α ∈ (0, 1]`, `J ⊆ (a, ∞)`, `f ∈ C_a^\alpha(J, ℝ)`, and
`t ∈ J` at which `f` is ordinarily differentiable,
`T_a^\alpha f(t) = (t - a) ^ (1 - α) * deriv f t`. -/
theorem khalil_eq_rpow_mul_deriv_of_differentiableAt {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {J : Set ℝ} (hJ : J ⊆ Set.Ioi a)
    (_hf : KhalilConformableDifferentiableOn a α f J) {t : ℝ} (ht : t ∈ J)
    (_hdiff : DifferentiableAt ℝ f t) :
    khalilConformableDeriv a α f t = (t - a) ^ (1 - α) * deriv f t := by
  have ht_gt : a < t := hJ ht
  rw [khalilConformableDeriv_eq_interior ht_gt.ne',
    interiorConformableDeriv_eq_rpow_mul_deriv a α f ht_gt]

/-- **`Theorem 2.6`** (order-change law on `(a, ∞)`): if `t₀ ∈ (a, ∞)`, `α, β ∈ (0, 1]`,
and `f` is `α`-conformably differentiable at `t₀`, then `f` is `β`-conformably differentiable at
`t₀` and `T_a^\alpha f(t₀) = (t₀ - a) ^ (β - α) * T_a^\beta f(t₀)`. -/
theorem khalil_order_change_interior {a α β : ℝ} (_hα : α ∈ Set.Ioc 0 1) (_hβ : β ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a)
    (hf : KhalilConformableDifferentiableAt a α f t₀) :
    KhalilConformableDifferentiableAt a β f t₀ ∧
      khalilConformableDeriv a α f t₀ = (t₀ - a) ^ (β - α) * khalilConformableDeriv a β f t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  have ht₀_pos : 0 < t₀ - a := sub_pos.mpr ht₀_gt
  have hi_α : InteriorConformableDifferentiableAt a α f t₀ :=
    (khalilConformableDifferentiableAt_of_ne ht₀_gt.ne').mp hf
  have hdiff : DifferentiableAt ℝ f t₀ :=
    (interiorConformableDifferentiableAt_iff_differentiableAt ht₀_gt).mp hi_α
  refine ⟨(khalilConformableDifferentiableAt_of_ne ht₀_gt.ne').mpr
    ((interiorConformableDifferentiableAt_iff_differentiableAt ht₀_gt).mpr hdiff), ?_⟩
  rw [khalilConformableDeriv_eq_interior ht₀_gt.ne',
    khalilConformableDeriv_eq_interior ht₀_gt.ne',
    interiorConformableDeriv_eq_rpow_mul_deriv a α f ht₀_gt,
    interiorConformableDeriv_eq_rpow_mul_deriv a β f ht₀_gt,
    ← mul_assoc, ← Real.rpow_add ht₀_pos]
  congr 2
  ring

/-- **`Corollary 2.7` (derivative relation)**: for `α ∈ (0, 1]` and `t₀ ∈ (a, ∞)`,
`HasKhalilConformableDerivAt a α f f' t₀` holds if and only if `f` has ordinary derivative
`(t₀ - a) ^ (α - 1) * f'` at `t₀`. -/
theorem khalil_iff_hasDerivAt_interior {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) {f : ℝ → ℝ}
    {f' t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a) :
    HasKhalilConformableDerivAt a α f f' t₀ ↔ HasDerivAt f ((t₀ - a) ^ (α - 1) * f') t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  rw [hasKhalilConformableDerivAt_of_ne ht₀_gt.ne',
    hasInteriorConformableDerivAt_iff_hasDerivAt ht₀_gt]

/-- **`Corollary 2.7` (differentiability equivalence)**: for `α ∈ (0, 1]` (in particular
`α ∈ (0, 1)`) and `t₀ ∈ (a, ∞)`, `f` is `α`-conformably differentiable at `t₀` if and only if
`f` is ordinarily differentiable at `t₀`. -/
theorem khalil_differentiableAt_iff_interior {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) {f : ℝ → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a) :
    KhalilConformableDifferentiableAt a α f t₀ ↔ DifferentiableAt ℝ f t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  rw [khalilConformableDifferentiableAt_of_ne ht₀_gt.ne',
    interiorConformableDifferentiableAt_iff_differentiableAt ht₀_gt]

/-- **`Corollary 2.7` (explicit formula)**: for `α ∈ (0, 1]` (in particular `α ∈ (0, 1)`)
and `t₀ ∈ (a, ∞)`, `T_a^\alpha f(t₀) = (t₀ - a) ^ (1 - α) * deriv f t₀` without requiring prior
differentiability assumptions. -/
theorem khalil_eq_rpow_mul_deriv_interior {a α : ℝ} (_hα : α ∈ Set.Ioc 0 1) (f : ℝ → ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a) :
    khalilConformableDeriv a α f t₀ = (t₀ - a) ^ (1 - α) * deriv f t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  rw [khalilConformableDeriv_eq_interior ht₀_gt.ne',
    interiorConformableDeriv_eq_rpow_mul_deriv a α f ht₀_gt]

end InteriorCalculus

/-! ### 3. Right and Left Inverse Properties (`Propositions 2.9`–`2.11`) -/

section IntegralCalculus

private lemma intervalIntegrable_rpow_mul_of_continuousOn {a α t : ℝ} (hα : 0 < α)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici a)) (ht : a ≤ t) :
    IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * f s) MeasureTheory.volume a t := by
  have hr : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (α - 1)) MeasureTheory.volume a t := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a) (r := α - 1)
      (by linarith)).comp_sub_right a
    simpa [sub_add_cancel] using h0
  have hsub : Set.uIcc a t ⊆ Set.Ici a := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  exact IntervalIntegrable.mul_continuousOn hr (hf.mono hsub)

/-- For `α ∈ (0, 1]`, `f` continuous on `[a, ∞)`, and `t₀ ∈ (a, ∞)`, the improper left-sided
conformable integral `I_a^\alpha f(t₀)` exists and equals the proper interval integral
`∫ s in a..t₀, (s - a) ^ (α - 1) * f s`. -/
theorem hasConformableIntegral_of_continuousOn {a α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici a)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a) :
    HasConformableIntegral a α f (∫ s in a..t₀, (s - a) ^ (α - 1) * f s) t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  have hg_int : IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * f s) MeasureTheory.volume a t₀ :=
    intervalIntegrable_rpow_mul_of_continuousOn hα.1 hf ht₀_gt.le
  refine ⟨?_, ?_⟩
  · intro u hu
    refine IntervalIntegrable.mono_set hg_int ?_
    rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le ht₀_gt.le]
    exact Set.Icc_subset_Icc_left hu.1.le
  · have hg_on : IntegrableOn (fun s ↦ (s - a) ^ (α - 1) * f s) (Set.uIcc a t₀)
        MeasureTheory.volume := by
      rw [Set.uIcc_of_le ht₀_gt.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hg_int.1
    have hcont : ContinuousWithinAt
        (fun u ↦ ∫ s in a..u, (s - a) ^ (α - 1) * f s) (Set.uIcc a t₀) a :=
      (intervalIntegral.continuousOn_primitive_interval hg_on) a left_mem_uIcc
    have htend0 : Filter.Tendsto (fun u ↦ ∫ s in a..u, (s - a) ^ (α - 1) * f s) (𝓝[>] a) (𝓝 0) := by
      have hsub : 𝓝[>] a ≤ 𝓝[Set.uIcc a t₀] a := by
        refine nhdsWithin_le_iff.mpr ?_
        filter_upwards [Ioo_mem_nhdsGT ht₀_gt] with u hu
        rw [Set.uIcc_of_le ht₀_gt.le]
        exact ⟨hu.1.le, hu.2.le⟩
      simpa [intervalIntegral.integral_same] using hcont.tendsto.mono_left hsub
    have htend1 : Filter.Tendsto
        (fun u ↦ (∫ s in a..t₀, (s - a) ^ (α - 1) * f s) -
          (∫ s in a..u, (s - a) ^ (α - 1) * f s)) (𝓝[>] a)
        (𝓝 (∫ s in a..t₀, (s - a) ^ (α - 1) * f s)) := by
      simpa using tendsto_const_nhds.sub htend0
    refine htend1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_gt] with u hu
    have hsplit : (∫ s in a..u, (s - a) ^ (α - 1) * f s) +
        (∫ s in u..t₀, (s - a) ^ (α - 1) * f s) =
        ∫ s in a..t₀, (s - a) ^ (α - 1) * f s := by
      refine intervalIntegral.integral_add_adjacent_intervals
        (IntervalIntegrable.mono_set hg_int ?_) (IntervalIntegrable.mono_set hg_int ?_)
      · rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le ht₀_gt.le]
        exact Set.Icc_subset_Icc_right hu.2.le
      · rw [Set.uIcc_of_le hu.2.le, Set.uIcc_of_le ht₀_gt.le]
        exact Set.Icc_subset_Icc_left hu.1.le
    linarith

/-- **`Proposition 2.9`** (right-inverse property): for `α ∈ (0, 1]`, `f` continuous on
`[a, ∞)`, and `t₀ ∈ (a, ∞)`, `T_a^\alpha (I_a^\alpha f)(t₀) = f(t₀)`. -/
theorem khalil_conformableIntegral_right_inverse {a α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici a)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioi a) :
    HasConformableIntegral a α f (∫ s in a..t₀, (s - a) ^ (α - 1) * f s) t₀ ∧
      khalilConformableDeriv a α (conformableIntegral a α f) t₀ = f t₀ := by
  refine ⟨hasConformableIntegral_of_continuousOn hα hf ht₀, ?_⟩
  have ht₀_gt : a < t₀ := ht₀
  set c : ℝ := (a + t₀) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hct₀ : c < t₀ := by dsimp [c]; linarith
  let g : ℝ → ℝ := fun s ↦ (s - a) ^ (α - 1) * f s
  have hg_cont : ContinuousOn g (Set.Ici c) := by
    intro s hs
    have hsa : 0 < s - a := by linarith [show c ≤ s from hs, hac]
    exact ((continuousWithinAt_id.sub continuousWithinAt_const).rpow_const
      (Or.inl hsa.ne')).mul ((hf.mono (Set.Ici_subset_Ici.mpr hac.le)) s hs)
  have hg_int_ct₀ : IntervalIntegrable g MeasureTheory.volume c t₀ := by
    refine ContinuousOn.intervalIntegrable (hg_cont.mono ?_)
    rw [Set.uIcc_of_le hct₀.le]
    exact Set.Icc_subset_Ici_self
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t₀) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hg_cont.mono Set.Ioi_subset_Ici_self) t₀ hct₀
  have hg_cat : ContinuousAt g t₀ :=
    hg_cont.continuousAt (Ici_mem_nhds hct₀)
  have hderiv_ct : HasDerivAt (fun t ↦ ∫ s in c..t, g s) (g t₀) t₀ :=
    intervalIntegral.integral_hasDerivAt_right hg_int_ct₀ hg_meas hg_cat
  have hderiv_sum : HasDerivAt (fun t ↦ (∫ s in a..c, g s) + (∫ s in c..t, g s)) (g t₀) t₀ :=
    hderiv_ct.const_add _
  have hev : conformableIntegral a α f =ᶠ[𝓝 t₀]
      fun t ↦ (∫ s in a..c, g s) + (∫ s in c..t, g s) := by
    filter_upwards [Ioi_mem_nhds hct₀] with t ht
    have hat : a < t := hac.trans ht
    rw [(hasConformableIntegral_of_continuousOn hα hf hat).conformableIntegral]
    have hg_int_at : IntervalIntegrable g MeasureTheory.volume a t :=
      intervalIntegrable_rpow_mul_of_continuousOn hα.1 hf hat.le
    refine (intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.mono_set hg_int_at ?_) (IntervalIntegrable.mono_set hg_int_at ?_)).symm
    · rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le hat.le]
      exact Set.Icc_subset_Icc_right ht.le
    · rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hat.le]
      exact Set.Icc_subset_Icc_left hac.le
  have hderiv_I : HasDerivAt (conformableIntegral a α f) ((t₀ - a) ^ (α - 1) * f t₀) t₀ :=
    hderiv_sum.congr_of_eventuallyEq hev
  have hint_I : HasInteriorConformableDerivAt a α (conformableIntegral a α f) (f t₀) t₀ :=
    (hasInteriorConformableDerivAt_iff_hasDerivAt ht₀_gt).mpr hderiv_I
  rw [khalilConformableDeriv_eq_interior ht₀_gt.ne']
  exact hint_I.interiorConformableDeriv

/-- **`Proposition 2.10`** (improper integral characterization): for `α ∈ (0, 1)`,
`f ∈ C_a^\alpha((a, ∞), ℝ)`, `t₀ ∈ (a, ∞)`, local interval integrability of
`s ↦ (s - a) ^ (α - 1) * T_a^\alpha f(s)` on `(a, t₀]`, and `f(t) → L` as `t → a+`,
`HasConformableIntegral a α (khalilConformableDeriv a α f) (f t₀ - L) t₀` holds. -/
theorem hasConformableIntegral_khalil_deriv_of_tendsto {a α L t₀ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ} (hf : KhalilConformableDifferentiableOn a α f (Set.Ioi a))
    (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * khalilConformableDeriv a α f s)
        MeasureTheory.volume u t₀)
    (hlim : Filter.Tendsto f (𝓝[>] a) (𝓝 L)) :
    HasConformableIntegral a α (khalilConformableDeriv a α f) (f t₀ - L) t₀ := by
  have ht₀_gt : a < t₀ := ht₀
  have hα_ioc : α ∈ Set.Ioc 0 1 := Set.Ioo_subset_Ioc_self hα
  refine ⟨hint, ?_⟩
  have hlim_sub : Filter.Tendsto (fun u ↦ f t₀ - f u) (𝓝[>] a) (𝓝 (f t₀ - L)) :=
    tendsto_const_nhds.sub hlim
  refine hlim_sub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀_gt] with u hu
  have heq_on : Set.EqOn
      (fun s ↦ (s - a) ^ (α - 1) * khalilConformableDeriv a α f s) (deriv f) (Set.uIcc u t₀) := by
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le hu.2.le] at hs
    have hs_gt : a < s := hu.1.trans_le hs.1
    rw [khalil_eq_rpow_mul_deriv_interior hα_ioc f hs_gt, ← mul_assoc,
      ← Real.rpow_add (sub_pos.mpr hs_gt), show α - 1 + (1 - α) = 0 by ring,
      Real.rpow_zero, one_mul]
  have hint_u := hint u ⟨hu.1, hu.2.le⟩
  have hint_deriv : IntervalIntegrable (deriv f) MeasureTheory.volume u t₀ :=
    IntervalIntegrable.congr (fun s hs ↦ heq_on (Set.uIoc_subset_uIcc hs)) hint_u
  have hderiv_on : ∀ s ∈ Set.uIcc u t₀, HasDerivAt f (deriv f s) s := by
    intro s hs
    rw [Set.uIcc_of_le hu.2.le] at hs
    have hs_gt : a < s := hu.1.trans_le hs.1
    exact ((khalil_differentiableAt_iff_interior hα_ioc hs_gt).mp (hf s hs_gt)).hasDerivAt
  rw [intervalIntegral.integral_congr heq_on,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_deriv]

/-- **`Proposition 2.10`** (fundamental theorem of conformable calculus with right limit):
under the hypotheses of `hasConformableIntegral_khalil_deriv_of_tendsto`,
`I_a^\alpha (T_a^\alpha f)(t₀) = f(t₀) - L`. -/
theorem conformableIntegral_khalil_deriv_of_tendsto {a α L t₀ : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ} (hf : KhalilConformableDifferentiableOn a α f (Set.Ioi a))
    (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * khalilConformableDeriv a α f s)
        MeasureTheory.volume u t₀)
    (hlim : Filter.Tendsto f (𝓝[>] a) (𝓝 L)) :
    conformableIntegral a α (khalilConformableDeriv a α f) t₀ = f t₀ - L :=
  (hasConformableIntegral_khalil_deriv_of_tendsto hα hf ht₀ hint hlim).conformableIntegral

/-- **`Proposition 2.11`** (improper integral form when right-continuous at `a`):
for `α ∈ (0, 1)`, `f` right-continuous at `a`, `f ∈ C_a^\alpha((a, ∞), ℝ)`, `t₀ ∈ (a, ∞)`, and
local interval integrability on `(a, t₀]`,
`HasConformableIntegral a α (khalilConformableDeriv a α f) (f t₀ - f a) t₀`. -/
theorem hasConformableIntegral_khalil_deriv_of_continuousWithinAt {a α t₀ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Set.Ici a) a)
    (hf : KhalilConformableDifferentiableOn a α f (Set.Ioi a)) (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * khalilConformableDeriv a α f s)
        MeasureTheory.volume u t₀) :
    HasConformableIntegral a α (khalilConformableDeriv a α f) (f t₀ - f a) t₀ :=
  hasConformableIntegral_khalil_deriv_of_tendsto hα hf ht₀ hint
    (hc.tendsto.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self))

/-- **`Proposition 2.11`** (fundamental theorem of conformable calculus): for `α ∈ (0, 1)`,
`f` right-continuous at `a`, `f ∈ C_a^\alpha((a, ∞), ℝ)`, `t₀ ∈ (a, ∞)`, and local interval
integrability on `(a, t₀]`, `I_a^\alpha (T_a^\alpha f)(t₀) = f(t₀) - f(a)`. -/
theorem conformableIntegral_khalil_deriv_of_continuousWithinAt {a α t₀ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Set.Ici a) a)
    (hf : KhalilConformableDifferentiableOn a α f (Set.Ioi a)) (ht₀ : t₀ ∈ Set.Ioi a)
    (hint : ∀ u ∈ Set.Ioc a t₀,
      IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * khalilConformableDeriv a α f s)
        MeasureTheory.volume u t₀) :
    conformableIntegral a α (khalilConformableDeriv a α f) t₀ = f t₀ - f a :=
  (hasConformableIntegral_khalil_deriv_of_continuousWithinAt hα hc hf ht₀ hint).conformableIntegral

end IntegralCalculus

end Papers.arxiv_2409_02944
