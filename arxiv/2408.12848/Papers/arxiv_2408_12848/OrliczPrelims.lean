module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Raj Kumar Nayak, "Numerical
   Radius Inequalities via Orlicz function", arXiv:2408.12848v1, https://arxiv.org/abs/2408.12848.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.NumericalRange

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# Orlicz Functions and Operator-Inequality Preliminaries

This module formalizes Orlicz functions, sub-multiplicativity, concrete Orlicz function examples,
and the preliminary operator inequalities from Sections 1–2 of Pintu Bhunia and Raj Kumar Nayak,
*Numerical Radius Inequalities via Orlicz function* (`arXiv:2408.12848v1`).

## Main declarations

- `Papers.arxiv_2408_12848.OrliczFunction`,
  `Papers.arxiv_2408_12848.OrliczFunction.IsSubmultiplicative`: Orlicz functions
  $\phi : [0, \infty) \to [0, \infty)$ and sub-multiplicativity.
- `Papers.arxiv_2408_12848.OrliczFunction.inv`: the continuous strictly increasing inverse
  $\phi^{-1} : [0, \infty) \to [0, \infty)$ of an Orlicz function.
- `Papers.arxiv_2408_12848.OrliczFunction.rpow`, `Papers.arxiv_2408_12848.OrliczFunction.id`,
  `Papers.arxiv_2408_12848.OrliczFunction.expSubOne`,
  `Papers.arxiv_2408_12848.OrliczFunction.expSqSubOne`,
  `Papers.arxiv_2408_12848.OrliczFunction.rpowMulLogOneAdd`: concrete Orlicz functions.
- `Papers.arxiv_2408_12848.mccarthy_unit_vector`,
  `Papers.arxiv_2408_12848.norm_cfc_half_add_le`,
  `Papers.arxiv_2408_12848.norm_rpow_half_add_le`,
  `Papers.arxiv_2408_12848.kato_mixed_schwarz`,
  `Papers.arxiv_2408_12848.buzano_unit_vector`,
  `Papers.arxiv_2408_12848.operator_jensen_interval`,
  `Papers.arxiv_2408_12848.operator_jensen_nonneg`,
  `Papers.arxiv_2408_12848.refined_cauchy_schwarz`: preliminary operator and inner-product
  inequalities.
- `Papers.arxiv_2408_12848.re_inner_modulus_sq_eq_norm_sq`,
  `Papers.arxiv_2408_12848.re_inner_adjoint_modulus_sq_eq_norm_sq`,
  `Papers.arxiv_2408_12848.norm_inner_le_numericalRadius_of_unit`,
  `Papers.arxiv_2408_12848.re_inner_le_opNorm_of_unit`,
  `Papers.arxiv_2408_12848.cfc_orlicz_nonneg`: quadratic-form and unit-vector operator bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2408.12848v1`):
- Definition 1.1 & Example 1.2: `OrliczFunction`, `OrliczFunction.IsSubmultiplicative`,
  `OrliczFunction.rpow`, `OrliczFunction.expSubOne`, `OrliczFunction.expSqSubOne`,
  `OrliczFunction.rpowMulLogOneAdd`.
- Lemma 2.1: `mccarthy_unit_vector`.
- Lemma 2.2: `norm_cfc_half_add_le`, `norm_rpow_half_add_le`.
- Lemma 2.3: `kato_mixed_schwarz`.
- Lemma 2.4: `buzano_unit_vector`.
- Lemma 2.5: `operator_jensen_interval`, `operator_jensen_nonneg`.
- Lemma 2.6: `refined_cauchy_schwarz`.

## Formalization Notes

- Example 1.2(iii) states that $\phi(t) = t^p \log(1 + t)$ is an Orlicz function for all $p > 0$;
  convexity holds for all $p \ge 1$ (`OrliczFunction.rpowMulLogOneAdd`), whereas for $0 < p < 1$
  convexity fails on $[0, \infty)$.
-/

public section

open Filter Topology Set
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule NNReal

namespace Papers.arxiv_2408_12848

/-! ### Orlicz Functions and Their Inverses -/

/-- An Orlicz function $\phi : [0, \infty) \to [0, \infty)$ is a function that is continuous,
convex, and increasing on $[0, \infty)$ with $\phi(0) = 0$, $\phi(t) > 0$ for all $t > 0$,
and $\lim_{t \to \infty} \phi(t) = \infty$. -/
structure OrliczFunction where
  /-- Underlying real-valued function, evaluated on `[0, ∞)`. -/
  toFun : ℝ → ℝ
  /-- Continuity on `[0, ∞)`. -/
  continuousOn' : ContinuousOn toFun (Ici 0)
  /-- Convexity on `[0, ∞)`. -/
  convexOn' : ConvexOn ℝ (Ici 0) toFun
  /-- Monotonicity (non-decreasing) on `[0, ∞)`. -/
  monotoneOn' : MonotoneOn toFun (Ici 0)
  /-- Vanishing at zero: `φ(0) = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Strict positivity on `(0, ∞)`. -/
  pos_of_pos' : ∀ {t : ℝ}, 0 < t → 0 < toFun t
  /-- Unbounded growth as `t → ∞`. -/
  tendsto_atTop' : Tendsto toFun atTop atTop

namespace OrliczFunction

instance instCoeFun : CoeFun OrliczFunction (fun _ ↦ ℝ → ℝ) where
  coe φ := φ.toFun

@[ext]
theorem ext {φ ψ : OrliczFunction} (h : ∀ t, φ t = ψ t) : φ = ψ := by
  cases φ; cases ψ; congr 1; exact funext h

/-- `φ(0) = 0` for every Orlicz function `φ`. -/
@[simp]
theorem map_zero (φ : OrliczFunction) : φ 0 = 0 := φ.map_zero'

/-- Continuity of `φ` on `[0, ∞)`. -/
theorem continuousOn (φ : OrliczFunction) : ContinuousOn φ (Ici 0) := φ.continuousOn'

/-- Convexity of `φ` on `[0, ∞)`. -/
theorem convexOn (φ : OrliczFunction) : ConvexOn ℝ (Ici 0) φ := φ.convexOn'

/-- Monotonicity of `φ` on `[0, ∞)`. -/
theorem monotoneOn (φ : OrliczFunction) : MonotoneOn φ (Ici 0) := φ.monotoneOn'

/-- Strict positivity of `φ(t)` for `0 < t`. -/
theorem pos_of_pos (φ : OrliczFunction) {t : ℝ} (ht : 0 < t) : 0 < φ t := φ.pos_of_pos' ht

/-- `φ(t) → ∞` as `t → ∞`. -/
theorem tendsto_atTop (φ : OrliczFunction) : Tendsto φ atTop atTop := φ.tendsto_atTop'

/-- Nonnegativity of `φ(t)` for `0 ≤ t`. -/
theorem nonneg (φ : OrliczFunction) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact (φ.pos_of_pos hpos).le

/-- Monotone inequality `φ(s) ≤ φ(t)` for `0 ≤ s ≤ t`. -/
theorem le_of_le (φ : OrliczFunction) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : φ s ≤ φ t :=
  φ.monotoneOn hs (hs.trans hst) hst

/-- Every Orlicz function is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn (φ : OrliczFunction) : StrictMonoOn φ (Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [φ.map_zero]; exact φ.pos_of_pos hst
  · have ht_pos : 0 < t := hs_pos.trans hst
    set a : ℝ := s / t
    set b : ℝ := 1 - a
    have ha : 0 ≤ a := div_nonneg hs_pos.le ht_pos.le
    have ha1 : a < 1 := (div_lt_one ht_pos).mpr hst
    have hb : 0 ≤ b := sub_nonneg.mpr ha1.le
    have hab : a + b = 1 := add_sub_cancel a 1
    have hs_eq : a * t + b * 0 = s := by
      dsimp only [a]; rw [mul_zero, add_zero, div_mul_cancel₀ s ht_pos.ne']
    have hconv := φ.convexOn.2 (mem_Ici.mpr ht_pos.le) (mem_Ici.mpr le_rfl) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [hs_eq, φ.map_zero, mul_zero, add_zero] at hconv
    exact hconv.trans_lt (mul_lt_of_lt_one_left (φ.pos_of_pos ht_pos) ha1)

/-- Strict monotonicity inequality `φ(s) < φ(t)` for `0 ≤ s < t`. -/
theorem lt_of_lt (φ : OrliczFunction) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : φ s < φ t :=
  φ.strictMonoOn hs (hs.trans hst.le) hst

/-- Convex combination inequality for `φ` on `[0, ∞)`. -/
theorem map_convex_le (φ : OrliczFunction) {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * s + b * t) ≤ a * φ s + b * φ t := by
  simpa only [smul_eq_mul] using φ.convexOn.2 hs ht ha hb hab

/-- Midpoint convexity inequality `φ((s + t) / 2) ≤ (φ(s) + φ(t)) / 2` for `0 ≤ s, t`. -/
theorem map_midpoint_le (φ : OrliczFunction) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ ((s + t) / 2) ≤ (φ s + φ t) / 2 := by
  have h := φ.map_convex_le hs ht (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h1 : (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * t = (s + t) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * φ s + (1 / 2 : ℝ) * φ t = (φ s + φ t) / 2 := by ring
  rw [h1, h2] at h
  exact h

/-- Surjectivity onto `[0, ∞)`: every `y ≥ 0` is attained at a unique `x ≥ 0`. -/
theorem exists_unique_of_nonneg (φ : OrliczFunction) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ φ x = y := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (φ.tendsto_atTop.eventually_ge_atTop y)
  set R : ℝ := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  have hMR : M ≤ R := le_max_left M 0
  have hy_mem : y ∈ Icc (φ 0) (φ R) := ⟨by rw [φ.map_zero]; exact hy, hM R hMR⟩
  have hcont : ContinuousOn φ (Icc 0 R) := φ.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨x, hx_mem, hxy⟩ := intermediate_value_Icc hR0 hcont hy_mem
  refine ⟨x, ⟨hx_mem.1, hxy⟩, fun x' ⟨hx'0, hx'y⟩ ↦ ?_⟩
  exact φ.strictMonoOn.injOn hx'0 hx_mem.1 (hx'y.trans hxy.symm)

/-- The inverse function $\phi^{-1} : [0, \infty) \to [0, \infty)$ of an Orlicz function $\phi$
(extended by `0` for negative inputs). -/
noncomputable def inv (φ : OrliczFunction) (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (φ.exists_unique_of_nonneg hy).exists else 0

/-- For `y ≥ 0`, `0 ≤ φ.inv y`. -/
theorem inv_nonneg (φ : OrliczFunction) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ φ.inv y := by
  dsimp only [inv]
  split_ifs
  exact (Classical.choose_spec (φ.exists_unique_of_nonneg hy).exists).1

/-- For `y ≥ 0`, `φ (φ.inv y) = y`. -/
@[simp]
theorem apply_inv (φ : OrliczFunction) {y : ℝ} (hy : 0 ≤ y) : φ (φ.inv y) = y := by
  dsimp only [inv]
  split_ifs
  exact (Classical.choose_spec (φ.exists_unique_of_nonneg hy).exists).2

/-- For `x ≥ 0`, `φ.inv (φ x) = x`. -/
@[simp]
theorem inv_apply (φ : OrliczFunction) {x : ℝ} (hx : 0 ≤ x) : φ.inv (φ x) = x := by
  have hy : 0 ≤ φ x := φ.nonneg hx
  exact (φ.exists_unique_of_nonneg hy).unique ⟨φ.inv_nonneg hy, φ.apply_inv hy⟩ ⟨hx, rfl⟩

/-- `φ.inv 0 = 0`. -/
@[simp]
theorem inv_zero (φ : OrliczFunction) : φ.inv 0 = 0 := by
  simpa using φ.inv_apply le_rfl

/-- Equivalence `φ x ≤ y ↔ x ≤ φ.inv y` for `0 ≤ x` and `0 ≤ y`. -/
theorem le_inv_iff (φ : OrliczFunction) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ φ.inv y ↔ φ x ≤ y := by
  constructor
  · intro h
    calc φ x ≤ φ (φ.inv y) := φ.le_of_le hx h
      _ = y := φ.apply_inv hy
  · intro h
    by_contra! hlt
    have := φ.lt_of_lt (φ.inv_nonneg hy) hlt
    rw [φ.apply_inv hy] at this
    linarith

/-- Monotonicity of `φ.inv` on `[0, ∞)`. -/
theorem inv_le_of_le (φ : OrliczFunction) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    φ.inv y₁ ≤ φ.inv y₂ :=
  (φ.le_inv_iff (φ.inv_nonneg hy₁) (hy₁.trans hy)).mpr ((φ.apply_inv hy₁).le.trans hy)

/-- An Orlicz function `φ` is *sub-multiplicative* if `φ(t₁ * t₂) ≤ φ(t₁) * φ(t₂)` for all
`t₁, t₂ ≥ 0`. -/
@[expose] def IsSubmultiplicative (φ : OrliczFunction) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → φ (t₁ * t₂) ≤ φ t₁ * φ t₂

/-- Definitional equality for `OrliczFunction.IsSubmultiplicative`. -/
theorem isSubmultiplicative_def (φ : OrliczFunction) :
    φ.IsSubmultiplicative = ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → 0 ≤ t₂ → φ (t₁ * t₂) ≤ φ t₁ * φ t₂ := by
  rfl

/-! ### Concrete Orlicz Functions (Example 1.2) -/

/-- The power Orlicz function `φ(t) = t ^ p` for `p ≥ 1`. -/
noncomputable def rpow (p : ℝ) (hp : 1 ≤ p) : OrliczFunction where
  toFun t := t ^ p
  continuousOn' := (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn
  convexOn' := convexOn_rpow hp
  monotoneOn' := fun _ hs _ _ hst ↦ Real.rpow_le_rpow hs hst (zero_le_one.trans hp)
  map_zero' := Real.zero_rpow (zero_lt_one.trans_le hp).ne'
  pos_of_pos' ht := Real.rpow_pos_of_pos ht p
  tendsto_atTop' := tendsto_rpow_atTop (zero_lt_one.trans_le hp)

@[simp]
theorem rpow_apply (p : ℝ) (hp : 1 ≤ p) (t : ℝ) : rpow p hp t = t ^ p := by rfl

theorem coe_rpow (p : ℝ) (hp : 1 ≤ p) : (⇑(rpow p hp) : ℝ → ℝ) = fun t ↦ t ^ p := by rfl

/-- The power Orlicz function `t ↦ t ^ p` (`p ≥ 1`) is sub-multiplicative. -/
theorem isSubmultiplicative_rpow (p : ℝ) (hp : 1 ≤ p) : (rpow p hp).IsSubmultiplicative := by
  intro t₁ t₂ ht₁ ht₂
  simp only [rpow_apply, Real.mul_rpow ht₁ ht₂, le_refl]

/-- The identity Orlicz function `φ(t) = t`. -/
noncomputable def id : OrliczFunction where
  toFun t := t
  continuousOn' := continuous_id.continuousOn
  convexOn' := convexOn_id (convex_Ici 0)
  monotoneOn' := monotoneOn_id
  map_zero' := rfl
  pos_of_pos' ht := ht
  tendsto_atTop' := tendsto_id

@[simp]
theorem id_apply (t : ℝ) : id t = t := by rfl

theorem coe_id : (⇑id : ℝ → ℝ) = _root_.id := by rfl

/-- The identity Orlicz function `t ↦ t` is sub-multiplicative. -/
theorem isSubmultiplicative_id : id.IsSubmultiplicative := fun _ _ _ _ ↦ le_rfl

/-- The exponential Orlicz function `φ(t) = exp t - 1`. -/
noncomputable def expSubOne : OrliczFunction where
  toFun t := Real.exp t - 1
  continuousOn' := (Real.continuous_exp.sub continuous_const).continuousOn
  convexOn' := (convexOn_exp.subset (subset_univ _) (convex_Ici 0)).add_const (-1)
  monotoneOn' := fun _ _ _ _ hst ↦ sub_le_sub_right (Real.exp_le_exp.mpr hst) 1
  map_zero' := by simp
  pos_of_pos' ht := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  tendsto_atTop' := Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds

@[simp]
theorem expSubOne_apply (t : ℝ) : expSubOne t = Real.exp t - 1 := by rfl

/-- Explicit inverse formula `(expSubOne.inv y) = Real.log (y + 1)` for `y ≥ 0`. -/
@[simp]
theorem expSubOne_inv_eq {y : ℝ} (hy : 0 ≤ y) : expSubOne.inv y = Real.log (y + 1) := by
  refine (expSubOne.exists_unique_of_nonneg hy).unique
    ⟨expSubOne.inv_nonneg hy, expSubOne.apply_inv hy⟩ ⟨Real.log_nonneg (by linarith), ?_⟩
  simp only [expSubOne_apply, Real.exp_log (by linarith : 0 < y + 1), add_sub_cancel_right]

/-- The quadratic exponential Orlicz function `φ(t) = exp (t ^ 2) - 1`. -/
noncomputable def expSqSubOne : OrliczFunction where
  toFun t := Real.exp (t ^ 2) - 1
  continuousOn' := by fun_prop
  convexOn' := by
    refine convexOn_of_deriv2_nonneg (f := fun t : ℝ ↦ Real.exp (t ^ 2) - 1)
      (convex_Ici 0) (by fun_prop) (by fun_prop) ?_ ?_
    · have hd1 : deriv (fun x : ℝ ↦ Real.exp (x ^ 2) - 1) =
          fun x : ℝ ↦ 2 * x * Real.exp (x ^ 2) := by
        ext x
        have h : HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 2) - 1) (2 * x * Real.exp (x ^ 2)) x := by
          convert (((hasDerivAt_pow 2 x).exp).sub_const 1) using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
        exact h.deriv
      rw [hd1]
      fun_prop
    · rw [interior_Ici]
      intro t ht
      simp only [mem_Ioi] at ht
      have hd1_eq : EqOn (deriv (fun x : ℝ ↦ Real.exp (x ^ 2) - 1))
          (fun x : ℝ ↦ 2 * x * Real.exp (x ^ 2)) (Ioi 0) := by
        intro x _
        have h : HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 2) - 1) (2 * x * Real.exp (x ^ 2)) x := by
          convert (((hasDerivAt_pow 2 x).exp).sub_const 1) using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
        exact h.deriv
      rw [Function.iterate_succ_apply', Function.iterate_one,
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hd1_eq).deriv_eq]
      have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.exp (x ^ 2))
          ((2 + 4 * t ^ 2) * Real.exp (t ^ 2)) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2)) (2 * t * Real.exp (t ^ 2)) t := by
          convert (hasDerivAt_pow 2 t).exp using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
        convert h1.mul h2 using 1; ring
      rw [hd2.deriv]
      positivity
  monotoneOn' := fun _ hs _ _ hst ↦
    sub_le_sub_right (Real.exp_le_exp.mpr (pow_le_pow_left₀ hs hst 2)) 1
  map_zero' := by simp
  pos_of_pos' ht := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sq_pos_of_pos ht))
  tendsto_atTop' :=
    (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num))).atTop_add tendsto_const_nhds

@[simp]
theorem expSqSubOne_apply (t : ℝ) : expSqSubOne t = Real.exp (t ^ 2) - 1 := by rfl

/-- Explicit inverse formula `(expSqSubOne.inv y) = √(Real.log (y + 1))` for `y ≥ 0`. -/
@[simp]
theorem expSqSubOne_inv_eq {y : ℝ} (hy : 0 ≤ y) :
    expSqSubOne.inv y = √(Real.log (y + 1)) := by
  have hlog : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
  refine (expSqSubOne.exists_unique_of_nonneg hy).unique
    ⟨expSqSubOne.inv_nonneg hy, expSqSubOne.apply_inv hy⟩ ⟨Real.sqrt_nonneg _, ?_⟩
  simp only [expSqSubOne_apply, Real.sq_sqrt hlog, Real.exp_log (by linarith : 0 < y + 1),
    add_sub_cancel_right]

/-- The mixed power-logarithmic Orlicz function `φ(t) = t ^ p * Real.log (1 + t)` for `p ≥ 1`. -/
noncomputable def rpowMulLogOneAdd (p : ℝ) (hp : 1 ≤ p) : OrliczFunction where
  toFun t := t ^ p * Real.log (1 + t)
  continuousOn' := by
    refine (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn.mul ?_
    refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
    intro t ht; simp only [mem_Ici] at ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
  convexOn' := by
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hd1_eq : EqOn (deriv (fun x : ℝ ↦ x ^ p * Real.log (1 + x)))
        (fun x : ℝ ↦ p * x ^ (p - 1) * Real.log (1 + x) + x ^ p * (1 + x)⁻¹) (Ioi 0) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have h1x : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ p * Real.log (1 + z))
          (p * x ^ (p - 1) * Real.log (1 + x) + x ^ p * (1 + x)⁻¹) x := by
        convert (((hasDerivAt_id x).rpow_const (p := p) (Or.inl hx.ne')).mul
          ((Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add 1))) using 1
        · funext z; simp
        · simp only [id_eq, Function.comp_apply]; ring
      exact hd1.deriv
    refine convexOn_of_deriv2_nonneg (f := fun t : ℝ ↦ t ^ p * Real.log (1 + t))
      (convex_Ici 0) ?_ ?_ ?_ ?_
    · refine (Real.continuous_rpow_const hp_pos.le).continuousOn.mul ?_
      refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
      intro t ht; simp only [mem_Ici] at ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · rw [interior_Ici]
      intro t ht
      simp only [mem_Ioi] at ht
      have h1t : 0 < 1 + t := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p * Real.log (1 + x))
          (p * t ^ (p - 1) * Real.log (1 + t) + t ^ p * (1 + t)⁻¹) t := by
        convert (((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')).mul
          ((Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_add 1))) using 1
        · funext z; simp
        · simp only [id_eq, Function.comp_apply]; ring
      exact hd1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      refine DifferentiableOn.congr ?_ hd1_eq
      intro t ht
      simp only [mem_Ioi] at ht
      have h1t : 0 < 1 + t := by linarith
      have hd2 : HasDerivAt
          (fun x : ℝ ↦ p * x ^ (p - 1) * Real.log (1 + x) + x ^ p * (1 + x)⁻¹)
          ((p * ((p - 1) * t ^ (p - 1 - 1)) * Real.log (1 + t) +
              (p * t ^ (p - 1)) * (1 + t)⁻¹) +
            (p * t ^ (p - 1) * (1 + t)⁻¹ + t ^ p * (-((1 + t) ^ 2)⁻¹))) t := by
        have hterm1 :=
          ((((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p).mul
            ((Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_add 1)))
        have hinv : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-((1 + t) ^ 2)⁻¹) t := by
          convert ((hasDerivAt_id t).const_add 1).inv h1t.ne' using 1
          · rfl
          · simp only [id_eq]; ring
        have hterm2 := ((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')).mul hinv
        convert hterm1.add hterm2 using 1
        · funext z; simp
        · simp only [id_eq, Function.comp_apply]; ring
      exact hd2.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      simp only [mem_Ioi] at ht
      have h1t : 0 < 1 + t := by linarith
      rw [Function.iterate_succ_apply', Function.iterate_one,
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hd1_eq).deriv_eq]
      have hd2 : HasDerivAt
          (fun x : ℝ ↦ p * x ^ (p - 1) * Real.log (1 + x) + x ^ p * (1 + x)⁻¹)
          ((p * ((p - 1) * t ^ (p - 1 - 1)) * Real.log (1 + t) +
              (p * t ^ (p - 1)) * (1 + t)⁻¹) +
            (p * t ^ (p - 1) * (1 + t)⁻¹ + t ^ p * (-((1 + t) ^ 2)⁻¹))) t := by
        have hterm1 :=
          ((((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p).mul
            ((Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_add 1)))
        have hinv : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-((1 + t) ^ 2)⁻¹) t := by
          convert ((hasDerivAt_id t).const_add 1).inv h1t.ne' using 1
          · rfl
          · simp only [id_eq]; ring
        have hterm2 := ((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')).mul hinv
        convert hterm1.add hterm2 using 1
        · funext z; simp
        · simp only [id_eq, Function.comp_apply]; ring
      rw [hd2.deriv]
      have htp_eq : t ^ p = t ^ (p - 1) * t := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      have h1 : 0 ≤ p * ((p - 1) * t ^ (p - 1 - 1)) * Real.log (1 + t) :=
        mul_nonneg
          (mul_nonneg hp_pos.le (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg ht.le _)))
          (Real.log_nonneg (by linarith))
      have h2 : 0 ≤ (p * t ^ (p - 1)) * (1 + t)⁻¹ := by positivity
      have h3 : 0 ≤ p * t ^ (p - 1) * (1 + t)⁻¹ + t ^ p * (-((1 + t) ^ 2)⁻¹) := by
        rw [htp_eq, ← inv_pow]
        have hrew : p * t ^ (p - 1) * (1 + t)⁻¹ + t ^ (p - 1) * t * (-((1 + t)⁻¹ ^ 2)) =
            t ^ (p - 1) * (1 + t)⁻¹ * (p - t * (1 + t)⁻¹) := by ring
        rw [hrew]
        refine mul_nonneg (by positivity) ?_
        have hlt1 : t * (1 + t)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ h1t]; linarith
        linarith
      linarith
  monotoneOn' := by
    intro s hs t ht hst
    simp only [mem_Ici] at hs ht
    exact mul_le_mul (Real.rpow_le_rpow hs hst (zero_le_one.trans hp))
      (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (Real.rpow_nonneg ht p)
  map_zero' := by simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  pos_of_pos' ht :=
    mul_pos (Real.rpow_pos_of_pos ht p) (Real.log_pos (by linarith))
  tendsto_atTop' := Tendsto.atTop_mul_atTop₀ (tendsto_rpow_atTop (zero_lt_one.trans_le hp))
    (Real.tendsto_log_atTop.comp
      (Filter.Tendsto.add_atTop (tendsto_const_nhds (x := (1 : ℝ))) tendsto_id))

@[simp]
theorem rpowMulLogOneAdd_apply (p : ℝ) (hp : 1 ≤ p) (t : ℝ) :
    rpowMulLogOneAdd p hp t = t ^ p * Real.log (1 + t) := by rfl

end OrliczFunction

/-! ### Preliminary Operator Inequalities (Lemmas 2.1–2.6) -/

section PreliminaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Lemma 2.1 (McCarthy's inequality)**: for every positive bounded operator `0 ≤ T` on a
complex Hilbert space, unit vector `‖x‖ = 1`, and real exponent `1 ≤ r`,
`(RCLike.re ⟪x, T x⟫_ℂ) ^ r ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ`. -/
theorem mccarthy_unit_vector [CompleteSpace E] {T : E →L[ℂ] E} (hT : 0 ≤ T) {r : ℝ} (hr : 1 ≤ r)
    {x : E} (hx : ‖x‖ = 1) :
    (RCLike.re ⟪x, T x⟫_ℂ) ^ r ≤ RCLike.re ⟪x, (T ^ r) x⟫_ℂ :=
  ContinuousLinearMap.re_inner_rpow_le hT hr hx

/-- **Lemma 2.3 (Kato's generalized mixed Schwarz inequality)**: for continuous functions
`ψ, η : ℝ → ℝ` on `[0, ∞)` satisfying `ψ t * η t = t` for all `t ≥ 0`, every bounded operator
`T : E →L[ℂ] E` and all `x, y : E` satisfy
`‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc ψ T.modulus x‖ * ‖cfc η (T†).modulus y‖`. -/
theorem kato_mixed_schwarz [CompleteSpace E] (T : E →L[ℂ] E) {ψ η : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Ici 0)) (hη : ContinuousOn η (Ici 0))
    (hψη : ∀ t ≥ 0, ψ t * η t = t) (x y : E) :
    ‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc ψ T.modulus x‖ * ‖cfc η (T†).modulus y‖ :=
  ContinuousLinearMap.norm_inner_le_norm_cfc_modulus_mul T hψ hη hψη x y

/-- **Lemma 2.4 (Buzano's inequality)**: for all `x, y, e : E` with `‖e‖ = 1`,
`‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_ℂ‖) / 2`. -/
theorem buzano_unit_vector (x y e : E) (he : ‖e‖ = 1) :
    ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_ℂ‖) / 2 := by
  simpa [he] using InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) x y e

/-- **Lemma 2.6 (Nayak's refined Cauchy–Schwarz inequality)**: for any function `f : ℝ → ℝ`
taking non-negative values on `(0, 1)`, any `t ∈ (0, 1)`, and any `x, y : E`,
`‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 + (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖`
and this bound is at most `‖x‖ ^ 2 * ‖y‖ ^ 2`. -/
theorem refined_cauchy_schwarz {f : ℝ → ℝ} (hf : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x y : E) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤
      (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
        (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ ∧
    (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 +
        (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hft : 0 ≤ f t := hf t ht
  have hden : 0 < 1 + f t := by linarith
  have hcs : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hcs_sq : ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ ‖⟪x, y⟫_ℂ‖ * (‖x‖ * ‖y‖) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
  have hcs_sq2 : ‖⟪x, y⟫_ℂ‖ * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    calc ‖⟪x, y⟫_ℂ‖ * (‖x‖ * ‖y‖) ≤ (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
  have hw_sum : f t / (1 + f t) + 1 / (1 + f t) = 1 := by
    rw [← add_div, add_comm, div_self hden.ne']
  constructor
  · have h1 : ‖⟪x, y⟫_ℂ‖ ^ 2 =
        (f t / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 + (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 := by
      calc ‖⟪x, y⟫_ℂ‖ ^ 2 = (f t / (1 + f t) + 1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 := by
            rw [hw_sum, one_mul]
        _ = (f t / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 + (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 := by ring
    rw [h1]
    have ht1 : (f t / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcs_sq.trans hcs_sq2) (div_nonneg hft hden.le)
    have ht2 : (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤
        (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ := by
      have : (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ =
          (1 / (1 + f t)) * (‖⟪x, y⟫_ℂ‖ * (‖x‖ * ‖y‖)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcs_sq (div_nonneg zero_le_one hden.le)
    linarith
  · have h2 : (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ ≤
        (1 / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      have : (1 / (1 + f t)) * ‖⟪x, y⟫_ℂ‖ * ‖x‖ * ‖y‖ =
          (1 / (1 + f t)) * (‖⟪x, y⟫_ℂ‖ * (‖x‖ * ‖y‖)) := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs_sq2 (div_nonneg zero_le_one hden.le)
    have hsum_eq :
        (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 + (1 / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 =
          ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      calc (f t / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2 + (1 / (1 + f t)) * ‖x‖ ^ 2 * ‖y‖ ^ 2
          = (f t / (1 + f t) + 1 / (1 + f t)) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
        _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by rw [hw_sum, one_mul]
    linarith

section OperatorJensen

private lemma re_inner_real_smul_right_cplx (a : ℝ) (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, (a • T) x⟫_ℂ = a * RCLike.re ⟪x, T x⟫_ℂ := by
  rw [← Complex.coe_smul, smul_apply, inner_smul_right,
    RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]

variable [CompleteSpace E]

private lemma cfc_affine_selfAdjoint {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (a b : ℝ) :
    cfc (fun t : ℝ ↦ a + b * t) T = a • (1 : E →L[ℂ] E) + b • T := by
  rw [cfc_const_add a (fun t : ℝ ↦ b * t) T (by fun_prop) hT, cfc_const_mul_id b T hT,
    Algebra.algebraMap_eq_smul_one]

private lemma apply_eq_smul_of_le_and_re_inner_eq {T : E →L[ℂ] E}
    {a : ℝ} (ha : a • (1 : E →L[ℂ] E) ≤ T) {x : E} (hx : ‖x‖ = 1)
    (heq : RCLike.re ⟪x, T x⟫_ℂ = a) :
    T x = (a : ℂ) • x := by
  set P : E →L[ℂ] E := T - a • (1 : E →L[ℂ] E)
  have hP : 0 ≤ P := sub_nonneg.mpr ha
  have hPsa : IsSelfAdjoint P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hPxx : RCLike.re ⟪x, P x⟫_ℂ = 0 := by
    rw [sub_apply, inner_sub_right, map_sub, re_inner_real_smul_right_cplx,
      one_apply_eq_self, inner_self_eq_norm_sq, hx, one_pow, mul_one, heq, sub_self]
  set S : E →L[ℂ] E := CFC.sqrt P
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg P).isSelfAdjoint
  have hS_sq : S ∘L S = P := CFC.sqrt_mul_sqrt_self P hP
  have hSx_norm_sq : ‖S x‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hS_sa.isSymmetric.apply_clm,
      ← ContinuousLinearMap.comp_apply (f := S), hS_sq, hPsa.isSymmetric.apply_clm, hPxx]
  have hSx : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hSx_norm_sq)
  have hPx : P x = 0 := by
    rw [← hS_sq, ContinuousLinearMap.comp_apply, hSx, map_zero]
  have hsub0 : T x - (a : ℂ) • x = 0 := by
    simpa [P, ← Complex.coe_smul] using hPx
  exact sub_eq_zero.mp hsub0

private lemma cfc_apply_eq_smul_of_apply_eq_smul {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (spectrum ℝ T)) {a : ℝ} {x : E} (hx : x ≠ 0)
    (hTx : T x = (a : ℂ) • x) :
    cfc h T x = (h a : ℂ) • x := by
  have ha_spec : a ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hsub : (algebraMap ℝ (E →L[ℂ] E) a - T) x = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        ← Complex.coe_smul, hTx, sub_self]
    have hux : u.val x = 0 := by rw [hu, hsub]
    have hid : u.inv (u.val x) = x := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, u.inv_val,
        one_apply_eq_self]
    exact hx (hid.symm.trans (by rw [hux, map_zero]))
  have hsub_eq : cfc h T - h a • (1 : E →L[ℂ] E) = cfc (fun t : ℝ ↦ h t - h a) T := by
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const (h a) T hT,
      ← cfc_sub h (fun _ : ℝ ↦ h a) T hh continuousOn_const]
  suffices hzero : cfc (fun t : ℝ ↦ h t - h a) T x = 0 by
    rw [← sub_eq_zero]
    have : (cfc h T - h a • (1 : E →L[ℂ] E)) x = 0 := by rwa [hsub_eq]
    simpa [← Complex.coe_smul] using this
  let fS : C((spectrum ℝ T : Set ℝ), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hh⟩
  obtain ⟨g, hg⟩ := fS.exists_restrict_eq (spectrum.isClosed T)
  have hg_eq : ∀ r ∈ spectrum ℝ T, g r = h r := fun r hr ↦
    congrFun (congrArg DFunLike.coe hg) ⟨r, hr⟩
  rw [cfc_congr (g := fun r ↦ g r - g a) fun r hr ↦ by
    dsimp only; rw [hg_eq r hr, hg_eq a ha_spec]]
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  have hspec_bdd : spectrum ℝ T ⊆ Icc (-(‖T‖ + 1)) (‖T‖ + 1) := fun r hr ↦
    abs_le.mp <| (by simpa [Real.norm_eq_abs] using
      IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T hr hT : |r| ≤ ‖T‖).trans
        (le_add_of_nonneg_right zero_le_one)
  set δ : ℝ := ε / (2 * (‖x‖ + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(‖T‖ + 1)) (‖T‖ + 1) g
    g.continuous.continuousOn δ (div_pos hε (by positivity))
  set q : Polynomial ℝ := p - Polynomial.C (p.eval a)
  have hnorm_diff : ‖cfc (fun r ↦ g r - g a) T - Polynomial.aeval T q‖ ≤ 2 * δ := by
    rw [← cfc_polynomial q T hT,
      ← cfc_sub (fun r ↦ g r - g a) (fun r ↦ q.eval r) T
        (g.continuous.sub continuous_const).continuousOn q.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun r hr ↦ ?_
    have hpa : |p.eval a - g a| < δ := hp a (hspec_bdd ha_spec)
    have hpr : |p.eval r - g r| < δ := hp r (hspec_bdd hr)
    rw [Real.norm_eq_abs, show g r - g a - q.eval r =
      (p.eval a - g a) - (p.eval r - g r) by simp [q]; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hpoly_x : Polynomial.aeval T q x = 0 := by
    have hTpow : ∀ k : ℕ, (T ^ k) x = ((a : ℂ) ^ k) • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
          map_smul, hTx, smul_smul, ← pow_succ]
    have haeval : Polynomial.aeval T p x = ((p.eval a : ℝ) : ℂ) • x := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, sum_apply,
        Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hTpow k, smul_apply, one_apply_eq_self,
        ← Complex.coe_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    simp [q, haeval, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  calc ‖cfc (fun r ↦ g r - g a) T x‖
      = ‖(cfc (fun r ↦ g r - g a) T - Polynomial.aeval T q) x‖ := by
        rw [sub_apply, hpoly_x, sub_zero]
    _ ≤ ‖cfc (fun r ↦ g r - g a) T - Polynomial.aeval T q‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * δ * ‖x‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg x)
    _ ≤ 2 * (‖x‖ + 1) * δ := by
        nlinarith [div_pos hε (show 0 < 2 * (‖x‖ + 1) by positivity)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Lemma 2.5 (Operator Jensen's inequality on an interval)**: let `T : E →L[ℂ] E` be a
self-adjoint bounded operator on a complex Hilbert space with `spectrum ℝ T ⊆ J` for a convex set
`J : Set ℝ`, let `h : ℝ → ℝ` be convex on `J` and continuous on `spectrum ℝ T`, and let
`x : E` be a unit vector (`‖x‖ = 1`).
Then `h (RCLike.re ⟪x, T x⟫_ℂ) ≤ RCLike.re ⟪x, cfc h T x⟫_ℂ`. -/
theorem operator_jensen_interval {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) {J : Set ℝ}
    (hJ : Convex ℝ J) (hspec : spectrum ℝ T ⊆ J) {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ J h)
    (hh_cont : ContinuousOn h (spectrum ℝ T)) {x : E} (hx : ‖x‖ = 1) :
    h (RCLike.re ⟪x, T x⟫_ℂ) ≤ RCLike.re ⟪x, cfc h T x⟫_ℂ := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have : Nontrivial E := ⟨⟨x, 0, hx_ne⟩⟩
  have hspec_ne : (spectrum ℝ T).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (1 : E →L[ℂ] E) = 0 := by
      rw [← cfc_one ℝ T hT, ← cfc_zero ℝ T]
      exact cfc_congr fun t ht ↦ by simp [hemp] at ht
    exact one_ne_zero h1
  have hspec_bdd : Bornology.IsBounded (spectrum ℝ T) := by
    refine Metric.isBounded_Icc (-‖T‖) ‖T‖ |>.subset fun r hr ↦ abs_le.mp ?_
    simpa [Real.norm_eq_abs] using
      IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T hr hT
  have hspec_comp : IsCompact (spectrum ℝ T) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨spectrum.isClosed T, hspec_bdd⟩
  set a : ℝ := sInf (spectrum ℝ T)
  set b : ℝ := sSup (spectrum ℝ T)
  have ha_mem : a ∈ spectrum ℝ T := hspec_comp.sInf_mem hspec_ne
  have hb_mem : b ∈ spectrum ℝ T := hspec_comp.sSup_mem hspec_ne
  have ha_le_spec : ∀ t ∈ spectrum ℝ T, a ≤ t := fun _ ht ↦ csInf_le hspec_bdd.bddBelow ht
  have spec_le_hb : ∀ t ∈ spectrum ℝ T, t ≤ b := fun _ ht ↦ le_csSup hspec_bdd.bddAbove ht
  have ha_op : a • (1 : E →L[ℂ] E) ≤ T := by
    rw [← cfc_id' ℝ T hT, ← Algebra.algebraMap_eq_smul_one, ← cfc_const a T hT]
    exact cfc_mono ha_le_spec continuousOn_const continuousOn_id
  have hb_op : T ≤ b • (1 : E →L[ℂ] E) := by
    rw [← cfc_id' ℝ T hT, ← Algebra.algebraMap_eq_smul_one, ← cfc_const b T hT]
    exact cfc_mono spec_le_hb continuousOn_id continuousOn_const
  set c : ℝ := RCLike.re ⟪x, T x⟫_ℂ
  have hac : a ≤ c := by
    have hle := (ContinuousLinearMap.le_def.mp ha_op).re_inner_nonneg_right x
    rw [sub_apply, inner_sub_right, map_sub, re_inner_real_smul_right_cplx,
      one_apply_eq_self, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hle
    linarith
  have hcb : c ≤ b := by
    have hle := (ContinuousLinearMap.le_def.mp hb_op).re_inner_nonneg_right x
    rw [sub_apply, inner_sub_right, map_sub, re_inner_real_smul_right_cplx,
      one_apply_eq_self, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hle
    linarith
  have hc_mem : c ∈ J := hJ.ordConnected.out (hspec ha_mem) (hspec hb_mem) ⟨hac, hcb⟩
  by_cases hc_int : c ∈ interior J
  · set m : ℝ := sInf (slope h c '' {y ∈ J | c < y})
    have hbdd_below : BddBelow (slope h c '' {y ∈ J | c < y}) :=
      bddBelow_slope_lt_of_mem_interior hh_conv hc_int
    have hline : ∀ y ∈ J, h c + m * (y - c) ≤ h y := by
      intro y hy
      rcases lt_trichotomy y c with hlt | rfl | hgt
      · have hle_m : slope h c y ≤ m := by
          refine le_csInf ?_ ?_
          · obtain ⟨z, hcz, hzJ⟩ :=
              Filter.Eventually.exists_gt (mem_interior_iff_mem_nhds.mp hc_int)
            exact ⟨slope h c z, ⟨z, ⟨hzJ, hcz⟩, rfl⟩⟩
          · rintro _ ⟨z, ⟨hzJ, hcz⟩, rfl⟩
            exact hh_conv.slope_mono hc_mem ⟨hy, hlt.ne⟩ ⟨hzJ, hcz.ne'⟩ (hlt.trans hcz).le
        rw [slope_def_field] at hle_m
        have hneg : y - c < 0 := sub_neg.mpr hlt
        have hmul := mul_le_mul_of_nonpos_right hle_m hneg.le
        rw [div_mul_cancel₀ _ hneg.ne] at hmul
        linarith
      · simp
      · have hm_le : m ≤ slope h c y := csInf_le hbdd_below ⟨y, ⟨hy, hgt⟩, rfl⟩
        rw [slope_def_field] at hm_le
        have hpos : 0 < y - c := sub_pos.mpr hgt
        have hmul := mul_le_mul_of_nonneg_right hm_le hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
    have hop_le : (h c - m * c) • (1 : E →L[ℂ] E) + m • T ≤ cfc h T := by
      rw [← cfc_affine_selfAdjoint hT (h c - m * c) m]
      refine cfc_mono (fun t ht ↦ ?_) (by fun_prop) hh_cont
      linarith [hline t (hspec ht)]
    have hinner := (ContinuousLinearMap.le_def.mp hop_le).re_inner_nonneg_right x
    rw [sub_apply, add_apply, inner_sub_right,
      inner_add_right, map_sub, map_add, re_inner_real_smul_right_cplx,
      re_inner_real_smul_right_cplx, one_apply_eq_self,
      inner_self_eq_norm_sq, hx, one_pow, mul_one] at hinner
    dsimp only [c] at hinner ⊢
    linarith
  · have hcases : c = a ∨ c = b := by
      by_contra hne
      push Not at hne
      have hIoo_sub : Ioo a b ⊆ J := fun t ht ↦
        hJ.ordConnected.out (hspec ha_mem) (hspec hb_mem) ⟨ht.1.le, ht.2.le⟩
      exact hc_int (mem_interior.mpr ⟨Ioo a b, hIoo_sub, isOpen_Ioo,
        ⟨lt_of_le_of_ne hac hne.1.symm, lt_of_le_of_ne hcb hne.2⟩⟩)
    rcases hcases with hca | hcb'
    · have hTx : T x = (a : ℂ) • x :=
        apply_eq_smul_of_le_and_re_inner_eq ha_op hx hca
      have hcfc : cfc h T x = (h a : ℂ) • x :=
        cfc_apply_eq_smul_of_apply_eq_smul hT hh_cont hx_ne hTx
      rw [hca, hcfc, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.re_to_complex, Complex.ofReal_re]
    · have hneg_op : (-b) • (1 : E →L[ℂ] E) ≤ -T := by
        rw [neg_smul]; exact neg_le_neg hb_op
      have hneg_re : RCLike.re ⟪x, (-T) x⟫_ℂ = -b := by
        rw [neg_apply, inner_neg_right, map_neg, show RCLike.re ⟪x, T x⟫_ℂ = c from rfl, hcb']
      have hnegTx : (-T) x = ((-b : ℝ) : ℂ) • x :=
        apply_eq_smul_of_le_and_re_inner_eq hneg_op hx hneg_re
      have hTx : T x = (b : ℂ) • x := by
        have := congrArg Neg.neg hnegTx
        simpa [← Complex.coe_smul] using this
      have hcfc : cfc h T x = (h b : ℂ) • x :=
        cfc_apply_eq_smul_of_apply_eq_smul hT hh_cont hx_ne hTx
      rw [hcb', hcfc, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.re_to_complex, Complex.ofReal_re]

/-- **Lemma 2.5 (Positive-operator Jensen's inequality)**: for a positive operator `0 ≤ T`, a
convex function `h` on `[0, ∞)` continuous on `[0, ∞)`, and a unit vector `‖x‖ = 1`,
`h (RCLike.re ⟪x, T x⟫_ℂ) ≤ RCLike.re ⟪x, cfc h T x⟫_ℂ`. -/
theorem operator_jensen_nonneg {T : E →L[ℂ] E} (hT : 0 ≤ T) {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Ici 0) h) (hh_cont : ContinuousOn h (Ici 0)) {x : E} (hx : ‖x‖ = 1) :
    h (RCLike.re ⟪x, T x⟫_ℂ) ≤ RCLike.re ⟪x, cfc h T x⟫_ℂ := by
  have hTsa : IsSelfAdjoint T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hspec : spectrum ℝ T ⊆ Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hT hr
  exact operator_jensen_interval hTsa (convex_Ici 0) hspec hh_conv (hh_cont.mono hspec) hx

/-- **Lemma 2.2 (Aujla–Silva convex operator norm inequality)**: for a non-negative continuous
convex function `ψ` on `[0, ∞)` and positive operators `0 ≤ T, S`,
`‖cfc ψ ((1 / 2 : ℝ) • (T + S))‖ ≤ ‖(1 / 2 : ℝ) • (cfc ψ T + cfc ψ S)‖`. -/
theorem norm_cfc_half_add_le {ψ : ℝ → ℝ} (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t)
    (hψ_conv : ConvexOn ℝ (Ici 0) ψ) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T S : E →L[ℂ] E} (hT : 0 ≤ T) (hS : 0 ≤ S) :
    ‖cfc ψ ((1 / 2 : ℝ) • (T + S))‖ ≤ ‖(1 / 2 : ℝ) • (cfc ψ T + cfc ψ S)‖ := by
  set A : E →L[ℂ] E := (1 / 2 : ℝ) • (T + S)
  set B : E →L[ℂ] E := (1 / 2 : ℝ) • (cfc ψ T + cfc ψ S)
  have hA_nn : 0 ≤ A := smul_nonneg (by norm_num) (add_nonneg hT hS)
  have hψT_nn : 0 ≤ cfc ψ T :=
    cfc_nonneg fun t ht ↦ hψ_nn t (spectrum_nonneg_of_nonneg hT ht)
  have hψS_nn : 0 ≤ cfc ψ S :=
    cfc_nonneg fun t ht ↦ hψ_nn t (spectrum_nonneg_of_nonneg hS ht)
  have hB_nn : 0 ≤ B := smul_nonneg (by norm_num) (add_nonneg hψT_nn hψS_nn)
  have hunit_bound : ∀ x : E, ‖x‖ = 1 → ψ (RCLike.re ⟪x, A x⟫_ℂ) ≤ ‖B‖ := by
    intro x hx
    have hxT : 0 ≤ RCLike.re ⟪x, T x⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right x
    have hxS : 0 ≤ RCLike.re ⟪x, S x⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).re_inner_nonneg_right x
    have hAx_eq : RCLike.re ⟪x, A x⟫_ℂ =
        (1 / 2 : ℝ) * RCLike.re ⟪x, T x⟫_ℂ + (1 / 2 : ℝ) * RCLike.re ⟪x, S x⟫_ℂ := by
      dsimp only [A]
      rw [re_inner_real_smul_right_cplx, add_apply, inner_add_right, map_add]
      ring
    have hconv := hψ_conv.2 (mem_Ici.mpr hxT) (mem_Ici.mpr hxS) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, ← hAx_eq] at hconv
    have hjT := operator_jensen_nonneg hT hψ_conv hψ_cont hx
    have hjS := operator_jensen_nonneg hS hψ_conv hψ_cont hx
    have hBx_eq : RCLike.re ⟪x, B x⟫_ℂ =
        (1 / 2 : ℝ) * RCLike.re ⟪x, cfc ψ T x⟫_ℂ + (1 / 2 : ℝ) * RCLike.re ⟪x, cfc ψ S x⟫_ℂ := by
      dsimp only [B]
      rw [re_inner_real_smul_right_cplx, add_apply, inner_add_right, map_add]
      ring
    have hBx_le : RCLike.re ⟪x, B x⟫_ℂ ≤ ‖B‖ := by
      refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
      simpa [hx] using mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x)
    linarith
  refine norm_cfc_le (norm_nonneg B) fun r hr ↦ ?_
  have hr_nonneg : 0 ≤ r := spectrum_nonneg_of_nonneg hA_nn hr
  rw [Real.norm_of_nonneg (hψ_nn r hr_nonneg)]
  have hr_spec_cplx : (r : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hr ⊢
    rintro ⟨u, hu⟩
    apply hr
    refine ⟨⟨u.val, u.inv, u.val_inv, u.inv_val⟩, ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] using hu
  have hr_mem_cl : (r : ℂ) ∈ closure A.numericalRange :=
    A.spectrum_subset_closure_numericalRange hr_spec_cplx
  rw [Metric.mem_closure_iff] at hr_mem_cl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont_at : ContinuousWithinAt ψ (Ici 0) r := hψ_cont r (mem_Ici.mpr hr_nonneg)
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hcont_at ε hε
  obtain ⟨z, hz_mem, hz_dist⟩ := hr_mem_cl δ hδ_pos
  obtain ⟨x, hx, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz_mem
  have hre_nonneg : 0 ≤ RCLike.re ⟪x, A x⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).re_inner_nonneg_right x
  have hre_dist : dist (RCLike.re ⟪x, A x⟫_ℂ) r < δ := by
    rw [Real.dist_eq]
    have hre_sub : RCLike.re ⟪x, A x⟫_ℂ - r = RCLike.re (⟪x, A x⟫_ℂ - (r : ℂ)) := by
      simp [RCLike.re_to_complex]
    rw [hre_sub]
    calc |RCLike.re (⟪x, A x⟫_ℂ - (r : ℂ))|
        ≤ ‖⟪x, A x⟫_ℂ - (r : ℂ)‖ := RCLike.abs_re_le_norm _
      _ = dist (r : ℂ) ⟪x, A x⟫_ℂ := (dist_eq_norm_sub' _ _).symm
      _ < δ := hz_dist
  have hψ_close := hδ_bound (mem_Ici.mpr hre_nonneg) hre_dist
  rw [Real.dist_eq, abs_lt] at hψ_close
  linarith [hunit_bound x hx]

/-- **Lemma 2.2 (Power specialization, `1 ≤ r`)**: for `0 ≤ T, S` and `1 ≤ r`,
`‖((1 / 2 : ℝ) • (T + S)) ^ r‖ ≤ ‖(1 / 2 : ℝ) • (T ^ r + S ^ r)‖`. -/
theorem norm_rpow_half_add_le {T S : E →L[ℂ] E} (hT : 0 ≤ T) (hS : 0 ≤ S) {r : ℝ} (hr : 1 ≤ r) :
    ‖((1 / 2 : ℝ) • (T + S)) ^ r‖ ≤ ‖(1 / 2 : ℝ) • (T ^ r + S ^ r)‖ := by
  have hA : 0 ≤ (1 / 2 : ℝ) • (T + S) := smul_nonneg (by norm_num) (add_nonneg hT hS)
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hT, CFC.rpow_eq_cfc_real hS]
  exact norm_cfc_half_add_le (fun t ht ↦ Real.rpow_nonneg ht r) (convexOn_rpow hr)
    (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn hT hS

omit [CompleteSpace E] in
/-- Supremum transfer for Orlicz functions applied to positive integer powers `k ≥ 1` of the
numerical radius: if `φ` is an Orlicz function, `0 ≤ C`, and `φ (‖⟪x, T x⟫_ℂ‖ ^ k) ≤ C` for every
unit vector `‖x‖ = 1`, then `φ (T.numericalRadius ^ k) ≤ C`. -/
theorem phi_numericalRadius_pow_le_of_forall (φ : OrliczFunction) (T : E →L[ℂ] E) {k : ℕ}
    (hk : 1 ≤ k) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : E, ‖x‖ = 1 → φ (‖⟪x, T x⟫_ℂ‖ ^ k) ≤ C) :
    φ (T.numericalRadius ^ k) ≤ C := by
  by_cases hE : Subsingleton E
  · have hw0 : T.numericalRadius = 0 := T.numericalRadius_eq_zero_of_subsingleton
    rw [hw0, zero_pow (Nat.ne_zero_of_lt hk), φ.map_zero]
    exact hC
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    obtain ⟨x, hx_norm, hx_tend⟩ := T.exists_norm_eq_one_tendsto_numericalRadius
    have hpow_tend : Tendsto (fun n ↦ ‖⟪T (x n), x n⟫_ℂ‖ ^ k) atTop
        (nhds (T.numericalRadius ^ k)) := hx_tend.pow k
    have hmem : ∀ n, ‖⟪T (x n), x n⟫_ℂ‖ ^ k ∈ Ici (0 : ℝ) := fun _ ↦ pow_nonneg (norm_nonneg _) k
    have hlim_mem : T.numericalRadius ^ k ∈ Ici (0 : ℝ) :=
      mem_Ici.mpr (pow_nonneg T.numericalRadius_nonneg k)
    have hφ_tend : Tendsto (fun n ↦ φ (‖⟪T (x n), x n⟫_ℂ‖ ^ k)) atTop
        (nhds (φ (T.numericalRadius ^ k))) :=
      (φ.continuousOn.continuousWithinAt hlim_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_tend
          (Eventually.of_forall hmem))
    refine le_of_tendsto' hφ_tend fun n ↦ ?_
    simpa only [norm_inner_symm] using h (x n) (hx_norm n)

/-- Quadratic form of `T.modulus ^ 2` equals `‖T x‖ ^ 2`. -/
theorem re_inner_modulus_sq_eq_norm_sq (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, (T.modulus ^ 2) x⟫_ℂ = ‖T x‖ ^ 2 := by
  have h1 : (T.modulus ^ (1 : ℝ)) x = T.modulus x := by
    rw [CFC.rpow_one T.modulus T.modulus_nonneg]
  have h2 := ContinuousLinearMap.norm_rpow_apply_sq T.modulus_nonneg (zero_le_one (α := ℝ)) x
  rw [h1, T.norm_modulus_apply x, two_mul, one_add_one_eq_two,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast T.modulus 2 T.modulus_nonneg,
    (T.isSelfAdjoint_modulus.pow 2).isSymmetric.apply_clm] at h2
  exact h2.symm

/-- Quadratic form of `(T†).modulus ^ 2` equals `‖(T†) x‖ ^ 2`. -/
theorem re_inner_adjoint_modulus_sq_eq_norm_sq (T : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, ((T†).modulus ^ 2) x⟫_ℂ = ‖(T†) x‖ ^ 2 := by
  simpa using re_inner_modulus_sq_eq_norm_sq (T†) x

omit [CompleteSpace E] in
/-- Pointwise numerical radius bound on a unit vector `‖x‖ = 1`: `‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius`.
-/
theorem norm_inner_le_numericalRadius_of_unit (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
  simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x

omit [CompleteSpace E] in
/-- Quadratic-form operator norm bound: for any bounded operator `A` and unit vector `‖x‖ = 1`,
`RCLike.re ⟪x, A x⟫_ℂ ≤ ‖A‖`. -/
theorem re_inner_le_opNorm_of_unit (A : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ ‖A‖ := by
  refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm x (A x)).trans ?_
  simpa [hx] using mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)

/-- Nonnegativity of `cfc φ A` when `0 ≤ A` and `φ` is an Orlicz function. -/
theorem cfc_orlicz_nonneg (φ : OrliczFunction) {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    0 ≤ cfc φ A :=
  cfc_nonneg fun _ ht ↦ φ.nonneg (spectrum_nonneg_of_nonneg hA ht)

end OperatorJensen

end PreliminaryLemmas

end Papers.arxiv_2408_12848
