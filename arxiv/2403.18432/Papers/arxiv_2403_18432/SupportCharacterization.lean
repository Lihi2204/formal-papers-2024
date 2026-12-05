module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.Model

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Support Characterization of Locally $D$-Optimal Subsampling Designs

This module formalizes Appendix A (Lemma A.2 and Theorem A.1) and Section 3 (Theorem 3.1, the
upper-boundary criterion, and Remarks 3.2, 3.3, and 3.4) of
`ManuskriptPoisson.tex` strictly inside
`namespace Papers.«arxiv-2403.18432»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.18432».not_four_roots_sensitivity_eq`,
  `Papers.«arxiv-2403.18432».roots_sensitivity_eq_le_three`,
  `Papers.«arxiv-2403.18432».volume_sensitivity_eq_zero`,
  `Papers.«arxiv-2403.18432».measure_eq_zero_sensitivity_eq`:
  Lemma A.2 establishing that $\psi(x, \xi, \beta_1) = s$ has at most three real roots and
  vanishes on a Lebesgue- and $P_X$-null set (Condition `(A)`).
* `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_iff_threshold`:
  Theorem A.1 characterizing local $D$-optimality via threshold indicator designs
  $f_{\xi^*} = f_X \mathbf{1}_{\mathcal{X}^*}$ with $\psi \ge s^*$ on $\mathcal{X}^*$ and
  $\psi < s^*$ outside $\mathcal{X}^*$.
* `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_iff_negSlope_general`,
  `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_iff_negSlope`,
  `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_of_upperBound`:
  Theorem 3.1 characterizing the one-interval and two-interval support regimes for $\beta_1 < 0$,
  together with the upper-boundary criterion when $\mathrm{ess}\sup(X_i) = x_{\max} < \infty$.
* `Papers.«arxiv-2403.18432».designInfoMatrix_eq_of_isLocallyDOptimalSubsampling`,
  `Papers.«arxiv-2403.18432».ae_eq_of_isLocallyDOptimalSubsampling`,
  `Papers.«arxiv-2403.18432».left_endpoint_gt_essInf`,
  `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_zeroSlope`:
  Remarks 3.2 (uniqueness of optimal design and information matrix), 3.3 (strict interior lower
  endpoint $a_1 > x_{\min}$), and 3.4 (two-tail support characterization for $\beta_1 = 0$).

## Source correspondence

From `ManuskriptPoisson.tex`:

- Appendix A, Lemma A.2 (`\label{Lemma:roots}`, lines 862–879): `not_four_roots_sensitivity_eq`,
  `roots_sensitivity_eq_le_three`, `volume_sensitivity_eq_zero`, `measure_eq_zero_sensitivity_eq`.
- Appendix A, Theorem A.1 (`\label{theorem:opt-design}`, lines 845–859):
  `isLocallyDOptimalSubsampling_iff_threshold`.
- Section 3, Theorem 3.1 (`\label{theo:support}`, lines 263–299 & 880–890):
  `isLocallyDOptimalSubsampling_iff_negSlope_general`,
  `isLocallyDOptimalSubsampling_iff_negSlope`.
- Section 3, upper-boundary criterion (lines 328–330):
  `isLocallyDOptimalSubsampling_of_upperBound`.
- Section 3, Remarks 3.2, 3.3, 3.4 (`\label{rem:unique}`, `\label{rem:left-interval}`, lines
  317–354 & 892–903): `designInfoMatrix_eq_of_isLocallyDOptimalSubsampling`,
  `ae_eq_of_isLocallyDOptimalSubsampling`, `left_endpoint_gt_essInf`,
  `isLocallyDOptimalSubsampling_zeroSlope`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2403_18432

/-! ### 1. Lemma A.2: Root Bound for the Sensitivity Function and Condition (A) -/

@[fun_prop]
theorem continuous_sensitivityQuad (f_ξ : ℝ → ℝ) (β₁ : ℝ) :
    Continuous (sensitivityQuad f_ξ β₁) := by
  have h : sensitivityQuad f_ξ β₁ = fun x : ℝ ↦
      designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x +
        designMoment f_ξ β₁ 2 :=
    funext (sensitivityQuad_def f_ξ β₁)
  rw [h]; fun_prop

@[fun_prop]
theorem continuous_sensitivity (f_ξ : ℝ → ℝ) (β₁ : ℝ) :
    Continuous (sensitivity f_ξ β₁) := by
  have h : sensitivity f_ξ β₁ = fun x : ℝ ↦
      (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) * sensitivityQuad f_ξ β₁ x :=
    funext (sensitivity_def f_ξ β₁)
  rw [h]; fun_prop

private lemma hasDerivAt_exp_neg_mul (β₁ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-β₁ * t)) (-β₁ * Real.exp (-β₁ * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -β₁ * t) (-β₁) x := by
    simpa using (hasDerivAt_id x).const_mul (-β₁)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-β₁ * t)) (Real.exp (-β₁ * x) * (-β₁)) x :=
    (Real.hasDerivAt_exp (-β₁ * x)).comp x hlin
  convert hexp using 1; ring

private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 - 2 * b * t + c) (2 * a * x - 2 * b) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (a * (2 * x)) x := hsq.const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * b)
  simpa [mul_assoc, mul_left_comm, mul_comm] using (h1.sub h2).add_const c

private lemma hasDerivAt_sensitivity (f_ξ : ℝ → ℝ) (β₁ x : ℝ) :
    HasDerivAt (sensitivity f_ξ β₁)
      ((stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) *
        (β₁ * sensitivityQuad f_ξ β₁ x +
          (2 * designMoment f_ξ β₁ 0 * x - 2 * designMoment f_ξ β₁ 1))) x := by
  have hfn : sensitivity f_ξ β₁ = fun t : ℝ ↦
      (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * t) *
        (designMoment f_ξ β₁ 0 * t ^ 2 - 2 * designMoment f_ξ β₁ 1 * t +
          designMoment f_ξ β₁ 2) := by
    funext t; rw [sensitivity_def, sensitivityQuad_def]
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ β₁ * t) β₁ x := by
    simpa using (hasDerivAt_id x).const_mul β₁
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β₁ * t)) (Real.exp (β₁ * x) * β₁) x :=
    (Real.hasDerivAt_exp (β₁ * x)).comp x hlin
  have hq := hasDerivAt_quad (designMoment f_ξ β₁ 0) (designMoment f_ξ β₁ 1)
    (designMoment f_ξ β₁ 2) x
  convert ((hexp.const_mul (stdDet f_ξ β₁)⁻¹).mul hq) using 1
  rw [sensitivityQuad_def]; ring

/-- **Lemma A.2 (`\label{Lemma:roots}`)**: for any subsampling design $f_\xi$ with $\alpha > 0$ and
any threshold $s \in \mathbb{R}$, the equation $\psi(x, \xi, \beta_1) = s$ cannot have four
distinct real solutions $x_1 < x_2 < x_3 < x_4$. -/
theorem not_four_roots_sensitivity_eq {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (s : ℝ)
    {x₁ x₂ x₃ x₄ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hr₁ : sensitivity f_ξ β₁ x₁ = s) (hr₂ : sensitivity f_ξ β₁ x₂ = s)
    (hr₃ : sensitivity f_ξ β₁ x₃ = s) (hr₄ : sensitivity f_ξ β₁ x₄ = s) : False := by
  have hm₀ : 0 < designMoment f_ξ β₁ 0 := designMoment_zero_pos hf hm hξ hα
  have hd : 0 < stdDet f_ξ β₁ := stdDet_pos hf hm hξ hα
  have hs : 0 < s := hr₁ ▸ sensitivity_pos hf hm hξ hα x₁
  set m₀ := designMoment f_ξ β₁ 0
  set m₁ := designMoment f_ξ β₁ 1
  set m₂ := designMoment f_ξ β₁ 2
  set c := s * stdDet f_ξ β₁
  let v : ℝ → ℝ := fun x ↦ (m₀ * x ^ 2 - 2 * m₁ * x + m₂) - c * Real.exp (-β₁ * x)
  have hv_zero : ∀ x : ℝ, sensitivity f_ξ β₁ x = s → v x = 0 := by
    intro x hx; rw [sensitivity_def, sensitivityQuad_def] at hx; dsimp [v, c, m₀, m₁, m₂]
    have hq : designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x +
        designMoment f_ξ β₁ 2 = s * stdDet f_ξ β₁ * Real.exp (-β₁ * x) := by
      have hexp : Real.exp (β₁ * x) ≠ 0 := Real.exp_ne_zero _
      have hd' : stdDet f_ξ β₁ ≠ 0 := hd.ne'
      calc designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x +
            designMoment f_ξ β₁ 2
          = ((stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) *
              (designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x +
                designMoment f_ξ β₁ 2)) * stdDet f_ξ β₁ * Real.exp (-β₁ * x) := by
            rw [neg_mul, Real.exp_neg]; field_simp [hd', hexp]
        _ = s * stdDet f_ξ β₁ * Real.exp (-β₁ * x) := by rw [hx]
    linarith
  have hv₁ : v x₁ = 0 := hv_zero x₁ hr₁
  have hv₂ : v x₂ = 0 := hv_zero x₂ hr₂
  have hv₃ : v x₃ = 0 := hv_zero x₃ hr₃
  by_cases hβ : β₁ = 0
  · simp only [v, hβ, neg_zero, zero_mul, Real.exp_zero, mul_one] at hv₁ hv₂ hv₃
    have hdiff12 : (x₂ - x₁) * (m₀ * (x₂ + x₁) - 2 * m₁) = 0 := by linarith
    have hdiff23 : (x₃ - x₂) * (m₀ * (x₃ + x₂) - 2 * m₁) = 0 := by linarith
    have heq12 : m₀ * (x₂ + x₁) - 2 * m₁ = 0 :=
      (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr h12.ne')
    have heq23 : m₀ * (x₃ + x₂) - 2 * m₁ = 0 :=
      (mul_eq_zero.mp hdiff23).resolve_left (sub_ne_zero.mpr h23.ne')
    have hdiff13 : m₀ * (x₃ - x₁) = 0 := by linarith
    exact mul_ne_zero hm₀.ne' (sub_ne_zero.mpr (h12.trans h23).ne') hdiff13
  · have hv₄ : v x₄ = 0 := hv_zero x₄ hr₄
    let v' : ℝ → ℝ := fun x ↦ (2 * m₀ * x - 2 * m₁) + c * β₁ * Real.exp (-β₁ * x)
    let v'' : ℝ → ℝ := fun x ↦ 2 * m₀ - c * β₁ ^ 2 * Real.exp (-β₁ * x)
    let v''' : ℝ → ℝ := fun x ↦ c * β₁ ^ 3 * Real.exp (-β₁ * x)
    have hdv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
      convert (hasDerivAt_quad m₀ m₁ m₂ x).sub
        ((hasDerivAt_exp_neg_mul β₁ x).const_mul c) using 1
      dsimp [v']; ring
    have hdv' : ∀ x : ℝ, HasDerivAt v' (v'' x) x := fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * m₀ * t - 2 * m₁) (2 * m₀) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * m₀)).sub_const (2 * m₁)
      convert hlin.add ((hasDerivAt_exp_neg_mul β₁ x).const_mul (c * β₁)) using 1; dsimp [v'']; ring
    have hdv'' : ∀ x : ℝ, HasDerivAt v'' (v''' x) x := fun x ↦ by
      convert ((hasDerivAt_exp_neg_mul β₁ x).const_mul (c * β₁ ^ 2)).const_sub (2 * m₀) using 1
      dsimp [v''']; ring
    have hv_cont : Continuous v := by dsimp [v]; fun_prop
    have hv'_cont : Continuous v' := by dsimp [v']; fun_prop
    have hv''_cont : Continuous v'' := by dsimp [v'']; fun_prop
    obtain ⟨y₁, hy₁_mem, hy₁⟩ :=
      exists_hasDerivAt_eq_zero h12 hv_cont.continuousOn (hv₁.trans hv₂.symm) fun x _ ↦ hdv x
    obtain ⟨y₂, hy₂_mem, hy₂⟩ :=
      exists_hasDerivAt_eq_zero h23 hv_cont.continuousOn (hv₂.trans hv₃.symm) fun x _ ↦ hdv x
    obtain ⟨y₃, hy₃_mem, hy₃⟩ :=
      exists_hasDerivAt_eq_zero h34 hv_cont.continuousOn (hv₃.trans hv₄.symm) fun x _ ↦ hdv x
    obtain ⟨z₁, hz₁_mem, hz₁⟩ := exists_hasDerivAt_eq_zero (hy₁_mem.2.trans hy₂_mem.1)
      hv'_cont.continuousOn (hy₁.trans hy₂.symm) fun x _ ↦ hdv' x
    obtain ⟨z₂, hz₂_mem, hz₂⟩ := exists_hasDerivAt_eq_zero (hy₂_mem.2.trans hy₃_mem.1)
      hv'_cont.continuousOn (hy₂.trans hy₃.symm) fun x _ ↦ hdv' x
    obtain ⟨w, _, hw⟩ := exists_hasDerivAt_eq_zero (hz₁_mem.2.trans hz₂_mem.1)
      hv''_cont.continuousOn (hz₁.trans hz₂.symm) fun x _ ↦ hdv'' x
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs.ne' hd.ne') (pow_ne_zero 3 hβ))
      (Real.exp_ne_zero _) hw

private lemma finset_sort_pairwise_lt (T : Finset ℝ) : (T.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  rw [List.nodup_iff_injective_getElem] at hnd
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) fun heq ↦
    hij.ne (congrArg Fin.val (@hnd ⟨i, hi⟩ ⟨j, hj⟩ heq))

private lemma not_exists_finset_card_four_roots {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (s : ℝ)
    (T : Finset ℝ) (hT_sub : (T : Set ℝ) ⊆ {x : ℝ | sensitivity f_ξ β₁ x = s})
    (hT_card : T.card = 4) : False := by
  let l : List ℝ := T.sort (· ≤ ·)
  have hlen : l.length = 4 := (Finset.length_sort (· ≤ ·)).trans hT_card
  have hpair : l.Pairwise (· < ·) := finset_sort_pairwise_lt T
  have hmem : ∀ x ∈ l, sensitivity f_ξ β₁ x = s := fun x hx ↦
    hT_sub (Finset.mem_coe.mpr ((Finset.mem_sort (· ≤ ·)).mp hx))
  match hl : l with
  | [x₁, x₂, x₃, x₄] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpair
    exact not_four_roots_sensitivity_eq hf hm hξ hα s hpair.1.1 hpair.2.1.1 hpair.2.2.1
      (hmem x₁ (by simp)) (hmem x₂ (by simp)) (hmem x₃ (by simp)) (hmem x₄ (by simp))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- **Lemma A.2 (`\label{Lemma:roots}`)**: for every subsampling design $f_\xi$ with $\alpha > 0$
and every $s \in \mathbb{R}$, the level set $\{x \in \mathbb{R} \mid \psi(x, \xi, \beta_1) = s\}$
is finite and has at most three elements. -/
theorem roots_sensitivity_eq_le_three {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (s : ℝ) :
    {x : ℝ | sensitivity f_ξ β₁ x = s}.Finite ∧
      {x : ℝ | sensitivity f_ξ β₁ x = s}.ncard ≤ 3 := by
  set S : Set ℝ := {x : ℝ | sensitivity f_ξ β₁ x = s}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf 4
    exact not_exists_finset_card_four_roots hf hm hξ hα s T hT_sub hT_card
  refine ⟨hfin, ?_⟩
  by_contra! hgt
  rw [Set.ncard_eq_toFinset_card S hfin] at hgt
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact not_exists_finset_card_four_roots hf hm hξ hα s T
    (fun x hx ↦ (hfin.mem_toFinset).mp (hT_sub hx)) hT_card

/-- Every level set $\{x \in \mathbb{R} \mid \psi(x, \xi, \beta_1) = s\}$ has Lebesgue measure
zero. -/
theorem volume_sensitivity_eq_zero {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (s : ℝ) :
    volume {x : ℝ | sensitivity f_ξ β₁ x = s} = 0 :=
  (roots_sensitivity_eq_le_three hf hm hξ hα s).1.countable.measure_zero volume

/-- **Condition `(A)` (Appendix A, line 849)**: for any subsampling design $f_\xi$ and any
$s \in \mathbb{R}$, $P_X(\psi(X_i, \xi, \beta_1) = s) = 0$. -/
theorem measure_eq_zero_sensitivity_eq {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (s : ℝ) :
    (designOfDensity f_X) {x : ℝ | sensitivity f_ξ β₁ x = s} = 0 := by
  have hfin := (roots_sensitivity_eq_le_three hf hm hξ hα s).1
  rw [designOfDensity_def, withDensity_apply _ hfin.measurableSet,
    setLIntegral_measure_zero _ _ (volume_sensitivity_eq_zero hf hm hξ hα s)]

/-! ### 2. Theorem A.1: Equivalence Theorem for Bounded Continuous Subsampling Designs -/

private lemma integrable_sensitivity_mul {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ f_η : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hη : IsSubsamplingDesign f_X α f_η) :
    Integrable (fun x : ℝ ↦ sensitivity f_ξ β₁ x * f_η x) := by
  have hi₀ := hη.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁ := hη.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂ := hη.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  let c := (stdDet f_ξ β₁)⁻¹
  let m₀ := designMoment f_ξ β₁ 0
  let m₁ := designMoment f_ξ β₁ 1
  let m₂ := designMoment f_ξ β₁ 2
  have heq : (fun x : ℝ ↦ sensitivity f_ξ β₁ x * f_η x) = fun x : ℝ ↦
      ((c * m₀) * (x ^ 2 * Real.exp (β₁ * x) * f_η x) -
        (2 * c * m₁) * (x ^ 1 * Real.exp (β₁ * x) * f_η x)) +
        (c * m₂) * (x ^ 0 * Real.exp (β₁ * x) * f_η x) := by
    ext x; rw [sensitivity_def, sensitivityQuad_def]; dsimp [c, m₀, m₁, m₂]; ring
  rw [heq]
  exact ((hi₂.const_mul (c * m₀)).sub (hi₁.const_mul (2 * c * m₁))).add (hi₀.const_mul (c * m₂))

private lemma integral_sensitivity_mul_self {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    {f_ξ : ℝ → ℝ} (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    ∫ x : ℝ, sensitivity f_ξ (β 1) x * f_ξ x = 2 := by
  have hpd := designInfoMatrix_posDef β hf hm hξ hα
  have h := directionalDerivD_eq_integral β hf hm hξ hξ hα
  rw [directionalDerivD_def,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'),
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self] at h
  linarith

private lemma convex_designInfoMatrix_image {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1)) :
    Convex ℝ {M : Matrix (Fin 2) (Fin 2) ℝ |
      ∃ f_η : ℝ → ℝ, IsSubsamplingDesign f_X α f_η ∧ designInfoMatrix f_η β = M} := by
  rintro A₁ ⟨f₁, hf₁, hA₁⟩ A₂ ⟨f₂, hf₂, hA₂⟩ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  have ha' : a = 1 - b := by linarith
  refine ⟨fun x ↦ (1 - b) * f₁ x + b * f₂ x, hf₁.convex hf hf₂ hb hb1, ?_⟩
  rw [← hA₁, ← hA₂, ha', designInfoMatrix_convex_comb β hf hm hf₁ hf₂ hb hb1]

private lemma setIntegral_eq_alpha_of_ae_indicator {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (hξ : IsSubsamplingDesign f_X α f_ξ) {S : Set ℝ} (hS : MeasurableSet S)
    (hae : f_ξ =ᵐ[volume] indicatorDesign f_X S) :
    ∫ x in S, f_X x = α := by
  have heq : indicatorDesign f_X S = S.indicator f_X := funext (indicatorDesign_apply f_X S)
  rw [← integral_indicator hS, ← heq, ← integral_congr_ae hae, hξ.integral_eq]

private lemma integral_sensitivity_mul_le_of_threshold {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) {f_ξ_star f_η : ℝ → ℝ}
    (hstar : IsSubsamplingDesign f_X α f_ξ_star) (hη : IsSubsamplingDesign f_X α f_η)
    {𝒳_star : Set ℝ} {s_star : ℝ}
    (hae : f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star)
    (hge : ∀ x ∈ 𝒳_star, s_star ≤ sensitivity f_ξ_star (β 1) x)
    (hle : ∀ x ∉ 𝒳_star, sensitivity f_ξ_star (β 1) x ≤ s_star) :
    ∫ x : ℝ, sensitivity f_ξ_star (β 1) x * f_η x ≤ 2 := by
  let diff : ℝ → ℝ := fun x ↦
    (sensitivity f_ξ_star (β 1) x * f_η x - sensitivity f_ξ_star (β 1) x * f_ξ_star x) -
      s_star * (f_η x - f_ξ_star x)
  have hdiff_ae : ∀ᵐ x : ℝ, diff x ≤ 0 := by
    refine hae.mono fun x hx ↦ ?_
    have hfac : diff x =
        (sensitivity f_ξ_star (β 1) x - s_star) * (f_η x - f_ξ_star x) := by dsimp [diff]; ring
    rw [hfac, hx, indicatorDesign_apply]
    by_cases hx𝒳 : x ∈ 𝒳_star
    · rw [Set.indicator_of_mem hx𝒳]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hge x hx𝒳))
        (sub_nonpos.mpr (hη.le_density x))
    · rw [Set.indicator_of_notMem hx𝒳]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle x hx𝒳))
        (sub_nonneg.mpr (hη.nonneg x))
  have hi1 : Integrable (fun x : ℝ ↦
      sensitivity f_ξ_star (β 1) x * f_η x - sensitivity f_ξ_star (β 1) x * f_ξ_star x) :=
    (integrable_sensitivity_mul hf hm hη).sub (integrable_sensitivity_mul hf hm hstar)
  have hi2 : Integrable (fun x : ℝ ↦ s_star * (f_η x - f_ξ_star x)) :=
    ((hη.integrable hf).sub (hstar.integrable hf)).const_mul s_star
  have h_int_nonpos : ∫ x : ℝ, diff x ≤ 0 := integral_nonpos_of_ae hdiff_ae
  rw [integral_sub hi1 hi2,
    integral_sub (integrable_sensitivity_mul hf hm hη)
      (integrable_sensitivity_mul hf hm hstar),
    integral_const_mul, integral_sub (hη.integrable hf) (hstar.integrable hf),
    integral_sensitivity_mul_self β hf hm hstar hα, hη.integral_eq, hstar.integral_eq]
    at h_int_nonpos
  linarith

/-- Variational equivalence: $f_{\xi^*}$ is locally $D$-optimal iff
$\int \psi(x, \xi^*, \beta_1) f_\eta(x) \, dx \le 2$ for every valid subsampling design $f_\eta$. -/
theorem isLocallyDOptimalSubsampling_iff_integral_sensitivity_le {f_X : ℝ → ℝ} {α : ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∀ f_η : ℝ → ℝ, IsSubsamplingDesign f_X α f_η →
        ∫ x : ℝ, sensitivity f_ξ_star (β 1) x * f_η x ≤ 2 := by
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {M | ∃ f_η : ℝ → ℝ, IsSubsamplingDesign f_X α f_η ∧ designInfoMatrix f_η β = M}
  have hK_herm : ∀ B ∈ K, B.IsHermitian := by
    rintro B ⟨f_η, hη, hB⟩
    rw [← hB, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact designInfoMatrix_isSymm β hf hm hη
  have hA_mem : designInfoMatrix f_ξ_star β ∈ K := ⟨f_ξ_star, hstar, rfl⟩
  have hA_pd : (designInfoMatrix f_ξ_star β).PosDef :=
    designInfoMatrix_posDef β hf hm hstar hα
  have hopt_iff : IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∀ B ∈ K, B.PosDef →
        -Real.log (designInfoMatrix f_ξ_star β).det ≤ -Real.log B.det := by
    rw [isLocallyDOptimalSubsampling_def]
    refine ⟨fun ⟨_, hmax⟩ B ⟨f_η, hη, hB⟩ _ ↦ neg_le_neg_iff.mpr (hB ▸ hmax f_η hη),
      fun hmin ↦ ⟨hstar, fun f_η hη ↦ neg_le_neg_iff.mp
        (hmin _ ⟨f_η, hη, rfl⟩ (designInfoMatrix_posDef β hf hm hη hα))⟩⟩
  rw [hopt_iff,
    Matrix.isMinOn_neg_log_det_iff_trace_inv_mul_sub_nonpos
      (convex_designInfoMatrix_image β hf hm) hK_herm hA_mem hA_pd]
  refine ⟨fun htr f_η hη ↦ ?_, fun hint B ⟨f_η, hη, hB⟩ ↦ ?_⟩
  · have h1 := htr _ ⟨f_η, hη, rfl⟩
    rw [Matrix.trace_inv_mul_sub_self hA_pd.det_pos.ne', Fintype.card_fin, Nat.cast_ofNat,
      ← directionalDerivD_def, directionalDerivD_eq_integral β hf hm hstar hη hα] at h1
    linarith
  · rw [← hB, Matrix.trace_inv_mul_sub_self hA_pd.det_pos.ne', Fintype.card_fin, Nat.cast_ofNat,
      ← directionalDerivD_def, directionalDerivD_eq_integral β hf hm hstar hη hα]
    linarith [hint f_η hη]

private lemma superlevel_mass_eq_measureReal {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ x in S, f_X x = (designOfDensity f_X).real S := by
  rw [measureReal_def, designOfDensity_def, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ ↦ hf.nonneg x)]

private lemma superlevel_mass_continuous {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ_star : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hstar : IsSubsamplingDesign f_X α f_ξ_star) (hα : 0 < α) :
    Continuous (fun s : ℝ ↦ ∫ x in {x : ℝ | s ≤ sensitivity f_ξ_star β₁ x}, f_X x) := by
  let μ : Measure ℝ := designOfDensity f_X
  have := hf.isProbabilityMeasure
  let U : ℝ → Set ℝ := fun s ↦ {x : ℝ | s ≤ sensitivity f_ξ_star β₁ x}
  have hU_meas : ∀ s : ℝ, MeasurableSet (U s) := fun s ↦
    (isClosed_le continuous_const (continuous_sensitivity f_ξ_star β₁)).measurableSet
  have h_eq : (fun s : ℝ ↦ ∫ x in U s, f_X x) = fun s : ℝ ↦ μ.real (U s) :=
    funext fun s ↦ superlevel_mass_eq_measureReal hf (hU_meas s)
  have hU_anti : Antitone U := fun s₁ s₂ hs x hx ↦ hs.trans hx
  have hg_anti : Antitone (fun s : ℝ ↦ μ.real (U s)) :=
    fun s₁ s₂ hs ↦ measureReal_mono (hU_anti hs)
  rw [h_eq, Metric.continuous_iff]
  intro s₀ ε hε
  let u : ℕ → ℝ := fun n ↦ s₀ - 1 / ((n : ℝ) + 1)
  have hu_mono : Monotone u := by
    intro m n hmn; dsimp [u]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
    linarith
  have hu_lim : Tendsto u atTop (𝓝 s₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.sub h1
  have h_inter : (⋂ n : ℕ, U (u n)) = U s₀ := by
    ext x; simp only [Set.mem_iInter, U, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto' hu_lim h, fun h n ↦ ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have h_tend_left : Tendsto (fun n : ℕ ↦ μ.real (U (u n))) atTop (𝓝 (μ.real (U s₀))) := by
    rw [← h_inter, measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hU_meas (u n)).nullMeasurableSet)
        (fun m n hmn ↦ hU_anti (hu_mono hmn)) ⟨0, measure_ne_top μ _⟩)
  let v : ℕ → ℝ := fun n ↦ s₀ + 1 / ((n : ℝ) + 1)
  have hv_anti : Antitone v := by
    intro m n hmn; dsimp [v]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
    linarith
  have h_union : (⋃ n : ℕ, U (v n)) = {x : ℝ | s₀ < sensitivity f_ξ_star β₁ x} := by
    ext x; simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by dsimp [v]; linarith⟩
  have h_meas_strict : μ {x : ℝ | s₀ < sensitivity f_ξ_star β₁ x} = μ (U s₀) := by
    have hsplit : U s₀ =
        {x : ℝ | s₀ < sensitivity f_ξ_star β₁ x} ∪ {x : ℝ | sensitivity f_ξ_star β₁ x = s₀} := by
      ext x; simp only [U, Set.mem_ofPred_eq, Set.mem_union]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hsplit]
    have h0 : μ {x : ℝ | sensitivity f_ξ_star β₁ x = s₀} = 0 :=
      measure_eq_zero_sensitivity_eq hf hm hstar hα s₀
    exact (le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      (measure_mono subset_union_left)).symm
  have h_tend_right : Tendsto (fun n : ℕ ↦ μ.real (U (v n))) atTop (𝓝 (μ.real (U s₀))) := by
    rw [measureReal_def, ← h_meas_strict, ← h_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop fun m n hmn ↦ hU_anti (hv_anti hmn))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_tend_left ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_tend_right ε hε
  refine ⟨min (1 / ((N₁ : ℝ) + 1)) (1 / ((N₂ : ℝ) + 1)), by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs_lo : u N₁ ≤ s := by have h1 := lt_min_iff.mp hs; dsimp [u]; linarith [abs_lt.mp h1.1]
  have hs_hi : s ≤ v N₂ := by have h2 := lt_min_iff.mp hs; dsimp [v]; linarith [abs_lt.mp h2.2]
  have hd1 := hN₁ N₁ le_rfl
  have hd2 := hN₂ N₂ le_rfl
  rw [Real.dist_eq] at hd1 hd2
  rw [abs_lt] at hd1 hd2 ⊢
  constructor <;> linarith [hg_anti hs_lo, hg_anti hs_hi]

private lemma superlevel_mass_tendsto_zero {f_X : ℝ → ℝ} {β₁ : ℝ} {f_ξ_star : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x : ℝ | (n : ℝ) ≤ sensitivity f_ξ_star β₁ x}, f_X x)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := designOfDensity f_X
  have := hf.isProbabilityMeasure
  let U : ℕ → Set ℝ := fun n ↦ {x : ℝ | (n : ℝ) ≤ sensitivity f_ξ_star β₁ x}
  have hU_meas : ∀ n : ℕ, MeasurableSet (U n) := fun n ↦
    (isClosed_le continuous_const (continuous_sensitivity f_ξ_star β₁)).measurableSet
  have h_eq : (fun n : ℕ ↦ ∫ x in U n, f_X x) = fun n : ℕ ↦ μ.real (U n) :=
    funext fun n ↦ superlevel_mass_eq_measureReal hf (hU_meas n)
  have h_inter : (⋂ n : ℕ, U n) = ∅ := by
    ext x; simp only [Set.mem_iInter, U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    exact exists_nat_gt _
  rw [h_eq]
  have h_tend : Tendsto (fun n : ℕ ↦ μ (U n)) atTop (𝓝 (μ (⋂ n : ℕ, U n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hU_meas n).nullMeasurableSet)
      (fun m n hmn x hx ↦ show (m : ℝ) ≤ sensitivity f_ξ_star β₁ x from
        le_trans (Nat.cast_le.mpr hmn) hx) ⟨0, measure_ne_top μ _⟩
  rw [h_inter, measure_empty] at h_tend
  have h_toReal : Tendsto (fun n : ℕ ↦ (μ (U n)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend
  simpa [measureReal_def] using h_toReal

private lemma ae_eq_indicator_of_threshold_ineq {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star)
    {𝒳_star : Set ℝ} (h𝒳 : MeasurableSet 𝒳_star)
    (h_mass : ∫ x in 𝒳_star, f_X x = α) {s_star : ℝ}
    (hge : ∀ x ∈ 𝒳_star, s_star ≤ sensitivity f_ξ_star (β 1) x)
    (hlt : ∀ x ∉ 𝒳_star, sensitivity f_ξ_star (β 1) x < s_star)
    (hopt : ∫ x : ℝ, sensitivity f_ξ_star (β 1) x * indicatorDesign f_X 𝒳_star x ≤ 2) :
    f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star := by
  let f_ind : ℝ → ℝ := indicatorDesign f_X 𝒳_star
  have hind : IsSubsamplingDesign f_X α f_ind := isSubsamplingDesign_indicator hf h𝒳 h_mass
  let h : ℝ → ℝ := fun x ↦ (sensitivity f_ξ_star (β 1) x - s_star) * (f_ind x - f_ξ_star x)
  have hh_nn : 0 ≤ h := by
    intro x; dsimp [h, f_ind]
    by_cases hx : x ∈ 𝒳_star
    · rw [indicatorDesign_apply, Set.indicator_of_mem hx]
      exact mul_nonneg (sub_nonneg.mpr (hge x hx)) (sub_nonneg.mpr (hstar.le_density x))
    · rw [indicatorDesign_apply, Set.indicator_of_notMem hx]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hlt x hx).le)
        (sub_nonpos.mpr (hstar.nonneg x))
  have hh_eq : h = fun x : ℝ ↦
      (sensitivity f_ξ_star (β 1) x * f_ind x - sensitivity f_ξ_star (β 1) x * f_ξ_star x) -
        s_star * (f_ind x - f_ξ_star x) := by ext x; dsimp [h]; ring
  have hi1 : Integrable (fun x : ℝ ↦
      sensitivity f_ξ_star (β 1) x * f_ind x - sensitivity f_ξ_star (β 1) x * f_ξ_star x) :=
    (integrable_sensitivity_mul hf hm hind).sub (integrable_sensitivity_mul hf hm hstar)
  have hi2 : Integrable (fun x : ℝ ↦ s_star * (f_ind x - f_ξ_star x)) :=
    ((hind.integrable hf).sub (hstar.integrable hf)).const_mul s_star
  have hh_int : Integrable h := by rw [hh_eq]; exact hi1.sub hi2
  have hh_val : ∫ x : ℝ, h x ≤ 0 := by
    rw [hh_eq, integral_sub hi1 hi2,
      integral_sub (integrable_sensitivity_mul hf hm hind)
        (integrable_sensitivity_mul hf hm hstar),
      integral_const_mul, integral_sub (hind.integrable hf) (hstar.integrable hf),
      integral_sensitivity_mul_self β hf hm hstar hα, hind.integral_eq, hstar.integral_eq]
    linarith
  have hh_zero : ∫ x : ℝ, h x = 0 := le_antisymm hh_val (integral_nonneg hh_nn)
  rw [integral_eq_zero_iff_of_nonneg hh_nn hh_int] at hh_zero
  have hne : ∀ᵐ x : ℝ, sensitivity f_ξ_star (β 1) x ≠ s_star := by
    rw [ae_iff]; simp only [ne_eq, not_not]; exact volume_sensitivity_eq_zero hf hm hstar hα s_star
  refine (hh_zero.and hne).mono fun x ⟨hx, hxs⟩ ↦ ?_
  dsimp [h, f_ind] at hx
  rcases mul_eq_zero.mp hx with h1 | h2
  · exact False.elim (hxs (sub_eq_zero.mp h1))
  · exact (sub_eq_zero.mp h2).symm

/-- **Theorem A.1 (`\label{theorem:opt-design}`)**: under Assumptions `(A1)` and `(A2)` and
$0 < \alpha < 1$, a subsampling design $f_{\xi^*}$ is locally $D$-optimal at $\boldsymbol{\beta}$
if and only if there exist a measurable set $\mathcal{X}^*$ and a threshold $s^* > 0$ such that
$f_{\xi^*} = f_X \mathbf{1}_{\mathcal{X}^*}$ almost everywhere, $\psi(x, \xi^*, \beta_1) \ge s^*$
for $x \in \mathcal{X}^*$, and $\psi(x, \xi^*, \beta_1) < s^*$ for $x \notin \mathcal{X}^*$. -/
theorem isLocallyDOptimalSubsampling_iff_threshold {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) {f_ξ_star : ℝ → ℝ}
    (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ (𝒳_star : Set ℝ) (s_star : ℝ),
        MeasurableSet 𝒳_star ∧ 0 < s_star ∧
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
        (∀ x ∈ 𝒳_star, s_star ≤ sensitivity f_ξ_star (β 1) x) ∧
        (∀ x ∉ 𝒳_star, sensitivity f_ξ_star (β 1) x < s_star) := by
  rw [isLocallyDOptimalSubsampling_iff_integral_sensitivity_le β hf hm hα0 hstar]
  constructor
  · intro hopt
    let g : ℝ → ℝ := fun s ↦ ∫ x in {x : ℝ | s ≤ sensitivity f_ξ_star (β 1) x}, f_X x
    have hg_cont : Continuous g := superlevel_mass_continuous hf hm hstar hα0
    have hg0 : g 0 = 1 := by
      have huniv : {x : ℝ | (0 : ℝ) ≤ sensitivity f_ξ_star (β 1) x} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (sensitivity_pos hf hm hstar hα0 x).le
      dsimp [g]; rw [huniv, setIntegral_univ, hf.integral_eq_one]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (superlevel_mass_tendsto_zero (β₁ := β 1) (f_ξ_star := f_ξ_star) hf) α hα0
    have hgN : g N < α := by
      have h1 := hN N le_rfl; rw [Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      by_contra! hle
      rw [Nat.cast_nonpos] at hle; subst hle
      simp at hgN; linarith [hg0, hgN]
    obtain ⟨s_star, ⟨hs_lo, _⟩, hs_eq⟩ :=
      intermediate_value_Icc' hN_pos.le hg_cont.continuousOn ⟨hgN.le, by linarith⟩
    have hs_pos : 0 < s_star := lt_of_le_of_ne hs_lo (fun h ↦ by subst h; linarith)
    let 𝒳_star : Set ℝ := {x : ℝ | s_star ≤ sensitivity f_ξ_star (β 1) x}
    have h𝒳_meas : MeasurableSet 𝒳_star :=
      (isClosed_le continuous_const (continuous_sensitivity f_ξ_star (β 1))).measurableSet
    have hind : IsSubsamplingDesign f_X α (indicatorDesign f_X 𝒳_star) :=
      isSubsamplingDesign_indicator hf h𝒳_meas hs_eq
    refine ⟨𝒳_star, s_star, h𝒳_meas, hs_pos, ?_, fun x hx ↦ hx, fun x hx ↦ not_le.mp hx⟩
    exact ae_eq_indicator_of_threshold_ineq β hf hm hα0 hstar h𝒳_meas hs_eq
      (fun x hx ↦ hx) (fun x hx ↦ not_le.mp hx) (hopt _ hind)
  · rintro ⟨𝒳_star, s_star, _, _, hae, hge, hlt⟩ f_η hη
    exact integral_sensitivity_mul_le_of_threshold β hf hm hα0 hstar hη hae hge
      fun x hx ↦ (hlt x hx).le

/-! ### 3. Theorem 3.1 and Upper-Boundary Criterion for Negative Slope -/

private lemma sensitivityQuad_ge_div {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (x : ℝ) :
    stdDet f_ξ β₁ / designMoment f_ξ β₁ 0 ≤ sensitivityQuad f_ξ β₁ x := by
  have hm₀ : 0 < designMoment f_ξ β₁ 0 := designMoment_zero_pos hf hm hξ hα
  have hid : sensitivityQuad f_ξ β₁ x =
      (designMoment f_ξ β₁ 0)⁻¹ *
        ((designMoment f_ξ β₁ 0 * x - designMoment f_ξ β₁ 1) ^ 2 + stdDet f_ξ β₁) := by
    rw [sensitivityQuad_def, stdDet_def]; field_simp [hm₀.ne']; ring
  rw [hid, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm₀.le)
  linarith [sq_nonneg (designMoment f_ξ β₁ 0 * x - designMoment f_ξ β₁ 1)]

/-- For $\beta_1 < 0$, $\psi(x, \xi, \beta_1) \to +\infty$ as $x \to -\infty$. -/
theorem tendsto_sensitivity_atBot_of_neg {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (hβ₁ : β₁ < 0) :
    Tendsto (sensitivity f_ξ β₁) atBot atTop := by
  have hm₀ : 0 < designMoment f_ξ β₁ 0 := designMoment_zero_pos hf hm hξ hα
  have hd : 0 < stdDet f_ξ β₁ := stdDet_pos hf hm hξ hα
  have hlb : ∀ x : ℝ, (designMoment f_ξ β₁ 0)⁻¹ * Real.exp (β₁ * x) ≤ sensitivity f_ξ β₁ x := by
    intro x; rw [sensitivity_def]
    calc (designMoment f_ξ β₁ 0)⁻¹ * Real.exp (β₁ * x)
        = (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) *
            (stdDet f_ξ β₁ / designMoment f_ξ β₁ 0) := by field_simp [hd.ne', hm₀.ne']
      _ ≤ (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) * sensitivityQuad f_ξ β₁ x :=
          mul_le_mul_of_nonneg_left (sensitivityQuad_ge_div hf hm hξ hα x)
            (mul_nonneg (inv_nonneg.mpr hd.le) (Real.exp_nonneg _))
  refine tendsto_atTop_mono hlb ?_
  exact (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atBot_of_neg hβ₁)).const_mul_atTop (inv_pos.mpr hm₀)

/-- For $\beta_1 < 0$, $\psi(x, \xi, \beta_1) \to 0$ as $x \to +\infty$. -/
theorem tendsto_sensitivity_atTop_of_neg (f_ξ : ℝ → ℝ) {β₁ : ℝ} (hβ₁ : β₁ < 0) :
    Tendsto (sensitivity f_ξ β₁) atTop (𝓝 0) := by
  let r : ℝ := -β₁
  have hr : 0 < r := neg_pos.mpr hβ₁
  let c := (stdDet f_ξ β₁)⁻¹
  let m₀ := designMoment f_ξ β₁ 0
  let m₁ := designMoment f_ξ β₁ 1
  let m₂ := designMoment f_ξ β₁ 2
  have heq : sensitivity f_ξ β₁ = fun x : ℝ ↦
      ((c * m₀) * (x ^ 2 * Real.exp (-r * x)) -
        (2 * c * m₁) * (x ^ 1 * Real.exp (-r * x))) +
        (c * m₂) * Real.exp (-r * x) := by
    funext x; rw [sensitivity_def, sensitivityQuad_def]; dsimp [c, m₀, m₁, m₂, r]
    have hexp : Real.exp (- -β₁ * x) = Real.exp (β₁ * x) := by ring_nf
    rw [hexp]; ring
  rw [heq]
  have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-r * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-r * x)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)).const_mul (r⁻¹)
    rw [mul_zero] at h
    refine h.congr fun x ↦ ?_
    dsimp only [Function.comp_def, id_eq]; rw [pow_one, pow_one]; field_simp [hr.ne']
  have h2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-r * x)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hr)).const_mul ((r ^ 2)⁻¹)
    rw [mul_zero] at h
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    refine h.congr fun x ↦ ?_
    dsimp only [Function.comp_def, id_eq]; field_simp [hr2]
  simpa using ((h2.const_mul (c * m₀)).sub (h1.const_mul (2 * c * m₁))).add (h0.const_mul (c * m₂))

private lemma setIntegral_Ioc_eq_cdf_sub {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, f_X x = covariateCdf f_X b - covariateCdf f_X a := by
  have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
  have hcdfb := hf.covariateCdf_eq_setIntegral b
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hf.integrable.integrableOn
    hf.integrable.integrableOn, ← hf.covariateCdf_eq_setIntegral a] at hcdfb
  linarith

/-- Integral identity $\int_{(-\infty, a_1] \cup [a_2, a_3]} f_X(x)\,dx = F_X(a_1) + F_X(a_3) -
F_X(a_2)$ for $a_1 < a_2 \le a_3$. -/
theorem setIntegral_Iic_union_Icc_eq_cdf {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (h23 : a₂ ≤ a₃) :
    ∫ x in Set.Iic a₁ ∪ Set.Icc a₂ a₃, f_X x =
      covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ := by
  have hdisj1 : Disjoint (Set.Iic a₁) (Set.Icc a₂ a₃) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr (lt_of_le_of_lt hx1 h12) hx2.1
  rw [setIntegral_union hdisj1 measurableSet_Icc hf.integrable.integrableOn
    hf.integrable.integrableOn, ← hf.covariateCdf_eq_setIntegral a₁]
  have hIcc : ∫ x in Set.Icc a₂ a₃, f_X x = ∫ x in Set.Ioc a₂ a₃, f_X x := by
    rw [← Set.Ioc_union_left h23, setIntegral_union
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_singleton_iff] at hx1 hx2; linarith)
      (measurableSet_singleton a₂) hf.integrable.integrableOn hf.integrable.integrableOn]
    simp
  rw [hIcc, setIntegral_Ioc_eq_cdf_sub hf h23]; ring

private lemma not_three_roots_deriv_sensitivity {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (hβ₁ : β₁ ≠ 0)
    {c₁ c₂ c₃ : ℝ} (h12 : c₁ < c₂) (h23 : c₂ < c₃)
    (hd₁ : deriv (sensitivity f_ξ β₁) c₁ = 0)
    (hd₂ : deriv (sensitivity f_ξ β₁) c₂ = 0)
    (hd₃ : deriv (sensitivity f_ξ β₁) c₃ = 0) : False := by
  have hm₀ : 0 < designMoment f_ξ β₁ 0 := designMoment_zero_pos hf hm hξ hα
  have hd : 0 < stdDet f_ξ β₁ := stdDet_pos hf hm hξ hα
  set m₀ := designMoment f_ξ β₁ 0
  set m₁ := designMoment f_ξ β₁ 1
  set m₂ := designMoment f_ξ β₁ 2
  have hquad : ∀ x : ℝ, deriv (sensitivity f_ξ β₁) x = 0 →
      (β₁ * m₀) * x ^ 2 + (2 * m₀ - 2 * β₁ * m₁) * x + (β₁ * m₂ - 2 * m₁) = 0 := by
    intro x hx
    rw [(hasDerivAt_sensitivity f_ξ β₁ x).deriv, sensitivityQuad_def] at hx
    dsimp [m₀, m₁, m₂]
    rcases mul_eq_zero.mp hx with hpre | hq
    · exact False.elim (mul_ne_zero (inv_ne_zero hd.ne') (Real.exp_ne_zero _) hpre)
    · linarith
  have hq₁ := hquad c₁ hd₁
  have hq₂ := hquad c₂ hd₂
  have hq₃ := hquad c₃ hd₃
  have hdiff12 : (c₂ - c₁) * ((β₁ * m₀) * (c₂ + c₁) + (2 * m₀ - 2 * β₁ * m₁)) = 0 := by linarith
  have hdiff23 : (c₃ - c₂) * ((β₁ * m₀) * (c₃ + c₂) + (2 * m₀ - 2 * β₁ * m₁)) = 0 := by linarith
  have heq12 : (β₁ * m₀) * (c₂ + c₁) + (2 * m₀ - 2 * β₁ * m₁) = 0 :=
    (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr h12.ne')
  have heq23 : (β₁ * m₀) * (c₃ + c₂) + (2 * m₀ - 2 * β₁ * m₁) = 0 :=
    (mul_eq_zero.mp hdiff23).resolve_left (sub_ne_zero.mpr h23.ne')
  have hdiff13 : (β₁ * m₀) * (c₃ - c₁) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero hβ₁ hm₀.ne') (sub_ne_zero.mpr (h12.trans h23).ne') hdiff13

private lemma sign_on_open_interval_of_no_roots {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hno : ∀ x ∈ Set.Ioo a b, f x ≠ 0) {m : ℝ} (hm : m ∈ Set.Ioo a b) :
    (0 < f m ∧ ∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (f m < 0 ∧ ∀ x ∈ Set.Ioo a b, f x < 0) := by
  rcases lt_trichotomy 0 (f m) with hpos | heq | hneg
  · refine Or.inl ⟨hpos, fun x hx ↦ ?_⟩
    by_contra! hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · exact hno x hx h0
    · by_cases hxm : x < m
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hxm.le hf.continuousOn ⟨hlt.le, hpos.le⟩
        exact hno c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hm.2⟩ hfc
      · push Not at hxm
        have hmx : m < x := lt_of_le_of_ne hxm (fun h ↦ by subst h; linarith)
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hmx.le hf.continuousOn ⟨hlt.le, hpos.le⟩
        exact hno c ⟨hm.1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hfc
  · exact False.elim (hno m hm heq.symm)
  · refine Or.inr ⟨hneg, fun x hx ↦ ?_⟩
    by_contra! hge
    rcases eq_or_lt_of_le hge with h0 | hgt
    · exact hno x hx h0.symm
    · by_cases hxm : x < m
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hxm.le hf.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hm.2⟩ hfc
      · push Not at hxm
        have hmx : m < x := lt_of_le_of_ne hxm (fun h ↦ by subst h; linarith)
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hmx.le hf.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno c ⟨hm.1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hfc

private lemma pos_below_leftmost_root {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hbot : Tendsto ψ atBot atTop) {s : ℝ} {r₁ : ℝ}
    (hno : ∀ x < r₁, ψ x ≠ s) : ∀ x < r₁, s < ψ x := by
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp (hbot.eventually_gt_atTop s)
  intro x hx
  let b := min (min L (x - 1)) (r₁ - 1)
  have hbL : b ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hbx : b < x := by have h1 : b ≤ x - 1 := (min_le_left _ _).trans (min_le_right _ _); linarith
  by_contra! hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · exact hno x hx h0
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hbx.le hψ.continuousOn ⟨hlt.le, (hL b hbL).le⟩
    exact hno c (hc.2.trans_lt hx) hfc

private lemma lt_above_rightmost_root {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (htop : Tendsto ψ atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) {r : ℝ}
    (hno : ∀ x > r, ψ x ≠ s) : ∀ x > r, ψ x < s := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (htop.eventually_lt_const hs)
  intro x hx
  let B := max (max R (x + 1)) (r + 1)
  have hBR : R ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hxB : x < B := by have h1 : x + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _); linarith
  by_contra! hge
  rcases eq_or_lt_of_le hge with h0 | hgt
  · exact hno x hx h0.symm
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hxB.le hψ.continuousOn ⟨(hR B hBR).le, hgt.le⟩
    exact hno c (hx.trans_le hc.1) hfc

private lemma three_roots_sign_alternation {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (hβ₁ : β₁ < 0)
    {s : ℝ} {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hr₁ : sensitivity f_ξ β₁ a₁ = s) (hr₂ : sensitivity f_ξ β₁ a₂ = s)
    (hr₃ : sensitivity f_ξ β₁ a₃ = s) :
    (∀ x < a₁, s < sensitivity f_ξ β₁ x) ∧
    (∀ x ∈ Set.Ioo a₁ a₂, sensitivity f_ξ β₁ x < s) ∧
    (∀ x ∈ Set.Ioo a₂ a₃, s < sensitivity f_ξ β₁ x) ∧
    (∀ x > a₃, sensitivity f_ξ β₁ x < s) := by
  let ψ := sensitivity f_ξ β₁
  have hψ_cont : Continuous ψ := continuous_sensitivity f_ξ β₁
  have hs : 0 < s := hr₁ ▸ sensitivity_pos hf hm hξ hα a₁
  have hno_other : ∀ x : ℝ, ψ x = s → x = a₁ ∨ x = a₂ ∨ x = a₃ := by
    intro x hx; by_contra! hne
    rcases lt_trichotomy x a₁ with hxa₁ | rfl | ha₁x
    · exact not_four_roots_sensitivity_eq hf hm hξ hα s hxa₁ h12 h23 hx hr₁ hr₂ hr₃
    · exact hne.1 rfl
    · rcases lt_trichotomy x a₂ with hxa₂ | rfl | ha₂x
      · exact not_four_roots_sensitivity_eq hf hm hξ hα s ha₁x hxa₂ h23 hr₁ hx hr₂ hr₃
      · exact hne.2.1 rfl
      · rcases lt_trichotomy x a₃ with hxa₃ | rfl | ha₃x
        · exact not_four_roots_sensitivity_eq hf hm hξ hα s h12 ha₂x hxa₃ hr₁ hr₂ hx hr₃
        · exact hne.2.2 rfl
        · exact not_four_roots_sensitivity_eq hf hm hξ hα s h12 h23 ha₃x hr₁ hr₂ hr₃ hx
  have h_left : ∀ x < a₁, s < ψ x := pos_below_leftmost_root hψ_cont
    (tendsto_sensitivity_atBot_of_neg hf hm hξ hα hβ₁)
    (fun x hx hroot ↦ by rcases hno_other x hroot with rfl | rfl | rfl <;> linarith)
  have h_right : ∀ x > a₃, ψ x < s := lt_above_rightmost_root hψ_cont
    (tendsto_sensitivity_atTop_of_neg f_ξ hβ₁) hs
    (fun x hx hroot ↦ by rcases hno_other x hroot with rfl | rfl | rfl <;> linarith)
  have hno12 : ∀ x ∈ Set.Ioo a₁ a₂, ψ x - s ≠ 0 := fun x hx h0 ↦ by
    rcases hno_other x (sub_eq_zero.mp h0) with rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  have hno23 : ∀ x ∈ Set.Ioo a₂ a₃, ψ x - s ≠ 0 := fun x hx h0 ↦ by
    rcases hno_other x (sub_eq_zero.mp h0) with rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  have h_deriv : ∀ x : ℝ, HasDerivAt ψ (deriv ψ x) x := fun x ↦ by
    dsimp [ψ]
    rw [(hasDerivAt_sensitivity f_ξ β₁ x).deriv]
    exact hasDerivAt_sensitivity f_ξ β₁ x
  have h_sgn12 := sign_on_open_interval_of_no_roots (hψ_cont.sub continuous_const) hno12
    (⟨by linarith, by linarith⟩ : (a₁ + a₂) / 2 ∈ Set.Ioo a₁ a₂)
  have h_sgn23 := sign_on_open_interval_of_no_roots (hψ_cont.sub continuous_const) hno23
    (⟨by linarith, by linarith⟩ : (a₂ + a₃) / 2 ∈ Set.Ioo a₂ a₃)
  rcases h_sgn12 with ⟨_, hpos12⟩ | ⟨_, hneg12⟩
  · exfalso
    have hd_a₁ : deriv ψ a₁ = 0 := by
      have hmin1 : IsLocalMin ψ a₁ :=
        Filter.eventually_of_mem (Iio_mem_nhds h12) fun x hx ↦ by
          rcases lt_trichotomy x a₁ with hlt | rfl | hgt
          · change sensitivity f_ξ β₁ a₁ ≤ sensitivity f_ξ β₁ x; rw [hr₁]; exact (h_left x hlt).le
          · exact le_rfl
          · have h' := hpos12 x ⟨hgt, hx⟩; dsimp only [Pi.sub_apply] at h'; linarith
      exact hmin1.hasDerivAt_eq_zero (h_deriv a₁)
    obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_hasDerivAt_eq_zero h12 hψ_cont.continuousOn
      (hr₁.trans hr₂.symm) fun x _ ↦ h_deriv x
    rcases h_sgn23 with ⟨_, hpos23⟩ | ⟨_, _⟩
    · have hd_a₂ : deriv ψ a₂ = 0 := by
        have hmin2 : IsLocalMin ψ a₂ :=
          Filter.eventually_of_mem (Ioo_mem_nhds h12 h23) fun x hx ↦ by
            rcases lt_trichotomy x a₂ with hlt | rfl | hgt
            · have h' := hpos12 x ⟨hx.1, hlt⟩; dsimp only [Pi.sub_apply] at h'; linarith
            · exact le_rfl
            · have h' := hpos23 x ⟨hgt, hx.2⟩; dsimp only [Pi.sub_apply] at h'; linarith
        exact hmin2.hasDerivAt_eq_zero (h_deriv a₂)
      exact not_three_roots_deriv_sensitivity hf hm hξ hα hβ₁.ne hc₁_mem.1 hc₁_mem.2 hd_a₁ hc₁ hd_a₂
    · obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_zero h23 hψ_cont.continuousOn
        (hr₂.trans hr₃.symm) fun x _ ↦ h_deriv x
      exact not_three_roots_deriv_sensitivity hf hm hξ hα hβ₁.ne hc₁_mem.1
        (hc₁_mem.2.trans hc₂_mem.1) hd_a₁ hc₁ hc₂
  · rcases h_sgn23 with ⟨_, hpos23⟩ | ⟨_, hneg23⟩
    · exact ⟨h_left, fun x hx ↦ sub_neg.mp (hneg12 x hx),
        fun x hx ↦ sub_pos.mp (hpos23 x hx), h_right⟩
    · exfalso
      obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_hasDerivAt_eq_zero h12 hψ_cont.continuousOn
        (hr₁.trans hr₂.symm) fun x _ ↦ h_deriv x
      obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_zero h23 hψ_cont.continuousOn
        (hr₂.trans hr₃.symm) fun x _ ↦ h_deriv x
      have hd_a₂ : deriv ψ a₂ = 0 := by
        have hmax2 : IsLocalMax ψ a₂ :=
          Filter.eventually_of_mem (Ioo_mem_nhds h12 h23) fun x hx ↦ by
            rcases lt_trichotomy x a₂ with hlt | rfl | hgt
            · have h' := hneg12 x ⟨hx.1, hlt⟩; dsimp only [Pi.sub_apply] at h'; linarith
            · exact le_rfl
            · have h' := hneg23 x ⟨hgt, hx.2⟩; dsimp only [Pi.sub_apply] at h'; linarith
        exact hmax2.hasDerivAt_eq_zero (h_deriv a₂)
      exact not_three_roots_deriv_sensitivity hf hm hξ hα hβ₁.ne hc₁_mem.2 hc₂_mem.1 hc₁ hd_a₂ hc₂

/-- **Theorem 3.1 (`\label{theo:support}`, general distribution form)**: for $\beta_1 < 0$,
$f_{\xi^*}$ is locally $D$-optimal iff $f_{\xi^*} = f_X \mathbf{1}_{\mathcal{X}^*}$ a.e. where
either (i) $\mathcal{X}^* = (-\infty, a_1] \cup [a_2, a_3]$ with $a_1 < a_2 < a_3$, mass $\alpha$,
and $\psi(a_1) = \psi(a_2) = \psi(a_3)$, or (ii) $\mathcal{X}^* = (-\infty, a_1]$ with
$F_X(a_1) = \alpha$ and $\psi(x) \ge \psi(a_1)$ for $x < a_1$, $\psi(x) \le \psi(a_1)$ for
$x > a_1$. -/
theorem isLocallyDOptimalSubsampling_iff_negSlope_general {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : β 1 < 0) {f_ξ_star : ℝ → ℝ}
    (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ 𝒳_star : Set ℝ,
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
        ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
            𝒳_star = Set.Iic a₁ ∪ Set.Icc a₂ a₃ ∧
            covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = α ∧
            sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
            sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
         (∃ a₁ : ℝ,
            𝒳_star = Set.Iic a₁ ∧
            covariateCdf f_X a₁ = α ∧
            (∀ x < a₁, sensitivity f_ξ_star (β 1) a₁ ≤ sensitivity f_ξ_star (β 1) x) ∧
            (∀ x > a₁, sensitivity f_ξ_star (β 1) x ≤ sensitivity f_ξ_star (β 1) a₁))) := by
  let ψ := sensitivity f_ξ_star (β 1)
  have hψ_cont : Continuous ψ := continuous_sensitivity f_ξ_star (β 1)
  have hbot := tendsto_sensitivity_atBot_of_neg hf hm hstar hα0 hβ₁
  have htop := tendsto_sensitivity_atTop_of_neg f_ξ_star hβ₁
  constructor
  · intro hopt
    obtain ⟨𝒳_star, s_star, _, hs_pos, hae, hge, hlt⟩ :=
      (isLocallyDOptimalSubsampling_iff_threshold β hf hm hα0 hα1 hstar).mp hopt
    have h𝒳_eq : 𝒳_star = {x : ℝ | s_star ≤ ψ x} := by
      ext x; exact ⟨fun hx ↦ hge x hx, fun hx ↦ by_contra fun hnx ↦ not_le.mpr (hlt x hnx) hx⟩
    have hmass_𝒳 : ∫ x in 𝒳_star, f_X x = α := by
      have hmeas : MeasurableSet 𝒳_star := by
        rw [h𝒳_eq]; exact (isClosed_le continuous_const hψ_cont).measurableSet
      exact setIntegral_eq_alpha_of_ae_indicator hstar hmeas hae
    obtain ⟨hfin, hcard⟩ := roots_sensitivity_eq_le_three hf hm hstar hα0 s_star
    let Z : Finset ℝ := hfin.toFinset
    let l : List ℝ := Z.sort (· ≤ ·)
    have hlen : l.length ≤ 3 := by
      rw [Finset.length_sort, ← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
    have hpair : l.Pairwise (· < ·) := finset_sort_pairwise_lt Z
    have hmem_iff : ∀ x : ℝ, x ∈ l ↔ ψ x = s_star := fun x ↦ by simp [l, Z]; rfl
    match hl : l with
    | [] =>
      exfalso
      obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp (hbot.eventually_gt_atTop s_star)
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (htop.eventually_lt_const hs_pos)
      have hLR : L ≤ R := by by_contra! hgt; linarith [hL L le_rfl, hR L hgt.le]
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hLR hψ_cont.continuousOn
        ⟨(hR R le_rfl).le, (hL L le_rfl).le⟩
      have hmem := (hmem_iff c).mpr hc
      simp at hmem
    | [a₁] =>
      have ha₁ : ψ a₁ = s_star := (hmem_iff a₁).mp (by simp)
      have hno : ∀ x : ℝ, ψ x = s_star → x = a₁ := fun x hx ↦ by
        simpa using (hmem_iff x).mpr hx
      have h_lo : ∀ x < a₁, s_star < ψ x := pos_below_leftmost_root hψ_cont hbot
        fun x hx h0 ↦ hx.ne (hno x h0)
      have h_hi : ∀ x > a₁, ψ x < s_star := lt_above_rightmost_root hψ_cont htop hs_pos
        fun x hx h0 ↦ hx.ne' (hno x h0)
      have h𝒳_Iic : 𝒳_star = Set.Iic a₁ := by
        rw [h𝒳_eq]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
        rcases lt_trichotomy x a₁ with hlt' | rfl | hgt'
        · exact ⟨fun _ ↦ hlt'.le, fun _ ↦ (h_lo x hlt').le⟩
        · exact ⟨fun _ ↦ le_rfl, fun _ ↦ ha₁.ge⟩
        · exact ⟨fun hle ↦ False.elim (not_le.mpr (h_hi x hgt') hle),
            fun hle ↦ False.elim (not_le.mpr hgt' hle)⟩
      refine ⟨𝒳_star, hae, Or.inr ⟨a₁, h𝒳_Iic, ?_, ?_, ?_⟩⟩
      · rw [hf.covariateCdf_eq_setIntegral a₁, ← h𝒳_Iic, hmass_𝒳]
      · intro x hx; change ψ a₁ ≤ ψ x; rw [ha₁]; exact (h_lo x hx).le
      · intro x hx; change ψ x ≤ ψ a₁; rw [ha₁]; exact (h_hi x hx).le
    | [r₁, r₂] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true] at hpair
      have hr₁ : ψ r₁ = s_star := (hmem_iff r₁).mp (by simp)
      have hr₂ : ψ r₂ = s_star := (hmem_iff r₂).mp (by simp)
      have hno : ∀ x : ℝ, ψ x = s_star → x = r₁ ∨ x = r₂ := fun x hx ↦ by
        simpa using (hmem_iff x).mpr hx
      have h_lo : ∀ x < r₁, s_star < ψ x := pos_below_leftmost_root hψ_cont hbot
        fun x hx h0 ↦ by rcases hno x h0 with rfl | rfl <;> linarith
      have h_hi : ∀ x > r₂, ψ x < s_star := lt_above_rightmost_root hψ_cont htop hs_pos
        fun x hx h0 ↦ by rcases hno x h0 with rfl | rfl <;> linarith
      have hno12 : ∀ x ∈ Set.Ioo r₁ r₂, ψ x - s_star ≠ 0 := fun x hx h0 ↦ by
        rcases hno x (sub_eq_zero.mp h0) with rfl | rfl <;> linarith [hx.1, hx.2]
      rcases sign_on_open_interval_of_no_roots (hψ_cont.sub continuous_const) hno12
        (⟨by linarith, by linarith⟩ : (r₁ + r₂) / 2 ∈ Set.Ioo r₁ r₂) with
        ⟨_, hpos12⟩ | ⟨_, hneg12⟩
      · have h𝒳_Iic : 𝒳_star = Set.Iic r₂ := by
          rw [h𝒳_eq]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
          rcases lt_trichotomy x r₁ with hx1 | rfl | hx1
          · exact ⟨fun _ ↦ (hx1.trans hpair.1).le, fun _ ↦ (h_lo x hx1).le⟩
          · exact ⟨fun _ ↦ hpair.1.le, fun _ ↦ hr₁.ge⟩
          · rcases lt_trichotomy x r₂ with hx2 | rfl | hx2
            · exact ⟨fun _ ↦ hx2.le, fun _ ↦ (sub_pos.mp (hpos12 x ⟨hx1, hx2⟩)).le⟩
            · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hr₂.ge⟩
            · exact ⟨fun hle ↦ False.elim (not_le.mpr (h_hi x hx2) hle),
                fun hle ↦ False.elim (not_le.mpr hx2 hle)⟩
        refine ⟨𝒳_star, hae, Or.inr ⟨r₂, h𝒳_Iic, ?_, ?_, ?_⟩⟩
        · rw [hf.covariateCdf_eq_setIntegral r₂, ← h𝒳_Iic, hmass_𝒳]
        · intro x hx; change ψ r₂ ≤ ψ x; rw [hr₂]
          rcases lt_trichotomy x r₁ with hx1 | rfl | hx1
          · exact (h_lo x hx1).le
          · exact hr₁.ge
          · exact (sub_pos.mp (hpos12 x ⟨hx1, hx⟩)).le
        · intro x hx; change ψ x ≤ ψ r₂; rw [hr₂]; exact (h_hi x hx).le
      · have h𝒳_union : 𝒳_star = Set.Iic r₁ ∪ {r₂} := by
          rw [h𝒳_eq]; ext x
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff]
          rcases lt_trichotomy x r₁ with hx1 | rfl | hx1
          · exact ⟨fun _ ↦ Or.inl hx1.le, fun _ ↦ (h_lo x hx1).le⟩
          · exact ⟨fun _ ↦ Or.inl le_rfl, fun _ ↦ hr₁.ge⟩
          · rcases lt_trichotomy x r₂ with hx2 | rfl | hx2
            · refine ⟨fun hle ↦ False.elim (not_le.mpr (sub_neg.mp (hneg12 x ⟨hx1, hx2⟩)) hle), ?_⟩
              rintro (hle | rfl) <;> linarith
            · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hr₂.ge⟩
            · refine ⟨fun hle ↦ False.elim (not_le.mpr (h_hi x hx2) hle), ?_⟩
              rintro (hle | rfl) <;> linarith
        have hae' : f_ξ_star =ᵐ[volume] indicatorDesign f_X (Set.Iic r₁) := by
          refine hae.trans ?_
          have hne_r2 : ∀ᵐ x : ℝ, x ≠ r₂ := by
            rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton r₂
          refine hne_r2.mono fun x hxr2 ↦ ?_
          rw [h𝒳_union, indicatorDesign_apply, indicatorDesign_apply]
          by_cases hxr1 : x ∈ Set.Iic r₁ <;> simp [hxr1, hxr2]
        refine ⟨Set.Iic r₁, hae', Or.inr ⟨r₁, rfl, ?_, ?_, ?_⟩⟩
        · rw [hf.covariateCdf_eq_setIntegral r₁,
            setIntegral_eq_alpha_of_ae_indicator hstar measurableSet_Iic hae']
        · intro x hx; change ψ r₁ ≤ ψ x; rw [hr₁]; exact (h_lo x hx).le
        · intro x hx; change ψ x ≤ ψ r₁; rw [hr₁]
          rcases lt_trichotomy x r₂ with hx2 | rfl | hx2
          · exact (sub_neg.mp (hneg12 x ⟨hx, hx2⟩)).le
          · exact hr₂.le
          · exact (h_hi x hx2).le
    | [a₁, a₂, a₃] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at hpair
      have ha₁ : ψ a₁ = s_star := (hmem_iff a₁).mp (by simp)
      have ha₂ : ψ a₂ = s_star := (hmem_iff a₂).mp (by simp)
      have ha₃ : ψ a₃ = s_star := (hmem_iff a₃).mp (by simp)
      obtain ⟨h_lo, h_mid12, h_mid23, h_hi⟩ := three_roots_sign_alternation hf hm hstar hα0 hβ₁
        hpair.1.1 hpair.2.1 ha₁ ha₂ ha₃
      have h𝒳_two : 𝒳_star = Set.Iic a₁ ∪ Set.Icc a₂ a₃ := by
        rw [h𝒳_eq]; ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Icc]
        rcases lt_trichotomy x a₁ with hx1 | rfl | hx1
        · exact ⟨fun _ ↦ Or.inl hx1.le, fun _ ↦ (h_lo x hx1).le⟩
        · exact ⟨fun _ ↦ Or.inl le_rfl, fun _ ↦ ha₁.ge⟩
        · rcases lt_trichotomy x a₂ with hx2 | rfl | hx2
          · refine ⟨fun hle ↦ False.elim (not_le.mpr (h_mid12 x ⟨hx1, hx2⟩) hle), ?_⟩
            rintro (hle | ⟨hle, _⟩) <;> linarith
          · exact ⟨fun _ ↦ Or.inr ⟨le_rfl, hpair.2.1.le⟩, fun _ ↦ ha₂.ge⟩
          · rcases lt_trichotomy x a₃ with hx3 | rfl | hx3
            · exact ⟨fun _ ↦ Or.inr ⟨hx2.le, hx3.le⟩, fun _ ↦ (h_mid23 x ⟨hx2, hx3⟩).le⟩
            · exact ⟨fun _ ↦ Or.inr ⟨hpair.2.1.le, le_rfl⟩, fun _ ↦ ha₃.ge⟩
            · refine ⟨fun hle ↦ False.elim (not_le.mpr (h_hi x hx3) hle), ?_⟩
              rintro (hle | ⟨_, hle⟩) <;> linarith
      refine ⟨𝒳_star, hae, Or.inl ⟨a₁, a₂, a₃, hpair.1.1, hpair.2.1, h𝒳_two, ?_,
        ha₁.trans ha₂.symm, ha₂.trans ha₃.symm⟩⟩
      rw [← setIntegral_Iic_union_Icc_eq_cdf hf hpair.1.1 hpair.2.1.le, ← h𝒳_two, hmass_𝒳]
    | _ :: _ :: _ :: _ :: _ =>
      simp at hlen; omega
  · rintro ⟨𝒳_star, hae, hcases⟩
    rcases hcases with ⟨a₁, a₂, a₃, h12, h23, h𝒳, hcdf, heq12, heq23⟩ |
        ⟨a₁, h𝒳, _, hle_lo, hle_hi⟩
    · set s_star := ψ a₁
      obtain ⟨h_lo, h_mid12, h_mid23, h_hi⟩ := three_roots_sign_alternation hf hm hstar hα0 hβ₁
        h12 h23 rfl heq12.symm (heq12.trans heq23).symm
      have hge : ∀ x ∈ 𝒳_star, s_star ≤ ψ x := by
        intro x hx; rw [h𝒳] at hx
        rcases hx with hx1 | ⟨hx2, hx3⟩
        · rcases eq_or_lt_of_le hx1 with rfl | hlt1
          · exact le_rfl
          · exact (h_lo x hlt1).le
        · rcases eq_or_lt_of_le hx2 with rfl | hgt2
          · change ψ a₁ ≤ ψ a₂; exact heq12.le
          · rcases eq_or_lt_of_le hx3 with heq3 | hlt3
            · rw [heq3]; change ψ a₁ ≤ ψ a₃; exact (heq12.trans heq23).le
            · exact (h_mid23 x ⟨hgt2, hlt3⟩).le
      have hlt : ∀ x ∉ 𝒳_star, ψ x < s_star := by
        intro x hx
        rw [h𝒳, Set.mem_union, Set.mem_Iic, Set.mem_Icc, not_or, not_le, not_and_or, not_le,
          not_le] at hx
        rcases hx.2 with hlt2 | hgt3
        · exact h_mid12 x ⟨hx.1, hlt2⟩
        · exact h_hi x hgt3
      exact (isLocallyDOptimalSubsampling_iff_threshold β hf hm hα0 hα1 hstar).mpr
        ⟨𝒳_star, s_star, by rw [h𝒳]; exact measurableSet_Iic.union measurableSet_Icc,
          sensitivity_pos hf hm hstar hα0 a₁, hae, hge, hlt⟩
    · rw [isLocallyDOptimalSubsampling_iff_integral_sensitivity_le β hf hm hα0 hstar]
      intro f_η hη
      refine integral_sensitivity_mul_le_of_threshold (s_star := sensitivity f_ξ_star (β 1) a₁)
        β hf hm hα0 hstar hη hae ?_ ?_
      · intro x hx; rw [h𝒳] at hx
        rcases eq_or_lt_of_le hx with rfl | hlt'
        · exact le_rfl
        · exact hle_lo x hlt'
      · intro x hx; rw [h𝒳] at hx
        exact hle_hi x (not_le.mp hx)

/-- **Theorem 3.1 (`\label{theo:support}`, unique $\alpha$-quantile form)**: when $q_\alpha$ is
the unique $\alpha$-quantile of $F_X$, scenario (ii) has support $(-\infty, q_\alpha]$. -/
theorem isLocallyDOptimalSubsampling_iff_negSlope {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : β 1 < 0)
    (hq : ∀ x > covariateQuantile f_X α, α < covariateCdf f_X x)
    {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ 𝒳_star : Set ℝ,
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
        ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
            𝒳_star = Set.Iic a₁ ∪ Set.Icc a₂ a₃ ∧
            covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = α ∧
            sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
            sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
         (𝒳_star = Set.Iic (covariateQuantile f_X α) ∧
            (∀ x < covariateQuantile f_X α,
              sensitivity f_ξ_star (β 1) (covariateQuantile f_X α) ≤
                sensitivity f_ξ_star (β 1) x) ∧
            (∀ x > covariateQuantile f_X α,
              sensitivity f_ξ_star (β 1) x ≤
                sensitivity f_ξ_star (β 1) (covariateQuantile f_X α)))) := by
  have := hf.isProbabilityMeasure
  rw [isLocallyDOptimalSubsampling_iff_negSlope_general β hf hm hα0 hα1 hβ₁ hstar]
  refine exists_congr fun 𝒳_star ↦ and_congr_right fun _ ↦ or_congr_right ?_
  constructor
  · rintro ⟨a₁, h𝒳, hcdf, hlo, hhi⟩
    have hq_le : covariateQuantile f_X α ≤ a₁ := by
      rw [covariateQuantile_def, Measure.quantile_le_iff (designOfDensity f_X) hα0 hα1,
        ← covariateCdf_def, hcdf]
    have ha₁_eq : a₁ = covariateQuantile f_X α := by
      rcases eq_or_lt_of_le hq_le with heq | hgt
      · exact heq.symm
      · exfalso; linarith [hq a₁ hgt, hcdf]
    subst ha₁_eq
    exact ⟨h𝒳, hlo, hhi⟩
  · rintro ⟨h𝒳, hlo, hhi⟩
    exact ⟨covariateQuantile f_X α, h𝒳, hf.covariateCdf_covariateQuantile ⟨hα0, hα1⟩, hlo, hhi⟩

/-- **Upper-boundary criterion (Section 3, lines 328–330)**: when $\mathrm{ess}\sup(X_i) \le
x_{\max}$, for $\mathcal{X}^* = (-\infty, a_1] \cup [a_2, x_{\max}]$ with $a_1 < a_2 < x_{\max}$
and mass $\alpha$, it suffices that $\psi(a_1) = \psi(a_2) \le \psi(x_{\max})$. -/
theorem isLocallyDOptimalSubsampling_of_upperBound {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : β 1 < 0)
    {x_max : ℝ} (h_supp : ∀ᵐ x : ℝ ∂(designOfDensity f_X), x ≤ x_max)
    {a₁ a₂ : ℝ} (h12 : a₁ < a₂) (h2m : a₂ < x_max)
    (hcdf : covariateCdf f_X a₁ + covariateCdf f_X x_max - covariateCdf f_X a₂ = α)
    {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star)
    (hae : f_ξ_star =ᵐ[volume] indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ x_max))
    (heq12 : sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂)
    (hlem : sensitivity f_ξ_star (β 1) a₂ ≤ sensitivity f_ξ_star (β 1) x_max) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star := by
  let ψ := sensitivity f_ξ_star (β 1)
  have hψ_cont : Continuous ψ := continuous_sensitivity f_ξ_star (β 1)
  have htop := tendsto_sensitivity_atTop_of_neg f_ξ_star hβ₁
  have hpos1 : 0 < ψ a₁ := sensitivity_pos hf hm hstar hα0 a₁
  have h_ae_zero : ∀ᵐ x : ℝ, x_max < x → f_X x = 0 := by
    rw [ae_iff] at h_supp
    have h_meas_not_le : MeasurableSet {x : ℝ | ¬x ≤ x_max} :=
      (measurableSet_le measurable_id measurable_const).compl
    rw [designOfDensity_def, withDensity_apply _ h_meas_not_le] at h_supp
    have h_lint_zero : ∫⁻ x in {x : ℝ | ¬x ≤ x_max}, ENNReal.ofReal (f_X x) = 0 := h_supp
    rw [setLIntegral_eq_zero_iff h_meas_not_le hf.measurable.ennreal_ofReal] at h_lint_zero
    refine h_lint_zero.mono fun x hx hgt ↦ ?_
    have h0 : ENNReal.ofReal (f_X x) = 0 := hx (not_le.mpr hgt)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (hf.nonneg x)
  rcases eq_or_lt_of_le (heq12.le.trans hlem) with heq1m | hlt1m
  · exact (isLocallyDOptimalSubsampling_iff_negSlope_general β hf hm hα0 hα1 hβ₁ hstar).mpr
      ⟨Set.Iic a₁ ∪ Set.Icc a₂ x_max, hae,
        Or.inl ⟨a₁, a₂, x_max, h12, h2m, rfl, hcdf, heq12, heq12.symm.trans heq1m⟩⟩
  · obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (htop.eventually_lt_const hpos1)
    have hmR : x_max ≤ R := by by_contra! hgt; linarith [hR x_max hgt.le]
    obtain ⟨a₃, ⟨hma₃, _⟩, ha₃⟩ :=
      intermediate_value_Icc' hmR hψ_cont.continuousOn ⟨(hR R le_rfl).le, hlt1m.le⟩
    have hma₃' : x_max < a₃ := lt_of_le_of_ne hma₃ (fun h ↦ by subst h; linarith)
    have hae' : f_ξ_star =ᵐ[volume] indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ a₃) := by
      refine hae.trans (h_ae_zero.mono fun x hx0 ↦ ?_)
      rw [indicatorDesign_apply, indicatorDesign_apply]
      by_cases hx_le : x ≤ x_max
      · have hiff : x ∈ Set.Iic a₁ ∪ Set.Icc a₂ x_max ↔ x ∈ Set.Iic a₁ ∪ Set.Icc a₂ a₃ := by
          simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun c ↦ c.elim Or.inl (fun ⟨h2, _⟩ ↦ Or.inr ⟨h2, hx_le.trans hma₃'.le⟩),
            fun c ↦ c.elim Or.inl (fun ⟨h2, _⟩ ↦ Or.inr ⟨h2, hx_le⟩)⟩
        by_cases hm1 : x ∈ Set.Iic a₁ ∪ Set.Icc a₂ x_max
        · simp [hm1, hiff.mp hm1]
        · have hm2 : x ∉ Set.Iic a₁ ∪ Set.Icc a₂ a₃ := fun h ↦ hm1 (hiff.mpr h)
          simp [hm1, hm2]
      · push Not at hx_le
        have hx0' : f_X x = 0 := hx0 hx_le
        simp only [Set.indicator_apply, hx0', ite_self]
    have hcdf' : covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = α := by
      have hae_ind : indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ x_max) =ᵐ[volume]
          indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ a₃) := hae.symm.trans hae'
      have hint_eq : ∫ x in Set.Iic a₁ ∪ Set.Icc a₂ x_max, f_X x =
          ∫ x in Set.Iic a₁ ∪ Set.Icc a₂ a₃, f_X x := by
        have h1 : indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ x_max) =
            (Set.Iic a₁ ∪ Set.Icc a₂ x_max).indicator f_X := funext (indicatorDesign_apply f_X _)
        have h2 : indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ a₃) =
            (Set.Iic a₁ ∪ Set.Icc a₂ a₃).indicator f_X := funext (indicatorDesign_apply f_X _)
        rw [← integral_indicator (measurableSet_Iic.union measurableSet_Icc),
          ← integral_indicator (measurableSet_Iic.union measurableSet_Icc), ← h1, ← h2]
        exact integral_congr_ae hae_ind
      rw [← setIntegral_Iic_union_Icc_eq_cdf hf h12 (h2m.trans hma₃').le, ← hint_eq,
        setIntegral_Iic_union_Icc_eq_cdf hf h12 h2m.le, hcdf]
    exact (isLocallyDOptimalSubsampling_iff_negSlope_general β hf hm hα0 hα1 hβ₁ hstar).mpr
      ⟨Set.Iic a₁ ∪ Set.Icc a₂ a₃, hae',
        Or.inl ⟨a₁, a₂, a₃, h12, h2m.trans hma₃', rfl, hcdf', heq12, heq12.symm.trans ha₃.symm⟩⟩

/-! ### 4. Remarks 3.2, 3.3, and 3.4: Uniqueness, Lower Endpoint, and Zero-Slope Regime -/

/-- **Remark 3.2 (`\label{rem:unique}`, information matrix uniqueness)**: any two locally
$D$-optimal subsampling designs at $\boldsymbol{\beta}$ have the exact same Fisher information
matrix $\mathbf{M}(\xi_1^*, \boldsymbol{\beta}) = \mathbf{M}(\xi_2^*, \boldsymbol{\beta})$. -/
theorem designInfoMatrix_eq_of_isLocallyDOptimalSubsampling {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) {f_ξ₁ f_ξ₂ : ℝ → ℝ}
    (hopt₁ : IsLocallyDOptimalSubsampling f_X α β f_ξ₁)
    (hopt₂ : IsLocallyDOptimalSubsampling f_X α β f_ξ₂) :
    designInfoMatrix f_ξ₁ β = designInfoMatrix f_ξ₂ β := by
  obtain ⟨hξ₁, hmax₁⟩ := (isLocallyDOptimalSubsampling_def f_X α β f_ξ₁).mp hopt₁
  obtain ⟨hξ₂, hmax₂⟩ := (isLocallyDOptimalSubsampling_def f_X α β f_ξ₂).mp hopt₂
  refine Matrix.eq_of_isMinOn_neg_log_det (convex_designInfoMatrix_image β hf hm)
    ⟨f_ξ₁, hξ₁, rfl⟩ ⟨f_ξ₂, hξ₂, rfl⟩
    (designInfoMatrix_posDef β hf hm hξ₁ hα0) (designInfoMatrix_posDef β hf hm hξ₂ hα0)
    (fun B ⟨f_η, hη, hB⟩ _ ↦ neg_le_neg_iff.mpr (hB ▸ hmax₁ f_η hη))
    (fun B ⟨f_η, hη, hB⟩ _ ↦ neg_le_neg_iff.mpr (hB ▸ hmax₂ f_η hη))

/-- **Remark 3.2 (`\label{rem:unique}`, density uniqueness)**: any two locally $D$-optimal
subsampling designs at $\boldsymbol{\beta}$ agree Lebesgue-almost everywhere. -/
theorem ae_eq_of_isLocallyDOptimalSubsampling {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) {f_ξ₁ f_ξ₂ : ℝ → ℝ}
    (hopt₁ : IsLocallyDOptimalSubsampling f_X α β f_ξ₁)
    (hopt₂ : IsLocallyDOptimalSubsampling f_X α β f_ξ₂) :
    f_ξ₁ =ᵐ[volume] f_ξ₂ := by
  obtain ⟨hξ₁, _⟩ := (isLocallyDOptimalSubsampling_def f_X α β f_ξ₁).mp hopt₁
  obtain ⟨hξ₂, _⟩ := (isLocallyDOptimalSubsampling_def f_X α β f_ξ₂).mp hopt₂
  have hM := designInfoMatrix_eq_of_isLocallyDOptimalSubsampling β hf hm hα0 hopt₁ hopt₂
  have hexp : Real.exp (β 0) ≠ 0 := Real.exp_ne_zero _
  have hm₀ : designMoment f_ξ₁ (β 1) 0 = designMoment f_ξ₂ (β 1) 0 := by
    have h00 := congrFun (congrFun hM 0) 0
    rw [designInfoMatrix_apply_00 β hf hm hξ₁, designInfoMatrix_apply_00 β hf hm hξ₂] at h00
    exact mul_left_cancel₀ hexp h00
  have hm₁ : designMoment f_ξ₁ (β 1) 1 = designMoment f_ξ₂ (β 1) 1 := by
    have h01 := congrFun (congrFun hM 0) 1
    rw [designInfoMatrix_apply_01 β hf hm hξ₁, designInfoMatrix_apply_01 β hf hm hξ₂] at h01
    exact mul_left_cancel₀ hexp h01
  have hm₂ : designMoment f_ξ₁ (β 1) 2 = designMoment f_ξ₂ (β 1) 2 := by
    have h11 := congrFun (congrFun hM 1) 1
    rw [designInfoMatrix_apply_11 β hf hm hξ₁, designInfoMatrix_apply_11 β hf hm hξ₂] at h11
    exact mul_left_cancel₀ hexp h11
  have hψ_eq : sensitivity f_ξ₁ (β 1) = sensitivity f_ξ₂ (β 1) := by
    funext x
    rw [sensitivity_def, sensitivity_def, sensitivityQuad_def, sensitivityQuad_def,
      stdDet_def, stdDet_def, hm₀, hm₁, hm₂]
  obtain ⟨𝒳_star, s_star, h𝒳, _, hae₁, hge₁, hlt₁⟩ :=
    (isLocallyDOptimalSubsampling_iff_threshold β hf hm hα0 hα1 hξ₁).mp hopt₁
  have hge₂ : ∀ x ∈ 𝒳_star, s_star ≤ sensitivity f_ξ₂ (β 1) x := fun x hx ↦ hψ_eq ▸ hge₁ x hx
  have hlt₂ : ∀ x ∉ 𝒳_star, sensitivity f_ξ₂ (β 1) x < s_star := fun x hx ↦ hψ_eq ▸ hlt₁ x hx
  have hmass : ∫ x in 𝒳_star, f_X x = α := setIntegral_eq_alpha_of_ae_indicator hξ₁ h𝒳 hae₁
  have hint₂ := (isLocallyDOptimalSubsampling_iff_integral_sensitivity_le β hf hm hα0 hξ₂).mp
    hopt₂ (indicatorDesign f_X 𝒳_star) (isSubsamplingDesign_indicator hf h𝒳 hmass)
  have hae₂ := ae_eq_indicator_of_threshold_ineq β hf hm hα0 hξ₂ h𝒳 hmass hge₂ hlt₂ hint₂
  exact hae₁.trans hae₂.symm

/-- **Remark 3.3 (`\label{rem:left-interval}`)**: if $\mathrm{ess}\inf(X_i) \ge x_{\min}$ (i.e.
$f_X(x) = 0$ a.e. on $(-\infty, x_{\min}]$), then for $\beta_1 \le 0$ the leftmost boundary point
$a_1$ in scenario (i) satisfies $x_{\min} < a_1$. -/
theorem left_endpoint_gt_essInf {f_X : ℝ → ℝ} {α β₁ : ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hα0 : 0 < α) (hβ₁ : β₁ ≤ 0)
    {x_min : ℝ} (h_min : ∀ᵐ x : ℝ, x ≤ x_min → f_X x = 0)
    {a₁ a₂ a₃ : ℝ} (h12 : a₁ < a₂) (_h23 : a₂ < a₃)
    {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star)
    (hae : f_ξ_star =ᵐ[volume] indicatorDesign f_X (Set.Iic a₁ ∪ Set.Icc a₂ a₃))
    (heq12 : sensitivity f_ξ_star β₁ a₁ = sensitivity f_ξ_star β₁ a₂) :
    x_min < a₁ := by
  by_contra! ha₁
  have hm₀ : 0 < designMoment f_ξ_star β₁ 0 := designMoment_zero_pos hf hm hstar hα0
  have hd : 0 < stdDet f_ξ_star β₁ := stdDet_pos hf hm hstar hα0
  have hae_Icc : f_ξ_star =ᵐ[volume] (Set.Icc a₂ a₃).indicator f_X := by
    refine (hae.and h_min).mono fun x ⟨hx, hxmin⟩ ↦ ?_
    rw [hx, indicatorDesign_apply]
    by_cases hx1 : x ≤ a₁
    · have hnot : x ∉ Set.Icc a₂ a₃ := fun h ↦ not_le.mpr (hx1.trans_lt h12) h.1
      rw [Set.indicator_of_mem (Or.inl hx1), Set.indicator_of_notMem hnot]
      exact hxmin (hx1.trans ha₁)
    · push Not at hx1
      by_cases hx23 : x ∈ Set.Icc a₂ a₃
      · rw [Set.indicator_of_mem (Or.inr hx23), Set.indicator_of_mem hx23]
      · have hnot : x ∉ Set.Iic a₁ ∪ Set.Icc a₂ a₃ := by simp [not_le.mpr hx1, hx23]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx23]
  have hm₀_eq : designMoment f_ξ_star β₁ 0 =
      ∫ x in Set.Icc a₂ a₃, Real.exp (β₁ * x) * f_X x := by
    rw [designMoment_def, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (hae_Icc.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; by_cases hx23 : x ∈ Set.Icc a₂ a₃ <;> simp [hx23]
  have hm₁_eq : designMoment f_ξ_star β₁ 1 =
      ∫ x in Set.Icc a₂ a₃, x * Real.exp (β₁ * x) * f_X x := by
    rw [designMoment_def, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (hae_Icc.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; by_cases hx23 : x ∈ Set.Icc a₂ a₃ <;> simp [hx23]
  let g : ℝ → ℝ := fun x ↦ (x - a₂) * (Real.exp (β₁ * x) * f_X x)
  have hi₀ : IntegrableOn (fun x : ℝ ↦ Real.exp (β₁ * x) * f_X x) (Set.Icc a₂ a₃) := by
    simpa using (hm.integrable_pow_mul hf (by decide : 0 ≤ 2)).integrableOn
  have hi₁ : IntegrableOn (fun x : ℝ ↦ x * Real.exp (β₁ * x) * f_X x) (Set.Icc a₂ a₃) := by
    simpa using (hm.integrable_pow_mul hf (by decide : 1 ≤ 2)).integrableOn
  have hg_eq : g = fun x : ℝ ↦
      x * Real.exp (β₁ * x) * f_X x - a₂ * (Real.exp (β₁ * x) * f_X x) := by ext x; dsimp [g]; ring
  have hg_int : IntegrableOn g (Set.Icc a₂ a₃) := by rw [hg_eq]; exact hi₁.sub (hi₀.const_mul a₂)
  have hg_nn : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc a₂ a₃)), 0 ≤ g x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦
      mul_nonneg (sub_nonneg.mpr hx.1) (mul_nonneg (Real.exp_nonneg _) (hf.nonneg x))
  have hg_pos : 0 < ∫ x in Set.Icc a₂ a₃, g x := by
    by_contra! hle
    have hzero : ∫ x in Set.Icc a₂ a₃, g x = 0 := le_antisymm hle (integral_nonneg_of_ae hg_nn)
    rw [integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int] at hzero
    have hzero' : ∀ᵐ x : ℝ, x ∈ Set.Icc a₂ a₃ → g x = 0 :=
      (ae_restrict_iff' measurableSet_Icc).mp hzero
    have hne_a2 : ∀ᵐ x : ℝ, x ≠ a₂ := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton a₂
    have h_ae0 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc a₂ a₃)),
        Real.exp (β₁ * x) * f_X x = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine (hzero'.and hne_a2).mono fun x ⟨hx, hxa2⟩ hx23 ↦ ?_
      rcases mul_eq_zero.mp (hx hx23) with hsub | he
      · exact False.elim (hxa2 (sub_eq_zero.mp hsub))
      · exact he
    rw [hm₀_eq, integral_eq_zero_of_ae h_ae0] at hm₀
    exact lt_irrefl 0 hm₀
  have h_m1_gt : a₂ * designMoment f_ξ_star β₁ 0 < designMoment f_ξ_star β₁ 1 := by
    rw [hg_eq, integral_sub hi₁ (hi₀.const_mul a₂), integral_const_mul, ← hm₁_eq, ← hm₀_eq]
      at hg_pos; linarith
  have hq_gt : sensitivityQuad f_ξ_star β₁ a₂ < sensitivityQuad f_ξ_star β₁ a₁ := by
    rw [sensitivityQuad_def, sensitivityQuad_def]
    have hfac : (designMoment f_ξ_star β₁ 0 * a₁ ^ 2 - 2 * designMoment f_ξ_star β₁ 1 * a₁ +
          designMoment f_ξ_star β₁ 2) - (designMoment f_ξ_star β₁ 0 * a₂ ^ 2 -
          2 * designMoment f_ξ_star β₁ 1 * a₂ + designMoment f_ξ_star β₁ 2) =
        (a₂ - a₁) * (2 * designMoment f_ξ_star β₁ 1 -
          designMoment f_ξ_star β₁ 0 * (a₁ + a₂)) := by ring
    have hprod_pos : 0 < (a₂ - a₁) * (2 * designMoment f_ξ_star β₁ 1 -
        designMoment f_ξ_star β₁ 0 * (a₁ + a₂)) :=
      mul_pos (sub_pos.mpr h12) (sub_pos.mpr (by nlinarith))
    linarith
  have hexp_le : Real.exp (β₁ * a₂) ≤ Real.exp (β₁ * a₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h12.le hβ₁)
  have hψ_gt : sensitivity f_ξ_star β₁ a₂ < sensitivity f_ξ_star β₁ a₁ := by
    rw [sensitivity_def, sensitivity_def]
    calc (stdDet f_ξ_star β₁)⁻¹ * Real.exp (β₁ * a₂) * sensitivityQuad f_ξ_star β₁ a₂
        ≤ (stdDet f_ξ_star β₁)⁻¹ * Real.exp (β₁ * a₁) * sensitivityQuad f_ξ_star β₁ a₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hd.le))
            (sensitivityQuad_pos hf hm hstar hα0 a₂).le
      _ < (stdDet f_ξ_star β₁)⁻¹ * Real.exp (β₁ * a₁) * sensitivityQuad f_ξ_star β₁ a₁ :=
          mul_lt_mul_of_pos_left hq_gt (mul_pos (inv_pos.mpr hd) (Real.exp_pos _))
  linarith [heq12, hψ_gt]

/-- **Remark 3.4 (zero-slope regime $\beta_1 = 0$, lines 337–354)**: when $\beta_1 = 0$, a
subsampling design $f_{\xi^*}$ is locally $D$-optimal iff there exist $a_1 < a_2$ such that
$f_{\xi^*} = f_X \mathbf{1}_{(-\infty, a_1] \cup [a_2, \infty)}$ a.e.,
$F_X(a_2) - F_X(a_1) = 1 - \alpha$, and $\psi(a_1, \xi^*, 0) = \psi(a_2, \xi^*, 0)$. -/
theorem isLocallyDOptimalSubsampling_zeroSlope {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X 0)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : β 1 = 0) {f_ξ_star : ℝ → ℝ}
    (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ a₁ a₂ : ℝ, a₁ < a₂ ∧
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X (Set.Iic a₁ ∪ Set.Ici a₂)) ∧
        covariateCdf f_X a₂ - covariateCdf f_X a₁ = 1 - α ∧
        sensitivity f_ξ_star 0 a₁ = sensitivity f_ξ_star 0 a₂ := by
  have hm' : HasFiniteTiltMoment f_X (β 1) := hβ₁ ▸ hm
  have hm₀ : 0 < designMoment f_ξ_star 0 0 := designMoment_zero_pos hf hm hstar hα0
  have hd : 0 < stdDet f_ξ_star 0 := stdDet_pos hf hm hstar hα0
  let c₀ : ℝ := (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0
  have hc₀ : 0 < c₀ := mul_pos (inv_pos.mpr hd) hm₀
  have hquad_id : ∀ a₁ a₂ s : ℝ,
      sensitivity f_ξ_star 0 a₁ = s → sensitivity f_ξ_star 0 a₂ = s → a₁ ≠ a₂ →
      ∀ x : ℝ, sensitivity f_ξ_star 0 x - s = c₀ * ((x - a₁) * (x - a₂)) := by
    intro a₁ a₂ s hr₁ hr₂ hne x
    rw [sensitivity_def, sensitivityQuad_def] at hr₁ hr₂ ⊢
    simp only [zero_mul, Real.exp_zero, mul_one] at hr₁ hr₂ ⊢
    dsimp [c₀]
    have h1 : (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0 * (a₁ + a₂) =
        2 * (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 1 := by
      have hfac : (a₁ - a₂) * ((stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0 * (a₁ + a₂) -
          2 * (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
    have h2 : (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 2 - s =
        (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0 * (a₁ * a₂) := by
      have h1a := congrArg (a₁ * ·) h1; linarith [hr₁, h1a]
    calc (stdDet f_ξ_star 0)⁻¹ * (designMoment f_ξ_star 0 0 * x ^ 2 -
            2 * designMoment f_ξ_star 0 1 * x + designMoment f_ξ_star 0 2) - s
        = (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0 * x ^ 2 -
            (2 * (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 1) * x +
            ((stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 2 - s) := by ring
      _ = (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 0 * ((x - a₁) * (x - a₂)) := by
            rw [← h1, h2]; ring
  have hmass_iff : ∀ a₁ a₂ : ℝ, a₁ < a₂ →
      (∫ x in Set.Iic a₁ ∪ Set.Ici a₂, f_X x = α ↔
        covariateCdf f_X a₂ - covariateCdf f_X a₁ = 1 - α) := by
    intro a₁ a₂ h12
    have hcompl : (Set.Iic a₁ ∪ Set.Ici a₂)ᶜ = Set.Ioo a₁ a₂ := by ext x; simp [Set.mem_Ioo]
    have hsum : (∫ x in Set.Iic a₁ ∪ Set.Ici a₂, f_X x) +
        (∫ x in (Set.Iic a₁ ∪ Set.Ici a₂)ᶜ, f_X x) = 1 := by
      rw [integral_add_compl (measurableSet_Iic.union measurableSet_Ici) hf.integrable,
        hf.integral_eq_one]
    have hIoo : ∫ x in Set.Ioo a₁ a₂, f_X x = covariateCdf f_X a₂ - covariateCdf f_X a₁ := by
      have hIoc : ∫ x in Set.Ioo a₁ a₂, f_X x = ∫ x in Set.Ioc a₁ a₂, f_X x := by
        rw [← Set.Ioo_union_right h12, setIntegral_union
          (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; linarith)
          (measurableSet_singleton a₂) hf.integrable.integrableOn hf.integrable.integrableOn]
        simp
      rw [hIoc, setIntegral_Ioc_eq_cdf_sub hf h12.le]
    rw [hcompl, hIoo] at hsum; constructor <;> intro h <;> linarith
  constructor
  · intro hopt
    obtain ⟨𝒳_star, s_star, h𝒳, _, hae, hge, hlt⟩ :=
      (isLocallyDOptimalSubsampling_iff_threshold β hf hm' hα0 hα1 hstar).mp hopt
    rw [hβ₁] at hge hlt
    have hmass_𝒳 : ∫ x in 𝒳_star, f_X x = α := setIntegral_eq_alpha_of_ae_indicator hstar h𝒳 hae
    have hex_out : ∃ x₀ : ℝ, x₀ ∉ 𝒳_star := by
      by_contra! hall
      rw [Set.eq_univ_of_forall hall, setIntegral_univ, hf.integral_eq_one] at hmass_𝒳; linarith
    obtain ⟨x₀, hx₀⟩ := hex_out
    have hψ_x₀ : sensitivity f_ξ_star 0 x₀ < s_star := hlt x₀ hx₀
    have hψ_cont : Continuous (sensitivity f_ξ_star 0) := continuous_sensitivity f_ξ_star 0
    have ht_top : Tendsto (sensitivity f_ξ_star 0) atTop atTop := by
      have heq : sensitivity f_ξ_star 0 = fun x : ℝ ↦
          x * (c₀ * x - 2 * (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 1) +
            (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 2 := by
        funext x; rw [sensitivity_def, sensitivityQuad_def]; dsimp [c₀]; simp; ring
      rw [heq]
      exact (tendsto_id.atTop_mul_atTop₀
        ((tendsto_id.const_mul_atTop hc₀).atTop_add tendsto_const_nhds)).atTop_add
        tendsto_const_nhds
    have ht_bot : Tendsto (sensitivity f_ξ_star 0) atBot atTop := by
      have heq : sensitivity f_ξ_star 0 = fun x : ℝ ↦
          (-x) * (c₀ * (-x) + 2 * (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 1) +
            (stdDet f_ξ_star 0)⁻¹ * designMoment f_ξ_star 0 2 := by
        funext x; rw [sensitivity_def, sensitivityQuad_def]; dsimp [c₀]; simp; ring
      rw [heq]
      exact (tendsto_neg_atBot_atTop.atTop_mul_atTop₀
        ((tendsto_neg_atBot_atTop.const_mul_atTop hc₀).atTop_add tendsto_const_nhds)).atTop_add
        tendsto_const_nhds
    obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp (ht_bot.eventually_gt_atTop s_star)
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (ht_top.eventually_gt_atTop s_star)
    let L' := min L (x₀ - 1); let R' := max R (x₀ + 1)
    have hL'x : L' < x₀ := by have := min_le_right L (x₀ - 1); linarith
    have hxR' : x₀ < R' := by have := le_max_right R (x₀ + 1); linarith
    obtain ⟨a₁, ⟨_, ha₁x⟩, ha₁⟩ := intermediate_value_Icc' hL'x.le hψ_cont.continuousOn
      ⟨hψ_x₀.le, (hL L' (min_le_left _ _)).le⟩
    obtain ⟨a₂, ⟨hxa₂, _⟩, ha₂⟩ := intermediate_value_Icc hxR'.le hψ_cont.continuousOn
      ⟨hψ_x₀.le, (hR R' (le_max_left _ _)).le⟩
    have ha₁_lt : a₁ < x₀ := lt_of_le_of_ne ha₁x fun h ↦ by subst h; linarith
    have ha₂_gt : x₀ < a₂ := lt_of_le_of_ne hxa₂ fun h ↦ by subst h; linarith
    have h12 : a₁ < a₂ := ha₁_lt.trans ha₂_gt
    have hid := hquad_id a₁ a₂ s_star ha₁ ha₂ h12.ne
    have h𝒳_eq : 𝒳_star = Set.Iic a₁ ∪ Set.Ici a₂ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      constructor
      · intro hx
        have h1 := hge x hx
        have hprod : 0 ≤ (x - a₁) * (x - a₂) :=
          nonneg_of_mul_nonneg_right (by linarith [hid x]) hc₀
        rcases le_or_gt x a₁ with hle1 | hgt1
        · exact Or.inl hle1
        · right; by_contra! hlt2
          have : (x - a₁) * (x - a₂) < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr hgt1) (sub_neg.mpr hlt2)
          linarith
      · intro hx; by_contra hnx
        have h1 := hlt x hnx
        have hprod : (x - a₁) * (x - a₂) < 0 := by
          have : c₀ * ((x - a₁) * (x - a₂)) < 0 := by linarith [hid x]
          exact ((mul_neg_iff.mp this).resolve_right (fun h ↦ by linarith [h.1])).2
        rcases hx with hle1 | hge2
        · have : 0 ≤ (x - a₁) * (x - a₂) := mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr hle1) (sub_nonpos.mpr (hle1.trans h12.le)); linarith
        · have : 0 ≤ (x - a₁) * (x - a₂) := mul_nonneg
            (sub_nonneg.mpr (h12.le.trans hge2)) (sub_nonneg.mpr hge2); linarith
    refine ⟨a₁, a₂, h12, h𝒳_eq ▸ hae, ?_, ha₁.trans ha₂.symm⟩
    rw [← hmass_iff a₁ a₂ h12, ← h𝒳_eq, hmass_𝒳]
  · rintro ⟨a₁, a₂, h12, hae, _, heq12⟩
    set s_star := sensitivity f_ξ_star 0 a₁
    have hid := hquad_id a₁ a₂ s_star rfl heq12.symm h12.ne
    have hge : ∀ x ∈ Set.Iic a₁ ∪ Set.Ici a₂, s_star ≤ sensitivity f_ξ_star (β 1) x := by
      intro x hx; rw [hβ₁]
      have hprod : 0 ≤ (x - a₁) * (x - a₂) := by
        rcases hx with hle1 | hge2
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle1)
            (sub_nonpos.mpr (hle1.trans h12.le))
        · exact mul_nonneg (sub_nonneg.mpr (h12.le.trans hge2)) (sub_nonneg.mpr hge2)
      have : 0 ≤ c₀ * ((x - a₁) * (x - a₂)) := mul_nonneg hc₀.le hprod; linarith [hid x]
    have hlt : ∀ x ∉ Set.Iic a₁ ∪ Set.Ici a₂, sensitivity f_ξ_star (β 1) x < s_star := by
      intro x hx; rw [hβ₁]
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hx
      have : c₀ * ((x - a₁) * (x - a₂)) < 0 :=
        mul_neg_of_pos_of_neg hc₀ (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2))
      linarith [hid x]
    exact (isLocallyDOptimalSubsampling_iff_threshold β hf hm' hα0 hα1 hstar).mpr
      ⟨Set.Iic a₁ ∪ Set.Ici a₂, s_star, measurableSet_Iic.union measurableSet_Ici,
        sensitivity_pos hf hm hstar hα0 a₁, hae, hge, hlt⟩

end Papers.arxiv_2403_18432
