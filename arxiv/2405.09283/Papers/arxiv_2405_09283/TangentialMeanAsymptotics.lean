module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_09283.TangentialMean

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Large-Shift Asymptotics of the Tangential Mean (`arXiv:2405.09283`)

This module formalizes the algebraic factoring, second-order Taylor expansion, large-$\delta$
asymptotics, convergence $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) =
\mathrm{AM}(\mathbf{y})$, and the counterexample refuting the literal $\mathcal{O}(\delta^{-2})$
remainder claim in the appendix of `arXiv:2405.09283v1`.

## Main declarations

* `Papers.«arxiv-2405.09283».prod_add_rpow_inv_natCast_eq`,
  `Papers.«arxiv-2405.09283».tangentialMean_eq_mul_prod_sub_one`,
  `Papers.«arxiv-2405.09283».weightedTangentialMean_eq_mul_prod_sub_one`: algebraic factoring of
  the shifted product.
* `Papers.«arxiv-2405.09283».one_add_rpow_taylor_isBigO`,
  `Papers.«arxiv-2405.09283».one_add_rpow_inv_natCast_taylor_isBigO`,
  `Papers.«arxiv-2405.09283».one_add_rpow_first_order_isBigO`,
  `Papers.«arxiv-2405.09283».one_add_div_rpow_inv_natCast_isBigO`: Taylor expansions of
  $(1 + t)^p$ around $t = 0$.
* `Papers.«arxiv-2405.09283».weightedTangentialMean_sub_weightedArithMean_asymptotics`,
  `Papers.«arxiv-2405.09283».tangentialMean_sub_arithMean_asymptotics`,
  `Papers.«arxiv-2405.09283».weightedTangentialMean_sub_weightedArithMean_isBigO_inv`,
  `Papers.«arxiv-2405.09283».tangentialMean_sub_arithMean_isBigO_inv`: exact second-order
  asymptotic expansion with $\mathcal{O}(\delta^{-2})$ remainder and repaired first-order
  $\mathcal{O}(\delta^{-1})$ bound.
* `Papers.«arxiv-2405.09283».tendsto_weightedTangentialMean_atTop`,
  `Papers.«arxiv-2405.09283».tendsto_tangentialMean_atTop`: convergence
  $\mathrm{TM}(\mathbf{y}, \delta) \to \mathrm{AM}(\mathbf{y})$ as $\delta \to \infty$.
* `Papers.«arxiv-2405.09283».tangentialMean_sub_arithMean_isBigO_inv_sq_iff`,
  `Papers.«arxiv-2405.09283».not_tangentialMean_sub_arithMean_isBigO_inv_sq`: characterization of
  when the remainder is $\mathcal{O}(\delta^{-2})$ and the explicit counterexample
  $\mathbf{y} = (1, 2)$.

## Source correspondence

* Section II.A (`arXiv:2405.09283v1`, lines 125–128):
  - Eq. (9) (`\label{eq:tmas}`, $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) =
    \mathrm{AM}(\mathbf{y})$): `tendsto_tangentialMean_atTop`.
* Appendix (`arXiv:2405.09283v1`, lines 478–496):
  - `\label{eq:a1}` (Eq. (64), line 481): `prod_add_rpow_inv_natCast_eq`,
    `tangentialMean_eq_mul_prod_sub_one`.
  - `\label{eq:taylor}` (Eq. (65), line 486): `one_add_rpow_taylor_isBigO`,
    `one_add_rpow_inv_natCast_taylor_isBigO`.
  - Lines 490–494 (Eqs. (66)–(67), repaired): `tangentialMean_sub_arithMean_asymptotics`,
    `tangentialMean_sub_arithMean_isBigO_inv`, `tangentialMean_sub_arithMean_isBigO_inv_sq_iff`,
    `not_tangentialMean_sub_arithMean_isBigO_inv_sq`.
  - Line 495 (Eq. (68)): `tendsto_tangentialMean_atTop`.

## Formalization notes

* Appendix (`arXiv:2405.09283v1`, line 494, Eq. (67)): the paper writes
  $\mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y}) + \mathcal{O}(\delta^{-2})$ after
  multiplying the product expansion
  $1 + \mathrm{AM}(\mathbf{y})\delta^{-1} + \mathcal{O}(\delta^{-2})$ by $\delta$. Because
  $\delta \cdot \mathcal{O}(\delta^{-2}) = \mathcal{O}(\delta^{-1})$, the true leading
  discrepancy is $-\frac{1}{2N}\sum_{i=1}^N (y_i - \mathrm{AM}(\mathbf{y}))^2 \, \delta^{-1} +
  \mathcal{O}(\delta^{-2})$, which is $\mathcal{O}(\delta^{-2})$ if and only if all $y_i$ are
  equal (`tangentialMean_sub_arithMean_isBigO_inv_sq_iff`). For $N = 2$ and $\mathbf{y} = (1, 2)$,
  `not_tangentialMean_sub_arithMean_isBigO_inv_sq` shows that the remainder is not
  $\mathcal{O}(\delta^{-2})$, while the limit $\lim_{\delta \to \infty}
  \mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y})$ (Section II.A Eq. (9), line 127;
  Appendix Eq. (68), line 495) remains valid.
-/

public section

open Filter Topology Asymptotics Real

namespace Papers.arxiv_2405_09283

/-! ### Algebraic factoring and Taylor expansion -/

/-- **Algebraic factoring of the shifted product.** For `0 < n`, `0 < δ`, and `0 ≤ δ + y i`,
`(∏ i, (δ + y i)) ^ ((n : ℝ)⁻¹) = δ * ∏ i, (1 + y i / δ) ^ ((n : ℝ)⁻¹)`. -/
theorem prod_add_rpow_inv_natCast_eq {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {y : Fin n → ℝ} (hδy : ∀ i, 0 ≤ δ + y i) :
    (∏ i, (δ + y i)) ^ ((n : ℝ)⁻¹) = δ * ∏ i, (1 + y i / δ) ^ ((n : ℝ)⁻¹) := by
  have hterm : ∀ i, δ + y i = δ * (1 + y i / δ) := fun i ↦ by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
  have h1y : ∀ i, 0 ≤ 1 + y i / δ := fun i ↦ by
    rw [← div_self hδ.ne', ← add_div]
    exact div_nonneg (hδy i) hδ.le
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [mul_rpow (pow_nonneg hδ.le n) (Finset.prod_nonneg fun i _ ↦ h1y i),
    pow_rpow_inv_natCast hδ.le hn.ne', finsetProd_rpow _ _ fun i _ ↦ h1y i]

/-- Factoring form of `tangentialMean` for `0 < n`, `0 < δ`, and `0 ≤ δ + y i`. -/
theorem tangentialMean_eq_mul_prod_sub_one {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {y : Fin n → ℝ} (hδy : ∀ i, 0 ≤ δ + y i) :
    tangentialMean y δ = δ * (∏ i, (1 + y i / δ) ^ ((n : ℝ)⁻¹) - 1) := by
  rw [tangentialMean_def, prod_add_rpow_inv_natCast_eq hn hδ hδy]
  ring

/-- Factoring form of `weightedTangentialMean` when weights sum to `1`. -/
theorem weightedTangentialMean_eq_mul_prod_sub_one {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw' : ∑ i ∈ s, w i = 1) {δ : ℝ} (hδ : 0 < δ) (hδy : ∀ i ∈ s, 0 ≤ δ + y i) :
    weightedTangentialMean s w y δ = δ * (∏ i ∈ s, (1 + y i / δ) ^ w i - 1) := by
  have hprod : ∏ i ∈ s, (δ + y i) ^ w i = δ * ∏ i ∈ s, (1 + y i / δ) ^ w i := by
    have hcongr : ∏ i ∈ s, (δ + y i) ^ w i = ∏ i ∈ s, (δ ^ w i * (1 + y i / δ) ^ w i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h1y : 0 ≤ 1 + y i / δ := by
        rw [← div_self hδ.ne', ← add_div]
        exact div_nonneg (hδy i hi) hδ.le
      rw [← mul_rpow hδ.le h1y, mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
    rw [hcongr, Finset.prod_mul_distrib, ← rpow_sum_of_pos hδ w, hw', rpow_one]
  rw [weightedTangentialMean_def, hprod]
  ring

/-- **Second-order Taylor expansion of `(1 + t) ^ p` at `t = 0`.** -/
theorem one_add_rpow_taylor_isBigO (p : ℝ) :
    (fun t : ℝ ↦ (1 + t) ^ p - (1 + p * t + (p * (p - 1) / 2) * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  have h := (one_add_rpow_hasFPowerSeriesAt_zero (a := p)).isBigO_sub_partialSum_pow 3
  have hchoose2 : Ring.choose p 2 = p * (p - 1) / 2 := by
    rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right, descPochhammer_one]
    simp only [Nat.factorial_two, Nat.cast_ofNat, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_one, pow_zero, pow_one, one_smul, Nat.cast_one]
    ring
  have hps : ∀ t : ℝ, (binomialSeries ℝ p).partialSum 3 t =
      1 + p * t + (p * (p - 1) / 2) * t ^ 2 := fun t ↦ by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, binomialSeries_apply, smul_eq_mul, Ring.choose_zero_right,
      Ring.choose_one_right, hchoose2, List.ofFn_zero, List.ofFn_succ, List.prod_nil,
      List.prod_cons]
    ring
  rw [← isBigO_norm_right]
  simpa only [zero_add, hps, ← norm_pow] using h

/-- **Second-order Taylor expansion of `(1 + t) ^ (1 / n)` at `t = 0`.** -/
theorem one_add_rpow_inv_natCast_taylor_isBigO (n : ℕ) :
    (fun t : ℝ ↦ (1 + t) ^ ((n : ℝ)⁻¹) -
      (1 + t / n + ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ - 1) / 2) * t ^ 2)) =O[𝓝 0] fun t ↦ t ^ 3 := by
  simpa only [inv_mul_eq_div] using one_add_rpow_taylor_isBigO ((n : ℝ)⁻¹)

/-- **First-order Taylor expansion of `(1 + t) ^ p` at `t = 0`.** -/
theorem one_add_rpow_first_order_isBigO (p : ℝ) :
    (fun t : ℝ ↦ (1 + t) ^ p - (1 + p * t)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  have h := (one_add_rpow_hasFPowerSeriesAt_zero (a := p)).isBigO_sub_partialSum_pow 2
  have hps : ∀ t : ℝ, (binomialSeries ℝ p).partialSum 2 t = 1 + p * t := fun t ↦ by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, binomialSeries_apply, smul_eq_mul, Ring.choose_zero_right,
      Ring.choose_one_right, List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons]
    ring
  rw [← isBigO_norm_right]
  simpa only [zero_add, hps, ← norm_pow] using h

/-- First-order asymptotic expansion of `(1 + x / δ) ^ (1 / n)` as `δ → ∞`. -/
theorem one_add_div_rpow_inv_natCast_isBigO (n : ℕ) (x : ℝ) :
    (fun δ : ℝ ↦ (1 + x / δ) ^ ((n : ℝ)⁻¹) - (1 + x / (n * δ))) =O[atTop]
      fun δ ↦ (δ ^ 2)⁻¹ := by
  have htend : Tendsto (fun δ : ℝ ↦ x / δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcomp := (one_add_rpow_first_order_isBigO ((n : ℝ)⁻¹)).comp_tendsto htend
  have hcongr : (fun δ : ℝ ↦ (1 + x / δ) ^ ((n : ℝ)⁻¹) - (1 + (n : ℝ)⁻¹ * (x / δ))) =
      fun δ : ℝ ↦ (1 + x / δ) ^ ((n : ℝ)⁻¹) - (1 + x / (n * δ)) := by
    ext δ
    ring
  rw [Function.comp_def, hcongr] at hcomp
  have hrhs : (fun δ : ℝ ↦ (x / δ) ^ 2) =O[atTop] fun δ ↦ (δ ^ 2)⁻¹ := by
    have hconst : (fun δ : ℝ ↦ x ^ 2 * (δ ^ 2)⁻¹) =O[atTop] fun δ ↦ (δ ^ 2)⁻¹ :=
      (isBigO_refl (fun δ : ℝ ↦ (δ ^ 2)⁻¹) atTop).const_mul_left (x ^ 2)
    refine hconst.congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
    ring
  exact hcomp.trans hrhs

/-! ### Large-`δ` asymptotics, convergence limit, and remainder counterexample -/

private theorem isBigO_finset_prod_one {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, f i =O[l] (1 : α → ℝ)) :
    (fun x ↦ ∏ i ∈ s, f i x) =O[l] (1 : α → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isBigO_refl (1 : α → ℝ) l
  | insert a s ha ih =>
    have hfa : f a =O[l] (1 : α → ℝ) := hf a (Finset.mem_insert_self a s)
    have hfs : (fun x ↦ ∏ i ∈ s, f i x) =O[l] (1 : α → ℝ) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using (hfa.mul hfs).congr_right fun _ ↦ one_mul _

private theorem prod_sub_prod_isBigO {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f g : ι → α → ℝ} {r : α → ℝ}
    (hf : ∀ i ∈ s, f i =O[l] (1 : α → ℝ))
    (hg : ∀ i ∈ s, g i =O[l] (1 : α → ℝ))
    (hfg : ∀ i ∈ s, (fun x ↦ f i x - g i x) =O[l] r) :
    (fun x ↦ ∏ i ∈ s, f i x - ∏ i ∈ s, g i x) =O[l] r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBigO_zero]
  | insert a s ha ih =>
    have hF : (fun x ↦ ∏ i ∈ s, f i x) =O[l] (1 : α → ℝ) :=
      isBigO_finset_prod_one s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h1 : (fun x ↦ (f a x - g a x) * ∏ i ∈ s, f i x) =O[l] r := by
      simpa only [Pi.mul_apply, Pi.one_apply, mul_one] using
        (hfg a (Finset.mem_insert_self a s)).mul hF
    have h2 : (fun x ↦ g a x * (∏ i ∈ s, f i x - ∏ i ∈ s, g i x)) =O[l] r := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul] using
        (hg a (Finset.mem_insert_self a s)).mul
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
    have hcomb := h1.add h2
    refine hcomb.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    simp_rw [Finset.prod_insert ha]
    ring

private theorem prod_one_add_taylor_isBigO {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (fun t : ℝ ↦ ∏ i ∈ s, (1 + a i * t + b i * t ^ 2) -
      (1 + (∑ i ∈ s, a i) * t +
        (∑ i ∈ s, b i + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBigO_zero]
  | insert x s hx ih =>
    set A : ℝ := ∑ i ∈ s, a i
    set B : ℝ := ∑ i ∈ s, b i
    set A2 : ℝ := ∑ i ∈ s, a i ^ 2
    set C : ℝ := B + (A ^ 2 - A2) / 2
    have hlin : (fun t : ℝ ↦ 1 + a x * t + b x * t ^ 2) =O[𝓝 0] (1 : ℝ → ℝ) :=
      ((by fun_prop :
        Continuous (fun t : ℝ ↦ 1 + a x * t + b x * t ^ 2)).continuousAt.tendsto.isBigO_one ℝ)
    have hrem1 : (fun t : ℝ ↦ (1 + a x * t + b x * t ^ 2) *
        (∏ i ∈ s, (1 + a i * t + b i * t ^ 2) - (1 + A * t + C * t ^ 2))) =O[𝓝 0]
        fun t ↦ t ^ 3 := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul] using hlin.mul ih
    have hpoly_bd : (fun t : ℝ ↦ a x * C + b x * A + b x * C * t) =O[𝓝 0] (1 : ℝ → ℝ) :=
      ((by fun_prop :
        Continuous (fun t : ℝ ↦ a x * C + b x * A + b x * C * t)).continuousAt.tendsto.isBigO_one ℝ)
    have hrem2 : (fun t : ℝ ↦ (a x * C + b x * A + b x * C * t) * t ^ 3) =O[𝓝 0]
        fun t ↦ t ^ 3 := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul] using
        hpoly_bd.mul (isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0))
    have hsum := hrem1.add hrem2
    refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp_rw [Finset.prod_insert hx, Finset.sum_insert hx]
    dsimp only [A, B, A2, C]
    ring

private theorem prod_one_add_mul_rpow_taylor_isBigO {ι : Type*} (s : Finset ι)
    (w y : ι → ℝ) :
    (fun t : ℝ ↦ ∏ i ∈ s, (1 + y i * t) ^ w i -
      (1 + (∑ i ∈ s, w i * y i) * t +
        (((∑ i ∈ s, w i * y i) ^ 2 - ∑ i ∈ s, w i * y i ^ 2) / 2) * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  let f : ι → ℝ → ℝ := fun i t ↦ (1 + y i * t) ^ w i
  let g : ι → ℝ → ℝ := fun i t ↦
    1 + (w i * y i) * t + (w i * (w i - 1) / 2 * y i ^ 2) * t ^ 2
  have hf : ∀ i ∈ s, f i =O[𝓝 0] (1 : ℝ → ℝ) := fun i _ ↦ by
    have hcont : ContinuousAt (f i) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl ?_)
      · fun_prop
      · simp
    exact hcont.tendsto.isBigO_one ℝ
  have hg : ∀ i ∈ s, g i =O[𝓝 0] (1 : ℝ → ℝ) := fun i _ ↦
    ((by fun_prop : Continuous (g i)).continuousAt.tendsto.isBigO_one ℝ)
  have hfg : ∀ i ∈ s, (fun t ↦ f i t - g i t) =O[𝓝 0] fun t ↦ t ^ 3 := fun i _ ↦ by
    have htend : Tendsto (fun t : ℝ ↦ y i * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 0)).const_mul (y i)
    have hcomp := (one_add_rpow_taylor_isBigO (w i)).comp_tendsto htend
    have hcongr : (fun t : ℝ ↦ (1 + y i * t) ^ w i -
        (1 + w i * (y i * t) + w i * (w i - 1) / 2 * (y i * t) ^ 2)) =
        fun t ↦ f i t - g i t := by
      ext t
      dsimp only [f, g]
      ring
    rw [Function.comp_def, hcongr] at hcomp
    have hrhs : (fun t : ℝ ↦ (y i * t) ^ 3) =O[𝓝 0] fun t ↦ t ^ 3 := by
      have hconst := (isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left (y i ^ 3)
      refine hconst.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      ring
    exact hcomp.trans hrhs
  have hprod := prod_sub_prod_isBigO s hf hg hfg
  have hpoly := prod_one_add_taylor_isBigO s (fun i ↦ w i * y i)
    (fun i ↦ w i * (w i - 1) / 2 * y i ^ 2)
  have hcoeff : ∑ i ∈ s, w i * (w i - 1) / 2 * y i ^ 2 +
      ((∑ i ∈ s, w i * y i) ^ 2 - ∑ i ∈ s, (w i * y i) ^ 2) / 2 =
      ((∑ i ∈ s, w i * y i) ^ 2 - ∑ i ∈ s, w i * y i ^ 2) / 2 := by
    have h1 : ∀ i ∈ s, w i * (w i - 1) / 2 * y i ^ 2 =
        (w i * y i) ^ 2 / 2 - w i * y i ^ 2 / 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    ring
  rw [hcoeff] at hpoly
  dsimp only [f, g] at hprod
  simpa only [sub_add_sub_cancel] using hprod.add hpoly

private theorem inv_sq_isBigO_inv_atTop :
    (fun δ : ℝ ↦ (δ ^ 2)⁻¹) =O[atTop] fun δ ↦ δ⁻¹ := by
  refine isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sq_pos_of_pos hδ0)),
    abs_of_pos (inv_pos.2 hδ0), one_mul]
  exact inv_anti₀ hδ0 (by nlinarith)

/-- **Second-order asymptotic expansion of `weightedTangentialMean` as `δ → ∞`.**
When weights sum to `1`,
$$\mathrm{TM}_w(\mathbf{y}, \delta) = \mathrm{AM}_w(\mathbf{y}) -
  \frac{1}{2} \left(\sum_{i \in s} w_i (y_i - \mathrm{AM}_w(\mathbf{y}))^2\right) \delta^{-1}
  + \mathcal{O}(\delta^{-2}).$$ -/
theorem weightedTangentialMean_sub_weightedArithMean_asymptotics {ι : Type*} (s : Finset ι)
    {w y : ι → ℝ} (hw' : ∑ i ∈ s, w i = 1) :
    (fun δ : ℝ ↦ weightedTangentialMean s w y δ -
      (weightedArithMean s w y -
        ((∑ i ∈ s, w i * (y i - weightedArithMean s w y) ^ 2) / 2) * δ⁻¹)) =O[atTop]
      fun δ ↦ (δ ^ 2)⁻¹ := by
  set μ : ℝ := weightedArithMean s w y
  set V : ℝ := ∑ i ∈ s, w i * (y i - μ) ^ 2
  have hvar : ((∑ i ∈ s, w i * y i) ^ 2 - ∑ i ∈ s, w i * y i ^ 2) / 2 = -(V / 2) := by
    have hV : V = ∑ i ∈ s, w i * y i ^ 2 - μ ^ 2 := by
      have hexp : ∀ i ∈ s, w i * (y i - μ) ^ 2 =
          w i * y i ^ 2 - 2 * μ * (w i * y i) + μ ^ 2 * w i := fun i _ ↦ by ring
      rw [show V = ∑ i ∈ s, w i * (y i - μ) ^ 2 from rfl, Finset.sum_congr rfl hexp,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw', ← weightedArithMean_def]
      change ∑ i ∈ s, w i * y i ^ 2 - 2 * μ * μ + μ ^ 2 * 1 = ∑ i ∈ s, w i * y i ^ 2 - μ ^ 2
      ring
    rw [hV, ← weightedArithMean_def]
    ring
  have hcomp := (prod_one_add_mul_rpow_taylor_isBigO s w y).comp_tendsto tendsto_inv_atTop_zero
  rw [hvar, ← weightedArithMean_def] at hcomp
  have hmul : (fun δ : ℝ ↦ δ * (∏ i ∈ s, (1 + y i * δ⁻¹) ^ w i -
      (1 + μ * δ⁻¹ + -(V / 2) * (δ⁻¹) ^ 2))) =O[atTop] fun δ ↦ δ * (δ⁻¹) ^ 3 :=
    (isBigO_refl (fun δ : ℝ ↦ δ) atTop).mul hcomp
  have hev_pos : ∀ᶠ δ : ℝ in atTop, 0 < δ ∧ ∀ i ∈ s, 0 < δ + y i := by
    refine (eventually_gt_atTop 0).and ((Finset.eventually_all s).2 fun i _ ↦ ?_)
    exact (tendsto_atTop_add_const_right atTop (y i) tendsto_id).eventually
      (eventually_gt_atTop (0 : ℝ))
  refine hmul.congr' ?_ ?_
  · filter_upwards [hev_pos] with δ ⟨hδ, hδy⟩
    have hfact := weightedTangentialMean_eq_mul_prod_sub_one s hw' hδ
      fun i hi ↦ (hδy i hi).le
    simp only [div_eq_mul_inv] at hfact
    rw [hfact]
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    have hδne : δ ≠ 0 := hδ.ne'
    field_simp

/-- **Second-order asymptotic expansion of `tangentialMean` as `δ → ∞`.**
For `0 < n`,
$$\mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y}) -
  \frac{\sum_{i=1}^n (y_i - \mathrm{AM}(\mathbf{y}))^2}{2n} \, \delta^{-1}
  + \mathcal{O}(\delta^{-2}).$$ -/
theorem tangentialMean_sub_arithMean_asymptotics {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (fun δ : ℝ ↦ tangentialMean y δ -
      (arithMean y - ((∑ i, (y i - arithMean y) ^ 2) / (2 * n)) * δ⁻¹)) =O[atTop]
      fun δ ↦ (δ ^ 2)⁻¹ := by
  have h := weightedTangentialMean_sub_weightedArithMean_asymptotics Finset.univ
    (w := fun _ ↦ (n : ℝ)⁻¹) (y := y) (by simp [hn.ne'])
  have hvar : (∑ i : Fin n, (n : ℝ)⁻¹ * (y i - arithMean y) ^ 2) / 2 =
      (∑ i, (y i - arithMean y) ^ 2) / (2 * n) := by
    rw [← Finset.mul_sum]
    ring
  rw [← arithMean_eq_weightedArithMean, hvar] at h
  have hev : ∀ᶠ δ : ℝ in atTop, ∀ i : Fin n, 0 ≤ δ + y i :=
    eventually_all.2 fun i ↦
      (tendsto_atTop_add_const_right atTop (y i) tendsto_id).eventually
        (eventually_ge_atTop (0 : ℝ))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with δ hδy
  rw [tangentialMean_eq_weightedTangentialMean hδy]

/-- **Repaired first-order asymptotic bound (weighted).**
$\mathrm{TM}_w(\mathbf{y}, \delta) = \mathrm{AM}_w(\mathbf{y}) + \mathcal{O}(\delta^{-1})$
as $\delta \to \infty$. -/
theorem weightedTangentialMean_sub_weightedArithMean_isBigO_inv {ι : Type*} (s : Finset ι)
    {w y : ι → ℝ} (hw' : ∑ i ∈ s, w i = 1) :
    (fun δ : ℝ ↦ weightedTangentialMean s w y δ - weightedArithMean s w y) =O[atTop]
      fun δ ↦ δ⁻¹ := by
  set C : ℝ := (∑ i ∈ s, w i * (y i - weightedArithMean s w y) ^ 2) / 2
  have h2 := (weightedTangentialMean_sub_weightedArithMean_asymptotics s hw' (y := y)).trans
    inv_sq_isBigO_inv_atTop
  have h1 : (fun δ : ℝ ↦ -(C * δ⁻¹)) =O[atTop] fun δ ↦ δ⁻¹ :=
    ((isBigO_refl (fun δ : ℝ ↦ δ⁻¹) atTop).const_mul_left C).neg_left
  refine (h2.add h1).congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
  dsimp only [C]
  ring

/-- **Repaired first-order asymptotic bound.**
For `0 < n`, $\mathrm{TM}(\mathbf{y}, \delta) = \mathrm{AM}(\mathbf{y}) + \mathcal{O}(\delta^{-1})$
as $\delta \to \infty$. -/
theorem tangentialMean_sub_arithMean_isBigO_inv {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (fun δ : ℝ ↦ tangentialMean y δ - arithMean y) =O[atTop] fun δ ↦ δ⁻¹ := by
  set C : ℝ := (∑ i, (y i - arithMean y) ^ 2) / (2 * n)
  have h2 := (tangentialMean_sub_arithMean_asymptotics hn y).trans inv_sq_isBigO_inv_atTop
  have h1 : (fun δ : ℝ ↦ -(C * δ⁻¹)) =O[atTop] fun δ ↦ δ⁻¹ :=
    ((isBigO_refl (fun δ : ℝ ↦ δ⁻¹) atTop).const_mul_left C).neg_left
  refine (h2.add h1).congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
  dsimp only [C]
  ring

/-- **Convergence of the weighted tangential mean as `δ → ∞`.** -/
theorem tendsto_weightedTangentialMean_atTop {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw' : ∑ i ∈ s, w i = 1) :
    Tendsto (fun δ : ℝ ↦ weightedTangentialMean s w y δ) atTop
      (𝓝 (weightedArithMean s w y)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact (weightedTangentialMean_sub_weightedArithMean_isBigO_inv s hw').trans_tendsto
    tendsto_inv_atTop_zero

/-- **Convergence of the tangential mean to the arithmetic mean as `δ → ∞`.**
For `0 < n` and any `y : Fin n → ℝ`, $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) =
\mathrm{AM}(\mathbf{y})$. -/
theorem tendsto_tangentialMean_atTop {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    Tendsto (fun δ : ℝ ↦ tangentialMean y δ) atTop (𝓝 (arithMean y)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact (tangentialMean_sub_arithMean_isBigO_inv hn y).trans_tendsto tendsto_inv_atTop_zero

/-- **Exact characterization of the $\mathcal{O}(\delta^{-2})$ remainder.**
For `0 < n`, $\mathrm{TM}(\mathbf{y}, \delta) - \mathrm{AM}(\mathbf{y}) = \mathcal{O}(\delta^{-2})$
as $\delta \to \infty$ if and only if all entries of `y` are equal. -/
theorem tangentialMean_sub_arithMean_isBigO_inv_sq_iff {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ((fun δ : ℝ ↦ tangentialMean y δ - arithMean y) =O[atTop] fun δ ↦ (δ ^ 2)⁻¹) ↔
      ∀ i j, y i = y j := by
  constructor
  · intro hO
    set S : ℝ := ∑ i, (y i - arithMean y) ^ 2
    set C : ℝ := S / (2 * n)
    have hsub : (fun δ : ℝ ↦ C * δ⁻¹) =O[atTop] fun δ ↦ (δ ^ 2)⁻¹ := by
      have hdiff := (tangentialMean_sub_arithMean_asymptotics hn y).sub hO
      refine hdiff.congr' (Eventually.of_forall fun δ ↦ ?_) EventuallyEq.rfl
      dsimp only [C, S]
      ring
    have hC0 : C = 0 := by
      by_contra hC
      have hid : (fun δ : ℝ ↦ δ) =O[atTop] (1 : ℝ → ℝ) := by
        have hmul := ((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) atTop).mul hsub).const_mul_left C⁻¹
        refine hmul.congr' ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
          have hδne : δ ≠ 0 := hδ.ne'
          field_simp
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
          have hδne : δ ≠ 0 := hδ.ne'
          simp [hδne]
      obtain ⟨M, hM⟩ := hid.bound
      obtain ⟨δ, hδ1, hδ2, hle⟩ :=
        ((eventually_gt_atTop M).and ((eventually_gt_atTop (0 : ℝ)).and hM)).exists
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hδ2] at hle
      linarith
    have hS0 : S = 0 := by
      have hden : (2 * n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn.ne')
      exact (div_eq_zero_iff.1 hC0).resolve_right hden
    have hsq0 : ∀ i, y i - arithMean y = 0 := fun i ↦
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).1
        hS0 i (Finset.mem_univ i))
    intro i j
    rw [sub_eq_zero.1 (hsq0 i), sub_eq_zero.1 (hsq0 j)]
  · intro hconst
    have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rcases hne with ⟨i₀⟩
    have hy : y = fun _ ↦ y i₀ := funext fun i ↦ hconst i i₀
    rw [hy, arithMean_const hn]
    have hev : (fun δ : ℝ ↦ tangentialMean (fun _ : Fin n ↦ y i₀) δ - y i₀) =ᶠ[atTop]
        (0 : ℝ → ℝ) := by
      have hev_nonneg : ∀ᶠ δ : ℝ in atTop, 0 ≤ δ + y i₀ :=
        (tendsto_atTop_add_const_right atTop (y i₀) tendsto_id).eventually (eventually_ge_atTop 0)
      filter_upwards [hev_nonneg] with δ hδ
      rw [tangentialMean_const hn hδ, sub_self, Pi.zero_apply]
    exact (isBigO_zero (fun δ : ℝ ↦ (δ ^ 2)⁻¹) atTop).congr' hev.symm EventuallyEq.rfl

/-- **Second-order remainder counterexample.** For $N = 2$ and the positive-integer vector
$\mathbf{y} = (1, 2)$, $\mathrm{TM}(\mathbf{y}, \delta) - \mathrm{AM}(\mathbf{y})$ is not
$\mathcal{O}(\delta^{-2})$ as $\delta \to \infty$. -/
theorem not_tangentialMean_sub_arithMean_isBigO_inv_sq :
    ¬ (fun δ : ℝ ↦ tangentialMean ![(1 : ℝ), 2] δ - arithMean ![1, 2]) =O[atTop]
      fun δ ↦ (δ ^ 2)⁻¹ := by
  rw [tangentialMean_sub_arithMean_isBigO_inv_sq_iff (by norm_num)]
  intro h
  have h01 := h 0 1
  norm_num at h01

end Papers.arxiv_2405_09283
