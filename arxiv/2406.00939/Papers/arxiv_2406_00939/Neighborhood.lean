module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Section II: Convex Preliminaries, $f$-Divergences, and Quasi-$\varepsilon$-Neighborhoods

Formalization of Section II of Yu–Wei–Zhang (`arXiv:2406.00939v1`), covering:

* **Section II.A (Convex Functions and Taylor Remainders)**: one-sided derivatives
  `convexLeftDeriv` and `convexRightDeriv`, monotonicity and one-sided continuity
  (`convexLeftDeriv_le_convexRightDeriv`, `monotoneOn_convexLeftDeriv`,
  `monotoneOn_convexRightDeriv`, `tendsto_convexRightDeriv_nhdsGT`,
  `tendsto_convexLeftDeriv_nhdsLT`, `convexRightDeriv_eq_deriv`, `convexLeftDeriv_eq_deriv`),
  first-order convex Taylor remainders `convexTaylorPlus` and `convexTaylorMinus`, and
  higher-order Taylor remainder identities (`taylor_lagrange_order_three`,
  `taylor_order_two_eq_integral`).
* **Section II.B ($f$-Divergences and Canonical Bridges)**: dual generator `dualGen`, affine
  shift `affineShift`, duality `fDiv_dualGen`, invariance `fDiv_affineShift`, boundary sum
  invariance `tendsto_affineShift_add_dualGen`, and exact bridges from
  `InformationTheory.fDiv` to `ProbabilityTheory.probTvDist`, base-2 KL divergence
  `klDivBase2`, real Pearson $\chi^2$-divergence `chiSqDivReal`, base-2 Jeffreys divergence
  `jeffreysDivBase2`, Hellinger divergence of order $\alpha$ `hellingerOrderDiv`, and base-2
  Jensen–Shannon divergence `jsDivBase2`.
* **Section II.C (Generalized Quasi-$\varepsilon_{(M,m)}$-Neighborhood)**: relative
  perturbation `relPerturb`, quadratic coefficients `deltaCoeff`, `deltaPi`, `deltaPiCompl`,
  second-order Taylor remainder `tailTaylorRemainder` with exact third-derivative integral form
  `tailTaylorRemainder_eq_integral_thirdDeriv`, neighborhood predicates `IsInGenQuasiEps`,
  `GenQuasiEpsRemainderBound`, `IsInLocalQuasiEps`, `quasiEpsBall`, Remarks 1 and 3
  (`mul_le_one_of_isInGenQuasiEps`, `chiSqDivReal_le_of_isInGenQuasiEps`), and concrete
  Bernoulli non-vacuity witnesses on `Bool`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Section II.A: One-sided derivatives and Taylor remainders of convex functions -/

section ConvexFunctions

/-- Left derivative $f'_-(s)$ of `f : ℝ → ℝ` at `s`. -/
noncomputable def convexLeftDeriv (f : ℝ → ℝ) (s : ℝ) : ℝ := derivWithin f (Set.Iio s) s

/-- Right derivative $f'_+(s)$ of `f : ℝ → ℝ` at `s`. -/
noncomputable def convexRightDeriv (f : ℝ → ℝ) (s : ℝ) : ℝ := derivWithin f (Set.Ioi s) s

/-- Definitional unfolding of `convexLeftDeriv`. -/
theorem convexLeftDeriv_def (f : ℝ → ℝ) (s : ℝ) :
    convexLeftDeriv f s = derivWithin f (Set.Iio s) s := rfl

/-- Definitional unfolding of `convexRightDeriv`. -/
theorem convexRightDeriv_def (f : ℝ → ℝ) (s : ℝ) :
    convexRightDeriv f s = derivWithin f (Set.Ioi s) s := rfl

/-- Difference quotient convergence to `convexRightDeriv f s` as `t ↓ s`. -/
theorem tendsto_slope_convexRightDeriv {f : ℝ → ℝ} {u : Set ℝ}
    (hf : ConvexOn ℝ u f) {s : ℝ} (hs : s ∈ interior u) :
    Tendsto (fun t ↦ (f t - f s) / (t - s)) (𝓝[>] s) (𝓝 (convexRightDeriv f s)) := by
  rw [convexRightDeriv_def]
  exact ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hs)).congr fun t ↦ slope_def_field f s t

/-- Difference quotient convergence to `convexLeftDeriv f s` as `t ↑ s`. -/
theorem tendsto_slope_convexLeftDeriv {f : ℝ → ℝ} {u : Set ℝ}
    (hf : ConvexOn ℝ u f) {s : ℝ} (hs : s ∈ interior u) :
    Tendsto (fun t ↦ (f t - f s) / (t - s)) (𝓝[<] s) (𝓝 (convexLeftDeriv f s)) := by
  rw [convexLeftDeriv_def]
  exact ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hf.hasDerivWithinAt_leftDeriv_of_mem_interior hs)).congr fun t ↦ slope_def_field f s t

/-- For any convex function on `u`, `convexLeftDeriv f s ≤ convexRightDeriv f s` on `interior u`. -/
theorem convexLeftDeriv_le_convexRightDeriv {f : ℝ → ℝ} {u : Set ℝ}
    (hf : ConvexOn ℝ u f) {s : ℝ} (hs : s ∈ interior u) :
    convexLeftDeriv f s ≤ convexRightDeriv f s := hf.leftDeriv_le_rightDeriv_of_mem_interior hs

/-- Left derivative of a convex function is monotone nondecreasing on `interior u`. -/
theorem monotoneOn_convexLeftDeriv {f : ℝ → ℝ} {u : Set ℝ} (hf : ConvexOn ℝ u f) :
    MonotoneOn (convexLeftDeriv f) (interior u) := hf.monotoneOn_leftDeriv

/-- Right derivative of a convex function is monotone nondecreasing on `interior u`. -/
theorem monotoneOn_convexRightDeriv {f : ℝ → ℝ} {u : Set ℝ} (hf : ConvexOn ℝ u f) :
    MonotoneOn (convexRightDeriv f) (interior u) := hf.monotoneOn_rightDeriv

/-- Right continuity of `convexRightDeriv f` at any interior point `s ∈ interior u`. -/
theorem tendsto_convexRightDeriv_nhdsGT {f : ℝ → ℝ} {u : Set ℝ}
    (hf : ConvexOn ℝ u f) {s : ℝ} (hs : s ∈ interior u) :
    Tendsto (convexRightDeriv f) (𝓝[>] s) (𝓝 (convexRightDeriv f s)) := by
  obtain ⟨a, b, hsab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hs)
  have hIoo : Set.Ioo s b ⊆ interior u :=
    (Set.Ioo_subset_Ioo hsab.1.le le_rfl).trans (isOpen_Ioo.subset_interior_iff.mpr hab)
  have hbdd : BddBelow (convexRightDeriv f '' Set.Ioo s b) := ⟨convexRightDeriv f s,
    fun _ ⟨z, hz, hz'⟩ ↦ hz' ▸ monotoneOn_convexRightDeriv hf hs (hIoo hz) hz.1.le⟩
  set L := sInf (convexRightDeriv f '' Set.Ioo s b)
  have htend : Tendsto (convexRightDeriv f) (𝓝[>] s) (𝓝 L) :=
    ((monotoneOn_convexRightDeriv hf).mono hIoo).tendsto_nhdsWithin_Ioo_right
      ⟨(s + b) / 2, by linarith [hsab.2], by linarith [hsab.2]⟩ hbdd
  have hL_le : L ≤ convexRightDeriv f s := by
    refine ge_of_tendsto (tendsto_slope_convexRightDeriv hf hs) ?_
    filter_upwards [Ioo_mem_nhdsGT hsab.2] with y hy
    refine (le_div_iff₀ (sub_pos.mpr hy.1)).mpr <| le_of_tendsto_of_tendsto
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi s)))
      (tendsto_const_nhds.sub ((hf.continuousOn_interior.continuousAt
        (isOpen_interior.mem_nhds hs)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi s)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    have hx_sub : x ∈ Set.Ioo s b := ⟨hx.1, hx.2.trans hy.2⟩
    have hxr : convexRightDeriv f x ≤ (f y - f x) / (y - x) := by
      simpa [convexRightDeriv_def, slope_def_field] using
        hf.rightDeriv_le_slope_of_mem_interior (hIoo hx_sub) (interior_subset (hIoo hy)) hx.2
    have hxy : 0 < y - x := sub_pos.mpr hx.2
    simpa [div_mul_cancel₀ _ hxy.ne'] using
      mul_le_mul_of_nonneg_right ((csInf_le hbdd ⟨x, hx_sub, rfl⟩).trans hxr) hxy.le
  have hge_L : convexRightDeriv f s ≤ L :=
    le_csInf ⟨convexRightDeriv f ((s + b) / 2), ⟨_, ⟨by linarith [hsab.2],
      by linarith [hsab.2]⟩, rfl⟩⟩
      fun _ ⟨z, hz, hz'⟩ ↦ hz' ▸ monotoneOn_convexRightDeriv hf hs (hIoo hz) hz.1.le
  rwa [le_antisymm hL_le hge_L] at htend

/-- Left continuity of `convexLeftDeriv f` at any interior point `s ∈ interior u`. -/
theorem tendsto_convexLeftDeriv_nhdsLT {f : ℝ → ℝ} {u : Set ℝ}
    (hf : ConvexOn ℝ u f) {s : ℝ} (hs : s ∈ interior u) :
    Tendsto (convexLeftDeriv f) (𝓝[<] s) (𝓝 (convexLeftDeriv f s)) := by
  obtain ⟨a, b, hsab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hs)
  have hIoo : Set.Ioo a s ⊆ interior u :=
    (Set.Ioo_subset_Ioo le_rfl hsab.2.le).trans (isOpen_Ioo.subset_interior_iff.mpr hab)
  have hbdd : BddAbove (convexLeftDeriv f '' Set.Ioo a s) := ⟨convexLeftDeriv f s,
    fun _ ⟨z, hz, hz'⟩ ↦ hz' ▸ monotoneOn_convexLeftDeriv hf (hIoo hz) hs hz.2.le⟩
  set L := sSup (convexLeftDeriv f '' Set.Ioo a s)
  have htend : Tendsto (convexLeftDeriv f) (𝓝[<] s) (𝓝 L) :=
    ((monotoneOn_convexLeftDeriv hf).mono hIoo).tendsto_nhdsWithin_Ioo_left
      ⟨(a + s) / 2, by linarith [hsab.1], by linarith [hsab.1]⟩ hbdd
  have h_le_L : convexLeftDeriv f s ≤ L := by
    refine le_of_tendsto (tendsto_slope_convexLeftDeriv hf hs) ?_
    filter_upwards [Ioo_mem_nhdsLT hsab.1] with y hy
    have hdiv : (f s - f y) / (s - y) ≤ L := by
      refine (div_le_iff₀ (sub_pos.mpr hy.2)).mpr <| le_of_tendsto_of_tendsto
        (((hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hs)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio s))).sub tendsto_const_nhds)
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio s))) ?_
      filter_upwards [Ioo_mem_nhdsLT hy.2] with x hx
      have hx_sub : x ∈ Set.Ioo a s := ⟨hy.1.trans hx.1, hx.2⟩
      have hsl : (f x - f y) / (x - y) ≤ convexLeftDeriv f x := by
        simpa [convexLeftDeriv_def, slope_def_field, slope_comm] using
          hf.slope_le_leftDeriv_of_mem_interior (interior_subset (hIoo hy)) (hIoo hx_sub) hx.1
      have hxy : 0 < x - y := sub_pos.mpr hx.1
      simpa [div_mul_cancel₀ _ hxy.ne'] using
        mul_le_mul_of_nonneg_right (hsl.trans (le_csSup hbdd ⟨x, hx_sub, rfl⟩)) hxy.le
    rwa [← neg_div_neg_eq, neg_sub, neg_sub] at hdiv
  have hL_le : L ≤ convexLeftDeriv f s :=
    csSup_le ⟨convexLeftDeriv f ((a + s) / 2), ⟨_, ⟨by linarith [hsab.1],
      by linarith [hsab.1]⟩, rfl⟩⟩
      fun _ ⟨z, hz, hz'⟩ ↦ hz' ▸ monotoneOn_convexLeftDeriv hf (hIoo hz) hs hz.2.le
  rwa [le_antisymm hL_le h_le_L] at htend

/-- When `f` is differentiable at `s`, `convexRightDeriv f s = deriv f s`. -/
theorem convexRightDeriv_eq_deriv {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    convexRightDeriv f s = deriv f s :=
  convexRightDeriv_def f s ▸ hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)

/-- When `f` is differentiable at `s`, `convexLeftDeriv f s = deriv f s`. -/
theorem convexLeftDeriv_eq_deriv {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    convexLeftDeriv f s = deriv f s :=
  convexLeftDeriv_def f s ▸ hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio s)

/-- Right-hand first-order Taylor remainder $R^+_f(a, b) = f(b) - f(a) - f'_+(a)(b - a)$. -/
noncomputable def convexTaylorPlus (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  f b - f a - convexRightDeriv f a * (b - a)

/-- Left-hand first-order Taylor remainder $R^-_f(a, b) = f(b) - f(a) - f'_-(a)(b - a)$. -/
noncomputable def convexTaylorMinus (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  f b - f a - convexLeftDeriv f a * (b - a)

/-- Definitional unfolding of `convexTaylorPlus`. -/
theorem convexTaylorPlus_def (f : ℝ → ℝ) (a b : ℝ) :
    convexTaylorPlus f a b = f b - f a - convexRightDeriv f a * (b - a) := rfl

/-- Definitional unfolding of `convexTaylorMinus`. -/
theorem convexTaylorMinus_def (f : ℝ → ℝ) (a b : ℝ) :
    convexTaylorMinus f a b = f b - f a - convexLeftDeriv f a * (b - a) := rfl

/-- Vanishing of `convexTaylorPlus` at the diagonal `a = b`. -/
@[simp, grind =]
theorem convexTaylorPlus_self (f : ℝ → ℝ) (a : ℝ) : convexTaylorPlus f a a = 0 := by
  simp [convexTaylorPlus_def]

/-- Vanishing of `convexTaylorMinus` at the diagonal `a = b`. -/
@[simp, grind =]
theorem convexTaylorMinus_self (f : ℝ → ℝ) (a : ℝ) : convexTaylorMinus f a a = 0 := by
  simp [convexTaylorMinus_def]

/-- Right-hand first-order Taylor decomposition for `f`. -/
theorem eq_add_convexTaylorPlus (f : ℝ → ℝ) (a b : ℝ) :
    f b = f a + convexRightDeriv f a * (b - a) + convexTaylorPlus f a b := by
  rw [convexTaylorPlus_def]; ring

/-- Left-hand first-order Taylor decomposition for `f`. -/
theorem eq_add_convexTaylorMinus (f : ℝ → ℝ) (a b : ℝ) :
    f b = f a + convexLeftDeriv f a * (b - a) + convexTaylorMinus f a b := by
  rw [convexTaylorMinus_def]; ring

/-- Nonnegativity of `convexTaylorPlus f a b` for `a ≤ b` when `f` is convex on `u`. -/
theorem convexTaylorPlus_nonneg {f : ℝ → ℝ} {u : Set ℝ} (hf : ConvexOn ℝ u f)
    {a b : ℝ} (ha : a ∈ interior u) (hb : b ∈ u) (hab : a ≤ b) : 0 ≤ convexTaylorPlus f a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hsl : convexRightDeriv f a ≤ (f b - f a) / (b - a) := by
    simpa [convexRightDeriv_def, slope_def_field] using
      hf.rightDeriv_le_slope_of_mem_interior ha hb hlt
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hmul := mul_le_mul_of_nonneg_right hsl hba.le
  rw [div_mul_cancel₀ _ hba.ne'] at hmul; rw [convexTaylorPlus_def]; linarith

/-- Nonnegativity of `convexTaylorMinus f a b` for `b ≤ a` when `f` is convex on `u`. -/
theorem convexTaylorMinus_nonneg {f : ℝ → ℝ} {u : Set ℝ} (hf : ConvexOn ℝ u f)
    {a b : ℝ} (ha : a ∈ interior u) (hb : b ∈ u) (hba : b ≤ a) : 0 ≤ convexTaylorMinus f a b := by
  rcases hba.eq_or_lt with rfl | hlt
  · simp
  have hsl : (f a - f b) / (a - b) ≤ convexLeftDeriv f a := by
    simpa [convexLeftDeriv_def, slope_def_field, slope_comm] using
      hf.slope_le_leftDeriv_of_mem_interior hb ha hlt
  have hab_pos : 0 < a - b := sub_pos.mpr hlt
  have hmul := mul_le_mul_of_nonneg_right hsl hab_pos.le
  rw [div_mul_cancel₀ _ hab_pos.ne'] at hmul; rw [convexTaylorMinus_def]; linarith

private lemma iteratedDerivWithin_uIcc_eq {g : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ n g s) {a b t : ℝ} (hab : a ≠ b) (ht_uIcc : t ∈ uIcc a b)
    (ht_int : t ∈ interior s) {k : ℕ} (hk : k ≤ n) :
    iteratedDerivWithin k g (uIcc a b) t = iteratedDeriv k g t := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hab) _ ht_uIcc]
  exact (hg.contDiffAt (mem_interior_iff_mem_nhds.mp ht_int)).of_le (mod_cast hk)

private lemma iteratedDerivWithin_uIcc_one_two {g : ℝ → ℝ} {s : Set ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hg : ContDiffOn ℝ n g s) {a b : ℝ} (hne : a ≠ b) (ha : a ∈ interior s) :
    iteratedDerivWithin 1 g (uIcc a b) a = deriv g a ∧
      iteratedDerivWithin 2 g (uIcc a b) a = deriv (deriv g) a :=
  ⟨by simpa [iteratedDeriv_one] using
      iteratedDerivWithin_uIcc_eq hg hne left_mem_uIcc ha (k := 1) (by omega),
   by simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      iteratedDerivWithin_uIcc_eq hg hne left_mem_uIcc ha (k := 2) hn⟩

/-- Integral representation of `convexTaylorPlus` for $C^2$ functions on `s` with
`a ∈ interior s` and `uIcc a b ⊆ s`. -/
theorem convexTaylorPlus_eq_integral_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 2 f s) {a b : ℝ} (ha : a ∈ interior s) (hab_sub : uIcc a b ⊆ s) :
    convexTaylorPlus f a b = ∫ t in a..b, (b - t) * deriv (deriv f) t := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  have hf_at : DifferentiableAt ℝ f a :=
    (hf.contDiffAt (mem_interior_iff_mem_nhds.mp ha)).differentiableAt (by norm_num)
  have htay := taylor_integral_remainder (n := 1) (hf.mono hab_sub)
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at htay
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
    iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul,
    iteratedDerivWithin_one] at htay
  have hd1 := (iteratedDerivWithin_uIcc_one_two le_rfl hf hne ha).1
  rw [iteratedDerivWithin_one] at hd1
  rw [hd1, ← convexRightDeriv_eq_deriv hf_at] at htay
  rw [convexTaylorPlus_def, show f b - f a - convexRightDeriv f a * (b - a) =
    f b - (f a + (b - a) * convexRightDeriv f a) by ring, htay]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have ht_int : t ∈ interior s :=
    isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hab_sub) ht
  rw [div_one, iteratedDerivWithin_uIcc_eq hf hne (Ioo_subset_Icc_self ht) ht_int (k := 2) le_rfl,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Integral representation of `convexTaylorMinus` for $C^2$ functions on `s` with
`a ∈ interior s` and `uIcc a b ⊆ s`. -/
theorem convexTaylorMinus_eq_integral_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 2 f s) {a b : ℝ} (ha : a ∈ interior s) (hab_sub : uIcc a b ⊆ s) :
    convexTaylorMinus f a b = ∫ t in b..a, (t - b) * deriv (deriv f) t := by
  have hf_at : DifferentiableAt ℝ f a :=
    (hf.contDiffAt (mem_interior_iff_mem_nhds.mp ha)).differentiableAt (by norm_num)
  rw [convexTaylorMinus_def, convexLeftDeriv_eq_deriv hf_at, ← convexRightDeriv_eq_deriv hf_at,
    ← convexTaylorPlus_def, convexTaylorPlus_eq_integral_of_contDiffOn hf ha hab_sub,
    intervalIntegral.integral_symm a b, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Order-3 Lagrange Taylor remainder formula for $C^3$ functions. -/
theorem taylor_lagrange_order_three {g : ℝ → ℝ} {s : Set ℝ}
    (hg : ContDiffOn ℝ 3 g s) {a b : ℝ} (ha : a ∈ interior s) (hab_sub : uIcc a b ⊆ s)
    (hne : a ≠ b) :
    ∃ θ ∈ uIoo a b, g b = g a + deriv g a * (b - a) +
      (1 / 2) * deriv (deriv g) a * (b - a) ^ 2 + (1 / 6) * iteratedDeriv 3 g θ * (b - a) ^ 3 := by
  obtain ⟨θ, hθ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hg.mono hab_sub)
  refine ⟨θ, hθ_mem, ?_⟩
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrem
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
    iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat] at hrem
  obtain ⟨hd1, hd2⟩ := iteratedDerivWithin_uIcc_one_two (by norm_num) hg hne ha
  rw [hd1, hd2, show ((Nat.factorial (2 + 1)) : ℝ) = 6 by norm_num [Nat.factorial]] at hrem
  linarith

/-- Integral form of the order-2 Taylor remainder on `[0, 1]` for $C^3$ functions. -/
theorem taylor_order_two_eq_integral {g : ℝ → ℝ} {s : Set ℝ}
    (hg : ContDiffOn ℝ 3 g s) {a b : ℝ} (ha : a ∈ interior s) (hab_sub : uIcc a b ⊆ s) :
    g b - (g a + deriv g a * (b - a) + (1 / 2) * deriv (deriv g) a * (b - a) ^ 2) =
      (1 / 2) * (b - a) ^ 3 *
        ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 g (a + φ * (b - a)) * (1 - φ) ^ 2 := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  have htay := taylor_integral_remainder (n := 2) (hg.mono hab_sub)
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at htay
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
    iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat] at htay
  obtain ⟨hd1, hd2⟩ := iteratedDerivWithin_uIcc_one_two (by norm_num) hg hne ha
  rw [hd1, hd2] at htay
  rw [show g b - (g a + deriv g a * (b - a) + (1 / 2) * deriv (deriv g) a * (b - a) ^ 2) =
    g b - (g a + (b - a) * deriv g a + (2⁻¹ * (b - a) ^ 2) * deriv (deriv g) a) by ring, htay]
  have hint_congr : ∫ t in a..b, ((b - t) ^ 2 / 2) * iteratedDerivWithin (2 + 1) g (uIcc a b) t =
      ∫ t in a..b, ((b - t) ^ 2 / 2) * iteratedDeriv 3 g t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have ht_int : t ∈ interior s :=
      isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hab_sub) ht
    rw [iteratedDerivWithin_uIcc_eq hg hne (Ioo_subset_Icc_self ht) ht_int (k := 3) le_rfl]
  have hsub := intervalIntegral.smul_integral_comp_add_mul
    (f := fun t ↦ ((b - t) ^ 2 / 2) * iteratedDeriv 3 g t) (b - a) a (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hsub
  rw [hint_congr, ← hsub, ← intervalIntegral.integral_const_mul (b - a),
    ← intervalIntegral.integral_const_mul ((1 / 2) * (b - a) ^ 3)]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [show b - (a + (b - a) * φ) = (b - a) * (1 - φ) by ring, mul_comm (b - a) φ]; ring

end ConvexFunctions

/-! ### Section II.B: Dual generator, affine shifts, and canonical $f$-divergence bridges -/

section FDivergenceBridges

/-- Dual generator $f^\star(t) = t f(1/t)$ for $t > 0$ and $0$ otherwise. -/
noncomputable def dualGen (f : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < t then t * f t⁻¹ else 0

/-- Definitional unfolding of `dualGen`. -/
theorem dualGen_def (f : ℝ → ℝ) (t : ℝ) :
    dualGen f t = if 0 < t then t * f t⁻¹ else 0 := rfl

/-- Evaluation of `dualGen` at positive arguments `t > 0`. -/
theorem dualGen_of_pos (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    dualGen f t = t * f t⁻¹ := by rw [dualGen_def, ite_eq_left ht]

/-- Evaluation of `dualGen` at nonpositive arguments `t ≤ 0`. -/
theorem dualGen_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    dualGen f t = 0 := by rw [dualGen_def, ite_eq_right (not_lt.mpr ht)]

/-- Normalization of `dualGen` at `t = 1`. -/
@[simp, grind =]
theorem dualGen_one (f : ℝ → ℝ) : dualGen f 1 = f 1 := by simp [dualGen_of_pos f zero_lt_one]

/-- Convexity on `(0, ∞)` is preserved by `dualGen`. -/
theorem convexOn_dualGen {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (dualGen f) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hz_pos : 0 < u * x + v * y := by
    rcases hu.eq_or_lt with rfl | hu_pos
    · simpa [show v = 1 by linarith] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx) (mul_nonneg hv hy.le)
  set z := u * x + v * y
  have hcomb : (u * x / z) * x⁻¹ + (v * y / z) * y⁻¹ = z⁻¹ := by
    field_simp [hx.ne', hy.ne', hz_pos.ne']; exact huv
  have hcvx := hf.2 (inv_pos.mpr hx) (inv_pos.mpr hy)
    (div_nonneg (mul_nonneg hu hx.le) hz_pos.le) (div_nonneg (mul_nonneg hv hy.le) hz_pos.le)
    (by rw [← add_div, div_self hz_pos.ne'])
  simp only [smul_eq_mul] at hcvx ⊢; rw [hcomb] at hcvx
  rw [dualGen_of_pos f hz_pos, dualGen_of_pos f hx, dualGen_of_pos f hy]
  exact (mul_le_mul_of_nonneg_left hcvx hz_pos.le).trans_eq (by field_simp [hz_pos.ne'])

/-- Boundary limit `f^\star(0^+) = \lim_{u \to \infty} f(u) / u`. -/
theorem tendsto_dualGen_nhdsGT_zero {f : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto (fun u ↦ f u / u) atTop (𝓝 L)) :
    Tendsto (dualGen f) (𝓝[>] 0) (𝓝 L) := by
  refine (hL.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_pos
  rw [Function.comp_apply, div_inv_eq_mul, mul_comm, dualGen_of_pos f ht_pos]

private lemma fDiv_congr_Ioi {Ω : Type*} [MeasurableSpace Ω] {f g : ℝ → ℝ}
    (hfg : ∀ t > 0, f t = g t) (P Q : Measure Ω) :
    InformationTheory.fDiv f P Q = InformationTheory.fDiv g P Q := by
  have hsub : InformationTheory.fDivSubgrad f = InformationTheory.fDivSubgrad g := by
    rw [InformationTheory.fDivSubgrad_def, InformationTheory.fDivSubgrad_def]
    congr 1; ext y; constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
    · dsimp only; rw [hfg 1 zero_lt_one, hfg t ht.1]
    · dsimp only; rw [← hfg 1 zero_lt_one, ← hfg t ht.1]
  have hint (t : ℝ) :
      InformationTheory.fDivIntegrand f t = InformationTheory.fDivIntegrand g t := by
    rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
      InformationTheory.fDivShifted_def, InformationTheory.fDivShifted_def, hsub]
    split_ifs with ht
    · rw [hfg t ht]
    · congr 1; ext s; rw [hfg s.1 s.2.1]
  rw [InformationTheory.fDiv_def, InformationTheory.fDiv_def]; simp_rw [hint]

private lemma fDiv_const_mul {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {c : ℝ} (hc : 0 < c)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.fDiv (fun t ↦ c * f t) P Q =
      ENNReal.ofReal c * InformationTheory.fDiv f P Q := by
  by_cases hPQ : P ≪ Q; swap
  · rw [InformationTheory.fDiv_of_not_ac _ hPQ, InformationTheory.fDiv_of_not_ac _ hPQ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  set a := InformationTheory.fDivSubgrad f
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ c * f t) := hf.smul hc.le
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf_cvx (by simp [hf1]) (a := c * a)
      (fun t ht ↦ by nlinarith [ha t ht]) hPQ,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ]
  have hshift (t : ℝ) : InformationTheory.fDivShifted (fun u ↦ c * f u) (c * a) t =
      ENNReal.ofReal c * InformationTheory.fDivShifted f a t := by
    by_cases ht : 0 < t
    · rw [InformationTheory.fDivShifted_of_pos _ _ ht, InformationTheory.fDivShifted_of_pos _ _ ht,
        ← ENNReal.ofReal_mul hc.le]; congr 1; ring
    · rw [InformationTheory.fDivShifted_of_nonpos _ _ (not_lt.mp ht),
        InformationTheory.fDivShifted_of_nonpos _ _ (not_lt.mp ht), ENNReal.mul_iSup]
      exact iSup_congr fun s ↦ by rw [← ENNReal.ofReal_mul hc.le]; congr 1; ring
  simp_rw [hshift]
  exact lintegral_const_mul _ ((InformationTheory.measurable_fDivShifted hf a).comp
    (P.measurable_rnDeriv Q).ennreal_toReal)

/-- **Csiszár duality**: for mutually absolutely continuous probability measures `P ≪ Q` and
`Q ≪ P`, `fDiv (dualGen f) Q P = fDiv f P Q`. -/
theorem fDiv_dualGen {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    InformationTheory.fDiv (dualGen f) Q P = InformationTheory.fDiv f P Q := by
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hdual_cvx : ConvexOn ℝ (Set.Ioi 0) (dualGen f) := convexOn_dualGen hf
  have hna : ∀ s > 0, (-a) * (s - 1) ≤ dualGen f s := fun s hs ↦ by
    rw [dualGen_of_pos f hs]
    have hmul := mul_le_mul_of_nonneg_left (ha s⁻¹ (inv_pos.mpr hs)) hs.le
    rw [show s * (a * (s⁻¹ - 1)) = a * (1 - s) by field_simp [hs.ne']] at hmul; linarith
  have hm : Measurable (fun x ↦
      InformationTheory.fDivShifted (dualGen f) (-a) (Q.rnDeriv P x).toReal) :=
    (InformationTheory.measurable_fDivShifted hdual_cvx (-a)).comp
      (Q.measurable_rnDeriv P).ennreal_toReal
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hdual_cvx (by simp [hf1]) hna hQP,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ,
    ← lintegral_rnDeriv_mul hPQ hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [(Measure.rnDeriv_mul_rnDeriv (κ := Q) hQP).trans Q.rnDeriv_self,
    P.rnDeriv_ne_top Q, hQP.ae_le (Q.rnDeriv_ne_top P)] with x hmul hPtop hQtop
  simp only [Pi.mul_apply] at hmul
  set p := (P.rnDeriv Q x).toReal
  have hPpos : 0 < p := ENNReal.toReal_pos (fun h0 ↦ by simp [h0] at hmul) hPtop
  have hQpos : 0 < (Q.rnDeriv P x).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ by simp [h0] at hmul) hQtop
  have hQ_inv : (Q.rnDeriv P x).toReal = p⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← ENNReal.toReal_mul, hmul, ENNReal.toReal_one])
  have hp_coe : P.rnDeriv Q x = ENNReal.ofReal p := (ENNReal.ofReal_toReal hPtop).symm
  rw [InformationTheory.fDivShifted_of_pos _ _ hQpos,
    InformationTheory.fDivShifted_of_pos _ _ hPpos, dualGen_of_pos f hQpos, hQ_inv, inv_inv,
    hp_coe, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1; field_simp [hPpos.ne']; ring

/-- Affine shift $f_c(t) = f(t) + c(t - 1)$ of an $f$-divergence generator. -/
def affineShift (f : ℝ → ℝ) (c t : ℝ) : ℝ := f t + c * (t - 1)

/-- Definitional unfolding of `affineShift`. -/
theorem affineShift_def (f : ℝ → ℝ) (c t : ℝ) : affineShift f c t = f t + c * (t - 1) := rfl

/-- Normalization of `affineShift` at `t = 1`. -/
@[simp, grind =]
theorem affineShift_one (f : ℝ → ℝ) (c : ℝ) : affineShift f c 1 = f 1 := by simp [affineShift_def]

/-- Affine shifting preserves convexity on any convex domain `s`. -/
theorem convexOn_affineShift {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) (c : ℝ) :
    ConvexOn ℝ s (affineShift f c) := by
  refine ⟨hf.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have h1 := hf.2 hx hy hu hv huv; simp only [smul_eq_mul, affineShift_def] at h1 ⊢
  linarith [show c * (u * x + v * y - 1) = u * (c * (x - 1)) + v * (c * (y - 1)) by
    linear_combination c * huv]

/-- **$f$-divergence affine-shift invariance**: `fDiv (affineShift f c) P₁ P₀ = fDiv f P₁ P₀`. -/
theorem fDiv_affineShift {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (c : ℝ)
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    InformationTheory.fDiv (affineShift f c) P₁ P₀ = InformationTheory.fDiv f P₁ P₀ := by
  by_cases hPQ : P₁ ≪ P₀; swap
  · rw [InformationTheory.fDiv_of_not_ac _ hPQ, InformationTheory.fDiv_of_not_ac _ hPQ]
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad (convexOn_affineShift hf c) (by simp [hf1])
      (a := a + c) (fun t ht ↦ by rw [affineShift_def]; linarith [ha t ht]) hPQ,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ]
  refine lintegral_congr fun x ↦ ?_
  by_cases ht : 0 < (P₁.rnDeriv P₀ x).toReal
  · rw [InformationTheory.fDivShifted_of_pos _ _ ht, InformationTheory.fDivShifted_of_pos _ _ ht,
      affineShift_def]; congr 1; ring
  · rw [InformationTheory.fDivShifted_of_nonpos _ _ (not_lt.mp ht),
      InformationTheory.fDivShifted_of_nonpos _ _ (not_lt.mp ht)]
    exact iSup_congr fun s ↦ by rw [affineShift_def]; congr 1; ring

/-- Pointwise invariance of $f_c(t) + f_c^\star(t)$ on `(0, ∞)`. -/
theorem affineShift_add_dualGen_of_pos (f : ℝ → ℝ) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    affineShift f c t + dualGen (affineShift f c) t = f t + dualGen f t := by
  rw [affineShift_def, dualGen_of_pos _ ht, dualGen_of_pos _ ht, affineShift_def]
  field_simp [ht.ne']; ring

/-- Boundary sum invariance: $f_c(0^+) + f_c^\star(0^+) = f(0^+) + f^\star(0^+)$. -/
theorem tendsto_affineShift_add_dualGen {f : ℝ → ℝ} {f₀ fStar0 : ℝ}
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hfStar0 : Tendsto (fun u ↦ f u / u) atTop (𝓝 fStar0)) (c : ℝ) :
    Tendsto (fun t ↦ affineShift f c t + dualGen (affineShift f c) t)
      (𝓝[>] 0) (𝓝 (f₀ + fStar0)) := by
  refine (hf₀.add (tendsto_dualGen_nhdsGT_zero hfStar0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using
    (affineShift_add_dualGen_of_pos f c ht).symm

/-- Bridge from `ProbabilityTheory.probTvDist` to `InformationTheory.fDiv` with `|t - 1| / 2`. -/
theorem probTvDist_eq_toReal_fDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (h : P₁ ≪ P₀) :
    ProbabilityTheory.probTvDist P₁ P₀ =
      (InformationTheory.fDiv (fun t ↦ |t - 1| / 2) P₁ P₀).toReal := by
  rw [InformationTheory.fDiv_abs_sub_one_div_two h,
    ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two),
    ProbabilityTheory.probTvDist_def]
  ring

/-- Base-2 Kullback–Leibler divergence $D(P_1 \| P_0) / \log 2$ in bits. -/
noncomputable def klDivBase2 {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * (InformationTheory.klDiv P₁ P₀).toReal

/-- Definitional unfolding of `klDivBase2`. -/
theorem klDivBase2_def {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    klDivBase2 P₁ P₀ = (Real.log 2)⁻¹ * (InformationTheory.klDiv P₁ P₀).toReal := rfl

/-- Nonnegativity of `klDivBase2`. -/
theorem klDivBase2_nonneg {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    0 ≤ klDivBase2 P₁ P₀ :=
  mul_nonneg (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) ENNReal.toReal_nonneg

/-- Vanishing of `klDivBase2` on identical `σ`-finite measures. -/
@[simp, grind =]
theorem klDivBase2_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] :
    klDivBase2 P P = 0 := by simp [klDivBase2_def]

/-- Bridge from `klDivBase2` to `InformationTheory.fDiv` with
`t ↦ t * (Real.log t / Real.log 2)`. -/
theorem klDivBase2_eq_toReal_fDiv {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    klDivBase2 P₁ P₀ =
      (InformationTheory.fDiv (fun t ↦ t * (Real.log t / Real.log 2)) P₁ P₀).toReal := by
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos (by norm_num))
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  rw [fDiv_congr_Ioi (g := fun t ↦ (Real.log 2)⁻¹ * (t * Real.log t)) (fun t _ ↦ by ring) P₁ P₀,
    fDiv_const_mul hcvx (by simp) hlog2, InformationTheory.fDiv_mul_log, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hlog2.le, klDivBase2_def]

/-- Pinsker's inequality in terms of `klDivBase2`:
`probTvDist P₁ P₀ ≤ √((Real.log 2 / 2) * klDivBase2 P₁ P₀)`. -/
theorem probTvDist_le_sqrt_half_log_two_mul_klDivBase2 {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.klDiv P₁ P₀ ≠ ⊤) :
    ProbabilityTheory.probTvDist P₁ P₀ ≤ √((Real.log 2 / 2) * klDivBase2 P₁ P₀) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (Real.log 2 / 2) * klDivBase2 P₁ P₀ = (InformationTheory.klDiv P₁ P₀).toReal / 2 by
    rw [klDivBase2_def]; field_simp [hlog2]]
  exact InformationTheory.probTvDist_le_sqrt_half_klDiv hfin

/-- Pinsker's inequality with simplified `1 / 2` constant for `klDivBase2` (`log 2 ≤ 1`). -/
theorem probTvDist_le_sqrt_half_klDivBase2 {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.klDiv P₁ P₀ ≠ ⊤) :
    ProbabilityTheory.probTvDist P₁ P₀ ≤ √((1 / 2) * klDivBase2 P₁ P₀) := by
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
      (Real.log_exp 1)
  exact (probTvDist_le_sqrt_half_log_two_mul_klDivBase2 hfin).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (klDivBase2_nonneg P₁ P₀)))

/-- Real-valued Pearson $\chi^2$-divergence `(InformationTheory.chiSqDiv P₁ P₀).toReal`. -/
noncomputable def chiSqDivReal {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) : ℝ :=
  (InformationTheory.chiSqDiv P₁ P₀).toReal

/-- Definitional unfolding of `chiSqDivReal`. -/
theorem chiSqDivReal_def {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    chiSqDivReal P₁ P₀ = (InformationTheory.chiSqDiv P₁ P₀).toReal := rfl

/-- Nonnegativity of `chiSqDivReal`. -/
theorem chiSqDivReal_nonneg {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    0 ≤ chiSqDivReal P₁ P₀ := ENNReal.toReal_nonneg

/-- Vanishing of `chiSqDivReal` on identical `σ`-finite measures. -/
@[simp, grind =]
theorem chiSqDivReal_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] :
    chiSqDivReal P P = 0 := by simp [chiSqDivReal_def]

/-- Bridge from `chiSqDivReal` to `InformationTheory.fDiv (fun t ↦ (t - 1) ^ 2)`. -/
theorem chiSqDivReal_eq_toReal_fDiv_sub_one_sq {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    chiSqDivReal P₁ P₀ = (InformationTheory.fDiv (fun t ↦ (t - 1) ^ 2) P₁ P₀).toReal := by
  rw [chiSqDivReal_def, InformationTheory.fDiv_sub_one_sq]

/-- Bridge from `chiSqDivReal` to `InformationTheory.fDiv (fun t ↦ t ^ 2 - 1)` (Sec II.B). -/
theorem chiSqDivReal_eq_toReal_fDiv_sq_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    chiSqDivReal P₁ P₀ = (InformationTheory.fDiv (fun t ↦ t ^ 2 - 1) P₁ P₀).toReal := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hcongr : InformationTheory.fDiv (fun t : ℝ ↦ t ^ 2 - 1) P₁ P₀ =
      InformationTheory.fDiv (affineShift (fun t : ℝ ↦ (t - 1) ^ 2) 2) P₁ P₀ :=
    fDiv_congr_Ioi (fun t _ ↦ by rw [affineShift_def]; ring) P₁ P₀
  rw [hcongr, fDiv_affineShift hcvx (by simp) 2, InformationTheory.fDiv_sub_one_sq,
    chiSqDivReal_def]

/-- Finiteness of `chiSqDiv P₁ P₀` implies `P₁ ≪ P₀` and `P₀`-integrability of
`((P₁.rnDeriv P₀ x).toReal - 1) ^ 2`. -/
theorem integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    P₁ ≪ P₀ ∧ Integrable (fun x ↦ ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) P₀ := by
  have hPQ : P₁ ≪ P₀ := by
    by_contra hnot; exact hfin (InformationTheory.chiSqDiv_of_not_ac hnot)
  have hmeas : Measurable (fun x ↦ ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) :=
    ((P₁.measurable_rnDeriv P₀).ennreal_toReal.sub measurable_const).pow_const 2
  refine ⟨hPQ, ⟨hmeas.aestronglyMeasurable, ?_⟩⟩
  have hlt : ∫⁻ x, ENNReal.ofReal (((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀ < ⊤ := by
    rw [← InformationTheory.chiSqDiv_of_ac hPQ]; exact hfin.lt_top
  refine hlt.trans_eq' (lintegral_congr fun x ↦ ?_)
  rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]

/-- Bochner integral representation of `chiSqDivReal` when `chiSqDiv P₁ P₀ ≠ ⊤`. -/
theorem chiSqDivReal_eq_integral_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    chiSqDivReal P₁ P₀ = ∫ x, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
  obtain ⟨hPQ, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hfin
  rw [chiSqDivReal_def, InformationTheory.chiSqDiv_of_ac hPQ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Reverse KL divergence bridge for mutually AC probability measures:
`klDivBase2 P₀ P₁` is generated by `t ↦ -(Real.log 2)⁻¹ * Real.log t`. -/
theorem klDivBase2_comm_eq_toReal_fDiv_neg_log {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hPQ : P₁ ≪ P₀) (hQP : P₀ ≪ P₁) :
    klDivBase2 P₀ P₁ =
      (InformationTheory.fDiv (fun t ↦ -(Real.log 2)⁻¹ * Real.log t) P₁ P₀).toReal := by
  set g : ℝ → ℝ := fun t ↦ -(Real.log 2)⁻¹ * Real.log t
  have hcvx : ConvexOn ℝ (Set.Ioi 0) g := by
    simpa [g] using strictConcaveOn_log_Ioi.concaveOn.neg.smul
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
  have hdual : InformationTheory.fDiv (dualGen g) P₀ P₁ =
      InformationTheory.fDiv (fun t ↦ t * (Real.log t / Real.log 2)) P₀ P₁ :=
    fDiv_congr_Ioi
      (fun t ht ↦ by rw [dualGen_of_pos g ht]; dsimp [g]; rw [Real.log_inv]; ring) P₀ P₁
  rw [klDivBase2_eq_toReal_fDiv, ← hdual, fDiv_dualGen hcvx (by simp [g]) hPQ hQP]

/-- Base-2 Jeffreys divergence `(Real.log 2)⁻¹ * (InformationTheory.jeffreysDiv P₁ P₀).toReal`. -/
noncomputable def jeffreysDivBase2 {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * (InformationTheory.jeffreysDiv P₁ P₀).toReal

/-- Definitional unfolding of `jeffreysDivBase2`. -/
theorem jeffreysDivBase2_def {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    jeffreysDivBase2 P₁ P₀ =
      (Real.log 2)⁻¹ * (InformationTheory.jeffreysDiv P₁ P₀).toReal := rfl

/-- Nonnegativity of `jeffreysDivBase2`. -/
theorem jeffreysDivBase2_nonneg {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    0 ≤ jeffreysDivBase2 P₁ P₀ :=
  mul_nonneg (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) ENNReal.toReal_nonneg

/-- Vanishing of `jeffreysDivBase2` on identical `σ`-finite measures. -/
@[simp, grind =]
theorem jeffreysDivBase2_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] :
    jeffreysDivBase2 P P = 0 := by simp [jeffreysDivBase2_def]

/-- Symmetry of `jeffreysDivBase2`. -/
theorem jeffreysDivBase2_comm {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    jeffreysDivBase2 P₁ P₀ = jeffreysDivBase2 P₀ P₁ := by
  rw [jeffreysDivBase2_def, jeffreysDivBase2_def, InformationTheory.jeffreysDiv_comm]

/-- Decomposition `jeffreysDivBase2 P₁ P₀ = klDivBase2 P₁ P₀ + klDivBase2 P₀ P₁` when finite. -/
theorem jeffreysDivBase2_eq_add {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} (hfin : InformationTheory.jeffreysDiv P₁ P₀ ≠ ⊤) :
    jeffreysDivBase2 P₁ P₀ = klDivBase2 P₁ P₀ + klDivBase2 P₀ P₁ := by
  rw [InformationTheory.jeffreysDiv_def, ENNReal.add_ne_top] at hfin
  rw [jeffreysDivBase2_def, InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add hfin.1 hfin.2, mul_add, klDivBase2_def, klDivBase2_def]

/-- Bridge from `jeffreysDivBase2` to `InformationTheory.fDiv` with generator
`t ↦ (t - 1) * (Real.log t / Real.log 2)` for mutually AC probability measures. -/
theorem jeffreysDivBase2_eq_toReal_fDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hPQ : P₁ ≪ P₀) (hQP : P₀ ≪ P₁) :
    jeffreysDivBase2 P₁ P₀ =
      (InformationTheory.fDiv (fun t ↦ (t - 1) * (Real.log t / Real.log 2)) P₁ P₀).toReal := by
  set f : ℝ → ℝ := fun t ↦ (t - 1) * (Real.log t / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_inv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    (((convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).add
      strictConcaveOn_log_Ioi.concaveOn.neg).smul hlog2_inv.le).congr
      fun t _ ↦ by dsimp [f]; ring
  have ha0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by
    rw [zero_mul]; dsimp [f]; rw [← mul_div_assoc]; refine div_nonneg ?_ hlog2.le
    rcases le_total t 1 with ht1 | ht1
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht1) (Real.log_nonpos ht.le ht1)
    · exact mul_nonneg (sub_nonneg.mpr ht1) (Real.log_nonneg ht1)
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf_cvx (by simp [f]) ha0 hPQ]
  have hkl : ENNReal.ofReal (Real.log 2)⁻¹ * InformationTheory.jeffreysDiv P₁ P₀ =
      ∫⁻ x, InformationTheory.fDivShifted f 0 (P₁.rnDeriv P₀ x).toReal ∂P₀ := by
    rw [InformationTheory.jeffreysDiv_def, InformationTheory.klDiv_eq_lintegral_klFun_of_ac hPQ,
      InformationTheory.klDiv_eq_lintegral_klFun_of_ac hQP,
      ← lintegral_rnDeriv_mul hPQ (by fun_prop), ← lintegral_add_left (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.rnDeriv_mul_rnDeriv (κ := P₀) hQP).trans P₀.rnDeriv_self,
      P₁.rnDeriv_ne_top P₀, hQP.ae_le (P₀.rnDeriv_ne_top P₁)] with x hmul hP1top hP0top
    simp only [Pi.mul_apply] at hmul
    set r := (P₁.rnDeriv P₀ x).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos (fun h0 ↦ by simp [h0] at hmul) hP1top
    have hinv : (P₀.rnDeriv P₁ x).toReal = r⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← ENNReal.toReal_mul, hmul, ENNReal.toReal_one])
    have hr_coe : P₁.rnDeriv P₀ x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hP1top).symm
    rw [InformationTheory.fDivShifted_of_pos f 0 hr_pos, zero_mul, sub_zero, hinv, hr_coe,
      ← ENNReal.ofReal_mul hr_pos.le,
      ← ENNReal.ofReal_add (InformationTheory.klFun_nonneg hr_pos.le)
        (mul_nonneg hr_pos.le (InformationTheory.klFun_nonneg (inv_nonneg.mpr hr_pos.le))),
      ← ENNReal.ofReal_mul hlog2_inv.le]
    congr 1; dsimp [f]; rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply,
      Real.log_inv]; field_simp [hr_pos.ne']; ring
  rw [← hkl, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog2_inv.le, jeffreysDivBase2_def]

/-- Hellinger divergence of order $\alpha$:
$H_\alpha(P_1, P_0) = \frac{H_\alpha(P_1 \| P_0) - 1}{\alpha - 1}$. -/
noncomputable def hellingerOrderDiv {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (P₁ P₀ : Measure Ω) : ℝ :=
  ((InformationTheory.hellingerIntegral α P₁ P₀).toReal - 1) / (α - 1)

/-- Definitional unfolding of `hellingerOrderDiv`. -/
theorem hellingerOrderDiv_def {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P₁ P₀ : Measure Ω) :
    hellingerOrderDiv α P₁ P₀ =
      ((InformationTheory.hellingerIntegral α P₁ P₀).toReal - 1) / (α - 1) := rfl

/-- Nonnegativity of `hellingerOrderDiv` for `α ≠ 1` and finite `hellingerIntegral`. -/
theorem hellingerOrderDiv_nonneg {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} (hα₁ : α ≠ 1)
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.hellingerIntegral α P₁ P₀ ≠ ⊤) : 0 ≤ hellingerOrderDiv α P₁ P₀ := by
  rw [hellingerOrderDiv_def]
  rcases hα₁.lt_or_gt with hlt | hgt
  · have hreal : (InformationTheory.hellingerIntegral α P₁ P₀).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (InformationTheory.hellingerIntegral_le_one hlt.le)
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hreal) (sub_neg.mpr hlt).le
  · have hreal : 1 ≤ (InformationTheory.hellingerIntegral α P₁ P₀).toReal := by
      simpa using ENNReal.toReal_mono hfin (InformationTheory.one_le_hellingerIntegral hgt)
    exact div_nonneg (sub_nonneg.mpr hreal) (sub_pos.mpr hgt).le

/-- Vanishing of `hellingerOrderDiv` on identical probability measures (`0 ≤ α`). -/
@[simp, grind =]
theorem hellingerOrderDiv_self {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} (hα : 0 ≤ α)
    (P : Measure Ω) [IsProbabilityMeasure P] : hellingerOrderDiv α P P = 0 := by
  simp [hellingerOrderDiv_def, InformationTheory.hellingerIntegral_self P hα]

private lemma convexOn_hellingerGen {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t ^ α - 1) / (α - 1)) := by
  rcases hα₁.lt_or_gt with hlt | hgt
  · have hc := ((Real.concaveOn_rpow hα₀.le hlt.le).subset (Ioi_subset_Ici le_rfl)
      (convex_Ioi 0)).neg.add_const 1
    exact (hc.smul (inv_nonneg.mpr (sub_pos.mpr hlt).le)).congr fun t _ ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      field_simp [(sub_neg.mpr hlt).ne]; ring
  · have hc := ((convexOn_rpow hgt.le).subset (Ioi_subset_Ici le_rfl)
      (convex_Ioi 0)).add_const (-1)
    exact (hc.smul (inv_nonneg.mpr (sub_pos.mpr hgt).le)).congr fun t _ ↦ by
      simp [smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]

/-- Bridge from `hellingerOrderDiv α P₁ P₀` to `InformationTheory.fDiv (fun t ↦ (t ^ α - 1) /
(α - 1)) P₁ P₀` for `0 < α`, `α ≠ 1`, `P₁ ≪ P₀`, and finite `hellingerIntegral`. -/
theorem hellingerOrderDiv_eq_toReal_fDiv {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) {P₁ P₀ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀)
    (hfin : InformationTheory.hellingerIntegral α P₁ P₀ ≠ ⊤) :
    hellingerOrderDiv α P₁ P₀ =
      (InformationTheory.fDiv (fun t ↦ (t ^ α - 1) / (α - 1)) P₁ P₀).toReal := by
  set f : ℝ → ℝ := fun t ↦ (t ^ α - 1) / (α - 1)
  set g : ℝ → ℝ := fun t ↦ (t ^ α - α * t + (α - 1)) / (α - 1)
  set a : ℝ := α / (α - 1)
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := convexOn_hellingerGen hα₀ hα₁
  have hg_aff : affineShift f (-a) = g := by
    ext t; dsimp [f, g, a, affineShift_def]; field_simp [sub_ne_zero.mpr hα₁]; ring
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := hg_aff ▸ convexOn_affineShift hf_cvx (-a)
  have hf_deriv : HasDerivAt f a 1 := by
    simpa [f, a] using
      ((Real.hasDerivAt_rpow_const (p := α) (x := (1 : ℝ)) (Or.inl one_ne_zero)).sub_const
        1).div_const (α - 1)
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ by
    rw [← hg_aff, affineShift_def]; rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hsl := hf_cvx.slope_le_of_hasDerivAt ht zero_lt_one hlt hf_deriv
      rw [slope_def_field, show f 1 = 0 by simp [f], zero_sub] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
    · simp [f]
    · have hsl := hf_cvx.le_slope_of_hasDerivAt zero_lt_one ht hgt hf_deriv
      rw [slope_def_field, show f 1 = 0 by simp [f], sub_zero] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith
  have hg_cont : Continuous g :=
    (((Real.continuous_rpow_const hα₀.le).sub (continuous_const.mul continuous_id)).add
      continuous_const).div_const (α - 1)
  rw [← fDiv_affineShift hf_cvx (by simp [f]) (-a) P₁ P₀, hg_aff,
    InformationTheory.fDiv_eq_lintegral_of_nonneg hg_cvx (by simp [g]) hg_nn
      ((hg_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hPQ]
  set r : Ω → ℝ := fun x ↦ (P₁.rnDeriv P₀ x).toReal
  have hae_pow : (fun x ↦ ENNReal.ofReal (r x ^ α)) =ᵐ[P₀] fun x ↦ P₁.rnDeriv P₀ x ^ α := by
    filter_upwards [P₁.rnDeriv_ne_top P₀] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le, ENNReal.ofReal_toReal hx]
  have hr_pow_int : Integrable (fun x ↦ r x ^ α) P₀ := by
    refine ⟨(((P₁.measurable_rnDeriv P₀).ennreal_toReal).pow_const α).aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x, ENNReal.ofReal (r x ^ α) ∂P₀ < ⊤ := by
      rw [lintegral_congr_ae hae_pow, ← InformationTheory.hellingerIntegral_of_pos_of_ac hα₀ hPQ]
      exact hfin.lt_top
    refine hlt.trans_eq' (lintegral_congr fun x ↦ ?_)
    have hnn : 0 ≤ r x ^ α := Real.rpow_nonneg ENNReal.toReal_nonneg α
    rw [Real.eNorm_of_nonneg hnn, ENNReal.ofReal_eq_coe_nnreal hnn]
  have hg_all_nn : ∀ x, 0 ≤ g (r x) := fun x ↦ by
    rcases (ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)).eq_or_lt with hx0 | hxpos
    · rw [show r x = 0 from hx0.symm]; dsimp [g]
      rw [Real.zero_rpow hα₀.ne', mul_zero, sub_zero, zero_add, div_self (sub_ne_zero.mpr hα₁)]
      exact zero_le_one
    · exact hg_nn _ hxpos
  have hsub_int : Integrable (fun x ↦ r x ^ α - α * r x) P₀ :=
    hr_pow_int.sub (Measure.integrable_toReal_rnDeriv.const_mul α)
  have hg_int : Integrable (fun x ↦ g (r x)) P₀ :=
    (hsub_int.add (integrable_const _)).div_const (α - 1)
  have hhell_eq : (InformationTheory.hellingerIntegral α P₁ P₀).toReal = ∫ x, r x ^ α ∂P₀ := by
    rw [InformationTheory.hellingerIntegral_of_pos_of_ac hα₀ hPQ, ← lintegral_congr_ae hae_pow,
      ← ofReal_integral_eq_lintegral_ofReal hr_pow_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_all_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_all_nn)]
  dsimp [g]
  rw [integral_div, integral_add hsub_int (integrable_const (α - 1)),
    integral_sub hr_pow_int (Measure.integrable_toReal_rnDeriv.const_mul α),
    integral_const_mul, Measure.integral_toReal_rnDeriv hPQ, integral_const, smul_eq_mul,
    probReal_univ, probReal_univ, mul_one, one_mul, hellingerOrderDiv_def, hhell_eq]
  ring

/-- Hellinger divergence of order `2` coincides with `chiSqDivReal` when `chiSqDiv P₁ P₀ ≠ ⊤`. -/
theorem hellingerOrderDiv_two_eq_chiSqDivReal {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    hellingerOrderDiv 2 P₁ P₀ = chiSqDivReal P₁ P₀ := by
  rw [hellingerOrderDiv_def, InformationTheory.hellingerIntegral_two_eq_chiSqDiv_add_one,
    ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one, chiSqDivReal_def]; ring

/-- `hellingerOrderDiv (1 / 2) P₁ P₀` coincides with `InformationTheory.hellingerSq P₁ P₀`. -/
theorem hellingerOrderDiv_half_eq_hellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    hellingerOrderDiv (1 / 2) P₁ P₀ = InformationTheory.hellingerSq P₁ P₀ := by
  rw [hellingerOrderDiv_def, ← InformationTheory.ehellingerAffinity_def,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.toReal_ofReal (InformationTheory.hellingerAffinity_nonneg P₁ P₀),
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring

/-- Half of `hellingerOrderDiv (1 / 2)` coincides with `(InformationTheory.ehellingerSq).toReal`. -/
theorem half_mul_hellingerOrderDiv_half_eq_toReal_ehellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    (1 / 2 : ℝ) * hellingerOrderDiv (1 / 2) P₁ P₀ =
      (InformationTheory.ehellingerSq P₁ P₀).toReal := by
  have h2 := congrArg ENNReal.toReal
    (InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := P₁) (ν := P₀))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (InformationTheory.hellingerSq_nonneg P₁ P₀)] at h2
  rw [hellingerOrderDiv_half_eq_hellingerSq]; linarith

/-- Base-2 Jensen–Shannon divergence from paper Section II.B in bits. -/
noncomputable def jsDivBase2 {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) : ℝ :=
  2 * (Real.log 2)⁻¹ * (InformationTheory.jensenShannonDiv P₁ P₀).toReal

/-- Definitional unfolding of `jsDivBase2`. -/
theorem jsDivBase2_def {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    jsDivBase2 P₁ P₀ = 2 * (Real.log 2)⁻¹ * (InformationTheory.jensenShannonDiv P₁ P₀).toReal := rfl

/-- Nonnegativity of `jsDivBase2`. -/
theorem jsDivBase2_nonneg {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    0 ≤ jsDivBase2 P₁ P₀ :=
  mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr (Real.log_nonneg (by norm_num))))
    ENNReal.toReal_nonneg

/-- Vanishing of `jsDivBase2` on identical `σ`-finite measures. -/
@[simp, grind =]
theorem jsDivBase2_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] :
    jsDivBase2 P P = 0 := by simp [jsDivBase2_def]

/-- Symmetry of `jsDivBase2`. -/
theorem jsDivBase2_comm {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    jsDivBase2 P₁ P₀ = jsDivBase2 P₀ P₁ := by
  rw [jsDivBase2_def, jsDivBase2_def, InformationTheory.jensenShannonDiv_comm]

private lemma two_mul_jensenShannonDiv {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω) :
    2 * InformationTheory.jensenShannonDiv P₁ P₀ =
      InformationTheory.klDiv P₁ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₀) +
        InformationTheory.klDiv P₀ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₀) := by
  have h2inv : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]
  rw [InformationTheory.jensenShannonDiv_def, mul_add, ← mul_assoc, ← mul_assoc,
    h2inv, one_mul, one_mul]

/-- Sum-of-KL decomposition of `jsDivBase2` against the midpoint mixture. -/
theorem jsDivBase2_eq_add {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₀ : Measure Ω) [IsFiniteMeasure P₁] [IsFiniteMeasure P₀] :
    jsDivBase2 P₁ P₀ =
      klDivBase2 P₁ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₀) +
        klDivBase2 P₀ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₀) := by
  set M := (2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₀
  have hfin : InformationTheory.jensenShannonDiv P₁ P₀ ≠ ⊤ :=
    InformationTheory.jensenShannonDiv_ne_top
  have hkl₁ : InformationTheory.klDiv P₁ M ≠ ⊤ := fun h ↦ hfin <| by
    rw [InformationTheory.jensenShannonDiv_def, h, ENNReal.mul_top (by simp), top_add]
  have hkl₂ : InformationTheory.klDiv P₀ M ≠ ⊤ := fun h ↦ hfin <| by
    rw [InformationTheory.jensenShannonDiv_def, h, ENNReal.mul_top (by simp), add_top]
  have h2_toReal : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
  rw [jsDivBase2_def, mul_assoc, mul_left_comm 2 (Real.log 2)⁻¹]
  conv_lhs => rhs; rw [h2_toReal, ← ENNReal.toReal_mul, two_mul_jensenShannonDiv,
    ENNReal.toReal_add hkl₁ hkl₂]
  rw [mul_add, klDivBase2_def, klDivBase2_def]

private lemma jsGen_eq_klFun {t : ℝ} (ht : 0 ≤ t) :
    ((1 + t) / 2) * (InformationTheory.klFun (2 * t / (1 + t)) +
      InformationTheory.klFun (2 / (1 + t))) =
      t * Real.log t - (1 + t) * Real.log ((1 + t) / 2) := by
  have h1t : 0 < 1 + t := by linarith
  rw [InformationTheory.klFun_apply, InformationTheory.klFun_apply]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.log_inv]; ring
  · rw [Real.log_div (by positivity) h1t.ne', Real.log_div (by norm_num) h1t.ne',
      Real.log_div h1t.ne' (by norm_num), Real.log_mul (by norm_num) ht_pos.ne']
    field_simp [h1t.ne']; ring

private lemma convexOn_jsGen :
    ConvexOn ℝ (Set.Ioi 0)
      (fun t : ℝ ↦ (t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)) / Real.log 2) := by
  set ψ : ℝ → ℝ := fun t ↦ t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
  have hd_lin (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t :=
    (((hasDerivAt_const t 1).add (hasDerivAt_id t)).div_const 2).congr_deriv (by ring)
  have hψ_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt ψ (Real.log t - Real.log ((1 + t) / 2)) t := by
    have h1t : 0 < (1 + t) / 2 := by linarith
    refine ((hasDerivAt_mul_log ht.ne').sub
      (((hasDerivAt_const t 1).add (hasDerivAt_id t)).mul ((hd_lin t).log h1t.ne'))).congr_deriv ?_
    dsimp; field_simp [h1t.ne']; ring
  have hψ_d1 : Set.EqOn (deriv ψ) (fun t ↦ Real.log t - Real.log ((1 + t) / 2)) (Set.Ioi 0) :=
    fun t ht ↦ (hψ_deriv t ht).deriv
  have hψ_d2 (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x ↦ Real.log x - Real.log ((1 + x) / 2)) (t⁻¹ - (1 + t)⁻¹) t := by
    have h1t : 0 < (1 + t) / 2 := by linarith
    exact ((hasDerivAt_log ht.ne').sub ((hd_lin t).log h1t.ne')).congr_deriv (by
      field_simp [h1t.ne'])
  have hψ_cvx := convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
    ((differentiableOn_congr hψ_d1).mpr fun t ht ↦
      (hψ_d2 t ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have hev : deriv ψ =ᶠ[𝓝 t] fun x ↦ Real.log x - Real.log ((1 + x) / 2) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hψ_d1
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, hev.deriv_eq, (hψ_d2 t ht).deriv, sub_nonneg]
      exact inv_anti₀ ht (by linarith)
  simpa [div_eq_inv_mul, ψ] using hψ_cvx.smul (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

/-- Bridge from `jsDivBase2` to `InformationTheory.fDiv` for `P₁ ≪ P₀`. -/
theorem jsDivBase2_eq_toReal_fDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀) :
    jsDivBase2 P₁ P₀ = (InformationTheory.fDiv
      (fun t ↦ (t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)) / Real.log 2) P₁ P₀).toReal := by
  set f : ℝ → ℝ := fun t ↦ (t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    rw [show f t = ((1 + t) / 2) * (InformationTheory.klFun (2 * t / (1 + t)) +
        InformationTheory.klFun (2 / (1 + t))) / Real.log 2 by dsimp [f]; rw [jsGen_eq_klFun ht.le]]
    exact div_nonneg (mul_nonneg (by linarith) (add_nonneg
      (InformationTheory.klFun_nonneg (by positivity))
      (InformationTheory.klFun_nonneg (by positivity)))) hlog2.le
  have hf_cont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hcont : ContinuousOn f (Set.Ici 0) :=
      (continuous_mul_log.continuousOn.sub ((continuousOn_const.add continuousOn_id).mul
        (ContinuousOn.log ((continuousOn_const.add continuousOn_id).div_const 2)
          fun t ht ↦ by dsimp; linarith [Set.mem_Ici.mp ht]))).div_const _
    exact (hcont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  rw [InformationTheory.fDiv_eq_lintegral_of_nonneg convexOn_jsGen (by simp) hf_nn hf_cont0 hPQ]
  set c : ℝ≥0 := 2⁻¹
  set M : Measure Ω := c • P₁ + c • P₀
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by simp [c]
  have hP₁M : P₁ ≪ M := (Measure.absolutelyContinuous_smul hc_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [add_apply]; exact le_self_add)
  have hP₀M : P₀ ≪ M := (Measure.absolutelyContinuous_smul hc_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [add_apply]; exact le_add_self)
  have hMP₀ : M ≪ P₀ := (hPQ.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hM_prob : IsProbabilityMeasure M := ⟨by
    simp only [M, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.coe_add, show c + c = 1 by ext; norm_num [c], ENNReal.coe_one]⟩
  have hkl_sum : 2 * InformationTheory.jensenShannonDiv P₁ P₀ =
      ∫⁻ x, ENNReal.ofReal ((P₁.rnDeriv P₀ x).toReal * Real.log (P₁.rnDeriv P₀ x).toReal -
        (1 + (P₁.rnDeriv P₀ x).toReal) *
          Real.log ((1 + (P₁.rnDeriv P₀ x).toReal) / 2)) ∂P₀ := by
    rw [two_mul_jensenShannonDiv, InformationTheory.klDiv_eq_lintegral_klFun_of_ac hP₁M,
      InformationTheory.klDiv_eq_lintegral_klFun_of_ac hP₀M,
      ← lintegral_rnDeriv_mul hMP₀ (by fun_prop), ← lintegral_rnDeriv_mul hMP₀ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr_ae ?_
    have hMrn : M.rnDeriv P₀ =ᵐ[P₀] fun x ↦ (c : ℝ≥0∞) * P₁.rnDeriv P₀ x + c := by
      filter_upwards [Measure.rnDeriv_add' (c • P₁) (c • P₀) P₀,
        Measure.rnDeriv_smul_left' P₁ P₀ c, Measure.rnDeriv_smul_left' P₀ P₀ c,
        P₀.rnDeriv_self] with x hadd h1 h0 hself
      simp only [Pi.add_apply] at hadd
      simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1 h0
      rw [Measure.coe_nnreal_smul] at h1 h0
      dsimp only [M]; rw [hadd, h1, h0, hself, mul_one]
    filter_upwards [hMrn, Measure.rnDeriv_mul_rnDeriv (κ := P₀) hP₁M,
      Measure.rnDeriv_mul_rnDeriv (κ := P₀) hP₀M, P₀.rnDeriv_self,
      P₁.rnDeriv_ne_top P₀, M.rnDeriv_ne_top P₀]
      with x hMx hchain1 hchain0 hself hP1top hMtop
    simp only [Pi.mul_apply] at hchain1 hchain0
    set r := (P₁.rnDeriv P₀ x).toReal
    have hM_toReal : (M.rnDeriv P₀ x).toReal = (1 + r) / 2 := by
      have hMx_eq : M.rnDeriv P₀ x = (c : ℝ≥0∞) * P₁.rnDeriv P₀ x + c := hMx
      rw [hMx_eq, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hP1top) ENNReal.coe_ne_top,
        ENNReal.toReal_mul, ENNReal.coe_toReal, show (c : ℝ) = 2⁻¹ by simp [c]]
      change 2⁻¹ * r + 2⁻¹ = (1 + r) / 2; ring
    have h1r_pos : 0 < 1 + r := by linarith [ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)]
    have hp1 : (P₁.rnDeriv M x).toReal = 2 * r / (1 + r) := by
      rw [eq_div_iff h1r_pos.ne']
      linear_combination 2 * (by rw [← hM_toReal, ← ENNReal.toReal_mul, hchain1] :
        (P₁.rnDeriv M x).toReal * ((1 + r) / 2) = r)
    have hp0 : (P₀.rnDeriv M x).toReal = 2 / (1 + r) := by
      rw [eq_div_iff h1r_pos.ne']
      linear_combination 2 * (by rw [← hM_toReal, ← ENNReal.toReal_mul, hchain0, hself,
        ENNReal.toReal_one] : (P₀.rnDeriv M x).toReal * ((1 + r) / 2) = 1)
    rw [← mul_add, ← ENNReal.ofReal_toReal hMtop,
      ← ENNReal.ofReal_add (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)
        (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hM_toReal, hp1, hp0]
    congr 1; exact jsGen_eq_klFun ENNReal.toReal_nonneg
  have hlog2_inv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
  have hf_eq : (∫⁻ x, ENNReal.ofReal (f (P₁.rnDeriv P₀ x).toReal) ∂P₀) =
      ENNReal.ofReal (Real.log 2)⁻¹ * (2 * InformationTheory.jensenShannonDiv P₁ P₀) := by
    rw [hkl_sum, ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_mul hlog2_inv.le]; congr 1; dsimp [f]; ring
  rw [hf_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog2_inv.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, jsDivBase2_def]; ring

end FDivergenceBridges

/-! ### Section II.C: Generalized Quasi-$\varepsilon_{(M,m)}$-Neighborhood -/

section GeneralizedNeighborhood

/-- Relative perturbation $h_\varepsilon(x) = \varepsilon^{-1} ((dP_1/dP_0)(x) - 1)$. -/
noncomputable def relPerturb {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (P₁ P₀ : Measure Ω) (x : Ω) : ℝ := ε⁻¹ * ((P₁.rnDeriv P₀ x).toReal - 1)

/-- Definitional unfolding of `relPerturb`. -/
theorem relPerturb_def {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) (x : Ω) :
    relPerturb ε P₁ P₀ x = ε⁻¹ * ((P₁.rnDeriv P₀ x).toReal - 1) := rfl

/-- Scaled second moment coefficient $\Delta = \int h_\varepsilon^2 \, dP_0$. -/
noncomputable def deltaCoeff {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) : ℝ :=
  ∫ x, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀

/-- Definitional unfolding of `deltaCoeff`. -/
theorem deltaCoeff_def {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) :
    deltaCoeff ε P₁ P₀ = ∫ x, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀ := rfl

/-- Nonnegativity of `deltaCoeff`. -/
theorem deltaCoeff_nonneg {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) :
    0 ≤ deltaCoeff ε P₁ P₀ := integral_nonneg fun _ ↦ sq_nonneg _

/-- Finiteness of `chiSqDiv P₁ P₀` implies `P₀`-integrability of `(relPerturb ε P₁ P₀ x) ^ 2`. -/
theorem integrable_relPerturb_sq_of_chiSqDiv_ne_top {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℝ) {P₁ P₀ : Measure Ω} (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    Integrable (fun x ↦ (relPerturb ε P₁ P₀ x) ^ 2) P₀ := by
  simpa only [relPerturb_def, mul_pow] using
    (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hfin).2.const_mul (ε⁻¹ ^ 2)

/-- Scaling identity $\varepsilon^2 \Delta = \chi^2(P_1 \| P_0)$ when `ε ≠ 0` and
`chiSqDiv P₁ P₀ ≠ ⊤`. -/
theorem eps_sq_mul_deltaCoeff_eq_chiSqDivReal {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℝ} (hε : ε ≠ 0) {P₁ P₀ : Measure Ω} (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    ε ^ 2 * deltaCoeff ε P₁ P₀ = chiSqDivReal P₁ P₀ := by
  rw [deltaCoeff_def, chiSqDivReal_eq_integral_of_ac hfin, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [relPerturb_def, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε, one_pow,
    one_mul]

/-- Quotient identity $\Delta = \chi^2(P_1 \| P_0) / \varepsilon^2$ when `ε ≠ 0` and
`chiSqDiv P₁ P₀ ≠ ⊤`. -/
theorem deltaCoeff_eq_chiSqDivReal_div {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℝ} (hε : ε ≠ 0) {P₁ P₀ : Measure Ω} (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    deltaCoeff ε P₁ P₀ = chiSqDivReal P₁ P₀ / ε ^ 2 := by
  rw [← eps_sq_mul_deltaCoeff_eq_chiSqDivReal hε hfin, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]

/-- Restricted second moment $\Delta_\varepsilon = \int_S h_\varepsilon^2 \, dP_0$ on `S`. -/
noncomputable def deltaPi {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (P₁ P₀ : Measure Ω) (S : Set Ω) : ℝ := ∫ x in S, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀

/-- Definitional unfolding of `deltaPi`. -/
theorem deltaPi_def {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) :
    deltaPi ε P₁ P₀ S = ∫ x in S, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀ := rfl

/-- Nonnegativity of `deltaPi`. -/
theorem deltaPi_nonneg {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) :
    0 ≤ deltaPi ε P₁ P₀ S := integral_nonneg fun _ ↦ sq_nonneg _

/-- Tail second moment $\Delta'_\varepsilon = \int_{S^c} h_\varepsilon^2 \, dP_0$. -/
noncomputable def deltaPiCompl {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (P₁ P₀ : Measure Ω) (S : Set Ω) : ℝ := ∫ x in Sᶜ, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀

/-- Definitional unfolding of `deltaPiCompl`. -/
theorem deltaPiCompl_def {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) :
    deltaPiCompl ε P₁ P₀ S = ∫ x in Sᶜ, (relPerturb ε P₁ P₀ x) ^ 2 ∂P₀ := rfl

/-- Nonnegativity of `deltaPiCompl`. -/
theorem deltaPiCompl_nonneg {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₁ P₀ : Measure Ω)
    (S : Set Ω) : 0 ≤ deltaPiCompl ε P₁ P₀ S := integral_nonneg fun _ ↦ sq_nonneg _

/-- Partition identity $\Delta_\varepsilon + \Delta'_\varepsilon = \Delta$ on measurable `S`. -/
theorem deltaPi_add_deltaPiCompl_eq_deltaCoeff {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {P₁ P₀ : Measure Ω} {S : Set Ω} (hS : MeasurableSet S)
    (hfin : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤) :
    deltaPi ε P₁ P₀ S + deltaPiCompl ε P₁ P₀ S = deltaCoeff ε P₁ P₀ := by
  rw [deltaPi_def, deltaPiCompl_def, deltaCoeff_def]
  exact integral_add_compl hS (integrable_relPerturb_sq_of_chiSqDiv_ne_top ε hfin)

/-- Repaired tail Taylor remainder $\bar{\Delta}_\varepsilon(g)$ on `Sᶜ` via $(2 / \varepsilon^2)
R_2(g; 1, dP_1/dP_0)$, well-defined even if $dP_1/dP_0 = 0$ on `Sᶜ`. -/
noncomputable def tailTaylorRemainder {Ω : Type*} [MeasurableSpace Ω] (g : ℝ → ℝ)
    (ε : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) : ℝ :=
  ∫ x in Sᶜ, (2 / ε ^ 2) *
    (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
      (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀

/-- Definitional unfolding of `tailTaylorRemainder`. -/
theorem tailTaylorRemainder_def {Ω : Type*} [MeasurableSpace Ω] (g : ℝ → ℝ)
    (ε : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) :
    tailTaylorRemainder g ε P₁ P₀ S =
      ∫ x in Sᶜ, (2 / ε ^ 2) *
        (g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
          (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) ∂P₀ := rfl

/-- Exact third-derivative integral representation of `tailTaylorRemainder` for $C^3$ generators
`g` on `(0, ∞)` when $dP_1 / dP_0 > 0$ $P_0$-a.e. on `Sᶜ`. -/
theorem tailTaylorRemainder_eq_integral_thirdDeriv {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0)) {ε : ℝ} (hε : ε ≠ 0)
    {P₁ P₀ : Measure Ω} {S : Set Ω}
    (hrn : ∀ᵐ x ∂P₀.restrict Sᶜ, 0 < (P₁.rnDeriv P₀ x).toReal) :
    tailTaylorRemainder g ε P₁ P₀ S =
      ∫ x in Sᶜ, ε * (relPerturb ε P₁ P₀ x) ^ 3 *
        (∫ φ in (0 : ℝ)..1,
          iteratedDeriv 3 g (1 + φ * ε * relPerturb ε P₁ P₀ x) * (1 - φ) ^ 2) ∂P₀ := by
  rw [tailTaylorRemainder_def]; refine integral_congr_ae ?_
  filter_upwards [hrn] with x hx_pos
  have htay := taylor_order_two_eq_integral hg (by simp : (1 : ℝ) ∈ interior (Set.Ioi 0))
    (ordConnected_Ioi.uIcc_subset (by norm_num) hx_pos)
  have hdiff : (P₁.rnDeriv P₀ x).toReal - 1 = ε * relPerturb ε P₁ P₀ x := by
    rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  have hi : (∫ φ in (0 : ℝ)..1,
      iteratedDeriv 3 g (1 + φ * (ε * relPerturb ε P₁ P₀ x)) * (1 - φ) ^ 2) =
      ∫ φ in (0 : ℝ)..1, iteratedDeriv 3 g (1 + φ * ε * relPerturb ε P₁ P₀ x) * (1 - φ) ^ 2 :=
    intervalIntegral.integral_congr fun φ _ ↦ by rw [mul_assoc]
  rw [show g (P₁.rnDeriv P₀ x).toReal - g 1 - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
      (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 =
      g (P₁.rnDeriv P₀ x).toReal - (g 1 + deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) +
        (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) by ring,
    htay, hdiff, hi]
  field_simp [hε]

/-- Definition 1 (generalized quasi-$\varepsilon_{(M,m)}$-neighborhood membership). -/
structure IsInGenQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    (ε m M cTilde : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) : Prop where
  pos_eps : 0 < ε
  pos_m : 0 < m
  pos_M : 0 < M
  cTilde_lt_one : cTilde < 1
  ac : P₁ ≪ P₀
  chiSq_ne_top : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤
  measurable_pi : MeasurableSet S
  ae_bounded : ∀ᵐ x ∂P₀.restrict S, -m ≤ relPerturb ε P₁ P₀ x ∧ relPerturb ε P₁ P₀ x ≤ M
  tail_lt : ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ < cTilde * chiSqDivReal P₁ P₀

/-- Condition (3) of Definition 1: proportional bounds on `tailTaylorRemainder` vs `deltaCoeff`. -/
structure GenQuasiEpsRemainderBound {Ω : Type*} [MeasurableSpace Ω] (g : ℝ → ℝ)
    (ε cHatPrime cHat : ℝ) (P₁ P₀ : Measure Ω) (S : Set Ω) : Prop where
  lower_le : cHatPrime * deltaCoeff ε P₁ P₀ ≤ tailTaylorRemainder g ε P₁ P₀ S
  le_upper : tailTaylorRemainder g ε P₁ P₀ S ≤ cHat * deltaCoeff ε P₁ P₀

/-- Special case $P_0(\Pi_\varepsilon) = 1$ from Remark 3: $h_\varepsilon \in [-m, M]$ $P_0$-a.e. -/
structure IsInLocalQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    (ε m M : ℝ) (P₁ P₀ : Measure Ω) : Prop where
  pos_eps : 0 < ε
  pos_m : 0 < m
  pos_M : 0 < M
  ac : P₁ ≪ P₀
  chiSq_ne_top : InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤
  ae_bounded : ∀ᵐ x ∂P₀, -m ≤ relPerturb ε P₁ P₀ x ∧ relPerturb ε P₁ P₀ x ≤ M

/-- Pointwise lower bound $-\varepsilon^{-1} \le h_\varepsilon(x)$ from $dP_1 / dP_0 \ge 0$. -/
theorem neg_inv_le_relPerturb {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 < ε)
    (P₁ P₀ : Measure Ω) (x : Ω) : -ε⁻¹ ≤ relPerturb ε P₁ P₀ x := by
  rw [relPerturb_def]
  simpa using mul_le_mul_of_nonneg_left
    (by linarith [ENNReal.toReal_nonneg (a := P₁.rnDeriv P₀ x)] :
      (-1 : ℝ) ≤ (P₁.rnDeriv P₀ x).toReal - 1) (inv_pos.mpr hε).le

/-- **Remark 1 (tightening lower bound to $\varepsilon m \le 1$)**: replacing `m` by `min m ε⁻¹`. -/
theorem IsInGenQuasiEps.min_inv {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    IsInGenQuasiEps ε (min m ε⁻¹) M cTilde P₁ P₀ S ∧ ε * min m ε⁻¹ ≤ 1 := by
  refine ⟨⟨h.pos_eps, lt_min h.pos_m (inv_pos.mpr h.pos_eps), h.pos_M, h.cTilde_lt_one, h.ac,
    h.chiSq_ne_top, h.measurable_pi, ?_, h.tail_lt⟩,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) h.pos_eps.le).trans_eq
      (mul_inv_cancel₀ h.pos_eps.ne')⟩
  filter_upwards [h.ae_bounded] with x hx
  refine ⟨?_, hx.2⟩
  rcases le_total m ε⁻¹ with hm | hm
  · rw [min_eq_left hm]; exact hx.1
  · rw [min_eq_right hm]; exact neg_inv_le_relPerturb h.pos_eps P₁ P₀ x

/-- **Remark 1**: tight essential lower bound `-m` of `relPerturb` on `S` forces `ε * m ≤ 1`. -/
theorem mul_le_one_of_isInGenQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S)
    (htight : ∀ δ > 0, P₀ (S ∩ {x | relPerturb ε P₁ P₀ x ≤ -m + δ}) ≠ 0) : ε * m ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hm_gt : ε⁻¹ < m := (inv_lt_iff_one_lt_mul₀ h.pos_eps).mpr (by linarith)
  have hempty : S ∩ {x | relPerturb ε P₁ P₀ x ≤ -m + (m - ε⁻¹) / 2} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hle; linarith [neg_inv_le_relPerturb h.pos_eps P₁ P₀ x]
  exact htight ((m - ε⁻¹) / 2) (by linarith) (by rw [hempty, measure_empty])

/-- In any generalized quasi-$\varepsilon_{(M,m)}$-neighborhood, `0 < chiSqDivReal P₁ P₀`. -/
theorem IsInGenQuasiEps.chiSqDivReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) : 0 < chiSqDivReal P₁ P₀ := by
  have hlt := (integral_nonneg fun _ ↦ sq_nonneg _).trans_lt h.tail_lt
  by_contra hle; push Not at hle
  rw [le_antisymm hle (chiSqDivReal_nonneg P₁ P₀), mul_zero] at hlt; exact lt_irrefl 0 hlt

/-- In any generalized quasi-$\varepsilon_{(M,m)}$-neighborhood, `0 < cTilde`. -/
theorem IsInGenQuasiEps.cTilde_pos {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) : 0 < cTilde :=
  pos_of_mul_pos_left ((integral_nonneg fun _ ↦ sq_nonneg _).trans_lt h.tail_lt)
    (chiSqDivReal_nonneg P₁ P₀)

private lemma sq_rnDeriv_sub_one_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} (hε : 0 < ε) {P₁ P₀ : Measure Ω} {x : Ω}
    (hx : -m ≤ relPerturb ε P₁ P₀ x ∧ relPerturb ε P₁ P₀ x ≤ M) :
    ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ≤ ε ^ 2 * (max m M) ^ 2 := by
  have hdiff : ((P₁.rnDeriv P₀ x).toReal - 1) = ε * relPerturb ε P₁ P₀ x := by
    rw [relPerturb_def, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have habs : |relPerturb ε P₁ P₀ x| ≤ max m M :=
    abs_le.mpr ⟨by linarith [le_max_left m M], hx.2.trans (le_max_right m M)⟩
  rw [hdiff, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (sq_abs (relPerturb ε P₁ P₀ x) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg ε)

/-- **Remark 3 (repaired with `max m M`)**: `(1 - cTilde) * chiSqDivReal P₁ P₀ <
ε ^ 2 * (max m M) ^ 2 * P₀.real S`. -/
theorem one_sub_cTilde_mul_chiSqDivReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} [IsFiniteMeasure P₀] {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    (1 - cTilde) * chiSqDivReal P₁ P₀ < ε ^ 2 * (max m M) ^ 2 * P₀.real S := by
  obtain ⟨_, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top h.chiSq_ne_top
  have hsplit : chiSqDivReal P₁ P₀ =
      (∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀) +
        ∫ x in Sᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ := by
    rw [chiSqDivReal_eq_integral_of_ac h.chiSq_ne_top, ← integral_add_compl h.measurable_pi hint]
  have hpi_le : ∫ x in S, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ ≤
      ε ^ 2 * (max m M) ^ 2 * P₀.real S := by
    refine (integral_mono_ae hint.integrableOn
      (integrableOn_const (C := ε ^ 2 * (max m M) ^ 2)) ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    filter_upwards [h.ae_bounded] with x hx using sq_rnDeriv_sub_one_le_of_bounded h.pos_eps hx
  have hlt := add_lt_add_of_le_of_lt hpi_le h.tail_lt; rw [← hsplit] at hlt; linarith

/-- **Remark 3 (repaired with `max m M`)**: for a probability measure `P₀`,
`(1 - cTilde) * chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2`. -/
theorem one_sub_cTilde_mul_chiSqDivReal_le {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    (1 - cTilde) * chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2 :=
  (one_sub_cTilde_mul_chiSqDivReal_lt h).le.trans
    (mul_le_of_le_one_right (by positivity) measureReal_le_one)

/-- **Remark 3**: `chiSqDivReal P₁ P₀ < ε ^ 2 * (max m M) ^ 2 / (1 - cTilde)`. -/
theorem chiSqDivReal_lt_of_isInGenQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    chiSqDivReal P₁ P₀ < ε ^ 2 * (max m M) ^ 2 / (1 - cTilde) := by
  rw [lt_div_iff₀ (sub_pos.mpr h.cTilde_lt_one), mul_comm]
  exact (one_sub_cTilde_mul_chiSqDivReal_lt h).trans_le
    (mul_le_of_le_one_right (by positivity) measureReal_le_one)

/-- Non-strict Remark 3 bound: `chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2 / (1 - cTilde)`. -/
theorem chiSqDivReal_le_of_isInGenQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (h : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2 / (1 - cTilde) :=
  (chiSqDivReal_lt_of_isInGenQuasiEps h).le

/-- Local quasi-$\varepsilon$-neighborhood bound: `chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2`. -/
theorem IsInLocalQuasiEps.chiSqDivReal_le {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) : chiSqDivReal P₁ P₀ ≤ ε ^ 2 * (max m M) ^ 2 := by
  obtain ⟨_, hint⟩ := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top h.chiSq_ne_top
  rw [chiSqDivReal_eq_integral_of_ac h.chiSq_ne_top]
  refine (integral_mono_ae hint (integrable_const (ε ^ 2 * (max m M) ^ 2)) ?_).trans_eq
    (by simp [probReal_univ])
  filter_upwards [h.ae_bounded] with x hx using sq_rnDeriv_sub_one_le_of_bounded h.pos_eps hx

/-- When `max m M = 1`, `IsInLocalQuasiEps ε m M P₁ P₀` implies `chiSqDivReal P₁ P₀ ≤ ε ^ 2`. -/
theorem IsInLocalQuasiEps.chiSqDivReal_le_sq_of_max_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmax : max m M = 1) :
    chiSqDivReal P₁ P₀ ≤ ε ^ 2 := by simpa [hmax] using h.chiSqDivReal_le

/-- Definition 2 (quasi-$\varepsilon$-neighborhood ball $\mathcal{N}_\varepsilon(P_0)$). -/
def quasiEpsBall {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P₀ : Measure Ω) : Set (Measure Ω) :=
  {P₁ | P₁ ≪ P₀ ∧ InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤ ∧ chiSqDivReal P₁ P₀ ≤ ε ^ 2}

/-- Membership characterization for `quasiEpsBall`. -/
@[simp, grind =]
theorem mem_quasiEpsBall_iff {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {P₁ P₀ : Measure Ω} :
    P₁ ∈ quasiEpsBall ε P₀ ↔
      P₁ ≪ P₀ ∧ InformationTheory.chiSqDiv P₁ P₀ ≠ ⊤ ∧ chiSqDivReal P₁ P₀ ≤ ε ^ 2 := Iff.rfl

/-- Any distribution in `IsInLocalQuasiEps ε m M P₁ P₀` with `max m M ≤ 1` lies in
`quasiEpsBall ε P₀`. -/
theorem IsInLocalQuasiEps.mem_quasiEpsBall {Ω : Type*} [MeasurableSpace Ω]
    {ε m M : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (h : IsInLocalQuasiEps ε m M P₁ P₀) (hmax : max m M ≤ 1) : P₁ ∈ quasiEpsBall ε P₀ := by
  refine ⟨h.ac, h.chiSq_ne_top, ?_⟩
  have h1 : (max m M) ^ 2 ≤ 1 := by nlinarith [le_max_left m M, h.pos_m]
  exact h.chiSqDivReal_le.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)).trans_eq (mul_one _))

/-- Finite-alphabet Pearson $\chi^2$-divergence formula from Definition 2. -/
theorem chiSqDivReal_fintype_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P₁ P₀ : Measure Ω} [IsFiniteMeasure P₀] (h : P₁ ≪ P₀) :
    chiSqDivReal P₁ P₀ = ∑ z : Ω, (P₁.real {z} - P₀.real {z}) ^ 2 / P₀.real {z} := by
  rw [chiSqDivReal_def, InformationTheory.chiSqDiv_of_ac h, lintegral_fintype]
  have hterm (z : Ω) : ENNReal.ofReal (((P₁.rnDeriv P₀ z).toReal - 1) ^ 2) * P₀ {z} =
      ENNReal.ofReal ((P₁.real {z} - P₀.real {z}) ^ 2 / P₀.real {z}) := by
    by_cases hz : P₀ {z} = 0
    · simp [hz, Measure.real, h hz]
    · have hz_pos : 0 < P₀.real {z} := ENNReal.toReal_pos hz (measure_ne_top P₀ {z})
      have hrn : (P₁.rnDeriv P₀ z).toReal = P₁.real {z} / P₀.real {z} := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hz (measure_ne_top P₀ {z}),
          ENNReal.toReal_div]; rfl
      rw [← ofReal_measureReal (μ := P₀) (s := {z}), ← ENNReal.ofReal_mul (sq_nonneg _), hrn]
      congr 1; field_simp [hz_pos.ne']
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (by positivity)

private lemma bernoulli_eval_true (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulli_eval_false (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulli_pos_of_open {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (b : Bool) : bernoulliMeasure true false p {b} ≠ 0 := by
  intro h0
  have hreal : (bernoulliMeasure true false p).real {b} = 0 := by simp [Measure.real, h0]
  cases b <;> [rw [bernoulli_eval_false] at hreal; rw [bernoulli_eval_true] at hreal] <;> linarith

private lemma bernoulli_rnDeriv_eq {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : Bool) :
    ((bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q) b).toReal =
      (bernoulliMeasure true false p).real {b} / (bernoulliMeasure true false q).real {b} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulli_pos_of_open hq0 hq1 b)
    (measure_ne_top _ {b}), ENNReal.toReal_div]; rfl

private lemma bernoulli_chiSq_ne_top {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    bernoulliMeasure true false p ≪ bernoulliMeasure true false q ∧
      InformationTheory.chiSqDiv (bernoulliMeasure true false p)
        (bernoulliMeasure true false q) ≠ ⊤ := by
  have hPQ : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (bernoulli_pos_of_open hq0 hq1)
  refine ⟨hPQ, ?_⟩
  rw [InformationTheory.chiSqDiv_of_ac hPQ, lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Joint non-vacuity witness on `Bool` for `IsInGenQuasiEps` with a proper non-null `S = {false}`
and non-null complement `Sᶜ = {true}`. -/
theorem exists_isInGenQuasiEps_bool_witness :
    ∃ (P₁ P₀ : Measure Bool) (S : Set Bool),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧ 0 < P₀.real S ∧ P₀.real S < 1 ∧
      IsInGenQuasiEps (1 / 2) (1 / 2) (1 / 2) (9 / 10) P₁ P₀ S := by
  let p₁ : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
  let p₀ : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p₁; let P₀ := bernoulliMeasure true false p₀
  obtain ⟨hPQ, hfin⟩ := bernoulli_chiSq_ne_top (p := p₁) (q := p₀) (by norm_num) (by norm_num)
  have hP₀_f : P₀.real {false} = 4 / 5 := by rw [bernoulli_eval_false]; norm_num [p₀]
  have hchi : chiSqDivReal P₁ P₀ = 1 / 4 := by
    rw [chiSqDivReal_fintype_eq hPQ, Fintype.sum_bool, bernoulli_eval_false, bernoulli_eval_false,
      bernoulli_eval_true, bernoulli_eval_true]; norm_num [p₁, p₀]
  have hrn_f : (P₁.rnDeriv P₀ false).toReal = 3 / 4 := by
    rw [bernoulli_rnDeriv_eq (by norm_num) (by norm_num), bernoulli_eval_false,
      bernoulli_eval_false]; norm_num [p₁, p₀]
  have hrn_t : (P₁.rnDeriv P₀ true).toReal = 2 := by
    rw [bernoulli_rnDeriv_eq (by norm_num) (by norm_num), bernoulli_eval_true,
      bernoulli_eval_true]; norm_num [p₁, p₀]
  have hae : ∀ᵐ x ∂P₀.restrict ({false} : Set Bool),
      -(1 / 2 : ℝ) ≤ relPerturb (1 / 2) P₁ P₀ x ∧ relPerturb (1 / 2) P₁ P₀ x ≤ 1 / 2 := by
    rw [ae_restrict_iff' (measurableSet_singleton false)]
    exact ae_of_all _ fun x hx ↦ by
      obtain rfl : x = false := hx; rw [relPerturb_def, hrn_f]; norm_num
  have htail : ∫ x in ({false} : Set Bool)ᶜ, ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ = 1 / 5 := by
    rw [show ({false} : Set Bool)ᶜ = {true} by ext b; cases b <;> simp,
      MeasureTheory.integral_singleton, smul_eq_mul, bernoulli_eval_true, hrn_t]; norm_num [p₀]
  exact ⟨P₁, P₀, {false}, inferInstance, inferInstance, by rw [hP₀_f]; norm_num,
    by rw [hP₀_f]; norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num, hPQ, hfin,
      measurableSet_singleton false, hae, by rw [htail, hchi]; norm_num⟩⟩

/-- Joint non-vacuity witness on `Bool` for `IsInLocalQuasiEps` and `quasiEpsBall`. -/
theorem exists_isInLocalQuasiEps_bool_witness :
    ∃ (P₁ P₀ : Measure Bool),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₀ ∧
      IsInLocalQuasiEps (1 / 2) 1 1 P₁ P₀ ∧ P₁ ∈ quasiEpsBall (1 / 2) P₀ := by
  let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P₁ := bernoulliMeasure true false p₁; let P₀ := bernoulliMeasure true false p₀
  obtain ⟨hPQ, hfin⟩ := bernoulli_chiSq_ne_top (p := p₁) (q := p₀) (by norm_num) (by norm_num)
  have hloc : IsInLocalQuasiEps (1 / 2) 1 1 P₁ P₀ :=
    ⟨by norm_num, by norm_num, by norm_num, hPQ, hfin, ae_of_all _ fun b ↦ by
      cases b <;> rw [relPerturb_def, bernoulli_rnDeriv_eq (by norm_num) (by norm_num)]
      · rw [bernoulli_eval_false, bernoulli_eval_false]; norm_num [p₁, p₀]
      · rw [bernoulli_eval_true, bernoulli_eval_true]; norm_num [p₁, p₀]⟩
  exact ⟨P₁, P₀, inferInstance, inferInstance, hloc, hloc.mem_quasiEpsBall (by norm_num)⟩

end GeneralizedNeighborhood

end Papers.arxiv_2406_00939
