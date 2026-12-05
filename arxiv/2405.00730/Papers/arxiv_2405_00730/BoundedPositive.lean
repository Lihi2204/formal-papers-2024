module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2405_00730.WeightedHilbert

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Euler–Lagrange Regularity, Pointwise Bounds, and Nondecreasing Potentials

This module completes the formalization of Section 3 (`\label{sec:2.1}`) of *Two-step minimization
approach to an $L^\infty$-constrained variational problem with a generalized potential*
(`arXiv:2405.00730`), building on `Papers.«arxiv-2405.00730».WeightedHilbert` under standard Lean
axioms:

1. $W^{2,\infty}(\mathbb{R} \setminus \{a\})$ Euler–Lagrange regularity and two-sided exponential
   pointwise and derivative estimates for the unique first-step minimizer $u_a \in K_a$
   (`existsUnique_boundedPositive_firstStepMin`, Theorem `\ref{th1}`, `\eqref{uaua}`,
   `\eqref{p1}`–`\eqref{p3}`).
2. Asymptotics $m(V) = \lim_{a \to -\infty} F(a; V) = 2\sqrt{v_0}$, strict monotonicity of
   $a \mapsto F(a; V)$ and emptiness of $M(V)$ when $v_0 < v_1$, and full characterization of
   $m(V)$ and $M(V)$ for positive constant potentials (`nondecreasing_potential_properties`,
   Theorem `\ref{nondecreasingV}`).

## Main declarations

* `Papers.«arxiv-2405.00730».existsUnique_boundedPositive_firstStepMin`: Theorem `\ref{th1}`
  (`\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`).
* `Papers.«arxiv-2405.00730».nondecreasing_potential_properties`: Theorem `\ref{nondecreasingV}`.

## Source correspondence

* Section 3 (`\label{sec:2.1}`, `\eqref{bddV}`, `\eqref{Fa}`, Theorem `\ref{th1}`,
  `\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`, Theorem `\ref{nondecreasingV}`) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-! ### Euler–Lagrange regularity and two-sided exponential bounds (Theorem `\ref{th1}`) -/

private lemma intervalIntegrable_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ volume) (x y : ℝ) :
    IntervalIntegrable f volume x y := by
  have : IsFiniteMeasure (volume.restrict (uIoc x y)) := ⟨by simp⟩
  exact intervalIntegrable_iff.mpr ((hf.mono_measure Measure.restrict_le_self).integrable le_top)

private lemma exists_rightDeriv_properties {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    ∃ g : ℝ → ℝ,
      Continuous g ∧
      Monotone g ∧
      (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] g ∧
      MemLp (h1DerivL u_a : ℝ → ℝ) ⊤ (volume.restrict (Ioi a)) ∧
      (∀ x y : ℝ, g y - g x = ∫ s in x..y, (V₀ : ℝ → ℝ) s * realLineEval u_a s) ∧
      (∀ x y : ℝ, a ≤ x → x ≤ y → realLineEval u_a y - realLineEval u_a x = ∫ s in x..y, g s) ∧
      (∀ x : ℝ, a < x → HasDerivAt (realLineEval u_a) (g x) x) ∧
      (∀ x : ℝ, a < x → g x ≤ 0) := by
  let f'' : ℝ → ℝ := fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u_a x
  have hf''_mem : MemLp f'' ⊤ volume := memLp_top_mul_realLineEval V₀ u_a
  have hf''_int : ∀ x y : ℝ, IntervalIntegrable f'' volume x y :=
    intervalIntegrable_of_memLp_top hf''_mem
  have hf''_nonneg : ∀ᵐ x ∂volume, 0 ≤ f'' x := by
    filter_upwards [ae_essInf_le_of_memLp_top V₀] with x ht
    exact mul_nonneg ((isBoundedPositive_iff.mp hV₀).le.trans ht)
      (nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x)
  have hd_Ioi : HasWeakLineDerivOn volume ⟨Ioi a, isOpen_Ioi⟩ (h1DerivL u_a : ℝ → ℝ) f'' 1 :=
    ((TauCeti.hasWeakLineDerivOn_ne_iff a).mp
      (hasWeakLineDerivOn_h1DerivL_ne hV₀ hu_mem hu_min)).2
  let I_n : ℕ → Set ℝ := fun n ↦ Ioo (a + 1 / ((n : ℝ) + 2)) (a + ((n : ℝ) + 2))
  have ha1_mem : ∀ n : ℕ, a + 1 ∈ I_n n := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    · linarith
  have hex_c : ∀ n : ℕ, ∃ cn : ℝ,
      (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (I_n n)]
        fun t ↦ cn + ∫ s in (a + 1)..t, f'' s := fun n ↦ by
    have hsub : I_n n ⊆ Ioi a := fun x hx ↦ by
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hx1 : a + 1 / ((n : ℝ) + 2) < x := (mem_Ioo.mp hx).1
      rw [mem_Ioi]
      linarith
    exact (hd_Ioi.mono (Ω' := ⟨I_n n, isOpen_Ioo⟩) hsub).exists_ae_eq_add_intervalIntegral
      (ha1_mem n)
  choose c hc using hex_c
  have hc_eq : ∀ n : ℕ, c n = c 0 := fun n ↦ by
    have hsub : I_n 0 ⊆ I_n n := fun x hx ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((0 : ℝ) + 2) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hhi : x < a + ((0 : ℝ) + 2) := by simpa [I_n] using hx.2
      exact ⟨by linarith [hx.1], by linarith⟩
    have hae0 : (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (I_n 0)]
        fun t ↦ c 0 + ∫ s in (a + 1)..t, f'' s := hc 0
    have haen : (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (I_n 0)]
        fun t ↦ c n + ∫ s in (a + 1)..t, f'' s :=
      (hc n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hne_bot : (ae (volume.restrict (I_n 0))).NeBot := by
      rw [neBot_iff, Ne, ae_eq_bot]
      intro h0
      have hvol := congr_arg (fun μ : Measure ℝ ↦ μ (I_n 0)) h0
      rw [Measure.restrict_apply measurableSet_Ioo, inter_self] at hvol
      have hpos : (0 : ℝ≥0∞) < volume (I_n 0) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by norm_num)
      rw [hvol] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨t, ht⟩ := (hae0.and haen).exists
    linarith [ht.1, ht.2]
  let g : ℝ → ℝ := fun t ↦ c 0 + ∫ s in (a + 1)..t, f'' s
  have hg_ae : (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] g := by
    have hunion : Ioi a = ⋃ n : ℕ, I_n n := by
      ext t
      simp only [mem_Ioi, mem_iUnion, I_n, mem_Ioo]
      refine ⟨fun ht ↦ ?_, fun ⟨n, hn1, _⟩ ↦ by
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith⟩
      obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / (t - a))
      obtain ⟨n2, hn2⟩ := exists_nat_gt (t - a)
      refine ⟨max n1 n2, ?_, ?_⟩
      · have hle : (n1 : ℝ) ≤ max n1 n2 := by exact_mod_cast le_max_left n1 n2
        have hm_nn : (0 : ℝ) ≤ (max n1 n2 : ℕ) := Nat.cast_nonneg _
        have hdiv : 1 / (((max n1 n2 : ℕ) : ℝ) + 2) < t - a := by
          rw [div_lt_iff₀ (by linarith)]
          have h1 : 1 < (n1 : ℝ) * (t - a) := (div_lt_iff₀ (sub_pos.mpr ht)).mp hn1
          nlinarith [sub_pos.mpr ht]
        linarith
      · have hle : (n2 : ℝ) ≤ max n1 n2 := by exact_mod_cast le_max_right n1 n2
        linarith
    rw [hunion]
    change ∀ᵐ x ∂volume.restrict (⋃ n, I_n n), (h1DerivL u_a : ℝ → ℝ) x = g x
    rw [ae_restrict_iUnion_iff]
    intro n
    filter_upwards [hc n] with t ht
    rw [ht, hc_eq n]
  have hg_sub : ∀ x y : ℝ, g y - g x = ∫ s in x..y, f'' s := fun x y ↦ by
    dsimp only [g]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hf''_int (a + 1) y) (hf''_int (a + 1) x)]
  have hC_nn : 0 ≤ ‖V₀‖ * realLineSupNorm u_a :=
    mul_nonneg (norm_nonneg _) (realLineSupNorm_nonneg _)
  have hg_lip : ∀ x y : ℝ, |g y - g x| ≤ (‖V₀‖ * realLineSupNorm u_a) * |y - x| := fun x y ↦ by
    rw [hg_sub x y, ← Real.norm_eq_abs]
    have hae : ∀ᵐ s ∂volume, ‖f'' s‖ ≤ ‖V₀‖ * realLineSupNorm u_a := by
      filter_upwards [Lp.ae_norm_le_norm_top V₀] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by rwa [← Real.norm_eq_abs]) (abs_realLineEval_le_realLineSupNorm u_a s)
        (abs_nonneg _) (norm_nonneg _)
    rcases le_total x y with hxy | hyx
    · rw [intervalIntegral.integral_of_le hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
      calc ‖∫ s in Ioc x y, f'' s‖
          ≤ ∫ s in Ioc x y, ‖f'' s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc x y, ‖V₀‖ * realLineSupNorm u_a :=
            setIntegral_mono_ae_restrict ((hf''_int x y).norm.1)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_restrict_of_ae hae)
        _ = (‖V₀‖ * realLineSupNorm u_a) * (y - x) := by
            simp [sub_nonneg.mpr hxy, mul_comm]
    · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hyx,
        abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      calc ‖∫ s in Ioc y x, f'' s‖
          ≤ ∫ s in Ioc y x, ‖f'' s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc y x, ‖V₀‖ * realLineSupNorm u_a :=
            setIntegral_mono_ae_restrict ((hf''_int y x).norm.1)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_restrict_of_ae hae)
        _ = (‖V₀‖ * realLineSupNorm u_a) * (x - y) := by
            simp [sub_nonneg.mpr hyx, mul_comm]
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let L : ℝ := ‖V₀‖ * realLineSupNorm u_a + 1
    have hL : 0 < L := by linarith
    refine ⟨ε / L, div_pos hε hL, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |g y - g x| ≤ (‖V₀‖ * realLineSupNorm u_a) * |y - x| := hg_lip x y
      _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
      _ = ε := mul_div_cancel₀ _ hL.ne'
  have hg_mono : Monotone g := fun x y hxy ↦ by
    rw [← sub_nonneg, hg_sub x y, intervalIntegral.integral_of_le hxy]
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf''_nonneg)
  have hu_ftc_pos : ∀ x y : ℝ, a < x → x ≤ y →
      realLineEval u_a y - realLineEval u_a x = ∫ s in x..y, g s := fun x y hax hxy ↦ by
    rw [realLineEval_sub_eq_integral_h1DerivL u_a x y,
      intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hsub : Ioc x y ⊆ Ioi a := fun s (hs : s ∈ Ioc x y) ↦ hax.trans hs.1
    have hle_m : volume.restrict (Ioc x y) ≤ volume.restrict (Ioi a) :=
      Measure.restrict_mono hsub le_rfl
    have hae_sub : (h1DerivL u_a : ℝ → ℝ) =ᵐ[volume.restrict (Ioc x y)] g :=
      hg_ae.filter_mono (ae_mono hle_m)
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_sub] with s hs hs_mem
    exact hs hs_mem
  have hu_ftc : ∀ x y : ℝ, a ≤ x → x ≤ y →
      realLineEval u_a y - realLineEval u_a x = ∫ s in x..y, g s := by
    intro x y hax hxy
    rcases eq_or_lt_of_le hax with hxa | hax'
    · rcases eq_or_lt_of_le hxy with hxy_eq | hay
      · simp [hxy_eq]
      · let xk : ℕ → ℝ := fun k ↦ x + (y - x) / ((k : ℝ) + 2)
        have hxk_tend : Tendsto xk atTop (nhds x) := by
          have h0 : Tendsto (fun k : ℕ ↦ (y - x) / ((k : ℝ) + 2)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [xk] using tendsto_const_nhds.add h0
        have hxk_gt : ∀ k : ℕ, a < xk k := fun k ↦ by
          have : 0 < (y - x) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hay) (by positivity)
          dsimp only [xk]; linarith
        have hxk_le : ∀ k : ℕ, xk k ≤ y := fun k ↦ by
          have h1 : (y - x) / ((k : ℝ) + 2) ≤ y - x :=
            div_le_self (sub_nonneg.mpr hay.le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [xk]; linarith
        have hlhs : Tendsto (fun k ↦ realLineEval u_a y - realLineEval u_a (xk k))
            atTop (nhds (realLineEval u_a y - realLineEval u_a x)) :=
          tendsto_const_nhds.sub ((continuous_realLineEval u_a).continuousAt.tendsto.comp hxk_tend)
        have hrhs : Tendsto (fun k ↦ ∫ s in (xk k)..y, g s) atTop (nhds (∫ s in x..y, g s)) := by
          have hsub : ∀ k : ℕ, (∫ s in (xk k)..y, g s) =
              (∫ s in x..y, g s) - (∫ s in x..(xk k), g s) := fun k ↦ by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable x (xk k)) (hg_cont.intervalIntegrable (xk k) y)]
            ring
          simp_rw [hsub]
          have h0 : Tendsto (fun k : ℕ ↦ ∫ s in x..(xk k), g s) atTop (nhds 0) := by
            have hcont0 : ContinuousAt (fun t ↦ ∫ s in x..t, g s) x :=
              (intervalIntegral.continuous_primitive (fun u v ↦ hg_cont.intervalIntegrable u v)
                x).continuousAt
            have heval0 : (∫ s in x..x, g s) = 0 := intervalIntegral.integral_same
            have hcomp : Tendsto (fun k : ℕ ↦ ∫ s in x..xk k, g s) atTop
                (nhds (∫ s in x..x, g s)) :=
              hcont0.tendsto.comp hxk_tend
            rwa [heval0] at hcomp
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_nhds_unique hlhs
          (hrhs.congr' (Eventually.of_forall fun k ↦ (hu_ftc_pos _ _ (hxk_gt k) (hxk_le k)).symm))
    · exact hu_ftc_pos x y hax' hxy
  have hu_deriv : ∀ x : ℝ, a < x → HasDerivAt (realLineEval u_a) (g x) x := by
    intro x hax
    have hF : HasDerivAt (fun t ↦ realLineEval u_a (a + 1) + ∫ s in (a + 1)..t, g s) (g x) x := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (a + 1) x)
        (hg_cont.stronglyMeasurableAtFilter volume (nhds x)) hg_cont.continuousAt
      simpa using hd.const_add (realLineEval u_a (a + 1))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hax] with t ht
    by_cases h1t : a + 1 ≤ t
    · have h1a : a ≤ a + 1 := by linarith
      have h := hu_ftc (a + 1) t h1a h1t
      linarith
    · have ht1 : t ≤ a + 1 := le_of_not_ge h1t
      have h := hu_ftc t (a + 1) ht.le ht1
      rw [intervalIntegral.integral_symm]
      linarith
  have hg_nonpos : ∀ x : ℝ, a < x → g x ≤ 0 := by
    intro x hax
    by_contra hnot
    have hgx : 0 < g x := not_le.mp hnot
    have hcontra : ∀ y ≥ x, realLineEval u_a x + g x * (y - x) ≤ realLineEval u_a y := by
      intro y hxy
      have hint : g x * (y - x) ≤ ∫ s in x..y, g s := by
        have hconst : (∫ _ in x..y, g x) = g x * (y - x) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
          (hg_cont.intervalIntegrable x y) fun s hs ↦ hg_mono hs.1
      linarith [hu_ftc x y hax.le hxy]
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_realLineEval_atTop u_a).eventually (Iio_mem_nhds zero_lt_one))
    let y : ℝ := max (max x M) (x + (2 - realLineEval u_a x) / g x + 1)
    have hxy : x ≤ y := (le_max_left x M).trans (le_max_left _ _)
    have hMy : M ≤ y := (le_max_right x M).trans (le_max_left _ _)
    have hbig : 2 ≤ realLineEval u_a x + g x * (y - x) := by
      have hy_ge : x + (2 - realLineEval u_a x) / g x + 1 ≤ y := le_max_right _ _
      have hmul : g x * ((2 - realLineEval u_a x) / g x) ≤ g x * (y - x) :=
        mul_le_mul_of_nonneg_left (by linarith) hgx.le
      rw [mul_div_cancel₀ _ hgx.ne'] at hmul
      linarith
    linarith [hcontra y hxy, hM y hMy]
  have hmemTop_Ioi : MemLp (h1DerivL u_a : ℝ → ℝ) ⊤ (volume.restrict (Ioi a)) := by
    have hbd_g : MemLp g ⊤ (volume.restrict (Ioi a)) := by
      refine memLp_top_of_bound hg_cont.aestronglyMeasurable
        (|g (a + 1)| + ‖V₀‖ * realLineSupNorm u_a + 1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have hgx0 : g x ≤ 0 := hg_nonpos x hx
      have hgx_lo : g (a + 1) - (‖V₀‖ * realLineSupNorm u_a) ≤ g x := by
        rcases le_total (a + 1) x with h1x | hx1
        · linarith [hg_mono h1x]
        · have hdiff : g (a + 1) - g x ≤ (‖V₀‖ * realLineSupNorm u_a) * |(a + 1) - x| :=
            (le_abs_self _).trans (hg_lip x (a + 1))
          rw [abs_of_nonneg (by linarith)] at hdiff
          have hmul1 : (‖V₀‖ * realLineSupNorm u_a) * (a + 1 - x) ≤
              ‖V₀‖ * realLineSupNorm u_a := by
            have hlt1 : a + 1 - x ≤ 1 := by linarith [mem_Ioi.mp hx]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hlt1 hC_nn
          linarith
      obtain ⟨hlo, _⟩ := abs_le.mp (le_rfl : |g (a + 1)| ≤ |g (a + 1)|)
      exact ⟨by linarith, by linarith [abs_nonneg (g (a + 1))]⟩
    exact hbd_g.ae_eq hg_ae.symm
  exact ⟨g, hg_cont, hg_mono, hg_ae, hmemTop_Ioi, hg_sub, hu_ftc, hu_deriv, hg_nonpos⟩

private lemma exists_wkp_two_ne_of_isMinOn {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    ∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ ⊤ 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict {x : ℝ | x ≠ a}] realLineEval u_a ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict {x : ℝ | x ≠ a}]
        fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u_a x := by
  obtain ⟨_, _, _, _, hmem_Ioi, _, _, _, _⟩ :=
    exists_rightDeriv_properties hV₀ hu_mem hu_min
  obtain ⟨hrefl_mem, hrefl_min⟩ := reflH1_isMinOn hu_mem hu_min
  obtain ⟨_, _, _, _, hmem_Ioi_refl, _, _, _, _⟩ :=
    exists_rightDeriv_properties (isBoundedPositive_reflLpTop hV₀) hrefl_mem hrefl_min
  have hmem_Iio : MemLp (h1DerivL u_a : ℝ → ℝ) ⊤ (volume.restrict (Iio a)) := by
    have hae : (fun x ↦ -(h1DerivL (reflH1 u_a) : ℝ → ℝ) (-x)) =ᵐ[volume.restrict (Iio a)]
        (h1DerivL u_a : ℝ → ℝ) := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
        (h1DerivL_reflH1_ae u_a)
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [hx, neg_neg, neg_neg]
    have hcomp : MemLp (fun x ↦ -(h1DerivL (reflH1 u_a) : ℝ → ℝ) (-x)) ⊤
        (volume.restrict (Iio a)) := by
      have hmp : MeasurePreserving Neg.neg (volume.restrict (Iio a))
          (volume.restrict (Ioi (-a))) := by
        have hpre : Neg.neg ⁻¹' Ioi (-a) = Iio a := by ext x; simp
        refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
        rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply hs,
          Measure.restrict_apply (measurable_neg hs), ← hpre, ← Set.preimage_inter]
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
          (s := s ∩ Ioi (-a)) (hs.inter measurableSet_Ioi).nullMeasurableSet
        simpa only [Set.inter_comm] using h1
      exact (hmem_Ioi_refl.comp_measurePreserving hmp).neg
    exact hcomp.ae_eq hae
  have hmem_ne : MemLp (h1DerivL u_a : ℝ → ℝ) ⊤ (volume.restrict {x : ℝ | x ≠ a}) :=
    (TauCeti.memLp_ne_iff a ⊤).mpr ⟨hmem_Iio, hmem_Ioi⟩
  have hu_mem_ne : MemLp (realLineEval u_a) ⊤ (volume.restrict {x : ℝ | x ≠ a}) :=
    (memLp_top_of_bound (continuous_realLineEval u_a).aestronglyMeasurable (realLineSupNorm u_a)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_realLineEval_le_realLineSupNorm u_a x)).mono_measure
      Measure.restrict_le_self
  have hd1 : HasWeakLineDerivOn volume ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩
      (realLineEval u_a) (h1DerivL u_a : ℝ → ℝ) 1 :=
    ((hasWeakLineDerivOn_h1ValueL u_a).mono (Ω' := ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩)
      le_top).congr_ae (ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval u_a))
  obtain ⟨w, hw1, _, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn_opens
    ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ hu_mem_ne hmem_ne
    ((memLp_top_mul_realLineEval V₀ u_a).mono_measure Measure.restrict_le_self)
    hd1 (hasWeakLineDerivOn_h1DerivL_ne hV₀ hu_mem hu_min)
  exact ⟨w, hw1, hw2⟩

private lemma sq_sub_sq_eq_two_mul_integral_of_primitive {g f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ᵐ t ∂volume, |f t| ≤ C)
    (hg_cont : Continuous g) (hg_sub : ∀ x y : ℝ, g y - g x = ∫ s in x..y, f s)
    {x y : ℝ} (hxy : x ≤ y) :
    g y ^ 2 - g x ^ 2 = 2 * ∫ t in x..y, g t * f t := by
  let φ_raw : ℝ → ℝ := hf_meas.mk f
  have hφ_meas : Measurable φ_raw := hf_meas.stronglyMeasurable_mk.measurable
  let φ : ℝ → ℝ := fun t ↦ max (-C) (min C (φ_raw t))
  have hφ_m : Measurable φ := measurable_const.max (measurable_const.min hφ_meas)
  have hφ_bdd : ∀ t : ℝ, |φ t| ≤ C := fun t ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hf_ae : f =ᵐ[volume] φ := by
    filter_upwards [hf_meas.ae_eq_mk, hf_bdd] with t ht hbt
    have hbt' : |φ_raw t| ≤ C := by simpa only [ht] using hbt
    obtain ⟨hlo, hhi⟩ := abs_le.mp hbt'
    dsimp only [φ]
    rw [ht, min_eq_right hhi, max_eq_right hlo]
  have hg_sub' : ∀ u v : ℝ, g v - g u = ∫ s in u..v, φ s := fun u v ↦ by
    rw [hg_sub u v]
    exact intervalIntegral.integral_congr_ae (hf_ae.mono fun t ht _ ↦ ht)
  let μ : Measure ℝ := volume.restrict (Ioc x y)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := (isClosed_le continuous_fst continuous_snd).measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ φ p.1 * φ p.2)
  have hF_int : Integrable (Function.uncurry fun s t ↦ F (s, t)) (μ.prod μ) := by
    have hF_meas : AEStronglyMeasurable (Function.uncurry fun s t ↦ F (s, t)) (μ.prod μ) :=
      (((hφ_m.comp measurable_fst).mul (hφ_m.comp measurable_snd)).indicator
        hS).aestronglyMeasurable
    refine Integrable.of_bound hF_meas (C * C) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφ_bdd p.1) (hφ_bdd p.2) (abs_nonneg _) hC
    · rw [indicator_of_notMem hp, norm_zero]
      positivity
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : (∫ t, ∫ s, F (s, t) ∂μ ∂μ) = ∫ t in x..y, (g t - g x) * φ t := by
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun t ht ↦ ?_)
    have hset : (fun s ↦ F (s, t)) = (Iic t).indicator (fun s ↦ φ s * φ t) := by
      ext s
      by_cases hst : s ≤ t <;> simp [F, S, hst]
    rw [hset, integral_indicator measurableSet_Iic, integral_mul_const]
    have hinter : Iic t ∩ Ioc x y = Ioc x t := by
      ext z
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun hz ↦ ⟨hz.2.1, hz.1⟩, fun hz ↦ ⟨hz.2, ⟨hz.1, hz.2.trans ht.2⟩⟩⟩
    have hrest : μ.restrict (Iic t) = volume.restrict (Ioc x t) := by
      rw [Measure.restrict_restrict measurableSet_Iic, hinter]
    rw [hrest, ← intervalIntegral.integral_of_le ht.1.le, hg_sub' x t]
  have hrhs : (∫ s, ∫ t, F (s, t) ∂μ ∂μ) = ∫ s in x..y, φ s * (g y - g s) := by
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun s hs ↦ ?_)
    have hset : (fun t ↦ F (s, t)) = (Ici s).indicator (fun t ↦ φ s * φ t) := by
      ext t
      by_cases hst : s ≤ t <;> simp [F, S, hst]
    rw [hset, integral_indicator measurableSet_Ici, integral_const_mul]
    have hinter : Ici s ∩ Ioc x y = Icc s y := by
      ext z
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun hz ↦ ⟨hz.1, hz.2.2⟩, fun hz ↦ ⟨hz.1, ⟨hs.1.trans_le hz.1, hz.2⟩⟩⟩
    have hrest : μ.restrict (Ici s) = volume.restrict (Ioc s y) := by
      rw [Measure.restrict_restrict measurableSet_Ici, hinter]
      exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hrest, ← intervalIntegral.integral_of_le hs.2, hg_sub' s y]
  rw [hlhs, hrhs] at hswap
  have hint_gφ : IntervalIntegrable (fun t ↦ g t * φ t) volume x y := by
    have hmem : MemLp (fun t ↦ g t * φ t) ⊤ (volume.restrict (Ioc x y)) := by
      refine memLp_top_of_bound (hg_cont.aestronglyMeasurable.mul hφ_m.aestronglyMeasurable)
        ((|g x| + C * (y - x)) * C) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have hgt : |g t| ≤ |g x| + C * (y - x) := by
        have hsub : |g t - g x| ≤ C * (y - x) := by
          rw [hg_sub' x t, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
            (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd s)).trans ?_
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC
        calc |g t| = |(g t - g x) + g x| := by ring_nf
          _ ≤ |g t - g x| + |g x| := abs_add_le _ _
          _ ≤ |g x| + C * (y - x) := by linarith
      exact mul_le_mul hgt (hφ_bdd t) (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (mul_nonneg hC (sub_nonneg.mpr hxy)))
    have : IsFiniteMeasure (volume.restrict (uIoc x y)) := ⟨by simp⟩
    have hu : uIoc x y = Ioc x y := uIoc_of_le hxy
    rw [← hu] at hmem
    exact intervalIntegrable_iff.mpr (hmem.integrable le_top)
  have hint_φ : IntervalIntegrable φ volume x y :=
    intervalIntegrable_of_memLp_top (memLp_top_of_bound hφ_m.aestronglyMeasurable C
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd t)) x y
  have h1 : (∫ t in x..y, (g t - g x) * φ t) =
      (∫ t in x..y, g t * φ t) - g x * (g y - g x) := by
    have : (fun t ↦ (g t - g x) * φ t) = fun t ↦ g t * φ t - g x * φ t := by ext t; ring
    rw [this, intervalIntegral.integral_sub hint_gφ (hint_φ.const_mul (g x)),
      intervalIntegral.integral_const_mul, ← hg_sub' x y]
  have h2 : (∫ s in x..y, φ s * (g y - g s)) =
      (g y - g x) * g y - ∫ s in x..y, g s * φ s := by
    have : (fun s ↦ φ s * (g y - g s)) = fun s ↦ g y * φ s - g s * φ s := by ext s; ring
    rw [this, intervalIntegral.integral_sub (hint_φ.const_mul (g y)) hint_gφ,
      intervalIntegral.integral_const_mul, ← hg_sub' x y]
    ring
  have heq : (∫ t in x..y, g t * f t) = ∫ t in x..y, g t * φ t :=
    intervalIntegral.integral_congr_ae (hf_ae.mono fun t ht _ ↦ by rw [ht])
  rw [heq]
  linarith [show (g y - g x) * g y + g x * (g y - g x) = g y ^ 2 - g x ^ 2 by ring]

private lemma exp_and_deriv_bounds_of_gt {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    let v₀ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    let v₁ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    (∀ x : ℝ, a ≤ x →
      Real.exp (-Real.sqrt v₁ * |x - a|) ≤ realLineEval u_a x ∧
      realLineEval u_a x ≤ Real.exp (-Real.sqrt v₀ * |x - a|)) ∧
    (∀ x : ℝ, a < x →
      (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
        Real.sign (a - x) * deriv (realLineEval u_a) x ∧
      Real.sign (a - x) * deriv (realLineEval u_a) x ≤
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) := by
  dsimp only
  let v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  let v₁ : ℝ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hv₀_pos : 0 < v₀ := isBoundedPositive_iff.mp hV₀
  have hv₀_le_v₁ : v₀ ≤ v₁ := essInf_le_essSup_of_memLp_top V₀
  have hv₁_pos : 0 < v₁ := hv₀_pos.trans_le hv₀_le_v₁
  obtain ⟨g, hg_cont, hg_mono, _, _, hg_sub, hu_ftc, hu_deriv, hg_nonpos⟩ :=
    exists_rightDeriv_properties hV₀ hu_mem hu_min
  let u : ℝ → ℝ := realLineEval u_a
  have hu_nonneg : ∀ x : ℝ, 0 ≤ u x := nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min
  have hg_tend : Tendsto g atTop (nhds 0) := by
    have hbdd : BddAbove (range g) := by
      refine ⟨max (g (a + 1)) 0, ?_⟩
      rintro _ ⟨t, rfl⟩
      rcases le_total t (a + 1) with ht1 | h1t
      · exact (hg_mono ht1).trans (le_max_left _ _)
      · have ha_lt : a < t := by linarith
        exact (hg_nonpos t ha_lt).trans (le_max_right _ _)
    let L : ℝ := ⨆ t, g t
    have hL_tend : Tendsto g atTop (nhds L) := tendsto_atTop_ciSup hg_mono hbdd
    have hL_nonpos : L ≤ 0 :=
      le_of_tendsto hL_tend ((eventually_gt_atTop a).mono fun t ht ↦ hg_nonpos t ht)
    have hL_nonneg : 0 ≤ L := by
      by_contra hnot
      have hL_neg : L < 0 := not_le.mp hnot
      let y : ℝ := a + 1 + (u (a + 1) + 1) / (-L)
      have hy_ge : a + 1 ≤ y := by
        have : 0 ≤ (u (a + 1) + 1) / (-L) :=
          div_nonneg (by linarith [hu_nonneg (a + 1)]) (neg_pos.mpr hL_neg).le
        dsimp only [y]; linarith
      have hint_le : ∫ s in (a + 1)..y, g s ≤ L * (y - (a + 1)) := by
        have hconst : (∫ _ in (a + 1)..y, L) = L * (y - (a + 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hy_ge (hg_cont.intervalIntegrable (a + 1) y)
          intervalIntegrable_const fun s _ ↦ le_ciSup hbdd s
      have hftc := hu_ftc (a + 1) y (by linarith) hy_ge
      have hmul_L : L * (y - (a + 1)) = -(u (a + 1) + 1) := by
        have hsub : y - (a + 1) = (u (a + 1) + 1) / (-L) := by dsimp only [y]; ring
        rw [hsub, div_neg, mul_neg, mul_div_cancel₀ _ hL_neg.ne]
      linarith [hu_nonneg y]
    have hL0 : L = 0 := le_antisymm hL_nonpos hL_nonneg
    rwa [hL0] at hL_tend
  have hham : ∀ x : ℝ, a < x → v₀ * u x ^ 2 ≤ g x ^ 2 ∧ g x ^ 2 ≤ v₁ * u x ^ 2 := by
    intro x hx
    have hstep : ∀ y : ℝ, x ≤ y →
        v₁ * (u y ^ 2 - u x ^ 2) ≤ g y ^ 2 - g x ^ 2 ∧
        g y ^ 2 - g x ^ 2 ≤ v₀ * (u y ^ 2 - u x ^ 2) := by
      intro y hxy
      have hu2 : u y ^ 2 - u x ^ 2 = 2 * ∫ t in x..y, u t * g t := by
        have hd : ∀ t ∈ uIcc x y, HasDerivAt (fun s ↦ u s ^ 2) (2 * (u t * g t)) t := by
          intro t ht
          rw [uIcc_of_le hxy] at ht
          simpa [pow_one, mul_assoc] using (hu_deriv t (hx.trans_le ht.1)).fun_pow 2
        have hint : IntervalIntegrable (fun t ↦ 2 * (u t * g t)) volume x y :=
          ((continuous_const.mul ((continuous_realLineEval u_a).mul hg_cont))).intervalIntegrable
            x y
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
          intervalIntegral.integral_const_mul]
      have hg2 : g y ^ 2 - g x ^ 2 = 2 * ∫ t in x..y, g t * ((V₀ : ℝ → ℝ) t * u t) := by
        have hae_bd : ∀ᵐ t ∂volume, |(V₀ : ℝ → ℝ) t * u t| ≤ ‖V₀‖ * realLineSupNorm u_a := by
          filter_upwards [Lp.ae_norm_le_norm_top V₀] with t ht
          rw [abs_mul]
          exact mul_le_mul (by rwa [← Real.norm_eq_abs]) (abs_realLineEval_le_realLineSupNorm u_a t)
            (abs_nonneg _) (norm_nonneg _)
        exact sq_sub_sq_eq_two_mul_integral_of_primitive
          (mul_nonneg (norm_nonneg _) (realLineSupNorm_nonneg _))
          (memLp_top_mul_realLineEval V₀ u_a).aestronglyMeasurable hae_bd hg_cont hg_sub hxy
      have hint_ug : IntervalIntegrable (fun t ↦ u t * g t) volume x y :=
        ((continuous_realLineEval u_a).mul hg_cont).intervalIntegrable x y
      have hint_gVu : IntervalIntegrable (fun t ↦ g t * ((V₀ : ℝ → ℝ) t * u t)) volume x y := by
        have hmem : MemLp (fun t ↦ g t * ((V₀ : ℝ → ℝ) t * u t)) ⊤ (volume.restrict (Ioc x y)) := by
          have hg_bd : ∃ M, ∀ t ∈ Icc x y, |g t| ≤ M := by
            obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg_cont.norm.continuousOn
            refine ⟨max M 0, fun t ht ↦ ?_⟩
            exact (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
          obtain ⟨Mg, hMg⟩ := hg_bd
          have hMg_nn : 0 ≤ Mg := (abs_nonneg (g x)).trans (hMg x (left_mem_Icc.mpr hxy))
          refine memLp_top_of_bound
            (hg_cont.aestronglyMeasurable.restrict.mul
              (memLp_top_mul_realLineEval V₀ u_a).aestronglyMeasurable.restrict)
            (Mg * (‖V₀‖ * realLineSupNorm u_a)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (Lp.ae_norm_le_norm_top V₀)] with t ht hVt
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (hMg t (Ioc_subset_Icc_self ht))
            (mul_le_mul (by rwa [← Real.norm_eq_abs]) (abs_realLineEval_le_realLineSupNorm u_a t)
              (abs_nonneg _) (norm_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMg_nn
        have : IsFiniteMeasure (volume.restrict (uIoc x y)) := ⟨by simp⟩
        have hu : uIoc x y = Ioc x y := uIoc_of_le hxy
        rw [← hu] at hmem
        exact intervalIntegrable_iff.mpr (hmem.integrable le_top)
      have h_int_lo : v₁ * ∫ t in Ioc x y, u t * g t ≤
          ∫ t in Ioc x y, g t * ((V₀ : ℝ → ℝ) t * u t) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict (hint_ug.const_mul v₁).1 hint_gVu.1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_le_essSup_of_memLp_top V₀)] with t ht hVt
        have hug_nonpos : u t * g t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hu_nonneg t) (hg_nonpos t (hx.trans ht.1))
        have hmul : v₁ * (u t * g t) ≤ (V₀ : ℝ → ℝ) t * (u t * g t) :=
          mul_le_mul_of_nonpos_right hVt hug_nonpos
        linarith [show g t * ((V₀ : ℝ → ℝ) t * u t) = (V₀ : ℝ → ℝ) t * (u t * g t) by ring]
      have h_int_hi : ∫ t in Ioc x y, g t * ((V₀ : ℝ → ℝ) t * u t) ≤
          v₀ * ∫ t in Ioc x y, u t * g t := by
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict hint_gVu.1 (hint_ug.const_mul v₀).1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_essInf_le_of_memLp_top V₀)] with t ht hVt
        have hug_nonpos : u t * g t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hu_nonneg t) (hg_nonpos t (hx.trans ht.1))
        have hmul : (V₀ : ℝ → ℝ) t * (u t * g t) ≤ v₀ * (u t * g t) :=
          mul_le_mul_of_nonpos_right hVt hug_nonpos
        linarith [show g t * ((V₀ : ℝ → ℝ) t * u t) = (V₀ : ℝ → ℝ) t * (u t * g t) by ring]
      rw [hu2, hg2, intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
      exact ⟨by linarith, by linarith⟩
    have hu_sq_tend : Tendsto (fun y ↦ u y ^ 2 - u x ^ 2) atTop (nhds (-u x ^ 2)) := by
      have h0 : Tendsto (fun y ↦ u y ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_realLineEval_atTop u_a).pow 2
      simpa using h0.sub tendsto_const_nhds
    have hg_sq_tend : Tendsto (fun y ↦ g y ^ 2 - g x ^ 2) atTop (nhds (-g x ^ 2)) := by
      have h0 : Tendsto (fun y ↦ g y ^ 2) atTop (nhds 0) := by simpa using hg_tend.pow 2
      simpa using h0.sub tendsto_const_nhds
    have hle1 : -v₁ * u x ^ 2 ≤ -g x ^ 2 := by
      have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hu_sq_tend) hg_sq_tend
        ((eventually_ge_atTop x).mono fun y hy ↦ (hstep y hy).1)
      linarith
    have hle0 : -g x ^ 2 ≤ -v₀ * u x ^ 2 := by
      have hlim := le_of_tendsto_of_tendsto hg_sq_tend (tendsto_const_nhds.mul hu_sq_tend)
        ((eventually_ge_atTop x).mono fun y hy ↦ (hstep y hy).2)
      linarith
    exact ⟨by linarith, by linarith⟩
  have hg_bounds : ∀ x : ℝ, a < x →
      -Real.sqrt v₁ * u x ≤ g x ∧ g x ≤ -Real.sqrt v₀ * u x := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hham x hx
    have hgx_nonpos : g x ≤ 0 := hg_nonpos x hx
    have hux_nonneg : 0 ≤ u x := hu_nonneg x
    refine ⟨?_, ?_⟩
    · have hsq : (-g x) ^ 2 ≤ (Real.sqrt v₁ * u x) ^ 2 := by
        rw [neg_sq, mul_pow, Real.sq_sqrt hv₁_pos.le]
        exact hhi
      have hle := (sq_le_sq₀ (by linarith) (by positivity)).mp hsq
      linarith
    · have hsq : (Real.sqrt v₀ * u x) ^ 2 ≤ (-g x) ^ 2 := by
        rw [neg_sq, mul_pow, Real.sq_sqrt hv₀_pos.le]
        exact hlo
      have hle := (sq_le_sq₀ (by positivity) (by linarith)).mp hsq
      linarith
  have ha_one : u a = 1 := (mem_constraintSet_iff.mp hu_mem).1
  have hexp_bounds : ∀ x : ℝ, a ≤ x →
      Real.exp (-Real.sqrt v₁ * |x - a|) ≤ u x ∧ u x ≤ Real.exp (-Real.sqrt v₀ * |x - a|) := by
    intro x hax
    rw [abs_of_nonneg (sub_nonneg.mpr hax)]
    refine ⟨?_, ?_⟩
    · let h₁ : ℝ → ℝ := fun t ↦ u t * Real.exp (Real.sqrt v₁ * (t - a))
      have hh₁_cont : Continuous h₁ :=
        (continuous_realLineEval u_a).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      have hh₁_mono : MonotoneOn h₁ (Ici a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici a) hh₁_cont.continuousOn ?_ ?_
        · intro t ht
          rw [interior_Ici] at ht
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (Real.sqrt v₁ * (s - a)))
              (Real.exp (Real.sqrt v₁ * (t - a)) * Real.sqrt v₁) t := by
            have hlin : HasDerivAt (fun s ↦ Real.sqrt v₁ * (s - a)) (Real.sqrt v₁ * 1) t :=
              ((hasDerivAt_id t).sub_const a).const_mul (Real.sqrt v₁)
            simpa using hlin.exp
          exact ((hu_deriv t ht).mul hd_exp).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (Real.sqrt v₁ * (s - a)))
              (Real.exp (Real.sqrt v₁ * (t - a)) * Real.sqrt v₁) t := by
            have hlin : HasDerivAt (fun s ↦ Real.sqrt v₁ * (s - a)) (Real.sqrt v₁ * 1) t :=
              ((hasDerivAt_id t).sub_const a).const_mul (Real.sqrt v₁)
            simpa using hlin.exp
          have hd_h₁ : HasDerivAt h₁
              ((g t + Real.sqrt v₁ * u t) * Real.exp (Real.sqrt v₁ * (t - a))) t := by
            convert (hu_deriv t ht).mul hd_exp using 1
            ring
          rw [hd_h₁.deriv]
          exact mul_nonneg (by linarith [(hg_bounds t ht).1]) (Real.exp_nonneg _)
      have hle_a : h₁ a ≤ h₁ x := hh₁_mono self_mem_Ici hax hax
      dsimp only [h₁] at hle_a
      rw [ha_one, sub_self, mul_zero, Real.exp_zero, one_mul] at hle_a
      calc Real.exp (-Real.sqrt v₁ * (x - a))
          = 1 * Real.exp (-(Real.sqrt v₁ * (x - a))) := by ring_nf
        _ ≤ (u x * Real.exp (Real.sqrt v₁ * (x - a))) * Real.exp (-(Real.sqrt v₁ * (x - a))) :=
            mul_le_mul_of_nonneg_right hle_a (Real.exp_nonneg _)
        _ = u x := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · let h₀ : ℝ → ℝ := fun t ↦ u t * Real.exp (Real.sqrt v₀ * (t - a))
      have hh₀_cont : Continuous h₀ :=
        (continuous_realLineEval u_a).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      have hh₀_anti : AntitoneOn h₀ (Ici a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici a) hh₀_cont.continuousOn ?_ ?_
        · intro t ht
          rw [interior_Ici] at ht
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (Real.sqrt v₀ * (s - a)))
              (Real.exp (Real.sqrt v₀ * (t - a)) * Real.sqrt v₀) t := by
            have hlin : HasDerivAt (fun s ↦ Real.sqrt v₀ * (s - a)) (Real.sqrt v₀ * 1) t :=
              ((hasDerivAt_id t).sub_const a).const_mul (Real.sqrt v₀)
            simpa using hlin.exp
          exact ((hu_deriv t ht).mul hd_exp).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (Real.sqrt v₀ * (s - a)))
              (Real.exp (Real.sqrt v₀ * (t - a)) * Real.sqrt v₀) t := by
            have hlin : HasDerivAt (fun s ↦ Real.sqrt v₀ * (s - a)) (Real.sqrt v₀ * 1) t :=
              ((hasDerivAt_id t).sub_const a).const_mul (Real.sqrt v₀)
            simpa using hlin.exp
          have hd_h₀ : HasDerivAt h₀
              ((g t + Real.sqrt v₀ * u t) * Real.exp (Real.sqrt v₀ * (t - a))) t := by
            convert (hu_deriv t ht).mul hd_exp using 1
            ring
          rw [hd_h₀.deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hg_bounds t ht).2])
            (Real.exp_nonneg _)
      have hle_a : h₀ x ≤ h₀ a := hh₀_anti self_mem_Ici hax hax
      dsimp only [h₀] at hle_a
      rw [ha_one, sub_self, mul_zero, Real.exp_zero, one_mul] at hle_a
      calc u x
          = (u x * Real.exp (Real.sqrt v₀ * (x - a))) *
              Real.exp (-(Real.sqrt v₀ * (x - a))) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ 1 * Real.exp (-(Real.sqrt v₀ * (x - a))) :=
            mul_le_mul_of_nonneg_right hle_a (Real.exp_nonneg _)
        _ = Real.exp (-Real.sqrt v₀ * (x - a)) := by ring_nf
  refine ⟨hexp_bounds, fun x hx ↦ ?_⟩
  have hsign : Real.sign (a - x) = -1 := Real.sign_of_neg (sub_neg.mpr hx)
  have hderiv : deriv u x = g x := (hu_deriv x hx).deriv
  rw [hsign, hderiv, neg_one_mul]
  obtain ⟨hu_lo, hu_hi⟩ := hexp_bounds x hx.le
  obtain ⟨hg_lo, hg_hi⟩ := hg_bounds x hx
  have hsqrt_le : Real.sqrt v₀ ≤ Real.sqrt v₁ := Real.sqrt_le_sqrt hv₀_le_v₁
  have hcoeff_lo : v₀ / Real.sqrt v₁ ≤ Real.sqrt v₀ := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hv₁_pos)]
    calc v₀ = Real.sqrt v₀ * Real.sqrt v₀ := (Real.mul_self_sqrt hv₀_pos.le).symm
      _ ≤ Real.sqrt v₀ * Real.sqrt v₁ :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
  have hcoeff_hi : Real.sqrt v₁ ≤ v₁ / Real.sqrt v₀ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hv₀_pos)]
    calc Real.sqrt v₁ * Real.sqrt v₀
        ≤ Real.sqrt v₁ * Real.sqrt v₁ :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = v₁ := Real.mul_self_sqrt hv₁_pos.le
  refine ⟨?_, ?_⟩
  · calc (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|)
        ≤ Real.sqrt v₀ * Real.exp (-Real.sqrt v₁ * |x - a|) :=
          mul_le_mul_of_nonneg_right hcoeff_lo (Real.exp_nonneg _)
      _ ≤ Real.sqrt v₀ * u x :=
          mul_le_mul_of_nonneg_left hu_lo (Real.sqrt_nonneg _)
      _ ≤ -g x := by linarith
  · calc -g x ≤ Real.sqrt v₁ * u x := by linarith
      _ ≤ Real.sqrt v₁ * Real.exp (-Real.sqrt v₀ * |x - a|) :=
          mul_le_mul_of_nonneg_left hu_hi (Real.sqrt_nonneg _)
      _ ≤ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) :=
          mul_le_mul_of_nonneg_right hcoeff_hi (Real.exp_nonneg _)

private lemma exp_and_deriv_bounds {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    let v₀ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    let v₁ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    (∀ x : ℝ,
      Real.exp (-Real.sqrt v₁ * |x - a|) ≤ realLineEval u_a x ∧
      realLineEval u_a x ≤ Real.exp (-Real.sqrt v₀ * |x - a|)) ∧
    (∀ x : ℝ, x ≠ a →
      (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
        Real.sign (a - x) * deriv (realLineEval u_a) x ∧
      Real.sign (a - x) * deriv (realLineEval u_a) x ≤
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) := by
  dsimp only
  obtain ⟨hpos_exp, hpos_deriv⟩ := exp_and_deriv_bounds_of_gt hV₀ hu_mem hu_min
  obtain ⟨hrefl_mem, hrefl_min⟩ := reflH1_isMinOn hu_mem hu_min
  obtain ⟨hrefl_exp, hrefl_deriv⟩ :=
    exp_and_deriv_bounds_of_gt (isBoundedPositive_reflLpTop hV₀) hrefl_mem hrefl_min
  rw [essInf_reflLpTop, essSup_reflLpTop] at hrefl_exp hrefl_deriv
  refine ⟨fun x ↦ ?_, fun x hxa ↦ ?_⟩
  · rcases le_total a x with hax | hxa
    · exact hpos_exp x hax
    · have h := hrefl_exp (-x) (by linarith)
      rw [realLineEval_reflH1, show -x - -a = -(x - a) by ring, _root_.abs_neg] at h
      simpa only [neg_neg] using h
  · rcases lt_or_gt_of_ne hxa with hlt | hgt
    · have h := hrefl_deriv (-x) (by linarith)
      rw [show -x - -a = -(x - a) by ring, _root_.abs_neg] at h
      have hsign_eq : Real.sign (-a - -x) = -Real.sign (a - x) := by
        rw [show -a - -x = -(a - x) by ring, Real.sign_neg]
      have hderiv_eq : deriv (realLineEval (reflH1 u_a)) (-x) =
          -deriv (realLineEval u_a) x := by
        obtain ⟨_, _, _, _, _, _, _, hd_refl, _⟩ :=
          exists_rightDeriv_properties (isBoundedPositive_reflLpTop hV₀) hrefl_mem hrefl_min
        have hd0 := hd_refl (-x) (by linarith)
        have hd_comp : HasDerivAt (fun t ↦ realLineEval (reflH1 u_a) (-t))
            (deriv (realLineEval (reflH1 u_a)) (-x) * (-1)) x := by
          rw [hd0.deriv]
          exact hd0.comp x (hasDerivAt_neg x)
        have hfun : (fun t ↦ realLineEval (reflH1 u_a) (-t)) = realLineEval u_a := by
          ext t; simp [realLineEval_reflH1]
        rw [hfun] at hd_comp
        linarith [hd_comp.deriv]
      rw [hsign_eq, hderiv_eq] at h
      simpa only [neg_mul_neg] using h
    · exact hpos_deriv x hgt

/-- Existence, uniqueness, $W^{2,\infty}(\mathbb{R} \setminus \{a\})$ Euler–Lagrange regularity,
and two-sided exponential pointwise and derivative bounds for the first-step minimizer
$u_a \in K_a$ under a bounded positive potential $V_0 \in L^\infty(\mathbb{R})$
(Theorem `\ref{th1}`, `\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`). -/
theorem existsUnique_boundedPositive_firstStepMin
    {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} (hV₀ : IsBoundedPositive V₀) (a : ℝ) :
    let v₀ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    let v₁ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
    ∃! u_a : H1R,
      u_a ∈ constraintSet a ∧
      firstStepMin a (ofLp ⊤ V₀) = (energy u_a (ofLp ⊤ V₀) : EReal) ∧
      (∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) ∧
      (∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ ⊤ 2,
        TauCeti.Wkp.value 2 w =ᵐ[volume.restrict {x : ℝ | x ≠ a}]
          TauCeti.W1p.realLineEval u_a ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict {x : ℝ | x ≠ a}]
          fun x ↦ (V₀ : ℝ → ℝ) x * TauCeti.W1p.realLineEval u_a x) ∧
      (∀ x : ℝ,
        Real.exp (-Real.sqrt v₁ * |x - a|) ≤ TauCeti.W1p.realLineEval u_a x ∧
        TauCeti.W1p.realLineEval u_a x ≤ Real.exp (-Real.sqrt v₀ * |x - a|)) ∧
      (∀ x : ℝ, x ≠ a →
        (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤
          Real.sign (a - x) * deriv (TauCeti.W1p.realLineEval u_a) x ∧
        Real.sign (a - x) * deriv (TauCeti.W1p.realLineEval u_a) x ≤
          (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) := by
  dsimp only
  rcases existsUnique_firstStepMin_minimizer hV₀ a with ⟨u_a, hu_pair, huniq⟩
  have hu_mem : u_a ∈ constraintSet a := hu_pair.1
  have hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀) :=
    hu_pair.2
  have hF_eq : firstStepMin a (ofLp ⊤ V₀) = (energy u_a (ofLp ⊤ V₀) : EReal) :=
    le_antisymm (firstStepMin_le_energy hu_mem (ofLp ⊤ V₀))
      (le_firstStepMin_iff.mpr fun u hu ↦ EReal.coe_le_coe_iff.mpr (hu_min u hu))
  have hbounds_pair := exp_and_deriv_bounds hV₀ hu_mem hu_min
  refine ⟨u_a, ?_, ?_⟩
  · exact ⟨hu_mem, hF_eq, hu_min, exists_wkp_two_ne_of_isMinOn hV₀ hu_mem hu_min,
      hbounds_pair.1, hbounds_pair.2⟩
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.2.1⟩

/-! ### Bounded measurable nondecreasing potentials (Theorem `\ref{nondecreasingV}`) -/

private lemma two_sqrt_essInf_mul_sup_sq_le_energy
    {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} (hV₀ : IsBoundedPositive V₀) (u : H1R) :
    2 * Real.sqrt (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)) * (realLineSupNorm u) ^ 2 ≤
      energy u (ofLp ⊤ V₀) := by
  by_cases hu : u = 0
  · subst hu; simp
  obtain ⟨x₀, hx₀⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
  have hsup_sq : (realLineSupNorm u) ^ 2 = (realLineEval u x₀) ^ 2 := by rw [← hx₀, sq_abs]
  let v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hv₀ : 0 < v₀ := isBoundedPositive_iff.mp hV₀
  let c : ℝ := Real.sqrt v₀
  have hIic_eq : 2 * ∫ t in Iic x₀, realLineEval u t * (h1DerivL u : ℝ → ℝ) t =
      (realLineEval u x₀) ^ 2 := by
    have h1 := TauCeti.W1p.integral_Iic_realLineEval_mul_h1DerivL u u x₀
    have hcomm : (∫ t in Iic x₀, (h1DerivL u : ℝ → ℝ) t * realLineEval u t) =
        ∫ t in Iic x₀, realLineEval u t * (h1DerivL u : ℝ → ℝ) t :=
      setIntegral_congr_ae measurableSet_Iic (Eventually.of_forall fun _ _ ↦ mul_comm _ _)
    rw [hcomm] at h1
    linarith [show realLineEval u x₀ * realLineEval u x₀ = (realLineEval u x₀) ^ 2 by ring]
  have hIoi_eq : 2 * ∫ t in (Iic x₀)ᶜ, realLineEval u t * (h1DerivL u : ℝ → ℝ) t =
      -(realLineEval u x₀) ^ 2 := by
    have h1 := TauCeti.W1p.integral_Ici_realLineEval_mul_h1DerivL u u x₀
    have hcomm : (∫ t in Ici x₀, (h1DerivL u : ℝ → ℝ) t * realLineEval u t) =
        ∫ t in Ici x₀, realLineEval u t * (h1DerivL u : ℝ → ℝ) t :=
      setIntegral_congr_ae measurableSet_Ici (Eventually.of_forall fun _ _ ↦ mul_comm _ _)
    rw [hcomm, integral_Ici_eq_integral_Ioi, ← compl_Iic] at h1
    linarith [show realLineEval u x₀ * realLineEval u x₀ = (realLineEval u x₀) ^ 2 by ring]
  have hval_int : Integrable (fun t ↦ (realLineEval u t) ^ 2) volume :=
    (integrable_realLineEval_mul u u).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hder_int : Integrable (fun t ↦ ((h1DerivL u : ℝ → ℝ) t) ^ 2) volume :=
    ((Lp.memLp (h1DerivL u)).integrable_mul (Lp.memLp (h1DerivL u))).congr
      (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hP_int : Integrable (fun t ↦ c ^ 2 * (realLineEval u t) ^ 2 +
      ((h1DerivL u : ℝ → ℝ) t) ^ 2) volume :=
    (hval_int.const_mul (c ^ 2)).add hder_int
  have hQ_int : Integrable (fun t ↦ 2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t)) volume :=
    (((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).integrable_mul
      (Lp.memLp (h1DerivL u))).const_mul (2 * c)
  have hle_Iic : ∫ t in Iic x₀, 2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t) ≤
      ∫ t in Iic x₀, (c ^ 2 * (realLineEval u t) ^ 2 + ((h1DerivL u : ℝ → ℝ) t) ^ 2) :=
    setIntegral_mono_on hQ_int.integrableOn hP_int.integrableOn measurableSet_Iic fun t _ ↦ by
      nlinarith [sq_nonneg (c * realLineEval u t - (h1DerivL u : ℝ → ℝ) t)]
  have hle_Ioi : ∫ t in (Iic x₀)ᶜ, -(2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t)) ≤
      ∫ t in (Iic x₀)ᶜ, (c ^ 2 * (realLineEval u t) ^ 2 + ((h1DerivL u : ℝ → ℝ) t) ^ 2) :=
    setIntegral_mono_on hQ_int.neg.integrableOn hP_int.integrableOn measurableSet_Iic.compl
      fun t _ ↦ by
        nlinarith [sq_nonneg (c * realLineEval u t + (h1DerivL u : ℝ → ℝ) t)]
  have hquad_le : 2 * c * (realLineSupNorm u) ^ 2 ≤
      ‖h1DerivL u‖ ^ 2 + v₀ * ∫ t, (realLineEval u t) ^ 2 := by
    rw [hsup_sq]
    have hsplit : 2 * c * (realLineEval u x₀) ^ 2 =
        (∫ t in Iic x₀, 2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t)) +
        (∫ t in (Iic x₀)ᶜ, -(2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t))) := by
      calc 2 * c * (realLineEval u x₀) ^ 2
          = c * (2 * ∫ t in Iic x₀, realLineEval u t * (h1DerivL u : ℝ → ℝ) t) +
              c * (-(2 * ∫ t in (Iic x₀)ᶜ, realLineEval u t * (h1DerivL u : ℝ → ℝ) t)) := by
            rw [hIic_eq, hIoi_eq]; ring
        _ = (∫ t in Iic x₀, 2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t)) +
              (∫ t in (Iic x₀)ᶜ, -(2 * c * (realLineEval u t * (h1DerivL u : ℝ → ℝ) t))) := by
            rw [integral_const_mul, integral_neg, integral_const_mul]; ring
    have hsum : (∫ t in Iic x₀, (c ^ 2 * (realLineEval u t) ^ 2 + ((h1DerivL u : ℝ → ℝ) t) ^ 2)) +
        (∫ t in (Iic x₀)ᶜ, (c ^ 2 * (realLineEval u t) ^ 2 + ((h1DerivL u : ℝ → ℝ) t) ^ 2)) =
        ‖h1DerivL u‖ ^ 2 + v₀ * ∫ t, (realLineEval u t) ^ 2 := by
      rw [integral_add_compl measurableSet_Iic hP_int,
        integral_add (hval_int.const_mul (c ^ 2)) hder_int, integral_const_mul,
        Real.sq_sqrt hv₀.le, ← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
      have hder_norm : ∫ t, ((h1DerivL u : ℝ → ℝ) t) ^ 2 = ∫ t, ‖(h1DerivL u : ℝ → ℝ) t‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, sq_abs]
      rw [hder_norm]
      ring
    linarith
  have hv₀_int : v₀ * ∫ t, (realLineEval u t) ^ 2 ≤
      ∫ t, (V₀ : ℝ → ℝ) t * realLineEval u t * realLineEval u t := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hval_int.const_mul v₀) (integrable_lp_mul_realLineEval V₀ u u) ?_
    filter_upwards [ae_essInf_le_of_memLp_top V₀] with t ht
    calc v₀ * (realLineEval u t) ^ 2 ≤ (V₀ : ℝ → ℝ) t * (realLineEval u t) ^ 2 :=
          mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      _ = (V₀ : ℝ → ℝ) t * realLineEval u t * realLineEval u t := by ring
  rw [energy_def, ofLp_apply]
  linarith

private lemma monotone_ae_eq_properties {V : ℝ → ℝ} (hV_mono : Monotone V)
    {V_lp : Lp ℝ ⊤ (volume : Measure ℝ)} (hV_ae : (V_lp : ℝ → ℝ) =ᵐ[volume] V) :
    let v₀ := essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)
    let v₁ := essSup (V_lp : ℝ → ℝ) (volume : Measure ℝ)
    (∀ x : ℝ, v₀ ≤ V x ∧ V x ≤ v₁) ∧
    Tendsto V atBot (nhds v₀) ∧
    Tendsto V atTop (nhds v₁) ∧
    (v₀ < v₁ → ∀ h : ℝ, 0 < h → ¬((fun x ↦ V (x - h)) =ᵐ[volume] V)) := by
  dsimp only
  let v₀ : ℝ := essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)
  let v₁ : ℝ := essSup (V_lp : ℝ → ℝ) (volume : Measure ℝ)
  have hae_lo : ∀ᵐ t ∂volume, v₀ ≤ V t := by
    filter_upwards [ae_essInf_le_of_memLp_top V_lp, hV_ae] with t ht1 ht2
    rwa [← ht2]
  have hae_hi : ∀ᵐ t ∂volume, V t ≤ v₁ := by
    filter_upwards [ae_le_essSup_of_memLp_top V_lp, hV_ae] with t ht1 ht2
    rwa [← ht2]
  have hbounds : ∀ x : ℝ, v₀ ≤ V x ∧ V x ≤ v₁ := by
    intro x
    refine ⟨?_, ?_⟩
    · have hne_bot : (ae (volume.restrict (Ioo (x - 1) x))).NeBot := by
        rw [neBot_iff, Ne, ae_eq_bot]
        intro h0
        have hvol := congr_arg (fun μ : Measure ℝ ↦ μ (Ioo (x - 1) x)) h0
        rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo] at hvol
        simp at hvol
      obtain ⟨t, ht1, ht2⟩ :=
        ((ae_restrict_of_ae (μ := volume) (s := Ioo (x - 1) x) hae_lo).and
          (ae_restrict_mem measurableSet_Ioo)).exists
      exact ht1.trans (hV_mono ht2.2.le)
    · have hne_bot : (ae (volume.restrict (Ioo x (x + 1)))).NeBot := by
        rw [neBot_iff, Ne, ae_eq_bot]
        intro h0
        have hvol := congr_arg (fun μ : Measure ℝ ↦ μ (Ioo x (x + 1))) h0
        rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo] at hvol
        simp at hvol
      obtain ⟨t, ht1, ht2⟩ :=
        ((ae_restrict_of_ae (μ := volume) (s := Ioo x (x + 1)) hae_hi).and
          (ae_restrict_mem measurableSet_Ioo)).exists
      exact (hV_mono ht2.1.le).trans ht1
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V_lp : ℝ → ℝ) x| ≤ ‖V_lp‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V_lp] with x hx
    rwa [← Real.norm_eq_abs]
  have hcobdd_lo : IsCoboundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V_lp : ℝ → ℝ) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨‖V_lp‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).2)⟩
  have hcobdd_hi : IsCoboundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) (V_lp : ℝ → ℝ) :=
    IsBoundedUnder.isCoboundedUnder_le
      ⟨-‖V_lp‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).1)⟩
  have htend_bot : Tendsto V atBot (nhds v₀) := by
    have hbdd : BddBelow (range V) := ⟨v₀, by rintro _ ⟨x, rfl⟩; exact (hbounds x).1⟩
    have hinf_eq : (⨅ x, V x) = v₀ := by
      refine le_antisymm ?_ (le_ciInf fun x ↦ (hbounds x).1)
      refine le_essInf_of_ae_le _ ?_ hcobdd_lo
      filter_upwards [hV_ae] with t ht
      rw [ht]
      exact ciInf_le hbdd t
    rw [← hinf_eq]
    exact tendsto_atBot_ciInf hV_mono hbdd
  have htend_top : Tendsto V atTop (nhds v₁) := by
    have hbdd : BddAbove (range V) := ⟨v₁, by rintro _ ⟨x, rfl⟩; exact (hbounds x).2⟩
    have hsup_eq : (⨆ x, V x) = v₁ := by
      refine le_antisymm (ciSup_le fun x ↦ (hbounds x).2) ?_
      refine essSup_le_of_ae_le _ ?_ hcobdd_hi
      filter_upwards [hV_ae] with t ht
      rw [ht]
      exact le_ciSup hbdd t
    rw [← hsup_eq]
    exact tendsto_atTop_ciSup hV_mono hbdd
  refine ⟨hbounds, htend_bot, htend_top, fun hlt h hh hae_shift ↦ ?_⟩
  have h_sub_n : ∀ n : ℕ, (fun x ↦ V (x - (n : ℝ) * h)) =ᵐ[volume] V := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hcomp :=
          (measurePreserving_sub_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae ih
        filter_upwards [hcomp, hae_shift] with x hx1 hx2
        rw [sub_sub, add_comm h ((n : ℝ) * h), ← sub_sub] at hx1
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub, hx1, hx2]
  have h_add_n : ∀ n : ℕ, (fun x ↦ V (x + (n : ℝ) * h)) =ᵐ[volume] V := by
    intro n
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ)
      ((n : ℝ) * h)).quasiMeasurePreserving.ae (h_sub_n n)
    filter_upwards [hcomp] with x hx
    simpa only [add_sub_cancel_right] using hx.symm
  obtain ⟨x₀, hx₀⟩ := (ae_all_iff.mpr fun n ↦ (h_sub_n n).and (h_add_n n)).exists
  have ht_sub : Tendsto (fun n : ℕ ↦ x₀ - (n : ℝ) * h) atTop atBot :=
    (tendsto_const_nhds (x := x₀)).add_atBot
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh))
  have ht_add : Tendsto (fun n : ℕ ↦ x₀ + (n : ℝ) * h) atTop atTop :=
    (tendsto_const_nhds (x := x₀)).add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  have hv0_eq : V x₀ = v₀ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hx₀ n).1.symm) (htend_bot.comp ht_sub)
  have hv1_eq : V x₀ = v₁ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hx₀ n).2.symm) (htend_top.comp ht_add)
  linarith

private lemma energy_realLineExp_of_ae_const {V_lp : Lp ℝ ⊤ (volume : Measure ℝ)}
    {c : ℝ} (hV_const : (V_lp : ℝ → ℝ) =ᵐ[volume] fun _ ↦ c) (hc : 0 < c) (a : ℝ) :
    energy (realLineExp a (Real.sqrt c) (Real.sqrt_pos.mpr hc)) (ofLp ⊤ V_lp) =
      2 * Real.sqrt c := by
  let α : ℝ := Real.sqrt c
  have hα : 0 < α := Real.sqrt_pos.mpr hc
  rw [energy_def, norm_h1DerivL_realLineExp_sq a α hα, ofLp_apply]
  have hint : (∫ x, (V_lp : ℝ → ℝ) x * realLineEval (realLineExp a α hα) x *
      realLineEval (realLineExp a α hα) x) = c * ‖h1ValueL (realLineExp a α hα)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL (realLineExp a α hα)), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hV_const, h1ValueL_ae_eq_realLineEval (realLineExp a α hα)] with x hVx hux
    rw [hVx, hux, Real.norm_eq_abs, sq_abs]
    ring
  rw [hint, norm_h1ValueL_realLineExp_sq a α hα]
  have hc_eq : c * α⁻¹ = α := by
    calc c * α⁻¹ = (α * α) * α⁻¹ := by rw [Real.mul_self_sqrt hc.le]
      _ = α := mul_inv_cancel_right₀ hα.ne' α
  rw [hc_eq]
  ring

private lemma energy_translate_lt_of_monotone_ae_eq {V : ℝ → ℝ} (hV_mono : Monotone V)
    {V_lp : Lp ℝ ⊤ (volume : Measure ℝ)} (hV_ae : (V_lp : ℝ → ℝ) =ᵐ[volume] V)
    {u_b : H1R} (hu_b_pos : ∀ x : ℝ, 0 < realLineEval u_b x) {h : ℝ} (hh : 0 < h)
    (hnot_shift : ¬((fun x ↦ V (x - h)) =ᵐ[volume] V)) :
    energy (realLineTranslate h u_b) (ofLp ⊤ V_lp) < energy u_b (ofLp ⊤ V_lp) := by
  let w : H1R := realLineTranslate h u_b
  have hderiv_eq : ‖h1DerivL w‖ ^ 2 = ‖h1DerivL u_b‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL w),
      ← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u_b)]
    have hae : (fun x ↦ ‖(h1DerivL w : ℝ → ℝ) x‖ ^ 2) =ᵐ[volume]
        fun x ↦ ‖(h1DerivL u_b : ℝ → ℝ) (x + h)‖ ^ 2 := by
      filter_upwards [h1DerivL_realLineTranslate_ae h u_b] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    exact integral_add_right_eq_self (fun x ↦ ‖(h1DerivL u_b : ℝ → ℝ) x‖ ^ 2) h
  have hpot_w : (ofLp ⊤ V_lp).val w w = ∫ y : ℝ, V (y - h) * (realLineEval u_b y) ^ 2 := by
    rw [ofLp_apply]
    have hae : (fun x ↦ (V_lp : ℝ → ℝ) x * realLineEval w x * realLineEval w x) =ᵐ[volume]
        fun x ↦ V x * (realLineEval u_b (x + h)) ^ 2 := by
      filter_upwards [hV_ae] with x hVx
      rw [hVx, realLineEval_realLineTranslate]
      ring
    rw [integral_congr_ae hae,
      ← integral_add_right_eq_self (fun x ↦ V x * (realLineEval u_b (x + h)) ^ 2) (-h)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [sub_eq_add_neg, add_assoc]
  have hpot_b : (ofLp ⊤ V_lp).val u_b u_b = ∫ y : ℝ, V y * (realLineEval u_b y) ^ 2 := by
    rw [ofLp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hV_ae] with y hVy
    rw [hVy]
    ring
  have h1_int : Integrable (fun y : ℝ ↦ V y * (realLineEval u_b y) ^ 2) volume := by
    refine (integrable_lp_mul_realLineEval V_lp u_b u_b).congr ?_
    filter_upwards [hV_ae] with y hVy
    rw [hVy]
    ring
  have h2_int : Integrable (fun y : ℝ ↦ V (y - h) * (realLineEval u_b y) ^ 2) volume := by
    have h2b : Integrable (fun x : ℝ ↦ V x * (realLineEval u_b (x + h)) ^ 2) volume := by
      refine (integrable_lp_mul_realLineEval V_lp w w).congr ?_
      filter_upwards [hV_ae] with x hVx
      rw [hVx, realLineEval_realLineTranslate]
      ring
    have h2c := ((measurePreserving_sub_right (volume : Measure ℝ) h).integrable_comp_emb
      (MeasurableEquiv.subRight h).measurableEmbedding).mpr h2b
    have h2d : ((fun x : ℝ ↦ V x * (realLineEval u_b (x + h)) ^ 2) ∘ fun x ↦ x - h) =
        fun y : ℝ ↦ V (y - h) * (realLineEval u_b y) ^ 2 := by
      ext y; simp [sub_add_cancel]
    rwa [h2d] at h2c
  have hdiff_int : Integrable (fun y : ℝ ↦ (V y - V (y - h)) * (realLineEval u_b y) ^ 2)
      volume := by
    have hsub : (fun y : ℝ ↦ (V y - V (y - h)) * (realLineEval u_b y) ^ 2) =
        fun y : ℝ ↦ V y * (realLineEval u_b y) ^ 2 - V (y - h) * (realLineEval u_b y) ^ 2 := by
      ext y; ring
    rw [hsub]
    exact h1_int.sub h2_int
  have hdiff_pos : 0 < ∫ y : ℝ, (V y - V (y - h)) * (realLineEval u_b y) ^ 2 := by
    have hnn : 0 ≤ᵐ[volume] fun y : ℝ ↦ (V y - V (y - h)) * (realLineEval u_b y) ^ 2 :=
      Eventually.of_forall fun y ↦
        mul_nonneg (sub_nonneg.mpr (hV_mono (by linarith))) (sq_nonneg _)
    have hne0 : ¬((fun y : ℝ ↦ (V y - V (y - h)) * (realLineEval u_b y) ^ 2) =ᵐ[volume] 0) := by
      intro hae0
      apply hnot_shift
      filter_upwards [hae0] with y hy
      rcases mul_eq_zero.mp hy with hV0 | hu0
      · linarith
      · exact absurd (sq_eq_zero_iff.mp hu0) (hu_b_pos y).ne'
    have hne_int := mt (integral_eq_zero_iff_of_nonneg_ae hnn hdiff_int).mp hne0
    exact lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm hne_int)
  have hpot_sub : (∫ y : ℝ, V y * (realLineEval u_b y) ^ 2) -
      (∫ y : ℝ, V (y - h) * (realLineEval u_b y) ^ 2) =
      ∫ y : ℝ, (V y - V (y - h)) * (realLineEval u_b y) ^ 2 := by
    rw [← integral_sub h1_int h2_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hw_en : energy w (ofLp ⊤ V_lp) = ‖h1DerivL w‖ ^ 2 + (ofLp ⊤ V_lp).val w w :=
    energy_def w (ofLp ⊤ V_lp)
  have hb_en : energy u_b (ofLp ⊤ V_lp) = ‖h1DerivL u_b‖ ^ 2 + (ofLp ⊤ V_lp).val u_b u_b :=
    energy_def u_b (ofLp ⊤ V_lp)
  change energy w (ofLp ⊤ V_lp) < energy u_b (ofLp ⊤ V_lp)
  linarith [hw_en, hb_en, hderiv_eq, hpot_w, hpot_b, hpot_sub, hdiff_pos]

private lemma firstStepMin_toReal_spec {V_lp : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV_bp : IsBoundedPositive V_lp) (a : ℝ) :
    ∃ u_a : H1R, u_a ∈ constraintSet a ∧
      firstStepMin a (ofLp ⊤ V_lp) = (energy u_a (ofLp ⊤ V_lp) : EReal) ∧
      (firstStepMin a (ofLp ⊤ V_lp)).toReal = energy u_a (ofLp ⊤ V_lp) ∧
      (∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V_lp) ≤ energy u (ofLp ⊤ V_lp)) ∧
      (∀ x : ℝ, 0 < realLineEval u_a x) := by
  have hex_min := existsUnique_boundedPositive_firstStepMin hV_bp a
  let u_a : H1R := hex_min.choose
  have hu_all := hex_min.choose_spec.1
  have hu_mem := hu_all.1
  have hF_eq := hu_all.2.1
  have hu_min := hu_all.2.2.1
  have hexp := hu_all.2.2.2.2.1
  refine ⟨u_a, hu_mem, hF_eq, ?_, hu_min, fun x ↦ ?_⟩
  · exact (congrArg EReal.toReal hF_eq).trans (EReal.toReal_coe _)
  · exact lt_of_lt_of_le (Real.exp_pos _) (hexp x).1

/-- Asymptotic behavior of $m(V)$ and $F(a; V)$ as $a \to -\infty$, strict monotonicity of
$a \mapsto F(a; V)$ and nonexistence of minimizers in $M(V)$ when $v_0 < v_1$, and full
characterization of $m(V)$ and $M(V)$ for constant potentials under a bounded nondecreasing
potential (Theorem `\ref{nondecreasingV}`). -/
theorem nondecreasing_potential_properties
    {V : ℝ → ℝ} (hV_mono : Monotone V)
    {V_lp : Lp ℝ ⊤ (volume : Measure ℝ)} (hV_ae : (V_lp : ℝ → ℝ) =ᵐ[volume] V)
    (hV_bp : IsBoundedPositive V_lp) :
    let v₀ := essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)
    let v₁ := essSup (V_lp : ℝ → ℝ) (volume : Measure ℝ)
    (mVal (ofLp ⊤ V_lp) = ((2 * Real.sqrt v₀ : ℝ) : EReal) ∧
      Filter.Tendsto (fun a : ℝ ↦ (firstStepMin a (ofLp ⊤ V_lp)).toReal)
        Filter.atBot (nhds (2 * Real.sqrt v₀))) ∧
    (v₀ < v₁ →
      StrictMono (fun a : ℝ ↦ (firstStepMin a (ofLp ⊤ V_lp)).toReal) ∧
      minimizersSet (ofLp ⊤ V_lp) = ∅) ∧
    (∀ c : ℝ, (∀ x : ℝ, V x = c) → ∀ hc : 0 < c,
      mVal (ofLp ⊤ V_lp) = ((2 * Real.sqrt c : ℝ) : EReal) ∧
      minimizersSet (ofLp ⊤ V_lp) =
        {u : H1R | ∃ (k a : ℝ), k ≠ 0 ∧
          u = k • TauCeti.W1p.realLineExp a (Real.sqrt c) (Real.sqrt_pos.mpr hc)}) := by
  dsimp only
  let v₀ : ℝ := essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)
  let v₁ : ℝ := essSup (V_lp : ℝ → ℝ) (volume : Measure ℝ)
  have hv₀_pos : 0 < v₀ := isBoundedPositive_iff.mp hV_bp
  let α : ℝ := Real.sqrt v₀
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hv₀_pos
  have hV_meas : Measurable V := hV_mono.measurable
  have hmono_props := monotone_ae_eq_properties hV_mono hV_ae
  have hbounds := hmono_props.1
  have htend_bot := hmono_props.2.1
  have hnot_shift := hmono_props.2.2.2
  let F : ℝ → ℝ := fun a ↦ (firstStepMin a (ofLp ⊤ V_lp)).toReal
  have hF_spec := firstStepMin_toReal_spec hV_bp
  have hF_ge : ∀ a : ℝ, 2 * α ≤ F a := by
    intro a
    obtain ⟨u_a, hu_mem, _, hFa, _, _⟩ := hF_spec a
    have hsup1 : realLineSupNorm u_a = 1 := (mem_constraintSet_iff.mp hu_mem).2
    have hlow := two_sqrt_essInf_mul_sup_sq_le_energy hV_bp u_a
    have hlow' : 2 * α ≤ energy u_a (ofLp ⊤ V_lp) := by
      calc 2 * α = 2 * Real.sqrt (essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)) *
            (realLineSupNorm u_a) ^ 2 := by rw [hsup1, one_pow, mul_one]
        _ ≤ energy u_a (ofLp ⊤ V_lp) := hlow
    linarith
  have hm_ge : ((2 * α : ℝ) : EReal) ≤ mVal (ofLp ⊤ V_lp) := by
    rw [le_mVal_iff]
    intro u hu
    rw [EReal.coe_le_coe_iff, rayleigh_def]
    have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
    rw [le_div_iff₀ (sq_pos_of_pos hsup_pos)]
    exact two_sqrt_essInf_mul_sup_sq_le_energy hV_bp u
  have htend_F : Tendsto F atBot (nhds (2 * α)) := by
    let G : ℝ → ℝ := fun a ↦ energy (realLineExp a α hα_pos) (ofLp ⊤ V_lp)
    have hF_le_G : ∀ a : ℝ, F a ≤ G a := by
      intro a
      obtain ⟨u_a, _, _, hFa, hu_min, _⟩ := hF_spec a
      dsimp only [F]
      rw [hFa]
      exact hu_min _ (realLineExp_mem_constraintSet a α hα_pos)
    let M : ℝ := max |v₀| |v₁|
    have hM : ∀ x : ℝ, |V x| ≤ M := fun x ↦ abs_le.mpr
      ⟨by linarith [(hbounds x).1, neg_abs_le v₀, le_max_left |v₀| |v₁|],
       by linarith [(hbounds x).2, le_abs_self v₁, le_max_right |v₀| |v₁|]⟩
    have hG_eq : ∀ a : ℝ, G a = α + ∫ y : ℝ, V (a + y) * Real.exp (-2 * α * |y|) := by
      intro a
      dsimp only [G]
      rw [energy_def, norm_h1DerivL_realLineExp_sq a α hα_pos, ofLp_apply]
      congr 1
      have hae : (fun x ↦ (V_lp : ℝ → ℝ) x * realLineEval (realLineExp a α hα_pos) x *
          realLineEval (realLineExp a α hα_pos) x) =ᵐ[volume]
          fun x ↦ V x * Real.exp (-2 * α * |x - a|) := by
        filter_upwards [hV_ae] with x hVx
        rw [hVx, realLineEval_realLineExp, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [integral_congr_ae hae,
        ← integral_add_left_eq_self (fun x ↦ V x * Real.exp (-2 * α * |x - a|)) a]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [add_sub_cancel_left]
    have hdom_int : Integrable (fun y : ℝ ↦ M * Real.exp (-2 * α * |y|)) volume := by
      have h0 : (fun y : ℝ ↦ Real.exp (-2 * α * |y|)) =
          fun y : ℝ ↦ realLineEval (realLineExp 0 α hα_pos) y *
            realLineEval (realLineExp 0 α hα_pos) y := by
        ext y
        rw [realLineEval_realLineExp, sub_zero, ← Real.exp_add]
        congr 1
        ring
      have hint0 : Integrable (fun y : ℝ ↦ Real.exp (-2 * α * |y|)) volume := by
        rw [h0]
        exact integrable_realLineEval_mul (realLineExp 0 α hα_pos) (realLineExp 0 α hα_pos)
      exact hint0.const_mul M
    have htend_int : Tendsto (fun a : ℝ ↦ ∫ y : ℝ, V (a + y) * Real.exp (-2 * α * |y|))
        atBot (nhds (∫ y : ℝ, v₀ * Real.exp (-2 * α * |y|))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun y : ℝ ↦ M * Real.exp (-2 * α * |y|)) ?_ ?_ hdom_int ?_
      · refine Eventually.of_forall fun a ↦ ?_
        exact ((hV_meas.comp (measurable_const.add measurable_id)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_norm))).aestronglyMeasurable
      · refine Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hM (a + y)) (Real.exp_nonneg _)
      · refine Eventually.of_forall fun y ↦ ?_
        have hadd : Tendsto (fun a : ℝ ↦ a + y) atBot atBot :=
          tendsto_id.atBot_add tendsto_const_nhds
        exact (htend_bot.comp hadd).mul_const _
    have hlim_val : (∫ y : ℝ, v₀ * Real.exp (-2 * α * |y|)) = α := by
      rw [integral_const_mul]
      have h0 : (∫ y : ℝ, Real.exp (-2 * α * |y|)) = ‖h1ValueL (realLineExp 0 α hα_pos)‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL (realLineExp 0 α hα_pos))]
        refine integral_congr_ae ?_
        filter_upwards [h1ValueL_ae_eq_realLineEval (realLineExp 0 α hα_pos)] with y hy
        rw [hy, realLineEval_realLineExp, sub_zero, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add]
        congr 1
        ring
      rw [h0, norm_h1ValueL_realLineExp_sq 0 α hα_pos]
      calc v₀ * α⁻¹ = (α * α) * α⁻¹ := by rw [Real.mul_self_sqrt hv₀_pos.le]
        _ = α := mul_inv_cancel_right₀ hα_pos.ne' α
    have htend_G : Tendsto G atBot (nhds (2 * α)) := by
      have hG_fun : G = fun a ↦ α + ∫ y : ℝ, V (a + y) * Real.exp (-2 * α * |y|) :=
        funext hG_eq
      rw [hG_fun]
      have hsum := tendsto_const_nhds (x := α).add htend_int
      rw [hlim_val, show α + α = 2 * α by ring] at hsum
      exact hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_G hF_ge hF_le_G
  have hm_eq : mVal (ofLp ⊤ V_lp) = ((2 * α : ℝ) : EReal) := by
    refine le_antisymm ?_ hm_ge
    have htend_ereal : Tendsto (fun a : ℝ ↦ (F a : EReal)) atBot
        (nhds ((2 * α : ℝ) : EReal)) :=
      ((EReal.continuous_coe_iff.mpr continuous_id).tendsto (2 * α)).comp htend_F
    refine ge_of_tendsto' htend_ereal fun a ↦ ?_
    obtain ⟨_, _, h1, h2, _, _⟩ := hF_spec a
    dsimp only [F]
    rw [h2, ← h1]
    exact mVal_le_firstStepMin a (ofLp ⊤ V_lp)
  refine ⟨⟨hm_eq, htend_F⟩, ?_, ?_⟩
  · intro hv_lt
    have hstrict : StrictMono F := by
      intro a b hab
      let h : ℝ := b - a
      have hh : 0 < h := sub_pos.mpr hab
      obtain ⟨u_a, _, _, hFa, hu_min_a, _⟩ := hF_spec a
      obtain ⟨u_b, hu_b_mem, _, hFb, _, hu_b_pos⟩ := hF_spec b
      let w : H1R := realLineTranslate h u_b
      have hw_mem : w ∈ constraintSet a := by
        rw [mem_constraintSet_iff] at hu_b_mem ⊢
        refine ⟨?_, ?_⟩
        · rw [realLineEval_realLineTranslate, show a + h = b by dsimp only [h]; ring, hu_b_mem.1]
        · rw [realLineSupNorm_realLineTranslate, hu_b_mem.2]
      have hw_lt : energy w (ofLp ⊤ V_lp) < energy u_b (ofLp ⊤ V_lp) :=
        energy_translate_lt_of_monotone_ae_eq hV_mono hV_ae hu_b_pos hh
          (hnot_shift hv_lt h hh)
      dsimp only [F]
      linarith [hFa, hFb, hu_min_a w hw_mem, hw_lt]
    refine ⟨hstrict, ?_⟩
    ext u
    simp only [mem_minimizersSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro hu hray
    have hray' : rayleigh u (ofLp ⊤ V_lp) = 2 * α := EReal.coe_eq_coe_iff.mp (hray.trans hm_eq)
    obtain ⟨a, ha⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
    have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
    have ha_ne : realLineEval u a ≠ 0 := by
      intro h0
      rw [h0, _root_.abs_zero] at ha
      linarith
    let w : H1R := (realLineEval u a)⁻¹ • u
    have hw_mem : w ∈ constraintSet a := by
      rw [mem_constraintSet_iff]
      refine ⟨?_, ?_⟩
      · simp only [w, realLineEval_smul, inv_mul_cancel₀ ha_ne]
      · simp only [w, realLineSupNorm_smul, abs_inv, ha, inv_mul_cancel₀ hsup_pos.ne']
    have hw_en : energy w (ofLp ⊤ V_lp) = 2 * α := by
      rw [← rayleigh_eq_energy_of_norm_eq_one (mem_constraintSet_iff.mp hw_mem).2,
        rayleigh_smul_left (inv_ne_zero ha_ne), hray']
    obtain ⟨u_a, _, _, hFa, hu_min_a, _⟩ := hF_spec a
    have hFa_le : F a ≤ 2 * α := by
      dsimp only [F]
      linarith [hFa, hw_en, hu_min_a w hw_mem]
    have hlt_F : F (a - 1) < F a := hstrict (by linarith)
    linarith [hF_ge (a - 1)]
  · intro c hV_const hc
    have hV_const_ae : (V_lp : ℝ → ℝ) =ᵐ[volume] fun _ ↦ c :=
      hV_ae.mono fun x hx ↦ hx.trans (hV_const x)
    have hv₀_c : v₀ = c := by
      refine le_antisymm ?_ ?_
      · obtain ⟨x, hx1, hx2⟩ := ((ae_essInf_le_of_memLp_top V_lp).and hV_const_ae).exists
        linarith
      · refine le_essInf_of_ae_le c (hV_const_ae.mono fun _ hx ↦ hx.ge) ?_
        exact IsBoundedUnder.isCoboundedUnder_ge
          ⟨c, eventually_map.mpr (hV_const_ae.mono fun _ hx ↦ hx.le)⟩
    have hm_c : mVal (ofLp ⊤ V_lp) = ((2 * Real.sqrt c : ℝ) : EReal) :=
      hm_eq.trans (congrArg (fun r : ℝ ↦ ((2 * Real.sqrt r : ℝ) : EReal)) hv₀_c)
    refine ⟨hm_c, ?_⟩
    ext u
    simp only [mem_minimizersSet_iff, Set.mem_ofPred_eq]
    let β : ℝ := Real.sqrt c
    have hβ : 0 < β := Real.sqrt_pos.mpr hc
    constructor
    · rintro ⟨hu, hray⟩
      have hray' : rayleigh u (ofLp ⊤ V_lp) = 2 * β := EReal.coe_eq_coe_iff.mp (hray.trans hm_c)
      obtain ⟨a, ha⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
      have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
      let k : ℝ := realLineEval u a
      have hk : k ≠ 0 := by
        intro h0
        dsimp only [k] at h0
        rw [h0, _root_.abs_zero] at ha
        linarith
      let w : H1R := k⁻¹ • u
      have hw_mem : w ∈ constraintSet a := by
        rw [mem_constraintSet_iff]
        refine ⟨?_, ?_⟩
        · simp only [w, k, realLineEval_smul, inv_mul_cancel₀ hk]
        · simp only [w, realLineSupNorm_smul, abs_inv]
          dsimp only [k]
          rw [ha, inv_mul_cancel₀ hsup_pos.ne']
      have hw_en : energy w (ofLp ⊤ V_lp) = 2 * β := by
        rw [← rayleigh_eq_energy_of_norm_eq_one (mem_constraintSet_iff.mp hw_mem).2,
          rayleigh_smul_left (inv_ne_zero hk), hray']
      have hmin_ex := existsUnique_firstStepMin_minimizer hV_bp a
      let u_a : H1R := hmin_ex.choose
      have huniq := hmin_ex.choose_spec.2
      have hφ_mem := realLineExp_mem_constraintSet a β hβ
      have hφ_en : energy (realLineExp a β hβ) (ofLp ⊤ V_lp) = 2 * β :=
        energy_realLineExp_of_ae_const hV_const_ae hc a
      have hmin_le : ∀ v ∈ constraintSet a, 2 * β ≤ energy v (ofLp ⊤ V_lp) := by
        intro v hv
        have hlow := two_sqrt_essInf_mul_sup_sq_le_energy hV_bp v
        have hsup1 : realLineSupNorm v = 1 := (mem_constraintSet_iff.mp hv).2
        calc 2 * β = 2 * Real.sqrt (essInf (V_lp : ℝ → ℝ) (volume : Measure ℝ)) *
              (realLineSupNorm v) ^ 2 := by
              rw [hsup1, one_pow, mul_one]; exact congrArg (2 * Real.sqrt ·) hv₀_c.symm
          _ ≤ energy v (ofLp ⊤ V_lp) := hlow
      have hw_eq : w = u_a :=
        huniq w ⟨hw_mem, fun v hv ↦ hw_en.le.trans (hmin_le v hv)⟩
      have hφ_eq : realLineExp a β hβ = u_a :=
        huniq (realLineExp a β hβ) ⟨hφ_mem, fun v hv ↦ hφ_en.le.trans (hmin_le v hv)⟩
      refine ⟨k, a, hk, ?_⟩
      calc u = k • w := by simp [w, smul_smul, mul_inv_cancel₀ hk]
        _ = k • u_a := by rw [hw_eq]
        _ = k • realLineExp a β hβ := by rw [hφ_eq]
    · rintro ⟨k, a, hk, rfl⟩
      refine ⟨smul_ne_zero hk (realLineExp_ne_zero a β hβ), ?_⟩
      have hray' : rayleigh (k • realLineExp a β hβ) (ofLp ⊤ V_lp) = 2 * Real.sqrt c := by
        rw [rayleigh_smul_left hk,
          rayleigh_eq_energy_of_norm_eq_one (realLineSupNorm_realLineExp a β hβ)]
        exact energy_realLineExp_of_ae_const hV_const_ae hc a
      exact (congrArg (fun r : ℝ ↦ (r : EReal)) hray').trans hm_c.symm

end Papers.arxiv_2405_00730
