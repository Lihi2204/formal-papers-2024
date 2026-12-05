module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.DiscretizationMap

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_23285.JacobianDensityRatio
import Papers.arxiv_2410_23285.ProbabilityFlowODE
import Papers.arxiv_2410_23285.ScoreFlowCalc
import Papers.arxiv_2410_23285.ScoreFlowU1Bounds
import Papers.arxiv_2410_23285.ScoreFlowU2Bounds

/-!
# Outlier Distance Bound (`lem:outlier` Part 1)

Formalizes the first half of Lemma `lem:outlier` in `arXiv:2410.23285v3` under standard Lean
axioms, holding directly under the exact definitions of `psiMap` and `yStar`:

* `lemma_outlier_psi_dist` (`eq:psi-Y-star-dist`, `analysis.tex:219`): the `L²` bound on
  `α_t^{3/2} s_{t-1}^⋆(Y_t^{⋆,mid}) - s_t^⋆(X_t) - Ψ_t(X_t)` over the typical set `E_t`,
  scaling as `(1 - α_t)⁴ (d / (1 - ᾱ_t))⁵`.
* `integral_discretizationMap_sub_yStar_sq_le` (`eq:psi-Y-star-dist-strong`,
  `proof-lemma-disc.tex:82`): the `L²` bound on `Φ_t(X_t) - Y_{t-1}^⋆` over `E_t`, scaling as
  `(1 - α_t)⁶ (d / (1 - ᾱ_t))⁵`.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Elementary interval-integral and Carathéodory helpers -/

section Helpers

private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ s in a..b, f s
    set L := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have hint1 : IntervalIntegrable f volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hf.integrableOn_Icc
    have hint2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact (hf.pow 2).integrableOn_Icc
    have hnn : 0 ≤ ∫ s in a..b, ((f s) ^ 2 - (2 * (I / L)) * f s + (I / L) ^ 2) :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ by nlinarith [sq_nonneg (f s - I / L)]
    have hlin : ∫ s in a..b, ((f s) ^ 2 - (2 * (I / L)) * f s + (I / L) ^ 2) =
        (∫ s in a..b, (f s) ^ 2) - I ^ 2 / L := by
      rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      change (∫ s in a..b, (f s) ^ 2) - 2 * (I / L) * I + L * (I / L) ^ 2 = _
      field_simp [hL.ne']; ring
    rw [hlin, sub_nonneg, div_le_iff₀ hL] at hnn
    linarith

private lemma intervalIntegral_pow_four_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ s in a..b, f s) ^ 4 ≤ (b - a) ^ 3 * ∫ s in a..b, (f s) ^ 4 := by
  have h1 := intervalIntegral_sq_le hab hf
  have h2 := intervalIntegral_sq_le hab (f := fun s ↦ (f s) ^ 2) (hf.pow 2)
  have h2_eq : (∫ s in a..b, ((f s) ^ 2) ^ 2) = ∫ s in a..b, (f s) ^ 4 :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [h2_eq] at h2
  calc (∫ s in a..b, f s) ^ 4 = ((∫ s in a..b, f s) ^ 2) ^ 2 := by ring
    _ ≤ ((b - a) * ∫ s in a..b, (f s) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (b - a) ^ 2 * (∫ s in a..b, (f s) ^ 2) ^ 2 := by ring
    _ ≤ (b - a) ^ 2 * ((b - a) * ∫ s in a..b, (f s) ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (b - a) ^ 3 * ∫ s in a..b, (f s) ^ 4 := by ring

private lemma aemeasurable_caratheodory_Ioc {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {a b : ℝ} (hab : a < b) {f : ℝ → X → ℝ}
    (hf_cont : ∀ x, ContinuousOn (fun r ↦ f r x) (Set.Icc a b))
    (hf_meas : ∀ r ∈ Set.Icc a b, Measurable (f r)) :
    AEMeasurable (fun p : ℝ × X ↦ f p.1 p.2) ((volume.restrict (Set.Ioc a b)).prod μ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let pt (n k : ℕ) : ℝ := a + (k : ℝ) * (b - a) / ((n : ℝ) + 1)
  let idx (n : ℕ) (r : ℝ) : ℕ := min (Nat.floor ((r - a) * ((n : ℝ) + 1) / (b - a))) n
  let g (n : ℕ) (p : ℝ × X) : ℝ := f (pt n (idx n p.1)) p.2
  have hpt_mem : ∀ n k, k ≤ n → pt n k ∈ Set.Icc a b := fun n k hk ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk1 : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ n)
    have hdiv : (k : ℝ) * (b - a) / ((n : ℝ) + 1) ≤ b - a := (div_le_iff₀ hn).mpr (by nlinarith)
    exact ⟨by dsimp only [pt]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) hba.le) hn.le],
      by dsimp only [pt]; linarith⟩
  have hidx_meas : ∀ n, Measurable (idx n) := fun n ↦
    (Nat.floor_mono.measurable.comp
      (((measurable_id.sub measurable_const).mul measurable_const).div_const _)).min
      measurable_const
  have hg_meas : ∀ n, Measurable (g n) := fun n s hs ↦ by
    have hpre : g n ⁻¹' s = ⋃ k ∈ Finset.range (n + 1), (idx n ⁻¹' {k}) ×ˢ (f (pt n k) ⁻¹' s) := by
      ext ⟨r, x⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_prod,
        Set.mem_singleton_iff, g]
      exact ⟨fun h ↦ ⟨idx n r, Nat.lt_succ_of_le (min_le_right _ _), rfl, h⟩,
        fun ⟨_, _, rfl, h⟩ ↦ h⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun k hk ↦
      ((hidx_meas n) (measurableSet_singleton k)).prod
        ((hf_meas _ (hpt_mem n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) hs)
  let target : ℝ × X → ℝ := (Set.Ioc a b ×ˢ Set.univ).indicator (fun p ↦ f p.1 p.2)
  have htarget_meas : Measurable target := by
    refine measurable_of_tendsto_metrizable
      (f := fun n ↦ (Set.Ioc a b ×ˢ Set.univ).indicator (g n))
      (fun n ↦ (hg_meas n).indicator (measurableSet_Ioc.prod MeasurableSet.univ))
      (tendsto_pi_nhds.mpr fun ⟨r, x⟩ ↦ ?_)
    by_cases hr : r ∈ Set.Ioc a b
    · simp only [target, Set.indicator_of_mem (Set.mk_mem_prod hr (Set.mem_univ x)), g]
      have hpt_tend : Filter.Tendsto (fun n ↦ pt n (idx n r)) Filter.atTop (𝓝 r) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
        refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        set u : ℝ := (r - a) * ((n : ℝ) + 1) / (b - a)
        have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (sub_nonneg.mpr hr.1.le) hn_pos.le) hba.le
        have hu_le : u ≤ (n : ℝ) + 1 := (div_le_iff₀ hba).mpr (by nlinarith [hr.2])
        have hfl_le : (idx n r : ℝ) ≤ u :=
          (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hu_nn)
        have hu_lt : u ≤ (idx n r : ℝ) + 1 := by
          dsimp only [idx]; rcases le_total (Nat.floor u) n with hle | hge
          · rw [min_eq_left hle]; exact (Nat.lt_floor_add_one u).le
          · rw [min_eq_right hge]; exact hu_le
        have hpt_le : pt n (idx n r) ≤ r := by
          dsimp only [pt]; linarith [(div_le_iff₀ hn_pos).mpr ((le_div_iff₀ hba).mp hfl_le)]
        have hr_le : r - pt n (idx n r) ≤ (b - a) / ((n : ℝ) + 1) := by
          dsimp only [pt]
          have h2 : r - a ≤ ((idx n r : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) :=
            (le_div_iff₀ hn_pos).mpr (by linarith [(div_le_iff₀ hba).mp hu_lt])
          have h3 : ((idx n r : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) =
              (idx n r : ℝ) * (b - a) / ((n : ℝ) + 1) + (b - a) / ((n : ℝ) + 1) := by ring
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hpt_le), neg_sub]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact hr_le.trans_lt ((div_lt_iff₀ hn_pos).mpr (by
          have := (div_lt_iff₀ hε).mp hN; nlinarith))
      exact (hf_cont x r ⟨hr.1.le, hr.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_tend
          (Filter.Eventually.of_forall fun n ↦ hpt_mem n (idx n r) (min_le_right _ _)))
    · have hnot : (r, x) ∉ Set.Ioc a b ×ˢ (Set.univ : Set X) := fun h ↦ hr h.1
      simp only [target, Set.indicator_of_notMem hnot]
      exact tendsto_const_nhds
  refine ⟨target, htarget_meas, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {p : ℝ × X | ¬f p.1 p.2 = target p} ⊆ (Set.Ioc a b)ᶜ ×ˢ Set.univ :=
    fun ⟨r, x⟩ hp ↦ ⟨fun hr ↦ hp (by simp [target, hr]), trivial⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod,
    show (volume.restrict (Set.Ioc a b)) (Set.Ioc a b)ᶜ = 0 by
      rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty],
    zero_mul]

end Helpers

/-! ### 2. `L²` outlier distance bound (`eq:psi-Y-star-dist`) and discretization-error bound
(`eq:psi-Y-star-dist-strong`) -/

section OutlierDistProof

/-- Second-order Taylor remainder formula along the probability-flow trajectory for `u₀`. -/
private lemma u0Flow_taylor_rem {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ₁ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (hτ₁ : 0 < τ₁) (hr : r ∈ Set.Icc τ₁ τ₀) (x : EuclideanSpace ℝ (Fin d)) :
    u0Expr P₀ r (probFlow P₀ τ₀ r x) - u0Expr P₀ τ₀ x - (r - τ₀) • u1Expr P₀ τ₀ x =
      ∫ s in τ₀..r, (r - s) • u2Expr P₀ s (probFlow P₀ τ₀ s x) := by
  have hsub : Set.uIcc τ₀ r ⊆ Set.Ioo 0 1 := by
    rw [Set.uIcc_of_ge hr.2]
    exact fun s hs ↦ ⟨hτ₁.trans_le (hr.1.trans hs.1), hs.2.trans_lt hτ₀.2⟩
  have hcont : ContinuousOn (fun s ↦ (r - s) • u2Expr P₀ s (probFlow P₀ τ₀ s x))
      (Set.uIcc τ₀ r) :=
    (continuousOn_const.sub continuousOn_id).smul ((continuousOn_u2Flow P₀ hτ₀ x).mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ u0Expr P₀ s (probFlow P₀ τ₀ s x) + (r - s) • u1Expr P₀ s (probFlow P₀ τ₀ s x))
    (f' := fun s ↦ (r - s) • u2Expr P₀ s (probFlow P₀ τ₀ s x))
    (fun s hs ↦ ((hasDerivAt_u0Flow P₀ hτ₀ (hsub hs) x).add
      (((hasDerivAt_id s).const_sub r).smul (hasDerivAt_u1Flow P₀ hτ₀ (hsub hs) x))).congr_deriv
      (by rw [neg_one_smul]; abel))
    hcont.intervalIntegrable
  rw [sub_self, zero_smul, add_zero, probFlow_init P₀ hτ₀.2 x] at hftc
  rw [hftc]; abel

/-- Pointwise bound on the Taylor-remainder part of
`discretizationMap x - √((1 - τ_t) / (1 - τ_{t-1})) • varphiAcc x`. -/
private lemma norm_taylorPart_sq_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τt τm τp : ℝ} (hτt : τt ∈ Set.Ioo 0 1)
    (hτp_pos : 0 < τp) (hτp_lt_τm : τp < τm) (hτm_lt_τt : τm < τt)
    (hratio : τt - τp ≤ 2 * (τt - τm)) (x : EuclideanSpace ℝ (Fin d)) :
    let g := fun r ↦ u0Expr P₀ r (probFlow P₀ τt r x)
    ‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
        (g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r)‖ ^ 2 ≤
      (9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5 *
        ∫ s in τp..τt, ‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2 := by
  intro g
  have hτp_lt_τt : τp < τt := hτp_lt_τm.trans hτm_lt_τt
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hsub : Set.Icc τp τt ⊆ Set.Ioo 0 1 := fun s hs ↦ ⟨hτp_pos.trans_le hs.1, hs.2.trans_lt hτt.2⟩
  have hu2_cont : ContinuousOn (fun s ↦ u2Expr P₀ s (probFlow P₀ τt s x)) (Set.Icc τp τt) :=
    (continuousOn_u2Flow P₀ hτt x).mono hsub
  have hint_all : IntervalIntegrable (fun s ↦ ‖u2Expr P₀ s (probFlow P₀ τt s x)‖) volume τp τt := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτp_lt_τt.le]
    exact hu2_cont.norm.integrableOn_Icc
  set Iu2 : ℝ := ∫ s in τp..τt, ‖u2Expr P₀ s (probFlow P₀ τt s x)‖
  have hrem_bd : ∀ r ∈ Set.Icc τp τt,
      ‖∫ s in τt..r, (r - s) • u2Expr P₀ s (probFlow P₀ τt s x)‖ ≤ (τt - τp) * Iu2 := by
    intro r hr
    rw [intervalIntegral.integral_symm r τt, norm_neg]
    have hint_r := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr.1 hr.2))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s ↦ (r - s) • u2Expr P₀ s (probFlow P₀ τt s x)) hr.2
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.1])]
        exact mul_le_mul_of_nonneg_right (by linarith [hr.1, hs.2]) (norm_nonneg _))
      (hint_r.const_mul (τt - τp))
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hτp_lt_τt.le))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1 hr.2))) hint_r
    have hnn_l : 0 ≤ ∫ s in τp..r, ‖u2Expr P₀ s (probFlow P₀ τt s x)‖ :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _
    linarith
  have hm_ne : τm - τt ≠ 0 := sub_ne_zero.mpr hτm_lt_τt.ne
  have hpt : ∀ r ∈ Set.uIoc τt τp,
      ‖g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r‖ ≤ 3 * (τt - τp) * Iu2 := by
    intro r hr
    rw [Set.uIoc_of_ge hτp_lt_τt.le] at hr
    have hr_icc : r ∈ Set.Icc τp τt := ⟨hr.1.le, hr.2⟩
    have hRm := u0Flow_taylor_rem P₀ hτt hτp_pos ⟨hτp_lt_τm.le, hτm_lt_τt.le⟩ x
    have hRr := u0Flow_taylor_rem P₀ hτt hτp_pos hr_icc x
    set Rm := ∫ s in τt..τm, (τm - s) • u2Expr P₀ s (probFlow P₀ τt s x)
    set Rr := ∫ s in τt..r, (r - s) • u2Expr P₀ s (probFlow P₀ τt s x)
    have hgm : g τm - g τt = (τm - τt) • u1Expr P₀ τt x + Rm := by
      dsimp only [g]; rw [probFlow_init P₀ hτt.2 x, ← hRm]; abel
    have hgr : g r - g τt = (r - τt) • u1Expr P₀ τt x + Rr := by
      dsimp only [g]; rw [probFlow_init P₀ hτt.2 x, ← hRr]; abel
    have heq : g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r =
        ((r - τt) / (τm - τt)) • Rm - Rr := by
      have h1 : g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r =
          ((r - τt) / (τm - τt)) • (g τm - g τt) - (g r - g τt) := by abel
      rw [h1, hgm, hgr, smul_add, smul_smul, div_mul_cancel₀ _ hm_ne]; abel
    rw [heq]
    have habs : |(r - τt) / (τm - τt)| ≤ 2 := by
      rw [abs_div, abs_of_nonpos (sub_nonpos.mpr hr_icc.2), abs_of_neg (sub_neg.mpr hτm_lt_τt),
        show -(τm - τt) = τt - τm by ring, div_le_iff₀ (sub_pos.mpr hτm_lt_τt)]
      linarith [hr_icc.1]
    calc ‖((r - τt) / (τm - τt)) • Rm - Rr‖
        ≤ |(r - τt) / (τm - τt)| * ‖Rm‖ + ‖Rr‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_sub_le _ _
      _ ≤ 2 * ((τt - τp) * Iu2) + (τt - τp) * Iu2 :=
          add_le_add (mul_le_mul habs (hrem_bd τm ⟨hτp_lt_τm.le, hτm_lt_τt.le⟩) (norm_nonneg _)
            (by norm_num)) (hrem_bd r hr_icc)
      _ = 3 * (τt - τp) * Iu2 := by ring
  have hnorm_le : ‖((1 / 2 : ℝ) * √(1 - τt)) •
      ∫ r in τt..τp, (g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r)‖ ≤
      (3 / 2 : ℝ) * √(1 - τt) * (τt - τp) ^ 2 * Iu2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hint_norm := (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq
      (by rw [abs_of_neg (sub_neg.mpr hτp_lt_τt), neg_sub])
    exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq (by ring)
  have hcs := intervalIntegral_sq_le hτp_lt_τt.le hu2_cont.norm
  calc ‖((1 / 2 : ℝ) * √(1 - τt)) •
        ∫ r in τt..τp, (g τt + ((r - τt) / (τm - τt)) • (g τm - g τt) - g r)‖ ^ 2
      ≤ ((3 / 2 : ℝ) * √(1 - τt) * (τt - τp) ^ 2 * Iu2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 4 * Iu2 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1τt.le]; ring
    _ ≤ (9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 4 *
          ((τt - τp) * ∫ s in τp..τt, ‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5 *
          ∫ s in τp..τt, ‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2 := by ring

/-- Pointwise bound on `‖yStarMid x - probFlow τt τm x‖ ^ 4`. -/
private lemma norm_yStarMid_sub_probFlow_pow_four_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    let τt := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4 ≤
      (1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7 *
        ∫ s in τm..τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4 := by
  intro τt τm
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm_pos : 0 < τm :=
    (tauPrev_pos hT hC₀ hC₁ hStep ht₁).trans (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂)
  have hτm_lt : τm < τt := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have h1τm : 0 < 1 - τm := sub_pos.mpr (hτm_lt.trans hτt.2)
  have hsub : Set.Icc τm τt ⊆ Set.Ioo 0 1 := fun s hs ↦ ⟨hτm_pos.trans_le hs.1, hs.2.trans_lt hτt.2⟩
  have hsub_u : Set.uIcc τt τm ⊆ Set.Ioo 0 1 := by rw [Set.uIcc_of_ge hτm_lt.le]; exact hsub
  have hint_u0 : IntervalIntegrable (fun r ↦ u0Expr P₀ r (probFlow P₀ τt r x)) volume τt τm :=
    ((continuousOn_u0Flow P₀ hτt x).mono hsub_u).intervalIntegrable
  have hftc_flow := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ (√(1 - r))⁻¹ • probFlow P₀ τt r x)
    (f' := fun r ↦ -(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τt r x))
    (fun r hr ↦ hasDerivAt_probFlow_div_sqrt_u0 P₀ hτt (hsub_u hr) x)
    (((continuousOn_u0Flow P₀ hτt x).mono hsub_u).const_smul (-(1 / 2 : ℝ))).intervalIntegrable
  simp_rw [neg_smul] at hftc_flow
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul,
    probFlow_init P₀ hτt.2 x] at hftc_flow
  have hflow_eq : (√(1 - τm))⁻¹ • probFlow P₀ τt τm x =
      (√(1 - τt))⁻¹ • x - (1 / 2 : ℝ) • ∫ r in τt..τm, u0Expr P₀ r (probFlow P₀ τt r x) :=
    eq_sub_of_add_eq (by
      have h := congrArg (fun v ↦ v + (√(1 - τt))⁻¹ • x) hftc_flow
      rw [sub_add_cancel] at h; rw [← h]; abel)
  have hmid_eq : (√(1 - τm))⁻¹ • yStarMid P₀ T C₀ C₁ t x =
      (√(1 - τt))⁻¹ • x - (1 / 2 : ℝ) • ∫ _ in τt..τm, u0Expr P₀ τt x := by
    have h := yStarMid_div_sqrt_eq P₀ hT hC₀ hC₁ hStep ht₁ x
    change (√(1 - τm))⁻¹ • yStarMid P₀ T C₀ C₁ t x =
      (√(1 - τt))⁻¹ • x - ((1 / 2 : ℝ) * (τm - τt)) • u0Expr P₀ τt x at h
    rw [h, mul_smul, intervalIntegral.integral_const]
  have hdiff_rescaled : (√(1 - τm))⁻¹ • (yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x) =
      (1 / 2 : ℝ) • ∫ r in τt..τm, (u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x) := by
    rw [smul_sub, hmid_eq, hflow_eq, sub_sub_sub_cancel_left, ← smul_sub,
      ← intervalIntegral.integral_sub hint_u0 intervalIntegrable_const]
  have hdiff : yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x =
      ((1 / 2 : ℝ) * √(1 - τm)) •
        ∫ r in τt..τm, (u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x) := by
    have h := congrArg (fun v ↦ √(1 - τm) • v) hdiff_rescaled
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1τm).ne', one_smul, smul_smul, mul_comm] at h
    exact h
  have hu1_cont : ContinuousOn (fun s ↦ u1Expr P₀ s (probFlow P₀ τt s x)) (Set.Icc τm τt) :=
    (continuousOn_u1Flow P₀ hτt x).mono hsub
  have hint_all : IntervalIntegrable (fun s ↦ ‖u1Expr P₀ s (probFlow P₀ τt s x)‖) volume τm τt := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτm_lt.le]
    exact hu1_cont.norm.integrableOn_Icc
  set Iu1 := ∫ s in τm..τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖
  have hpt : ∀ r ∈ Set.uIoc τt τm, ‖u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x‖ ≤ Iu1 := by
    intro r hr; rw [Set.uIoc_of_ge hτm_lt.le] at hr
    have hsub_r : Set.uIcc τt r ⊆ Set.Icc τm τt := by
      rw [Set.uIcc_of_ge hr.2]; exact Set.Icc_subset_Icc_left hr.1.le
    have hftc_u0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_u0Flow P₀ hτt (hsub (hsub_r hs)) x)
      ((hu1_cont.mono hsub_r).intervalIntegrable)
    rw [probFlow_init P₀ hτt.2 x] at hftc_u0
    rw [← hftc_u0, intervalIntegral.integral_symm r τt, norm_neg]
    have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s ↦
      u1Expr P₀ s (probFlow P₀ τt s x)) hr.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr.1.le hr.2)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr.1.le hr.2)))
    have hnn_l : 0 ≤ ∫ s in τm..r, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ :=
      intervalIntegral.integral_nonneg hr.1.le fun _ _ ↦ norm_nonneg _
    dsimp only [Iu1]; linarith
  have hnorm_le : ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ≤
      (1 / 2 : ℝ) * √(1 - τm) * (τt - τm) * Iu1 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ r in τt..τm, (u0Expr P₀ r (probFlow P₀ τt r x) - u0Expr P₀ τt x)‖ ≤
        (τt - τm) * Iu1 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
      rw [abs_of_neg (sub_neg.mpr hτm_lt)]; ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hpow4 := intervalIntegral_pow_four_le hτm_lt.le hu1_cont.norm
  calc ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4
      ≤ ((1 / 2 : ℝ) * √(1 - τm) * (τt - τm) * Iu1) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 4
    _ = (1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 4 * Iu1 ^ 4 := by
        have hsq4 : √(1 - τm) ^ 4 = (1 - τm) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h1τm.le]
        rw [mul_pow, mul_pow, mul_pow, hsq4]; ring
    _ ≤ (1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 4 *
          ((τt - τm) ^ 3 * ∫ s in τm..τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = (1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7 *
          ∫ s in τm..τt, ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4 := by ring

private lemma one_sub_tauMid_eq {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) :
    1 - tauMid T C₀ C₁ t = (1 - tau T C₀ C₁ t) / alpha T C₀ C₁ t := by
  have ha_eq := alpha_of_two_le T C₀ C₁ ht₁
  have hprev := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  rw [tau_def, tauMid_def, sub_sub_cancel, sub_sub_cancel, ha_eq]
  field_simp [hprev.ne', (alphaBar_pos hT hC₀ hC₁ hStep t).ne']

private lemma tau_sub_tauPrev_one_sub (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ) :
    tau T C₀ C₁ t - tauPrev T C₀ C₁ t = 2 * (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) := by
  rw [tau_sub_tauPrev_eq, tau_def, sub_sub_cancel]

private lemma tau_sub_tauMid_one_sub {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) :
    tau T C₀ C₁ t - tauMid T C₀ C₁ t = (1 - tauMid T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) := by
  rw [tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁, tauMid_def, sub_sub_cancel]

/-- Pointwise bound on the midpoint-discrepancy part of
`discretizationMap x - √((1 - τ_t) / (1 - τ_{t-1})) • varphiAcc x`. -/
private lemma norm_midpointPart_sq_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    let τt := tau T C₀ C₁ t; let τm := tauMid T C₀ C₁ t
    let τp := tauPrev T C₀ C₁ t; let a := alpha T C₀ C₁ t
    ‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
        ((r - τt) / (τm - τt)) •
          (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            u0Expr P₀ τm (probFlow P₀ τt τm x))‖ ^ 2 ≤
      (1 - τt) ^ 2 * (1 - a) ^ 2 *
        ∫ γ in (0 : ℝ)..1,
          ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 2 *
            ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 2 := by
  intro τt τm τp a
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨(tauPrev_pos hT hC₀ hC₁ hStep ht₁).trans (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂),
      hτm_lt_τt.trans hτt.2⟩
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have h1τm : 0 < 1 - τm := sub_pos.mpr hτm.2
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
  have hlin_int : ∫ r in τt..τp, (r - τt) / (τm - τt) =
      (1 / 2 : ℝ) * ((τp - τt) ^ 2 / (τm - τt)) := by
    have hm0 : τm - τt ≠ 0 := sub_ne_zero.mpr hτm_lt_τt.ne
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (r - τt) ^ 2 / (2 * (τm - τt)))
      (f' := fun r ↦ (r - τt) / (τm - τt))
      (fun r _ ↦ ((((hasDerivAt_id r).sub_const τt).fun_pow 2).div_const _).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq, Nat.cast_ofNat]
        field_simp [hm0]))
      ((by fun_prop : Continuous fun r ↦ (r - τt) / (τm - τt)).intervalIntegrable τt τp)
    rw [hftc]; field_simp [hm0]; ring
  set w := yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun γ ↦
    γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x
  have hz_c : Continuous z := (continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hJ_c : Continuous (fun γ ↦ tildeJ P₀ τm (z γ)) :=
    (((contDiff_tildeJacobian P₀ hτm).continuous.comp hz_c).const_smul (1 - τm)⁻¹).congr
      fun γ ↦ (tildeJ_def P₀ τm (z γ)).symm
  have hscore_ftc : tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
      tildeScore P₀ τm (probFlow P₀ τt τm x) =
      (1 - τm) • ∫ γ in (0 : ℝ)..1, tildeJ P₀ τm (z γ) w := by
    have hderiv : ∀ γ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ tildeScore P₀ τm (z s))
          (-(tildeJacobian P₀ τm (z γ) w)) γ := fun γ _ ↦ by
      have hz : HasDerivAt z (-w) γ :=
        (((hasDerivAt_id γ).smul_const _).add
          (((hasDerivAt_id γ).const_sub (1 : ℝ)).smul_const _)).congr_deriv
          (by dsimp only [w]; simp only [one_smul, neg_one_smul]; abel)
      have hs :=
        ((contDiff_tildeScore P₀ hτm).differentiable (by simp)).differentiableAt.hasFDerivAt
          (x := z γ)
      have hcomp := hs.comp_hasDerivAt γ hz
      rw [← tildeJacobian_def P₀ τm (z γ), map_neg] at hcomp; exact hcomp
    have hcont : Continuous (fun γ ↦ -(tildeJacobian P₀ τm (z γ) w)) :=
      (((contDiff_tildeJacobian P₀ hτm).continuous.comp hz_c).clm_apply continuous_const).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    rw [show z 1 = probFlow P₀ τt τm x by simp [z], show z 0 = yStarMid P₀ T C₀ C₁ t x by simp [z],
      intervalIntegral.integral_neg] at hftc
    have heq : tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τm (probFlow P₀ τt τm x) =
        ∫ γ in (0 : ℝ)..1, tildeJacobian P₀ τm (z γ) w := by
      have h := congrArg Neg.neg hftc; rw [neg_neg, neg_sub] at h; exact h.symm
    rw [heq, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    rw [tildeJ_def]; simp only [smul_apply, smul_smul, mul_inv_cancel₀ h1τm.ne', one_smul]
  have h1τm_eq : 1 - τm = (1 - τt) / a := one_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁
  have hcoef : (1 / 2 : ℝ) * √(1 - τt) * ((1 / 2 : ℝ) * ((τp - τt) ^ 2 / (τm - τt))) *
      (1 - τm) ^ (-(3 : ℝ) / 2) * (1 - τm) = -(a * √a * (1 - τt) * (1 - a)) := by
    have hsub1 : τp - τt = -(2 * (1 - τt) * (1 - a)) := by
      linarith [tau_sub_tauPrev_one_sub T C₀ C₁ t]
    have hsub2 : τm - τt = -((1 - τm) * (1 - a)) := by
      linarith [tau_sub_tauMid_one_sub hT hC₀ hC₁ hStep ht₁]
    have hrpow : (1 - τm) ^ (-(3 : ℝ) / 2) * (1 - τm) = (√(1 - τm))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1τm.le]
      conv_lhs => rhs; rw [← Real.rpow_one (1 - τm)]
      rw [← Real.rpow_add h1τm]; congr 1; ring
    rw [mul_assoc _ ((1 - τm) ^ (-(3 : ℝ) / 2)), hrpow, hsub1, hsub2, h1τm_eq,
      Real.sqrt_div h1τt.le, inv_div]
    field_simp [h1τt.ne', ha_pos.ne', h1a.ne', (Real.sqrt_pos.mpr h1τt).ne',
      (Real.sqrt_pos.mpr ha_pos).ne']
  rw [intervalIntegral.integral_smul_const, hlin_int, u0Expr_def, u0Expr_def, ← smul_sub,
    hscore_ftc, smul_smul, smul_smul, smul_smul, hcoef, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity)]
  have ha32 : a * √a ≤ 1 := by nlinarith [Real.sqrt_le_one.mpr ha_lt.le, ha_pos, ha_lt]
  have hcont_fn : ContinuousOn (fun γ : ℝ ↦ ‖tildeJ P₀ τm (z γ)‖ * ‖w‖) (Set.Icc 0 1) :=
    (hJ_c.norm.mul continuous_const).continuousOn
  have hint_le : ‖∫ γ in (0 : ℝ)..1, tildeJ P₀ τm (z γ) w‖ ≤
      ∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ * ‖w‖ :=
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
      intervalIntegral.integral_mono_on zero_le_one
        ((hJ_c.clm_apply continuous_const).norm.intervalIntegrable 0 1)
        (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
            exact hcont_fn.integrableOn_Icc)
        (fun γ _ ↦ ContinuousLinearMap.le_opNorm _ _)
  have hcs : (∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ * ‖w‖) ^ 2 ≤
      ∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ ^ 2 * ‖w‖ ^ 2 := by
    refine (intervalIntegral_sq_le zero_le_one hcont_fn).trans_eq ?_
    rw [sub_zero, one_mul]
    exact intervalIntegral.integral_congr fun γ _ ↦ mul_pow _ _ 2
  have hnorm_le : a * √a * (1 - τt) * (1 - a) * ‖∫ γ in (0 : ℝ)..1, tildeJ P₀ τm (z γ) w‖ ≤
      (1 - τt) * (1 - a) * ∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ * ‖w‖ := by
    have h1 : a * √a * (1 - τt) * (1 - a) ≤ (1 - τt) * (1 - a) := by nlinarith [mul_pos h1τt h1a]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hint_le (by positivity))
  calc (a * √a * (1 - τt) * (1 - a) * ‖∫ γ in (0 : ℝ)..1, tildeJ P₀ τm (z γ) w‖) ^ 2
      ≤ ((1 - τt) * (1 - a) * ∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnorm_le 2
    _ = (1 - τt) ^ 2 * (1 - a) ^ 2 * (∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ * ‖w‖) ^ 2 := by ring
    _ ≤ (1 - τt) ^ 2 * (1 - a) ^ 2 *
          ∫ γ in (0 : ℝ)..1, ‖tildeJ P₀ τm (z γ)‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcs (by positivity)

private lemma lintegral_taylorPart_sq_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ Cu2 : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep4 : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) (hd : 0 < d)
    (hCu2 : 0 < Cu2)
    (hu2 : ∀ {τ : ℝ}, τ ∈ Set.Ioo 0 1 →
      ∫ x, ‖u2Expr P₀ τ x‖ ^ 2 ∂(tildeLaw P₀ τ) ≤
        Cu2 * (1 - τ) ^ (-((2 : ℕ) : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((5 : ℝ) * (2 : ℕ) / 2)) :
    let τt := tau T C₀ C₁ t; let τm := tauMid T C₀ C₁ t; let τp := tauPrev T C₀ C₁ t
    let a := alpha T C₀ C₁ t
    ∫⁻ x, ENNReal.ofReal (‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      (u0Expr P₀ τt x + ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (probFlow P₀ τt τm x) -
        u0Expr P₀ τt x) - u0Expr P₀ r (probFlow P₀ τt r x))‖ ^ 2) ∂(tildeLaw P₀ τt) ≤
      ENNReal.ofReal (4608 * Cu2 * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
  intro τt τm τp a
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hτp_pos : 0 < τp := tauPrev_pos hT hC₀ hC₁ hStep ht₁
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hτp_lt_τt : τp < τt := hτp_lt_τm.trans hτm_lt_τt
  have hsub_pt : Set.Icc τp τt ⊆ Set.Ioo 0 1 :=
    fun s hs ↦ ⟨hτp_pos.trans_le hs.1, hs.2.trans_lt hτt.2⟩
  have hdiff_pt : τt - τp = 2 * (1 - τt) * (1 - a) := tau_sub_tauPrev_one_sub T C₀ C₁ t
  have h1τm_eq : 1 - τm = (1 - τt) / a := one_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁
  have hratio : τt - τp ≤ 2 * (τt - τm) := by
    rw [hdiff_pt, tau_sub_tauMid_one_sub hT hC₀ hC₁ hStep ht₁, h1τm_eq]; nlinarith
  have hpt : ∀ x, ENNReal.ofReal (‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      (u0Expr P₀ τt x + ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (probFlow P₀ τt τm x) -
        u0Expr P₀ τt x) - u0Expr P₀ r (probFlow P₀ τt r x))‖ ^ 2) ≤
      ENNReal.ofReal ((9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5) *
        ∫⁻ s in Set.Ioc τp τt, ENNReal.ofReal (‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2) := by
    intro x
    have h1 := norm_taylorPart_sq_le P₀ hτt hτp_pos hτp_lt_τm hτm_lt_τt hratio x
    dsimp only at h1; rw [probFlow_init P₀ hτt.2 x] at h1
    have hint_Ioc : IntegrableOn (fun s ↦ ‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2)
        (Set.Ioc τp τt) volume :=
      ((((continuousOn_u2Flow P₀ hτt x).mono hsub_pt).norm.pow 2).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hτp_lt_τt.le,
      ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have haem : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖u2Expr P₀ p.1 (probFlow P₀ τt p.1 p.2)‖ ^ 2))
      ((volume.restrict (Set.Ioc τp τt)).prod (tildeLaw P₀ τt)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_caratheodory_Ioc (tildeLaw P₀ τt)
      hτp_lt_τt (fun x ↦ ((continuousOn_u2Flow P₀ hτt x).mono hsub_pt).norm.pow 2)
      (fun s hs ↦ (((continuous_u2Expr P₀ (hsub_pt hs)).comp
        (contDiff_probFlow P₀ hτt (hsub_pt hs)).continuous).norm.pow 2).measurable))
  set M2 : ℝ := 32 * Cu2 * ((1 - τt) ^ 7)⁻¹ * ((d : ℝ) / τt) ^ 5
  have hM2_nn : 0 ≤ M2 := by dsimp only [M2]; positivity
  have hinner : ∀ s ∈ Set.Ioc τp τt,
      ∫⁻ x, ENNReal.ofReal (‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2) ∂(tildeLaw P₀ τt) ≤
        ENNReal.ofReal M2 := by
    intro s hs
    have hs_icc : s ∈ Set.Icc τp τt := Set.Ioc_subset_Icc_self hs
    have hs_ioo : s ∈ Set.Ioo 0 1 := hsub_pt hs_icc
    have hs_pos : 0 < s := hs_ioo.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs_ioo.2
    have hpush : ∫⁻ x, ENNReal.ofReal (‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2) ∂(tildeLaw P₀ τt) =
        ∫⁻ y, ENNReal.ofReal (‖u2Expr P₀ s y‖ ^ 2) ∂(tildeLaw P₀ s) := by
      rw [← tildeLaw_map_probFlow P₀ hτt hs_ioo,
        lintegral_map (f := fun y ↦ ENNReal.ofReal (‖u2Expr P₀ s y‖ ^ 2))
          (ENNReal.measurable_ofReal.comp ((continuous_u2Expr P₀ hs_ioo).norm.pow 2).measurable)
          (contDiff_probFlow P₀ hτt hs_ioo).continuous.measurable]
    rw [hpush, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_u2Expr_pow (by norm_num) d P₀ hs_ioo)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((hu2 hs_ioo).trans ?_)
    have hprod := tau_mul_one_sub_le_of_mem_Icc hT hC₀ hC₁ hStep4 ht₁ hs_icc
    rw [show (5 : ℝ) * (2 : ℕ) / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg h1s.le, Real.rpow_natCast]
    have hq1 : ((1 - s) ^ 2)⁻¹ ≤ ((1 - τt) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h1τt.le (by linarith [hs_icc.2]) 2)
    have hq2 : ((d : ℝ) / (s * (1 - s))) ^ 5 ≤ ((d : ℝ) / ((1 / 2 : ℝ) * (τt * (1 - τt)))) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hd_pos.le (by positivity) hprod) 5
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hq1 hCu2.le) hq2 (by positivity)
      (by positivity)).trans_eq (by dsimp only [M2]; field_simp [h1τt.ne', hτt_pos.ne']; ring)
  calc ∫⁻ x, ENNReal.ofReal (‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
        (u0Expr P₀ τt x + ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (probFlow P₀ τt τm x) -
          u0Expr P₀ τt x) - u0Expr P₀ r (probFlow P₀ τt r x))‖ ^ 2) ∂(tildeLaw P₀ τt)
      ≤ ∫⁻ x, (ENNReal.ofReal ((9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5) *
          ∫⁻ s in Set.Ioc τp τt, ENNReal.ofReal (‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2))
          ∂(tildeLaw P₀ τt) := lintegral_mono hpt
    _ = ENNReal.ofReal ((9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5) *
          ∫⁻ s in Set.Ioc τp τt,
            ∫⁻ x, ENNReal.ofReal (‖u2Expr P₀ s (probFlow P₀ τt s x)‖ ^ 2) ∂(tildeLaw P₀ τt) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (lintegral_lintegral_swap haem).symm]
    _ ≤ ENNReal.ofReal ((9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5) *
          ∫⁻ _ in Set.Ioc τp τt, ENNReal.ofReal M2 :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hinner) _
    _ = ENNReal.ofReal (((9 / 4 : ℝ) * (1 - τt) * (τt - τp) ^ 5) * (M2 * (τt - τp))) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hM2_nn,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (4608 * Cu2 * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
        congr 1; dsimp only [M2]; rw [hdiff_pt]; field_simp [h1τt.ne']; ring

private lemma lintegral_midDisp_pow_four_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ Cu1 : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep4 : C₁ * Real.log T / T ≤ 1 / 4) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) (hd : 0 < d)
    (hCu1 : 0 < Cu1)
    (hu1 : ∀ {τ : ℝ}, τ ∈ Set.Ioo 0 1 →
      ∫ x, ‖u1Expr P₀ τ x‖ ^ 4 ∂(tildeLaw P₀ τ) ≤
        Cu1 * (1 - τ) ^ (-((4 : ℕ) : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((3 : ℝ) * (4 : ℕ) / 2)) :
    let τt := tau T C₀ C₁ t; let τm := tauMid T C₀ C₁ t; let a := alpha T C₀ C₁ t
    ∫⁻ x, ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4) ∂(tildeLaw P₀ τt) ≤
      ENNReal.ofReal (4096 * Cu1 * (1 - a) ^ 8 * ((d : ℝ) / τt) ^ 6) := by
  intro τt τm a
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have ha_half : 1 / 2 < a := alpha_gt_half hT hC₀ hC₁ hStep t
  have ha_pos : 0 < a := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hτp_pos : 0 < tauPrev T C₀ C₁ t := tauPrev_pos hT hC₀ hC₁ hStep ht₁
  have hτp_lt_τm : tauPrev T C₀ C₁ t < τm := tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have h1τm : 0 < 1 - τm := sub_pos.mpr (hτm_lt_τt.trans hτt.2)
  have hsub_mt : Set.Icc τm τt ⊆ Set.Ioo 0 1 :=
    fun s hs ↦ ⟨(hτp_pos.trans hτp_lt_τm).trans_le hs.1, hs.2.trans_lt hτt.2⟩
  have h1τm_eq : 1 - τm = (1 - τt) / a := one_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁
  have hdiff_mt : τt - τm = (1 - τm) * (1 - a) := tau_sub_tauMid_one_sub hT hC₀ hC₁ hStep ht₁
  have hpt : ∀ x, ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4) ≤
      ENNReal.ofReal ((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) *
        ∫⁻ s in Set.Ioc τm τt, ENNReal.ofReal (‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4) := by
    intro x
    have h1 := norm_yStarMid_sub_probFlow_pow_four_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x
    have hint_Ioc : IntegrableOn (fun s ↦ ‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4)
        (Set.Ioc τm τt) volume :=
      ((((continuousOn_u1Flow P₀ hτt x).mono hsub_mt).norm.pow 4).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hτm_lt_τt.le,
      ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  have haem : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖u1Expr P₀ p.1 (probFlow P₀ τt p.1 p.2)‖ ^ 4))
      ((volume.restrict (Set.Ioc τm τt)).prod (tildeLaw P₀ τt)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_caratheodory_Ioc (tildeLaw P₀ τt)
      hτm_lt_τt (fun x ↦ ((continuousOn_u1Flow P₀ hτt x).mono hsub_mt).norm.pow 4)
      (fun s hs ↦ (((continuous_u1Expr P₀ (hsub_mt hs)).comp
        (contDiff_probFlow P₀ hτt (hsub_mt hs)).continuous).norm.pow 4).measurable))
  set M1 : ℝ := 64 * Cu1 * ((1 - τt) ^ 10)⁻¹ * ((d : ℝ) / τt) ^ 6
  have hM1_nn : 0 ≤ M1 := by dsimp only [M1]; positivity
  obtain ⟨_, _, hpos_u1⟩ := moment_u1Expr_le_pos (k := 4) (by norm_num)
  have hinner : ∀ s ∈ Set.Ioc τm τt,
      ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4) ∂(tildeLaw P₀ τt) ≤
        ENNReal.ofReal M1 := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (tauPrev T C₀ C₁ t) τt := ⟨hτp_lt_τm.le.trans hs.1.le, hs.2⟩
    have hs_ioo : s ∈ Set.Ioo 0 1 := hsub_mt (Set.Ioc_subset_Icc_self hs)
    have hs_pos : 0 < s := hs_ioo.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs_ioo.2
    have hpush : ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4) ∂(tildeLaw P₀ τt) =
        ∫⁻ y, ENNReal.ofReal (‖u1Expr P₀ s y‖ ^ 4) ∂(tildeLaw P₀ s) := by
      rw [← tildeLaw_map_probFlow P₀ hτt hs_ioo,
        lintegral_map (f := fun y ↦ ENNReal.ofReal (‖u1Expr P₀ s y‖ ^ 4))
          (ENNReal.measurable_ofReal.comp ((continuous_u1Expr P₀ hs_ioo).norm.pow 4).measurable)
          (contDiff_probFlow P₀ hτt hs_ioo).continuous.measurable]
    rw [hpush, ← ofReal_integral_eq_lintegral_ofReal (hpos_u1 P₀ hs_ioo hd).1
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hu1 hs_ioo).trans ?_)
    have hprod := tau_mul_one_sub_le_of_mem_Icc hT hC₀ hC₁ hStep4 ht₁ hs_icc
    rw [show (3 : ℝ) * (4 : ℕ) / 2 = (6 : ℕ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg h1s.le, Real.rpow_natCast]
    have hq1 : ((1 - s) ^ 4)⁻¹ ≤ ((1 - τt) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h1τt.le (by linarith [hs_icc.2]) 4)
    have hq2 : ((d : ℝ) / (s * (1 - s))) ^ 6 ≤ ((d : ℝ) / ((1 / 2 : ℝ) * (τt * (1 - τt)))) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hd_pos.le (by positivity) hprod) 6
    calc Cu1 * ((1 - s) ^ 4)⁻¹ * ((d : ℝ) / (s * (1 - s))) ^ 6
        ≤ Cu1 * ((1 - τt) ^ 4)⁻¹ * ((d : ℝ) / ((1 / 2 : ℝ) * (τt * (1 - τt)))) ^ 6 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq1 hCu1.le) hq2 (by positivity) (by positivity)
      _ = M1 := by dsimp only [M1]; field_simp [h1τt.ne', hτt_pos.ne']; ring
  have h1τm_le : 1 - τm ≤ 2 * (1 - τt) := by rw [h1τm_eq, div_le_iff₀ ha_pos]; nlinarith
  have hdiff_le : τt - τm ≤ 2 * (1 - τt) * (1 - a) := by rw [hdiff_mt]; nlinarith
  calc ∫⁻ x, ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4) ∂(tildeLaw P₀ τt)
      ≤ ∫⁻ x, (ENNReal.ofReal ((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) *
          ∫⁻ s in Set.Ioc τm τt, ENNReal.ofReal (‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4))
          ∂(tildeLaw P₀ τt) := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) *
          ∫⁻ s in Set.Ioc τm τt,
            ∫⁻ x, ENNReal.ofReal (‖u1Expr P₀ s (probFlow P₀ τt s x)‖ ^ 4) ∂(tildeLaw P₀ τt) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (lintegral_lintegral_swap haem).symm]
    _ ≤ ENNReal.ofReal ((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) *
          ∫⁻ _ in Set.Ioc τm τt, ENNReal.ofReal M1 :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hinner) _
    _ = ENNReal.ofReal (((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) * (M1 * (τt - τm))) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hM1_nn,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4096 * Cu1 * (1 - a) ^ 8 * ((d : ℝ) / τt) ^ 6) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp2 := pow_le_pow_left₀ h1τm.le h1τm_le 2
        have hp8 := pow_le_pow_left₀ (sub_nonneg.mpr hτm_lt_τt.le) hdiff_le 8
        calc ((1 / 16 : ℝ) * (1 - τm) ^ 2 * (τt - τm) ^ 7) * (M1 * (τt - τm))
            = (1 / 16 : ℝ) * M1 * (1 - τm) ^ 2 * (τt - τm) ^ 8 := by ring
          _ ≤ (1 / 16 : ℝ) * M1 * (2 * (1 - τt)) ^ 2 * (2 * (1 - τt) * (1 - a)) ^ 8 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) hp8
                (by positivity) (by positivity)
          _ = 4096 * Cu1 * (1 - a) ^ 8 * ((d : ℝ) / τt) ^ 6 := by
              dsimp only [M1]; field_simp [h1τt.ne']; ring

private lemma lintegral_midpointPart_sq_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ C₂ C₃ c_R CJ Cu1 : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t)
    (ht₂ : t ≤ T) (hd : 0 < d) (hCJ : 0 < CJ) (hCu1 : 0 < Cu1)
    (hdisp : ∫⁻ x, ENNReal.ofReal
      (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x‖ ^ 4)
      ∂(tildeLaw P₀ (tau T C₀ C₁ t)) ≤
      ENNReal.ofReal (4096 * Cu1 * (1 - alpha T C₀ C₁ t) ^ 8 * ((d : ℝ) / tau T C₀ C₁ t) ^ 6))
    (hJ4 : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      Integrable ((typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator fun x ↦
        ‖tildeJ P₀ (tauMid T C₀ C₁ t) (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
          (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) (tildeLaw P₀ (tau T C₀ C₁ t)) ∧
      ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
        ‖tildeJ P₀ (tauMid T C₀ C₁ t) (γ • probFlow P₀ (tau T C₀ C₁ t) (tauMid T C₀ C₁ t) x +
          (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x ∂(tildeLaw P₀ (tau T C₀ C₁ t)) ≤
        CJ * ((d : ℝ) / (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t))) ^ 4) :
    let τt := tau T C₀ C₁ t; let τm := tauMid T C₀ C₁ t; let τp := tauPrev T C₀ C₁ t
    let a := alpha T C₀ C₁ t; let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
    ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦ ‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        u0Expr P₀ τm (probFlow P₀ τt τm x))‖ ^ 2) x) ∂(tildeLaw P₀ τt) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
  intro τt τm τp a E
  set μ := tildeLaw P₀ τt
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1
  have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have hτm : τm ∈ Set.Ioo 0 1 :=
    ⟨(tauPrev_pos hT hC₀ hC₁ hStep ht₁).trans (tauPrev_lt_tauMid hT hC₀ hC₁ hStep ht₁ ht₂),
      (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂).trans hτt.2⟩
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hE_meas : MeasurableSet E := measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun γ x ↦
    E.indicator (fun x ↦
      ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 2 *
        ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 2) x
  have hJ_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      tildeJ P₀ τm (p.1 • probFlow P₀ τt τm p.2 + (1 - p.1) • yStarMid P₀ T C₀ C₁ t p.2)) := by
    have hz : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 • probFlow P₀ τt τm p.2 + (1 - p.1) • yStarMid P₀ T C₀ C₁ t p.2) :=
      (continuous_fst.smul ((contDiff_probFlow P₀ hτt hτm).continuous.comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).smul
          ((continuous_yStarMid P₀ hτt).comp continuous_snd))
    exact (((contDiff_tildeJacobian P₀ hτm).continuous.comp hz).const_smul (1 - τm)⁻¹).congr
      fun p ↦ (tildeJ_def P₀ τm _).symm
  have hpt : ∀ x, ENNReal.ofReal (E.indicator (fun x ↦ ‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        u0Expr P₀ τm (probFlow P₀ τt τm x))‖ ^ 2) x) ≤
      ENNReal.ofReal ((1 - τt) ^ 2 * (1 - a) ^ 2) *
        ∫⁻ γ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (F γ x) := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have h1 := norm_midpointPart_sq_le P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x
      have hcont_γ : Continuous (fun γ : ℝ ↦
          ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 2 *
            ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 2) :=
        (((hJ_c.comp (continuous_id.prodMk continuous_const)).norm.pow 2).mul continuous_const)
      have hint_Ioc : IntegrableOn (fun γ ↦ F γ x) (Set.Ioc (0 : ℝ) 1) volume :=
        (hcont_γ.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun γ _ ↦ by dsimp only [F]; rw [Set.indicator_of_mem hx]) measurableSet_Ioc
      refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le zero_le_one,
        ← ofReal_integral_eq_lintegral_ofReal hint_Ioc (Filter.Eventually.of_forall fun γ ↦ by
          dsimp only [F]; rw [Set.indicator_of_mem hx]; positivity)]
      congr 2
      exact setIntegral_congr_fun measurableSet_Ioc fun γ _ ↦ by
        dsimp only [F]; rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact bot_le
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcont_g : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖tildeJ P₀ τm (p.1 • probFlow P₀ τt τm p.2 + (1 - p.1) • yStarMid P₀ T C₀ C₁ t p.2)‖ ^ 2 *
          ‖yStarMid P₀ T C₀ C₁ t p.2 - probFlow P₀ τt τm p.2‖ ^ 2) :=
      (hJ_c.norm.pow 2).mul ((((continuous_yStarMid P₀ hτt).comp continuous_snd).sub
        ((contDiff_probFlow P₀ hτt hτm).continuous.comp continuous_snd)).norm.pow 2)
    have hEq : Function.uncurry F = (Prod.snd ⁻¹' E).indicator (fun p ↦
        ‖tildeJ P₀ τm (p.1 • probFlow P₀ τt τm p.2 + (1 - p.1) • yStarMid P₀ T C₀ C₁ t p.2)‖ ^ 2 *
          ‖yStarMid P₀ T C₀ C₁ t p.2 - probFlow P₀ τt τm p.2‖ ^ 2) :=
      funext fun ⟨γ, x⟩ ↦ by dsimp only [Function.uncurry, F]; by_cases hx : x ∈ E <;> simp [hx]
    rw [hEq]; exact hcont_g.measurable.indicator (hE_meas.preimage measurable_snd)
  have haem : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (F p.1 p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) :=
    (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
  set lam : ℝ := (1 - a) ^ 4 * (1 - τt) ^ 2 * ((d : ℝ) / τt)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hinner : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (F γ x) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) *
        (1 - a) ^ 4 * ((1 - τt) ^ 2)⁻¹ * ((d : ℝ) / τt) ^ 5) := by
    intro γ hγ
    have hpt_amgm : ∀ x, ENNReal.ofReal (F γ x) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * lam) * ENNReal.ofReal (E.indicator (fun x ↦
          ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x) +
        ENNReal.ofReal ((1 / 2 : ℝ) * lam⁻¹) *
          ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun _ _ ↦ by positivity) x)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ E
      · dsimp only [F]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        set u := ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 2
        set v := ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 2
        have hu4 : ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x +
            (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4 = u ^ 2 := by dsimp only [u]; ring
        have hv4 : ‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4 = v ^ 2 := by
          dsimp only [v]; ring
        rw [hu4, hv4]
        have hsq : 0 ≤ (√lam * u - (√lam)⁻¹ * v) ^ 2 := sq_nonneg _
        have hexp : (√lam * u - (√lam)⁻¹ * v) ^ 2 = lam * u ^ 2 - 2 * (u * v) + lam⁻¹ * v ^ 2 := by
          have hs := Real.mul_self_sqrt hlam.le
          have hsi : (√lam)⁻¹ * (√lam)⁻¹ = lam⁻¹ := by rw [← mul_inv, hs]
          have hcr : √lam * (√lam)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam).ne'
          calc (√lam * u - (√lam)⁻¹ * v) ^ 2
              = (√lam * √lam) * u ^ 2 - 2 * ((√lam * (√lam)⁻¹) * (u * v)) +
                  ((√lam)⁻¹ * (√lam)⁻¹) * v ^ 2 := by ring
            _ = lam * u ^ 2 - 2 * (u * v) + lam⁻¹ * v ^ 2 := by rw [hs, hsi, hcr, one_mul]
        linarith
      · dsimp only [F]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; positivity
    obtain ⟨hJ_int, hJ_bd⟩ := hJ4 γ (Set.Ioc_subset_Icc_self hγ)
    have hJ_lint : ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦
          ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x) ∂μ ≤
        ENNReal.ofReal (CJ * ((d : ℝ) / (τt * (1 - τt))) ^ 4) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hJ_int
        (Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)]
      exact ENNReal.ofReal_le_ofReal hJ_bd
    have hJ_aem : AEMeasurable (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * lam) * ENNReal.ofReal
        (E.indicator (fun x ↦ ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x +
          (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x)) μ :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        hJ_int.aestronglyMeasurable.aemeasurable).const_mul _
    calc ∫⁻ x, ENNReal.ofReal (F γ x) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal ((1 / 2 : ℝ) * lam) * ENNReal.ofReal (E.indicator (fun x ↦
            ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x + (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x) +
          ENNReal.ofReal ((1 / 2 : ℝ) * lam⁻¹) *
            ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4)) ∂μ :=
          lintegral_mono hpt_amgm
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * lam) * ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦
            ‖tildeJ P₀ τm (γ • probFlow P₀ τt τm x +
              (1 - γ) • yStarMid P₀ T C₀ C₁ t x)‖ ^ 4) x) ∂μ +
          ENNReal.ofReal ((1 / 2 : ℝ) * lam⁻¹) *
            ∫⁻ x, ENNReal.ofReal (‖yStarMid P₀ T C₀ C₁ t x - probFlow P₀ τt τm x‖ ^ 4) ∂μ := by
          rw [lintegral_add_left' hJ_aem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * lam) *
            ENNReal.ofReal (CJ * ((d : ℝ) / (τt * (1 - τt))) ^ 4) +
          ENNReal.ofReal ((1 / 2 : ℝ) * lam⁻¹) *
            ENNReal.ofReal (4096 * Cu1 * (1 - a) ^ 8 * ((d : ℝ) / τt) ^ 6) :=
          add_le_add (mul_le_mul_right hJ_lint _) (mul_le_mul_right hdisp _)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) *
            (1 - a) ^ 4 * ((1 - τt) ^ 2)⁻¹ * ((d : ℝ) / τt) ^ 5) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [lam]; field_simp [h1a.ne', h1τt.ne', hτt_pos.ne', hd_pos.ne']
  calc ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦ ‖((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
        ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
          u0Expr P₀ τm (probFlow P₀ τt τm x))‖ ^ 2) x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal ((1 - τt) ^ 2 * (1 - a) ^ 2) *
          ∫⁻ γ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (F γ x)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 - τt) ^ 2 * (1 - a) ^ 2) *
          ∫⁻ γ in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (F γ x) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (lintegral_lintegral_swap haem).symm]
    _ ≤ ENNReal.ofReal ((1 - τt) ^ 2 * (1 - a) ^ 2) *
          ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) *
            (1 - a) ^ 4 * ((1 - τt) ^ 2)⁻¹ * ((d : ℝ) / τt) ^ 5) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hinner) _
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [h1τt.ne']

/-- `L²` bound on `Φ_t(X_t) - √((1 - τ_t) / (1 - τ_{t-1})) • φ_t^{\mathrm{acc}}(X_t)` over `E_t`. -/
private lemma integral_discretizationMap_sub_rescaled_varphiAcc_sq_le
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      Integrable ((typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x -
          √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) •
            varphiAcc P₀ T C₀ C₁ t x‖ ^ 2))
        (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
      ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x -
          √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) •
            varphiAcc P₀ T C₀ C₁ t x‖ ^ 2) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      C * (1 - alpha T C₀ C₁ t) ^ 6 * ((d : ℝ) / tau T C₀ C₁ t) ^ 5 := by
  obtain ⟨CJ, hCJ_pos, c_small, hc_pos, hJ4⟩ :=
    integrable_and_integral_tildeJ_interp_pow_four_le (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  obtain ⟨Cu2, hCu2_pos, hu2_mom⟩ := moment_u2Flow_le (k := 2) (by norm_num)
  obtain ⟨Cu1, hCu1_pos, hu1_mom⟩ := moment_u1Flow_le (k := 4) (by norm_num)
  refine ⟨9216 * Cu2 + CJ + 4096 * Cu1, by positivity, c_small, hc_pos,
    fun d T P₀ _ {t} hd hT ht₁ ht₂ hStep4 hSmall ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  rw [forwardLaw_eq_tildeLaw P₀ hT hC₀_pos hC₁ hStep (by omega) ht₂]
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set τp := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t; set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t; set μ := tildeLaw P₀ τt
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1; have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep ht₂)
  have hτp_pos : 0 < τp := tauPrev_pos hT hC₀_pos hC₁ hStep ht₁
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτp_pos.trans hτp_lt_τm, hτm_lt_τt.trans hτt.2⟩
  have hτp : τp ∈ Set.Ioo 0 1 := ⟨hτp_pos, (hτp_lt_τm.trans hτm_lt_τt).trans hτt.2⟩
  let TA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    ((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      (u0Expr P₀ τt x + ((r - τt) / (τm - τt)) • (u0Expr P₀ τm (probFlow P₀ τt τm x) -
        u0Expr P₀ τt x) - u0Expr P₀ r (probFlow P₀ τt r x))
  let TB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    ((1 / 2 : ℝ) * √(1 - τt)) • ∫ r in τt..τp,
      ((r - τt) / (τm - τt)) •
        (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τm (probFlow P₀ τt τm x))
  have hdecomp_all : ∀ x, discretizationMap P₀ T C₀ C₁ t x -
      √((1 - τt) / (1 - τp)) • varphiAcc P₀ T C₀ C₁ t x = TA x + TB x := by
    intro x
    rw [discretizationMap_def, ← smul_sub, Real.sqrt_div h1τt.le, div_eq_mul_inv, mul_smul,
      smul_sub, varphiStar_div_sqrt_eq P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ x,
      varphiAcc_div_sqrt_eq_integral P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ x]
    have hsub_u : Set.uIcc τt τp ⊆ Set.Ioo 0 1 := by
      rw [Set.uIcc_of_ge (hτp_lt_τm.trans hτm_lt_τt).le]
      exact fun s hs ↦ ⟨hτp_pos.trans_le hs.1, hs.2.trans_lt hτt.2⟩
    have hlin_int : ∀ v : EuclideanSpace ℝ (Fin d), IntervalIntegrable
        (fun r : ℝ ↦ ((r - τt) / (τm - τt)) • v) volume τt τp := fun v ↦
      ((by fun_prop : Continuous fun r : ℝ ↦ (r - τt) / (τm - τt)).smul
        continuous_const).intervalIntegrable τt τp
    have hint2 : IntervalIntegrable (fun r ↦ u0Expr P₀ r (probFlow P₀ τt r x)) volume τt τp :=
      ((continuousOn_u0Flow P₀ hτt x).mono hsub_u).intervalIntegrable
    rw [sub_sub_sub_cancel_left, ← smul_sub, smul_smul, mul_comm (√(1 - τt)),
      ← intervalIntegral.integral_sub ((intervalIntegrable_const (μ := volume)).add (hlin_int _))
        hint2]
    dsimp only [TA, TB]
    rw [← smul_add, ← intervalIntegral.integral_add
      (((intervalIntegrable_const (μ := volume)).add (hlin_int _)).sub hint2) (hlin_int _)]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hsplit : u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τt x =
        (u0Expr P₀ τm (probFlow P₀ τt τm x) - u0Expr P₀ τt x) +
        (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τm (probFlow P₀ τt τm x)) := by abel
    rw [hsplit, smul_add]; abel
  have hTA_lint := lintegral_taylorPart_sq_le P₀ hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hd hCu2_pos
    (fun h ↦ hu2_mom d P₀ h)
  have hdisp_lint := lintegral_midDisp_pow_four_le P₀ hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hd hCu1_pos
    (fun h ↦ hu1_mom d P₀ h)
  have hTB_lint := lintegral_midpointPart_sq_le P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ hd hCJ_pos hCu1_pos
    hdisp_lint (hJ4 d T P₀ hT ht₁ ht₂ hStep4 hSmall)
  have hE_meas : MeasurableSet E := measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x -
      √((1 - τt) / (1 - τp)) • varphiAcc P₀ T C₀ C₁ t x‖ ^ 2)
  have hsmul : ∀ (c : ℝ) {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      Continuous g → Continuous (fun x ↦ c • g x) := fun _ _ hg ↦ by fun_prop
  have hu0_t : Continuous (fun x ↦ u0Expr P₀ τt x) :=
    (hsmul ((1 - τt) ^ (-(3 : ℝ) / 2)) (contDiff_tildeScore P₀ hτt).continuous).congr
      fun x ↦ (u0Expr_def P₀ τt x).symm
  have hu0_m : Continuous (fun x ↦ u0Expr P₀ τm x) :=
    (hsmul ((1 - τm) ^ (-(3 : ℝ) / 2)) (contDiff_tildeScore P₀ hτm).continuous).congr
      fun x ↦ (u0Expr_def P₀ τm x).symm
  have hmid_c : Continuous (yStarMid P₀ T C₀ C₁ t) := continuous_yStarMid P₀ hτt
  have hacc_c : Continuous (varphiAcc P₀ T C₀ C₁ t) := by
    have h1 : Continuous (fun x ↦ u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τt x) :=
      (hu0_m.comp hmid_c).sub hu0_t
    have h2 : Continuous (fun x ↦ u0Expr P₀ τt x +
        ((1 / 2 : ℝ) * ((τp - τt) / (τm - τt))) •
          (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τt x)) :=
      hu0_t.add (hsmul _ h1)
    have h3 : Continuous (fun x ↦ √(1 - τp) • ((√(1 - τt))⁻¹ • x -
        ((1 / 2 : ℝ) * (τp - τt)) • (u0Expr P₀ τt x +
          ((1 / 2 : ℝ) * ((τp - τt) / (τm - τt))) •
            (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τt x)))) :=
      hsmul _ ((hsmul _ continuous_id).sub (hsmul _ h2))
    exact h3.congr fun x ↦ (varphiAcc_def P₀ T C₀ C₁ t x).symm
  have hdisc_c : Continuous (discretizationMap P₀ T C₀ C₁ t) :=
    continuous_discretizationMap P₀ hτt hτp
  have hdiff_c : Continuous (fun x ↦ discretizationMap P₀ T C₀ C₁ t x -
      √((1 - τt) / (1 - τp)) • varphiAcc P₀ T C₀ C₁ t x) :=
    hdisc_c.sub (hsmul _ hacc_c)
  have hf_meas : Measurable f := (hdiff_c.norm.pow 2).measurable.indicator hE_meas
  have hTA_meas : Measurable (fun x ↦ ENNReal.ofReal (‖TA x‖ ^ 2)) := by
    have hTB_c : Continuous TB := by
      have hbody : Continuous (fun x ↦
          (((1 / 2 : ℝ) * √(1 - τt)) * ∫ r in τt..τp, (r - τt) / (τm - τt)) •
            (u0Expr P₀ τm (yStarMid P₀ T C₀ C₁ t x) - u0Expr P₀ τm (probFlow P₀ τt τm x))) :=
        hsmul _ ((hu0_m.comp hmid_c).sub
          (hu0_m.comp (contDiff_probFlow P₀ hτt hτm).continuous))
      exact hbody.congr fun x ↦ by
        dsimp only [TB]; rw [intervalIntegral.integral_smul_const, smul_smul]
    have hTA_c : Continuous TA :=
      (hdiff_c.sub hTB_c).congr fun x ↦ by rw [Pi.sub_apply, hdecomp_all x]; abel
    exact ENNReal.measurable_ofReal.comp (hTA_c.norm.pow 2).measurable
  have hcomb : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal ((9216 * Cu2 + CJ + 4096 * Cu1) * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
    have hpt : ∀ x, ENNReal.ofReal (f x) ≤
        2 * ENNReal.ofReal (‖TA x‖ ^ 2) +
          2 * ENNReal.ofReal (E.indicator (fun x ↦ ‖TB x‖ ^ 2) x) := by
      intro x; by_cases hx : x ∈ E
      · have hle : f x ≤ 2 * ‖TA x‖ ^ 2 + 2 * E.indicator (fun x ↦ ‖TB x‖ ^ 2) x := by
          dsimp only [f]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hdecomp_all x]
          nlinarith [norm_add_le (TA x) (TB x), sq_nonneg (‖TA x‖ - ‖TB x‖), norm_nonneg (TA x),
            norm_nonneg (TB x), norm_nonneg (TA x + TB x)]
        refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by rw [Set.indicator_of_mem hx]; positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal 2 = 2 by norm_num]
      · dsimp only [f]; rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact bot_le
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
        ≤ ∫⁻ x, (2 * ENNReal.ofReal (‖TA x‖ ^ 2) +
            2 * ENNReal.ofReal (E.indicator (fun x ↦ ‖TB x‖ ^ 2) x)) ∂μ := lintegral_mono hpt
      _ = 2 * ∫⁻ x, ENNReal.ofReal (‖TA x‖ ^ 2) ∂μ +
            2 * ∫⁻ x, ENNReal.ofReal (E.indicator (fun x ↦ ‖TB x‖ ^ 2) x) ∂μ := by
          rw [lintegral_add_left (hTA_meas.const_mul 2), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * ENNReal.ofReal (4608 * Cu2 * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) +
            2 * ENNReal.ofReal ((1 / 2 : ℝ) * (CJ + 4096 * Cu1) *
              (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) :=
          add_le_add (mul_le_mul_right hTA_lint 2) (mul_le_mul_right hTB_lint 2)
      _ = ENNReal.ofReal ((9216 * Cu2 + CJ + 4096 * Cu1) * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) := by
          rw [← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hint_f : Integrable f μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
    exact hcomb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcomb

private lemma discretizationMap_sub_yStar_of_mem {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₂ : t ≤ T)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) :
    discretizationMap P₀ T C₀ C₁ t x - yStar P₀ T C₀ C₁ C₂ C₃ c_R t x =
      -(1 - alpha T C₀ C₁ t) •
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x) := by
  have h1a : 1 - alpha T C₀ C₁ t ≠ 0 :=
    (sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)).ne'
  have hpsi : (1 - alpha T C₀ C₁ t) • psiMap P₀ T C₀ C₁ t x =
      discretizationMap P₀ T C₀ C₁ t x - x -
        (1 - alpha T C₀ C₁ t) • tildeScore P₀ (tau T C₀ C₁ t) x := by
    rw [psiMap_def, smul_smul, mul_inv_cancel₀ h1a, one_smul]
  have hy := yStar_of_mem_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t hx
  rw [hy, neg_smul, smul_sub, smul_sub, hpsi, smul_add, smul_sub]
  abel

/-- First part of Lemma `lem:outlier` (`eq:psi-Y-star-dist`, `analysis.tex:219`): `L²` bound on
`α_t^{3/2} s_{t-1}^⋆(Y_t^{⋆,mid}) - s_t^⋆(X_t) - Ψ_t(X_t)` over the typical set `E_t`. -/
theorem lemma_outlier_psi_dist
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ (tau T C₀ C₁ t) x -
          psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      C * (1 - alpha T C₀ C₁ t) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5 := by
  obtain ⟨C_u, hCu_pos, c_small, hc_pos, hbd_acc⟩ :=
    integral_discretizationMap_sub_rescaled_varphiAcc_sq_le (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  obtain ⟨C_psi4, hC_psi4_pos, hbd_psi4_all⟩ := integral_psiMap_pow_four_le
  refine ⟨8 * (C_u + √C_psi4), by positivity, c_small, hc_pos,
    fun d T P₀ _ {t} hT ht₁ ht₂ hStep4 hSmall ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set τt := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set τp := tauPrev T C₀ C₁ t
  set a := alpha T C₀ C₁ t; set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep ht₂)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0),
        E.indicator (fun x ↦ ‖a ^ ((3 : ℝ) / 2) •
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
          tildeScore P₀ τt x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x = 0 := fun x ↦ by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Subsingleton.elim (_ - _ - _) (0 : EuclideanSpace ℝ (Fin 0)),
          norm_zero, zero_pow (by norm_num)]
      · exact Set.indicator_of_notMem hx _
    simp_rw [hzero, integral_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1a.le 4))
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (alphaBar_lt_one hT hC₀_pos hC₁ hStep t).le)) 5)
  have hτt : τt ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτt_pos : 0 < τt := hτt.1
  have hτp_pos : 0 < τp := tauPrev_pos hT hC₀_pos hC₁ hStep ht₁
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτp_pos.trans hτp_lt_τm, hτm_lt_τt.trans hτt.2⟩
  have hτp : τp ∈ Set.Ioo 0 1 := ⟨hτp_pos, (hτp_lt_τm.trans hτm_lt_τt).trans hτt.2⟩
  have ha_half : 1 / 2 < a := alpha_gt_half hT hC₀_pos hC₁ hStep t
  have ha_pos : 0 < a := by linarith
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) - tildeScore P₀ τt x
  let d_acc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    discretizationMap P₀ T C₀ C₁ t x - √((1 - τt) / (1 - τp)) • varphiAcc P₀ T C₀ C₁ t x
  let g_acc : EuclideanSpace ℝ (Fin d) → ℝ := E.indicator (fun x ↦ ‖d_acc x‖ ^ 2)
  let g_psi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2
  let g_lhs : EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun x ↦ ‖v x - psiMap P₀ T C₀ C₁ t x‖ ^ 2)
  have hpt : ∀ x, g_lhs x ≤
      (8 * ((1 - a) ^ 2)⁻¹) * g_acc x + (8 * (1 - a) ^ 2) * g_psi x := by
    intro x
    by_cases hx : x ∈ E
    · have h_dy := discretizationMap_sub_yStar_of_mem P₀ hT hC₀_pos hC₁ hStep ht₂ hx
      have h_yv := yStar_sub_rescaled_varphiAcc P₀ hT hC₀_pos hC₁ hStep ht₁ ht₂ hx
      have halg : (1 - a) • (a • (v x - psiMap P₀ T C₀ C₁ t x) -
            (1 - a) • psiMap P₀ T C₀ C₁ t x) = -d_acc x := by
        have hsum : d_acc x = -(1 - a) • (v x - psiMap P₀ T C₀ C₁ t x) + (1 - a) ^ 2 • v x := by
          calc d_acc x
              = (discretizationMap P₀ T C₀ C₁ t x - yStar P₀ T C₀ C₁ C₂ C₃ c_R t x) +
                  (yStar P₀ T C₀ C₁ C₂ C₃ c_R t x -
                    √((1 - τt) / (1 - τp)) • varphiAcc P₀ T C₀ C₁ t x) := by
                dsimp only [d_acc]; abel
            _ = -(1 - a) • (v x - psiMap P₀ T C₀ C₁ t x) + (1 - a) ^ 2 • v x := by
                dsimp only [v]; rw [h_dy, h_yv]
        rw [hsum, sq, mul_smul]
        module
      have ha_smul : a • (v x - psiMap P₀ T C₀ C₁ t x) =
          -(1 - a)⁻¹ • d_acc x + (1 - a) • psiMap P₀ T C₀ C₁ t x := by
        have h1 := congrArg (fun w ↦ (1 - a)⁻¹ • w) halg
        rw [smul_smul, inv_mul_cancel₀ h1a.ne', one_smul, smul_neg, ← neg_smul] at h1
        exact eq_add_of_sub_eq h1
      have hnorm_a : ‖a • (v x - psiMap P₀ T C₀ C₁ t x)‖ ^ 2 ≤
          2 * ((1 - a) ^ 2)⁻¹ * ‖d_acc x‖ ^ 2 +
            2 * (1 - a) ^ 2 * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 := by
        rw [ha_smul]
        have htri := norm_add_le (-(1 - a)⁻¹ • d_acc x) ((1 - a) • psiMap P₀ T C₀ C₁ t x)
        have hn1 : ‖-(1 - a)⁻¹ • d_acc x‖ ^ 2 = ((1 - a) ^ 2)⁻¹ * ‖d_acc x‖ ^ 2 := by
          rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1a.le),
            mul_pow, inv_pow]
        have hn2 : ‖(1 - a) • psiMap P₀ T C₀ C₁ t x‖ ^ 2 =
            (1 - a) ^ 2 * ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg h1a.le, mul_pow]
        have _hsq := sq_nonneg (‖-(1 - a)⁻¹ • d_acc x‖ - ‖(1 - a) • psiMap P₀ T C₀ C₁ t x‖)
        nlinarith [norm_nonneg (-(1 - a)⁻¹ • d_acc x + (1 - a) • psiMap P₀ T C₀ C₁ t x),
          norm_nonneg (-(1 - a)⁻¹ • d_acc x), norm_nonneg ((1 - a) • psiMap P₀ T C₀ C₁ t x)]
      have h4 : ‖v x - psiMap P₀ T C₀ C₁ t x‖ ^ 2 ≤
          4 * ‖a • (v x - psiMap P₀ T C₀ C₁ t x)‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
        have hle : (1 : ℝ) ≤ 4 * a ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖v x - psiMap P₀ T C₀ C₁ t x‖]
      dsimp only [g_lhs, g_acc, g_psi]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      linarith
    · dsimp only [g_lhs, g_acc, g_psi]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_add]
      positivity
  obtain ⟨hint_acc, hbd_acc'⟩ := hbd_acc d T P₀ hd hT ht₁ ht₂ hStep4 hSmall
  obtain ⟨hint_psi4, hbd_psi4⟩ := hbd_psi4_all P₀ hd hT hC₀_pos hC₁ hStep4 ht₁ ht₂
  have hint_psi2 : Integrable g_psi μ := by
    refine ((integrable_const (1 : ℝ)).add hint_psi4).mono'
      ((continuous_psiMap P₀ hτt hτp).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 - 1)]
  have hpsi2_sq : (∫ x, g_psi x ∂μ) ^ 2 ≤ ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ∂μ := by
    have hmem2 : MemLp g_psi 2 μ :=
      (memLp_two_iff_integrable_sq hint_psi2.aestronglyMeasurable).2 (by
        simpa only [Pi.pow_apply, g_psi, ← pow_mul, show 2 * 2 = 4 by norm_num] using hint_psi4)
    have hvar := variance_nonneg g_psi μ
    rw [variance_eq_sub hmem2] at hvar
    have hsq : ∫ x, (g_psi ^ 2) x ∂μ = ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.pow_apply, g_psi]; rw [← pow_mul])
    linarith
  have hpsi2_le : ∫ x, g_psi x ∂μ ≤ √C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / τt) ^ 3 := by
    have h1 := Real.sqrt_le_sqrt (hpsi2_sq.trans hbd_psi4)
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _), ← tau_def T C₀ C₁ t] at h1
    have hsq_eq : (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / τt) ^ 3) ^ 2 =
        C_psi4 * (1 - a) ^ 4 * ((d : ℝ) / τt) ^ 6 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_psi4_pos.le]; ring
    rwa [← hsq_eq, Real.sqrt_sq (by positivity)] at h1
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio_ge1 : (1 : ℝ) ≤ (d : ℝ) / τt := (one_le_div hτt_pos).mpr (hτt.2.le.trans hd_ge)
  have hpsi2_le' : ∫ x, g_psi x ∂μ ≤ √C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / τt) ^ 5 :=
    hpsi2_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio_ge1 (by omega))
      (by positivity))
  have hv_c : Continuous v :=
    (((contDiff_tildeScore P₀ hτm).continuous.comp (continuous_yStarMid P₀ hτt)).const_smul
      (a ^ ((3 : ℝ) / 2))).sub (contDiff_tildeScore P₀ hτt).continuous
  have hg_lhs_meas : Measurable g_lhs :=
    ((hv_c.sub (continuous_psiMap P₀ hτt hτp)).norm.pow 2).measurable.indicator
      (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)
  have hint_rhs : Integrable
      (fun x ↦ (8 * ((1 - a) ^ 2)⁻¹) * g_acc x + (8 * (1 - a) ^ 2) * g_psi x) μ :=
    (hint_acc.const_mul _).add (hint_psi2.const_mul _)
  have hint_lhs : Integrable g_lhs μ :=
    hint_rhs.mono' hg_lhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
      exact hpt x)
  calc ∫ x, g_lhs x ∂μ
      ≤ ∫ x, ((8 * ((1 - a) ^ 2)⁻¹) * g_acc x + (8 * (1 - a) ^ 2) * g_psi x) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (8 * ((1 - a) ^ 2)⁻¹) * ∫ x, g_acc x ∂μ + (8 * (1 - a) ^ 2) * ∫ x, g_psi x ∂μ := by
        rw [integral_add (hint_acc.const_mul _) (hint_psi2.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (8 * ((1 - a) ^ 2)⁻¹) * (C_u * (1 - a) ^ 6 * ((d : ℝ) / τt) ^ 5) +
          (8 * (1 - a) ^ 2) * (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / τt) ^ 5) :=
        add_le_add (mul_le_mul_of_nonneg_left hbd_acc' (by positivity))
          (mul_le_mul_of_nonneg_left hpsi2_le' (by positivity))
    _ = 8 * (C_u + √C_psi4) * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5 := by
        rw [← tau_def T C₀ C₁ t]; dsimp only [τt]; field_simp [h1a.ne', hτt_pos.ne']

/-- `L²` bound on `Φ_t(X_t) - Y_{t-1}^⋆` over the typical set `E_t`
(`eq:psi-Y-star-dist-strong`, `proof-lemma-disc.tex:82`). -/
theorem integral_discretizationMap_sub_yStar_sq_le
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator
        (fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x -
          yStar P₀ T C₀ C₁ C₂ C₃ c_R t x‖ ^ 2) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      C * (1 - alpha T C₀ C₁ t) ^ 6 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5 := by
  obtain ⟨C, hC_pos, c_small, hc_pos, hbd⟩ :=
    lemma_outlier_psi_dist (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  refine ⟨C, hC_pos, c_small, hc_pos,
    fun d T P₀ _ {t} hT ht₁ ht₂ hStep4 hSmall ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  set a := alpha T C₀ C₁ t; set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  have h1a : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep ht₂)
  have hpt : ∀ x, E.indicator (fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x -
      yStar P₀ T C₀ C₁ C₂ C₃ c_R t x‖ ^ 2) x =
      (1 - a) ^ 2 * E.indicator (fun x ↦ ‖a ^ ((3 : ℝ) / 2) •
        tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x := by
    intro x; by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        discretizationMap_sub_yStar_of_mem P₀ hT hC₀_pos hC₁ hStep ht₂ hx,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1a, mul_pow]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  simp_rw [hpt]; rw [integral_const_mul]
  calc (1 - a) ^ 2 * ∫ x, E.indicator (fun x ↦ ‖a ^ ((3 : ℝ) / 2) •
        tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t)
      ≤ (1 - a) ^ 2 * (C * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5) :=
        mul_le_mul_of_nonneg_left (hbd d T P₀ hT ht₁ ht₂ hStep4 hSmall) (sq_nonneg _)
    _ = C * (1 - a) ^ 6 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5 := by ring

end OutlierDistProof

end

end Papers.arxiv_2410_23285
