module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans G Feichtinger, "Upcoming Terminology
   in the World of Function Spaces", arXiv:2410.04437, https://arxiv.org/abs/2410.04437v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans G. Feichtinger,
"Upcoming Terminology in the World of Function Spaces", arXiv:2410.04437 (v1),
https://arxiv.org/abs/2410.04437v1.
Original paper copyright (c) 2024 Hans G. Feichtinger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2410_04437/README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.FatouKoethe
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Ball Banach Function Spaces, `0 < p < 1` Singularities, and Definition 3 Witnesses

This module formalizes Section 7 ("Ball Banach Function Spaces") of Hans G. Feichtinger,
*"Upcoming Terminology in the World of Function Spaces"*, `arXiv:2410.04437v1`:

1. **Singularity obstruction on `Lᵖ(ℝ)` for `0 < p < 1`**: for every `0 < p < 1`, there exist a
   measurable `f ∈ Lᵖ(ℝ)` and a nonnegative Schwartz bump function `k : 𝓢(ℝ, ℂ)` with `k 0 = 1`
   such that `x ↦ k x * f x` is not integrable on `ℝ` and `f` is not locally integrable on `ℝ`
   (`Papers.arxiv_2410_04437.exists_memLp_lt_one_not_integrable_schwartz_bump`).
2. **Counterexamples witnessing Definition 3 statement discrepancies**: we formalize the literal
   transposed solidity predicate (`Papers.arxiv_2410_04437.SatisfiesLiteralDebqbfSolidity`)
   and show that no normed space containing `1_{B(0, 1)}` (in particular, `Lᵖ(ℝᵈ)` for
   `1 ≤ p ≤ ∞`) satisfies it, and we construct explicit sequences on `Lᵖ(ℝᵈ)` showing that
   monotone Fatou convergence requires both norm-boundedness and nonnegativity.

## Main declarations

* `Papers.arxiv_2410_04437.exists_memLp_lt_one_not_integrable_schwartz_bump`
* `Papers.arxiv_2410_04437.SatisfiesLiteralDebqbfSolidity`,
  `Papers.arxiv_2410_04437.satisfiesLiteralDebqbfSolidity_def`,
  `Papers.arxiv_2410_04437.satisfiesLiteralDebqbfSolidity_iff`
* `Papers.arxiv_2410_04437.no_space_satisfies_literal_debqbf`,
  `Papers.arxiv_2410_04437.not_literal_debqbf_solidity_lp`,
  `Papers.arxiv_2410_04437.not_unguarded_fatou_lp_of_ne_top`,
  `Papers.arxiv_2410_04437.not_signed_monotone_norm_fatou_lp`

## Source correspondence

* Section 7 (lines 580–629):
  `Papers.arxiv_2410_04437.exists_memLp_lt_one_not_integrable_schwartz_bump`,
  `Papers.arxiv_2410_04437.SatisfiesLiteralDebqbfSolidity`,
  `Papers.arxiv_2410_04437.no_space_satisfies_literal_debqbf`,
  `Papers.arxiv_2410_04437.not_literal_debqbf_solidity_lp`,
  `Papers.arxiv_2410_04437.not_unguarded_fatou_lp_of_ne_top`,
  `Papers.arxiv_2410_04437.not_signed_monotone_norm_fatou_lp`.

## Formalization Notes

In Section 7, Definition 3 (`\label{debqbf}`, lines 606–616 of `arXiv:2410.04437v1`):

1. Clause (ii) (lines 606–608) interchanges `f` and `g` in the conclusion, writing that
   `|f(x)| ≤ |g(x)|` a.e. for `g ∈ X` and `f ∈ M(ℝᵈ)` implies `g ∈ X` and `‖g‖_X ≤ ‖f‖_X` rather
   than `f ∈ X` and `‖f‖_X ≤ ‖g‖_X`. Testing `f = 0` against `g = 1_{B(0, 1)}` shows that no space
   containing `1_{B(0, 1)}` satisfies the printed inequality
   (`Papers.arxiv_2410_04437.no_space_satisfies_literal_debqbf`,
   `Papers.arxiv_2410_04437.not_literal_debqbf_solidity_lp`), while
   `MeasureTheory.IsBallBanachFunctionSpace` uses the intended bound `‖f'‖ ≤ ‖g‖`.
2. Clause (iii) (lines 611–616) states that for `{f_n}` in `X` with `f_n(x) ↑ f(x)` a.e. for
   `f ∈ M(ℝᵈ)`, one has `f ∈ X` and `‖f_n‖_X ↑ ‖f‖_X`, omitting nonnegativity `0 ≤ f_n` a.e. and
   norm-boundedness `sup_n ‖f_n‖_X < ∞` on the finite-norm space `X`. On `Lᵖ(ℝᵈ)` (`d ≥ 1`,
   `1 ≤ p < ∞`), `f_n = 1_{B(0, n + 1)} ≥ 0` increases everywhere to `1 ∉ Lᵖ(ℝᵈ)`
   (`Papers.arxiv_2410_04437.not_unguarded_fatou_lp_of_ne_top`), and
   `g_n = -(n + 1)⁻¹ 1_{B(0, 1)}` increases everywhere to `0` while `‖g_n‖_p` strictly decreases
   (`Papers.arxiv_2410_04437.not_signed_monotone_norm_fatou_lp`). Both hypotheses are included in
   `MeasureTheory.HasSequentialFatouProperty`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.MeasureTheory Measure Set Topology
open scoped ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2410_04437

private lemma nontrivial_euclidean_of_neZero_ball (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simp at h0

/-- Singularity obstruction on `Lᵖ(ℝ)` for `0 < p < 1`: for every `p ∈ (0, 1)`, there exist a
measurable function `f : ℝ → ℂ` and a Schwartz bump function `k : 𝓢(ℝ, ℂ)` with `0 ≤ (k x).re`,
`(k x).im = 0`, and `k 0 = 1` such that `f ∈ Lᵖ(ℝ)`, yet `x ↦ k x * f x` is not integrable on `ℝ`
(so the regular tempered-distribution pairing `∫ k(x) f(x) dx` diverges) and `f` is not locally
integrable on `ℝ`. -/
theorem exists_memLp_lt_one_not_integrable_schwartz_bump {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (f : ℝ → ℂ) (k : 𝓢(ℝ, ℂ)),
      Measurable f ∧
      (∀ x : ℝ, 0 ≤ (k x).re ∧ (k x).im = 0) ∧
      k 0 = 1 ∧
      MemLp f (ENNReal.ofReal p) (volume : Measure ℝ) ∧
      ¬ Integrable (fun x : ℝ ↦ k x * f x) (volume : Measure ℝ) ∧
      ¬ LocallyIntegrable f (volume : Measure ℝ) := by
  let f : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator fun t ↦ ((t⁻¹ : ℝ) : ℂ)
  have hf_meas : Measurable f :=
    (Complex.continuous_ofReal.measurable.comp measurable_inv).indicator measurableSet_Ioo
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_supp : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let k : 𝓢(ℝ, ℂ) := hb_supp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hf_memLp : MemLp f (ENNReal.ofReal p) (volume : Measure ℝ) := by
    have hreal : MemLp (fun t : ℝ ↦ t ^ (-1 : ℝ)) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      TauCeti.memLp_rpow_neg_restrict_Ioo zero_lt_one ENNReal.ofReal_ne_top
        (by rw [one_mul, ENNReal.toReal_ofReal hp0.le]; exact hp1)
    have hinv_complex : MemLp (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hreal.congr_norm
        (Complex.continuous_ofReal.measurable.comp measurable_inv).aestronglyMeasurable <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
          rw [Complex.norm_real, Real.rpow_neg_one]
    exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hinv_complex
  have hf_not_int : ¬ Integrable f (volume : Measure ℝ) := by
    intro hf_int
    have hnorm_int : Integrable (fun t : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ x⁻¹) t)
        (volume : Measure ℝ) :=
      hf_int.norm.congr (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · simp [f, Set.indicator_of_mem ht, abs_of_pos ht.1]
        · simp [f, Set.indicator_of_notMem ht])
    have hIoo_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mp hnorm_int
    have hIoo_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_congr_fun (fun t _ ↦ (Real.rpow_neg_one t).symm) measurableSet_Ioo).mp hIoo_inv
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hIoo_rpow]
  have hprod_eq : (fun x : ℝ ↦ k x * f x) = f := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · have hcb : x ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2.le
      have hkx : k x = 1 := by
        change (b x : ℂ) = 1; rw [b.one_of_mem_closedBall hcb, Complex.ofReal_one]
      rw [hkx, one_mul]
    · simp [f, Set.indicator_of_notMem hx]
  refine ⟨f, k, hf_meas, fun x ↦ ⟨b.nonneg, rfl⟩, ?_, hf_memLp, by rwa [hprod_eq], ?_⟩
  · change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  · intro hloc
    have hIoo : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
      (hloc.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hIoo' : IntegrableOn (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_congr_fun (fun t ht ↦ Set.indicator_of_mem ht _) measurableSet_Ioo).mp hIoo
    exact hf_not_int ((integrable_indicator_iff measurableSet_Ioo).mpr hIoo')

/-- Predicate capturing the literal transposed solidity inequality printed in Section 7: whenever
`f, g : X` satisfy `‖(ι f) x‖ ≤ ‖(ι g) x‖` `μ`-almost everywhere, one has `‖g‖ ≤ ‖f‖`. -/
def SatisfiesLiteralDebqbfSolidity {𝕜 α X : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ι : X →ₗ[𝕜] (α →ₘ[μ] 𝕜)) : Prop :=
  ∀ g f : X, (∀ᵐ x ∂μ, ‖(ι f) x‖ ≤ ‖(ι g) x‖) → ‖g‖ ≤ ‖f‖

theorem satisfiesLiteralDebqbfSolidity_def {𝕜 α X : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (ι : X →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    SatisfiesLiteralDebqbfSolidity ι =
      ∀ g f : X, (∀ᵐ x ∂μ, ‖(ι f) x‖ ≤ ‖(ι g) x‖) → ‖g‖ ≤ ‖f‖ := by rfl

@[simp, grind =]
theorem satisfiesLiteralDebqbfSolidity_iff {𝕜 α X : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (ι : X →ₗ[𝕜] (α →ₘ[μ] 𝕜)) :
    SatisfiesLiteralDebqbfSolidity ι ↔
      ∀ g f : X, (∀ᵐ x ∂μ, ‖(ι f) x‖ ≤ ‖(ι g) x‖) → ‖g‖ ≤ ‖f‖ := by rfl

/-- **No normed space containing `1_{B(0, 1)}` satisfies `SatisfiesLiteralDebqbfSolidity`**:
testing `g = 1_{B(0, 1)}` against `f = 0` forces `‖g‖ ≤ ‖0‖ = 0` and hence `g = 0`, contradicting
`volume (Metric.ball 0 1) > 0`. -/
theorem no_space_satisfies_literal_debqbf (d : ℕ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ι : X →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
    (hball : ∃ e : X, ∀ᵐ y ∂volume,
      (ι e) y = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ)) y) :
    ¬ SatisfiesLiteralDebqbfSolidity ι := by
  intro hlit; obtain ⟨g, hg⟩ := hball
  have hdom0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ‖(ι (0 : X)) x‖ ≤ ‖(ι g) x‖ :=
    by
      rw [map_zero]
      filter_upwards [AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d)) (β := ℂ) (μ := volume)]
        with x hx
      rw [hx, Pi.zero_apply, norm_zero]; exact norm_nonneg _
  have hg0 : g = 0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hlit g 0 hdom0)
  rw [hg0, map_zero] at hg
  have hae_ball : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      (0 : ℂ) = 1 := by
    filter_upwards [ae_restrict_of_ae
        (AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin d)) (β := ℂ) (μ := volume)),
      ae_restrict_of_ae hg, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y h0 hy hyb
    rw [Pi.zero_apply] at h0; rw [← h0, hy, Set.indicator_of_mem hyb]
  have hvol_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_ball
  exact lt_irrefl 0 (hvol_zero ▸ Metric.measure_ball_pos volume 0 zero_lt_one)

/-- On `Lp ℂ p volume` over `EuclideanSpace ℝ (Fin d)` (`1 ≤ p ≤ ∞`), the literal transposed
solidity condition `SatisfiesLiteralDebqbfSolidity` is false, whereas the repaired
`IsBallBanachFunctionSpace` holds. -/
theorem not_literal_debqbf_solidity_lp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ SatisfiesLiteralDebqbfSolidity
        (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) ∧
      IsBallBanachFunctionSpace ℂ volume
        (lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) :=
  ⟨no_space_satisfies_literal_debqbf d (lpToAEEqFunLM ℂ volume p)
      (IsBallBanachFunctionSpace.ball_indicator_mem
        (ι := lpToAEEqFunLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p) 0 1 zero_lt_one),
    inferInstance⟩

/-- **Necessity of norm-boundedness in the Fatou property**: for `d ≥ 1` (`[NeZero d]`) and
`1 ≤ p < ∞`, the nonnegative sequence `f_n = 1_{B(0, n + 1)}` in
`Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` increases pointwise everywhere to the
finite-valued measurable function `1`, yet `1 ∉ Lᵖ(ℝᵈ)` (`¬ MemLp (fun _ ↦ (1 : ℂ)) p volume`). -/
theorem not_unguarded_fatou_lp_of_ne_top (d : ℕ) [NeZero d] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    ∃ (f : ℕ → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ n, (f n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (r n x : ℂ)) ∧
      (∀ x, (∀ n, 0 ≤ r n x) ∧ Monotone (fun n ↦ r n x) ∧
        Tendsto (fun n ↦ r n x) atTop (𝓝 (1 : ℝ))) ∧
      ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) p
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_neZero_ball d
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)
  let f : ℕ → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n ↦
    indicatorConstLp p (s := B n) Metric.isOpen_ball.measurableSet
      (measure_ball_ne_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (n : ℝ) + 1)) (1 : ℂ)
  let r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (B n).indicator fun _ ↦ (1 : ℝ)
  refine ⟨f, r, fun n ↦ ?_, fun x ↦ ⟨fun n ↦ ?_, fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · refine (indicatorConstLp_coeFn (s := B n) (p := p) (hs := Metric.isOpen_ball.measurableSet)
      (hμs := measure_ball_ne_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (n : ℝ) + 1))
      (c := (1 : ℂ))).trans (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B n <;> simp [r, B, hx]
  · by_cases hx : x ∈ B n <;> simp [r, hx]
  · have hsub : B i ⊆ B j :=
      Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
    by_cases hxi : x ∈ B i
    · simp [r, hxi, hsub hxi]
    · by_cases hxj : x ∈ B j <;> simp [r, hxi, hxj]
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hxB : x ∈ B n := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
    simp [r, hxB]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    rw [memLp_const_iff hp0 hp]; push Not
    exact ⟨one_ne_zero,
      (measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin d)))).ge⟩

/-- **Necessity of nonnegativity in the monotone norm conclusion of the Fatou property**: on
`Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` (`1 ≤ p ≤ ∞`), the norm-bounded sequence
`g_n = -((n + 1)⁻¹) • 1_{B(0, 1)}` increases pointwise everywhere to `0`, yet
`StrictAnti (fun n ↦ ‖g_n‖)` holds (so `‖g_n‖` strictly decreases to `0` rather than increasing).
-/
theorem not_signed_monotone_norm_fatou_lp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (g : ℕ → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ n, (g n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (r n x : ℂ)) ∧
      (∀ x, Monotone (fun n ↦ r n x) ∧ Tendsto (fun n ↦ r n x) atTop (𝓝 (0 : ℝ))) ∧
      BddAbove (Set.range fun n ↦ ‖g n‖) ∧
      StrictAnti (fun n ↦ ‖g n‖) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let e₁ : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp p (s := B₁) Metric.isOpen_ball.measurableSet
      (measure_ball_ne_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)) (1 : ℂ)
  have he₁_pos : 0 < ‖e₁‖ := by
    rw [norm_pos_iff]; intro he0
    have he₁_coe : (e₁ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
      rw [he0]; exact Lp.coeFn_zero ℂ p volume
    have hae0 : B₁.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume] 0 :=
      (indicatorConstLp_coeFn (s := B₁) (p := p) (hs := Metric.isOpen_ball.measurableSet)
        (hμs := measure_ball_ne_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
        (c := (1 : ℂ))).symm.trans he₁_coe
    have hae_ball : ∀ᵐ y ∂volume.restrict B₁, (1 : ℂ) = 0 := by
      filter_upwards [ae_restrict_of_ae hae0, ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with y hy hyb
      simpa only [Set.indicator_of_mem hyb, Pi.zero_apply] using hy
    have hvol_pos : 0 < volume B₁ := Metric.measure_ball_pos volume 0 zero_lt_one
    have hvol_zero : volume B₁ = 0 := by
      simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_ball
    exact lt_irrefl 0 (hvol_zero ▸ hvol_pos)
  let c : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹)
  let g : ℕ → Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ (-(c n : ℂ)) • e₁
  let r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ B₁.indicator fun _ ↦ -c n
  have hg_norm (n : ℕ) : ‖g n‖ = c n * ‖e₁‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨g, r, fun n ↦ ?_, fun x ↦ ⟨fun i j hij ↦ ?_, ?_⟩,
    ⟨‖e₁‖, by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [hg_norm]
      exact mul_le_of_le_one_left he₁_pos.le
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩,
    fun i j hij ↦ by
      dsimp only; rw [hg_norm i, hg_norm j]
      exact mul_lt_mul_of_pos_right
        (inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)) he₁_pos⟩
  · filter_upwards [Lp.coeFn_smul (-(c n : ℂ)) e₁,
      indicatorConstLp_coeFn (s := B₁) (p := p) (hs := Metric.isOpen_ball.measurableSet)
        (hμs := measure_ball_ne_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
        (c := (1 : ℂ))] with x hsmul hex
    rw [hsmul, Pi.smul_apply, hex]; by_cases hx : x ∈ B₁ <;> simp [r, c, hx]
  · by_cases hx : x ∈ B₁
    · simp only [r, c, Set.indicator_of_mem hx, neg_le_neg_iff]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    · simp [r, Set.indicator_of_notMem hx]
  · by_cases hx : x ∈ B₁
    · simp only [r, c, Set.indicator_of_mem hx]
      have ht : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact ht.congr fun n ↦ by rw [one_div]
    · simp [r, Set.indicator_of_notMem hx]

end Papers.arxiv_2410_04437
