module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.GeneralizedCesaro
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuity and Compactness of Generalized Cesàro Operators $C_t$ ($t \in [0, 1)$)

This module formalizes Proposition 3.1(ii) and Proposition 3.2 of José Bonet's *Cesàro operators
on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`) under standard
Lean axioms: for every $t \in [0, 1)$, $C_t$ acts continuously and compactly on $H_v^\infty$
and $H_v^0$ for every disc weight $v$, and acts continuously on the inductive-limit space
$VH(\mathbb{D})$.

## Main declarations

* `generalizedCesaroWeightedInftyCLM`, `isCompactOperator_generalizedCesaroWeightedInftyCLM`,
  `generalizedCesaroWeightedZeroCLM`, `isCompactOperator_generalizedCesaroWeightedZeroCLM`:
  continuity and compactness of $C_t$ on $H_v^\infty$ and $H_v^0$ for every disc weight $v$ and
  $t \in [0, 1)$.
* `generalizedCesaroLogCLM`, `toHolomorphicCLM_generalizedCesaroLogCLM`,
  `evalZeroCLM_generalizedCesaroLogCLM`:
  continuity of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for $t \in [0, 1)$.

## Source correspondence

* `main.tex`, Section 3 (lines 461–474):
  Proposition `from ABRrecent` part (ii) and Proposition `continuityCt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Part 1: Continuity and compactness on $H_v^\infty$ and $H_v^0$ for $t \in [0, 1)$ -/

section WeightedContinuityAndCompactness

/-- Lower bound $1 - t \le \lVert 1 - t s z \rVert$ for $t \in [0, 1)$, $s \in [0, 1]$, and
$z \in \mathbb{D}$. -/
theorem one_sub_le_norm_one_sub_mul {t s : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - t ≤ ‖(1 : ℂ) - (t : ℂ) * ((s : ℂ) * z)‖ := by
  have hnorm_ts : ‖(t : ℂ) * ((s : ℂ) * z)‖ = t * (s * ‖z‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hs.1]
  have hts_le : t * (s * ‖z‖) ≤ t := by
    have hsz : s * ‖z‖ ≤ 1 := by
      calc s * ‖z‖ ≤ 1 * 1 := mul_le_mul hs.2 hz.le (norm_nonneg z) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_right ht.1 hsz
  have hsub := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ((s : ℂ) * z))
  rw [norm_one, hnorm_ts] at hsub
  linarith

/-- Pointwise weighted norm estimate for $C_t$ on $H_v^\infty$ for $t \in [0, 1)$:
$v(\lVert z \rVert)\,\lvert (C_t f)(z) \rvert \le (1 - t)^{-1} \lVert f \rVert_v$. -/
theorem memWeightedInfty_generalizedCesaro (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : WeightedHolomorphicInfty v) {z : ℂ} (hz : ‖z‖ < 1) :
    v ‖z‖ * ‖toFunC (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
        f.toHolomorphic) z‖ ≤ (1 - t)⁻¹ * ‖f‖ := by
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hvz_pos : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz⟩
  rw [toFunC_generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic hz]
  have hint : ‖∫ s in (0 : ℝ)..1, toFunC f.toHolomorphic ((s : ℂ) * z) /
        (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤
      ((‖f‖ / v ‖z‖) * (1 - t)⁻¹) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hsz_le : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_icc.1]
      exact mul_le_of_le_one_left (norm_nonneg z) hs_icc.2
    have hnum : ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ ≤ ‖f‖ / v ‖z‖ :=
      WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f (norm_nonneg z) hz hsz_le
    have hden := one_sub_le_norm_one_sub_mul ht hs_icc hz
    rw [norm_div, div_eq_mul_inv]
    exact div_le_div₀ (div_nonneg (norm_nonneg f) hvz_pos.le) hnum ht_pos hden
  rw [sub_zero, abs_one, mul_one] at hint
  calc v ‖z‖ * ‖∫ s in (0 : ℝ)..1, toFunC f.toHolomorphic ((s : ℂ) * z) /
          (1 - (t : ℂ) * ((s : ℂ) * z))‖
      ≤ v ‖z‖ * ((‖f‖ / v ‖z‖) * (1 - t)⁻¹) := mul_le_mul_of_nonneg_left hint hvz_pos.le
    _ = (1 - t)⁻¹ * ‖f‖ := by field_simp [hvz_pos.ne']

/-- Continuous linear action of $C_t$ on $H_v^\infty$ for every disc weight $v$ and
$t \in [0, 1)$. -/
noncomputable def generalizedCesaroWeightedInftyCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    WeightedHolomorphicInfty v →L[ℂ] WeightedHolomorphicInfty v :=
  let toLin : WeightedHolomorphicInfty v →ₗ[ℂ] WeightedHolomorphicInfty v :=
    { toFun := fun f ↦
        ⟨⟨generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic,
          (mem_weightedInftySubmodule_iff v).mpr
            (memWeightedInfty_iff.mpr ⟨(1 - t)⁻¹ * ‖f‖,
              fun _ hz ↦ memWeightedInfty_generalizedCesaro v t ht f hz⟩)⟩⟩
      map_add' := fun f g ↦ WeightedHolomorphicInfty.ext (by
        change generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
            (f + g).toHolomorphic =
          generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic +
            generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) g.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_add, map_add])
      map_smul' := fun c f ↦ WeightedHolomorphicInfty.ext (by
        change generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
            (c • f).toHolomorphic =
          c • generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_smul, map_smul]) }
  LinearMap.mkContinuous toLin (1 - t)⁻¹ fun f ↦
    (WeightedHolomorphicInfty.norm_le_iff).mpr
      fun _ hz ↦ memWeightedInfty_generalizedCesaro v t ht f hz

/-- Compatibility of `generalizedCesaroWeightedInftyCLM` with `generalizedCesaroHolomorphicCLM`
in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toHolomorphic_generalizedCesaroWeightedInftyCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : WeightedHolomorphicInfty v) :
    (generalizedCesaroWeightedInftyCLM v t ht f).toHolomorphic =
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic := rfl

/-- Norm estimate $\lVert C_t f \rVert_v \le (1 - t)^{-1} \lVert f \rVert_v$ on $H_v^\infty$. -/
theorem norm_generalizedCesaroWeightedInftyCLM_le (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : WeightedHolomorphicInfty v) :
    ‖generalizedCesaroWeightedInftyCLM v t ht f‖ ≤ (1 - t)⁻¹ * ‖f‖ :=
  (WeightedHolomorphicInfty.norm_le_iff).mpr
    fun _ hz ↦ memWeightedInfty_generalizedCesaro v t ht f hz

/-- Operator norm estimate $\lVert C_t \rVert_{H_v^\infty \to H_v^\infty} \le (1 - t)^{-1}$. -/
theorem opNorm_generalizedCesaroWeightedInftyCLM_le (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖generalizedCesaroWeightedInftyCLM v t ht‖ ≤ (1 - t)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr ht.2).le)
    (norm_generalizedCesaroWeightedInftyCLM_le v t ht)

private lemma isCompactOperator_of_seqCompact_unitBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F)
    (hseq : ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : F, Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 g)) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    zero_lt_one).mpr ?_
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hx' : ∀ n : ℕ, ∃ y ∈ T '' Metric.closedBall (0 : E) 1,
      dist (x n) y < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy_ball hy_dist using hx'
  choose u hu_mem hu_eq using hy_ball
  obtain ⟨φ, hφ_mono, g, hg⟩ := hseq u fun n ↦ mem_closedBall_zero_iff.mp (hu_mem n)
  have hlim_x : Tendsto (fun k : ℕ ↦ x (φ k)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk
    have h1 : dist (x (φ k)) (T (u (φ k))) < 1 / ((φ k : ℝ) + 1) := by
      rw [hu_eq (φ k)]
      exact hy_dist (φ k)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) < ε / 2 := by
      have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2), one_mul]
      have h_phi : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hK₂_le : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₂
      have h_mul : 2 < (K₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₂
      have h_le : (K₂ : ℝ) * ε ≤ ((φ k : ℝ) + 1) * ε :=
        mul_le_mul_of_nonneg_right
          (hK₂_le.trans (h_phi.trans (le_add_of_nonneg_right one_pos.le))) hε.le
      rw [mul_comm ε _]
      exact h_mul.trans_le h_le
    have h3 : dist (T (u (φ k))) g < ε / 2 := hK₁ k hk₁
    calc dist (x (φ k)) g ≤ dist (x (φ k)) (T (u (φ k))) + dist (T (u (φ k))) g :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans h2) h3
      _ = ε := add_halves ε
  exact ⟨g, isClosed_closure.mem_of_tendsto hlim_x (Eventually.of_forall fun k ↦ hx (φ k)),
    φ, hφ_mono, hlim_x⟩

private lemma norm_generalizedCesaroWeightedInftyCLM_sub_le (v : ℝ → ℝ) [IsDiscWeight v]
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    {f g : WeightedHolomorphicInfty v} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    {δ c₁ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc₁ : 0 ≤ c₁)
    (hin : ∀ w : ℂ, ‖w‖ ≤ 1 - δ →
      ‖toFunC f.toHolomorphic w - toFunC g.toHolomorphic w‖ ≤ c₁) :
    ‖generalizedCesaroWeightedInftyCLM v t ht f -
        generalizedCesaroWeightedInftyCLM v t ht g‖ ≤
      (v 0 * c₁ + 2 * δ) / (1 - t) := by
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hv0 : 0 ≤ v 0 := (IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩).le
  refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
  rw [WeightedHolomorphicInfty.toHolomorphic_sub,
    toHolomorphic_generalizedCesaroWeightedInftyCLM,
    toHolomorphic_generalizedCesaroWeightedInftyCLM, toFunC_sub,
    toFunC_generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic hz,
    toFunC_generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) g.toHolomorphic hz]
  have hcont : ∀ h : HolomorphicOnDisc, ContinuousOn
      (fun s : ℝ ↦ toFunC h ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z))) (Icc (0 : ℝ) 1) :=
    fun h ↦ (differentiableOn_div_one_sub_mul (Ico_subset_Icc_self ht) h).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun s hs ↦ mem_ball_zero_iff.mpr (norm_ofReal_mul_lt_one hs hz)
  have hint_f : IntervalIntegrable
      (fun s : ℝ ↦ toFunC f.toHolomorphic ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z)))
      volume 0 1 :=
    (hcont f.toHolomorphic).intervalIntegrable_of_Icc zero_le_one
  have hint_g : IntervalIntegrable
      (fun s : ℝ ↦ toFunC g.toHolomorphic ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z)))
      volume 0 1 :=
    (hcont g.toHolomorphic).intervalIntegrable_of_Icc zero_le_one
  have hsub_int : (∫ s in (0 : ℝ)..1,
        toFunC f.toHolomorphic ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z))) -
      (∫ s in (0 : ℝ)..1,
        toFunC g.toHolomorphic ((s : ℂ) * z) / (1 - (t : ℂ) * ((s : ℂ) * z))) =
      ∫ s in (0 : ℝ)..1,
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z)) := by
    rw [← intervalIntegral.integral_sub hint_f hint_g]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [sub_div]
  have hcont_diff : ContinuousOn
      (fun s : ℝ ↦ (toFunC f.toHolomorphic ((s : ℂ) * z) -
          toFunC g.toHolomorphic ((s : ℂ) * z)) / (1 - (t : ℂ) * ((s : ℂ) * z)))
      (Icc (0 : ℝ) 1) :=
    (hcont (f.toHolomorphic - g.toHolomorphic)).congr fun s _ ↦ by
      change (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z)) =
        toFunC (f.toHolomorphic - g.toHolomorphic) ((s : ℂ) * z) /
          (1 - (t : ℂ) * ((s : ℂ) * z))
      rw [toFunC_sub]
  have hsplit : (∫ s in (0 : ℝ)..1,
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z))) =
      (∫ s in (0 : ℝ)..(1 - δ),
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z))) +
      (∫ s in (1 - δ)..1,
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_diff.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      ((hcont_diff.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (by linarith))).symm
  have hvz_nonneg : 0 ≤ v ‖z‖ := (IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz⟩).le
  have hvz_le_v0 : v ‖z‖ ≤ v 0 :=
    IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩ ⟨norm_nonneg z, hz⟩ (norm_nonneg z)
  have hpart1 : v ‖z‖ * ‖∫ s in (0 : ℝ)..(1 - δ),
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤ v 0 * c₁ / (1 - t) := by
    have hbd1 : ‖∫ s in (0 : ℝ)..(1 - δ),
          (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
            (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤
        (c₁ / (1 - t)) * |(1 - δ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith)] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hsz_le : ‖(s : ℂ) * z‖ ≤ 1 - δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_right hs.1.le hz.le).trans hs.2
      rw [norm_div]
      exact div_le_div₀ hc₁ (hin _ hsz_le) ht_pos (one_sub_le_norm_one_sub_mul ht hs_icc hz)
    rw [sub_zero, abs_of_nonneg (by linarith)] at hbd1
    have hbd1' : ‖∫ s in (0 : ℝ)..(1 - δ),
          (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
            (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤ c₁ / (1 - t) :=
      hbd1.trans (mul_le_of_le_one_right (div_nonneg hc₁ ht_pos.le) (by linarith))
    calc v ‖z‖ * ‖∫ s in (0 : ℝ)..(1 - δ),
            (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
              (1 - (t : ℂ) * ((s : ℂ) * z))‖
        ≤ v 0 * (c₁ / (1 - t)) := mul_le_mul hvz_le_v0 hbd1' (norm_nonneg _) hv0
      _ = v 0 * c₁ / (1 - t) := by ring
  have hpart2 : v ‖z‖ * ‖∫ s in (1 - δ)..1,
        (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
          (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤ 2 * δ / (1 - t) := by
    have hvz_pos : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz⟩
    have hbd2 : ‖∫ s in (1 - δ)..1,
          (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
            (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤
        ((2 / v ‖z‖) / (1 - t)) * |1 - (1 - δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith)] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨(by linarith : (0 : ℝ) ≤ 1 - δ).trans hs.1.le, hs.2⟩
      have hsz_le : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_icc.1]
        exact mul_le_of_le_one_left (norm_nonneg z) hs_icc.2
      have hnum : ‖toFunC f.toHolomorphic ((s : ℂ) * z) -
          toFunC g.toHolomorphic ((s : ℂ) * z)‖ ≤ 2 / v ‖z‖ := by
        have hf_bd := (WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f
          (norm_nonneg z) hz hsz_le).trans (div_le_div_of_nonneg_right hf hvz_nonneg)
        have hg_bd := (WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le g
          (norm_nonneg z) hz hsz_le).trans (div_le_div_of_nonneg_right hg hvz_nonneg)
        calc ‖toFunC f.toHolomorphic ((s : ℂ) * z) -
              toFunC g.toHolomorphic ((s : ℂ) * z)‖
            ≤ ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ +
                ‖toFunC g.toHolomorphic ((s : ℂ) * z)‖ := norm_sub_le _ _
          _ ≤ 1 / v ‖z‖ + 1 / v ‖z‖ := add_le_add hf_bd hg_bd
          _ = 2 / v ‖z‖ := by ring
      rw [norm_div]
      exact div_le_div₀ (div_nonneg (by norm_num) hvz_nonneg) hnum ht_pos
        (one_sub_le_norm_one_sub_mul ht hs_icc hz)
    rw [show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ0] at hbd2
    calc v ‖z‖ * ‖∫ s in (1 - δ)..1,
            (toFunC f.toHolomorphic ((s : ℂ) * z) - toFunC g.toHolomorphic ((s : ℂ) * z)) /
              (1 - (t : ℂ) * ((s : ℂ) * z))‖
        ≤ v ‖z‖ * (((2 / v ‖z‖) / (1 - t)) * δ) := mul_le_mul_of_nonneg_left hbd2 hvz_nonneg
      _ = 2 * δ / (1 - t) := by field_simp [hvz_pos.ne']
  rw [hsub_int, hsplit]
  calc v ‖z‖ * ‖(∫ s in (0 : ℝ)..(1 - δ), _) + (∫ s in (1 - δ)..1, _)‖
      ≤ v ‖z‖ * (‖∫ s in (0 : ℝ)..(1 - δ), _‖ + ‖∫ s in (1 - δ)..1, _‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hvz_nonneg
    _ = v ‖z‖ * ‖∫ s in (0 : ℝ)..(1 - δ), _‖ + v ‖z‖ * ‖∫ s in (1 - δ)..1, _‖ :=
        mul_add _ _ _
    _ ≤ v 0 * c₁ / (1 - t) + 2 * δ / (1 - t) := add_le_add hpart1 hpart2
    _ = (v 0 * c₁ + 2 * δ) / (1 - t) := (add_div _ _ _).symm

/-- For every disc weight $v$ and every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : H_v^\infty \to H_v^\infty$ is compact. -/
theorem isCompactOperator_generalizedCesaroWeightedInftyCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    IsCompactOperator (generalizedCesaroWeightedInftyCLM v t ht) := by
  refine isCompactOperator_of_seqCompact_unitBall (generalizedCesaroWeightedInftyCLM v t ht)
    fun u hu ↦ ?_
  let _ : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace
  let K : Set HolomorphicOnDisc :=
    closure (WeightedHolomorphicInfty.toHolomorphicCLM v ''
      Metric.closedBall (0 : WeightedHolomorphicInfty v) 1)
  have hK_comp : IsCompact K := isCompact_closure_image_toHolomorphic v 1
  have hu_mem : ∀ n : ℕ, (u n).toHolomorphic ∈ K := fun n ↦
    subset_closure ⟨u n, mem_closedBall_zero_iff.mpr (hu n), rfl⟩
  have _ : FirstCountableTopology HolomorphicOnDisc :=
    isFrechetSpace_holomorphicOnDisc.firstCountableTopology
  obtain ⟨g₀, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hu_mem
  have hT_cauchy : CauchySeq (fun k ↦ generalizedCesaroWeightedInftyCLM v t ht (u (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hv0 : 0 < v 0 := IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩
    let δ : ℝ := min (1 / 2) (ε * (1 - t) / 8)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let K_disc : Set unitDisc := Subtype.val ⁻¹' closedBall (0 : ℂ) (1 - δ)
    have hK_disc_comp : IsCompact K_disc :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
        have him : Subtype.val '' K_disc = closedBall (0 : ℂ) (1 - δ) := by
          ext w
          simp only [mem_image, mem_preimage, K_disc, mem_closedBall_zero_iff]
          exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hz, fun hw ↦
            ⟨⟨w, mem_unitDisc_iff.mpr (hw.trans_lt (by linarith))⟩, hw, rfl⟩⟩
        rw [him]
        exact isCompact_closedBall 0 (1 - δ))
    have h_lim_unif : TendstoUniformlyOn
        (fun k (z : unitDisc) ↦ (u (φ k)).toHolomorphic.val z) g₀.val atTop K_disc := by
      have h_lim_C : Tendsto (fun k ↦ ((u (φ k)).toHolomorphic : C(unitDisc, ℂ))) atTop
          (𝓝 (g₀ : C(unitDisc, ℂ))) :=
        continuous_subtype_val.tendsto g₀ |>.comp hφ_lim
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformly_iff_forall_isCompact] at h_lim_C
      exact h_lim_C K_disc hK_disc_comp
    rw [Metric.tendstoUniformlyOn_iff] at h_lim_unif
    let c₁ : ℝ := ε * (1 - t) / (2 * (v 0 + 1))
    have hc₁ : 0 < c₁ := by positivity
    obtain ⟨N, hN⟩ := (h_lim_unif (c₁ / 2) (half_pos hc₁)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hbd := norm_generalizedCesaroWeightedInftyCLM_sub_le v t ht (hu (φ m)) (hu (φ n))
      hδ0 hδ1 hc₁.le fun w hw ↦ by
        have hw1 : ‖w‖ < 1 := hw.trans_lt (by linarith)
        let w₀ : unitDisc := ⟨w, mem_unitDisc_iff.mpr hw1⟩
        have hw₀_mem : w₀ ∈ K_disc := mem_closedBall_zero_iff.mpr hw
        have hdm := hN m hm w₀ hw₀_mem
        have hdn := hN n hn w₀ hw₀_mem
        have htri := (dist_triangle ((u (φ m)).toHolomorphic.val w₀) (g₀.val w₀)
          ((u (φ n)).toHolomorphic.val w₀)).trans_lt (by
            rw [dist_comm (g₀.val w₀) ((u (φ m)).toHolomorphic.val w₀)] at hdm
            calc dist ((u (φ m)).toHolomorphic.val w₀) (g₀.val w₀) +
                  dist (g₀.val w₀) ((u (φ n)).toHolomorphic.val w₀)
                < c₁ / 2 + c₁ / 2 := add_lt_add hdm hdn
              _ = c₁ := add_halves c₁)
        rw [dist_eq_norm, ← toFunC_apply_coe, ← toFunC_apply_coe] at htri
        exact htri.le
    have h1 : v 0 * c₁ < ε * (1 - t) / 2 := by
      dsimp only [c₁]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hv0, hε, ht_pos]
    have h2 : 2 * δ ≤ ε * (1 - t) / 4 := by
      have := min_le_right (1 / 2 : ℝ) (ε * (1 - t) / 8)
      dsimp only [δ]; linarith
    have hlt_eps : (v 0 * c₁ + 2 * δ) / (1 - t) < ε := by
      rw [div_lt_iff₀ ht_pos]
      linarith
    exact hbd.trans_lt hlt_eps
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  exact ⟨φ, hφ_mono, g, hg⟩

private lemma memWeightedZero_generalizedCesaro_ofPolynomial (v : ℝ → ℝ) [IsDiscWeight v]
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (p : Polynomial ℂ) :
    MemWeightedZero v (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
      (ofPolynomial p)) := by
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image (Polynomial.continuous p).continuousOn.norm
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := (max M 1) / (1 - t)
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hM'_pos : 0 < M' := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) ht_pos
  rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius]
  intro ε hε
  obtain ⟨δ, _, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (IsDiscWeight.tendsto_zero (v := v)) (ε / M') (div_pos hε hM'_pos)
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, hr0, hr1, fun z _ hz1 ↦ ?_⟩
  have hz_dist : dist ‖z‖ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz1), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hvz_lt := hδ hz1 hz_dist
  have hvz : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hvz] at hvz_lt
  have hcp_le : ‖toFunC (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
      (ofPolynomial p)) z‖ ≤ M' := by
    rw [toFunC_generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) (ofPolynomial p) hz1]
    have hint : ‖∫ s in (0 : ℝ)..1, toFunC (ofPolynomial p) ((s : ℂ) * z) /
          (1 - (t : ℂ) * ((s : ℂ) * z))‖ ≤ M' * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hsz1 : ‖(s : ℂ) * z‖ < 1 := norm_ofReal_mul_lt_one hs_icc hz1
      rw [toFunC_ofPolynomial p hsz1, norm_div]
      have hp_bd : ‖p.eval ((s : ℂ) * z)‖ ≤ max M 1 :=
        (hM ⟨_, mem_closedBall_zero_iff.mpr hsz1.le, rfl⟩).trans (le_max_left _ _)
      exact div_le_div₀ (by positivity) hp_bd ht_pos (one_sub_le_norm_one_sub_mul ht hs_icc hz1)
    simpa using hint
  have hnn : 0 ≤ radialWeight v z * ‖toFunC (generalizedCesaroHolomorphicCLM t
      (Ico_subset_Icc_self ht) (ofPolynomial p)) z‖ := mul_nonneg hvz.le (norm_nonneg _)
  rw [abs_of_nonneg hnn, radialWeight_apply]
  calc v ‖z‖ * ‖toFunC (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
        (ofPolynomial p)) z‖
      ≤ v ‖z‖ * M' := mul_le_mul_of_nonneg_left hcp_le hvz.le
    _ < (ε / M') * M' := mul_lt_mul_of_pos_right hvz_lt hM'_pos
    _ = ε := div_mul_cancel₀ ε hM'_pos.ne'

/-- $C_t$ leaves the closed subspace $H_v^0 \subseteq H_v^\infty$ invariant for every disc weight
$v$ and $t \in [0, 1)$. -/
theorem generalizedCesaroWeightedInftyCLM_mem_weightedZero (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) {f : WeightedHolomorphicInfty v} (hf : f ∈ weightedZeroSubmodule v) :
    generalizedCesaroWeightedInftyCLM v t ht f ∈ weightedZeroSubmodule v := by
  have hpre : (Set.range (WeightedHolomorphicInfty.ofPolynomialInfty v)) ⊆
      (generalizedCesaroWeightedInftyCLM v t ht) ⁻¹' (weightedZeroSubmodule v : Set _) := by
    rintro _ ⟨p, rfl⟩
    exact (mem_weightedZeroSubmodule_iff v).mpr
      (memWeightedZero_generalizedCesaro_ofPolynomial v t ht p)
  have hclosed : IsClosed ((generalizedCesaroWeightedInftyCLM v t ht) ⁻¹'
      (weightedZeroSubmodule v : Set (WeightedHolomorphicInfty v))) :=
    (isClosed_weightedZeroSubmodule v).preimage
      (generalizedCesaroWeightedInftyCLM v t ht).continuous
  have hcl := closure_minimal hpre hclosed
  rw [closure_range_ofPolynomialInfty_eq_weightedZero v] at hcl
  exact hcl hf

/-- Continuous linear action of $C_t$ on $H_v^0$ for every disc weight $v$ and
$t \in [0, 1)$. -/
noncomputable def generalizedCesaroWeightedZeroCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    WeightedHolomorphicZero v →L[ℂ] WeightedHolomorphicZero v :=
  ((generalizedCesaroWeightedInftyCLM v t ht).comp
    (weightedZeroSubmodule v).subtypeL).codRestrict (weightedZeroSubmodule v)
    fun f ↦ generalizedCesaroWeightedInftyCLM_mem_weightedZero v t ht f.2

/-- Compatibility of `generalizedCesaroWeightedZeroCLM` with
`generalizedCesaroWeightedInftyCLM`. -/
@[simp, grind =]
theorem toWeightedInfty_generalizedCesaroWeightedZeroCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : WeightedHolomorphicZero v) :
    (generalizedCesaroWeightedZeroCLM v t ht f).1 =
      generalizedCesaroWeightedInftyCLM v t ht f.1 := rfl

/-- Compatibility of `generalizedCesaroWeightedZeroCLM` with `generalizedCesaroHolomorphicCLM` in
$H(\mathbb{D})$. -/
theorem toHolomorphic_generalizedCesaroWeightedZeroCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) (f : WeightedHolomorphicZero v) :
    (generalizedCesaroWeightedZeroCLM v t ht f).1.toHolomorphic =
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.1.toHolomorphic := rfl

/-- For every disc weight $v$ and every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : H_v^0 \to H_v^0$ is compact. -/
theorem isCompactOperator_generalizedCesaroWeightedZeroCLM (v : ℝ → ℝ) [IsDiscWeight v] (t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    IsCompactOperator (generalizedCesaroWeightedZeroCLM v t ht) := by
  refine isCompactOperator_of_seqCompact_unitBall (generalizedCesaroWeightedZeroCLM v t ht)
    fun u hu ↦ ?_
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (isCompactOperator_generalizedCesaroWeightedInftyCLM v t ht).image_closedBall_subset_compact 1
  have hseq_K : ∀ n : ℕ, generalizedCesaroWeightedInftyCLM v t ht (u n).1 ∈ K := fun n ↦
    hK_sub ⟨(u n).1, mem_closedBall_zero_iff.mpr (hu n), rfl⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hseq_K
  have hg_mem : g ∈ (weightedZeroSubmodule v : Set (WeightedHolomorphicInfty v)) :=
    (isClosed_weightedZeroSubmodule v).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ (generalizedCesaroWeightedZeroCLM v t ht (u (φ k))).2)
  refine ⟨φ, hφ_mono, ⟨g, hg_mem⟩, ?_⟩
  exact tendsto_subtype_rng.mpr hφ_lim

end WeightedContinuityAndCompactness

/-! ### Part 2: Continuity of $C_t$ on $VH(\mathbb{D})$ for $t \in [0, 1)$ -/

section ContinuityOnVH

/-- For every $t \in [0, 1)$, the generalized Cesàro operator $C_t$ leaves $VH(\mathbb{D})$
invariant and acts continuously as $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$. -/
noncomputable def generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic :=
  let hmem : ∀ f : LogGrowthHolomorphic,
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic ∈
        logGrowthSubmodule := fun f ↦ by
    obtain ⟨k, hk⟩ := mem_logGrowthSubmodule_iff.mp f.toSubtype.2
    exact mem_logGrowthSubmodule_iff.mpr ⟨k,
      (generalizedCesaroWeightedInftyCLM (logWeight k) t ht ⟨⟨f.toHolomorphic,
        (mem_weightedInftySubmodule_iff (logWeight k)).mpr hk⟩⟩).toSubtype.2⟩
  let toLin : LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic :=
    { toFun := fun f ↦
        ⟨⟨generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic, hmem f⟩⟩
      map_add' := fun f g ↦ LogGrowthHolomorphic.ext (by
        change generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
            (f + g).toHolomorphic =
          generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic +
            generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) g.toHolomorphic
        rw [LogGrowthHolomorphic.toHolomorphic_add, map_add])
      map_smul' := fun c f ↦ LogGrowthHolomorphic.ext (by
        change generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)
            (c • f).toHolomorphic =
          c • generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic
        rw [LogGrowthHolomorphic.toHolomorphic_smul, map_smul]) }
  { toLinearMap := toLin
    cont := (isLBSystem_logGrowth.continuous_linearMap_iff_forall_exists_step
      isLBSystem_logGrowth toLin).mpr fun k ↦
      ⟨k, generalizedCesaroWeightedInftyCLM (logWeight k) t ht,
        LinearMap.ext fun _ ↦ LogGrowthHolomorphic.ext rfl⟩ }

/-- Compatibility of `generalizedCesaroLogCLM` with `generalizedCesaroHolomorphicCLM` in
$H(\mathbb{D})$. -/
@[simp, grind =]
theorem toHolomorphic_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (f : LogGrowthHolomorphic) :
    (generalizedCesaroLogCLM t ht f).toHolomorphic =
      generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht) f.toHolomorphic := rfl

/-- Intertwining of `generalizedCesaroLogCLM` and `generalizedCesaroHolomorphicCLM` via
`LogGrowthHolomorphic.toHolomorphicCLM`. -/
theorem toHolomorphicCLM_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    LogGrowthHolomorphic.toHolomorphicCLM.comp (generalizedCesaroLogCLM t ht) =
      (generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht)).comp
        LogGrowthHolomorphic.toHolomorphicCLM := by
  ext f
  rfl

/-- Evaluation at the origin is preserved by `generalizedCesaroLogCLM`. -/
theorem evalZeroCLM_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (f : LogGrowthHolomorphic) :
    LogGrowthHolomorphic.evalZeroCLM (generalizedCesaroLogCLM t ht f) =
      LogGrowthHolomorphic.evalZeroCLM f := by
  rw [LogGrowthHolomorphic.evalZeroCLM_apply, LogGrowthHolomorphic.evalZeroCLM_apply,
    toHolomorphic_generalizedCesaroLogCLM, toFunC_generalizedCesaroHolomorphicCLM_zero]

/-- Stepwise compatibility of `generalizedCesaroLogCLM` with `logGrowthStepCLM`. -/
theorem generalizedCesaroLogCLM_step (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    (generalizedCesaroLogCLM t ht).comp (logGrowthStepCLM k) =
      (logGrowthStepCLM k).comp (generalizedCesaroWeightedInftyCLM (logWeight k) t ht) := by
  ext f
  rfl

end ContinuityOnVH

end Papers.arxiv_2409_11371
