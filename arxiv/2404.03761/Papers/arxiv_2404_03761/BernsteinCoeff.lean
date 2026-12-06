module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.OrthogonalPoly

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.MetricSpace.EBall

/-!
# Bernstein Polyellipse Legendre Coefficient Decay

Establishes univariate and infinite-dimensional Bernstein polyellipse Legendre coefficient decay
for `(b, 1)`-holomorphic functions in `InHoloClass b`.

## Main declarations

* **Bernstein Legendre decay**: `norm_legendre1D_integral_zero_le`, `norm_legendre1D_integral_le`,
  `norm_legendreCoeff_le_of_inHoloClass`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Section 3.1 (`\label{d:b-eps-holomorphy}`, `\label{def_R_b_e}`) and Sections 4.2–4.4
    (`\label{f_exp}`, `\label{t:best-s-term}`): Bernstein polyellipse Chebyshev–Legendre decay.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

private lemma integrable_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : X → E}
    (hf : Continuous f) : Integrable f μ :=
  have ⟨M, hM⟩ := (isCompact_range hf.norm).bddAbove
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x ↦ hM ⟨x, rfl⟩)

private lemma mem_poly_upd_icc {i : ℕ} {ρ : ℕ → ℝ} (hρ : 1 ≤ ρ i) {z : ℕ → ℂ}
    (hz : z ∈ closedBernsteinPolyellipse ρ) (x : Set.Icc (-1 : ℝ) 1) :
    Function.update z i (x : ℂ) ∈ closedBernsteinPolyellipse ρ :=
  mem_closedBernsteinPolyellipse_iff.mpr fun l ↦ by
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.update_self]; exact ofReal_Icc_subset_closedBernsteinEllipse hρ ⟨x.1, x.2, rfl⟩
    · rw [Function.update_of_ne hl]; exact mem_closedBernsteinPolyellipse_iff.mp hz l

private lemma mem_poly_upd_ell {i : ℕ} {ρ : ℕ → ℝ} {z : ℕ → ℂ}
    (hz : z ∈ closedBernsteinPolyellipse ρ) {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse (ρ i)) :
    Function.update z i w ∈ closedBernsteinPolyellipse ρ :=
  mem_closedBernsteinPolyellipse_iff.mpr fun l ↦ by
    rcases eq_or_ne l i with rfl | hl
    · rw [Function.update_self]; exact bernsteinEllipse_subset_closedBernsteinEllipse (ρ l) hw
    · rw [Function.update_of_ne hl]; exact mem_closedBernsteinPolyellipse_iff.mp hz l

/-! ### 1. Univariate Bernstein Ellipse Legendre Coefficient Decay -/

section UnivariateBernsteinLegendre

private lemma abs_eval_chebyshevT_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    |(Polynomial.Chebyshev.T ℝ j).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _

private lemma complex_eval_chebyshevT_real (x : ℝ) (j : ℕ) :
    (Polynomial.Chebyshev.T ℂ j).eval (x : ℂ) =
      (((Polynomial.Chebyshev.T ℝ j).eval x : ℝ) : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T Complex.ofRealHom j, Polynomial.eval_map]
  simpa using (Polynomial.hom_eval₂ (Polynomial.Chebyshev.T ℝ j) (RingHom.id ℝ)
    Complex.ofRealHom x).symm

private lemma integral_poly_mul_legendre1D_eq_zero {k : ℕ} {P : Polynomial ℝ}
    (hdeg : P.degree < (k : WithBot ℕ)) :
    ∫ x : Set.Icc (-1 : ℝ) 1, P.eval (x : ℝ) * legendre1D k (x : ℝ)
      ∂uniformIntervalMeasure = 0 := by
  suffices h : ∀ (n : ℕ) (P : Polynomial ℝ), P.natDegree < n → P.degree < (k : WithBot ℕ) →
      ∫ x : Set.Icc (-1 : ℝ) 1, P.eval (x : ℝ) * legendre1D k (x : ℝ)
        ∂uniformIntervalMeasure = 0 from h (P.natDegree + 1) P (Nat.lt_succ_self _) hdeg
  intro n; induction n with
  | zero => intro P hn; omega
  | succ n ih =>
    intro P hn hP; by_cases hP0 : P = 0; · simp [hP0]
    by_cases hlt : P.natDegree < n; · exact ih P hlt hP
    have hdk : P.natDegree < k := by rwa [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
    let d := P.natDegree; let Pd := (PaperLib.Polynomial.legendre d).map (algebraMap ℚ ℝ)
    have hPd_deg : Pd.natDegree = d := PaperLib.Polynomial.natDegree_map_legendre d
    have hlc : Pd.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
      have h1 : Pd.eval 1 = 1 := by simp [Pd, Polynomial.eval_map]
      rw [h0, Polynomial.eval_zero] at h1; norm_num at h1
    let α := P.leadingCoeff / Pd.leadingCoeff; let Q := P - Polynomial.C α * Pd
    have hQ_int : ∫ x : Set.Icc (-1 : ℝ) 1, Q.eval (x : ℝ) * legendre1D k (x : ℝ)
        ∂uniformIntervalMeasure = 0 := by
      by_cases hQ0 : Q = 0; · simp [hQ0]
      have hQn : Q.natDegree < n := lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by omega) ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))) fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hQ0 (by
          rw [Polynomial.leadingCoeff, heq, show n = d by omega]
          simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            show P.coeff d = P.leadingCoeff from Polynomial.coeff_natDegree,
            show Pd.coeff d = Pd.leadingCoeff by rw [← hPd_deg, Polynomial.coeff_natDegree]]
          dsimp only [α]; field_simp [hlc]; ring)
      exact ih Q hQn (by rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]; omega)
    have hPd_int : ∫ x : Set.Icc (-1 : ℝ) 1, Pd.eval (x : ℝ) * legendre1D k (x : ℝ)
        ∂uniformIntervalMeasure = 0 := by
      have hsq : Real.sqrt (2 * (d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [show (fun x : Set.Icc (-1 : ℝ) 1 ↦ Pd.eval (x : ℝ) * legendre1D k (x : ℝ)) =
          fun x : Set.Icc (-1 : ℝ) 1 ↦ (Real.sqrt (2 * (d : ℝ) + 1))⁻¹ *
            (legendre1D d (x : ℝ) * legendre1D k (x : ℝ)) from funext fun x ↦ by
              rw [legendre1D_eq_sqrt_mul_eval_map d]; dsimp [Pd]; field_simp,
        integral_const_mul, integral_legendre1D_mul, ite_eq_right hdk.ne, mul_zero]
    have hLc : Continuous fun x : Set.Icc (-1 : ℝ) 1 ↦ legendre1D k (x : ℝ) :=
      (continuous_legendre1D k).comp continuous_subtype_val
    have hiQ : Integrable (fun x : Set.Icc (-1 : ℝ) 1 ↦
        Q.eval (x : ℝ) * legendre1D k (x : ℝ)) uniformIntervalMeasure :=
      integrable_compact ((Q.continuous.comp continuous_subtype_val).mul hLc)
    have hiPd : Integrable (fun x : Set.Icc (-1 : ℝ) 1 ↦
        α * (Pd.eval (x : ℝ) * legendre1D k (x : ℝ))) uniformIntervalMeasure :=
      (integrable_compact ((Pd.continuous.comp continuous_subtype_val).mul hLc)).const_mul α
    calc ∫ x : Set.Icc (-1 : ℝ) 1, P.eval (x : ℝ) * legendre1D k (x : ℝ)
          ∂uniformIntervalMeasure
        = ∫ x : Set.Icc (-1 : ℝ) 1,
            (Q.eval (x : ℝ) * legendre1D k (x : ℝ) +
              α * (Pd.eval (x : ℝ) * legendre1D k (x : ℝ))) ∂uniformIntervalMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp [Q]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
      _ = (∫ x : Set.Icc (-1 : ℝ) 1, Q.eval (x : ℝ) * legendre1D k (x : ℝ)
              ∂uniformIntervalMeasure) +
            ∫ x : Set.Icc (-1 : ℝ) 1, α * (Pd.eval (x : ℝ) * legendre1D k (x : ℝ))
              ∂uniformIntervalMeasure := integral_add hiQ hiPd
      _ = 0 + α * 0 := by rw [hQ_int, integral_const_mul, hPd_int]
      _ = 0 := by ring

private lemma abs_integral_chebyshev_mul_legendre1D_le_one (j k : ℕ) :
    |∫ x : Set.Icc (-1 : ℝ) 1,
        (Polynomial.Chebyshev.T ℝ j).eval (x : ℝ) * legendre1D k (x : ℝ)
        ∂uniformIntervalMeasure| ≤ 1 := by
  let T : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ (Polynomial.Chebyshev.T ℝ j).eval (x : ℝ)
  let L : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ legendre1D k (x : ℝ)
  have hTc : Continuous T := (Polynomial.Chebyshev.T ℝ j).continuous.comp continuous_subtype_val
  have hLc : Continuous L := (continuous_legendre1D k).comp continuous_subtype_val
  have hT2 : ∫ x, ‖T x‖ ^ (2 : ℝ) ∂uniformIntervalMeasure ≤ 1 :=
    (integral_mono (integrable_compact (hTc.norm.rpow_const fun _ ↦ Or.inr zero_le_two))
      (integrable_const (1 : ℝ)) fun x ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        have h1 := abs_eval_chebyshevT_le_one x.2 j; change T x ^ 2 ≤ 1
        nlinarith [abs_le.mp h1]).trans_eq (by simp)
  have hL2 : ∫ x, ‖L x‖ ^ (2 : ℝ) ∂uniformIntervalMeasure = 1 :=
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq])).trans
      (by have h := integral_legendre1D_mul k k; rwa [ite_eq_left rfl] at h)
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    (MemLp.of_bound hTc.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_eval_chebyshevT_le_one x.2 j) :
      MemLp T (ENNReal.ofReal 2) uniformIntervalMeasure)
    (MemLp.of_bound hLc.aestronglyMeasurable (Real.sqrt (2 * (k : ℝ) + 1))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_legendre1D_le k x.2) :
      MemLp L (ENNReal.ofReal 2) uniformIntervalMeasure)
  calc |∫ x, T x * L x ∂uniformIntervalMeasure|
      ≤ ∫ x, |T x * L x| ∂uniformIntervalMeasure := abs_integral_le_integral_abs
    _ = ∫ x, ‖T x‖ * ‖L x‖ ∂uniformIntervalMeasure :=
        integral_congr_ae (Eventually.of_forall fun x ↦ abs_mul _ _)
    _ ≤ (∫ x, ‖T x‖ ^ (2 : ℝ) ∂uniformIntervalMeasure) ^ (1 / 2 : ℝ) *
          (∫ x, ‖L x‖ ^ (2 : ℝ) ∂uniformIntervalMeasure) ^ (1 / 2 : ℝ) := hcs
    _ ≤ 1 ^ (1 / 2 : ℝ) * 1 ^ (1 / 2 : ℝ) := by
        rw [hL2]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ by positivity) hT2 (by norm_num)) (by positivity)
    _ = 1 := by norm_num

/-- Degree-`0` univariate Bernstein ellipse Legendre bound: `‖∫ g(x) ψ_0(x) dϱ(x)‖ ≤ M`. -/
theorem norm_legendre1D_integral_zero_le {ρ M : ℝ} (hρ : 1 < ρ) (_hM : 0 ≤ M) {g : ℂ → ℂ}
    (_hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) :
    ‖∫ x : Set.Icc (-1 : ℝ) 1, g (x : ℂ) * (legendre1D 0 (x : ℝ) : ℂ)
        ∂uniformIntervalMeasure‖ ≤ M := by
  have hb : ∀ x : Set.Icc (-1 : ℝ) 1, ‖g (x : ℂ) * (legendre1D 0 (x : ℝ) : ℂ)‖ ≤ M := fun x ↦ by
    rw [legendre1D_zero, Complex.ofReal_one, mul_one]
    exact hbound (x : ℂ) (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x.1, x.2, rfl⟩)
  simpa using norm_integral_le_of_norm_le_const (C := M) (μ := uniformIntervalMeasure)
    (Eventually.of_forall hb)

private noncomputable def chebLaurentCoeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 0
  else 2 * TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ)

private lemma hasLaurentSeriesOnAnnulus_comp_joukowsky {ρ : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ)) :
    Set.MapsTo Complex.joukowsky
        (Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹)
        (Complex.bernsteinEllipse ρ) ∧
      TauCeti.HasLaurentSeriesOnAnnulus (g ∘ Complex.joukowsky)
        (TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (-n) =
        TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦ by
    refine ⟨lt_of_not_ge (by simpa [Metric.mem_closedBall] using hz.2), ?_⟩
    have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed
    exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1; simp only [norm_zero] at this; linarith [inv_pos.mpr hρ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse ρ) := fun z hz ↦
    Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hser := (hg.comp (Complex.differentiableOn_joukowsky h0_notMem)
    hmaps).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)
    ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ)
  set c := TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (g ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0
      ρ⁻¹ (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hw_b := hA_sub w hw; have hw_pos : 0 < ‖w‖ := (inv_pos.mpr hρ0).trans hw_b.1
    have hwinv : w⁻¹ ∈ A := ⟨by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr
          (show ‖w⁻¹‖ < ρ by rw [norm_inv]; exact (inv_lt_comm₀ hρ0 hw_pos).mp hw_b.1),
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
         exact inv_strictAnti₀ hw_pos hw_b.2⟩
    rw [← show (g ∘ Complex.joukowsky) w⁻¹ = (g ∘ Complex.joukowsky) w by simp,
      ← (Equiv.neg ℤ).hasSum_iff]
    exact (hser.hasSum hwinv).congr_fun fun n ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, inv_zpow, ← zpow_neg,
        smul_eq_mul]
  exact ⟨hmaps, hser, fun n ↦ congr_fun (hser_neg.coeff_unique hser) n⟩

private lemma norm_circleLaurentCoeff_comp_joukowsky_le {ρ M : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) (k : ℕ) :
    ‖TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨hmaps, hser, -⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hg
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlim : Tendsto (fun r : ℝ ↦ M * r ^ (-(k : ℤ))) (𝓝[<] ρ) (𝓝 (M * ρ ^ (-(k : ℤ)))) :=
    Tendsto.const_mul M (((continuousAt_zpow₀ ρ (-(k : ℤ))
      (Or.inl hρ0.ne')).tendsto).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hinv_r : ρ⁻¹ < r := (inv_lt_one_of_one_lt₀ hρ).trans hr1
  have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
  rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)]
  exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hr1).le
    (fun z hz ↦ hbound _ (hmaps (TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt hz))) k

private lemma norm_chebLaurentCoeff_zero_le {ρ M : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) :
    ‖chebLaurentCoeff g 0‖ ≤ M := by
  simpa [chebLaurentCoeff] using norm_circleLaurentCoeff_comp_joukowsky_le hρ hg hbound 0

private lemma norm_chebLaurentCoeff_le {ρ M : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖chebLaurentCoeff g k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  rw [chebLaurentCoeff, ite_eq_right (Nat.pos_iff_ne_zero.mp hk), norm_mul, Complex.norm_ofNat]
  linarith [norm_circleLaurentCoeff_comp_joukowsky_le hρ hg hbound k]

private lemma hasSum_chebLaurentCoeff {ρ : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse ρ) :
    HasSum (fun k : ℕ ↦ (Polynomial.Chebyshev.T ℂ k).eval z * chebLaurentCoeff g k) (g z) := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky hρ hg
  rw [Complex.bernsteinEllipse_def] at hz; obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr (zero_lt_one.trans hρ)).trans hw1).ne'
  have hw_ann : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹ :=
    ⟨by rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr hw2,
      by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hw1⟩
  set c := TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1
  have hneg' : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else w ^ (-(k : ℤ)) • c k)
      (TauCeti.laurentNegPart c 0 w) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact (hser.hasSum_laurentNegPart hw_ann.2).congr_fun fun n ↦ by
      rw [sub_zero, Nat.cast_succ, hc_even ((n : ℤ) + 1)]
  have hcomb := (hser.hasSum_laurentPosPart hw_ann.1).add hneg'
  rw [← hser.eq_laurentPosPart_add_laurentNegPart hw_ann] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [chebLaurentCoeff, c]
  · simp only [hk0, ↓reduceIte, sub_zero, chebLaurentCoeff, c, smul_eq_mul]
    rw [Complex.eval_chebyshevT_joukowsky hw0 (k : ℤ), zpow_natCast]
    ring

/-- Univariate Bernstein ellipse Legendre decay for `k ≥ 1`: if `g` is holomorphic and bounded by
`M` on `Complex.bernsteinEllipse ρ` (`ρ > 1`), then
`‖∫ g(x) ψ_k(x) dϱ(x)‖ ≤ (2 M ρ / (ρ - 1)) ρ^{-k}`. -/
theorem norm_legendre1D_integral_le {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖∫ x : Set.Icc (-1 : ℝ) 1, g (x : ℂ) * (legendre1D k (x : ℝ) : ℂ)
        ∂uniformIntervalMeasure‖ ≤ (2 * M * ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hρ_inv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  let a := chebLaurentCoeff g
  let Ck := max (Real.sqrt (2 * (k : ℝ) + 1)) 1
  let bound : ℕ → ℝ := fun j ↦ Ck * (if j = 0 then M else 2 * M * ρ ^ (-(j : ℤ)))
  have h0 : Summable (fun j : ℕ ↦ if j = 0 then Ck * M else 0) := summable_of_ne_finset_zero
    (s := {0}) fun j hj ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd (Finset.mem_singleton.mpr h0) hj
  have hbound_sum : Summable bound := (((summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le)
    hρ_inv).mul_left (2 * M)).mul_left Ck |>.add h0).of_nonneg_of_le
      (fun j ↦ by dsimp [bound]; split_ifs <;> positivity) fun j ↦ by
        dsimp [bound]; split_ifs with hj
        · subst hj; linarith [show 0 ≤ Ck * (2 * M * (ρ⁻¹) ^ 0) by positivity]
        · rw [zpow_neg, zpow_natCast, ← inv_pow]; linarith
  let term : ℕ → Set.Icc (-1 : ℝ) 1 → ℂ :=
    fun j x ↦ ((Polynomial.Chebyshev.T ℂ j).eval (x : ℂ) * a j) * (legendre1D k (x : ℝ) : ℂ)
  have hterm_le : ∀ j x, ‖term j x‖ ≤ bound j := fun j x ↦ by
    dsimp [term, bound]; rw [norm_mul, norm_mul]
    have hT : ‖(Polynomial.Chebyshev.T ℂ j).eval (x : ℂ)‖ ≤ 1 := by
      rw [complex_eval_chebyshevT_real (x : ℝ) j, Complex.norm_real, Real.norm_eq_abs]
      exact abs_eval_chebyshevT_le_one x.2 j
    have ha' : ‖(Polynomial.Chebyshev.T ℂ j).eval (x : ℂ)‖ * ‖a j‖ ≤
        if j = 0 then M else 2 * M * ρ ^ (-(j : ℤ)) :=
      ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _)).trans (by
        split_ifs with hj
        · exact hj ▸ norm_chebLaurentCoeff_zero_le hρ hg hbound
        · exact norm_chebLaurentCoeff_le hρ hg hbound (Nat.pos_of_ne_zero hj))
    exact (mul_le_mul ha' (by rw [Complex.norm_real, Real.norm_eq_abs]; exact
      (abs_legendre1D_le k x.2).trans (le_max_left _ _)) (norm_nonneg _)
      (by split_ifs <;> positivity)).trans_eq (mul_comm _ _)
  have hint_hs : HasSum (fun j ↦ ∫ x, term j x ∂uniformIntervalMeasure)
      (∫ x, g (x : ℂ) * (legendre1D k (x : ℝ) : ℂ) ∂uniformIntervalMeasure) :=
    hasSum_integral_of_dominated_convergence (fun j _ ↦ bound j)
      (fun j ↦ ((((Polynomial.Chebyshev.T ℂ j).continuous.comp
        (Complex.continuous_ofReal.comp continuous_subtype_val)).mul continuous_const).mul
        (Complex.continuous_ofReal.comp
          ((continuous_legendre1D k).comp continuous_subtype_val))).aestronglyMeasurable)
      (fun j ↦ Eventually.of_forall (hterm_le j)) (Eventually.of_forall fun _ ↦ hbound_sum)
      (integrable_const _) (Eventually.of_forall fun x ↦ by
        simpa only [term] using (hasSum_chebLaurentCoeff hρ hg
          (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x.1, x.2, rfl⟩)).mul_right
          (legendre1D k (x : ℝ) : ℂ))
  have hint_eval : ∀ j, ∫ x, term j x ∂uniformIntervalMeasure =
      a j * ((∫ x : Set.Icc (-1 : ℝ) 1,
        (Polynomial.Chebyshev.T ℝ j).eval (x : ℝ) * legendre1D k (x : ℝ)
        ∂uniformIntervalMeasure : ℝ) : ℂ) := fun j ↦ by
    rw [show (fun x : Set.Icc (-1 : ℝ) 1 ↦ term j x) = fun x : Set.Icc (-1 : ℝ) 1 ↦ a j *
          (((Polynomial.Chebyshev.T ℝ j).eval (x : ℝ) * legendre1D k (x : ℝ) : ℝ) : ℂ) from
        funext fun x ↦ by
          dsimp [term]; rw [complex_eval_chebyshevT_real, Complex.ofReal_mul]; ring,
      integral_const_mul]
    congr 1; exact Complex.ofRealCLM.integral_comp_comm (integrable_compact
      (((Polynomial.Chebyshev.T ℝ j).continuous.comp continuous_subtype_val).mul
        ((continuous_legendre1D k).comp continuous_subtype_val)))
  have hnorm_ge : ∀ m, ‖∫ x, term (m + k) x ∂uniformIntervalMeasure‖ ≤
      (2 * M * ρ ^ (-(k : ℤ))) * (ρ⁻¹) ^ m := fun m ↦ by
    rw [hint_eval (m + k), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖a (m + k)‖ * |∫ x : Set.Icc (-1 : ℝ) 1,
            (Polynomial.Chebyshev.T ℝ (m + k)).eval (x : ℝ) * legendre1D k (x : ℝ)
            ∂uniformIntervalMeasure|
        ≤ (2 * M * ρ ^ (-((m + k : ℕ) : ℤ))) * 1 := mul_le_mul
          (norm_chebLaurentCoeff_le hρ hg hbound (by omega))
          (abs_integral_chebyshev_mul_legendre1D_le_one (m + k) k) (abs_nonneg _) (by positivity)
      _ = (2 * M * ρ ^ (-(k : ℤ))) * (ρ⁻¹) ^ m := by
          rw [mul_one, Nat.cast_add, neg_add, zpow_add₀ hρ0.ne', zpow_neg, zpow_natCast, inv_pow]
          ring
  rw [← hint_hs.tsum_eq, ← hint_hs.summable.sum_add_tsum_nat_add k,
    Finset.sum_eq_zero (fun j hj ↦ by
      rw [hint_eval j, integral_poly_mul_legendre1D_eq_zero
        ((Polynomial.Chebyshev.degree_T ℝ j).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hj))),
        Complex.ofReal_zero, mul_zero]), zero_add]
  have hgeom : Summable (fun m : ℕ ↦ (2 * M * ρ ^ (-(k : ℤ))) * (ρ⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hρ_inv).mul_left _
  calc ‖∑' m : ℕ, ∫ x, term (m + k) x ∂uniformIntervalMeasure‖
      ≤ ∑' m : ℕ, ‖∫ x, term (m + k) x ∂uniformIntervalMeasure‖ :=
        norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_ge)
    _ ≤ ∑' m : ℕ, (2 * M * ρ ^ (-(k : ℤ))) * (ρ⁻¹) ^ m :=
        (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_ge).tsum_le_tsum hnorm_ge hgeom
    _ = (2 * M * ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hρ_inv]
        have hsub : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'; field_simp [hρ0.ne', hsub]

end UnivariateBernsteinLegendre

/-! ### 2. Tensor-Product Bernstein Polyellipse Legendre Coefficient Decay -/

section TensorBernsteinLegendre

private noncomputable def coordLegendreOp (i k : ℕ) (G : (ℕ → ℂ) → ℂ) (z : ℕ → ℂ) : ℂ :=
  ∫ x : Set.Icc (-1 : ℝ) 1, G (Function.update z i (x : ℂ)) * (legendre1D k (x : ℝ) : ℂ)
    ∂uniformIntervalMeasure

private lemma continuousOn_coordLegendreOp {i k : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ j, 1 ≤ ρ j)
    {G : (ℕ → ℂ) → ℂ} (hG_cont : ContinuousOn G (closedBernsteinPolyellipse ρ)) :
    ContinuousOn (coordLegendreOp i k G) (closedBernsteinPolyellipse ρ) := by
  let S := closedBernsteinPolyellipse ρ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBernsteinPolyellipse ρ)
  let H : S × Set.Icc (-1 : ℝ) 1 → ℂ :=
    fun p ↦ G (Function.update p.1.1 i (p.2 : ℂ)) * (legendre1D k (p.2 : ℝ) : ℂ)
  have hH_cont : Continuous H :=
    ((continuousOn_iff_continuous_domRestrict.mp hG_cont).comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).update i
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)))
      fun p ↦ mem_poly_upd_icc (hρ i) p.1.2 p.2)).mul (Complex.continuous_ofReal.comp
        ((continuous_legendre1D k).comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨B, hB⟩ := (isCompact_range hH_cont.norm).bddAbove
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_of_dominated
      (Eventually.of_forall fun z ↦
        (hH_cont.comp (Continuous.prodMk_right z)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ Eventually.of_forall fun x ↦ hB ⟨(z, x), rfl⟩)
      (integrable_const B)
      (Eventually.of_forall fun x ↦ (hH_cont.comp (Continuous.prodMk_left x)).continuousAt))

private lemma differentiableOn_coordLegendreOp {i k j : ℕ} (hij : j ≠ i) {ρ : ℕ → ℝ}
    (hρ : ∀ l, 1 ≤ ρ l) (hρj : 1 < ρ j) {M : ℝ} (hM : 0 ≤ M) {G : (ℕ → ℂ) → ℂ}
    (hG_cont : ContinuousOn G (closedBernsteinPolyellipse ρ))
    (hG_bdd : ∀ z ∈ closedBernsteinPolyellipse ρ, ‖G z‖ ≤ M)
    (hG_hol : ∀ z ∈ closedBernsteinPolyellipse ρ,
      DifferentiableOn ℂ (fun w ↦ G (Function.update z j w)) (Complex.bernsteinEllipse (ρ j)))
    {z : ℕ → ℂ} (hz : z ∈ closedBernsteinPolyellipse ρ) :
    DifferentiableOn ℂ (fun w ↦ coordLegendreOp i k G (Function.update z j w))
      (Complex.bernsteinEllipse (ρ j)) := by
  intro w₀ hw₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Complex.isOpen_bernsteinEllipse hρj) w₀ hw₀
  have hr4 : 0 < r / 4 := by positivity
  have hzx : ∀ x : Set.Icc (-1 : ℝ) 1,
      Function.update z i (x : ℂ) ∈ closedBernsteinPolyellipse ρ :=
    fun x ↦ mem_poly_upd_icc (hρ i) hz x
  let F : ℂ → Set.Icc (-1 : ℝ) 1 → ℂ := fun w x ↦
    G (Function.update (Function.update z i (x : ℂ)) j w) * (legendre1D k (x : ℝ) : ℂ)
  let F' : ℂ → Set.Icc (-1 : ℝ) 1 → ℂ := fun w x ↦
    deriv (fun u ↦ G (Function.update (Function.update z i (x : ℂ)) j u)) w *
      (legendre1D k (x : ℝ) : ℂ)
  let Ck := max (Real.sqrt (2 * (k : ℝ) + 1)) 1
  have hcont_w : ∀ w ∈ Metric.ball w₀ r, Continuous (F w) := fun w hw ↦ by
    rw [show F w = fun x : Set.Icc (-1 : ℝ) 1 ↦
        G (Function.update (Function.update z j w) i (x : ℂ)) * (legendre1D k (x : ℝ) : ℂ) from
      funext fun x ↦ by dsimp [F]; rw [Function.update_comm hij.symm]]
    exact (hG_cont.comp_continuous (continuous_const.update i
        (Complex.continuous_ofReal.comp continuous_subtype_val))
      (mem_poly_upd_icc (hρ i) (mem_poly_upd_ell hz (hball hw)))).mul
      (Complex.continuous_ofReal.comp ((continuous_legendre1D k).comp continuous_subtype_val))
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) uniformIntervalMeasure := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    exact (hcont_w w hw).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w₀) uniformIntervalMeasure := by
    let hseq : ℕ → ℂ := fun n ↦ (((r / 4) / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hh_lim : Tendsto hseq atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
       Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun (n : ℕ) ↦
      ((continuous_const (y := (hseq n)⁻¹)).mul ((hcont_w (w₀ + hseq n) (Metric.mem_ball.mpr (by
        have hpos : 0 < (r / 4) / ((n : ℝ) + 2) := by positivity
        have hle : (r / 4) / ((n : ℝ) + 2) ≤ r / 4 :=
          div_le_self hr4.le (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
        calc dist (w₀ + hseq n) w₀ = ‖hseq n‖ := by rw [dist_eq_norm, add_sub_cancel_left]
          _ = (r / 4) / ((n : ℝ) + 2) := by
              rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
          _ ≤ r / 4 := hle
          _ < r := by linarith))).sub
        (hcont_w w₀ (Metric.mem_ball_self hr)))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hd := ((hG_hol _ (hzx x)).differentiableAt
      ((Complex.isOpen_bernsteinEllipse hρj).mem_nhds hw₀)).hasDerivAt
    exact ((hasDerivAt_iff_tendsto_slope_zero.mp (by
      simpa [F, F'] using hd.mul_const (legendre1D k (x : ℝ) : ℂ))).comp hh_lim).congr
      fun n ↦ by simp [F, smul_eq_mul]
  have hderiv : ∀ x : Set.Icc (-1 : ℝ) 1, ∀ w ∈ Metric.ball w₀ (r / 4),
      HasDerivAt (fun u ↦ F u x) (F' w x) w ∧ ‖F' w x‖ ≤ (M / (r / 4)) * Ck := fun x w hw ↦ by
    have hsub : Metric.closedBall w (r / 4) ⊆ Complex.bernsteinEllipse (ρ j) := fun u hu ↦
      hball (Metric.mem_ball.mpr (by
        linarith [dist_triangle u w w₀, Metric.mem_closedBall.mp hu, Metric.mem_ball.mp hw]))
    have hg_diff := hG_hol _ (hzx x)
    have hca : ‖deriv (fun u ↦ G (Function.update (Function.update z i (x : ℂ)) j u)) w‖ ≤
        M / (r / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4
        ((hg_diff.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
        (fun u hu ↦ hG_bdd _
          (mem_poly_upd_ell (hzx x) (hsub (Metric.sphere_subset_closedBall hu))))
    refine ⟨by simpa [F, F'] using (hg_diff.differentiableAt ((Complex.isOpen_bernsteinEllipse
      hρj).mem_nhds (hsub (Metric.mem_closedBall_self hr4.le)))).hasDerivAt.mul_const _, ?_⟩
    dsimp [F']; rw [norm_mul]
    exact mul_le_mul hca (by rw [Complex.norm_real, Real.norm_eq_abs]; exact
      (abs_legendre1D_le k x.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hr4) hF_meas
    (integrable_compact (hcont_w w₀ (Metric.mem_ball_self hr))) hF'_meas
    (Eventually.of_forall fun x w hw ↦ (hderiv x w hw).2)
    (integrable_const ((M / (r / 4)) * Ck)) (Eventually.of_forall fun x w hw ↦ (hderiv x w hw).1)
  rw [show (fun w ↦ ∫ x, F w x ∂uniformIntervalMeasure) =
      fun w ↦ coordLegendreOp i k G (Function.update z j w) from funext fun w ↦ by
        dsimp [coordLegendreOp, F]; congr 1; ext x; rw [Function.update_comm hij]] at hmain
  exact hmain.2.differentiableAt.differentiableWithinAt

private lemma norm_coordLegendreOp_le {i k : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ l, 1 ≤ ρ l)
    (hρi : k ≠ 0 → 1 < ρ i) {M : ℝ} (hM : 0 ≤ M) {G : (ℕ → ℂ) → ℂ}
    (hG_bdd : ∀ z ∈ closedBernsteinPolyellipse ρ, ‖G z‖ ≤ M)
    (hG_hol : k ≠ 0 → ∀ z ∈ closedBernsteinPolyellipse ρ,
      DifferentiableOn ℂ (fun w ↦ G (Function.update z i w)) (Complex.bernsteinEllipse (ρ i)))
    {z : ℕ → ℂ} (hz : z ∈ closedBernsteinPolyellipse ρ) :
    ‖coordLegendreOp i k G z‖ ≤
      M * (if k = 0 then 1 else (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(k : ℤ))) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, mul_one, coordLegendreOp, legendre1D_zero, Complex.ofReal_one]
    simpa using norm_integral_le_of_norm_le_const (C := M) (μ := uniformIntervalMeasure)
      (Eventually.of_forall fun x ↦ hG_bdd _ (mem_poly_upd_icc (hρ i) hz x))
  · simpa only [hk, ↓reduceIte, coordLegendreOp] using
      (norm_legendre1D_integral_le (hρi hk) hM (hG_hol hk z hz)
        (fun w hw ↦ hG_bdd _ (mem_poly_upd_ell hz hw)) (Nat.pos_of_ne_zero hk)).trans_eq (by ring)

private noncomputable def mergeIdx {d : ℕ} (idx : Fin d ↪ ℕ) (z : ℕ → ℂ)
    (x : Fin d → Set.Icc (-1 : ℝ) 1) (l : ℕ) : ℂ :=
  by classical exact if h : ∃ m : Fin d, idx m = l then (x h.choose : ℂ) else z l

private lemma mergeIdx_mem {d : ℕ} (idx : Fin d ↪ ℕ) {ρ : ℕ → ℝ} (hρ : ∀ l, 1 ≤ ρ l)
    {z : ℕ → ℂ} (hz : z ∈ closedBernsteinPolyellipse ρ) (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    mergeIdx idx z x ∈ closedBernsteinPolyellipse ρ := by
  classical
  refine mem_closedBernsteinPolyellipse_iff.mpr fun l ↦ ?_; dsimp [mergeIdx]; split_ifs with h
  · exact ofReal_Icc_subset_closedBernsteinEllipse (hρ l) ⟨(x h.choose).1, (x h.choose).2, rfl⟩
  · exact mem_closedBernsteinPolyellipse_iff.mp hz l

private lemma continuous_mergeIdx {d : ℕ} (idx : Fin d ↪ ℕ) (z : ℕ → ℂ) :
    Continuous (mergeIdx idx z) := by
  classical
  refine continuous_pi fun l ↦ ?_; by_cases h : ∃ m : Fin d, idx m = l
  · simp only [mergeIdx, dite_eq_left h]
    exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply h.choose))
  · simp only [mergeIdx, dite_eq_right h]; exact continuous_const

private lemma norm_iterated_fin_legendre_le (d : ℕ) (idx : Fin d ↪ ℕ) (ν : ℕ →₀ ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ l, 1 ≤ ρ l) (hρI : ∀ m : Fin d, ν (idx m) ≠ 0 → 1 < ρ (idx m)) {M : ℝ} (hM : 0 ≤ M)
    {G : (ℕ → ℂ) → ℂ} (hG_cont : ContinuousOn G (closedBernsteinPolyellipse ρ))
    (hG_bdd : ∀ z ∈ closedBernsteinPolyellipse ρ, ‖G z‖ ≤ M)
    (hG_hol : ∀ m : Fin d, ν (idx m) ≠ 0 → ∀ z ∈ closedBernsteinPolyellipse ρ,
      DifferentiableOn ℂ (fun w ↦ G (Function.update z (idx m) w))
        (Complex.bernsteinEllipse (ρ (idx m))))
    {z : ℕ → ℂ} (hz : z ∈ closedBernsteinPolyellipse ρ) :
    ‖∫ x : Fin d → Set.Icc (-1 : ℝ) 1, G (mergeIdx idx z x) *
        (∏ m : Fin d, (legendre1D (ν (idx m)) (x m : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin d ↦ uniformIntervalMeasure)‖ ≤
      M * ∏ m : Fin d, (if ν (idx m) = 0 then 1
        else (2 * ρ (idx m) / (ρ (idx m) - 1)) * (ρ (idx m)) ^ (-(ν (idx m) : ℤ))) := by
  induction d generalizing G M z with
  | zero =>
    rw [integral_unique]; simpa [show mergeIdx idx z default = z from funext fun l ↦ by
      classical simp [mergeIdx]] using hG_bdd z hz
  | succ d ih =>
    let a := idx 0
    let idx' : Fin d ↪ ℕ :=
      ⟨fun m ↦ idx m.succ, fun _ _ h ↦ Fin.succ_injective d (idx.injective h)⟩
    have hfac0_nn : 0 ≤ if ν a = 0 then 1
        else (2 * ρ a / (ρ a - 1)) * (ρ a) ^ (-(ν a : ℤ)) := by
      split_ifs with h0; · exact zero_le_one
      · have h1 := hρI 0 h0; have : 0 < ρ a - 1 := sub_pos.mpr h1; have : 0 < ρ a := by linarith
        positivity
    have hstep := ih idx' (fun m ↦ hρI m.succ) (mul_nonneg hM hfac0_nn)
      (continuousOn_coordLegendreOp hρ hG_cont)
      (fun w hw ↦ norm_coordLegendreOp_le hρ (hρI 0) hM hG_bdd (hG_hol 0) hw)
      (fun m hνm w hw ↦ differentiableOn_coordLegendreOp
        (fun h ↦ Fin.succ_ne_zero m (idx.injective h)) hρ (hρI m.succ hνm) hM hG_cont hG_bdd
        (hG_hol m.succ hνm) hw) hz
    let H : Set.Icc (-1 : ℝ) 1 × (Fin d → Set.Icc (-1 : ℝ) 1) → ℂ := fun p ↦
      G (Function.update (mergeIdx idx' z p.2) a (p.1 : ℂ)) *
        ((legendre1D (ν a) (p.1 : ℝ) : ℂ) *
          ∏ m : Fin d, (legendre1D (ν (idx' m)) (p.2 m : ℝ) : ℂ))
    have hH_cont : Continuous H :=
      (hG_cont.comp_continuous (((continuous_mergeIdx idx' z).comp continuous_snd).update a
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
        (fun p ↦ mem_poly_upd_icc (hρ a) (mergeIdx_mem idx' hρ hz p.2) p.1)).mul
        ((Complex.continuous_ofReal.comp
          ((continuous_legendre1D (ν a)).comp (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_finsetProd _ fun m _ ↦ Complex.continuous_ofReal.comp
            ((continuous_legendre1D _).comp
              (continuous_subtype_val.comp ((continuous_apply m).comp continuous_snd)))))
    have hupd_eq : ∀ x : Fin (d + 1) → Set.Icc (-1 : ℝ) 1,
        mergeIdx idx z x = Function.update (mergeIdx idx' z (fun m ↦ x m.succ)) a (x 0 : ℂ) := by
      classical intro x; ext l; by_cases hl : l = a
      · subst hl; rw [Function.update_self]
        have hex : ∃ m, idx m = idx 0 := ⟨0, rfl⟩
        dsimp [mergeIdx]; rw [dite_eq_left hex, idx.injective hex.choose_spec]
      · rw [Function.update_of_ne hl]; dsimp [mergeIdx]; by_cases h1 : ∃ m : Fin d, idx' m = l
        · have h2 : ∃ m : Fin (d + 1), idx m = l := ⟨h1.choose.succ, h1.choose_spec⟩
          rw [dite_eq_left h2, dite_eq_left h1,
            idx.injective (h2.choose_spec.trans h1.choose_spec.symm)]
        · have h2 : ¬ ∃ m : Fin (d + 1), idx m = l := fun ⟨m, hm⟩ ↦
            Fin.cases (fun h ↦ hl h.symm) (fun m' h ↦ h1 ⟨m', h⟩) m hm
          rw [dite_eq_right h2, dite_eq_right h1]
    have hcomp_eq : (fun x : Fin (d + 1) → Set.Icc (-1 : ℝ) 1 ↦
          G (mergeIdx idx z x) * ∏ m : Fin (d + 1), (legendre1D (ν (idx m)) (x m : ℝ) : ℂ)) =
        fun x ↦ H (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Set.Icc (-1 : ℝ) 1) 0 x) := by
      ext x; dsimp [H]; rw [hupd_eq x, Fin.prod_univ_succ]; rfl
    rw [hcomp_eq, (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ uniformIntervalMeasure) 0).integral_comp',
      integral_prod_symm _ (integrable_compact hH_cont)]
    have hinner : ∀ xs : Fin d → Set.Icc (-1 : ℝ) 1,
        ∫ xa : Set.Icc (-1 : ℝ) 1, H (xa, xs) ∂uniformIntervalMeasure =
          coordLegendreOp a (ν a) G (mergeIdx idx' z xs) *
            ∏ m : Fin d, (legendre1D (ν (idx' m)) (xs m : ℝ) : ℂ) := fun xs ↦ by
      rw [show (fun xa : Set.Icc (-1 : ℝ) 1 ↦ H (xa, xs)) = fun xa : Set.Icc (-1 : ℝ) 1 ↦
          (G (Function.update (mergeIdx idx' z xs) a (xa : ℂ)) *
            (legendre1D (ν a) (xa : ℝ) : ℂ)) *
            ∏ m : Fin d, (legendre1D (ν (idx' m)) (xs m : ℝ) : ℂ) from
          funext fun _ ↦ by dsimp [H]; ring, integral_mul_const]; rfl
    simp_rw [hinner]; exact hstep.trans_eq (by rw [Fin.prod_univ_succ, mul_assoc]; rfl)

private lemma norm_legendreCoeff_real_le_of_inHoloClass {b : ℕ → ℝ} (_hb : ∀ j, 0 ≤ b j)
    {f : UnitCubeInf → ℝ} (hf : InHoloClass b f) (ν : ℕ →₀ ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 1 ≤ ρ j) (hρ_supp : ∀ i ∈ ν.support, 1 < ρ i)
    (hsum : Summable (fun j ↦ bernsteinExcess (ρ j) * b j))
    (hle : ∑' j, bernsteinExcess (ρ j) * b j ≤ 1) :
    |legendreCoeff f ν| ≤ ∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ)) := by
  classical
  rcases inHoloClass_real_iff.mp hf with ⟨O, F, _hO, hRO, hhol, hcont, hext, hbdd⟩
  have hpoly_sub : closedBernsteinPolyellipse ρ ⊆ bernsteinRegion b 1 :=
    closedBernsteinPolyellipse_subset_bernsteinRegion hρ hsum hle
  have hF_cont := hcont _ (fun j ↦ isCompact_closedBernsteinEllipse (ρ j)) hpoly_sub
  have hF_bdd : ∀ z ∈ closedBernsteinPolyellipse ρ, ‖F z‖ ≤ 1 := fun z hz ↦ hbdd z (hpoly_sub hz)
  have hF_hol : ∀ i ∈ ν.support, ν i ≠ 0 → ∀ z ∈ closedBernsteinPolyellipse ρ,
      DifferentiableOn ℂ (fun w ↦ F (Function.update z i w)) (Complex.bernsteinEllipse (ρ i)) :=
    fun i _ _ z hz w hw ↦ by
      have hd := hhol (Function.update z i w) (hRO (hpoly_sub (mem_poly_upd_ell hz hw))) i
      rw [Function.update_self] at hd
      have hidem : (fun u ↦ F (Function.update (Function.update z i w) i u)) =
          fun u ↦ F (Function.update z i u) := funext fun u ↦ by rw [Function.update_idem]
      rw [hidem] at hd; exact hd.differentiableWithinAt
  let S : Set ℕ := (ν.support : Set ℕ); let d := Fintype.card S
  let eFin : Fin d ≃ S := (Fintype.equivFin S).symm
  let idx : Fin d ↪ ℕ := ⟨fun m ↦ (eFin m).1, fun _ _ h ↦ eFin.injective (Subtype.ext h)⟩
  let splitMap : UnitCubeInf → (S → Set.Icc (-1 : ℝ) 1) × (↥Sᶜ → Set.Icc (-1 : ℝ) 1) :=
    fun y ↦ (S.domRestrict y, Sᶜ.domRestrict y)
  have hmap_split : uniformCubeMeasure.map splitMap =
      (Measure.infinitePi fun _ : S ↦ uniformIntervalMeasure).prod
        (Measure.infinitePi fun _ : ↥Sᶜ ↦ uniformIntervalMeasure) := by
    rw [uniformCubeMeasure_def]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict
      (fun _ : ℕ ↦ uniformIntervalMeasure) disjoint_compl_right
  let mergeCube : (S → Set.Icc (-1 : ℝ) 1) × (↥Sᶜ → Set.Icc (-1 : ℝ) 1) → UnitCubeInf :=
    fun p l ↦ if hl : l ∈ S then p.1 ⟨l, hl⟩ else p.2 ⟨l, hl⟩
  have hmerge_cont : Continuous mergeCube := continuous_pi fun l ↦ by
    by_cases hl : l ∈ S
    · simp only [mergeCube, dite_eq_left hl]
      exact (continuous_apply (⟨l, hl⟩ : S)).comp continuous_fst
    · simp only [mergeCube, dite_eq_right hl]
      exact (continuous_apply (⟨l, hl⟩ : ↥Sᶜ)).comp continuous_snd
  let H : (S → Set.Icc (-1 : ℝ) 1) × (↥Sᶜ → Set.Icc (-1 : ℝ) 1) → ℂ :=
    fun p ↦ ((legendreMultiCube ν (mergeCube p) * f (mergeCube p) : ℝ) : ℂ)
  have hH_cont : Continuous H := Complex.continuous_ofReal.comp
    (((continuous_legendreMultiCube ν).comp hmerge_cont).mul
      ((continuous_of_inHoloClass hf).comp hmerge_cont))
  have hc_eq : ((legendreCoeff f ν : ℝ) : ℂ) =
      ∫ y : UnitCubeInf, H (splitMap y) ∂uniformCubeMeasure := by
    rw [show (fun y : UnitCubeInf ↦ H (splitMap y)) =
        fun y ↦ ((legendreMultiCube ν y * f y : ℝ) : ℂ) from funext fun y ↦ by
          dsimp [H]; rw [show mergeCube (splitMap y) = y from
            funext fun l ↦ by dsimp [mergeCube, splitMap]; split_ifs <;> rfl],
      legendreCoeff_def]; simp only [smul_eq_mul]
    exact (Complex.ofRealCLM.integral_comp_comm (integrable_compact
      ((continuous_legendreMultiCube ν).mul (continuous_of_inHoloClass hf)))).symm
  rw [show |legendreCoeff f ν| = ‖((legendreCoeff f ν : ℝ) : ℂ)‖ from by
        rw [Complex.norm_real, Real.norm_eq_abs], hc_eq,
    ← integral_map ((Set.measurable_restrict S).prodMk (Set.measurable_restrict Sᶜ)).aemeasurable
      (hmap_split ▸ hH_cont.aestronglyMeasurable), hmap_split,
    integral_prod_symm _ (integrable_compact hH_cont)]
  let Bprod := ∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ))
  have hinner_le : ∀ yc : ↥Sᶜ → Set.Icc (-1 : ℝ) 1, ‖∫ ys : S → Set.Icc (-1 : ℝ) 1, H (ys, yc)
      ∂(Measure.infinitePi fun _ : S ↦ uniformIntervalMeasure)‖ ≤ Bprod := fun yc ↦ by
    let y0 : UnitCubeInf := fun l ↦ if hl : l ∈ S then ⟨0, by norm_num⟩ else yc ⟨l, hl⟩
    let z0 := unitCubeToComplex y0
    have hz0 : z0 ∈ closedBernsteinPolyellipse ρ := mem_closedBernsteinPolyellipse_iff.mpr fun l ↦
      ofReal_Icc_subset_closedBernsteinEllipse (hρ l) ⟨(y0 l).1, (y0 l).2, rfl⟩
    let eMeas : (Fin d → Set.Icc (-1 : ℝ) 1) ≃ᵐ (S → Set.Icc (-1 : ℝ) 1) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ Set.Icc (-1 : ℝ) 1) eFin
    have hmp_fin : MeasurePreserving eMeas (Measure.pi fun _ : Fin d ↦ uniformIntervalMeasure)
        (Measure.infinitePi fun _ : S ↦ uniformIntervalMeasure) := by
      rw [Measure.infinitePi_eq_pi]
      exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : S ↦ uniformIntervalMeasure) eFin
    have hmerge_eq : ∀ x : Fin d → Set.Icc (-1 : ℝ) 1,
        mergeIdx idx z0 x = unitCubeToComplex (mergeCube (eMeas x, yc)) := fun x ↦ by
      ext l; rw [unitCubeToComplex_apply]; dsimp [mergeIdx, mergeCube]
      by_cases hlS : l ∈ S
      · have hex : ∃ m : Fin d, idx m = l := ⟨eFin.symm ⟨l, hlS⟩, congrArg Subtype.val
          (eFin.apply_symm_apply ⟨l, hlS⟩)⟩
        have heq : (⟨l, hlS⟩ : S) = eFin hex.choose := Subtype.ext hex.choose_spec.symm
        rw [dite_eq_left hex, dite_eq_left hlS, heq]
        change ((x hex.choose : ℝ) : ℂ) =
          ((Equiv.piCongrLeft (fun _ ↦ Set.Icc (-1 : ℝ) 1) eFin x (eFin hex.choose) : ℝ) : ℂ)
        rw [Equiv.piCongrLeft_apply_apply]
      · have hnex : ¬ ∃ m : Fin d, idx m = l := fun ⟨m, hm⟩ ↦ hlS (hm ▸ (eFin m).2)
        rw [dite_eq_right hnex, dite_eq_right hlS]; dsimp [z0, y0]; rw [dite_eq_right hlS]
    have hint_eq : (fun x : Fin d → Set.Icc (-1 : ℝ) 1 ↦ H (eMeas x, yc)) =
        fun x ↦ F (mergeIdx idx z0 x) * ∏ m : Fin d, (legendre1D (ν (idx m)) (x m : ℝ) : ℂ) := by
      ext x; dsimp [H]
      rw [hmerge_eq x, hext (mergeCube (eMeas x, yc)), Complex.ofReal_mul, mul_comm]; congr 1
      rw [legendreMultiCube_def, legendreMulti_def, Complex.ofReal_prod,
        ← Finset.prod_coe_sort ν.support]
      change (∏ i : S, (legendre1D (ν i.1) (unitCubeToReal (mergeCube (eMeas x, yc)) i.1) : ℂ)) =
        _
      rw [← eFin.prod_comp]; refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hmS : (eFin m).1 ∈ S := (eFin m).2
      have hm_eq : mergeCube (eMeas x, yc) (eFin m).1 = x m := by
        dsimp [mergeCube]; rw [dite_eq_left hmS]
        change Equiv.piCongrLeft (fun _ ↦ Set.Icc (-1 : ℝ) 1) eFin x (eFin m) = x m
        rw [Equiv.piCongrLeft_apply_apply]
      rw [show idx m = (eFin m).1 from rfl, unitCubeToReal_apply, hm_eq]
    rw [← hmp_fin.integral_comp' (g := fun ys ↦ H (ys, yc))]
    change ‖∫ x : Fin d → Set.Icc (-1 : ℝ) 1, H (eMeas x, yc)
        ∂(Measure.pi fun _ : Fin d ↦ uniformIntervalMeasure)‖ ≤ Bprod
    rw [hint_eq]
    refine (norm_iterated_fin_legendre_le d idx ν hρ (fun m _ ↦ hρ_supp (idx m) (eFin m).2)
      zero_le_one hF_cont hF_bdd (fun m hνm ↦ hF_hol (idx m) (eFin m).2 hνm) hz0).trans_eq ?_
    rw [one_mul]; dsimp [Bprod]; rw [← Finset.prod_coe_sort ν.support]
    change _ = ∏ i : S, (2 * ρ i.1 / (ρ i.1 - 1)) * (ρ i.1) ^ (-(ν i.1 : ℤ))
    rw [← eFin.prod_comp]; exact Finset.prod_congr rfl fun m _ ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finsupp.mem_support_iff.mp (eFin m).2)) ▸ rfl
  simpa [Bprod] using norm_integral_le_of_norm_le_const (C := Bprod)
    (μ := Measure.infinitePi fun _ : ↥Sᶜ ↦ uniformIntervalMeasure)
    (Eventually.of_forall hinner_le)

/-- **Infinite-dimensional Bernstein polyellipse Legendre decay**: for any Banach space `V`,
`b ≥ 0`, `f ∈ InHoloClass b`, and admissible radii `ρ ≥ 1` with `ρ_i > 1` on `ν.support` and
`∑' j, bernsteinExcess (ρ j) * b j ≤ 1`,
`‖legendreCoeff f ν‖ ≤ ∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-ν i)`. -/
theorem norm_legendreCoeff_le_of_inHoloClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {f : UnitCubeInf → V}
    (hf : InHoloClass b f) (ν : ℕ →₀ ℕ) {ρ : ℕ → ℝ} (hρ : ∀ j, 1 ≤ ρ j)
    (hρ_supp : ∀ i ∈ ν.support, 1 < ρ i)
    (hsum : Summable (fun j ↦ bernsteinExcess (ρ j) * b j))
    (hle : ∑' j, bernsteinExcess (ρ j) * b j ≤ 1) :
    ‖legendreCoeff f ν‖ ≤ ∏ i ∈ ν.support, (2 * ρ i / (ρ i - 1)) * (ρ i) ^ (-(ν i : ℤ)) := by
  obtain ⟨ℓ, hℓ_norm, hℓ_app⟩ := exists_dual_vector'' ℝ (legendreCoeff f ν)
  have hℓf_hol : InHoloClass b (fun y ↦ ℓ (f y)) := by
    rcases hf with ⟨O, F, hO, hRO, hhol, hcont, hext, hbdd⟩; let L := ℓ.complexify
    refine ⟨O, fun z ↦ L (F z), hO, hRO, fun z hz j ↦ L.differentiableAt.comp _ (hhol z hz j),
      fun S hS hSR ↦ L.continuous.comp_continuousOn (hcont S hS hSR),
      fun y ↦ by dsimp [L]; rw [hext y, ContinuousLinearMap.complexify_ofReal], fun z hz ↦ ?_⟩
    calc ‖L (F z)‖ ≤ ‖L‖ * ‖F z‖ := L.le_opNorm (F z)
      _ ≤ 1 * ‖F z‖ := mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.norm_complexify ℓ).trans_le hℓ_norm) (norm_nonneg _)
      _ ≤ 1 := by linarith [hbdd z hz]
  have hint : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y) uniformCubeMeasure :=
    integrable_compact ((continuous_legendreMultiCube ν).smul (continuous_of_inHoloClass hf))
  have hℓ_coeff : ℓ (legendreCoeff f ν) = legendreCoeff (fun y ↦ ℓ (f y)) ν := by
    rw [legendreCoeff_def, ← ℓ.integral_comp_comm hint, legendreCoeff_def]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ map_smul ℓ _ _)
  exact (show ‖legendreCoeff f ν‖ ≤ |legendreCoeff (fun y ↦ ℓ (f y)) ν| by
    rw [show ‖legendreCoeff f ν‖ = ℓ (legendreCoeff f ν) from hℓ_app.symm, hℓ_coeff]
    exact le_abs_self _).trans
    (norm_legendreCoeff_real_le_of_inHoloClass hb hℓf_hol ν hρ hρ_supp hsum hle)

end TensorBernsteinLegendre

end Papers.arxiv_2404_03761
