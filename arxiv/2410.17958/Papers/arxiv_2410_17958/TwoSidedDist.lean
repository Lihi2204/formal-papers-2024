module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2410_17958.BerryEsseen
public import Papers.arxiv_2410_17958.PrelimsHaar
public import Papers.arxiv_2410_17958.TwoSidedMollifier

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Section 6 (Part 3a): Two-Sided Yes/No Distributions, Corollary 36, and Polar Ball Distance

This module formalizes Section 6.2.1 (`sections/two-sided-nonadaptive.tex:133-175`) and the
polar-diameter and Berry–Esseen ball-annulus foundations for Section 6.2.2 of `arXiv:2410.17958`:

* **§6.2.1 Yes/No Distributions & Corollary 36 (`cor:yesconvex`,
  `two-sided-nonadaptive.tex:133-175`)**:
  `TwoSidedSample`, `twoSidedMeasure`, `twoSidedUnitVec`, `twoSidedVec`, `twoSidedSet`, and
  `cor_yesconvex`.
* **Polar-diameter lower bound on exterior of Euclidean balls**:
  `distToConvex_orthAct_symm_preimage`, `distToConvex_compl_ball_ge`, and
  `chiSquared_ball_inner_outer_prob`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Even moments of `gaussianReal 0 1` and standardization of `gaussianReal μ v` -/

private theorem gaussianReal_zero_one_map_sq :
    (gaussianReal 0 1).map (fun t : ℝ ↦ t ^ 2) = TauCeti.Probability.chiSquaredMeasure 1 := by
  have h1 : (stdGaussian (Euc 1)).map
      (fun x : Euc 1 ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫) = gaussianReal 0 1 := by
    rw [stdGaussian_map_inner]
    simp
  have h2 : (stdGaussian (Euc 1)).map (fun x : Euc 1 ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure 1 := by
    rw [TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
    simp
  have hcomp : ((fun t : ℝ ↦ t ^ 2) ∘
      fun x : Euc 1 ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫) =
      fun x : Euc 1 ↦ ‖x‖ ^ 2 := by
    funext x
    rw [Function.comp_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
      one_mul, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  rw [← h1, Measure.map_map (continuous_pow 2).measurable (by fun_prop), hcomp, h2]

theorem integral_pow_even_gaussianReal_zero_one (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * k)) (gaussianReal 0 1) ∧
      ∫ t : ℝ, t ^ (2 * k) ∂gaussianReal 0 1 = ∏ j ∈ range k, (1 + 2 * (j : ℝ)) := by
  have hsq_m : Measurable fun t : ℝ ↦ t ^ 2 := (continuous_pow 2).measurable
  have hfun : (fun t : ℝ ↦ t ^ (2 * k)) = (fun y : ℝ ↦ y ^ (k : ℝ)) ∘ (fun t : ℝ ↦ t ^ 2) := by
    funext t
    rw [Function.comp_apply, Real.rpow_natCast, ← pow_mul]
  have hint_chi : Integrable (fun y : ℝ ↦ y ^ (k : ℝ))
      (TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff one_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint_map : Integrable (fun y : ℝ ↦ y ^ (k : ℝ))
      ((gaussianReal 0 1).map (fun t : ℝ ↦ t ^ 2)) :=
    gaussianReal_zero_one_map_sq.symm ▸ hint_chi
  have hint_g : Integrable (fun t : ℝ ↦ t ^ (2 * k)) (gaussianReal 0 1) := by
    rw [hfun]
    exact (integrable_map_measure hint_map.aestronglyMeasurable hsq_m.aemeasurable).1 hint_map
  refine ⟨hint_g, ?_⟩
  have hval : ∀ t : ℝ, t ^ (2 * k) = (t ^ 2) ^ (k : ℝ) := fun t ↦ by
    rw [Real.rpow_natCast, ← pow_mul]
  simp_rw [hval]
  have him := integral_map hsq_m.aemeasurable hint_map.aestronglyMeasurable
  rw [← him, gaussianReal_zero_one_map_sq,
    TauCeti.Probability.integral_rpow_chiSquaredMeasure one_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hgam : ∀ m : ℕ, 2 ^ (m : ℝ) * Real.Gamma ((1 : ℝ) / 2 + m) / Real.Gamma (1 / 2) =
      ∏ j ∈ range m, (1 + 2 * (j : ℝ)) := fun m ↦ by
    induction m with
    | zero =>
        simp only [Nat.cast_zero, Real.rpow_zero, add_zero, one_mul, Finset.range_zero,
          Finset.prod_empty]
        exact div_self (Real.Gamma_pos_of_pos (by norm_num)).ne'
    | succ m ih =>
        have hm_pos : (0 : ℝ) < 1 / 2 + m := by positivity
        have hstep : (1 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) = (1 / 2 + (m : ℝ)) + 1 := by push_cast; ring
        rw [hstep, Real.Gamma_add_one hm_pos.ne', Finset.prod_range_succ,
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl, Real.rpow_add_one two_ne_zero]
        calc 2 ^ (m : ℝ) * 2 * ((1 / 2 + (m : ℝ)) * Real.Gamma (1 / 2 + (m : ℝ))) /
              Real.Gamma (1 / 2)
            = (2 ^ (m : ℝ) * Real.Gamma (1 / 2 + (m : ℝ)) / Real.Gamma (1 / 2)) *
                (1 + 2 * (m : ℝ)) := by ring
          _ = (∏ j ∈ range m, (1 + 2 * (j : ℝ))) * (1 + 2 * (m : ℝ)) := by rw [ih]
  exact hgam k

theorem integral_sq_sub_mean_gaussianReal (μ : ℝ) :
    ∫ g : ℝ, (g - μ) ^ 2 ∂gaussianReal μ 1 = 1 := by
  have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) μ
  rw [zero_add] at hmap
  have hf_c : Continuous fun g : ℝ ↦ (g - μ) ^ 2 := by fun_prop
  rw [← hmap, integral_map (measurable_add_const μ).aemeasurable hf_c.aestronglyMeasurable]
  simp only [add_sub_cancel_right]
  have h2 := (integral_pow_even_gaussianReal_zero_one 1).2
  simpa using h2

private theorem gaussianReal_real_Iic_eq_stdPhi (M : ℝ) {V : ℝ} (hV : 0 < V) (z : ℝ) :
    (gaussianReal M ⟨V, hV.le⟩).real (Iic z) = stdPhi ((z - M) / √V) := by
  set σ : ℝ := √V
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hV
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) σ
  have hv_eq : gaussianReal (σ * 0) (NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1) =
      gaussianReal 0 ⟨V, hV.le⟩ := by
    congr 1
    · ring
    · ext
      change σ ^ 2 * 1 = V
      rw [mul_one]
      exact Real.sq_sqrt hV.le
  rw [hv_eq] at h1
  have h2 := gaussianReal_map_add_const (μ := 0) (v := ⟨V, hV.le⟩) M
  rw [zero_add] at h2
  rw [← h2, ← h1, Measure.map_map (measurable_add_const M) (measurable_const_mul σ),
    map_measureReal_apply (by fun_prop) measurableSet_Iic, stdPhi_eq_cdf, cdf_eq_real]
  congr 1
  ext t
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic, le_div_iff₀ hσ_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem stdPhi_pos_of_any (x : ℝ) : 0 < stdPhi x := by
  let M : ℝ := max (-x) 2
  have hM2 : (2 : ℝ) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le two_pos hM2
  have hmono : stdPhi (-M) ≤ stdPhi x :=
    (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (by dsimp [M]; linarith [le_max_left (-x) 2])
  have hneg : stdPhi (-M) = 1 - stdPhi M := cdf_gaussianReal_neg one_ne_zero M
  have hlb := gaussian_tail_lower hM_pos
  have hpos_fac : 0 < 1 / M - 1 / M ^ 3 := by
    have hsub_eq : 1 / M - 1 / M ^ 3 = (M ^ 2 - 1) / M ^ 3 := by field_simp
    rw [hsub_eq]
    exact div_pos (by nlinarith) (by positivity)
  have hpos_rhs : 0 < 1 / √(2 * π) * (1 / M - 1 / M ^ 3) * Real.exp (-M ^ 2 / 2) :=
    mul_pos (mul_pos (by positivity) hpos_fac) (Real.exp_pos _)
  linarith

private theorem one_sub_stdPhi_pos_of_any (x : ℝ) : 0 < 1 - stdPhi x := by
  have h := stdPhi_pos_of_any (-x)
  have hneg : stdPhi (-x) = 1 - stdPhi x := cdf_gaussianReal_neg one_ne_zero x
  rwa [hneg] at h

theorem sq_sum_le_card_mul_sum_sq' {m : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
      2 * (m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
        (m : ℝ) * (a i) ^ 2 - (2 * ∑ j : Fin m, a j) * a i + ∑ j : Fin m, (a j) ^ 2 := fun i ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

theorem log_pow_le_rpow_half {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (Real.log x) ^ k ≤ (2 * (k : ℝ)) ^ k * √x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let δ : ℝ := 1 / (2 * (k : ℝ))
  have h1 : δ * Real.log x ≤ x ^ δ := by
    calc δ * Real.log x ≤ δ * Real.log x + 1 := by linarith
      _ ≤ Real.exp (δ * Real.log x) := Real.add_one_le_exp _
      _ = x ^ δ := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have h2 : Real.log x ≤ (2 * (k : ℝ)) * x ^ δ := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hc : (2 * (k : ℝ)) * (δ * Real.log x) = Real.log x := by dsimp [δ]; field_simp
    rwa [hc] at this
  calc (Real.log x) ^ k
      ≤ ((2 * (k : ℝ)) * x ^ δ) ^ k := pow_le_pow_left₀ hlog_nn h2 k
    _ = (2 * (k : ℝ)) ^ k * (x ^ δ) ^ k := mul_pow _ _ k
    _ = (2 * (k : ℝ)) ^ k * √x := by
        congr 1
        rw [← Real.rpow_natCast (x ^ δ) k, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
        congr 1
        dsimp [δ]
        field_simp

/-! ### §6.2.1 Yes/No Distributions and Corollary 36 (`cor:yesconvex`) -/

/-- Sample space `(U, w)` for $\mathcal{D}_{\mathrm{yes}}$ and $\mathcal{D}_{\mathrm{no}}$ on
$\mathbb{R}^n$ (`two-sided-nonadaptive.tex:133-165`). -/
abbrev TwoSidedSample (n : ℕ) : Type :=
  OrthogonalGroup n × (Fin n → ℝ)

/-- Distribution `(haarOrthogonal n).prod (Measure.pi (fun _ ↦ ν))` over `(U, w)`
(`two-sided-nonadaptive.tex:137-160`). -/
@[expose]
noncomputable def twoSidedMeasure (n : ℕ) (ν : Measure ℝ) : Measure (TwoSidedSample n) :=
  (haarOrthogonal n).prod (Measure.pi fun _ : Fin n ↦ ν)

theorem twoSidedMeasure_eq_prod (n : ℕ) (ν : Measure ℝ) :
    twoSidedMeasure n ν = (haarOrthogonal n).prod (Measure.pi fun _ : Fin n ↦ ν) :=
  rfl

instance isProbabilityMeasure_twoSidedMeasure (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (twoSidedMeasure n ν) := by
  dsimp [twoSidedMeasure]
  infer_instance

/-- $j$-th orthonormal column $U e_j \in \mathbb{S}^{n-1}$ of $U \in O(n)$. -/
@[expose]
noncomputable def twoSidedUnitVec {n : ℕ} (U : OrthogonalGroup n) (j : Fin n) : Euc n :=
  orthAct U (EuclideanSpace.single j (1 : ℝ))

theorem twoSidedUnitVec_eq_orthAct {n : ℕ} (U : OrthogonalGroup n) (j : Fin n) :
    twoSidedUnitVec U j = orthAct U (EuclideanSpace.single j (1 : ℝ)) :=
  rfl

/-- $j$-th scaled basis vector $\boldsymbol{a}^{(j)} = \frac{1}{\sqrt{n}} U e_j$ of length
$1 / \sqrt{n}$ (`two-sided-nonadaptive.tex:137`). -/
@[expose]
noncomputable def twoSidedVec {n : ℕ} (U : OrthogonalGroup n) (j : Fin n) : Euc n :=
  (1 / √(n : ℝ)) • twoSidedUnitVec U j

theorem twoSidedVec_eq_smul {n : ℕ} (U : OrthogonalGroup n) (j : Fin n) :
    twoSidedVec U j = (1 / √(n : ℝ)) • twoSidedUnitVec U j :=
  rfl

theorem inner_twoSidedUnitVec_eq {n : ℕ} (U : OrthogonalGroup n) (j : Fin n) (x : Euc n) :
    ⟪twoSidedUnitVec U j, x⟫ = ((orthAct U).symm x).ofLp j := by
  rw [twoSidedUnitVec, ← (orthAct U).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    EuclideanSpace.inner_single_left]
  simp

theorem inner_twoSidedVec_sq {n : ℕ} (hn : 1 ≤ n) (U : OrthogonalGroup n) (j : Fin n) (x : Euc n) :
    ⟪twoSidedVec U j, x⟫ ^ 2 = (((orthAct U).symm x).ofLp j) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [twoSidedVec, real_inner_smul_left, mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le,
    inner_twoSidedUnitVec_eq, one_div_mul_eq_div]

theorem sum_inner_twoSidedUnitVec_sq {n : ℕ} (U : OrthogonalGroup n) (x : Euc n) :
    ∑ j : Fin n, ⟪twoSidedUnitVec U j, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [inner_twoSidedUnitVec_eq]
  have hnorm : ‖(orthAct U).symm x‖ = ‖x‖ := (orthAct U).symm.norm_map x
  rw [← hnorm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Clipped quadratic sublevel set $\boldsymbol{K}(x) = \mathbf{1}[\sum_{j=1}^n w_j
\langle \boldsymbol{a}^{(j)}, x \rangle^2 \le \mu \wedge \mathrm{clip}_C(x) = 1]$
(`two-sided-nonadaptive.tex:144, 165`). -/
@[expose]
noncomputable def twoSidedSet {n : ℕ} (C μ : ℝ) (ω : TwoSidedSample n) : Set (Euc n) :=
  {x : Euc n | (∑ j : Fin n, ω.2 j * ⟪twoSidedVec ω.1 j, x⟫ ^ 2 ≤ μ) ∧ clipBall C x = true}

theorem mem_twoSidedSet_iff {n : ℕ} {C μ : ℝ} {ω : TwoSidedSample n} {x : Euc n} :
    x ∈ twoSidedSet C μ ω ↔
      (∑ j : Fin n, ω.2 j * ⟪twoSidedVec ω.1 j, x⟫ ^ 2 ≤ μ) ∧ clipBall C x = true :=
  Iff.rfl

theorem measurableSet_uncurry_twoSidedSet (n : ℕ) (C μ : ℝ) :
    MeasurableSet {p : TwoSidedSample n × Euc n | p.2 ∈ twoSidedSet C μ p.1} := by
  have hsum_m : Measurable fun p : TwoSidedSample n × Euc n ↦
      ∑ j : Fin n, p.1.2 j * ⟪twoSidedVec p.1.1 j, p.2⟫ ^ 2 := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hw : Continuous fun p : TwoSidedSample n × Euc n ↦ p.1.2 j :=
      (continuous_apply j).comp (continuous_snd.comp continuous_fst)
    have ha : Continuous fun p : TwoSidedSample n × Euc n ↦ twoSidedVec p.1.1 j :=
      (((continuous_orthAct_uncurry n).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_const)).const_smul (1 / √(n : ℝ)))
    have hin : Continuous fun p : TwoSidedSample n × Euc n ↦ ⟪twoSidedVec p.1.1 j, p.2⟫ :=
      (@continuous_inner ℝ (Euc n) _ _ _).comp (ha.prodMk continuous_snd)
    exact (hw.mul (hin.pow 2)).measurable
  have heq : {p : TwoSidedSample n × Euc n | p.2 ∈ twoSidedSet C μ p.1} =
      {p | ∑ j : Fin n, p.1.2 j * ⟪twoSidedVec p.1.1 j, p.2⟫ ^ 2 ≤ μ} ∩
        {p | ‖p.2‖ ≤ √(n : ℝ) + C} := by
    ext p
    simp [twoSidedSet, clipBall_eq_true_iff]
  rw [heq]
  exact (measurableSet_le hsum_m measurable_const).inter
    (measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const)

theorem measurableSet_twoSidedSet {n : ℕ} (C μ : ℝ) (ω : TwoSidedSample n) :
    MeasurableSet (twoSidedSet C μ ω) :=
  (measurableSet_uncurry_twoSidedSet n C μ).preimage (measurable_const.prodMk measurable_id)

/-- **Corollary 36 (`cor:yesconvex`, `two-sided-nonadaptive.tex:171-173`)**:
whenever $u_j \ge 0$ for all $j \in [n]$ (in particular for every draw from
$\mathcal{D}_{\mathrm{yes}}$ since $\mathrm{supp}(\nu_{\mathrm{yes}}) \subset (0, \infty)$),
`twoSidedSet C μ (U, u)` is convex. -/
theorem cor_yesconvex {n : ℕ} (C μ : ℝ) (U : OrthogonalGroup n) {u : Fin n → ℝ}
    (hu : ∀ j : Fin n, 0 ≤ u j) :
    Convex ℝ (twoSidedSet C μ (U, u)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hj_le : ∀ j : Fin n,
        u j * ⟪twoSidedVec U j, a • x + b • y⟫ ^ 2 ≤
          a * (u j * ⟪twoSidedVec U j, x⟫ ^ 2) + b * (u j * ⟪twoSidedVec U j, y⟫ ^ 2) := fun j ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      set sx := ⟪twoSidedVec U j, x⟫
      set sy := ⟪twoSidedVec U j, y⟫
      have hsq_conv : (a * sx + b * sy) ^ 2 ≤ a * sx ^ 2 + b * sy ^ 2 := by
        have hdiff : (a + b) * (a * sx ^ 2 + b * sy ^ 2) - (a * sx + b * sy) ^ 2 =
            a * b * (sx - sy) ^ 2 := by ring
        rw [hab, one_mul] at hdiff
        have hnn_rhs : 0 ≤ a * b * (sx - sy) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsq_conv (hu j)
      linarith [show u j * (a * sx ^ 2 + b * sy ^ 2) = a * (u j * sx ^ 2) + b * (u j * sy ^ 2)
        by ring]
    calc ∑ j : Fin n, u j * ⟪twoSidedVec U j, a • x + b • y⟫ ^ 2
        ≤ ∑ j : Fin n,
            (a * (u j * ⟪twoSidedVec U j, x⟫ ^ 2) + b * (u j * ⟪twoSidedVec U j, y⟫ ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = a * (∑ j : Fin n, u j * ⟪twoSidedVec U j, x⟫ ^ 2) +
            b * (∑ j : Fin n, u j * ⟪twoSidedVec U j, y⟫ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * μ + b * μ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
          (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = μ := by rw [← add_mul, hab, one_mul]
  · have hx2 : ‖x‖ ≤ √(n : ℝ) + C := clipBall_eq_true_iff.1 hx.2
    have hy2 : ‖y‖ ≤ √(n : ℝ) + C := clipBall_eq_true_iff.1 hy.2
    rw [clipBall_eq_true_iff]
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
      _ ≤ a * (√(n : ℝ) + C) + b * (√(n : ℝ) + C) :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
      _ = √(n : ℝ) + C := by rw [← add_mul, hab, one_mul]

/-! ### Polar-Diameter Lower Bound on Exterior of Euclidean Balls -/

theorem distToConvex_orthAct_symm_preimage {n : ℕ} (U : OrthogonalGroup n)
    (K : Set (Euc n)) :
    distToConvex ((orthAct U).symm ⁻¹' K) = distToConvex K := by
  have hmp : MeasurePreserving (orthAct U).symm (gaussianMeasure n) (gaussianMeasure n) := by
    rw [orthAct_symm U]
    exact measurePreserving_orthAct_gaussian U⁻¹
  have hmp_fwd : MeasurePreserving (orthAct U) (gaussianMeasure n) (gaussianMeasure n) :=
    measurePreserving_orthAct_gaussian U
  apply le_antisymm
  · refine le_distToConvex_iff.2 fun L hL ↦ ?_
    have hL' : Convex ℝ ((orthAct U).symm ⁻¹' L) :=
      hL.linear_preimage (orthAct U).symm.toLinearEquiv.toLinearMap
    obtain ⟨M, hMm, hsub, hvol⟩ := exists_measurable_superset_symmDiff K L
    refine (distToConvex_le_of_convex _ hL').trans ?_
    calc gaussianVol (symmDiff ((orthAct U).symm ⁻¹' K) ((orthAct U).symm ⁻¹' L))
        ≤ gaussianVol ((orthAct U).symm ⁻¹' M) :=
          gaussianVol_mono fun x hx ↦ hsub (by simpa [symmDiff] using hx)
      _ = gaussianVol M := hmp.measureReal_preimage hMm.nullMeasurableSet
      _ = gaussianVol (symmDiff K L) := hvol
  · refine le_distToConvex_iff.2 fun L' hL' ↦ ?_
    have hL : Convex ℝ (orthAct U ⁻¹' L') :=
      hL'.linear_preimage (orthAct U).toLinearEquiv.toLinearMap
    obtain ⟨M', hM'm, hsub', hvol'⟩ :=
      exists_measurable_superset_symmDiff ((orthAct U).symm ⁻¹' K) L'
    refine (distToConvex_le_of_convex K hL).trans ?_
    calc gaussianVol (symmDiff K (orthAct U ⁻¹' L'))
        ≤ gaussianVol (orthAct U ⁻¹' M') := gaussianVol_mono fun x hx ↦ hsub' (by
            have h1 : (orthAct U).symm (orthAct U x) = x := (orthAct U).symm_apply_apply x
            rcases hx with ⟨hxK, hxL⟩ | ⟨hxL, hxK⟩
            · exact Or.inl ⟨by simpa only [Set.mem_preimage, h1] using hxK, hxL⟩
            · exact Or.inr ⟨hxL, by simpa only [Set.mem_preimage, h1] using hxK⟩)
      _ = gaussianVol M' := hmp_fwd.measureReal_preimage hM'm.nullMeasurableSet
      _ = gaussianVol (symmDiff ((orthAct U).symm ⁻¹' K) L') := hvol'

/-- Dimension-free polar-diameter lower bound on `distToConvex` of the exterior of any Euclidean
ball $\{y \in \mathbb{R}^m \mid R \le \|y\|\}$ ($m \ge 1$, $R > 0$). -/
theorem distToConvex_compl_ball_ge {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    (1 / 3 : ℝ) * (gaussianMeasure m).real {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < R} *
        (gaussianMeasure m).real {y : Euc m | R < ‖y‖} ≤
      distToConvex {y : Euc m | R ≤ ‖y‖} := by
  let K : Set (Euc m) := {y | R ≤ ‖y‖}
  let Ein : Set (Euc m) := {y | 0 < ‖y‖ ∧ ‖y‖ < R}
  let Eout : Set (Euc m) := {y | R < ‖y‖}
  have hEin_m : MeasurableSet Ein :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hEout_m : MeasurableSet Eout := measurableSet_lt measurable_const measurable_norm
  let e₀ : Euc m := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine le_distToConvex_iff.2 fun L hL ↦ ?_
  obtain ⟨M, hMm, hsubM, hvolM⟩ := exists_measurable_superset_symmDiff K L
  rw [← hvolM]
  have hrot_eq : ∀ {s : ℝ}, s ^ 2 = 1 → ∀ y : Euc m,
      ∫ U : OrthogonalGroup m, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
        ∂haarOrthogonal m =
      ∫ U : OrthogonalGroup m, M.indicator (1 : Euc m → ℝ) (orthAct U y)
        ∂haarOrthogonal m := by
    intro s hs2 y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
      have habs_s : |s| = 1 := by
        have : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs, hs2, one_pow]
        exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).1 this
      let w : Euc m := (s * ‖y‖⁻¹) • y
      have hw_norm : ‖w‖ = 1 := by
        simp [w, norm_smul, habs_s, inv_mul_cancel₀ hny.ne']
      obtain ⟨R₀, hR₀⟩ := exists_orthAct_unit_eq hm
        ⟨e₀, by simp [he₀_norm]⟩ ⟨w, by simp [hw_norm]⟩
      have hact_eq : ∀ U : OrthogonalGroup m,
          (s * ‖y‖) • orthAct (U * R₀) e₀ = orthAct U y := fun U ↦ by
        have h1 : orthAct R₀ e₀ = w := hR₀
        rw [orthAct_mul, h1]
        dsimp [w]
        rw [map_smul, smul_smul]
        have hsc : (s * ‖y‖) * (s * ‖y‖⁻¹) = 1 := by
          calc (s * ‖y‖) * (s * ‖y‖⁻¹) = s ^ 2 * (‖y‖ * ‖y‖⁻¹) := by ring
            _ = 1 := by rw [hs2, mul_inv_cancel₀ hny.ne', mul_one]
        rw [hsc, one_smul]
      have hmp_R := map_mul_right_eq_self (haarOrthogonal m) R₀
      have hm_actU : ∀ (c : ℝ), Measurable fun U : OrthogonalGroup m ↦ c • orthAct U e₀ :=
        fun c ↦ (((continuous_orthAct_uncurry m).comp
          (continuous_id.prodMk continuous_const)).measurable).const_smul c
      let f1 : OrthogonalGroup m → ℝ :=
        fun U ↦ M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
      have hf1_m : Measurable f1 :=
        (measurable_const.indicator hMm).comp (hm_actU (s * ‖y‖))
      conv_lhs =>
        rw [← hmp_R, integral_map (measurable_mul_const R₀).aemeasurable hf1_m.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun U ↦ by dsimp [f1]; rw [hact_eq U])
  have hint_vol : ∀ {s : ℝ}, s ^ 2 = 1 →
      ∫ y : Euc m,
        (∫ U : OrthogonalGroup m, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
          ∂haarOrthogonal m) ∂gaussianMeasure m = gaussianVol M := by
    intro s hs2
    simp_rw [hrot_eq hs2]
    let F : OrthogonalGroup m × Euc m → ℝ := fun p ↦ M.indicator (1 : Euc m → ℝ) (orthAct p.1 p.2)
    have hFm : Measurable F :=
      (measurable_const.indicator hMm).comp (continuous_orthAct_uncurry m).measurable
    have hFi : Integrable F ((haarOrthogonal m).prod (gaussianMeasure m)) :=
      Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        by_cases h : orthAct p.1 p.2 ∈ M <;> simp [F, h])
    rw [← integral_prod_symm F hFi, integral_prod F hFi]
    have hU : ∀ U : OrthogonalGroup m,
        ∫ y : Euc m, F (U, y) ∂gaussianMeasure m = gaussianVol M := fun U ↦ by
      have hind : (fun y : Euc m ↦ F (U, y)) = (orthAct U ⁻¹' M).indicator (1 : Euc m → ℝ) :=
        funext fun y ↦ by by_cases hy : orthAct U y ∈ M <;> simp [F, hy]
      rw [hind, integral_indicator_one (hMm.preimage (orthAct U).continuous.measurable),
        (measurePreserving_orthAct_gaussian U).measureReal_preimage hMm.nullMeasurableSet,
        gaussianVol_eq_measureReal]
    simp_rw [hU]
    simp
  have hpt : ∀ (y₁ y₂ : Euc m) (U : OrthogonalGroup m),
      Ein.indicator (1 : Euc m → ℝ) y₁ * Eout.indicator (1 : Euc m → ℝ) y₂ ≤
        M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₁‖) • orthAct U e₀) +
          M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₂‖) • orthAct U e₀) +
          M.indicator (1 : Euc m → ℝ) (((-1 : ℝ) * ‖y₂‖) • orthAct U e₀) := by
    intro y₁ y₂ U
    have hnn1 : 0 ≤ M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₁‖) • orthAct U e₀) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hnn2 : 0 ≤ M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₂‖) • orthAct U e₀) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hnn3 : 0 ≤ M.indicator (1 : Euc m → ℝ) (((-1 : ℝ) * ‖y₂‖) • orthAct U e₀) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases hy1 : y₁ ∈ Ein
    · by_cases hy2 : y₂ ∈ Eout
      · rw [indicator_of_mem hy1, indicator_of_mem hy2, Pi.one_apply, Pi.one_apply, mul_one]
        set p₀ := ((1 : ℝ) * ‖y₁‖) • orthAct U e₀
        set pPos := ((1 : ℝ) * ‖y₂‖) • orthAct U e₀
        set pNeg := ((-1 : ℝ) * ‖y₂‖) • orthAct U e₀
        by_cases hp0 : p₀ ∈ M
        · rw [indicator_of_mem hp0, Pi.one_apply]; linarith
        · by_cases hpp : pPos ∈ M
          · rw [indicator_of_mem hpp, Pi.one_apply]; linarith
          · have hpm : pNeg ∈ M := by
              by_contra hpm_not
              have hy2' : R < ‖y₂‖ := hy2
              have hny2_pos : 0 < ‖y₂‖ := hR.trans hy2'
              have hpPos_K : pPos ∈ K := by
                change R ≤ ‖pPos‖
                dsimp only [pPos]
                rw [one_mul, norm_smul, Real.norm_of_nonneg hny2_pos.le,
                  (orthAct U).norm_map, he₀_norm, mul_one]
                exact hy2'.le
              have hpNeg_K : pNeg ∈ K := by
                change R ≤ ‖pNeg‖
                dsimp only [pNeg]
                rw [neg_one_mul, norm_smul, norm_neg, Real.norm_of_nonneg hny2_pos.le,
                  (orthAct U).norm_map, he₀_norm, mul_one]
                exact hy2'.le
              have hp₀_notK : p₀ ∉ K := by
                change ¬ (R ≤ ‖p₀‖)
                dsimp only [p₀]
                rw [one_mul, norm_smul, Real.norm_of_nonneg hy1.1.le,
                  (orthAct U).norm_map, he₀_norm, mul_one]
                exact not_le.2 hy1.2
              have hpPos_L : pPos ∈ L := by
                by_contra hnotL; exact hpp (hsubM (Or.inl ⟨hpPos_K, hnotL⟩))
              have hpNeg_L : pNeg ∈ L := by
                by_contra hnotL; exact hpm_not (hsubM (Or.inl ⟨hpNeg_K, hnotL⟩))
              let α : ℝ := (‖y₂‖ - ‖y₁‖) / (2 * ‖y₂‖)
              let β : ℝ := (‖y₂‖ + ‖y₁‖) / (2 * ‖y₂‖)
              have hlt12 : ‖y₁‖ < ‖y₂‖ := hy1.2.trans hy2
              have hα : 0 ≤ α := div_nonneg (by linarith) (by positivity)
              have hβ : 0 ≤ β := div_nonneg (by linarith [hy1.1]) (by positivity)
              have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
              have hcomb : α • pNeg + β • pPos = p₀ := by
                dsimp [pNeg, pPos, p₀, α, β]
                rw [smul_smul, smul_smul, ← add_smul]
                congr 1
                field_simp
                ring
              have hp₀_L : p₀ ∈ L := hcomb ▸ hL hpNeg_L hpPos_L hα hβ hαβ
              exact hp0 (hsubM (Or.inr ⟨hp₀_L, hp₀_notK⟩))
            rw [indicator_of_mem hpm, Pi.one_apply]; linarith
      · rw [indicator_of_notMem hy2, mul_zero]; linarith
    · rw [indicator_of_notMem hy1, zero_mul]; linarith
  let gU (s : ℝ) (y : Euc m) : ℝ :=
    ∫ U : OrthogonalGroup m, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
      ∂haarOrthogonal m
  have hm_actU_c : ∀ (c : ℝ), Measurable fun U : OrthogonalGroup m ↦ c • orthAct U e₀ :=
    fun c ↦ (((continuous_orthAct_uncurry m).comp
      (continuous_id.prodMk continuous_const)).measurable).const_smul c
  have hgU_meas (s : ℝ) : Measurable (gU s) := by
    have hFm : Measurable fun p : Euc m × OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) ((s * ‖p.1‖) • orthAct p.2 e₀) :=
      (measurable_const.indicator hMm).comp
        (((continuous_const.mul (continuous_norm.comp continuous_fst)).smul
          ((continuous_orthAct_uncurry m).comp
            (continuous_snd.prodMk continuous_const))).measurable)
    exact hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hgU_int (s : ℝ) : Integrable (gU s) (gaussianMeasure m) :=
    Integrable.of_bound (hgU_meas s).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      dsimp [gU]
      have hnn : 0 ≤ ∫ U, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
          ∂haarOrthogonal m := integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hub : ∫ U, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀)
          ∂haarOrthogonal m ≤ 1 := by
        refine (integral_mono
          ((integrable_const (1 : ℝ)).indicator (hMm.preimage (hm_actU_c (s * ‖y‖))))
          (integrable_const (1 : ℝ))
          fun U ↦ by by_cases h : ((s * ‖y‖) • orthAct U e₀) ∈ M <;> simp [h]).trans_eq (by simp)
      change |∫ U, M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀) ∂haarOrthogonal m| ≤ 1
      rw [abs_of_nonneg hnn]
      exact hub)
  have hpt_U : ∀ y₁ y₂ : Euc m,
      Ein.indicator (1 : Euc m → ℝ) y₁ * Eout.indicator (1 : Euc m → ℝ) y₂ ≤
        gU 1 y₁ + gU 1 y₂ + gU (-1) y₂ := fun y₁ y₂ ↦ by
    have hi (s : ℝ) (y : Euc m) : Integrable
        (fun U : OrthogonalGroup m ↦ M.indicator (1 : Euc m → ℝ) ((s * ‖y‖) • orthAct U e₀))
        (haarOrthogonal m) :=
      (integrable_const (1 : ℝ)).indicator (hMm.preimage (hm_actU_c (s * ‖y‖)))
    have hm := integral_mono
      (f := fun _ : OrthogonalGroup m ↦
        Ein.indicator (1 : Euc m → ℝ) y₁ * Eout.indicator (1 : Euc m → ℝ) y₂)
      (g := fun U : OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₁‖) • orthAct U e₀) +
          M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₂‖) • orthAct U e₀) +
          M.indicator (1 : Euc m → ℝ) (((-1 : ℝ) * ‖y₂‖) • orthAct U e₀))
      (integrable_const _) ((hi 1 y₁).add (hi 1 y₂) |>.add (hi (-1) y₂))
      (hpt y₁ y₂)
    have ha1 := integral_add
      (f := fun U : OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₁‖) • orthAct U e₀) +
          M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₂‖) • orthAct U e₀))
      (g := fun U : OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) (((-1 : ℝ) * ‖y₂‖) • orthAct U e₀))
      ((hi 1 y₁).add (hi 1 y₂)) (hi (-1) y₂)
    have ha2 := integral_add
      (f := fun U : OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₁‖) • orthAct U e₀))
      (g := fun U : OrthogonalGroup m ↦
        M.indicator (1 : Euc m → ℝ) (((1 : ℝ) * ‖y₂‖) • orthAct U e₀))
      (hi 1 y₁) (hi 1 y₂)
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul, ha1, ha2] at hm
  have hpt_y1 : ∀ y₂ : Euc m,
      (gaussianMeasure m).real Ein * Eout.indicator (1 : Euc m → ℝ) y₂ ≤
        gaussianVol M + gU 1 y₂ + gU (-1) y₂ := fun y₂ ↦ by
    have hind_Ein : Ein.indicator (fun _ : Euc m ↦ (1 : ℝ)) = Ein.indicator 1 := rfl
    have hEin_i : Integrable (Ein.indicator (1 : Euc m → ℝ)) (gaussianMeasure m) :=
      hind_Ein ▸ (integrable_const (1 : ℝ)).indicator hEin_m
    have hm := integral_mono
      (f := fun y₁ : Euc m ↦ Ein.indicator (1 : Euc m → ℝ) y₁ * Eout.indicator (1 : Euc m → ℝ) y₂)
      (g := fun y₁ : Euc m ↦ gU 1 y₁ + gU 1 y₂ + gU (-1) y₂)
      (hEin_i.mul_const _)
      (((hgU_int 1).add (integrable_const _)).add (integrable_const _))
      (fun y₁ ↦ hpt_U y₁ y₂)
    have ha1 := integral_add
      (f := fun y₁ : Euc m ↦ gU 1 y₁ + gU 1 y₂)
      (g := fun _ : Euc m ↦ gU (-1) y₂)
      ((hgU_int 1).add (integrable_const _)) (integrable_const _)
    have ha2 := integral_add
      (f := gU 1) (g := fun _ : Euc m ↦ gU 1 y₂)
      (hgU_int 1) (integrable_const _)
    rw [integral_mul_const, integral_indicator_one hEin_m, ha1, ha2,
      show ∫ y₁, gU 1 y₁ ∂gaussianMeasure m = gaussianVol M from hint_vol (by norm_num)] at hm
    simpa using hm
  have hind_Eout : Eout.indicator (fun _ : Euc m ↦ (1 : ℝ)) = Eout.indicator 1 := rfl
  have hEout_i : Integrable (Eout.indicator (1 : Euc m → ℝ)) (gaussianMeasure m) :=
    hind_Eout ▸ (integrable_const (1 : ℝ)).indicator hEout_m
  have hm_y2 := integral_mono
    (f := fun y₂ : Euc m ↦ (gaussianMeasure m).real Ein * Eout.indicator (1 : Euc m → ℝ) y₂)
    (g := fun y₂ : Euc m ↦ gaussianVol M + gU 1 y₂ + gU (-1) y₂)
    (hEout_i.const_mul _)
    (((integrable_const (gaussianVol M)).add (hgU_int 1)).add (hgU_int (-1))) hpt_y1
  have ha1_y2 := integral_add
    (f := fun y₂ : Euc m ↦ gaussianVol M + gU 1 y₂)
    (g := gU (-1))
    ((integrable_const _).add (hgU_int 1)) (hgU_int (-1))
  have ha2_y2 := integral_add
    (f := fun _ : Euc m ↦ gaussianVol M) (g := gU 1)
    (integrable_const _) (hgU_int 1)
  rw [integral_const_mul, integral_indicator_one hEout_m, ha1_y2, ha2_y2,
    show ∫ y₂, gU 1 y₂ ∂gaussianMeasure m = gaussianVol M from hint_vol (by norm_num),
    show ∫ y₂, gU (-1) y₂ ∂gaussianMeasure m = gaussianVol M from hint_vol (by norm_num)] at hm_y2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm_y2
  linarith

/-- Uniform inner and outer Gaussian ball probability around $R^2 = m + O(\sqrt{m})$ via
`berry_esseen`. -/
theorem chiSquared_ball_inner_outer_prob (B_rad : ℝ) (hB : 0 ≤ B_rad) :
    ∃ (p_io : ℝ) (m₀ : ℕ), 0 < p_io ∧ 1 ≤ m₀ ∧
      ∀ m ≥ m₀, ∀ R : ℝ, 0 < R → |R ^ 2 - (m : ℝ)| ≤ B_rad * √(m : ℝ) →
        p_io ≤ (gaussianMeasure m).real {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < R} ∧
          p_io ≤ (gaussianMeasure m).real {y : Euc m | R < ‖y‖} := by
  let p_raw : ℝ := min (stdPhi (-(B_rad + 1))) (1 - stdPhi B_rad)
  have hp_raw : 0 < p_raw := lt_min (stdPhi_pos_of_any _) (one_sub_stdPhi_pos_of_any _)
  set p_io : ℝ := p_raw / 2
  have hp_io : 0 < p_io := half_pos hp_raw
  set m₀ : ℕ := max 4 (⌈(1150016 / p_raw) ^ 2⌉₊ + 1)
  refine ⟨p_io, m₀, hp_io, le_trans (by norm_num) (le_max_left _ _),
    fun m hm R hR hR_dev ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (by norm_num : 1 ≤ 4) (le_trans (le_max_left _ _) hm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm_pos
  have hsm_big : 1150016 / p_raw ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by positivity) hm_pos.le]
    have hm_r : ((⌈(1150016 / p_raw) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ m :=
      Nat.cast_le.2 (le_trans (le_max_right _ _) hm)
    have hceil := Nat.le_ceil ((1150016 / p_raw) ^ 2)
    push_cast at hm_r
    linarith
  have herr_small : 575008 / √(m : ℝ) ≤ p_raw / 2 := by
    rw [div_le_iff₀ hsm_pos]
    have := mul_le_mul_of_nonneg_right hsm_big (half_pos hp_raw).le
    have hc : (1150016 / p_raw) * (p_raw / 2) = 575008 := by field_simp; ring
    linarith
  let P_pi := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hmp_lp := measurePreserving_toLp_pi_gaussianReal (Fin m)
  let X : Fin m → (Fin m → ℝ) → ℝ := fun i z ↦ (z i) ^ 2
  have hX_meas : ∀ i : Fin m, AEMeasurable (X i) P_pi :=
    fun i ↦ ((measurable_pi_apply i).pow_const 2).aemeasurable
  have hX_indep : iIndepFun X P_pi :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ t ↦ t ^ 2)
      (fun _ ↦ measurable_id.pow_const 2)
  have h1d_m1 := integral_pow_even_gaussianReal_zero_one 1
  have h1d_m2 := integral_pow_even_gaussianReal_zero_one 2
  have h1d_m3 := integral_pow_even_gaussianReal_zero_one 3
  simp only [Nat.reduceMul] at h1d_m1 h1d_m2 h1d_m3
  have hX_int : ∀ i : Fin m, Integrable (X i) P_pi := fun i ↦ by
    have hmp_i := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    have h1_map : Integrable (fun t : ℝ ↦ t ^ 2) (P_pi.map (Function.eval i)) :=
      hmp_i.map_eq.symm ▸ h1d_m1.1
    exact (integrable_map_measure h1_map.aestronglyMeasurable
      hmp_i.measurable.aemeasurable).1 h1_map
  have hX_mean : ∀ i : Fin m, ∫ z, X i z ∂P_pi = 1 := fun i ↦ by
    have hmp_i := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    have h1_map : Integrable (fun t : ℝ ↦ t ^ 2) (P_pi.map (Function.eval i)) :=
      hmp_i.map_eq.symm ▸ h1d_m1.1
    have him := integral_map hmp_i.measurable.aemeasurable h1_map.aestronglyMeasurable
    rw [hmp_i.map_eq] at him
    exact him.symm.trans (by simpa using h1d_m1.2)
  have h1d_var : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) ∧
      ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have heq : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 :=
      funext fun t ↦ by ring
    have hi : Integrable (fun t : ℝ ↦ (t ^ 4 - 2 * t ^ 2) + 1) (gaussianReal 0 1) :=
      (h1d_m2.1.sub (h1d_m1.1.const_mul 2)).add (integrable_const 1)
    refine ⟨heq ▸ hi, ?_⟩
    simp_rw [show ∀ t : ℝ, (t ^ 2 - 1) ^ 2 = (t ^ 4 - 2 * t ^ 2) + 1 from fun t ↦ by ring]
    rw [integral_add (f := fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        (h1d_m2.1.sub (h1d_m1.1.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun t : ℝ ↦ t ^ 4) (g := fun t : ℝ ↦ 2 * t ^ 2)
        h1d_m2.1 (h1d_m1.1.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have v1 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h1d_m1.2
    have v2 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      have h := h1d_m2.2
      simp only [Finset.prod_range_succ] at h
      norm_num at h
      exact h
    linarith
  have hX_var : ∀ i : Fin m, ∫ z, (X i z - ∫ z', X i z' ∂P_pi) ^ 2 ∂P_pi = 2 := fun i ↦ by
    simp_rw [hX_mean i]
    have hmp_i := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    have hv_map : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (P_pi.map (Function.eval i)) :=
      hmp_i.map_eq.symm ▸ h1d_var.1
    have him := integral_map hmp_i.measurable.aemeasurable hv_map.aestronglyMeasurable
    rw [hmp_i.map_eq] at him
    exact him.symm.trans h1d_var.2
  have h1d_cube : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ 3) (gaussianReal 0 1) ∧
      ∫ t : ℝ, |t ^ 2 - 1| ^ 3 ∂gaussianReal 0 1 ≤ 28 := by
    let maj : ℝ → ℝ := fun t ↦ ((t ^ 6 + 3 * t ^ 4) + 3 * t ^ 2) + 1
    have hmaj_int : Integrable maj (gaussianReal 0 1) :=
      ((h1d_m3.1.add (h1d_m2.1.const_mul 3)).add (h1d_m1.1.const_mul 3)).add (integrable_const 1)
    have hpt_maj : ∀ t : ℝ, |t ^ 2 - 1| ^ 3 ≤ maj t := fun t ↦ by
      have habs : |t ^ 2 - 1| ≤ t ^ 2 + 1 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg t), abs_one])
      calc |t ^ 2 - 1| ^ 3 ≤ (t ^ 2 + 1) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
        _ = maj t := by dsimp [maj]; ring
    have hc_c : Continuous fun t : ℝ ↦ |t ^ 2 - 1| ^ 3 := by fun_prop
    have hc_int : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ 3) (gaussianReal 0 1) :=
      Integrable.mono' hmaj_int hc_c.aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpt_maj t)
    refine ⟨hc_int, (integral_mono hc_int hmaj_int hpt_maj).trans ?_⟩
    change ∫ t : ℝ, (((t ^ 6 + 3 * t ^ 4) + 3 * t ^ 2) + 1) ∂gaussianReal 0 1 ≤ 28
    rw [integral_add (f := fun t : ℝ ↦ (t ^ 6 + 3 * t ^ 4) + 3 * t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        ((h1d_m3.1.add (h1d_m2.1.const_mul 3)).add (h1d_m1.1.const_mul 3)) (integrable_const 1),
      integral_add (f := fun t : ℝ ↦ t ^ 6 + 3 * t ^ 4) (g := fun t : ℝ ↦ 3 * t ^ 2)
        (h1d_m3.1.add (h1d_m2.1.const_mul 3)) (h1d_m1.1.const_mul 3),
      integral_add (f := fun t : ℝ ↦ t ^ 6) (g := fun t : ℝ ↦ 3 * t ^ 4)
        h1d_m3.1 (h1d_m2.1.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have v1 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using h1d_m1.2
    have v2 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      have h := h1d_m2.2
      simp only [Finset.prod_range_succ] at h
      norm_num at h
      exact h
    have v3 : ∫ t : ℝ, t ^ 6 ∂gaussianReal 0 1 = 15 := by
      have h := h1d_m3.2
      simp only [Finset.prod_range_succ] at h
      norm_num at h
      exact h
    linarith
  have hX_cube : ∀ i : Fin m, Integrable (fun z ↦ |X i z - ∫ z', X i z' ∂P_pi| ^ 3) P_pi :=
    fun i ↦ by
      simp_rw [hX_mean i]
      have hmp_i := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
      have hc_map : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ 3) (P_pi.map (Function.eval i)) :=
        hmp_i.map_eq.symm ▸ h1d_cube.1
      exact (integrable_map_measure hc_map.aestronglyMeasurable
        hmp_i.measurable.aemeasurable).1 hc_map
  have hX_cube_ub : ∑ i : Fin m, ∫ z, |X i z - ∫ z', X i z' ∂P_pi| ^ 3 ∂P_pi ≤ 28 * (m : ℝ) := by
    calc ∑ i : Fin m, ∫ z, |X i z - ∫ z', X i z' ∂P_pi| ^ 3 ∂P_pi
        ≤ ∑ _i : Fin m, (28 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          simp_rw [hX_mean i]
          have hmp_i := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
          have hc_map : Integrable (fun t : ℝ ↦ |t ^ 2 - 1| ^ 3) (P_pi.map (Function.eval i)) :=
            hmp_i.map_eq.symm ▸ h1d_cube.1
          have him := integral_map hmp_i.measurable.aemeasurable hc_map.aestronglyMeasurable
          rw [hmp_i.map_eq] at him
          exact him.symm.trans_le h1d_cube.2
      _ = 28 * (m : ℝ) := by simp [mul_comm]
  have hV_eq : ∑ i : Fin m, ∫ z, (X i z - ∫ z', X i z' ∂P_pi) ^ 2 ∂P_pi = 2 * (m : ℝ) := by
    simp_rw [hX_var]; simp [mul_comm]
  have hM_eq : ∑ i : Fin m, ∫ z', X i z' ∂P_pi = (m : ℝ) := by
    simp_rw [hX_mean]; simp
  have hV_pos : 0 < ∑ i : Fin m, ∫ z, (X i z - ∫ z', X i z' ∂P_pi) ^ 2 ∂P_pi := by
    rw [hV_eq]; positivity
  have hbe_bound : ∀ z : ℝ,
      |P_pi.real {w | ∑ i : Fin m, X i w ≤ z} - stdPhi ((z - (m : ℝ)) / √(2 * (m : ℝ)))| ≤
        p_raw / 2 := fun z ↦ by
    have hbe := berry_esseen hX_meas hX_indep hX_int hX_cube hV_pos z
    have hg_eq : (gaussianReal (∑ i : Fin m, ∫ z', X i z' ∂P_pi)
        ⟨∑ i : Fin m, ∫ z, (X i z - ∫ z', X i z' ∂P_pi) ^ 2 ∂P_pi, hV_pos.le⟩).real (Iic z) =
        stdPhi ((z - (m : ℝ)) / √(2 * (m : ℝ))) := by
      have hV' : 0 < 2 * (m : ℝ) := by positivity
      have hgv : gaussianReal (∑ i : Fin m, ∫ z', X i z' ∂P_pi)
          ⟨∑ i : Fin m, ∫ z, (X i z - ∫ z', X i z' ∂P_pi) ^ 2 ∂P_pi, hV_pos.le⟩ =
          gaussianReal (m : ℝ) ⟨2 * (m : ℝ), hV'.le⟩ := by
        rw [hM_eq]
        congr 1
        ext
        exact hV_eq
      rw [hgv]
      exact gaussianReal_real_Iic_eq_stdPhi (m : ℝ) hV' z
    rw [hg_eq] at hbe
    refine hbe.trans (le_trans ?_ herr_small)
    rw [hV_eq]
    have hden_ge : 2 * (m : ℝ) * √(m : ℝ) ≤ (2 * (m : ℝ)) ^ (3 / 2 : ℝ) := by
      have h1 : (2 * (m : ℝ)) ^ (3 / 2 : ℝ) = 2 * (m : ℝ) * √(2 * (m : ℝ)) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
    calc 20536 * (∑ i : Fin m, ∫ w, |X i w - ∫ z', X i z' ∂P_pi| ^ 3 ∂P_pi) /
            (2 * (m : ℝ)) ^ (3 / 2 : ℝ)
        ≤ 20536 * (28 * (m : ℝ)) / (2 * (m : ℝ) * √(m : ℝ)) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hX_cube_ub (by norm_num))
            (by positivity) hden_ge
      _ ≤ 575008 / √(m : ℝ) := by
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          have : 20536 * (28 * (m : ℝ)) / (2 * (m : ℝ) * √(m : ℝ)) = 287504 / √(m : ℝ) := by
            field_simp; ring
          rw [this]
          gcongr
          norm_num
  have hnorm_sq_lp : ∀ w : Fin m → ℝ, ‖(WithLp.toLp 2 w : Euc m)‖ ^ 2 = ∑ i : Fin m, X i w :=
    fun w ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [X, Real.norm_eq_abs, sq_abs]
  have hzero_null : (gaussianMeasure m) {y : Euc m | ‖y‖ ≤ 0} = 0 := by
    have heq : {y : Euc m | ‖y‖ ≤ 0} = {(0 : Euc m)} := by ext y; simp
    rw [heq, gaussianMeasure_eq_stdGaussian, ← hmp_lp.map_eq,
      Measure.map_apply hmp_lp.measurable (measurableSet_singleton 0)]
    let i0 : Fin m := ⟨0, hm1⟩
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine measure_mono_null (fun w hw ↦ ?_)
      ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i0).measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet |>.trans (measure_singleton 0))
    have hw0 : WithLp.toLp 2 w = 0 := hw
    exact congrFun (congrArg WithLp.ofLp hw0) i0
  constructor
  · set δ : ℝ := min (R ^ 2 / 2) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    let z_in : ℝ := R ^ 2 - δ
    have hbe_in := (abs_le.1 (hbe_bound z_in)).1
    have hphi_in : p_raw ≤ stdPhi ((z_in - (m : ℝ)) / √(2 * (m : ℝ))) := by
      refine (min_le_left _ _).trans ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ?_)
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have h1 : -(B_rad * √(m : ℝ)) ≤ R ^ 2 - (m : ℝ) := (abs_le.1 hR_dev).1
      have h2 : √(m : ℝ) ≤ √(2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      have hm1_r : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm1
      have h3 : (1 : ℝ) ≤ √(2 * (m : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
      have h4 : B_rad * √(m : ℝ) ≤ B_rad * √(2 * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 hB
      dsimp [z_in]
      linarith
    have hprob_zin : p_io ≤ P_pi.real {w | ∑ i : Fin m, X i w ≤ z_in} := by
      dsimp [p_io]; linarith
    have hlift_in : P_pi.real {w | ∑ i : Fin m, X i w ≤ z_in} ≤
        (gaussianMeasure m).real {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < R} := by
      have h1 : P_pi.real {w | ∑ i : Fin m, X i w ≤ z_in} =
          (gaussianMeasure m).real {y : Euc m | ‖y‖ ^ 2 ≤ z_in} := by
        rw [gaussianMeasure_eq_stdGaussian, ← hmp_lp.map_eq,
          map_measureReal_apply hmp_lp.measurable (measurableSet_le (by fun_prop) measurable_const)]
        congr 1; ext w; simp [hnorm_sq_lp]
      rw [h1]
      have hsub : {y : Euc m | ‖y‖ ^ 2 ≤ z_in} ⊆
          {y : Euc m | 0 < ‖y‖ ∧ ‖y‖ < R} ∪ {y : Euc m | ‖y‖ ≤ 0} := fun y hy ↦ by
        rcases le_or_gt ‖y‖ 0 with hy0 | hy_pos
        · exact Or.inr hy0
        · refine Or.inl ⟨hy_pos, ?_⟩
          have hsq_lt : ‖y‖ ^ 2 < R ^ 2 := by dsimp [z_in] at hy; linarith
          nlinarith [norm_nonneg y]
      have hnull_r : (gaussianMeasure m).real {y : Euc m | ‖y‖ ≤ 0} = 0 := by
        rw [measureReal_def, hzero_null, ENNReal.toReal_zero]
      have hu := (measureReal_mono hsub).trans
        (measureReal_union_le (μ := gaussianMeasure m) _ _)
      linarith
    exact hprob_zin.trans hlift_in
  · have hbe_out := (abs_le.1 (hbe_bound (R ^ 2))).2
    have hphi_out : stdPhi ((R ^ 2 - (m : ℝ)) / √(2 * (m : ℝ))) ≤ 1 - p_raw := by
      have hp_le : p_raw ≤ 1 - stdPhi B_rad := min_le_right _ _
      have hmono : stdPhi ((R ^ 2 - (m : ℝ)) / √(2 * (m : ℝ))) ≤ stdPhi B_rad := by
        refine (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ?_
        rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
        have h1 : R ^ 2 - (m : ℝ) ≤ B_rad * √(m : ℝ) := (abs_le.1 hR_dev).2
        have h2 : √(m : ℝ) ≤ √(2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hB)
      linarith
    have hcompl_eq : (gaussianMeasure m).real {y : Euc m | R < ‖y‖} =
        1 - P_pi.real {w | ∑ i : Fin m, X i w ≤ R ^ 2} := by
      have heq1 : {y : Euc m | R < ‖y‖} = ({y : Euc m | ‖y‖ ^ 2 ≤ R ^ 2})ᶜ := by
        ext y
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        exact ⟨fun h ↦ sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg y), abs_of_pos hR]),
          fun h ↦ by nlinarith [norm_nonneg y]⟩
      rw [heq1, probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) measurable_const),
        gaussianMeasure_eq_stdGaussian, ← hmp_lp.map_eq,
        map_measureReal_apply hmp_lp.measurable (measurableSet_le (by fun_prop) measurable_const)]
      congr 2; ext w; simp [hnorm_sq_lp]
    rw [hcompl_eq]
    dsimp [p_io]
    linarith

end Papers.arxiv_2410_17958
