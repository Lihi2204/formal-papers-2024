module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2403_19959.ItoChainRule

/-!
# Space-Time `C²` Itô Formula

This module proves the space-time `C²` Itô formula (`isItoProcess_comp_spaceTime`) used in
Section 3 (Eqs. (3.2) and (3.5)) of `arXiv:2403.19959v1` on canonical
`ProbabilityTheory.IsItoProcess` carriers:

1. **Separable Bernstein space-time approximation (`bernstein_approx_spaceTime`)**:
   uniform approximation of `F`, `∂_t F`, `∂_x F`, and `∂_{xx} F` on `[0, T'] × ℝ` for spatially
   compactly supported `ContDiff ℝ 2 F` by finite sums of `C¹` time Bernstein basis polynomials
   times `C²` spatial slices.
2. **Compactly supported space-time Itô evaluation (`spaceTime_ito_eval_of_supp`)**:
   passage to the `L²(P)` Itô integral limit along localizing stopping times and dominated
   convergence of the space-time drift integral.
3. **General space-time `C²` Itô formula (`isItoProcess_comp_spaceTime`)**:
   for any `F : ℝ × ℝ → ℝ` with `ContDiff ℝ 2 F` and any `IsItoProcess ℱ W P X μ σ`,
   `(t, ω) ↦ F ((t : ℝ), X t ω)` is an `IsItoProcess` with drift
   `∂_t F + μ ∂_x F + (1 / 2) σ^2 ∂_{xx} F` and diffusion `σ ∂_x F`, obtained by smooth spatial
   cutoff localization on `[-R - 1, R + 1]`.

## Main declarations

* `Papers.arxiv_2403_19959.isItoProcess_comp_spaceTime`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2403_19959

/-! ### Space-time `C²` Itô formula via Bernstein approximation and spatial localization -/

section SpaceTimeIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

private abbrev stDrift (F : ℝ × ℝ → ℝ) (μ σ X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  deriv (fun r ↦ F (r, X t ω)) (t : ℝ) +
    μ t ω * deriv (fun y ↦ F ((t : ℝ), y)) (X t ω) +
    (1 / 2) * (σ t ω) ^ 2 * deriv (fun y ↦ deriv (fun z ↦ F ((t : ℝ), z)) y) (X t ω)

private abbrev stDiff (F : ℝ × ℝ → ℝ) (σ X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  σ t ω * deriv (fun y ↦ F ((t : ℝ), y)) (X t ω)

private def bernsteinBasis (n k : ℕ) (u : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval u

private lemma bernsteinBasis_eq (n k : ℕ) (u : ℝ) :
    bernsteinBasis n k u = (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k) := by
  simp [bernsteinBasis, bernsteinPolynomial]

private lemma contDiff_bernsteinBasis (n k : ℕ) : ContDiff ℝ 2 (bernsteinBasis n k) := by
  unfold bernsteinBasis bernsteinPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  fun_prop

private lemma deriv_bernsteinBasis_sum {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (u : ℝ) :
    deriv (fun r ↦ ∑ k ∈ Finset.range (n + 1), bernsteinBasis n k r * g ((k : ℝ) / n)) u =
      ∑ k ∈ Finset.range n,
        (n : ℝ) * (g (((k : ℝ) + 1) / n) - g ((k : ℝ) / n)) * bernsteinBasis (n - 1) k u := by
  have h1 := HasDerivAt.sum (u := Finset.range (n + 1)) fun k _ ↦
    ((bernsteinPolynomial ℝ n k).hasDerivAt u).mul_const (g ((k : ℝ) / n))
  have hsum_d : HasDerivAt
      (fun r ↦ ∑ k ∈ Finset.range (n + 1), bernsteinBasis n k r * g ((k : ℝ) / n))
      (∑ k ∈ Finset.range (n + 1),
        (Polynomial.derivative (bernsteinPolynomial ℝ n k)).eval u * g ((k : ℝ) / n)) u := by
    convert h1 using 1; ext r; simp [bernsteinBasis]
  rw [hsum_d.deriv, Finset.sum_range_succ', bernsteinPolynomial.derivative_zero,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast]
  simp_rw [bernsteinPolynomial.derivative_succ, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_sub]
  change (∑ k ∈ Finset.range n,
        (n : ℝ) * (bernsteinBasis (n - 1) k u - bernsteinBasis (n - 1) (k + 1) u) *
          g (((k + 1 : ℕ) : ℝ) / n)) +
      -(n : ℝ) * bernsteinBasis (n - 1) 0 u * g (((0 : ℕ) : ℝ) / n) = _
  have htop : bernsteinBasis (n - 1) n u = 0 := by
    simp [bernsteinBasis, bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : n - 1 < n)]
  have h1 := Finset.sum_range_succ'
    (fun k ↦ (n : ℝ) * bernsteinBasis (n - 1) k u * g ((k : ℝ) / n)) n
  have h2 := Finset.sum_range_succ
    (fun k ↦ (n : ℝ) * bernsteinBasis (n - 1) k u * g ((k : ℝ) / n)) n
  rw [htop] at h2
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h1 h2
  have hrew : ∑ k ∈ Finset.range n,
        (n : ℝ) * (bernsteinBasis (n - 1) k u - bernsteinBasis (n - 1) (k + 1) u) *
          g (((k + 1 : ℕ) : ℝ) / n) =
      (∑ k ∈ Finset.range n, (n : ℝ) * bernsteinBasis (n - 1) k u * g (((k : ℝ) + 1) / n)) -
      (∑ k ∈ Finset.range n,
        (n : ℝ) * bernsteinBasis (n - 1) (k + 1) u * g (((k : ℝ) + 1) / n)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
  have hrew2 : ∑ k ∈ Finset.range n,
        (n : ℝ) * (g (((k : ℝ) + 1) / n) - g ((k : ℝ) / n)) * bernsteinBasis (n - 1) k u =
      (∑ k ∈ Finset.range n, (n : ℝ) * bernsteinBasis (n - 1) k u * g (((k : ℝ) + 1) / n)) -
      (∑ k ∈ Finset.range n, (n : ℝ) * bernsteinBasis (n - 1) k u * g ((k : ℝ) / n)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp only [Nat.cast_zero, neg_mul]
  rw [hrew, hrew2]; linarith

private lemma bernstein_approx_spaceTime {T' R : ℝ} (hT' : 0 < T') (hR : 0 < R)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF_supp : ∀ t x, R ≤ |x| → F (t, x) = 0) :
    ∃ (G : ℕ → ℝ × ℝ → ℝ) (eps : ℕ → ℝ),
      (∀ n, 0 ≤ eps n) ∧ Tendsto eps atTop (𝓝 0) ∧
      (∀ n, ContDiff ℝ 2 (G n) ∧ (∀ t x, R ≤ |x| → G n (t, x) = 0) ∧
        ∃ (s : Finset ℕ) (a b : ℕ → ℝ → ℝ),
          (∀ k ∈ s, ContDiff ℝ 1 (a k)) ∧ (∀ k ∈ s, ContDiff ℝ 2 (b k)) ∧
          ∀ t x, G n (t, x) = ∑ k ∈ s, a k t * b k x) ∧
      ∀ n, ∀ t ∈ Icc 0 T', ∀ x : ℝ,
        |G n (t, x) - F (t, x)| ≤ eps n ∧
        |deriv (fun s ↦ G n (s, x)) t - deriv (fun s ↦ F (s, x)) t| ≤ eps n ∧
        |deriv (fun y ↦ G n (t, y)) x - deriv (fun y ↦ F (t, y)) x| ≤ eps n ∧
        |deriv (fun y ↦ deriv (fun z ↦ G n (t, z)) y) x -
          deriv (fun y ↦ deriv (fun z ↦ F (t, z)) y) x| ≤ eps n := by
  let Ft : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ F (s, p.2)) p.1
  let Fx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2
  let Fxx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ deriv (fun z ↦ F (p.1, z)) y) p.2
  obtain ⟨hFt_c, hFx_cd, hFxx_c⟩ := contDiff_partials_two hF
  let m (n : ℕ) : ℕ := n + 1
  let G (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∑ k ∈ Finset.range (m n + 1),
      bernsteinBasis (m n) k (p.1 / T') * F (T' * ((k : ℝ) / m n), p.2)
  have hG_props (n : ℕ) : ContDiff ℝ 2 (G n) ∧ (∀ t x, R ≤ |x| → G n (t, x) = 0) ∧
      ∃ (s : Finset ℕ) (a b : ℕ → ℝ → ℝ),
        (∀ k ∈ s, ContDiff ℝ 1 (a k)) ∧ (∀ k ∈ s, ContDiff ℝ 2 (b k)) ∧
        ∀ t x, G n (t, x) = ∑ k ∈ s, a k t * b k x :=
    ⟨ContDiff.sum fun k _ ↦
      ((contDiff_bernsteinBasis (m n) k).comp (contDiff_fst.div_const T')).mul
        (hF.comp (contDiff_const.prodMk contDiff_snd)),
      fun t x hx ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hF_supp _ x hx, mul_zero],
      Finset.range (m n + 1), fun k t ↦ bernsteinBasis (m n) k (t / T'),
      fun k x ↦ F (T' * ((k : ℝ) / m n), x),
      fun k _ ↦ ((contDiff_bernsteinBasis (m n) k).of_le one_le_two).comp
        (contDiff_id.div_const T'),
      fun k _ ↦ hF.comp (contDiff_const.prodMk contDiff_id), fun _ _ ↦ rfl⟩
  have hsupp_all (t x : ℝ) (hx : R ≤ |x|) :
      F (t, x) = 0 ∧ Ft (t, x) = 0 ∧ Fx (t, x) = 0 ∧ Fxx (t, x) = 0 := by
    have h2 : Ft (t, x) = 0 := by
      dsimp only [Ft]
      rw [show (fun s ↦ F (s, x)) = fun _ ↦ (0 : ℝ) from funext fun s ↦ hF_supp s x hx]; simp
    have h3 : Fx (t, x) = 0 :=
      deriv_eq_zero_of_abs_ge ((hF.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id))
        (fun y hy ↦ hF_supp t y hy) hx
    have h4 : Fxx (t, x) = 0 :=
      deriv_eq_zero_of_abs_ge (hFx_cd.comp (contDiff_const.prodMk contDiff_id))
        (fun y hy ↦ deriv_eq_zero_of_abs_ge
          ((hF.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id))
          (fun z hz ↦ hF_supp t z hz) hy) hx
    exact ⟨hF_supp t x hx, h2, h3, h4⟩
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-R) R
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : Nonempty K := ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨by linarith, hR.le⟩⟩⟩
  have hunif_bern (H : ℝ × ℝ → ℝ) (hH : Continuous H) :
      Tendsto (fun d : ℕ ↦ ⨆ q : K,
        |∑ k ∈ Finset.range (d + 1), bernsteinBasis d k q.1.1 * H ((k : ℝ) / d, q.1.2) - H q.1|)
        atTop (𝓝 0) := by
    let Y := Icc (-R) R
    have : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty Y := ⟨⟨0, ⟨by linarith, hR.le⟩⟩⟩
    let Φ : C(unitInterval, C(Y, ℝ)) :=
      { toFun := fun u ↦ ⟨fun y ↦ H (u.1, y.1),
          hH.comp (continuous_const.prodMk continuous_subtype_val)⟩
        continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
          (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))) }
    have hlim := Metric.tendsto_nhds.mp (bernsteinApproximation_uniform Φ)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hlim (ε / 2) (half_pos hε)] with d hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    have hle : (⨆ q : K,
        |∑ k ∈ Finset.range (d + 1), bernsteinBasis d k q.1.1 * H ((k : ℝ) / d, q.1.2) - H q.1|) ≤
        ε / 2 := by
      refine ciSup_le fun q ↦ ?_
      let u : unitInterval := ⟨q.1.1, q.2.1⟩
      let y : Y := ⟨q.1.2, q.2.2⟩
      have hpt : |bernsteinApproximation d Φ u y - Φ u y| ≤
          dist (bernsteinApproximation d Φ) Φ := by
        rw [← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist y).trans (ContinuousMap.dist_apply_le_dist u)
      have heq : bernsteinApproximation d Φ u y =
          ∑ k ∈ Finset.range (d + 1), bernsteinBasis d k q.1.1 * H ((k : ℝ) / d, q.1.2) := by
        rw [bernsteinApproximation.apply, ContinuousMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [bernstein_apply, bernsteinBasis_eq, bernstein.z, smul_eq_mul, Φ, u, y]
      rw [← heq]; exact hpt.trans hd.le
    linarith
  have hGx_eq (n : ℕ) (t x : ℝ) :
      deriv (fun y ↦ G n (t, y)) x =
        ∑ k ∈ Finset.range (m n + 1),
          bernsteinBasis (m n) k (t / T') * Fx (T' * ((k : ℝ) / m n), x) := by
    dsimp only [G]
    exact (HasDerivAt.fun_sum (u := Finset.range (m n + 1)) fun k _ ↦
      (((hF.differentiable two_ne_zero (T' * ((k : ℝ) / m n), x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x _).prodMk (hasDerivAt_id x))).congr_deriv
          (by simpa [Fx] using (deriv_snd_eq_fderiv (hF.of_le one_le_two)
            (T' * ((k : ℝ) / m n), x)).symm)).const_mul
        (bernsteinBasis (m n) k (t / T'))).deriv
  have hGxx_eq (n : ℕ) (t x : ℝ) :
      deriv (fun y ↦ deriv (fun z ↦ G n (t, z)) y) x =
        ∑ k ∈ Finset.range (m n + 1),
          bernsteinBasis (m n) k (t / T') * Fxx (T' * ((k : ℝ) / m n), x) := by
    simp_rw [hGx_eq n t]
    exact (HasDerivAt.fun_sum (u := Finset.range (m n + 1)) fun k _ ↦
      (((hFx_cd.differentiable one_ne_zero (T' * ((k : ℝ) / m n), x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x _).prodMk (hasDerivAt_id x))).congr_deriv
          (by simpa [Fxx, Fx] using (deriv_snd_eq_fderiv hFx_cd
            (T' * ((k : ℝ) / m n), x)).symm)).const_mul
        (bernsteinBasis (m n) k (t / T'))).deriv
  have hGt_eq (n : ℕ) (t x : ℝ) :
      deriv (fun s ↦ G n (s, x)) t =
        (1 / T') * ∑ k ∈ Finset.range (m n),
          ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), x) - F (T' * ((k : ℝ) / m n), x))) *
            bernsteinBasis (m n - 1) k (t / T') := by
    let Φ (u : ℝ) : ℝ := ∑ k ∈ Finset.range (m n + 1),
      bernsteinBasis (m n) k u * F (T' * ((k : ℝ) / m n), x)
    have hΦ_d : HasDerivAt Φ (deriv Φ (t / T')) (t / T') :=
      (HasDerivAt.fun_sum fun k _ ↦
        ((contDiff_bernsteinBasis (m n) k).differentiable two_ne_zero
          (t / T')).hasDerivAt.mul_const _).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ Φ (s / T')) (deriv Φ (t / T') * (1 / T')) t :=
      hΦ_d.comp_of_eq t ((hasDerivAt_id t).div_const T') rfl
    change deriv (fun s ↦ Φ (s / T')) t = _
    rw [hcomp.deriv, mul_comm,
      deriv_bernsteinBasis_sum (Nat.le_add_left 1 n) (fun r ↦ F (T' * r, x)) (t / T')]
  let e_grid (H : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
    ⨆ q : K, |∑ k ∈ Finset.range (m n + 1),
      bernsteinBasis (m n) k q.1.1 * H (T' * ((k : ℝ) / m n), q.1.2) - H (T' * q.1.1, q.1.2)|
  have he_grid_lim (H : ℝ × ℝ → ℝ) (hH : Continuous H) : Tendsto (e_grid H) atTop (𝓝 0) :=
    (hunif_bern (fun q : ℝ × ℝ ↦ H (T' * q.1, q.2))
      (hH.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))).comp
      (tendsto_add_atTop_nat 1)
  have he_grid_bound (H : ℝ × ℝ → ℝ) (hH : Continuous H) (hH_supp : ∀ t x, R ≤ |x| → H (t, x) = 0)
      (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T') (x : ℝ) :
      |∑ k ∈ Finset.range (m n + 1),
        bernsteinBasis (m n) k (t / T') * H (T' * ((k : ℝ) / m n), x) - H (t, x)| ≤
        e_grid H n := by
    by_cases hx : R ≤ |x|
    · have h0 : ∑ k ∈ Finset.range (m n + 1),
          bernsteinBasis (m n) k (t / T') * H (T' * ((k : ℝ) / m n), x) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hH_supp _ x hx, mul_zero]
      rw [h0, hH_supp t x hx, sub_zero, abs_zero]; exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · push Not at hx
      let q : K := ⟨(t / T', x), ⟨⟨div_nonneg ht.1 hT'.le, (div_le_one hT').mpr ht.2⟩,
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩⟩
      have heq : ∑ k ∈ Finset.range (m n + 1),
            bernsteinBasis (m n) k (t / T') * H (T' * ((k : ℝ) / m n), x) - H (t, x) =
          ∑ k ∈ Finset.range (m n + 1),
            bernsteinBasis (m n) k q.1.1 * H (T' * ((k : ℝ) / m n), q.1.2) -
            H (T' * q.1.1, q.1.2) := by
        dsimp [q]; rw [mul_div_cancel₀ _ hT'.ne']
      rw [heq]
      have hcont : Continuous (fun r : K ↦ |∑ k ∈ Finset.range (m n + 1),
          bernsteinBasis (m n) k r.1.1 * H (T' * ((k : ℝ) / m n), r.1.2) -
          H (T' * r.1.1, r.1.2)|) := by
        have hb_cont (k : ℕ) : Continuous (bernsteinBasis (m n) k) :=
          (contDiff_bernsteinBasis (m n) k).continuous
        fun_prop
      exact le_ciSup (isCompact_range hcont).bddAbove q
  let et (n : ℕ) : ℝ :=
    ⨆ p : K, |deriv (fun s ↦ G n (s, p.1.2)) (T' * p.1.1) - Ft (T' * p.1.1, p.1.2)|
  have het_lim : Tendsto et atTop (𝓝 0) := by
    let H : ℝ × ℝ → ℝ := fun q ↦ T' * Ft (T' * q.1, q.2)
    have hH_cont : Continuous H := continuous_const.mul
      (hFt_c.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
    rw [Metric.tendsto_nhds]; intro ε hε
    have hε' : 0 < (ε / 2) * T' / 2 := by positivity
    obtain ⟨δ, hδ, hunif_δ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_cpt.uniformContinuousOn_of_continuous hH_cont.continuousOn) ((ε / 2) * T' / 2) hε'
    have hb_lim := Metric.tendsto_nhds.mp (hunif_bern H hH_cont) ((ε / 2) * T' / 2) hε'
    have hn_δ : ∀ᶠ n in atTop, (1 : ℝ) / (m n : ℝ) < δ := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [m] using h0.eventually (Iio_mem_nhds hδ)
    filter_upwards [hb_lim, hn_δ] with n hbn hnδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    have hle : et n ≤ ε / 2 := by
      refine ciSup_le fun q ↦ ?_
      let u : unitInterval := ⟨q.1.1, q.2.1⟩
      rw [hGt_eq, mul_div_cancel_left₀ _ hT'.ne']
      have hm_pos : (0 : ℝ) < m n := by dsimp [m]; positivity
      have hm1 : m n - 1 = n := Nat.add_sub_cancel n 1
      have hsum1 : ∑ k ∈ Finset.range (n + 1), bernsteinBasis n k u.1 = 1 := by
        have hp := bernstein.probability n u
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernstein n k) u) (n + 1)] at hp
        simpa [bernstein_apply, bernsteinBasis_eq] using hp
      have hmvt (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
          |(m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
            F (T' * ((k : ℝ) / m n), q.1.2)) - H ((k : ℝ) / n, q.1.2)| ≤ (ε / 2) * T' / 2 := by
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        let a₀ : ℝ := (k : ℝ) / m n
        let b₀ : ℝ := ((k : ℝ) + 1) / m n
        have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; gcongr; linarith
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ F (T' * r, q.1.2))
          (fun r ↦ H (r, q.1.2)) hab₀
          (hF.continuous.comp
            ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn
          (fun r _ ↦ ((hF.differentiable two_ne_zero (T' * r, q.1.2)).hasFDerivAt.comp_hasDerivAt r
            (((hasDerivAt_id r).const_mul T').prodMk (hasDerivAt_const r q.1.2))).congr_deriv
              (by
                have hsmul : ((T' * 1, (0 : ℝ)) : ℝ × ℝ) = T' • ((1, 0) : ℝ × ℝ) := by
                  ext <;> simp
                dsimp only [H, Ft]
                rw [hsmul, ContinuousLinearMap.map_smul, smul_eq_mul,
                  deriv_fst_eq_fderiv (hF.of_le one_le_two) (T' * r, q.1.2)]))
        have hm_eq : (m n : ℝ) *
            (F (T' * (((k : ℝ) + 1) / m n), q.1.2) - F (T' * ((k : ℝ) / m n), q.1.2)) =
            H (ξ, q.1.2) := by
          have h1 : F (T' * b₀, q.1.2) - F (T' * a₀, q.1.2) = H (ξ, q.1.2) * (b₀ - a₀) := by
            rw [eq_div_iff (sub_ne_zero.mpr hab₀.ne')] at hslope; exact hslope.symm
          have hba : b₀ - a₀ = 1 / (m n : ℝ) := by dsimp [a₀, b₀]; ring
          rw [h1, hba]; field_simp
        rw [hm_eq]
        have hξK : (ξ, q.1.2) ∈ K := ⟨⟨(div_nonneg (Nat.cast_nonneg k) hm_pos.le).trans hξ.1.le,
          hξ.2.le.trans ((div_le_one hm_pos).mpr (by
            have : (k : ℝ) + 1 ≤ (m n : ℝ) := by dsimp [m]; exact_mod_cast Nat.succ_le_succ hk_le
            exact this))⟩, q.2.2⟩
        have hkK : ((k : ℝ) / n, q.1.2) ∈ K := by
          rcases eq_or_ne n 0 with rfl | hn0
          · have : k = 0 := by omega
            subst this; exact ⟨⟨by simp, by simp⟩, q.2.2⟩
          · exact ⟨⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
              (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr
                (Nat.cast_le.mpr hk_le)⟩, q.2.2⟩
        refine (hunif_δ (ξ, q.1.2) hξK ((k : ℝ) / n, q.1.2) hkK ?_).le
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg _)]
        have hξ_lo : (k : ℝ) / m n ≤ ξ := hξ.1.le
        have hξ_hi : ξ ≤ ((k : ℝ) + 1) / m n := hξ.2.le
        have hkn_lo : (k : ℝ) / m n ≤ (k : ℝ) / n := by
          rcases eq_or_ne n 0 with rfl | hn0
          · have : k = 0 := by omega
            subst this; simp
          · gcongr; dsimp [m]; exact_mod_cast Nat.le_succ n
        have hkn_hi : (k : ℝ) / n ≤ ((k : ℝ) + 1) / m n := by
          rcases eq_or_ne n 0 with rfl | hn0
          · have : k = 0 := by omega
            subst this; simp only [Nat.cast_zero, div_zero]; positivity
          · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hm_pos]
            dsimp [m]; push_cast; nlinarith [show (k : ℝ) ≤ n by exact_mod_cast hk_le]
        dsimp only; rw [abs_lt]
        have hstep : ((k : ℝ) + 1) / m n - (k : ℝ) / m n = 1 / m n := by ring
        constructor <;> linarith
      have hb_est : |∑ k ∈ Finset.range (n + 1), bernsteinBasis n k u.1 * H ((k : ℝ) / n, q.1.2) -
          H (u.1, q.1.2)| ≤ (ε / 2) * T' / 2 := by
        have hcont : Continuous (fun r : K ↦ |∑ k ∈ Finset.range (n + 1),
            bernsteinBasis n k r.1.1 * H ((k : ℝ) / n, r.1.2) - H r.1|) := by
          have hb_cont (k : ℕ) : Continuous (bernsteinBasis n k) :=
            (contDiff_bernsteinBasis n k).continuous
          fun_prop
        have hle_sup : |∑ k ∈ Finset.range (n + 1),
            bernsteinBasis n k q.1.1 * H ((k : ℝ) / n, q.1.2) - H q.1| ≤
            ⨆ r : K, |∑ k ∈ Finset.range (n + 1),
              bernsteinBasis n k r.1.1 * H ((k : ℝ) / n, r.1.2) - H r.1| :=
          le_ciSup (isCompact_range hcont).bddAbove q
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hbn
        exact hle_sup.trans hbn.le
      have hdiff_sum : |∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2)) -
              H ((k : ℝ) / n, q.1.2)) * bernsteinBasis n k u.1| ≤ (ε / 2) * T' / 2 := by
        calc |∑ k ∈ Finset.range (n + 1),
              ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
                F (T' * ((k : ℝ) / m n), q.1.2)) -
                H ((k : ℝ) / n, q.1.2)) * bernsteinBasis n k u.1|
            ≤ ∑ k ∈ Finset.range (n + 1),
                |(m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
                  F (T' * ((k : ℝ) / m n), q.1.2)) -
                  H ((k : ℝ) / n, q.1.2)| * bernsteinBasis n k u.1 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              have hb_nn : 0 ≤ bernsteinBasis n k u.1 := by
                simpa [bernstein_apply, bernsteinBasis_eq] using
                  (bernstein_nonneg (n := n) (ν := k) (x := u))
              rw [abs_mul, abs_of_nonneg hb_nn]
          _ ≤ ∑ k ∈ Finset.range (n + 1), ((ε / 2) * T' / 2) * bernsteinBasis n k u.1 := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hmvt k hk) ?_
              simpa [bernstein_apply, bernsteinBasis_eq] using
                (bernstein_nonneg (n := n) (ν := k) (x := u))
          _ = (ε / 2) * T' / 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
      have hF_id : Ft (T' * q.1.1, q.1.2) = (1 / T') * H (u.1, q.1.2) := by
        dsimp [H, u]; field_simp
      rw [hm1, hF_id, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / T')]
      have hsplit : ∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2))) *
              bernsteinBasis n k u.1 - H (u.1, q.1.2) =
          (∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2)) -
              H ((k : ℝ) / n, q.1.2)) * bernsteinBasis n k u.1) +
          (∑ k ∈ Finset.range (n + 1),
            bernsteinBasis n k u.1 * H ((k : ℝ) / n, q.1.2) - H (u.1, q.1.2)) := by
        rw [← add_sub_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have htot : |∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2))) *
              bernsteinBasis n k u.1 - H (u.1, q.1.2)| ≤ (ε / 2) * T' := by
        rw [hsplit]; linarith [abs_add_le
          (∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2)) -
              H ((k : ℝ) / n, q.1.2)) * bernsteinBasis n k u.1)
          (∑ k ∈ Finset.range (n + 1),
            bernsteinBasis n k u.1 * H ((k : ℝ) / n, q.1.2) - H (u.1, q.1.2))]
      calc (1 / T') * |∑ k ∈ Finset.range (n + 1),
            ((m n : ℝ) * (F (T' * (((k : ℝ) + 1) / m n), q.1.2) -
              F (T' * ((k : ℝ) / m n), q.1.2))) *
              bernsteinBasis n k u.1 - H (u.1, q.1.2)|
          ≤ (1 / T') * ((ε / 2) * T') := mul_le_mul_of_nonneg_left htot (by positivity)
        _ = ε / 2 := by field_simp
    linarith
  let eps (n : ℕ) : ℝ := max (max (e_grid F n) (et n)) (max (e_grid Fx n) (e_grid Fxx n))
  have heps_nn (n : ℕ) : 0 ≤ eps n :=
    (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    simpa only [max_self] using ((he_grid_lim F hF.continuous).max het_lim).max
      ((he_grid_lim Fx hFx_cd.continuous).max (he_grid_lim Fxx hFxx_c))
  refine ⟨G, eps, heps_nn, heps_lim, hG_props, fun n t ht x ↦ ?_⟩
  refine ⟨(he_grid_bound F hF.continuous hF_supp n ht x).trans
      ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_, ?_⟩
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    by_cases hx : R ≤ |x|
    · rw [show (fun s ↦ G n (s, x)) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ (hG_props n).2.1 s x hx, deriv_const,
        show deriv (fun s ↦ F (s, x)) t = Ft (t, x) from rfl, (hsupp_all t x hx).2.1,
        sub_zero, abs_zero]
      exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · push Not at hx
      let q : K := ⟨(t / T', x), ⟨⟨div_nonneg ht.1 hT'.le, (div_le_one hT').mpr ht.2⟩,
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩⟩
      have heq : deriv (fun s ↦ G n (s, x)) t - deriv (fun s ↦ F (s, x)) t =
          deriv (fun s ↦ G n (s, q.1.2)) (T' * q.1.1) - Ft (T' * q.1.1, q.1.2) := by
        dsimp [q, Ft]; rw [mul_div_cancel₀ _ hT'.ne']
      rw [heq]
      obtain ⟨hGnt_c, _, _⟩ := contDiff_partials_two (hG_props n).1
      have hmap : Continuous (fun r : K ↦ ((T' * r.1.1, r.1.2) : ℝ × ℝ)) :=
        (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      have hcont : Continuous (fun r : K ↦
          |deriv (fun s ↦ G n (s, r.1.2)) (T' * r.1.1) - Ft (T' * r.1.1, r.1.2)|) :=
        ((hGnt_c.comp hmap).sub (hFt_c.comp hmap)).abs
      exact le_ciSup (isCompact_range hcont).bddAbove q
  · rw [hGx_eq]
    exact (he_grid_bound Fx hFx_cd.continuous (fun s y hy ↦ (hsupp_all s y hy).2.2.1) n ht x).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hGxx_eq]
    exact (he_grid_bound Fxx hFxx_c (fun s y hy ↦ (hsupp_all s y hy).2.2.2) n ht x).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private lemma spaceTime_ito_eval_of_supp (hX : IsItoProcess ℱ W P X μ σ)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : 0 < R)
    (hF_supp : ∀ t x, R ≤ |x| → F (t, x) = 0) (T : ℝ≥0) :
    (fun ω ↦ F ((T : ℝ), X T ω)) =ᵐ[P] fun ω ↦
      F (0, X 0 ω) + (∫ s in Ioc 0 T, stDrift F μ σ X s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (stDiff F σ X) T ω := by
  classical
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hFt_c, hFx_cd, hFxx_c⟩ := contDiff_partials_two hF
  have hFx_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)) :=
    (hFx_cd.continuous.measurable.comp
      ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk
        hX.isStronglyPredictable_X.measurable)).stronglyMeasurable
  have hFx_bdd : ∀ T₀ : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≤ T₀, ∀ ω,
      |deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)| ≤ M := by
    intro T₀; obtain ⟨M, hM0, hM⟩ := abs_partial_snd_le_of_supp hF hF_supp T₀
    exact ⟨M, hM0, fun s hs ω ↦ hM s hs (X s ω)⟩
  have hσFx_loc := locallyBrownianIntegrable_mul_of_bdd hFx_pred hFx_bdd
    hX.locallyBrownianIntegrable_diff
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT_pos
  · filter_upwards [hW.localItoIntegral_zero_time_ae_eq hX.ae_continuous_W hσFx_loc] with ω h0
    simp [h0]
  · obtain ⟨G, eps, heps_nn, heps_lim, hG_props, hG_bound⟩ :=
      bernstein_approx_spaceTime (NNReal.coe_pos.mpr hT_pos) hR hF hF_supp
    have hGn_ito (n : ℕ) : IsItoProcess ℱ W P (fun t ω ↦ G n ((t : ℝ), X t ω))
        (stDrift (G n) μ σ X) (stDiff (G n) σ X) := by
      obtain ⟨_, _, s, a, b, ha, hb, hGeq⟩ := hG_props n
      refine isItoProcess_congr (isItoProcess_separable_sum s ha hb hX)
        (by ext t ω; exact hGeq _ _) ?_ ?_
      · ext t ω; dsimp only [stDrift]
        have hdt : deriv (fun r ↦ G n (r, X t ω)) (t : ℝ) =
            ∑ k ∈ s, deriv (a k) (t : ℝ) * b k (X t ω) := by
          simp_rw [hGeq]
          exact (HasDerivAt.fun_sum fun k hk ↦
            ((ha k hk).differentiable one_ne_zero (t : ℝ)).hasDerivAt.mul_const _).deriv
        have hdx : deriv (fun y ↦ G n ((t : ℝ), y)) (X t ω) =
            ∑ k ∈ s, a k (t : ℝ) * deriv (b k) (X t ω) := by
          simp_rw [hGeq]
          exact (HasDerivAt.fun_sum fun k hk ↦
            ((hb k hk).differentiable two_ne_zero (X t ω)).hasDerivAt.const_mul _).deriv
        have heq : (fun y ↦ deriv (fun z ↦ G n ((t : ℝ), z)) y) =
            fun y ↦ ∑ k ∈ s, a k (t : ℝ) * deriv (b k) y := funext fun y ↦ by
          simp_rw [hGeq]
          exact (HasDerivAt.fun_sum fun k hk ↦
            ((hb k hk).differentiable two_ne_zero y).hasDerivAt.const_mul _).deriv
        have hdxx : deriv (fun y ↦ deriv (fun z ↦ G n ((t : ℝ), z)) y) (X t ω) =
            ∑ k ∈ s, a k (t : ℝ) * deriv (deriv (b k)) (X t ω) := by
          rw [heq]; refine (HasDerivAt.fun_sum fun k hk ↦ ?_).deriv
          have hbk1 : ContDiff ℝ 1 (deriv (b k)) := by
            have heq' : deriv (b k) = fun x ↦ fderiv ℝ (b k) x 1 := funext fun x ↦ by
              simp [((hb k hk).differentiable two_ne_zero x).hasDerivAt.hasFDerivAt.fderiv]
            rw [heq']; exact ((hb k hk).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
          exact (hbk1.differentiable one_ne_zero (X t ω)).hasDerivAt.const_mul _
        rw [hdt, hdx, hdxx]
      · ext t ω; dsimp only [stDiff]; simp_rw [hGeq]
        rw [(HasDerivAt.fun_sum fun k hk ↦
          ((hb k hk).differentiable two_ne_zero (X t ω)).hasDerivAt.const_mul _).deriv]
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
      hX.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
    let Hlim_m (m : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦
      deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) * (if (s : WithTop ℝ≥0) ≤ τ m ω then σ s ω else 0)
    let Hn_m (m n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦
      deriv (fun y ↦ G n ((s : ℝ), y)) (X s ω) * (if (s : WithTop ℝ≥0) ≤ τ m ω then σ s ω else 0)
    have hHlim_m_bi (m : ℕ) : BrownianIntegrable ℱ P (Hlim_m m) :=
      brownianIntegrable_mul_of_bdd hFx_pred hFx_bdd (hτ_bi m)
    have hHn_m_bi (m n : ℕ) : BrownianIntegrable ℱ P (Hn_m m n) := by
      obtain ⟨hGn_cd, hGn_supp, _⟩ := hG_props n
      obtain ⟨_, hGnx_cd, _⟩ := contDiff_partials_two hGn_cd
      exact brownianIntegrable_mul_of_bdd
        ((hGnx_cd.continuous.measurable.comp
          ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk
            hX.isStronglyPredictable_X.measurable)).stronglyMeasurable)
        (fun T₀ ↦ by
          obtain ⟨M, hM0, hM⟩ := abs_partial_snd_le_of_supp hGn_cd hGn_supp T₀
          exact ⟨M, hM0, fun s hs ω ↦ hM s hs (X s ω)⟩) (hτ_bi m)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp heps_lim 1 zero_lt_one)
    let B : ℝ := max (1 + Finset.sup' (Finset.range (N₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ eps) 1
    have heps_le_B (n : ℕ) : eps n ≤ B := by
      by_cases hle : n ≤ N₀
      · have hsup := Finset.le_sup' eps (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        exact (by linarith [heps_nn n] : eps n ≤ 1 + _).trans (le_max_left _ _)
      · push Not at hle; have h1 := hN₀ n hle.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (heps_nn n)] at h1
        exact h1.le.trans (le_max_right _ _)
    have hstep_m (m : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ m ω →
        F ((T : ℝ), X T ω) = F (0, X 0 ω) + (∫ s in Ioc 0 T, stDrift F μ σ X s ω ∂nnvolume) +
          hW.localItoIntegral (stDiff F σ X) T ω := by
      have hL2 : Tendsto (fun n ↦ eLpNorm
          (hW.itoIntegral (Hn_m m n) T - hW.itoIntegral (Hlim_m m) T) 2 P) atTop (𝓝 0) := by
        have hsq_lim : Tendsto (fun n ↦ ∫ p, (Hn_m m n p.1 p.2 - Hlim_m m p.1 p.2) ^ 2
            ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
          have hg_lim : Tendsto (fun n ↦ eps n ^ 2 *
              ∫ p, (if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then σ p.1 p.2 else 0) ^ 2
                ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
            simpa only [zero_pow two_ne_zero, zero_mul] using (heps_lim.pow 2).mul_const _
          refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hg_lim
          rw [← integral_const_mul]
          refine integral_mono_ae
            (((hHn_m_bi m n).memLp_timeMeasure T).sub
              ((hHlim_m_bi m).memLp_timeMeasure T)).integrable_sq
            (((hτ_bi m).memLp_timeMeasure T).integrable_sq.const_mul _) ?_
          have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T := by
            rw [timeMeasure_def, ← nnvolume_def]
            exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
          refine hmem.mono fun ⟨s, ω⟩ hs ↦ ?_
          dsimp only [Hn_m, Hlim_m]; rw [← sub_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hpt := (hG_bound n (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (X s ω)).2.2.1
          nlinarith [sq_abs (deriv (fun y ↦ G n ((s : ℝ), y)) (X s ω) -
              deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)),
            abs_nonneg (deriv (fun y ↦ G n ((s : ℝ), y)) (X s ω) -
              deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)), heps_nn n]
        refine MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
          (fun n ↦ (hW.memLp_itoIntegral hX.ae_continuous_W (hHn_m_bi m n) T).sub
            (hW.memLp_itoIntegral hX.ae_continuous_W (hHlim_m_bi m) T)) (hsq_lim.congr fun n ↦ ?_)
        change ∫ p, ((Hn_m m n - Hlim_m m) p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) = _
        rw [← hW.integral_sq_itoIntegral hX.ae_continuous_W ((hHn_m_bi m n).sub (hHlim_m_bi m)) T]
        exact integral_congr_ae <| (hW.itoIntegral_sub_indist hX.ae_continuous_W
          (hHn_m_bi m n) (hHlim_m_bi m)).mono fun ω h ↦ by dsimp only [Pi.sub_apply]; rw [h T]; rfl
      obtain ⟨φ, hφ, hI_ae⟩ :=
        (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2).exists_seq_tendsto_ae
      filter_upwards [ae_all_iff.mpr fun n ↦ (hGn_ito n).eq_indist,
        ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae
          hX.ae_continuous_W (hGn_ito n).locallyBrownianIntegrable_diff (hHn_m_bi m n) T,
        hW.localItoIntegral_eq_itoIntegral_on_event_ae
          hX.ae_continuous_W hσFx_loc (hHlim_m_bi m) T,
        hI_ae, hX.ae_integrableOn_drift,
        hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq, hX.ae_continuous_X]
        with ω hGn_eq hloc_n hloc_lim hIω hμω hσsqω hcX hTlt
      have hloc_lim_eq : hW.localItoIntegral (stDiff F σ X) T ω = hW.itoIntegral (Hlim_m m) T ω :=
        hloc_lim fun s hs ↦ by
          dsimp only [stDiff, Hlim_m]
          rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hTlt.le)]; ring
      have hloc_n_eq (n : ℕ) :
          hW.localItoIntegral (stDiff (G n) σ X) T ω = hW.itoIntegral (Hn_m m n) T ω :=
        hloc_n n fun s hs ↦ by
          dsimp only [stDiff, Hn_m]
          rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hTlt.le)]; ring
      have hLHS : Tendsto (fun k ↦ G (φ k) ((T : ℝ), X T ω)) atTop (𝓝 (F ((T : ℝ), X T ω))) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using
            (hG_bound (φ k) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ (X T ω)).1)
          (heps_lim.comp hφ.tendsto_atTop))
      have hInit : Tendsto (fun k ↦ G (φ k) (0, X 0 ω)) atTop (𝓝 (F (0, X 0 ω))) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa [Real.norm_eq_abs] using
            (hG_bound (φ k) 0 ⟨le_rfl, T.coe_nonneg⟩ (X 0 ω)).1)
          (heps_lim.comp hφ.tendsto_atTop))
      have haes_drift (k : ℕ) :
          AEStronglyMeasurable (fun s ↦ stDrift (G (φ k)) μ σ X s ω)
            (nnvolume.restrict (Ioc 0 T)) := by
        obtain ⟨hGkt_c, hGkx_cd, hGkxx_c⟩ := contDiff_partials_two (hG_props (φ k)).1
        have hpath : Continuous (fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) := NNReal.continuous_coe.prodMk hcX
        exact ((hGkt_c.comp hpath).aestronglyMeasurable.add
          ((hμω T).aestronglyMeasurable.mul
            (hGkx_cd.continuous.comp hpath).aestronglyMeasurable)).add
          (((hσsqω T).aestronglyMeasurable.const_mul (1 / 2)).mul
            (hGkxx_c.comp hpath).aestronglyMeasurable)
      have hdom_int : IntegrableOn
          (fun s : ℝ≥0 ↦ B * (1 + |μ s ω| + (1 / 2) * (σ s ω) ^ 2) + |stDrift F μ σ X s ω|)
          (Ioc 0 T) nnvolume := by
        have hpath : Continuous (fun s : ℝ≥0 ↦ ((s : ℝ), X s ω)) := NNReal.continuous_coe.prodMk hcX
        obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
          (hFx_cd.continuous.comp hpath).continuousOn
        obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
          (hFxx_c.comp hpath).continuousOn
        have hF_int : IntegrableOn (fun s ↦ stDrift F μ σ X s ω) (Ioc 0 T) nnvolume :=
          (((hFt_c.comp hpath).integrableOn_Ioc.add
            ((((hμω T).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul
              (max M₁ 0)).mono' ((hμω T).aestronglyMeasurable.mul
                (hFx_cd.continuous.comp hpath).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                rw [Real.norm_eq_abs, abs_mul, mul_comm |μ s ω| _]
                have h1 : |deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)| ≤ M₁ := by
                  simpa [Real.norm_eq_abs] using hM₁ s ⟨zero_le, hs.2⟩
                exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left M₁ 0)) (abs_nonneg _)))).add
            ((((hσsqω T).const_mul (1 / 2)).const_mul (max M₂ 0)).mono'
              (((hσsqω T).aestronglyMeasurable.const_mul (1 / 2)).mul
                (hFxx_c.comp hpath).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                have hnn : (0 : ℝ) ≤ (1 / 2) * (σ s ω) ^ 2 := by positivity
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
                  mul_comm ((1 / 2) * (σ s ω) ^ 2) _]
                have h2 : |deriv (fun y ↦ deriv (fun z ↦ F ((s : ℝ), z)) y) (X s ω)| ≤ M₂ := by
                  simpa [Real.norm_eq_abs] using hM₂ s ⟨zero_le, hs.2⟩
                exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left M₂ 0)) hnn)))
        exact ((((integrableOn_const (C := (1 : ℝ)) (hs := by simp [nnvolume_Ioc])).add
          ((hμω T).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))).add
          ((hσsqω T).const_mul (1 / 2))).const_mul B).add
          (hF_int.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
      have hdiff_bound (k : ℕ) {s : ℝ≥0} (hs : s ∈ Ioc 0 T) :
          |stDrift (G (φ k)) μ σ X s ω - stDrift F μ σ X s ω| ≤
            eps (φ k) * (1 + |μ s ω| + (1 / 2) * (σ s ω) ^ 2) := by
        have hb := hG_bound (φ k) (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (X s ω)
        dsimp only [stDrift]
        have hdiff : (deriv (fun r ↦ G (φ k) (r, X s ω)) (s : ℝ) +
              μ s ω * deriv (fun y ↦ G (φ k) ((s : ℝ), y)) (X s ω) +
              (1 / 2) * (σ s ω) ^ 2 *
                deriv (fun y ↦ deriv (fun z ↦ G (φ k) ((s : ℝ), z)) y) (X s ω)) -
            (deriv (fun r ↦ F (r, X s ω)) (s : ℝ) +
              μ s ω * deriv (fun y ↦ F ((s : ℝ), y)) (X s ω) +
              (1 / 2) * (σ s ω) ^ 2 *
                deriv (fun y ↦ deriv (fun z ↦ F ((s : ℝ), z)) y) (X s ω)) =
            (deriv (fun r ↦ G (φ k) (r, X s ω)) (s : ℝ) -
              deriv (fun r ↦ F (r, X s ω)) (s : ℝ)) +
            μ s ω * (deriv (fun y ↦ G (φ k) ((s : ℝ), y)) (X s ω) -
              deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)) +
            ((1 / 2) * (σ s ω) ^ 2) *
              (deriv (fun y ↦ deriv (fun z ↦ G (φ k) ((s : ℝ), z)) y) (X s ω) -
                deriv (fun y ↦ deriv (fun z ↦ F ((s : ℝ), z)) y) (X s ω)) := by ring
        rw [hdiff]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * (σ s ω) ^ 2)]
        have ht1 := hb.2.1
        have ht2 := mul_le_mul_of_nonneg_left hb.2.2.1 (abs_nonneg (μ s ω))
        have ht3 := mul_le_mul_of_nonneg_left hb.2.2.2
          (by positivity : (0 : ℝ) ≤ (1 / 2) * (σ s ω) ^ 2)
        nlinarith
      have hInt_lim : Tendsto (fun k ↦ ∫ s in Ioc 0 T, stDrift (G (φ k)) μ σ X s ω ∂nnvolume) atTop
          (𝓝 (∫ s in Ioc 0 T, stDrift F μ σ X s ω ∂nnvolume)) :=
        tendsto_integral_of_dominated_convergence
          (fun s ↦ B * (1 + |μ s ω| + (1 / 2) * (σ s ω) ^ 2) + |stDrift F μ σ X s ω|)
          haes_drift hdom_int
          (fun k ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs]
            have htri : |stDrift (G (φ k)) μ σ X s ω| ≤
                |stDrift (G (φ k)) μ σ X s ω - stDrift F μ σ X s ω| + |stDrift F μ σ X s ω| := by
              simpa [sub_add_cancel] using abs_add_le
                (stDrift (G (φ k)) μ σ X s ω - stDrift F μ σ X s ω) (stDrift F μ σ X s ω)
            have h1 := (hdiff_bound k hs).trans
              (mul_le_mul_of_nonneg_right (heps_le_B (φ k)) (by positivity))
            linarith)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hg_lim : Tendsto
                (fun k ↦ eps (φ k) * (1 + |μ s ω| + (1 / 2) * (σ s ω) ^ 2)) atTop (𝓝 0) := by
              simpa only [zero_mul, Function.comp_def] using
                (heps_lim.comp hφ.tendsto_atTop).mul_const (1 + |μ s ω| + (1 / 2) * (σ s ω) ^ 2)
            exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun k ↦ by rw [Real.norm_eq_abs]; exact hdiff_bound k hs) hg_lim))
      have hRHS : Tendsto (fun k ↦ G (φ k) ((T : ℝ), X T ω)) atTop
          (𝓝 (F (0, X 0 ω) + (∫ s in Ioc 0 T, stDrift F μ σ X s ω ∂nnvolume) +
            hW.localItoIntegral (stDiff F σ X) T ω)) := by
        rw [hloc_lim_eq]
        refine ((hInit.add hInt_lim).add hIω).congr fun k ↦ ?_
        have hGn_k := hGn_eq (φ k) T
        rw [NNReal.coe_zero] at hGn_k
        rw [hGn_k, hloc_n_eq (φ k)]
      exact tendsto_nhds_unique hLHS hRHS
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hstep_m] with ω htop hst
    obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).exists
    exact hst m hm

/-- **Space-time `C²` Itô formula**: for any `F : ℝ × ℝ → ℝ` with `ContDiff ℝ 2 F` and any
continuous Brownian Itô process `hX : IsItoProcess ℱ W P X μ σ`, the composition
`(t, ω) ↦ F ((t : ℝ), X t ω)` is a continuous Brownian Itô process with drift
`∂_t F + μ ∂_x F + (1 / 2) σ^2 ∂_{xx} F` and diffusion `σ ∂_x F`. -/
theorem isItoProcess_comp_spaceTime {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ F ((t : ℝ), X t ω))
      (fun t ω ↦
        deriv (fun s ↦ F (s, X t ω)) (t : ℝ) +
        μ t ω * deriv (fun y ↦ F ((t : ℝ), y)) (X t ω) +
        (1 / 2) * (σ t ω) ^ 2 *
          deriv (fun y ↦ deriv (fun z ↦ F ((t : ℝ), z)) y) (X t ω))
      (fun t ω ↦ σ t ω * deriv (fun y ↦ F ((t : ℝ), y)) (X t ω)) := by
  classical
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hFt_c, hFx_cd, hFxx_c⟩ := contDiff_partials_two hF
  have hpath_pred : IsStronglyPredictable ℱ (fun t ω ↦ ((t : ℝ), X t ω)) :=
    ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk
      hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hpath_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ((t : ℝ), X t ω)) :=
    hX.ae_continuous_X.mono fun _ hcX ↦ NNReal.continuous_coe.prodMk hcX
  have hFt_pred : IsStronglyPredictable ℱ (fun t ω ↦ deriv (fun s ↦ F (s, X t ω)) (t : ℝ)) :=
    (hFt_c.measurable.comp hpath_pred.measurable).stronglyMeasurable
  have hFx_pred : IsStronglyPredictable ℱ (fun t ω ↦ deriv (fun y ↦ F ((t : ℝ), y)) (X t ω)) :=
    (hFx_cd.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable
  have hFxx_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ deriv (fun y ↦ deriv (fun z ↦ F ((t : ℝ), z)) y) (X t ω)) :=
    (hFxx_c.measurable.comp hpath_pred.measurable).stronglyMeasurable
  have hdrift_int :
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ stDrift F μ σ X s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hpath_cont, hX.ae_integrableOn_drift,
      hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hcp hμi hσsqi T
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hFx_cd.continuous.comp hcp).continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hFxx_c.comp hcp).continuousOn
    have hi2 : IntegrableOn (fun s ↦ μ s ω * deriv (fun y ↦ F ((s : ℝ), y)) (X s ω))
        (Ioc 0 T) nnvolume :=
      (((hμi T).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul (max M₁ 0)).mono'
        ((hμi T).aestronglyMeasurable.mul (hFx_cd.continuous.comp hcp).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm |μ s ω| _]
          have h1 : |deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)| ≤ M₁ := by
            simpa [Real.norm_eq_abs] using hM₁ s ⟨zero_le, hs.2⟩
          exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left M₁ 0)) (abs_nonneg _))
    have hi3 : IntegrableOn
        (fun s ↦ (1 / 2) * (σ s ω) ^ 2 *
          deriv (fun y ↦ deriv (fun z ↦ F ((s : ℝ), z)) y) (X s ω)) (Ioc 0 T) nnvolume :=
      (((hσsqi T).const_mul (1 / 2)).const_mul (max M₂ 0)).mono'
        (((hσsqi T).aestronglyMeasurable.const_mul (1 / 2)).mul
          (hFxx_c.comp hcp).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hnn : (0 : ℝ) ≤ (1 / 2) * (σ s ω) ^ 2 := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm ((1 / 2) * (σ s ω) ^ 2) _]
          have h2 : |deriv (fun y ↦ deriv (fun z ↦ F ((s : ℝ), z)) y) (X s ω)| ≤ M₂ := by
            simpa [Real.norm_eq_abs] using hM₂ s ⟨zero_le, hs.2⟩
          exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left M₂ 0)) hnn)
    exact ((hFt_c.comp hcp).integrableOn_Ioc.add hi2).add hi3
  have hdiff_loc : LocallyBrownianIntegrable ℱ P (stDiff F σ X) := by
    refine ⟨hX.locallyBrownianIntegrable_diff.isStronglyPredictable.mul hFx_pred, ?_⟩
    filter_upwards [hpath_cont, hX.locallyBrownianIntegrable_diff.ae_memLp] with ω hcp hm T
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hFx_cd.continuous.comp hcp).continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
    refine (hm'.const_mul (max M₁ 0)).mono
      ((((hX.locallyBrownianIntegrable_diff.isStronglyPredictable.mul hFx_pred).mono
        ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right M₁ 0),
      mul_comm |σ s ω| _]
    have h1 : |deriv (fun y ↦ F ((s : ℝ), y)) (X s ω)| ≤ M₁ := by
      simpa [Real.norm_eq_abs] using hM₁ s ⟨zero_le, hs.2⟩
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left M₁ 0)) (abs_nonneg _)
  have hLHS_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ F ((t : ℝ), X t ω)) :=
    hpath_cont.mono fun _ hcp ↦ hF.continuous.comp hcp
  have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦
      F (0, X 0 ω) + (∫ s in Ioc 0 t, stDrift F μ σ X s ω ∂nnvolume) +
        hW.localItoIntegral (stDiff F σ X) t ω) := by
    filter_upwards [hdrift_int, hW.ae_continuous_localItoIntegral hX.ae_continuous_W hdiff_loc]
      with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI
  refine ⟨hW, hX.ae_continuous_W,
    (hF.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable,
    hLHS_cont, StronglyMeasurable.add
      (StronglyMeasurable.add hFt_pred (hX.stronglyPredictable_drift.mul hFx_pred))
      (((hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2).const_mul (1 / 2)).mul
        hFxx_pred),
    hdrift_int, hdiff_loc, ?_⟩
  simp only [NNReal.coe_zero]
  rw [indist_iff_forall_ae_eq hLHS_cont hRHS_cont]; intro T
  have hcut (R : ℕ) : ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧
      (∀ x, |x| ≤ (R : ℝ) + 1 → χ x = 1) ∧ (∀ x, (R : ℝ) + 2 ≤ |x| → χ x = 0) := by
    obtain ⟨χ, hχ_cd, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
      (isClosed_le continuous_const continuous_abs) (isClosed_le continuous_abs continuous_const)
      (Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
        change (R : ℝ) + 2 ≤ |x| at hx0; change |x| ≤ (R : ℝ) + 1 at hx1; linarith)
    exact ⟨χ, hχ_cd, fun x hx ↦ (hχ1 x).mp hx, fun x hx ↦ (hχ0 x).mp hx⟩
  choose χ hχ_cd hχ_one hχ_zero using hcut
  let FR (R : ℕ) (p : ℝ × ℝ) : ℝ := χ R p.2 * F p
  have hFR_cd (R : ℕ) : ContDiff ℝ 2 (FR R) := ((hχ_cd R).comp contDiff_snd).mul hF
  have hFR_supp (R : ℕ) (t x : ℝ) (hx : (R : ℝ) + 2 ≤ |x|) : FR R (t, x) = 0 := by
    dsimp [FR]; rw [hχ_zero R x hx, zero_mul]
  have hFR_loc (R : ℕ) (t x : ℝ) (hx : |x| < (R : ℝ) + 1) :
      FR R (t, x) = F (t, x) ∧
      deriv (fun s ↦ FR R (s, x)) t = deriv (fun s ↦ F (s, x)) t ∧
      deriv (fun y ↦ FR R (t, y)) x = deriv (fun y ↦ F (t, y)) x ∧
      deriv (fun y ↦ deriv (fun z ↦ FR R (t, z)) y) x =
        deriv (fun y ↦ deriv (fun z ↦ F (t, z)) y) x := by
    have hev_x : (fun y ↦ FR R (t, y)) =ᶠ[𝓝 x] fun y ↦ F (t, y) :=
      Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
        fun y hy ↦ by dsimp [FR]; rw [hχ_one R y hy.le, one_mul]
    have hev_xx : (fun y ↦ deriv (fun z ↦ FR R (t, z)) y) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ F (t, z)) y :=
      Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
        fun y hy ↦ (show (fun z ↦ FR R (t, z)) =ᶠ[𝓝 y] fun z ↦ F (t, z) from
          Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hy)
            fun z (hz : |z| < (R : ℝ) + 1) ↦ by
              dsimp [FR]; rw [hχ_one R z hz.le, one_mul]).deriv_eq
    refine ⟨by dsimp [FR]; rw [hχ_one R x hx.le, one_mul], ?_, hev_x.deriv_eq, hev_xx.deriv_eq⟩
    rw [show (fun s ↦ FR R (s, x)) = fun s ↦ F (s, x) from
      funext fun s ↦ by dsimp [FR]; rw [hχ_one R x hx.le, one_mul]]
  have hHR_loc (R : ℕ) : LocallyBrownianIntegrable ℱ P (stDiff (FR R) σ X) := by
    obtain ⟨_, hFRx_cd, _⟩ := contDiff_partials_two (hFR_cd R)
    exact locallyBrownianIntegrable_mul_of_bdd
      ((hFRx_cd.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable)
      (fun T₀ ↦ by
        obtain ⟨M, hM0, hM⟩ := abs_partial_snd_le_of_supp (hFR_cd R) (hFR_supp R) T₀
        exact ⟨M, hM0, fun s hs ω ↦ hM s hs (X s ω)⟩) hX.locallyBrownianIntegrable_diff
  filter_upwards [hX.ae_continuous_X,
    ae_all_iff.mpr fun R ↦ spaceTime_ito_eval_of_supp hX (hFR_cd R) (by positivity) (hFR_supp R) T,
    ae_all_iff.mpr fun R ↦ (hW.localItoIntegral_sub_indist hX.ae_continuous_W
      (hHR_loc R) hdiff_loc).ae_eq_eval T,
    ae_all_iff.mpr fun R ↦ hW.localItoIntegral_eq_zero_on_event_ae hX.ae_continuous_W
      ((hHR_loc R).sub hdiff_loc) T] with ω hcX hFR_eq hsub_R hzero_R
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcX.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_gt M
  have hX_lt (s : ℝ≥0) (hs : s ∈ Icc 0 T) : |X s ω| < (R : ℝ) + 1 := by
    have h1 : |X s ω| ≤ M := by simpa [Real.norm_eq_abs] using hM s hs
    linarith
  have hInt_eq : ∫ s in Ioc 0 T, stDrift (FR R) μ σ X s ω ∂nnvolume =
      ∫ s in Ioc 0 T, stDrift F μ σ X s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hl := hFR_loc R (s : ℝ) (X s ω) (hX_lt s ⟨zero_le, hs.2⟩)
      dsimp only [stDrift]; rw [hl.2.1, hl.2.2.1, hl.2.2.2]
  have hIto_eq : hW.localItoIntegral (stDiff (FR R) σ X) T ω =
      hW.localItoIntegral (stDiff F σ X) T ω := by
    have hz := hzero_R R fun s hs ↦ by
      dsimp only [Pi.sub_apply, stDiff]
      rw [(hFR_loc R (s : ℝ) (X s ω) (hX_lt s ⟨zero_le, hs.2⟩)).2.2.1, sub_self]
    have hsb := hsub_R R; dsimp only [Pi.sub_apply] at hsb; linarith
  have hR_eval := hFR_eq R
  rw [(hFR_loc R (T : ℝ) (X T ω) (hX_lt T ⟨zero_le, le_rfl⟩)).1,
    (hFR_loc R 0 (X 0 ω) (hX_lt 0 ⟨le_rfl, zero_le⟩)).1, hInt_eq, hIto_eq] at hR_eval
  exact hR_eval

end SpaceTimeIto

end Papers.arxiv_2403_19959

end
end
