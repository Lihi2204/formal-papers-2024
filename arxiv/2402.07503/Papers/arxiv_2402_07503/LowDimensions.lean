module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.LevyProcess.ParametricStable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2402_07503.JumpLaplace

import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Multidimensional Laplace Functional Equations and Low-Dimensional Classifications

This module develops under standard Lean axioms the multidimensional functional-equation core
and low-dimensional ($d = 2, 3$) classification results for independent-coordinate affine short-rate
models built over `Papers.arxiv-2402.07503.JumpLaplace`:

1. **Multidimensional regularly varying Laplace functional equation and Lévy measure
   decomposition**: existence of the power-sum representation
   $c b^2 + J_\mu(b) = \sum_{k=1}^g \eta_k b^{\beta_k}$ with $g \le d$, strictly decreasing
   $\beta_k \in (1, 2]$, and $\eta_k > 0$ (with $1 \le g \le d$ whenever at least one diffusion
   profile component is nontrivial), together with the decomposition of $(c, \mu)$ into a Gaussian
   variance and a finite positive linear combination of spectrally positive $\alpha$-stable Lévy
   measures.
2. **Auxiliary concavity inequalities and low-dimensional classifications**: uniform large-$x$
   concavity inequalities on the plane, the complete two-dimensional functional-equation
   classification in the single-power and two-power regimes, sharpness under equal coordinate
   indices, and the three-dimensional continuous family of distinct two-index generating pairs.

## Main declarations

- `Papers.«arxiv-2402.07503».exists_power_sum_of_generating_laplace_eq`,
  `Papers.«arxiv-2402.07503».exists_pos_power_sum_of_generating_laplace_eq`,
  `Papers.«arxiv-2402.07503».generating_laplace_eq_zero_profile`,
  `Papers.«arxiv-2402.07503».levy_measure_decomposition_of_power_sum`.
- `Papers.«arxiv-2402.07503».rpow_sub_rpow_gt_mul_eventually`,
  `Papers.«arxiv-2402.07503».rpow_sub_rpow_lt_eventually`,
  `Papers.«arxiv-2402.07503».planar_generating_pair_single_power_iff`,
  `Papers.«arxiv-2402.07503».planar_generating_pair_two_powers_iff`,
  `Papers.«arxiv-2402.07503».not_planar_generating_pair_two_powers_of_eq_index`,
  `Papers.«arxiv-2402.07503».threeDimG₁`,
  `Papers.«arxiv-2402.07503».threeDimG₁_apply`,
  `Papers.«arxiv-2402.07503».threeDimG₂`,
  `Papers.«arxiv-2402.07503».threeDimG₂_apply`,
  `Papers.«arxiv-2402.07503».three_dim_generating_pair_eq`,
  `Papers.«arxiv-2402.07503».exists_distinct_three_dim_generating_pairs`.

## Source correspondence

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503`):
- Analytical core of `\label{TwNiez}` and `\label{cor o postaci mu}`:
  `exists_power_sum_of_generating_laplace_eq`, `exists_pos_power_sum_of_generating_laplace_eq`,
  `generating_laplace_eq_zero_profile`, `levy_measure_decomposition_of_power_sum`.
- Analytical core of `\label{tw d=2 independent coord.}`, Section `\ref{proof_d2}`,
  `\label{prop o braku rozwiazan}`, and Section `\ref{section Example in higher dimensions}`:
  `rpow_sub_rpow_gt_mul_eventually`, `rpow_sub_rpow_lt_eventually`,
  `planar_generating_pair_single_power_iff`, `planar_generating_pair_two_powers_iff`,
  `not_planar_generating_pair_two_powers_of_eq_index`, `threeDimG₁`, `threeDimG₂`,
  `three_dim_generating_pair_eq`, `exists_distinct_three_dim_generating_pairs`.

## Formalization notes

- In `\label{TwNiez}` under assumption `\eqref{ass2}` ($G(0) = 0$), the identically zero profile
  $G \equiv 0$ satisfies the generating Laplace equation with $c = 0$ and $\mu = 0$, corresponding
  to $g = 0$ active power terms; `exists_power_sum_of_generating_laplace_eq` covers general
  $0 \le g \le d$, `exists_pos_power_sum_of_generating_laplace_eq` isolates $1 \le g \le d$ under
  $\exists i, \exists x > 0, 0 < G_i(x)$, and `generating_laplace_eq_zero_profile` records the
  $G \equiv 0$ boundary witness.
- In `\label{tw d=2 independent coord.}` Part II, strict inequality $\alpha_1 > \alpha_2$ between
  the regular-variation indices of the two driving coordinates is required (verified by
  `not_planar_generating_pair_two_powers_of_eq_index`).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Multidimensional Regularly Varying Laplace Equation and Lévy Measure Decomposition -/

private lemma eventually_laplace_scale_est {q α b ε' : ℝ} {ν : Measure ℝ} {G : ℝ → ℝ}
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q ν) α)
    (hGc : ContinuousOn G (Ici 0)) (hG0 : G 0 = 0) (hGnn : ∀ x ≥ 0, 0 ≤ G x)
    (hb : 0 < b) (hε' : 0 < ε') :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |levyMartingaleLaplaceExponent q ν (b * G x) -
        b ^ α * levyMartingaleLaplaceExponent q ν (G x)| ≤
        ε' * levyMartingaleLaplaceExponent q ν (G x) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (hrv.eventually_pos.and ((hrv.tendsto_div hb).eventually (Metric.ball_mem_nhds _ hε')))
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    simpa [hG0] using ((hGc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
  filter_upwards [self_mem_nhdsWithin,
    hG_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with x (hx : 0 < x) hball
  rcases (hGnn x hx.le).eq_or_lt with h0 | hpos
  · simp [← h0]
  · obtain ⟨hJp, hest⟩ := hδ ⟨hball, hpos⟩
    rw [Real.dist_eq, abs_lt] at hest
    rw [abs_le]
    constructor
    · have := mul_lt_mul_of_pos_right hest.1 hJp
      rw [sub_mul, div_mul_cancel₀ _ hJp.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right hest.2 hJp
      rw [sub_mul, div_mul_cancel₀ _ hJp.ne'] at this; linarith

/-- Analytical core of the multidimensional independent-coordinate classification: if
$\sum_{i=1}^d J_i(b G_i(x)) = x (c b^2 + J_\mu(b))$ for all $x, b \ge 0$, where each $J_i$ is a
spectrally positive Lévy-martingale Laplace exponent regularly varying at $0^+$ of index
$\alpha_i$ and each $G_i$ is continuous and nonnegative on $[0, \infty)$ with $G_i(0) = 0$, then
$c b^2 + J_\mu(b) = \sum_{k=1}^g \eta_k b^{\beta_k}$ for all $b \ge 0$, with $g \le d$, strictly
decreasing $\beta_k \in (1, 2]$ selected from $\{\alpha_i\}$, and $\eta_k > 0$. -/
theorem exists_power_sum_of_generating_laplace_eq {d : ℕ}
    {q : Fin d → ℝ} {ν : Fin d → Measure ℝ} {α : Fin d → ℝ} {G : Fin d → ℝ → ℝ}
    {c : ℝ} {μ : Measure ℝ}
    (hq : ∀ i, 0 ≤ q i) (hν : ∀ i, IsPosMartingaleJumpMeasure (ν i))
    (hrv : ∀ i, Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (q i) (ν i))
      (α i))
    (hG_cont : ∀ i, ContinuousOn (G i) (Ici 0))
    (hG_zero : ∀ i, G i 0 = 0)
    (hG_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ G i x)
    (hc : 0 ≤ c) (hμ : IsPosMartingaleJumpMeasure μ)
    (heq : ∀ x ≥ 0, ∀ b ≥ 0,
      ∑ i : Fin d, levyMartingaleLaplaceExponent (q i) (ν i) (b * G i x) =
        x * (c * b ^ 2 + jumpLaplaceExponent μ b)) :
    ∃ (g : ℕ) (β η : Fin g → ℝ),
      g ≤ d ∧ StrictAnti β ∧ (∀ k, β k ∈ Ioc 1 2) ∧ (∀ k, 0 < η k) ∧ (∀ k, ∃ i, α i = β k) ∧
        ∀ b ≥ 0, c * b ^ 2 + jumpLaplaceExponent μ b = ∑ k : Fin g, η k * b ^ (β k) := by
  classical
  let J : Fin d → ℝ → ℝ := fun i ↦ levyMartingaleLaplaceExponent (q i) (ν i)
  let Jtilde : ℝ → ℝ := fun b ↦ c * b ^ 2 + jumpLaplaceExponent μ b
  have hα_Icc : ∀ i, α i ∈ Icc (1 : ℝ) 2 := fun i ↦
    mem_Icc_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent (hq i) (hν i) (hrv i)
  have hsum_one : ∀ x > 0, ∑ i : Fin d, J i (G i x) / x = Jtilde 1 := fun x hx ↦ by
    have h1 := heq x hx.le 1 zero_le_one
    simp only [one_mul] at h1
    rw [← Finset.sum_div, show ∑ i : Fin d, J i (G i x) = x * Jtilde 1 from h1,
      mul_div_cancel_left₀ _ hx.ne']
  have hJtilde1_nn : 0 ≤ Jtilde 1 := add_nonneg (by positivity) (jumpLaplaceExponent_nonneg μ 1)
  have hlim_sum : ∀ b > 0,
      Tendsto (fun x : ℝ ↦ ∑ i : Fin d, b ^ (α i) * (J i (G i x) / x))
        (𝓝[>] 0) (𝓝 (Jtilde b)) := fun b hb ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' : ℝ := ε / (Jtilde 1 + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr fun i ↦
      eventually_laplace_scale_est (hrv i) (hG_cont i) (hG_zero i) (hG_nonneg i) hb hε']
      with x (hx : 0 < x) hx_est
    rw [Real.dist_eq]
    have hJb_eq : Jtilde b = ∑ i : Fin d, J i (b * G i x) / x := by
      have h := heq x hx.le b hb.le
      rw [← Finset.sum_div, show ∑ i : Fin d, J i (b * G i x) = x * Jtilde b from h,
        mul_div_cancel_left₀ _ hx.ne']
    rw [hJb_eq, ← Finset.sum_sub_distrib,
      show (∑ i : Fin d, (b ^ (α i) * (J i (G i x) / x) - J i (b * G i x) / x)) =
        ∑ i : Fin d, (b ^ (α i) * J i (G i x) - J i (b * G i x)) / x from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    calc |∑ i : Fin d, (b ^ (α i) * J i (G i x) - J i (b * G i x)) / x|
        ≤ ∑ i : Fin d, |(b ^ (α i) * J i (G i x) - J i (b * G i x)) / x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |J i (b * G i x) - b ^ (α i) * J i (G i x)| / x :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [abs_div, abs_of_pos hx, abs_sub_comm]
      _ ≤ ∑ i : Fin d, ε' * (J i (G i x) / x) := Finset.sum_le_sum fun i _ ↦ by
          simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (hx_est i) hx.le
      _ = ε' * Jtilde 1 := by rw [← Finset.mul_sum, hsum_one x hx]
      _ < ε' * (Jtilde 1 + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
      _ = ε := div_mul_cancel₀ ε (by linarith)
  let S : Finset ℝ := Finset.univ.image α
  let m : ℕ := S.card
  have hm_le : m ≤ d := Finset.card_image_le.trans (by simp)
  let isoS : Fin m ≃o S := S.orderIsoOfFin rfl
  let sVal : Fin m → ℝ := fun r ↦ (isoS r : ℝ)
  have hsVal_mono : StrictMono sVal := fun r₁ r₂ hr ↦ isoS.strictMono hr
  let ηFun : Fin m → ℝ → ℝ := fun r x ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ α i = sVal r), J i (G i x) / x
  have hgroup : ∀ b > 0, ∀ x : ℝ,
      ∑ r : Fin m, b ^ (sVal r) * ηFun r x = ∑ i : Fin d, b ^ (α i) * (J i (G i x) / x) :=
    fun b _ x ↦ by
      calc ∑ r : Fin m, b ^ (sVal r) * ηFun r x
          = ∑ r : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ α i = sVal r),
              b ^ (α i) * (J i (G i x) / x) := Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        _ = ∑ i : Fin d, b ^ (α i) * (J i (G i x) / x) := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext i
              simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
              refine ⟨isoS.symm ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩, ?_⟩
              exact (congr_arg Subtype.val
                (isoS.apply_symm_apply ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩)).symm
            · intro r₁ _ r₂ _ hne
              refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hne (hsVal_mono.injective ?_)
              rw [← (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2]
  let v : Fin m → ℝ := fun r ↦ (2 : ℝ) ^ (sVal r)
  have hv_inj : Function.Injective v :=
    (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective.comp hsVal_mono.injective
  let V : Matrix (Fin m) (Fin m) ℝ := (Matrix.vandermonde v).transpose
  have hV_unit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  let u₀ : Fin m → ℝ := fun j ↦ Jtilde ((2 : ℝ) ^ (j : ℕ))
  have hV_lim : ∀ j : Fin m,
      Tendsto (fun x : ℝ ↦ (V.mulVec (fun r ↦ ηFun r x)) j) (𝓝[>] 0) (𝓝 (u₀ j)) := fun j ↦ by
    have hb_pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) := by positivity
    refine ((hlim_sum _ hb_pos).congr fun x ↦ (hgroup _ hb_pos x).symm).congr fun x ↦ ?_
    simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, v]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ sVal r) (j : ℕ), ← Real.rpow_mul two_pos.le,
      mul_comm (sVal r), Real.rpow_mul two_pos.le, Real.rpow_natCast]
  let ηLim : Fin m → ℝ := V⁻¹.mulVec u₀
  have hη_lim : ∀ r : Fin m, Tendsto (ηFun r) (𝓝[>] 0) (𝓝 (ηLim r)) := fun r ↦ by
    have hsum := tendsto_finset_sum_real Finset.univ
      (fun j x ↦ V⁻¹ r j * (V.mulVec (fun k ↦ ηFun k x)) j) (fun j ↦ V⁻¹ r j * u₀ j)
      fun j _ ↦ (hV_lim j).const_mul _
    refine hsum.congr fun x ↦ ?_
    have hinv : (V⁻¹.mulVec (V.mulVec (fun k ↦ ηFun k x))) r = ηFun r x := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using hinv
  have hη_nn : ∀ r : Fin m, 0 ≤ ηLim r := fun r ↦
    ge_of_tendsto (hη_lim r) (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦
      Finset.sum_nonneg fun i _ ↦ div_nonneg (levyMartingaleLaplaceExponent_nonneg (hq i) (ν i) _)
        hx.le)
  have hJtilde_eq_m : ∀ b > 0, Jtilde b = ∑ r : Fin m, ηLim r * b ^ (sVal r) := fun b hb ↦ by
    have h1 : Tendsto (fun x : ℝ ↦ ∑ r : Fin m, b ^ (sVal r) * ηFun r x) (𝓝[>] 0)
        (𝓝 (∑ r : Fin m, ηLim r * b ^ (sVal r))) := by
      simpa [mul_comm] using (tendsto_finset_sum_real Finset.univ
        (fun r x ↦ b ^ (sVal r) * ηFun r x) (fun r ↦ b ^ (sVal r) * ηLim r)
        fun r _ ↦ (hη_lim r).const_mul (b ^ sVal r))
    exact tendsto_nhds_unique ((hlim_sum b hb).congr fun x ↦ (hgroup b hb x).symm) h1
  let A : Finset (Fin m) := Finset.univ.filter (fun r ↦ 0 < ηLim r)
  let g : ℕ := A.card
  have hg_le : g ≤ d := (Finset.card_le_univ A).trans (by simpa using hm_le)
  let isoA : Fin g ≃o A := A.orderIsoOfFin rfl
  let β : Fin g → ℝ := fun k ↦ sVal (isoA k.rev)
  let η : Fin g → ℝ := fun k ↦ ηLim (isoA k.rev)
  have hβ_anti : StrictAnti β := fun k₁ k₂ hk ↦
    hsVal_mono (Subtype.coe_lt_coe.mpr (isoA.strictMono (Fin.rev_lt_rev.mpr hk)))
  have hη_pos : ∀ k : Fin g, 0 < η k := fun k ↦ (Finset.mem_filter.mp (isoA k.rev).2).2
  have hβ_src : ∀ k : Fin g, ∃ i : Fin d, α i = β k := fun k ↦
    Finset.mem_image.mp (isoS (isoA k.rev)).2 |>.imp fun _ hi ↦ hi.2
  have hsum_active : ∀ b > 0, Jtilde b = ∑ k : Fin g, η k * b ^ (β k) := fun b hb ↦ by
    rw [hJtilde_eq_m b hb]
    have hfilter : ∑ r : Fin m, ηLim r * b ^ (sVal r) = ∑ r ∈ A, ηLim r * b ^ (sVal r) := by
      refine (Finset.sum_subset (Finset.subset_univ A) fun r _ hr ↦ ?_).symm
      have h0 : ηLim r = 0 :=
        le_antisymm (not_lt.mp fun hp ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩))
          (hη_nn r)
      simp [h0]
    rw [hfilter, ← Finset.sum_coe_sort A]
    exact ((Equiv.sum_comp Fin.revPerm (fun k : Fin g ↦ ηLim (isoA k).1 * b ^ sVal (isoA k).1))
      |>.trans (Equiv.sum_comp isoA.toEquiv (fun x : A ↦ ηLim x.1 * b ^ sVal x.1))).symm
  have hβ_Ioc : ∀ k : Fin g, β k ∈ Ioc 1 2 := fun k ↦ by
    obtain ⟨i, hi⟩ := hβ_src k
    have hIcc : β k ∈ Icc 1 2 := hi ▸ hα_Icc i
    refine ⟨lt_of_le_of_ne hIcc.1 fun h1 ↦ ?_, hIcc.2⟩
    have hlim_zero : Tendsto (fun b : ℝ ↦ Jtilde b / b) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : Tendsto (fun b : ℝ ↦ c * b) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul c
      have hadd := hc0.add (tendsto_jumpLaplaceExponent_div_nhdsGT_zero_of_posMartingale hμ)
      rw [add_zero] at hadd
      refine hadd.congr' (eventually_of_mem self_mem_nhdsWithin fun b (hb : 0 < b) ↦ ?_)
      dsimp only [Jtilde]; field_simp [hb.ne']
    have hle_zero : η k ≤ 0 := by
      refine ge_of_tendsto hlim_zero (eventually_of_mem self_mem_nhdsWithin fun b (hb : 0 < b) ↦ ?_)
      rw [hsum_active b hb, Finset.sum_div]
      calc η k = (η k * b ^ (β k)) / b := by
              rw [← h1, Real.rpow_one, mul_div_cancel_right₀ _ hb.ne']
        _ ≤ ∑ j : Fin g, (η j * b ^ (β j)) / b :=
            Finset.single_le_sum (fun j _ ↦ div_nonneg
              (mul_nonneg (hη_pos j).le (Real.rpow_nonneg hb.le _)) hb.le) (Finset.mem_univ k)
    exact not_lt_of_ge hle_zero (hη_pos k)
  refine ⟨g, β, η, hg_le, hβ_anti, hβ_Ioc, hη_pos, hβ_src, fun b hb ↦ ?_⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      jumpLaplaceExponent_zero, add_zero]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [Real.zero_rpow (zero_lt_one.trans (hβ_Ioc k).1).ne', mul_zero]).symm
  · exact hsum_active b hb_pos

/-- Positive-dimension power-sum classification: when additionally $\exists i, \exists x > 0,
0 < G_i(x)$, the active index count satisfies $1 \le g \le d$. -/
theorem exists_pos_power_sum_of_generating_laplace_eq {d : ℕ}
    {q : Fin d → ℝ} {ν : Fin d → Measure ℝ} {α : Fin d → ℝ} {G : Fin d → ℝ → ℝ}
    {c : ℝ} {μ : Measure ℝ}
    (hq : ∀ i, 0 ≤ q i) (hν : ∀ i, IsPosMartingaleJumpMeasure (ν i))
    (hrv : ∀ i, Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (q i) (ν i))
      (α i))
    (hG_cont : ∀ i, ContinuousOn (G i) (Ici 0))
    (hG_zero : ∀ i, G i 0 = 0)
    (hG_nonneg : ∀ i, ∀ x ≥ 0, 0 ≤ G i x)
    (hG_pos : ∃ i : Fin d, ∃ x > 0, 0 < G i x)
    (hc : 0 ≤ c) (hμ : IsPosMartingaleJumpMeasure μ)
    (heq : ∀ x ≥ 0, ∀ b ≥ 0,
      ∑ i : Fin d, levyMartingaleLaplaceExponent (q i) (ν i) (b * G i x) =
        x * (c * b ^ 2 + jumpLaplaceExponent μ b)) :
    ∃ (g : ℕ) (β η : Fin g → ℝ),
      1 ≤ g ∧ g ≤ d ∧ StrictAnti β ∧ (∀ k, β k ∈ Ioc 1 2) ∧ (∀ k, 0 < η k) ∧
        (∀ k, ∃ i, α i = β k) ∧
        ∀ b ≥ 0, c * b ^ 2 + jumpLaplaceExponent μ b = ∑ k : Fin g, η k * b ^ (β k) := by
  obtain ⟨g, β, η, hg_le, hβ_anti, hβ_Ioc, hη_pos, hβ_src, hsum⟩ :=
    exists_power_sum_of_generating_laplace_eq hq hν hrv hG_cont hG_zero hG_nonneg hc hμ heq
  refine ⟨g, β, η, ?_, hg_le, hβ_anti, hβ_Ioc, hη_pos, hβ_src, hsum⟩
  obtain ⟨i₀, x₀, hx₀, hGi₀⟩ := hG_pos
  have hnt := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent
    (hq i₀) (hν i₀) (hrv i₀)
  have hJi₀ : 0 < levyMartingaleLaplaceExponent (q i₀) (ν i₀) (1 * G i₀ x₀) := by
    rw [one_mul]; exact levyMartingaleLaplaceExponent_pos_of_pos (hq i₀) hnt hGi₀
  have hsum_pos : 0 < x₀ * (c * 1 ^ 2 + jumpLaplaceExponent μ 1) := by
    rw [← heq x₀ hx₀.le 1 zero_le_one]
    exact lt_of_lt_of_le hJi₀ (Finset.single_le_sum
      (fun i _ ↦ levyMartingaleLaplaceExponent_nonneg (hq i) (ν i) (1 * G i x₀))
      (Finset.mem_univ i₀))
  have hrhs_pos : 0 < ∑ k : Fin g, η k * (1 : ℝ) ^ (β k) := by
    rw [← hsum 1 zero_le_one]; exact pos_of_mul_pos_right hsum_pos hx₀.le
  by_contra hg0
  have hg_zero : g = 0 := Nat.eq_zero_of_not_pos hg0
  subst hg_zero
  simp at hrhs_pos

/-- Boundary witness for $G \equiv 0$: a standard Brownian coordinate ($q = 1$, $\nu = 0$,
$\alpha = 2$) with identically zero diffusion profile $G \equiv 0$ satisfies all hypotheses of
`exists_power_sum_of_generating_laplace_eq` with $c = 0$ and $\mu = 0$, yet admits no
representation with $1 \le g$ and strictly positive weights $\eta_k > 0$. -/
theorem generating_laplace_eq_zero_profile :
    Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent 1 0) 2 ∧
      (∀ x ≥ 0, ∀ b ≥ 0,
        (∑ _ : Fin 1, levyMartingaleLaplaceExponent 1 0 (b * 0)) =
          x * (0 * b ^ 2 + jumpLaplaceExponent 0 b)) ∧
      ¬ ∃ (g : ℕ) (β η : Fin g → ℝ),
        1 ≤ g ∧ (∀ k, 0 < η k) ∧ ∀ b ≥ 0, (0 : ℝ) = ∑ k : Fin g, η k * b ^ (β k) := by
  refine ⟨⟨eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_, fun c _ ↦ ?_⟩,
    fun x _ b _ ↦ by simp, ?_⟩
  · rw [levyMartingaleLaplaceExponent_def, jumpLaplaceExponent_zero_measure, add_zero]
    positivity
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
    dsimp only
    rw [levyMartingaleLaplaceExponent_def, levyMartingaleLaplaceExponent_def,
      jumpLaplaceExponent_zero_measure, jumpLaplaceExponent_zero_measure,
      add_zero, add_zero, Real.rpow_two]
    field_simp [hu.ne']
  · rintro ⟨g, β, η, hg, hη, h0⟩
    have h1 := h0 1 zero_le_one
    let k₀ : Fin g := ⟨0, hg⟩
    have hpos : 0 < ∑ k : Fin g, η k * (1 : ℝ) ^ (β k) :=
      lt_of_lt_of_le (by simpa using hη k₀) (Finset.single_le_sum
        (fun k _ ↦ by simpa using (hη k).le) (Finset.mem_univ k₀))
    linarith

/-- Decomposition of $(c, \mu)$ from a power-sum representation
$c b^2 + J_\mu(b) = \sum_{k=1}^g \eta_k b^{\beta_k}$ with $1 \le g$, strictly decreasing
$\beta_k \in (1, 2]$, and $\eta_k > 0$: either $\beta_1 < 2$, $c = 0$, and $\mu$ is the sum of $g$
spectrally positive $\beta_k$-stable Lévy measures with scales $\eta_k / c_{\beta_k}$, or
$\beta_1 = 2$, $c = \eta_1$, and $\mu$ is the sum of the remaining $g - 1$ spectrally positive
$\beta_k$-stable Lévy measures. -/
theorem levy_measure_decomposition_of_power_sum {g : ℕ} {β η : Fin g → ℝ} {c : ℝ}
    {μ : Measure ℝ} (hμ : IsPosMartingaleJumpMeasure μ)
    (hg : 1 ≤ g) (hβ_anti : StrictAnti β) (hβ : ∀ k, β k ∈ Ioc 1 2) (hη : ∀ k, 0 < η k)
    (hsum : ∀ b ≥ 0, c * b ^ 2 + jumpLaplaceExponent μ b = ∑ k : Fin g, η k * b ^ (β k)) :
    let k₀ : Fin g := ⟨0, hg⟩
    (c = 0 ∧ (∀ k : Fin g, β k ∈ Ioo 1 2) ∧
      (∀ b ≥ 0, jumpLaplaceExponent μ b = ∑ k : Fin g, η k * b ^ (β k)) ∧
      μ = ∑ k : Fin g,
        ProbabilityTheory.alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k))) ∨
    (β k₀ = 2 ∧ c = η k₀ ∧ (∀ k : Fin g, k ≠ k₀ → β k ∈ Ioo 1 2) ∧
      (∀ b ≥ 0, jumpLaplaceExponent μ b = ∑ k ∈ Finset.univ.erase k₀, η k * b ^ (β k)) ∧
      μ = ∑ k ∈ Finset.univ.erase k₀,
        ProbabilityTheory.alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k))) := by
  let k₀ : Fin g := ⟨0, hg⟩
  have hk₀_lt_of_ne : ∀ {k : Fin g}, k ≠ k₀ → k₀ < k := fun {k} hne ↦
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval))
  have hdiv_lhs : Tendsto (fun b : ℝ ↦ (c * b ^ 2 + jumpLaplaceExponent μ b) / b ^ 2)
      atTop (𝓝 c) := by
    have h1 : Tendsto (fun b : ℝ ↦ c + jumpLaplaceExponent μ b / b ^ 2) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale hμ)
    rw [add_zero] at h1
    exact h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ by
      dsimp only; field_simp [hb.ne'])
  have hterm_lim : ∀ k : Fin g, β k < 2 →
      Tendsto (fun b : ℝ ↦ (η k * b ^ (β k)) / b ^ 2) atTop (𝓝 0) := fun k hk ↦ by
    have h0 : Tendsto (fun b : ℝ ↦ η k * b ^ (β k - 2)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - β k) |>.congr
        fun b ↦ by rw [neg_sub]).const_mul (η k)
    refine h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ ?_)
    dsimp only
    rw [mul_div_assoc, ← Real.rpow_natCast b 2, ← Real.rpow_sub hb, Nat.cast_ofNat]
  have hmeas_sum : ∀ (S : Finset (Fin g)), (∀ k ∈ S, β k ∈ Ioo 1 2) →
      (∀ b ≥ 0, jumpLaplaceExponent μ b = ∑ k ∈ S, η k * b ^ (β k)) →
      μ = ∑ k ∈ S,
        ProbabilityTheory.alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k)) :=
    fun S hS hJ_eq ↦ by
      let νk : Fin g → Measure ℝ := fun k ↦
        ProbabilityTheory.alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k))
      have hνk_pos : ∀ k ∈ S, IsPosMartingaleJumpMeasure (νk k) := fun k hk ↦
        (isNontrivialPosJumpMeasure_alphaStableLevyMeasure (hS k hk).1 (hS k hk).2
          (div_pos (hη k) (canonicalStableConst_pos (hS k hk).1 (hS k hk).2.le)))
          |>.isPosMartingaleJumpMeasure
      refine eq_of_jumpLaplaceExponent_eq hμ (isPosMartingaleJumpMeasure_finsetSum S νk hνk_pos)
        fun b hb ↦ ?_
      rw [hJ_eq b hb.le, jumpLaplaceExponent_finsetSum S νk hνk_pos hb.le]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hc_pos := canonicalStableConst_pos (hS k hk).1 (hS k hk).2.le
      rw [jumpLaplaceExponent_alphaStableLevyMeasure (hS k hk).1 (hS k hk).2
        (div_pos (hη k) hc_pos) hb.le, div_mul_cancel₀ _ hc_pos.ne']
  rcases (hβ k₀).2.eq_or_lt with hk₀_eq | hk₀_lt
  · right
    have hk_lt : ∀ k : Fin g, k ≠ k₀ → β k ∈ Ioo 1 2 := fun k hne ↦
      ⟨(hβ k).1, (hβ_anti (hk₀_lt_of_ne hne)).trans_eq hk₀_eq⟩
    have hrhs_lim : Tendsto (fun b : ℝ ↦ (∑ k : Fin g, η k * b ^ (β k)) / b ^ 2)
        atTop (𝓝 (η k₀)) := by
      have herase : Tendsto
          (fun b : ℝ ↦ ∑ k ∈ Finset.univ.erase k₀, (η k * b ^ (β k)) / b ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_finset_sum_real (Finset.univ.erase k₀)
          (fun k b ↦ (η k * b ^ (β k)) / b ^ 2) (fun _ ↦ 0)
          fun k hk ↦ hterm_lim k (hk_lt k (Finset.ne_of_mem_erase hk)).2)
      have htot : Tendsto
          (fun b : ℝ ↦ η k₀ + ∑ k ∈ Finset.univ.erase k₀, (η k * b ^ (β k)) / b ^ 2)
          atTop (𝓝 (η k₀ + 0)) := tendsto_const_nhds.add herase
      rw [add_zero] at htot
      refine htot.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ ?_)
      dsimp only
      rw [← Finset.sum_erase_add Finset.univ (fun k ↦ η k * b ^ (β k)) (Finset.mem_univ k₀),
        add_comm, add_div, Finset.sum_div, hk₀_eq, Real.rpow_two,
        mul_div_cancel_right₀ _ (sq_pos_of_pos hb).ne']
    have hc_eq : c = η k₀ := tendsto_nhds_unique hdiv_lhs
      (hrhs_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ by
        dsimp only; rw [hsum b hb.le]))
    have hJ_erase : ∀ b ≥ 0, jumpLaplaceExponent μ b =
        ∑ k ∈ Finset.univ.erase k₀, η k * b ^ (β k) := fun b hb ↦ by
      have hs := hsum b hb
      rw [← Finset.sum_erase_add Finset.univ (fun k ↦ η k * b ^ (β k)) (Finset.mem_univ k₀),
        hk₀_eq, Real.rpow_two, ← hc_eq] at hs
      linarith
    exact ⟨hk₀_eq, hc_eq, hk_lt, hJ_erase,
      hmeas_sum _ (fun k hk ↦ hk_lt k (Finset.ne_of_mem_erase hk)) hJ_erase⟩
  · left
    have hk_lt : ∀ k : Fin g, β k ∈ Ioo 1 2 := fun k ↦ by
      rcases eq_or_ne k k₀ with rfl | hne
      · exact ⟨(hβ k₀).1, hk₀_lt⟩
      · exact ⟨(hβ k).1, (hβ_anti (hk₀_lt_of_ne hne)).trans hk₀_lt⟩
    have hrhs_lim : Tendsto (fun b : ℝ ↦ (∑ k : Fin g, η k * b ^ (β k)) / b ^ 2)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun b : ℝ ↦ ∑ k : Fin g, (η k * b ^ (β k)) / b ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_finset_sum_real Finset.univ
          (fun k b ↦ (η k * b ^ (β k)) / b ^ 2) (fun _ ↦ 0)
          fun k _ ↦ hterm_lim k (hk_lt k).2)
      exact h0.congr fun _ ↦ (Finset.sum_div _ _ _).symm
    have hc_eq : c = 0 := tendsto_nhds_unique hdiv_lhs
      (hrhs_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ by
        dsimp only; rw [hsum b hb.le]))
    have hJ_all : ∀ b ≥ 0, jumpLaplaceExponent μ b = ∑ k : Fin g, η k * b ^ (β k) := fun b hb ↦ by
      have hs := hsum b hb; rw [hc_eq, zero_mul, zero_add] at hs; exact hs
    exact ⟨hc_eq, hk_lt, hJ_all, hmeas_sum _ (fun k _ ↦ hk_lt k) hJ_all⟩

/-! ### 2. Auxiliary Concavity Inequalities and Low-Dimensional Classifications -/

/-- Strict concavity auxiliary inequality on the plane: for $a, b, c, d > 0$ and
$\gamma \in (0, 1)$, there exists $M > 0$ such that for all $x \ge M$ and all
$z \in [0, \frac{b}{c} x]$, $(d z)^\gamma + (b x - c z)^\gamma < a x$ and
$(a x - (b x - c z)^\gamma)^{1 / \gamma} - d z > 0$. -/
theorem rpow_sub_rpow_gt_mul_eventually {a b c d γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ M > 0, ∀ x ≥ M, ∀ z ∈ Icc 0 (b / c * x),
      (d * z) ^ γ + (b * x - c * z) ^ γ < a * x ∧
        0 < (a * x - (b * x - c * z) ^ γ) ^ (γ⁻¹) - d * z := by
  let C : ℝ := (d * (b / c)) ^ γ + b ^ γ
  have hC_pos : 0 < C := by positivity
  let M : ℝ := (C / a) ^ ((1 - γ)⁻¹) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun x hx z hz ↦ ?_⟩
  have hx_pos : 0 < x := hM_pos.trans_le hx
  have hx_gt : (C / a) ^ ((1 - γ)⁻¹) < x := by dsimp [M] at hx; linarith
  have hpow_lt : C / a < x ^ (1 - γ) := by
    have h0 : 0 ≤ C / a := by positivity
    calc C / a = ((C / a) ^ ((1 - γ)⁻¹)) ^ (1 - γ) := by
          rw [← Real.rpow_mul h0, inv_mul_cancel₀ (by linarith : 1 - γ ≠ 0), Real.rpow_one]
      _ < x ^ (1 - γ) := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) hx_gt (by linarith)
  have hCx_lt : C * x ^ γ < a * x := by
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt ha)
      (Real.rpow_pos_of_pos hx_pos γ)
    rw [mul_div_cancel₀ _ ha.ne', mul_assoc, ← Real.rpow_add hx_pos,
      show 1 - γ + γ = 1 by ring, Real.rpow_one] at hmul
    linarith
  have hdz_le : (d * z) ^ γ ≤ (d * (b / c)) ^ γ * x ^ γ := by
    rw [← Real.mul_rpow (by positivity) hx_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hd.le hz.1)
      (by nlinarith [mul_le_mul_of_nonneg_left hz.2 hd.le]) hγ0.le
  have hbx_nn : 0 ≤ b * x - c * z := by
    have hcz : c * z ≤ b * x :=
      (mul_le_mul_of_nonneg_left hz.2 hc.le).trans_eq (by field_simp [hc.ne'])
    linarith
  have hbx_le : (b * x - c * z) ^ γ ≤ b ^ γ * x ^ γ := by
    rw [← Real.mul_rpow hb.le hx_pos.le]
    exact Real.rpow_le_rpow hbx_nn (by nlinarith [hz.1]) hγ0.le
  have hsum_lt : (d * z) ^ γ + (b * x - c * z) ^ γ < a * x := by
    calc (d * z) ^ γ + (b * x - c * z) ^ γ
        ≤ (d * (b / c)) ^ γ * x ^ γ + b ^ γ * x ^ γ := add_le_add hdz_le hbx_le
      _ = C * x ^ γ := by dsimp [C]; ring
      _ < a * x := hCx_lt
  refine ⟨hsum_lt, sub_pos.mpr ?_⟩
  have hdz_nn : 0 ≤ d * z := mul_nonneg hd.le hz.1
  calc d * z = ((d * z) ^ γ) ^ (γ⁻¹) := by
        rw [← Real.rpow_mul hdz_nn, mul_inv_cancel₀ hγ0.ne', Real.rpow_one]
    _ < (a * x - (b * x - c * z) ^ γ) ^ (γ⁻¹) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hdz_nn γ) (by linarith) (inv_pos.mpr hγ0)

/-- Strict two-exponent domination on the plane: for $a, b, c, d > 0$ and
$2 \ge \alpha_1 > \alpha_2 > 1$, there exists $M > 0$ such that for all $x \ge M$ and all
$y \in [0, \min((b x / c)^{1 / \alpha_1}, (a x / d)^{1 / \alpha_2})]$,
$(b x - c y^{\alpha_1})^{1 / \alpha_1} < (a x - d y^{\alpha_2})^{1 / \alpha_2}$. -/
theorem rpow_sub_rpow_lt_eventually {a b c d α₁ α₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁) :
    ∃ M > 0, ∀ x ≥ M,
      ∀ y ∈ Icc 0 (min ((b / c * x) ^ (α₁⁻¹)) ((a / d * x) ^ (α₂⁻¹))),
        (b * x - c * y ^ α₁) ^ (α₁⁻¹) < (a * x - d * y ^ α₂) ^ (α₂⁻¹) := by
  have hα₁_pos : 0 < α₁ := (zero_lt_one.trans hα₂).trans hα₁₂
  have hα₂_pos : 0 < α₂ := zero_lt_one.trans hα₂
  let γ : ℝ := α₂ / α₁
  have hγ0 : 0 < γ := div_pos hα₂_pos hα₁_pos
  have hγ1 : γ < 1 := (div_lt_one hα₁_pos).mpr hα₁₂
  let d' : ℝ := d ^ (γ⁻¹)
  have hd' : 0 < d' := Real.rpow_pos_of_pos hd _
  obtain ⟨M, hM, haux⟩ := rpow_sub_rpow_gt_mul_eventually ha hb hc hd' hγ0 hγ1
  refine ⟨M, hM, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := hM.trans_le hx
  let z : ℝ := y ^ α₁
  have hz_mem : z ∈ Icc 0 (b / c * x) := by
    refine ⟨Real.rpow_nonneg hy.1 α₁, ?_⟩
    calc y ^ α₁ ≤ ((b / c * x) ^ (α₁⁻¹)) ^ α₁ :=
          Real.rpow_le_rpow hy.1 (hy.2.trans (min_le_left _ _)) hα₁_pos.le
      _ = b / c * x := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one]
  have hlt := (haux x hx z hz_mem).1
  have hd'z : (d' * z) ^ γ = d * y ^ α₂ := by
    rw [Real.mul_rpow hd'.le hz_mem.1]
    have hd'_pow : d' ^ γ = d := by
      dsimp [d']; rw [← Real.rpow_mul hd.le, inv_mul_cancel₀ hγ0.ne', Real.rpow_one]
    have hz_pow : z ^ γ = y ^ α₂ := by
      dsimp [z, γ]; rw [← Real.rpow_mul hy.1, mul_div_cancel₀ _ hα₁_pos.ne']
    rw [hd'_pow, hz_pow]
  rw [hd'z] at hlt
  have hbx_nn : 0 ≤ b * x - c * y ^ α₁ := by
    have hcz : c * z ≤ b * x :=
      (mul_le_mul_of_nonneg_left hz_mem.2 hc.le).trans_eq (by field_simp [hc.ne'])
    dsimp [z] at hcz; linarith
  calc (b * x - c * y ^ α₁) ^ (α₁⁻¹)
      = ((b * x - c * y ^ α₁) ^ γ) ^ (α₂⁻¹) := by
          rw [← Real.rpow_mul hbx_nn]; congr 1; dsimp [γ]; field_simp [hα₁_pos.ne', hα₂_pos.ne']
    _ < (a * x - d * y ^ α₂) ^ (α₂⁻¹) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hbx_nn γ) (by dsimp [z] at hlt; linarith)
          (inv_pos.mpr hα₂_pos)

private lemma eq_power_sum_of_nonconst_ratio (q₂ : ℝ) {ν₂ : Measure ℝ}
    {G₁ G₂ J₁ : ℝ → ℝ} (hν₂ : IsPosMartingaleJumpMeasure ν₂)
    (hG₁_pos : ∀ x > 0, 0 < G₁ x) (hG₂_pos : ∀ x > 0, 0 < G₂ x)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G₂ x / G₁ x) (Ioi 0))
    (h_not_const : ¬ ∀ x > 0, G₂ x / G₁ x = G₂ 1 / G₁ 1)
    {N : ℕ} {β η : Fin N → ℝ} (hβ_inj : Function.Injective β) (hβ : ∀ k, 1 < β k)
    (heq : ∀ x > 0, ∀ b ≥ 0,
      J₁ (b * G₁ x) + levyMartingaleLaplaceExponent q₂ ν₂ (b * G₂ x) =
        x * ∑ k : Fin N, η k * b ^ (β k)) :
    ∃ d : Fin N → ℝ,
      ∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = ∑ k : Fin N, d k * b ^ (β k) := by
  let J₂ := levyMartingaleLaplaceExponent q₂ ν₂
  have hJ₂_diff : ∀ u > 0, DifferentiableAt ℝ J₂ u := fun u hu ↦
    (hasDerivAt_levyMartingaleLaplaceExponent hν₂ hu).differentiableAt
  let r : ℝ → ℝ := fun x ↦ G₂ x / G₁ x
  have hr_pos : ∀ x > 0, 0 < r x := fun x hx ↦ div_pos (hG₂_pos x hx) (hG₁_pos x hx)
  have hr_diff : ∀ x > 0, DifferentiableAt ℝ r x := fun x hx ↦
    (h_ratio_c1.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
  have hex_x₀ : ∃ x₀ > 0, deriv r x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact h_not_const (eq_const_on_Ioi_of_deriv_zero hr_diff hall)
  obtain ⟨x₀, hx₀_pos, hr'_ne⟩ := hex_x₀
  let w : Fin N → ℝ → ℝ := fun k x ↦ η k * (x / (G₁ x) ^ (β k))
  have hsub₁ : ∀ x > 0, ∀ b > 0,
      J₁ b + J₂ (b * r x) = ∑ k : Fin N, w k x * b ^ (β k) := fun x hx b hb ↦ by
    have hG₁x := hG₁_pos x hx
    have h := heq x hx (b / G₁ x) (div_nonneg hb.le hG₁x.le)
    rw [div_mul_cancel₀ _ hG₁x.ne', show b / G₁ x * G₂ x = b * r x by dsimp [r]; ring,
      Finset.mul_sum] at h
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp [w]; rw [Real.div_rpow hb.le hG₁x.le]; ring
  let v : Fin N → ℝ := fun k ↦ (2 : ℝ) ^ (β k)
  have hv_inj : Function.Injective v :=
    (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective.comp hβ_inj
  let V : Matrix (Fin N) (Fin N) ℝ := (Matrix.vandermonde v).transpose
  have hV_unit : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  let bGrid : Fin N → ℝ := fun j ↦ (2 : ℝ) ^ (j : ℕ)
  have hw_eq : ∀ k : Fin N, EqOn (w k)
      (fun x ↦ ∑ j : Fin N, V⁻¹ k j * (J₁ (bGrid j) + J₂ (bGrid j * r x))) (Ioi 0) :=
    fun k x hx ↦ by
      have hgrid : ∀ j : Fin N,
          J₁ (bGrid j) + J₂ (bGrid j * r x) = (V.mulVec (fun l ↦ w l x)) j := fun j ↦ by
        rw [hsub₁ x hx (bGrid j) (by positivity)]
        simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply,
          Matrix.vandermonde_apply, v, bGrid]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ β l) (j : ℕ), ← Real.rpow_mul two_pos.le,
          mul_comm (β l), Real.rpow_mul two_pos.le, Real.rpow_natCast]
        ring
      simp_rw [hgrid]
      have hinv : (V⁻¹.mulVec (V.mulVec (fun l ↦ w l x))) k = w k x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using hinv.symm
  have hw_diff : ∀ k : Fin N, HasDerivAt (w k) (deriv (w k) x₀) x₀ := fun k ↦ by
    have hd : DifferentiableAt ℝ
        (fun x ↦ ∑ j : Fin N, V⁻¹ k j * (J₁ (bGrid j) + J₂ (bGrid j * r x))) x₀ := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have harg_pos : 0 < bGrid j * r x₀ := mul_pos (by positivity) (hr_pos x₀ hx₀_pos)
      have hcomp : DifferentiableAt ℝ (fun x ↦ J₂ (bGrid j * r x)) x₀ :=
        DifferentiableAt.comp x₀ (hJ₂_diff _ harg_pos) ((hr_diff x₀ hx₀_pos).const_mul (bGrid j))
      exact ((differentiableAt_const _).add hcomp).const_mul _
    exact (hd.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx₀_pos) (hw_eq k))).hasDerivAt
  have hd_ident : ∀ b > 0,
      deriv J₂ (b * r x₀) * (b * deriv r x₀) = ∑ k : Fin N, deriv (w k) x₀ * b ^ (β k) :=
    fun b hb ↦ by
      have hd_l : HasDerivAt (fun x ↦ J₁ b + J₂ (b * r x))
          (deriv J₂ (b * r x₀) * (b * deriv r x₀)) x₀ := by
        have h1 : HasDerivAt (fun x ↦ b * r x) (b * deriv r x₀) x₀ :=
          (hr_diff x₀ hx₀_pos).hasDerivAt.const_mul b
        have h2 : HasDerivAt (fun x ↦ J₂ (b * r x))
            (deriv J₂ (b * r x₀) * (b * deriv r x₀)) x₀ :=
          HasDerivAt.comp (h₂ := J₂) (h := fun x ↦ b * r x) x₀
            (hJ₂_diff _ (mul_pos hb (hr_pos x₀ hx₀_pos))).hasDerivAt h1
        exact ((hasDerivAt_const x₀ (J₁ b)).add h2).congr_deriv (zero_add _)
      have hd_r : HasDerivAt (fun x ↦ ∑ k : Fin N, w k x * b ^ (β k))
          (∑ k : Fin N, deriv (w k) x₀ * b ^ (β k)) x₀ :=
        HasDerivAt.fun_sum fun k _ ↦ (hw_diff k).mul_const (b ^ (β k))
      exact (hd_l.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx₀_pos) fun x hx ↦ (hsub₁ x hx b hb).symm)).unique hd_r
  let r₀ : ℝ := r x₀
  have hr₀_pos : 0 < r₀ := hr_pos x₀ hx₀_pos
  let d : Fin N → ℝ := fun k ↦ deriv (w k) x₀ / (β k * r₀ ^ (β k - 1) * deriv r x₀)
  have hJ₂_deriv : ∀ u > 0, deriv J₂ u = ∑ k : Fin N, d k * β k * u ^ (β k - 1) := fun u hu ↦ by
    have hb_pos : 0 < u / r₀ := div_pos hu hr₀_pos
    have hid := hd_ident (u / r₀) hb_pos
    rw [div_mul_cancel₀ _ hr₀_pos.ne'] at hid
    rw [eq_div_iff (mul_ne_zero hb_pos.ne' hr'_ne) |>.mpr hid, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [d]
    have hβk_pos : 0 < β k := zero_lt_one.trans (hβ k)
    have hrpow : (u / r₀) ^ (β k) = (u / r₀) * (u ^ (β k - 1) / r₀ ^ (β k - 1)) := by
      rw [Real.div_rpow hu.le hr₀_pos.le,
        show u / r₀ * (u ^ (β k - 1) / r₀ ^ (β k - 1)) =
          (u ^ (1 : ℝ) * u ^ (β k - 1)) / (r₀ ^ (1 : ℝ) * r₀ ^ (β k - 1)) by
            rw [Real.rpow_one, Real.rpow_one]; ring,
        ← Real.rpow_add hu, ← Real.rpow_add hr₀_pos, show 1 + (β k - 1) = β k by ring]
    rw [hrpow]
    have hrpow_ne : r₀ ^ (β k - 1) ≠ 0 := (Real.rpow_pos_of_pos hr₀_pos _).ne'
    field_simp [hu.ne', hr₀_pos.ne', hr'_ne, hβk_pos.ne', hrpow_ne]
  let P : ℝ → ℝ := fun u ↦ ∑ k : Fin N, d k * u ^ (β k)
  have hP_cont : Continuous P := by
    have hterm : ∀ k : Fin N, Continuous (fun u : ℝ ↦ d k * u ^ (β k)) := fun k ↦
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (zero_lt_one.trans (hβ k)).le).const_mul _
    fun_prop
  have hdiff0 : ContinuousOn (fun u ↦ J₂ u - P u) (Ici 0) :=
    (continuousOn_levyMartingaleLaplaceExponent q₂ hν₂).sub hP_cont.continuousOn
  have hval0 : J₂ 0 - P 0 = 0 := by
    simp [J₂, P, fun k ↦ Real.zero_rpow (zero_lt_one.trans (hβ k)).ne']
  have hderiv0 : ∀ u > 0, HasDerivAt (fun x ↦ J₂ x - P x) 0 u := fun u hu ↦ by
    have hP_d : HasDerivAt P (∑ k : Fin N, d k * β k * u ^ (β k - 1)) u :=
      HasDerivAt.fun_sum fun k _ ↦
        ((Real.hasDerivAt_rpow_const (p := β k) (Or.inl hu.ne')).const_mul (d k)).congr_deriv
          (by ring)
    have hJ₂_d : HasDerivAt J₂ (deriv J₂ u) u := (hJ₂_diff u hu).hasDerivAt
    rw [hJ₂_deriv u hu] at hJ₂_d
    exact (hJ₂_d.sub hP_d).congr_deriv (sub_self _)
  exact ⟨d, fun b hb ↦
    sub_eq_zero.mp (eq_zero_on_Ici_of_hasDerivAt_zero hdiff0 hval0 hderiv0 b hb)⟩

private lemma eq_power_sum_pair_of_nonconst_ratio (q₁ q₂ : ℝ) {ν₁ ν₂ : Measure ℝ}
    {G₁ G₂ : ℝ → ℝ} (hν₁ : IsPosMartingaleJumpMeasure ν₁) (hν₂ : IsPosMartingaleJumpMeasure ν₂)
    (hG₁_pos : ∀ x > 0, 0 < G₁ x) (hG₂_pos : ∀ x > 0, 0 < G₂ x)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G₂ x / G₁ x) (Ioi 0))
    (h_not_const : ¬ ∀ x > 0, G₂ x / G₁ x = G₂ 1 / G₁ 1)
    {N : ℕ} {β η : Fin N → ℝ} (hβ_inj : Function.Injective β) (hβ : ∀ k, 1 < β k)
    (heq : ∀ x > 0, ∀ b ≥ 0,
      levyMartingaleLaplaceExponent q₁ ν₁ (b * G₁ x) +
        levyMartingaleLaplaceExponent q₂ ν₂ (b * G₂ x) =
        x * ∑ k : Fin N, η k * b ^ (β k)) :
    ∃ (c d : Fin N → ℝ),
      (∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ b = ∑ k : Fin N, c k * b ^ (β k)) ∧
      (∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = ∑ k : Fin N, d k * b ^ (β k)) := by
  obtain ⟨d, hd⟩ := eq_power_sum_of_nonconst_ratio q₂ hν₂ hG₁_pos hG₂_pos h_ratio_c1 h_not_const
    hβ_inj hβ heq
  have h_inv_c1 : ContDiffOn ℝ 1 (fun x ↦ G₁ x / G₂ x) (Ioi 0) :=
    (h_ratio_c1.inv fun x hx ↦ (div_pos (hG₂_pos x hx) (hG₁_pos x hx)).ne').congr
      fun x _ ↦ (inv_div _ _).symm
  have h_inv_not_const : ¬ ∀ x > 0, G₁ x / G₂ x = G₁ 1 / G₂ 1 := fun hc ↦
    h_not_const fun x hx ↦ by simpa [inv_div] using congr_arg Inv.inv (hc x hx)
  obtain ⟨c, hc⟩ := eq_power_sum_of_nonconst_ratio q₁ hν₁ hG₂_pos hG₁_pos h_inv_c1 h_inv_not_const
    hβ_inj hβ fun x hx b hb ↦ by rw [add_comm]; exact heq x hx b hb
  exact ⟨c, d, hc, hd⟩

/-- Planar ($d = 2$) single-power generating pair classification under strictly positive components
and $G_2 / G_1 \in C^1(0, \infty)$: for two spectrally positive Lévy-martingale Laplace exponents
$J_1, J_2$ regularly varying at $0^+$ of indices $2 \ge \alpha_1 \ge \alpha_2 > 1$ and $\eta_1 > 0$,
$J_1(b G_1(x)) + J_2(b G_2(x)) = \eta_1 x b^{\alpha_1}$ holds for all $x, b \ge 0$ if and only if
either:
1. *(Collinear case)* there exist $g_1 > 0$, $g_2 > 0$, and $c_0 > 0$ such that
   $J_1(g_1 b) + J_2(g_2 b) = c_{\alpha_1} b^{\alpha_1}$ for all $b \ge 0$,
   $c_0 = (\eta_1 / c_{\alpha_1})^{1 / \alpha_1}$, $G_1(x) = c_0 x^{1 / \alpha_1} g_1$, and
   $G_2(x) = c_0 x^{1 / \alpha_1} g_2$ for all $x \ge 0$; or
2. *(Non-collinear equal-index case)* $\alpha_1 = \alpha_2$, and there exist $c_1 > 0$ and $c_2 > 0$
   such that $J_1(b) = c_1 b^{\alpha_1}$ and $J_2(b) = c_2 b^{\alpha_1}$ for all $b \ge 0$, and
   $c_1 G_1(x)^{\alpha_1} + c_2 G_2(x)^{\alpha_1} = \eta_1 x$ for all $x \ge 0$. -/
theorem planar_generating_pair_single_power_iff
    {q₁ q₂ α₁ α₂ η₁ : ℝ} {ν₁ ν₂ : Measure ℝ} {G₁ G₂ : ℝ → ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hν₁ : IsPosMartingaleJumpMeasure ν₁) (hν₂ : IsPosMartingaleJumpMeasure ν₂)
    (hrv₁ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₁ ν₁) α₁)
    (hrv₂ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₂ ν₂) α₂)
    (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) (hα₁ : α₁ ≤ 2)
    (hG₁_zero : G₁ 0 = 0) (hG₂_zero : G₂ 0 = 0)
    (hG₁_pos : ∀ x > 0, 0 < G₁ x) (hG₂_pos : ∀ x > 0, 0 < G₂ x)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G₂ x / G₁ x) (Ioi 0))
    (hη₁ : 0 < η₁) :
    (∀ x ≥ 0, ∀ b ≥ 0,
      levyMartingaleLaplaceExponent q₁ ν₁ (b * G₁ x) +
        levyMartingaleLaplaceExponent q₂ ν₂ (b * G₂ x) = η₁ * x * b ^ α₁) ↔
      ((∃ g₁ > 0, ∃ g₂ > 0,
          let c₀ := (η₁ / canonicalStableConst α₁) ^ (α₁⁻¹)
          (∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ (g₁ * b) +
              levyMartingaleLaplaceExponent q₂ ν₂ (g₂ * b) =
              canonicalStableConst α₁ * b ^ α₁) ∧
            ∀ x ≥ 0, G₁ x = c₀ * x ^ (α₁⁻¹) * g₁ ∧ G₂ x = c₀ * x ^ (α₁⁻¹) * g₂) ∨
        (α₁ = α₂ ∧ ∃ c₁ > 0, ∃ c₂ > 0,
          (∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ b = c₁ * b ^ α₁) ∧
          (∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = c₂ * b ^ α₁) ∧
          ∀ x ≥ 0, c₁ * (G₁ x) ^ α₁ + c₂ * (G₂ x) ^ α₁ = η₁ * x)) := by
  have hα₁_gt1 : 1 < α₁ := hα₂.trans_le hα₁₂
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁_gt1
  have hcα_pos : 0 < canonicalStableConst α₁ := canonicalStableConst_pos hα₁_gt1 hα₁
  have hnt₁ := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent hq₁ hν₁ hrv₁
  have hnt₂ := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent hq₂ hν₂ hrv₂
  have hG₁_nn : ∀ x ≥ 0, 0 ≤ G₁ x := fun x hx ↦
    hx.eq_or_lt.elim (fun h ↦ by simp [← h, hG₁_zero]) fun h ↦ (hG₁_pos x h).le
  have hG₂_nn : ∀ x ≥ 0, 0 ≤ G₂ x := fun x hx ↦
    hx.eq_or_lt.elim (fun h ↦ by simp [← h, hG₂_zero]) fun h ↦ (hG₂_pos x h).le
  constructor
  · intro heq
    by_cases hconst : ∀ x > 0, G₂ x / G₁ x = G₂ 1 / G₁ 1
    · left
      let c₀ : ℝ := (η₁ / canonicalStableConst α₁) ^ (α₁⁻¹)
      have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hη₁ hcα_pos) _
      have hc₀_pow : c₀ ^ α₁ = η₁ / canonicalStableConst α₁ := by
        dsimp [c₀]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one]
      let g₁ : ℝ := G₁ 1 / c₀
      let g₂ : ℝ := G₂ 1 / c₀
      have hg₁_pos : 0 < g₁ := div_pos (hG₁_pos 1 one_pos) hc₀_pos
      have hg₂_pos : 0 < g₂ := div_pos (hG₂_pos 1 one_pos) hc₀_pos
      have hG₂_eq : ∀ x ≥ 0, G₂ x = (g₂ / g₁) * G₁ x := fun x hx ↦ by
        rcases hx.eq_or_lt with rfl | hx_pos
        · simp [hG₁_zero, hG₂_zero]
        · have hg_div : g₂ / g₁ = G₂ 1 / G₁ 1 := by dsimp [g₁, g₂]; field_simp [hc₀_pos.ne']
          rw [hg_div, div_eq_iff (hG₁_pos x hx_pos).ne' |>.mp (hconst x hx_pos), mul_comm]
      have hsum_one : ∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ (g₁ * b) +
          levyMartingaleLaplaceExponent q₂ ν₂ (g₂ * b) = canonicalStableConst α₁ * b ^ α₁ :=
        fun b hb ↦ by
          have h := heq 1 zero_le_one (b / c₀) (div_nonneg hb hc₀_pos.le)
          rw [show b / c₀ * G₁ 1 = g₁ * b by dsimp [g₁]; ring,
            show b / c₀ * G₂ 1 = g₂ * b by dsimp [g₂]; ring,
            mul_one, Real.div_rpow hb hc₀_pos.le, hc₀_pow] at h
          calc levyMartingaleLaplaceExponent q₁ ν₁ (g₁ * b) +
                levyMartingaleLaplaceExponent q₂ ν₂ (g₂ * b)
              = η₁ * (b ^ α₁ / (η₁ / canonicalStableConst α₁)) := h
            _ = canonicalStableConst α₁ * b ^ α₁ := by field_simp [hη₁.ne', hcα_pos.ne']
      refine ⟨g₁, hg₁_pos, g₂, hg₂_pos, hsum_one, fun x hx ↦ ?_⟩
      have hG₁_form : G₁ x = c₀ * x ^ (α₁⁻¹) * g₁ := by
        rcases hx.eq_or_lt with rfl | hx_pos
        · simp [hG₁_zero, Real.zero_rpow (inv_pos.mpr hα₁_pos).ne']
        · let s : ℝ := G₁ x / g₁
          have hs_pos : 0 < s := div_pos (hG₁_pos x hx_pos) hg₁_pos
          have heval := heq x hx 1 zero_le_one
          rw [show 1 * G₁ x = g₁ * s by dsimp [s]; field_simp [hg₁_pos.ne'],
            show 1 * G₂ x = g₂ * s by
              rw [one_mul, hG₂_eq x hx]; dsimp [s]; field_simp [hg₁_pos.ne'],
            hsum_one s hs_pos.le, Real.one_rpow, mul_one] at heval
          have hs_pow : s ^ α₁ = (c₀ * x ^ (α₁⁻¹)) ^ α₁ := by
            rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hx _),
              ← Real.rpow_mul hx, inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one, hc₀_pow,
              div_mul_eq_mul_div]
            exact eq_div_of_mul_eq hcα_pos.ne' (by linarith)
          have hs_eq : s = c₀ * x ^ (α₁⁻¹) := by
            calc s = (s ^ α₁) ^ (α₁⁻¹) := by
                  rw [← Real.rpow_mul hs_pos.le, mul_inv_cancel₀ hα₁_pos.ne', Real.rpow_one]
              _ = ((c₀ * x ^ (α₁⁻¹)) ^ α₁) ^ (α₁⁻¹) := by rw [hs_pow]
              _ = c₀ * x ^ (α₁⁻¹) := by
                  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα₁_pos.ne', Real.rpow_one]
          exact (div_eq_iff hg₁_pos.ne').mp hs_eq
      refine ⟨hG₁_form, ?_⟩
      rw [hG₂_eq x hx, hG₁_form]
      change g₂ / g₁ * (c₀ * x ^ α₁⁻¹ * g₁) = c₀ * x ^ α₁⁻¹ * g₂
      field_simp [hg₁_pos.ne']
    · right
      obtain ⟨c, d, hc, hd⟩ := eq_power_sum_pair_of_nonconst_ratio q₁ q₂ hν₁ hν₂ hG₁_pos hG₂_pos
        h_ratio_c1 hconst (N := 1) (β := fun _ ↦ α₁) (η := fun _ ↦ η₁)
        (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hα₁_gt1)
        (fun x hx b hb ↦ by rw [Fin.sum_univ_one]; linarith [heq x hx.le b hb])
      let c₁ : ℝ := c 0
      let c₂ : ℝ := d 0
      have hc_eq : ∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ b = c₁ * b ^ α₁ :=
        fun b hb ↦ by simpa [c₁] using hc b hb
      have hd_eq : ∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = c₂ * b ^ α₁ :=
        fun b hb ↦ by simpa [c₂] using hd b hb
      have hc₁_pos : 0 < c₁ := by
        simpa [hc_eq 1 zero_le_one] using levyMartingaleLaplaceExponent_pos_of_pos hq₁ hnt₁ one_pos
      have hc₂_pos : 0 < c₂ := by
        simpa [hd_eq 1 zero_le_one] using levyMartingaleLaplaceExponent_pos_of_pos hq₂ hnt₂ one_pos
      have hα_eq : α₁ = α₂ := by
        have hlim' : Tendsto (fun u : ℝ ↦ levyMartingaleLaplaceExponent q₂ ν₂ (2 * u) /
            levyMartingaleLaplaceExponent q₂ ν₂ u) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ α₁)) := by
          refine tendsto_const_nhds.congr'
            (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
          dsimp only
          rw [hd_eq (2 * u) (by positivity), hd_eq u hu.le, Real.mul_rpow two_pos.le hu.le]
          have hu_pow : u ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos hu α₁).ne'
          field_simp [hc₂_pos.ne', hu_pow]
        exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective
          (tendsto_nhds_unique hlim' (hrv₂.tendsto_div two_pos))
      refine ⟨hα_eq, c₁, hc₁_pos, c₂, hc₂_pos, hc_eq, hd_eq, fun x hx ↦ ?_⟩
      have h1 := heq x hx 1 zero_le_one
      rw [one_mul, one_mul, Real.one_rpow, mul_one, hc_eq _ (hG₁_nn x hx),
        hd_eq _ (hG₂_nn x hx)] at h1
      exact h1
  · rintro (⟨g₁, hg₁, g₂, hg₂, hsum, hG_eq⟩ | ⟨_, c₁, hc₁, c₂, hc₂, hc_eq, hd_eq, hG_eq⟩) x hx b hb
    · let c₀ : ℝ := (η₁ / canonicalStableConst α₁) ^ (α₁⁻¹)
      have hc₀_nn : 0 ≤ c₀ := Real.rpow_nonneg (div_nonneg hη₁.le hcα_pos.le) _
      obtain ⟨h1, h2⟩ := hG_eq x hx
      rw [h1, h2]
      let s : ℝ := b * (c₀ * x ^ (α₁⁻¹))
      have hs_nn : 0 ≤ s := mul_nonneg hb (mul_nonneg hc₀_nn (Real.rpow_nonneg hx _))
      rw [show b * (c₀ * x ^ (α₁⁻¹) * g₁) = g₁ * s by dsimp [s]; ring,
        show b * (c₀ * x ^ (α₁⁻¹) * g₂) = g₂ * s by dsimp [s]; ring, hsum s hs_nn]
      dsimp [s, c₀]
      rw [Real.mul_rpow hb (by positivity), Real.mul_rpow hc₀_nn (Real.rpow_nonneg hx _),
        ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hx, inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one]
      field_simp [hcα_pos.ne']
    · rw [hc_eq _ (mul_nonneg hb (hG₁_nn x hx)), hd_eq _ (mul_nonneg hb (hG₂_nn x hx)),
        Real.mul_rpow hb (hG₁_nn x hx), Real.mul_rpow hb (hG₂_nn x hx)]
      calc c₁ * (b ^ α₁ * G₁ x ^ α₁) + c₂ * (b ^ α₁ * G₂ x ^ α₁)
          = (c₁ * G₁ x ^ α₁ + c₂ * G₂ x ^ α₁) * b ^ α₁ := by ring
        _ = η₁ * x * b ^ α₁ := by rw [hG_eq x hx]

/-- Planar ($d = 2$) two-power generating pair classification under strictly positive components,
$G_2 / G_1 \in C^1(0, \infty)$, and $2 \ge \alpha_1 > \alpha_2 > 1$: for $\eta_1, \eta_2 > 0$,
$J_1(b G_1(x)) + J_2(b G_2(x)) = x (\eta_1 b^{\alpha_1} + \eta_2 b^{\alpha_2})$ holds for all
$x, b \ge 0$ if and only if there exist $c_1 > 0$ and $d_2 > 0$ such that
$J_1(b) = c_1 b^{\alpha_1}$, $J_2(b) = d_2 b^{\alpha_2}$,
$G_1(x) = (\eta_1 x / c_1)^{1 / \alpha_1}$, and $G_2(x) = (\eta_2 x / d_2)^{1 / \alpha_2}$ for all
$x, b \ge 0$. -/
theorem planar_generating_pair_two_powers_iff
    {q₁ q₂ α₁ α₂ η₁ η₂ : ℝ} {ν₁ ν₂ : Measure ℝ} {G₁ G₂ : ℝ → ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hν₁ : IsPosMartingaleJumpMeasure ν₁) (hν₂ : IsPosMartingaleJumpMeasure ν₂)
    (hrv₁ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₁ ν₁) α₁)
    (hrv₂ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₂ ν₂) α₂)
    (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁) (hα₁ : α₁ ≤ 2)
    (hG₁_zero : G₁ 0 = 0) (hG₂_zero : G₂ 0 = 0)
    (hG₁_pos : ∀ x > 0, 0 < G₁ x) (hG₂_pos : ∀ x > 0, 0 < G₂ x)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G₂ x / G₁ x) (Ioi 0))
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    (∀ x ≥ 0, ∀ b ≥ 0,
      levyMartingaleLaplaceExponent q₁ ν₁ (b * G₁ x) +
        levyMartingaleLaplaceExponent q₂ ν₂ (b * G₂ x) =
        x * (η₁ * b ^ α₁ + η₂ * b ^ α₂)) ↔
      (∃ c₁ > 0, ∃ d₂ > 0,
        (∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ b = c₁ * b ^ α₁) ∧
        (∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = d₂ * b ^ α₂) ∧
        ∀ x ≥ 0, G₁ x = (η₁ * x / c₁) ^ (α₁⁻¹) ∧ G₂ x = (η₂ * x / d₂) ^ (α₂⁻¹)) := by
  have hα₁_gt1 : 1 < α₁ := hα₂.trans hα₁₂
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁_gt1
  have hα₂_pos : 0 < α₂ := zero_lt_one.trans hα₂
  have hnt₁ := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent hq₁ hν₁ hrv₁
  have hnt₂ := nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent hq₂ hν₂ hrv₂
  have hG₁_nn : ∀ x ≥ 0, 0 ≤ G₁ x := fun x hx ↦
    hx.eq_or_lt.elim (fun h ↦ by simp [← h, hG₁_zero]) fun h ↦ (hG₁_pos x h).le
  have hG₂_nn : ∀ x ≥ 0, 0 ≤ G₂ x := fun x hx ↦
    hx.eq_or_lt.elim (fun h ↦ by simp [← h, hG₂_zero]) fun h ↦ (hG₂_pos x h).le
  constructor
  · intro heq
    have hnot_const : ¬ ∀ x > 0, G₂ x / G₁ x = G₂ 1 / G₁ 1 := fun hconst ↦ by
      have hG₂_lin : ∀ x > 0, G₂ x = (G₂ 1 / G₁ 1) * G₁ x := fun x hx ↦ by
        rw [div_eq_iff (hG₁_pos x hx).ne' |>.mp (hconst x hx), mul_comm]
      have h1d : ∀ x > 0, ∀ b > 0,
          x * (η₁ * b ^ α₁ + η₂ * b ^ α₂) =
            η₁ * (b * (G₁ x / G₁ 1)) ^ α₁ + η₂ * (b * (G₁ x / G₁ 1)) ^ α₂ := fun x hx b hb ↦ by
        have hs : 0 ≤ b * (G₁ x / G₁ 1) :=
          mul_nonneg hb.le (div_nonneg (hG₁_pos x hx).le (hG₁_pos 1 one_pos).le)
        have h_one := heq 1 zero_le_one (b * (G₁ x / G₁ 1)) hs
        rw [show b * (G₁ x / G₁ 1) * G₁ 1 = b * G₁ x by field_simp [(hG₁_pos 1 one_pos).ne'],
          show b * (G₁ x / G₁ 1) * G₂ 1 = b * G₂ x by
            rw [hG₂_lin x hx]; field_simp [(hG₁_pos 1 one_pos).ne'],
          one_mul] at h_one
        exact (heq x hx.le b hb.le).symm.trans h_one
      let s : ℝ := G₁ 2 / G₁ 1
      have hs_pos : 0 < s := div_pos (hG₁_pos 2 two_pos) (hG₁_pos 1 one_pos)
      have hb1 := h1d 2 two_pos 1 one_pos
      have hb2 := h1d 2 two_pos 2 two_pos
      change 2 * (η₁ * 1 ^ α₁ + η₂ * 1 ^ α₂) = η₁ * (1 * s) ^ α₁ + η₂ * (1 * s) ^ α₂ at hb1
      change 2 * (η₁ * 2 ^ α₁ + η₂ * 2 ^ α₂) = η₁ * (2 * s) ^ α₁ + η₂ * (2 * s) ^ α₂ at hb2
      simp only [one_mul, Real.one_rpow, mul_one] at hb1
      rw [Real.mul_rpow two_pos.le hs_pos.le, Real.mul_rpow two_pos.le hs_pos.le] at hb2
      have h2_lt : (2 : ℝ) ^ α₂ < (2 : ℝ) ^ α₁ :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα₁₂
      have hs1 : s ^ α₁ = 2 := by
        have hdiff : η₁ * ((2 : ℝ) ^ α₁ - (2 : ℝ) ^ α₂) * (s ^ α₁ - 2) =
            (η₁ * ((2 : ℝ) ^ α₁ * s ^ α₁) + η₂ * ((2 : ℝ) ^ α₂ * s ^ α₂)) -
            2 * (η₁ * (2 : ℝ) ^ α₁ + η₂ * (2 : ℝ) ^ α₂) -
            (2 : ℝ) ^ α₂ * (η₁ * s ^ α₁ + η₂ * s ^ α₂ - 2 * (η₁ + η₂)) := by ring
        rw [← hb2, sub_self, zero_sub, show η₁ * s ^ α₁ + η₂ * s ^ α₂ - 2 * (η₁ + η₂) = 0 by
          linarith, mul_zero, neg_zero] at hdiff
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · exfalso; exact (mul_pos hη₁ (sub_pos.mpr h2_lt)).ne' h0
        · linarith
      have hs2 : s ^ α₂ = 2 := by nlinarith
      have hs_gt1 : 1 < s := by
        by_contra hle
        linarith [Real.rpow_le_one hs_pos.le (not_lt.mp hle) hα₁_pos.le]
      linarith [Real.rpow_lt_rpow_of_exponent_lt hs_gt1 hα₁₂]
    let β : Fin 2 → ℝ := ![α₁, α₂]
    let η : Fin 2 → ℝ := ![η₁, η₂]
    have hβ_inj : Function.Injective β := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [β] at hij ⊢ <;> linarith
    have hβ_gt1 : ∀ k, 1 < β k := fun k ↦ by fin_cases k <;> simp [β, hα₁_gt1, hα₂]
    obtain ⟨c, d, hc, hd⟩ := eq_power_sum_pair_of_nonconst_ratio q₁ q₂ hν₁ hν₂ hG₁_pos hG₂_pos
      h_ratio_c1 hnot_const (N := 2) (β := β) (η := η) hβ_inj hβ_gt1 fun x hx b hb ↦ by
        rw [Fin.sum_univ_two]; dsimp [β, η]; exact heq x hx.le b hb
    let c₁ : ℝ := c 0
    let c₂ : ℝ := c 1
    let d₁ : ℝ := d 0
    let d₂ : ℝ := d 1
    have hc_eq : ∀ b ≥ 0, levyMartingaleLaplaceExponent q₁ ν₁ b = c₁ * b ^ α₁ + c₂ * b ^ α₂ :=
      fun b hb ↦ by simpa [Fin.sum_univ_two, β, c₁, c₂] using hc b hb
    have hd_eq : ∀ b ≥ 0, levyMartingaleLaplaceExponent q₂ ν₂ b = d₁ * b ^ α₁ + d₂ * b ^ α₂ :=
      fun b hb ↦ by simpa [Fin.sum_univ_two, β, d₁, d₂] using hd b hb
    have hcoeff_nn : ∀ {f : ℝ → ℝ} {p₁ p₂ : ℝ}, (∀ b > 0, 0 < f b) →
        (∀ b ≥ 0, f b = p₁ * b ^ α₁ + p₂ * b ^ α₂) → 0 ≤ p₁ ∧ 0 ≤ p₂ :=
      fun {f p₁ p₂} hf_pos hf_eq ↦ by
        have hp₁ : 0 ≤ p₁ := by
          have ht0 : Tendsto (fun b : ℝ ↦ p₂ * b ^ (α₂ - α₁)) atTop (𝓝 0) := by
            simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < α₁ - α₂)
              |>.congr fun b ↦ by rw [neg_sub]).const_mul p₂)
          have hlim : Tendsto (fun b : ℝ ↦ p₁ + p₂ * b ^ (α₂ - α₁)) atTop (𝓝 (p₁ + 0)) :=
            tendsto_const_nhds.add ht0
          rw [add_zero] at hlim
          refine ge_of_tendsto hlim (eventually_gt_atTop (0 : ℝ) |>.mono fun b hb ↦ ?_)
          have hdiv : 0 < f b / b ^ α₁ := div_pos (hf_pos b hb) (Real.rpow_pos_of_pos hb α₁)
          rw [hf_eq b hb.le, add_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hb α₁).ne',
            mul_div_assoc, ← Real.rpow_sub hb] at hdiv
          exact hdiv.le
        have hp₂ : 0 ≤ p₂ := by
          have h0 : Tendsto (fun b : ℝ ↦ b ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 0) := by
            have hc0 : Tendsto (fun b : ℝ ↦ b ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α₁ - α₂))) :=
              ((Continuous.rpow_const continuous_id
                fun _ ↦ Or.inr (by linarith : 0 ≤ α₁ - α₂)).tendsto 0).mono_left
                (nhdsWithin_le_nhds (s := Ioi 0))
            rwa [Real.zero_rpow (by linarith : α₁ - α₂ ≠ 0)] at hc0
          have ht0 : Tendsto (fun b : ℝ ↦ p₁ * b ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 0) := by
            simpa using h0.const_mul p₁
          have hlim : Tendsto (fun b : ℝ ↦ p₁ * b ^ (α₁ - α₂) + p₂) (𝓝[>] 0) (𝓝 (0 + p₂)) :=
            ht0.add tendsto_const_nhds
          rw [zero_add] at hlim
          refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun b (hb : 0 < b) ↦ ?_)
          have hdiv : 0 < f b / b ^ α₂ := div_pos (hf_pos b hb) (Real.rpow_pos_of_pos hb α₂)
          rw [hf_eq b hb.le, add_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hb α₂).ne',
            mul_div_assoc, ← Real.rpow_sub hb] at hdiv
          exact hdiv.le
        exact ⟨hp₁, hp₂⟩
    obtain ⟨hc₁_nn, hc₂_nn⟩ :=
      hcoeff_nn (fun b hb ↦ levyMartingaleLaplaceExponent_pos_of_pos hq₁ hnt₁ hb) hc_eq
    obtain ⟨hd₁_nn, hd₂_nn⟩ :=
      hcoeff_nn (fun b hb ↦ levyMartingaleLaplaceExponent_pos_of_pos hq₂ hnt₂ hb) hd_eq
    have hc₂_zero : c₂ = 0 := by
      rcases hc₂_nn.eq_or_lt with h0 | hc₂_pos
      · exact h0.symm
      · exfalso
        have hu_lim : Tendsto (fun u : ℝ ↦ u ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 0) := by
          have hc0 : Tendsto (fun u : ℝ ↦ u ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α₁ - α₂))) :=
            ((Continuous.rpow_const continuous_id
              fun _ ↦ Or.inr (by linarith : 0 ≤ α₁ - α₂)).tendsto 0).mono_left
              (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [Real.zero_rpow (by linarith : α₁ - α₂ ≠ 0)] at hc0
        have hn0 : Tendsto (fun u : ℝ ↦ c₁ * (2 : ℝ) ^ α₁ * u ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 0) := by
          simpa using hu_lim.const_mul (c₁ * (2 : ℝ) ^ α₁)
        have hd0 : Tendsto (fun u : ℝ ↦ c₁ * u ^ (α₁ - α₂)) (𝓝[>] 0) (𝓝 0) := by
          simpa using hu_lim.const_mul c₁
        have hnum := hn0.add (tendsto_const_nhds (x := c₂ * (2 : ℝ) ^ α₂))
        have hden := hd0.add (tendsto_const_nhds (x := c₂))
        rw [zero_add] at hnum hden
        have hquot := hnum.div hden hc₂_pos.ne'
        rw [mul_div_cancel_left₀ _ hc₂_pos.ne'] at hquot
        have hquot' : Tendsto (fun u : ℝ ↦ levyMartingaleLaplaceExponent q₁ ν₁ (2 * u) /
            levyMartingaleLaplaceExponent q₁ ν₁ u) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ α₂)) := by
          refine hquot.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
          dsimp only [Pi.div_apply]
          rw [hc_eq (2 * u) (by positivity), hc_eq u hu.le,
            Real.mul_rpow two_pos.le hu.le, Real.mul_rpow two_pos.le hu.le]
          have hu_pow : u ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hu α₂).ne'
          have hu_eq : u ^ α₁ = u ^ (α₁ - α₂) * u ^ α₂ := by
            rw [← Real.rpow_add hu]; congr 1; ring
          rw [hu_eq]; field_simp [hu_pow]
        exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα₁₂).ne
          (tendsto_nhds_unique hquot' (hrv₁.tendsto_div two_pos))
    have hc₁_pos : 0 < c₁ := by
      simpa [hc_eq 1 zero_le_one, hc₂_zero] using
        levyMartingaleLaplaceExponent_pos_of_pos hq₁ hnt₁ one_pos
    have hmatch : ∀ x ≥ 0,
        c₁ * (G₁ x) ^ α₁ + d₁ * (G₂ x) ^ α₁ = η₁ * x ∧ d₂ * (G₂ x) ^ α₂ = η₂ * x := fun x hx ↦ by
      have hb1 := heq x hx 1 zero_le_one
      have hb2 := heq x hx 2 two_pos.le
      rw [one_mul, one_mul, hc_eq _ (hG₁_nn x hx), hd_eq _ (hG₂_nn x hx), hc₂_zero, zero_mul,
        add_zero, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hb1
      rw [hc_eq _ (mul_nonneg two_pos.le (hG₁_nn x hx)),
        hd_eq _ (mul_nonneg two_pos.le (hG₂_nn x hx)), hc₂_zero, zero_mul, add_zero,
        Real.mul_rpow two_pos.le (hG₁_nn x hx), Real.mul_rpow two_pos.le (hG₂_nn x hx),
        Real.mul_rpow two_pos.le (hG₂_nn x hx)] at hb2
      have h2_lt : (2 : ℝ) ^ α₂ < (2 : ℝ) ^ α₁ :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα₁₂
      have hm1 : ((c₁ * G₁ x ^ α₁ + d₁ * G₂ x ^ α₁) - η₁ * x) * ((2 : ℝ) ^ α₁ - (2 : ℝ) ^ α₂) =
          (c₁ * ((2 : ℝ) ^ α₁ * G₁ x ^ α₁) + (d₁ * ((2 : ℝ) ^ α₁ * G₂ x ^ α₁) +
            d₂ * ((2 : ℝ) ^ α₂ * G₂ x ^ α₂)) - x * (η₁ * (2 : ℝ) ^ α₁ + η₂ * (2 : ℝ) ^ α₂)) -
          (2 : ℝ) ^ α₂ * (c₁ * G₁ x ^ α₁ + (d₁ * G₂ x ^ α₁ + d₂ * G₂ x ^ α₂) - x * (η₁ + η₂)) := by
        ring
      rw [hb2, hb1, sub_self, sub_self, mul_zero, sub_zero] at hm1
      have eq1 : c₁ * G₁ x ^ α₁ + d₁ * G₂ x ^ α₁ = η₁ * x := by
        rcases mul_eq_zero.mp hm1 with h0 | h0
        · linarith
        · exfalso; linarith
      exact ⟨eq1, by linarith⟩
    have hd₂_pos : 0 < d₂ := by
      have hm := (hmatch 1 zero_le_one).2
      rw [mul_one] at hm
      exact pos_of_mul_pos_left (hm ▸ hη₂) (Real.rpow_nonneg (hG₂_nn 1 zero_le_one) _)
    have hG₂_eq : ∀ x ≥ 0, G₂ x = (η₂ * x / d₂) ^ (α₂⁻¹) := fun x hx ↦ by
      have hpow : (G₂ x) ^ α₂ = η₂ * x / d₂ :=
        eq_div_of_mul_eq hd₂_pos.ne' (by linarith [(hmatch x hx).2])
      rw [← hpow, ← Real.rpow_mul (hG₂_nn x hx), mul_inv_cancel₀ hα₂_pos.ne', Real.rpow_one]
    have hd₁_zero : d₁ = 0 := by
      rcases hd₁_nn.eq_or_lt with h0 | hd₁_pos
      · exact h0.symm
      · exfalso
        let γ : ℝ := α₁ / α₂
        have hγ_gt1 : 1 < γ := (one_lt_div hα₂_pos).mpr hα₁₂
        let K : ℝ := d₁ * (η₂ / d₂) ^ γ
        have hK_pos : 0 < K := by positivity
        let xStar : ℝ := (η₁ / K) ^ ((γ - 1)⁻¹) + 1
        have hxStar_pos : 0 < xStar := by positivity
        have hm1 := (hmatch xStar hxStar_pos.le).1
        have hG₂_pow : (G₂ xStar) ^ α₁ = (η₂ / d₂) ^ γ * xStar ^ γ := by
          rw [hG₂_eq xStar hxStar_pos.le, ← Real.rpow_mul (by positivity),
            show α₂⁻¹ * α₁ = γ by dsimp [γ]; ring,
            show η₂ * xStar / d₂ = (η₂ / d₂) * xStar by ring,
            Real.mul_rpow (by positivity) hxStar_pos.le]
        have hx_gt : (η₁ / K) ^ ((γ - 1)⁻¹) < xStar := by dsimp [xStar]; linarith
        have hpow_gt : η₁ / K < xStar ^ (γ - 1) := by
          calc η₁ / K = ((η₁ / K) ^ ((γ - 1)⁻¹)) ^ (γ - 1) := by
                rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : γ - 1 ≠ 0),
                  Real.rpow_one]
            _ < xStar ^ (γ - 1) :=
                Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hx_gt (by linarith)
        have hKx_gt : η₁ * xStar < d₁ * (G₂ xStar) ^ α₁ := by
          have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_gt hK_pos) hxStar_pos
          rw [mul_div_cancel₀ _ hK_pos.ne', mul_assoc, ← Real.rpow_add_one hxStar_pos.ne',
            show γ - 1 + 1 = γ by ring] at hmul
          rw [hG₂_pow]; simpa [K, mul_assoc] using hmul
        have hnn : 0 ≤ c₁ * (G₁ xStar) ^ α₁ :=
          mul_nonneg hc₁_pos.le (Real.rpow_nonneg (hG₁_nn xStar hxStar_pos.le) _)
        linarith
    have hG₁_eq : ∀ x ≥ 0, G₁ x = (η₁ * x / c₁) ^ (α₁⁻¹) := fun x hx ↦ by
      have hm := (hmatch x hx).1
      rw [hd₁_zero, zero_mul, add_zero] at hm
      have hpow : (G₁ x) ^ α₁ = η₁ * x / c₁ := eq_div_of_mul_eq hc₁_pos.ne' (by linarith)
      rw [← hpow, ← Real.rpow_mul (hG₁_nn x hx), mul_inv_cancel₀ hα₁_pos.ne', Real.rpow_one]
    exact ⟨c₁, hc₁_pos, d₂, hd₂_pos,
      fun b hb ↦ by rw [hc_eq b hb, hc₂_zero, zero_mul, add_zero],
      fun b hb ↦ by rw [hd_eq b hb, hd₁_zero, zero_mul, zero_add],
      fun x hx ↦ ⟨hG₁_eq x hx, hG₂_eq x hx⟩⟩
  · rintro ⟨c₁, hc₁, d₂, hd₂, hc_eq, hd_eq, hG_eq⟩ x hx b hb
    obtain ⟨h1, h2⟩ := hG_eq x hx
    rw [hc_eq _ (mul_nonneg hb (hG₁_nn x hx)), hd_eq _ (mul_nonneg hb (hG₂_nn x hx)),
      Real.mul_rpow hb (hG₁_nn x hx), Real.mul_rpow hb (hG₂_nn x hx), h1, h2,
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₂_pos.ne', Real.rpow_one]
    field_simp [hc₁.ne', hd₂.ne']

/-- Sharpness of strict index inequality $\alpha_1 > \alpha_2$ in the planar two-power regime:
when both driving coordinates have the same regular-variation index $\alpha \in (1, 2]$, no
nonnegative continuous profiles $G_1, G_2$ vanishing at $0$ can generate a two-power right-hand side
$x (\eta_1 b^{\beta_1} + \eta_2 b^{\beta_2})$ with $\beta_1 > \beta_2$ and $\eta_1, \eta_2 > 0$. -/
theorem not_planar_generating_pair_two_powers_of_eq_index
    {q₁ q₂ α β₁ β₂ η₁ η₂ : ℝ} {ν₁ ν₂ : Measure ℝ} {G₁ G₂ : ℝ → ℝ}
    (hrv₁ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₁ ν₁) α)
    (hrv₂ : Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent q₂ ν₂) α)
    (hG₁_cont : ContinuousOn G₁ (Ici 0)) (hG₂_cont : ContinuousOn G₂ (Ici 0))
    (hG₁_zero : G₁ 0 = 0) (hG₂_zero : G₂ 0 = 0)
    (hG₁_nn : ∀ x ≥ 0, 0 ≤ G₁ x) (hG₂_nn : ∀ x ≥ 0, 0 ≤ G₂ x)
    (hβ₁₂ : β₂ < β₁) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ¬ ∀ x ≥ 0, ∀ b ≥ 0,
      levyMartingaleLaplaceExponent q₁ ν₁ (b * G₁ x) +
        levyMartingaleLaplaceExponent q₂ ν₂ (b * G₂ x) =
        x * (η₁ * b ^ β₁ + η₂ * b ^ β₂) := by
  intro heq
  let J₁ := levyMartingaleLaplaceExponent q₁ ν₁
  let J₂ := levyMartingaleLaplaceExponent q₂ ν₂
  have hsum1 : ∀ x > 0, (J₁ (G₁ x) + J₂ (G₂ x)) / x = η₁ + η₂ := fun x hx ↦ by
    have h := heq x hx.le 1 zero_le_one
    simp only [one_mul, Real.one_rpow, mul_one] at h
    rw [show J₁ (G₁ x) + J₂ (G₂ x) = x * (η₁ + η₂) from h, mul_div_cancel_left₀ _ hx.ne']
  have hscale : ∀ b > 0, η₁ * b ^ β₁ + η₂ * b ^ β₂ = b ^ α * (η₁ + η₂) := fun b hb ↦ by
    have hlim : Tendsto (fun x : ℝ ↦ b ^ α * ((J₁ (G₁ x) + J₂ (G₂ x)) / x)) (𝓝[>] 0)
        (𝓝 (η₁ * b ^ β₁ + η₂ * b ^ β₂)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let ε' : ℝ := ε / (η₁ + η₂ + 1)
      have hε' : 0 < ε' := div_pos hε (by linarith)
      filter_upwards [self_mem_nhdsWithin,
        eventually_laplace_scale_est hrv₁ hG₁_cont hG₁_zero hG₁_nn hb hε',
        eventually_laplace_scale_est hrv₂ hG₂_cont hG₂_zero hG₂_nn hb hε'] with x (hx : 0 < x)
        he1 he2
      rw [Real.dist_eq]
      have hbx : (J₁ (b * G₁ x) + J₂ (b * G₂ x)) / x = η₁ * b ^ β₁ + η₂ * b ^ β₂ := by
        rw [show J₁ (b * G₁ x) + J₂ (b * G₂ x) = x * (η₁ * b ^ β₁ + η₂ * b ^ β₂) from
          heq x hx.le b hb.le, mul_div_cancel_left₀ _ hx.ne']
      rw [← hbx, show b ^ α * ((J₁ (G₁ x) + J₂ (G₂ x)) / x) -
          (J₁ (b * G₁ x) + J₂ (b * G₂ x)) / x =
          ((b ^ α * J₁ (G₁ x) - J₁ (b * G₁ x)) + (b ^ α * J₂ (G₂ x) - J₂ (b * G₂ x))) / x by ring,
        abs_div, abs_of_pos hx]
      calc |(b ^ α * J₁ (G₁ x) - J₁ (b * G₁ x)) + (b ^ α * J₂ (G₂ x) - J₂ (b * G₂ x))| / x
          ≤ (|J₁ (b * G₁ x) - b ^ α * J₁ (G₁ x)| + |J₂ (b * G₂ x) - b ^ α * J₂ (G₂ x)|) / x := by
            gcongr
            exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm, abs_sub_comm (b ^ α * J₂ (G₂ x))])
        _ ≤ (ε' * J₁ (G₁ x) + ε' * J₂ (G₂ x)) / x := by gcongr
        _ = ε' * (η₁ + η₂) := by rw [← mul_add, mul_div_assoc, hsum1 x hx]
        _ < ε' * (η₁ + η₂ + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
        _ = ε := div_mul_cancel₀ ε (by linarith)
    have hconst_lim : Tendsto (fun x : ℝ ↦ b ^ α * ((J₁ (G₁ x) + J₂ (G₂ x)) / x)) (𝓝[>] 0)
        (𝓝 (b ^ α * (η₁ + η₂))) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        dsimp only; rw [hsum1 x hx])
    exact tendsto_nhds_unique hlim hconst_lim
  have hs2 := hscale 2 two_pos
  have hs4 := hscale 4 (by norm_num)
  have hsq : ∀ p : ℝ, (4 : ℝ) ^ p = ((2 : ℝ) ^ p) ^ 2 := fun p ↦ by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le, mul_comm,
      Real.rpow_mul two_pos.le, Real.rpow_two]
  rw [hsq β₁, hsq β₂, hsq α] at hs4
  have hid_quad : η₁ * η₂ * ((2 : ℝ) ^ β₁ - (2 : ℝ) ^ β₂) ^ 2 =
      (η₁ + η₂) * (η₁ * ((2 : ℝ) ^ β₁) ^ 2 + η₂ * ((2 : ℝ) ^ β₂) ^ 2) -
        (η₁ * (2 : ℝ) ^ β₁ + η₂ * (2 : ℝ) ^ β₂) ^ 2 := by ring
  have hquad : η₁ * η₂ * ((2 : ℝ) ^ β₁ - (2 : ℝ) ^ β₂) ^ 2 = 0 := by
    rw [hid_quad, hs4, hs2]; ring
  have h2_ne : (2 : ℝ) ^ β₁ - (2 : ℝ) ^ β₂ ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ₁₂).ne'
  exact (mul_pos (mul_pos hη₁ hη₂) (sq_pos_of_ne_zero h2_ne)).ne' hquad

/-- First coordinate diffusion profile
$G_1(x) = ((x \eta_1 - \gamma_3 G_3(x)^{\alpha_1}) / \gamma_1)^{1 / \alpha_1}$ in the
three-dimensional two-index family. -/
def threeDimG₁ (α₁ η₁ γ₁ γ₃ : ℝ) (G₃ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((x * η₁ - γ₃ * (G₃ x) ^ α₁) / γ₁) ^ (α₁⁻¹)

/-- Definitional unfolding of `threeDimG₁`. -/
@[simp, grind =]
theorem threeDimG₁_apply (α₁ η₁ γ₁ γ₃ : ℝ) (G₃ : ℝ → ℝ) (x : ℝ) :
    threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x = ((x * η₁ - γ₃ * (G₃ x) ^ α₁) / γ₁) ^ (α₁⁻¹) := rfl

/-- Second coordinate diffusion profile
$G_2(x) = ((x \eta_2 - \tilde{\gamma}_3 G_3(x)^{\alpha_2}) / \gamma_2)^{1 / \alpha_2}$ in the
three-dimensional two-index family. -/
def threeDimG₂ (α₂ η₂ γ₂ γ₃Tilde : ℝ) (G₃ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((x * η₂ - γ₃Tilde * (G₃ x) ^ α₂) / γ₂) ^ (α₂⁻¹)

/-- Definitional unfolding of `threeDimG₂`. -/
@[simp, grind =]
theorem threeDimG₂_apply (α₂ η₂ γ₂ γ₃Tilde : ℝ) (G₃ : ℝ → ℝ) (x : ℝ) :
    threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x =
      ((x * η₂ - γ₃Tilde * (G₃ x) ^ α₂) / γ₂) ^ (α₂⁻¹) := rfl

/-- Three-dimensional ($d = 3$) two-index generating identity: for $\gamma_1, \gamma_2, \gamma_3,
\tilde{\gamma}_3 > 0$, $\eta_1, \eta_2 > 0$, $2 \ge \alpha_1 > \alpha_2 > 1$, and any function
$G_3 : \mathbb{R} \to \mathbb{R}$ satisfying
$0 \le G_3(x) \le \min((\eta_1 x / \gamma_3)^{1 / \alpha_1},
(\eta_2 x / \tilde{\gamma}_3)^{1 / \alpha_2})$ for all $x \ge 0$, the profiles
$G_1 = \mathrm{threeDimG}_1(\alpha_1, \eta_1, \gamma_1, \gamma_3, G_3)$,
$G_2 = \mathrm{threeDimG}_2(\alpha_2, \eta_2, \gamma_2, \tilde{\gamma}_3, G_3)$, and $G_3$ are
nonnegative on $[0, \infty)$, vanish at $0$, preserve continuity on $[0, \infty)$, and satisfy
$\gamma_1 (b G_1(x))^{\alpha_1} + \gamma_2 (b G_2(x))^{\alpha_2} +
\gamma_3 (b G_3(x))^{\alpha_1} + \tilde{\gamma}_3 (b G_3(x))^{\alpha_2} =
x (\eta_1 b^{\alpha_1} + \eta_2 b^{\alpha_2})$ for all $x, b \ge 0$. -/
theorem three_dim_generating_pair_eq
    {α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ} {G₃ : ℝ → ℝ}
    (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₃Tilde : 0 < γ₃Tilde)
    (hG₃_bounds : ∀ x ≥ 0,
      G₃ x ∈ Icc 0 (min ((η₁ / γ₃ * x) ^ (α₁⁻¹)) ((η₂ / γ₃Tilde * x) ^ (α₂⁻¹)))) :
    let G₁ := threeDimG₁ α₁ η₁ γ₁ γ₃ G₃
    let G₂ := threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃
    (G₁ 0 = 0 ∧ G₂ 0 = 0 ∧ G₃ 0 = 0) ∧
      (∀ x ≥ 0, 0 ≤ G₁ x ∧ 0 ≤ G₂ x ∧ 0 ≤ G₃ x) ∧
      (ContinuousOn G₃ (Ici 0) → ContinuousOn G₁ (Ici 0) ∧ ContinuousOn G₂ (Ici 0)) ∧
      ∀ x ≥ 0, ∀ b ≥ 0,
        γ₁ * (b * G₁ x) ^ α₁ + γ₂ * (b * G₂ x) ^ α₂ +
          (γ₃ * (b * G₃ x) ^ α₁ + γ₃Tilde * (b * G₃ x) ^ α₂) =
          x * (η₁ * b ^ α₁ + η₂ * b ^ α₂) := by
  have hα₁_pos : 0 < α₁ := (zero_lt_one.trans hα₂).trans hα₁₂
  have hα₂_pos : 0 < α₂ := zero_lt_one.trans hα₂
  let G₁ := threeDimG₁ α₁ η₁ γ₁ γ₃ G₃
  let G₂ := threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃
  have hrem₁ : ∀ x ≥ 0, 0 ≤ x * η₁ - γ₃ * (G₃ x) ^ α₁ := fun x hx ↦ by
    obtain ⟨h0, hle⟩ := hG₃_bounds x hx
    have h1 : (G₃ x) ^ α₁ ≤ η₁ / γ₃ * x := by
      calc (G₃ x) ^ α₁ ≤ ((η₁ / γ₃ * x) ^ (α₁⁻¹)) ^ α₁ :=
            Real.rpow_le_rpow h0 (hle.trans (min_le_left _ _)) hα₁_pos.le
        _ = η₁ / γ₃ * x := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one]
    have hm : γ₃ * (G₃ x) ^ α₁ ≤ x * η₁ :=
      (mul_le_mul_of_nonneg_left h1 hγ₃.le).trans_eq (by field_simp [hγ₃.ne'])
    linarith
  have hrem₂ : ∀ x ≥ 0, 0 ≤ x * η₂ - γ₃Tilde * (G₃ x) ^ α₂ := fun x hx ↦ by
    obtain ⟨h0, hle⟩ := hG₃_bounds x hx
    have h2 : (G₃ x) ^ α₂ ≤ η₂ / γ₃Tilde * x := by
      calc (G₃ x) ^ α₂ ≤ ((η₂ / γ₃Tilde * x) ^ (α₂⁻¹)) ^ α₂ :=
            Real.rpow_le_rpow h0 (hle.trans (min_le_right _ _)) hα₂_pos.le
        _ = η₂ / γ₃Tilde * x := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₂_pos.ne', Real.rpow_one]
    have hm : γ₃Tilde * (G₃ x) ^ α₂ ≤ x * η₂ :=
      (mul_le_mul_of_nonneg_left h2 hγ₃Tilde.le).trans_eq (by field_simp [hγ₃Tilde.ne'])
    linarith
  have hG₃_zero : G₃ 0 = 0 := by
    obtain ⟨h0, hle⟩ := hG₃_bounds 0 le_rfl
    have hmax0 : min ((η₁ / γ₃ * 0) ^ (α₁⁻¹)) ((η₂ / γ₃Tilde * 0) ^ (α₂⁻¹)) = 0 := by
      simp [Real.zero_rpow (inv_pos.mpr hα₁_pos).ne', Real.zero_rpow (inv_pos.mpr hα₂_pos).ne']
    linarith
  have hG₁_zero : G₁ 0 = 0 := by
    simp [G₁, threeDimG₁_apply, hG₃_zero, Real.zero_rpow hα₁_pos.ne',
      Real.zero_rpow (inv_pos.mpr hα₁_pos).ne']
  have hG₂_zero : G₂ 0 = 0 := by
    simp [G₂, threeDimG₂_apply, hG₃_zero, Real.zero_rpow hα₂_pos.ne',
      Real.zero_rpow (inv_pos.mpr hα₂_pos).ne']
  have hnn : ∀ x ≥ 0, 0 ≤ G₁ x ∧ 0 ≤ G₂ x ∧ 0 ≤ G₃ x := fun x hx ↦
    ⟨Real.rpow_nonneg (div_nonneg (hrem₁ x hx) hγ₁.le) _,
      Real.rpow_nonneg (div_nonneg (hrem₂ x hx) hγ₂.le) _,
      (hG₃_bounds x hx).1⟩
  refine ⟨⟨hG₁_zero, hG₂_zero, hG₃_zero⟩, hnn, fun hG₃_cont ↦ ⟨?_, ?_⟩, fun x hx b hb ↦ ?_⟩
  · refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (inv_pos.mpr hα₁_pos).le
    exact ((continuousOn_id.mul continuousOn_const).sub
      ((hG₃_cont.rpow_const fun _ _ ↦ Or.inr hα₁_pos.le).const_mul _)).div_const _
  · refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (inv_pos.mpr hα₂_pos).le
    exact ((continuousOn_id.mul continuousOn_const).sub
      ((hG₃_cont.rpow_const fun _ _ ↦ Or.inr hα₂_pos.le).const_mul _)).div_const _
  · obtain ⟨hG₁_nn, hG₂_nn, hG₃_nn⟩ := hnn x hx
    rw [Real.mul_rpow hb hG₁_nn, Real.mul_rpow hb hG₂_nn,
      Real.mul_rpow hb hG₃_nn, Real.mul_rpow hb hG₃_nn]
    have hG₁_pow : γ₁ * (G₁ x) ^ α₁ = x * η₁ - γ₃ * (G₃ x) ^ α₁ := by
      dsimp [G₁, threeDimG₁]
      rw [← Real.rpow_mul (div_nonneg (hrem₁ x hx) hγ₁.le),
        inv_mul_cancel₀ hα₁_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hγ₁.ne']
    have hG₂_pow : γ₂ * (G₂ x) ^ α₂ = x * η₂ - γ₃Tilde * (G₃ x) ^ α₂ := by
      dsimp [G₂, threeDimG₂]
      rw [← Real.rpow_mul (div_nonneg (hrem₂ x hx) hγ₂.le),
        inv_mul_cancel₀ hα₂_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hγ₂.ne']
    calc γ₁ * (b ^ α₁ * G₁ x ^ α₁) + γ₂ * (b ^ α₂ * G₂ x ^ α₂) +
          (γ₃ * (b ^ α₁ * G₃ x ^ α₁) + γ₃Tilde * (b ^ α₂ * G₃ x ^ α₂))
        = (γ₁ * G₁ x ^ α₁ + γ₃ * G₃ x ^ α₁) * b ^ α₁ +
            (γ₂ * G₂ x ^ α₂ + γ₃Tilde * G₃ x ^ α₂) * b ^ α₂ := by ring
      _ = x * (η₁ * b ^ α₁ + η₂ * b ^ α₂) := by rw [hG₁_pow, hG₂_pow]; ring

/-- Non-singletonness of the two-index generating class in dimension $d = 3$: for every
$2 \ge \alpha_1 > \alpha_2 > 1$, $\eta_1, \eta_2 > 0$, and $\gamma_1, \gamma_2, \gamma_3,
\tilde{\gamma}_3 > 0$, every parameter $\theta \in [0, 1]$ yields a continuous nonnegative
generating triple $(G_1^{(\theta)}, G_2^{(\theta)}, G_3^{(\theta)})$ vanishing at $0$ that satisfies
the two-power Laplace identity, with $G_3^{(0)} \equiv 0$ (the canonical two-coordinate embedding)
and $G_3^{(\theta)}(x) > 0$ for all $\theta \in (0, 1]$ and $x > 0$ (and distinct triples for
distinct $\theta_1 \neq \theta_2$ in $[0, 1]$). -/
theorem exists_distinct_three_dim_generating_pairs
    {α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ}
    (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₃Tilde : 0 < γ₃Tilde) :
    ∃ G : ℝ → Fin 3 → ℝ → ℝ,
      (∀ θ ∈ Icc (0 : ℝ) 1,
        (∀ i, ContinuousOn (G θ i) (Ici 0)) ∧
        (∀ i, G θ i 0 = 0) ∧
        (∀ i, ∀ x ≥ 0, 0 ≤ G θ i x) ∧
        ∀ x ≥ 0, ∀ b ≥ 0,
          γ₁ * (b * G θ 0 x) ^ α₁ + γ₂ * (b * G θ 1 x) ^ α₂ +
            (γ₃ * (b * G θ 2 x) ^ α₁ + γ₃Tilde * (b * G θ 2 x) ^ α₂) =
            x * (η₁ * b ^ α₁ + η₂ * b ^ α₂)) ∧
      (∀ x ≥ 0, G 0 2 x = 0) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x > 0, 0 < G θ 2 x) ∧
      ∀ θ₁ ∈ Icc (0 : ℝ) 1, ∀ θ₂ ∈ Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → G θ₁ 2 1 ≠ G θ₂ 2 1 := by
  have hα₁_pos : 0 < α₁ := (zero_lt_one.trans hα₂).trans hα₁₂
  have hα₂_pos : 0 < α₂ := zero_lt_one.trans hα₂
  let M_cap : ℝ → ℝ := fun x ↦ min ((η₁ / γ₃ * x) ^ (α₁⁻¹)) ((η₂ / γ₃Tilde * x) ^ (α₂⁻¹))
  have hM_cap_cont : ContinuousOn M_cap (Ici 0) :=
    ((continuousOn_id.const_mul _).rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hα₁_pos).le).inf
      ((continuousOn_id.const_mul _).rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hα₂_pos).le)
  have hM_cap_pos : ∀ x > 0, 0 < M_cap x := fun x hx ↦
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  let G₃ : ℝ → ℝ → ℝ := fun θ x ↦ θ * M_cap x
  let G : ℝ → Fin 3 → ℝ → ℝ := fun θ ↦
    ![threeDimG₁ α₁ η₁ γ₁ γ₃ (G₃ θ), threeDimG₂ α₂ η₂ γ₂ γ₃Tilde (G₃ θ), G₃ θ]
  refine ⟨G, fun θ hθ ↦ ?_, fun x _ ↦ by simp [G, G₃],
    fun θ hθ x hx ↦ mul_pos hθ.1 (hM_cap_pos x hx),
    fun θ₁ _ θ₂ _ hne h_eq ↦ hne (mul_right_cancel₀ (hM_cap_pos 1 one_pos).ne' h_eq)⟩
  have hbounds : ∀ x ≥ 0, G₃ θ x ∈ Icc 0 (M_cap x) := fun x hx ↦ by
    have hM_nn : 0 ≤ M_cap x :=
      le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    exact ⟨mul_nonneg hθ.1 hM_nn, mul_le_of_le_one_left hM_nn hθ.2⟩
  obtain ⟨⟨hz1, hz2, hz3⟩, hnn, hcont_imp, hid⟩ :=
    three_dim_generating_pair_eq hα₂ hα₁₂ hη₁ hη₂ hγ₁ hγ₂ hγ₃ hγ₃Tilde hbounds
  have hG₃_cont : ContinuousOn (G₃ θ) (Ici 0) := hM_cap_cont.const_mul θ
  obtain ⟨hc1, hc2⟩ := hcont_imp hG₃_cont
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun x hx b hb ↦ hid x hx b hb⟩
  · fin_cases i <;> simp [G, hc1, hc2, hG₃_cont]
  · fin_cases i
    · exact hz1
    · exact hz2
    · exact hz3
  · fin_cases i
    · exact (hnn x hx).1
    · exact (hnn x hx).2.1
    · exact (hnn x hx).2.2

end Papers.arxiv_2402_07503
