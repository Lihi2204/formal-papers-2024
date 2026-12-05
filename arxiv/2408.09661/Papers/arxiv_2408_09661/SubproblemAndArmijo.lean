module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Papers.arxiv_2408_09661.EBSASpecs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# EBSA Subproblem Boundedness and Armijo Backtracking Step Bounds

Inner-regime recurrence ($K_1$ infinite and $\gamma_k \to 0$), multiplier boundedness along
convergent $K_1$-subsequences, full-sequence oscillation counterexample to Theorem 4.1, and
Armijo backtracking existence and uniform step-size lower bounds.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.infinite_inK1_and_tendsto_γ_zero`,
  `BilevelProblem.isBounded_s_of_inK1_subseq`, `exists_counterexample_thm_4_1_subsequence`.
- `Papers.arxiv_2408_09661.BilevelProblem.exists_armijo_step`,
  `BilevelProblem.IsEBSARun.min_le_α`.

## Source correspondence

- `arXiv:2408.09661v1`, Section 4.1 (`\label{sbound}`, lines 2165-2298,
  2486-2513).

## Formalization Notes

- In `arXiv:2408.09661v1`, Theorem 4.1 (`\label{sbound}`, lines 2165-2247) assumes only a
  subsequential limit of $\{(x_k, y_{k+1})\}$, whereas lines 2214-2226 take full-sequence limits;
  oscillating iterates can keep $K_1 = \emptyset$ (`exists_counterexample_thm_4_1_subsequence`).
  Part (i) holds if $\{(x_k, y_{k+1})\}$ converges upon eventual failure of (\ref{al4}), and
  part (ii) holds unconditionally along every convergent subsequence in $K_1$.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient NNReal

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Inner Acceptance Recurrence, Multiplier Boundedness, and Counterexample -/

private lemma tendsto_finset_sum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ι → α → E} {l : Filter α} {a : ι → E} (s : Finset ι)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b t hb ih =>
    simpa [Finset.sum_insert hb] using
      (hf b (Finset.mem_insert_self b t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_partial_grad_y {d l : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → ℝ}
    (hΦ : ContDiff ℝ 2 (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      Φ xy.ofLp.1 xy.ofLp.2)) :
    Continuous (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      ∇ (Φ xy.ofLp.1) xy.ofLp.2) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin l))).symm
  let inr := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  rw [show (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      ∇ (Φ xy.ofLp.1) xy.ofLp.2) = fun xy ↦ (InnerProductSpace.toDual ℝ _).symm
        ((fderiv ℝ (fun z ↦ Φ z.ofLp.1 z.ofLp.2) xy).comp inr) by
    ext xy : 1
    have hline : HasFDerivAt (fun y' ↦ (WithLp.toLp 2 (xy.ofLp.1, y') :
        WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)))) inr xy.ofLp.2 := by
      rw [show (fun y' ↦ (WithLp.toLp 2 (xy.ofLp.1, y') : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin l)))) = fun y' ↦ e (xy.ofLp.1, 0) + inr y' by
        ext y' : 1; apply WithLp.ofLp_injective 2; simp [e, inr]]
      exact inr.hasFDerivAt.const_add _
    have hcomp : HasFDerivAt (fun y' ↦ Φ xy.ofLp.1 y')
        ((fderiv ℝ (fun z ↦ Φ z.ofLp.1 z.ofLp.2) xy).comp inr) xy.ofLp.2 :=
      (((hΦ.of_le (by norm_num)).differentiable one_ne_zero xy).hasFDerivAt.comp xy.ofLp.2
        hline).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hcomp)).gradient]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    ((hΦ.continuous_fderiv (by norm_num)).clm_comp continuous_const)
private lemma not_tendsto_norm_atTop_of_extendedLowerLICQ
    (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)} {ySeq : ℕ → EuclideanSpace ℝ (Fin l)}
    {wSeq : ℕ → EuclideanSpace ℝ (Fin m)} {γSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hconv : Tendsto (fun j ↦ WithLp.toLp 2 (xSeq j, ySeq j)) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar)))) (hnorm : Tendsto (fun j ↦ ‖wSeq j‖) atTop atTop)
    (hphi : ∀ j, ‖∇ (P.lowerObj (xSeq j)) (ySeq j) +
      ∑ i : Fin m, wSeq j i • ∇ (fun y' ↦ P.lowerIneq (xSeq j) y' i) (ySeq j)‖ ≤ γSeq j)
    (hγ_div : Tendsto (fun j ↦ γSeq j / ‖wSeq j‖) atTop (𝓝 0))
    (hinact : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 →
      Tendsto (fun j ↦ wSeq j i / ‖wSeq j‖) atTop (𝓝 0))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar) : False := by
  obtain ⟨J₀, hJ₀⟩ := (tendsto_atTop.mp hnorm 1).exists_forall_of_atTop
  have hw_pos : ∀ j ≥ J₀, 0 < ‖wSeq j‖ := fun j hj ↦ lt_of_lt_of_le zero_lt_one (hJ₀ j hj)
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun j ↦
    if j < J₀ then (‖wSeq J₀‖)⁻¹ • wSeq J₀ else (‖wSeq j‖)⁻¹ • wSeq j
  have hu_mem : ∀ j, u j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun j ↦ by
    simp only [u, mem_sphere_zero_iff_norm]; split_ifs with hj <;>
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hw_pos _ (by omega)).ne']
  obtain ⟨sBar, hsBar, θ, hθ, hsub⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hu_mem
  have hsub' : Tendsto (fun n ↦ (‖wSeq (θ n)‖)⁻¹ • wSeq (θ n)) atTop (𝓝 sBar) := hsub.congr' <| by
    filter_upwards [hθ.tendsto_atTop (Ici_mem_atTop J₀)] with n hn
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Set.mem_Ici.mp hn))
  rw [hasStandingSmoothness_def] at hsmooth; rcases hsmooth with ⟨_, _, _, hfl2, hgl2⟩
  have hcoord : ∀ i : Fin m, Tendsto (fun n ↦ wSeq (θ n) i / ‖wSeq (θ n)‖) atTop (𝓝 (sBar i)) :=
    fun i ↦ (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.tendsto
      sBar).comp hsub').congr fun n ↦ by simp [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hconvθ := hconv.comp hθ.tendsto_atTop
  have hlhs := by
    simpa [zero_smul, zero_add] using ((tendsto_inv_atTop_zero.comp (hnorm.comp
      hθ.tendsto_atTop)).smul ((continuous_partial_grad_y hfl2).continuousAt.tendsto.comp
        hconvθ)).add (tendsto_finset_sum Finset.univ fun i _ ↦ (hcoord i).smul
          ((continuous_partial_grad_y (Φ := fun x y' ↦ P.lowerIneq x y' i)
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp
              hgl2)).continuousAt.tendsto.comp hconvθ))
  have hnorm0 : Tendsto (fun n ↦ ‖(‖wSeq (θ n)‖)⁻¹ • ∇ (P.lowerObj (xSeq (θ n))) (ySeq (θ n)) +
      ∑ i : Fin m, (wSeq (θ n) i / ‖wSeq (θ n)‖) •
        ∇ (fun y' ↦ P.lowerIneq (xSeq (θ n)) y' i) (ySeq (θ n))‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hγ_div.comp hθ.tendsto_atTop) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hθ.tendsto_atTop (Ici_mem_atTop J₀)] with n hn
    rw [show (‖wSeq (θ n)‖)⁻¹ • ∇ (P.lowerObj (xSeq (θ n))) (ySeq (θ n)) + ∑ i : Fin m,
        (wSeq (θ n) i / ‖wSeq (θ n)‖) • ∇ (fun y' ↦ P.lowerIneq (xSeq (θ n)) y' i) (ySeq (θ n)) =
        (‖wSeq (θ n)‖)⁻¹ • (∇ (P.lowerObj (xSeq (θ n))) (ySeq (θ n)) + ∑ i : Fin m,
          wSeq (θ n) i • ∇ (fun y' ↦ P.lowerIneq (xSeq (θ n)) y' i) (ySeq (θ n))) by
      rw [smul_add, Finset.smul_sum]; simp only [smul_smul, div_eq_inv_mul],
      norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hphi (θ n)) (hw_pos (θ n) hn).le
  have hsBar_inact : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → sBar i = 0 := fun i hi ↦
    tendsto_nhds_unique (hcoord i) ((hinact i hi).comp hθ.tendsto_atTop)
  have hact_sum : ∑ i : {i : Fin m // 0 ≤ P.lowerIneq xBar yBar i},
      sBar i.1 • ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar = 0 := by
    classical
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin m ↦ 0 ≤ P.lowerIneq xBar yBar i)
      (fun _ ↦ by simp) (fun i ↦ sBar i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar),
      ← norm_eq_zero.mp (tendsto_nhds_unique hlhs.norm hnorm0)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      simp [hsBar_inact i hi]
  rw [hasExtendedLowerLICQ_def, Fintype.linearIndependent_iff] at hlicq
  have hs0 : sBar = 0 := by
    ext i; by_cases hi : 0 ≤ P.lowerIneq xBar yBar i
    · simpa using hlicq (fun j ↦ sBar j.1) hact_sum ⟨i, hi⟩
    · exact hsBar_inact i (not_le.mp hi)
  have h1 : ‖sBar‖ = 1 := mem_sphere_zero_iff_norm.mp hsBar
  simp [hs0] at h1
private lemma abs_sbalPsi_le_of_nonneg (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    {s : EuclideanSpace ℝ (Fin m)} {i : Fin m} (hsi : 0 ≤ s i) :
    |P.sbalPsi r ρ x y s i| ≤ |P.lowerIneq x y i| + Real.sqrt (r * ρ) := by
  set g := P.lowerIneq x y i; set t := ρ * s i + g
  have hsq : Real.sqrt (t ^ 2 + 4 * r * ρ) ≤ |t| + 2 * Real.sqrt (r * ρ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have := mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg (r * ρ))
      nlinarith [sq_abs t, Real.sq_sqrt (mul_nonneg hr hρ.le)]⟩
  refine abs_le.mpr ⟨by
    rw [sbalPsi_apply]
    linarith [P.sbalZ_nonneg hr hρ x y s i, neg_abs_le g, Real.sqrt_nonneg (r * ρ)], ?_⟩
  rw [sbalPsi_apply, sbalZ_apply]
  change (1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + 4 * r * ρ) - t) + g ≤ |g| + Real.sqrt (r * ρ)
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at hsq; linarith [le_abs_self g]
  · push Not at ht; have := mul_nonneg hρ.le hsi
    rw [abs_of_neg ht] at hsq; linarith [abs_of_neg (by linarith : g < 0)]
private lemma inact_sTilde_psi_tendsto_zero (P : BilevelProblem d l m p q)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed)
    (hrun : P.IsEBSARun cfg tr) {k₀ : ℕ} (hk₀ : ∀ k ≥ k₀, ¬ tr.inK1 P k)
    {i : Fin m} {gBar : ℝ} (hgi : gBar < 0)
    (hg_lim : Tendsto (fun k ↦ P.lowerIneq (tr.x k) (tr.y (k + 1)) i) atTop (𝓝 gBar))
    (hsqrt : Tendsto (fun k ↦ Real.sqrt (tr.r k * tr.ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ tr.sTilde (k + 1) i) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i)
        atTop (𝓝 0) := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  let g : ℕ → ℝ := fun k ↦ P.lowerIneq (tr.x k) (tr.y (k + 1)) i
  set c := -gBar / 2; have hc : 0 < c := by dsimp [c]; linarith
  have hρ0 := hrun.ρ_pos hcfg 0; have hcρ0 : 0 < c / (2 * tr.ρ 0) := by positivity
  obtain ⟨K₁, hK₁⟩ := ((hg_lim.eventually (Iic_mem_nhds (by dsimp [c]; linarith : gBar < -c))).and
    (((by simpa using (hsqrt.pow 2).const_mul 4 : Tendsto (fun k ↦ 4 * (Real.sqrt (tr.r k *
      tr.ρ k)) ^ 2) atTop (𝓝 0)).eventually (Iic_mem_nhds (sq_pos_of_pos hc))).and
      (((by simpa using hsqrt.div_const cfg.ρBar : Tendsto (fun k ↦ Real.sqrt (tr.r k * tr.ρ k) /
        cfg.ρBar) atTop (𝓝 0)).eventually (Iic_mem_nhds hcρ0)).and
      ((by simpa using (hrun.tendsto_r_zero hcfg).div_const c : Tendsto (fun k ↦ tr.r k / c)
        atTop (𝓝 0)).eventually (Iic_mem_nhds hcρ0))))).exists_forall_of_atTop
  set M₁ := max k₀ K₁
  have hr_div_le : ∀ k ≥ M₁, tr.r k / (-g k) ≤ c / (2 * tr.ρ 0) := fun k hk ↦
    (div_le_div_of_nonneg_left (hrun.r_pos hcfg k).le hc
      (by linarith [(hK₁ k ((le_max_right _ _).trans hk)).1])).trans
      (hK₁ k ((le_max_right _ _).trans hk)).2.2.2
  have hstep_le : ∀ k ≥ M₁, tr.ρ k * tr.s k i ≤ c → tr.ρ (k + 1) * tr.s (k + 1) i ≤ c ∧
      tr.sTilde (k + 1) i ≤ Real.sqrt (tr.r k * tr.ρ k) / cfg.ρBar := fun k hk hle ↦ by
    rcases hK₁ k ((le_max_right _ _).trans hk) with ⟨hgk, _, hsq_le, _⟩
    set t := tr.ρ k * tr.s k i + g k
    have hκ : P.sbalKappa (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i ≤
        Real.sqrt (tr.r k * tr.ρ k) := by
      rw [sbalKappa_apply_eq_half_sqrt_add]
      have hsq : Real.sqrt (t ^ 2 + 4 * tr.r k * tr.ρ k) ≤ -t + 2 * Real.sqrt (tr.r k * tr.ρ k) :=
        Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg (tr.r k * tr.ρ k)], by
          have := mul_nonneg (by linarith : 0 ≤ -t) (Real.sqrt_nonneg (tr.r k * tr.ρ k))
          nlinarith [Real.sq_sqrt (mul_nonneg (hrun.r_pos hcfg k).le (hrun.ρ_pos hcfg k).le)]⟩
      linarith
    have hsT : tr.sTilde (k + 1) i ≤ Real.sqrt (tr.r k * tr.ρ k) / cfg.ρBar :=
      (hrunD.2.2.1 k i ▸ div_le_div_of_nonneg_right hκ (hrun.ρ_pos hcfg k).le).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hcfgD.2.2.2.2.2.2.2.2.1
          (hrun.ρ_mem_Icc hcfg k).1)
    have hs1 : tr.s (k + 1) i ≤ c / (2 * tr.ρ 0) := by
      rw [(hrunD.2.2.2.1 k (hk₀ k ((le_max_left _ _).trans hk))).1 i]; split_ifs
      · rw [show -tr.r k / g k = tr.r k / (-g k) by ring]; exact hr_div_le k hk
      · exact hsT.trans hsq_le
    have hρ1 := (hrun.ρ_mem_Icc hcfg (k + 1)).2; have hs1_nn := (hrun.s_pos_succ hcfg k i).le
    have hρc2 : tr.ρ 0 * (c / (2 * tr.ρ 0)) = c / 2 := by field_simp [hρ0.ne']
    exact ⟨by nlinarith [mul_le_mul hρ1 hs1 hs1_nn hρ0.le], hsT⟩
  have hex_small : ∃ M₂ ≥ M₁, tr.ρ M₂ * tr.s M₂ i ≤ c := by
    by_contra hgt_all; push Not at hgt_all
    have hdec : ∀ k ≥ M₁, tr.s (k + 1) i ≤ tr.s k i - c / (2 * tr.ρ 0) := fun k hk ↦ by
      rcases hK₁ k ((le_max_right _ _).trans hk) with ⟨hgk, h4r, _⟩
      have hrk := hrun.r_pos hcfg k; have hρk := hrun.ρ_pos hcfg k
      have h4r' : 4 * tr.r k * tr.ρ k ≤ c ^ 2 := by
        rwa [Real.sq_sqrt (mul_nonneg hrk.le hρk.le), ← mul_assoc] at h4r
      rw [(hrunD.2.2.2.1 k (hk₀ k ((le_max_left _ _).trans hk))).1 i]; split_ifs with hlt
      · have hs1_le : tr.s (k + 1) i ≤ c / (2 * tr.ρ 0) := by
          rw [(hrunD.2.2.2.1 k (hk₀ k ((le_max_left _ _).trans hk))).1 i,
            ite_eq_left_iff.mpr fun h ↦ absurd hlt h, show -tr.r k / g k = tr.r k / (-g k) by ring]
          exact hr_div_le k hk
        have hρ1 := (hrun.ρ_mem_Icc hcfg (k + 1)).2; have hs1_nn := (hrun.s_pos_succ hcfg k i).le
        have hρc2 : tr.ρ 0 * (c / (2 * tr.ρ 0)) = c / 2 := by field_simp [hρ0.ne']
        nlinarith [mul_le_mul hρ1 hs1_le hs1_nn hρ0.le, hgt_all (k + 1) (Nat.le_succ_of_le hk)]
      · rw [hrunD.2.2.1 k i, sbalKappa_apply]; set u := tr.ρ k * tr.s k i; set v := -g k
        have hpsi_le : P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i + g k ≤
            -c / 2 := by
          have hu := hgt_all k hk; have hv : c ≤ v := by linarith
          have hsq : Real.sqrt ((u - v) ^ 2 + 4 * tr.r k * tr.ρ k) ≤ u + v - c :=
            Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          rw [sbalZ_apply, show u + g k = u - v by ring]; linarith
        rw [show (P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i + g k + u) /
            tr.ρ k = tr.s k i + (P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i +
              g k) / tr.ρ k by dsimp [u]; field_simp [hρk.ne']; ring]
        have hdiv1 := (div_le_div_of_nonneg_right hpsi_le hρk.le).trans_eq
          (show (-c / 2) / tr.ρ k = -(c / (2 * tr.ρ k)) by ring)
        have hdiv2 : c / (2 * tr.ρ 0) ≤ c / (2 * tr.ρ k) := div_le_div_of_nonneg_left hc.le
          (by positivity) (by linarith [(hrun.ρ_mem_Icc hcfg k).2])
        linarith
    have hind : ∀ n : ℕ, tr.s (M₁ + n) i ≤ tr.s M₁ i - n * (c / (2 * tr.ρ 0)) := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        have := hdec (M₁ + n) (Nat.le_add_right M₁ n); rw [Nat.add_succ] at *; push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (tr.s M₁ i / (c / (2 * tr.ρ 0)))
    have := (div_lt_iff₀ hcρ0).mp hN
    have hpos : 0 < tr.s (M₁ + N) i := by
      rcases Nat.eq_zero_or_pos (M₁ + N) with h0 | hgt
      · have := hrun.s_pos_succ hcfg (M₁ + N) i; have := hdec (M₁ + N) (Nat.le_add_right M₁ N)
        linarith
      · simpa [Nat.sub_add_cancel hgt] using hrun.s_pos_succ hcfg (M₁ + N - 1) i
    linarith [hind N]
  rcases hex_small with ⟨M₂, hM₂_ge, hM₂⟩
  have hall_le : ∀ k ≥ M₂, tr.ρ k * tr.s k i ≤ c := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hM₂ | succ k hk ih => exact (hstep_le k (hM₂_ge.trans hk) ih).1
  have hsT0 : Tendsto (fun k ↦ tr.sTilde (k + 1) i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsqrt.div_const cfg.ρBar)
      (Filter.Eventually.of_forall fun k ↦ hrunD.2.2.1 k i ▸ div_nonneg (P.sbalKappa_nonneg
        (hrun.r_pos hcfg k).le (hrun.ρ_pos hcfg k) _ _ _ i) (hrun.ρ_pos hcfg k).le)
      (by filter_upwards [Ici_mem_atTop M₂] with k hk
          exact (hstep_le k (hM₂_ge.trans hk) (hall_le k hk)).2)
  have hs0 : Tendsto (fun k ↦ tr.s k i) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hrun.tendsto_r_zero hcfg).div_const c).max hsT0)
      (Filter.Eventually.of_forall fun k ↦ (hrun.s_pos_succ hcfg k i).le) ?_
    filter_upwards [Ici_mem_atTop M₂] with k hk
    rw [(hrunD.2.2.2.1 k (hk₀ k ((le_max_left _ _).trans (hM₂_ge.trans hk)))).1 i]; split_ifs
    · rw [show -tr.r k / g k = tr.r k / (-g k) by ring]
      exact (div_le_div_of_nonneg_left (hrun.r_pos hcfg k).le hc
        (by linarith [(hK₁ k ((le_max_right _ _).trans (hM₂_ge.trans hk))).1])).trans
          (le_max_left _ _)
    · exact le_max_right _ _
  refine ⟨hsT0, squeeze_zero_norm (fun k ↦ ?_)
    (by simpa using (hsT0.sub hs0).abs.const_mul (tr.ρ 0))⟩
  rw [show P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i =
      tr.ρ k * (tr.sTilde (k + 1) i - tr.s k i) by
    rw [sbalPsi_apply, P.sbalZ_add_lowerIneq_eq_sub, hrunD.2.2.1 k i]
    field_simp [(hrun.ρ_pos hcfg k).ne'], Real.norm_eq_abs, abs_mul,
    abs_of_pos (hrun.ρ_pos hcfg k)]
  exact mul_le_mul_of_nonneg_right (hrun.ρ_mem_Icc hcfg k).2 (abs_nonneg _)
private lemma active_sTilde_tendsto_atTop (P : BilevelProblem d l m p q)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed)
    (hrun : P.IsEBSARun cfg tr) {k₀ : ℕ} (hk₀ : ∀ k ≥ k₀, ¬ tr.inK1 P k)
    {i₀ : Fin m} {gBar : ℝ} (hi₀ : 0 < gBar)
    (hg_lim : Tendsto (fun k ↦ P.lowerIneq (tr.x k) (tr.y (k + 1)) i₀) atTop (𝓝 gBar)) :
    Tendsto (fun k ↦ ‖tr.sTilde (k + 1)‖) atTop atTop := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  set δ := gBar / 2; have hδ : 0 < δ := half_pos hi₀
  obtain ⟨K₃, hK₃⟩ := (hg_lim.eventually
    (Ici_mem_nhds (by dsimp [δ]; linarith : δ < gBar))).exists_forall_of_atTop
  set M₃ := max k₀ K₃
  have hs_grow : ∀ n : ℕ, tr.s M₃ i₀ + n * (δ / tr.ρ 0) ≤ tr.s (M₃ + n) i₀ := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      have hgk := hK₃ (M₃ + n) ((le_max_right _ _).trans (Nat.le_add_right M₃ n))
      have hρn := hrun.ρ_pos hcfg (M₃ + n)
      have hs1 : tr.s (M₃ + n + 1) i₀ = tr.s (M₃ + n) i₀ + (P.sbalZ (tr.r (M₃ + n))
          (tr.ρ (M₃ + n)) (tr.x (M₃ + n)) (tr.y (M₃ + n + 1)) (tr.s (M₃ + n)) i₀ +
          P.lowerIneq (tr.x (M₃ + n)) (tr.y (M₃ + n + 1)) i₀) / tr.ρ (M₃ + n) := by
        rw [(hrunD.2.2.2.1 (M₃ + n) (hk₀ _ ((le_max_left _ _).trans (Nat.le_add_right M₃ n)))).1
          i₀, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (by linarith [hcfgD.1])),
          hrunD.2.2.1 (M₃ + n) i₀, sbalKappa_apply]; field_simp [hρn.ne']; ring
      have hz := P.sbalZ_nonneg (hrun.r_pos hcfg (M₃ + n)).le hρn (tr.x (M₃ + n))
        (tr.y (M₃ + n + 1)) (tr.s (M₃ + n)) i₀
      have hinc := (div_le_div_of_nonneg_left hδ.le hρn (hrun.ρ_mem_Icc hcfg (M₃ + n)).2).trans
        (div_le_div_of_nonneg_right (by linarith : δ ≤ P.sbalZ (tr.r (M₃ + n)) (tr.ρ (M₃ + n))
          (tr.x (M₃ + n)) (tr.y (M₃ + n + 1)) (tr.s (M₃ + n)) i₀ + P.lowerIneq (tr.x (M₃ + n))
          (tr.y (M₃ + n + 1)) i₀) hρn.le)
      rw [← Nat.add_assoc M₃ n 1, hs1]; push_cast; linarith
  rw [tendsto_atTop]; intro R
  obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 - tr.s M₃ i₀) / (δ / tr.ρ 0))
  refine Filter.eventually_atTop.mpr ⟨M₃ + N, fun k hk ↦ ?_⟩
  have hnot : ¬ P.lowerIneq (tr.x k) (tr.y (k + 1)) i₀ < -cfg.ε := not_lt_of_ge
    (by linarith [hK₃ k ((le_max_right _ _).trans (le_trans (Nat.le_add_right M₃ N) hk)), hcfgD.1])
  have heq : tr.sTilde (k + 1) i₀ = tr.s (k + 1) i₀ := by
    rw [(hrunD.2.2.2.1 k (hk₀ k ((le_max_left _ _).trans
      (le_trans (Nat.le_add_right M₃ N) hk)))).1 i₀, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hge := hs_grow (k + 1 - M₃); rw [Nat.add_sub_of_le (by omega)] at hge
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (by omega : N ≤ k + 1 - M₃))
    (div_nonneg hδ.le (hrun.ρ_pos hcfg 0).le)
  have hN' := (div_lt_iff₀ (div_pos hδ (hrun.ρ_pos hcfg 0))).mp hN
  have hcoord : tr.sTilde (k + 1) i₀ ≤ ‖tr.sTilde (k + 1)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (heq ▸ (hrun.s_pos_succ hcfg k i₀).le)] using
      PiLp.norm_apply_le (tr.sTilde (k + 1)) i₀
  linarith [le_max_left R 0]
/-- Repaired inner-regime recurrence: under extended LICQ at $(\bar{x}, \bar{y})$, if
$\{(x_k, y_{k+1})\}$ converges to $(\bar{x}, \bar{y})$ whenever $K_1$ is finite, then $K_1$ is
infinite and $\gamma_k \to 0$. -/
theorem infinite_inK1_and_tendsto_γ_zero (P : BilevelProblem d l m p q)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hsmooth : P.HasStandingSmoothness) (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hconv : ¬ Set.Infinite {k | tr.inK1 P k} →
      Tendsto (fun k ↦ WithLp.toLp 2 (tr.x k, tr.y (k + 1))) atTop
        (𝓝 (WithLp.toLp 2 (xBar, yBar))))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar) :
    Set.Infinite {k | tr.inK1 P k} ∧ Tendsto tr.γ atTop (𝓝 0) := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  suffices hInf : Set.Infinite {k | tr.inK1 P k} from
    ⟨hInf, hrun.tendsto_γ_zero_of_infinite_inK1 hcfg hInf⟩
  by_contra hNotInf; have hxy := hconv hNotInf
  obtain ⟨B, hB⟩ := (Set.not_infinite.mp hNotInf).bddAbove; set k₀ := B + 1
  have hk₀ : ∀ k ≥ k₀, ¬ tr.inK1 P k := fun k hk hK ↦ not_le_of_gt (Nat.lt_of_succ_le hk) (hB hK)
  have hγ_const : ∀ k ≥ k₀, tr.γ k = tr.γ k₀ := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl | succ k hk ih => exact ((hrun.γ_step k).2 (hk₀ k hk)).trans ih
  have hg_lim : ∀ i : Fin m, Tendsto (fun k ↦ P.lowerIneq (tr.x k) (tr.y (k + 1)) i) atTop
      (𝓝 (P.lowerIneq xBar yBar i)) := fun i ↦ by
    rw [hasStandingSmoothness_def] at hsmooth
    exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp
      hsmooth.2.2.2.2.continuous).tendsto _).comp hxy
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (tr.r k * tr.ρ k)) atTop (𝓝 0) := by
    simpa using (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hrun.tendsto_r_zero hcfg).mul_const (tr.ρ 0))
      (fun k ↦ mul_nonneg (hrun.r_pos hcfg k).le (hrun.ρ_pos hcfg k).le)
      (fun k ↦ mul_le_mul_of_nonneg_left (hrun.ρ_mem_Icc hcfg k).2 (hrun.r_pos hcfg k).le)).sqrt
  have hinact := fun i hgi ↦ P.inact_sTilde_psi_tendsto_zero hcfg hrun hk₀ hgi (hg_lim i) hsqrt
  have hex_pos : ∃ i₀ : Fin m, 0 < P.lowerIneq xBar yBar i₀ := by
    by_contra hall_le; push Not at hall_le
    have hpsi_all : ∀ i : Fin m, Tendsto (fun k ↦
        P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i) atTop (𝓝 0) := fun i ↦ by
      rcases lt_or_eq_of_le (hall_le i) with hlt | heq
      · exact (hinact i hlt).2
      · refine squeeze_zero_norm' ?_ (by simpa [heq] using (hg_lim i).abs.add hsqrt)
        filter_upwards [Ici_mem_atTop 1] with k hk
        rw [Real.norm_eq_abs]
        exact P.abs_sbalPsi_le_of_nonneg (hrun.r_pos hcfg k).le (hrun.ρ_pos hcfg k) _ _
          (by simpa [Nat.sub_add_cancel hk] using (hrun.s_pos_succ hcfg (k - 1) i).le)
    have hpsi_norm := (by simpa using (tendsto_finset_sum Finset.univ fun i _ ↦
        (hpsi_all i).norm.pow 2).sqrt : Tendsto (fun k ↦ Real.sqrt (∑ i : Fin m,
          ‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i‖ ^ 2)) atTop
        (𝓝 0)).congr fun k ↦ by rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨K, hK⟩ :=
      (hpsi_norm.eventually (Iio_mem_nhds (hrun.γ_pos hcfg k₀))).exists_forall_of_atTop
    have hlt := hK (max k₀ K) (le_max_right _ _)
    rw [← hγ_const (max k₀ K) (le_max_left _ _)] at hlt
    exact hk₀ (max k₀ K) (le_max_left _ _) (EBSASequence.inK1_iff.mpr hlt.le)
  rcases hex_pos with ⟨i₀, hi₀⟩
  have hsT_top := P.active_sTilde_tendsto_atTop hcfg hrun hk₀ hi₀ (hg_lim i₀)
  exact P.not_tendsto_norm_atTop_of_extendedLowerLICQ hsmooth hxy hsT_top
    (fun j ↦ by simpa [sbalPhi_def, hrunD.2.2.1 j] using hrunD.2.1 j)
    ((by simpa using (tendsto_inv_atTop_zero.comp hsT_top).const_mul (tr.γ k₀) :
      Tendsto (fun j ↦ tr.γ k₀ * (‖tr.sTilde (j + 1)‖)⁻¹) atTop (𝓝 0)).congr'
      (by filter_upwards [Ici_mem_atTop k₀] with j hj; rw [hγ_const j hj, div_eq_mul_inv]))
    (fun i hi ↦ by
      simpa [div_eq_mul_inv] using (hinact i hi).1.mul (tendsto_inv_atTop_zero.comp hsT_top))
    hlicq
/-- Boundedness of the lower-level multipliers $\{s_{\varphi(j) + 1}\}$ along any convergent
subsequence inside $K_1$ under extended LICQ at the limit $(\bar{x}, \bar{y})$. -/
theorem isBounded_s_of_inK1_subseq (P : BilevelProblem d l m p q)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hsmooth : P.HasStandingSmoothness) (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hK1 : ∀ j, tr.inK1 P (φ j))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hconv : Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ j), tr.y (φ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar))))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar) :
    Bornology.IsBounded (Set.range fun j ↦ tr.s (φ j + 1)) := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  by_contra hUnbdd
  have hex_gt : ∀ (M : ℝ) (J : ℕ), ∃ j > J, M < ‖tr.s (φ j + 1)‖ := fun M J ↦ by
    let F := (Finset.range (J + 1)).fold max (0 : ℝ) fun j ↦ ‖tr.s (φ j + 1)‖
    by_contra hnone; push Not at hnone
    refine hUnbdd ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max M F, ?_⟩)
    rintro _ ⟨j, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hle : j ≤ J
    · exact (((Finset.fold_max_le F).mp le_rfl).2 j
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)
    · exact (hnone j (not_le.mp hle)).trans (le_max_left _ _)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_gt (1 : ℝ) 0))
    fun m prev ↦ Classical.choose (hex_gt ((m : ℝ) + 2) prev)
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex_gt ((n : ℝ) + 2) (ψ n))).1
  have hψ_gt : ∀ n : ℕ, (n + 1 : ℝ) < ‖tr.s (φ (ψ n) + 1)‖ := fun n ↦ by
    cases n with
    | zero => rw [Nat.cast_zero, zero_add]; exact (Classical.choose_spec (hex_gt (1 : ℝ) 0)).2
    | succ m =>
      have hm := (Classical.choose_spec (hex_gt ((m : ℝ) + 2) (ψ m))).2; push_cast; linarith
  have hnorm_top : Tendsto (fun n ↦ ‖tr.s (φ (ψ n) + 1)‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hψ_gt n).le)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hInfK1 : Set.Infinite {k | tr.inK1 P k} :=
    (Set.infinite_range_of_injective hφ.injective).mono (by rintro _ ⟨j, rfl⟩; exact hK1 j)
  have hγ_sub :=
    (hrun.tendsto_γ_zero_of_infinite_inK1 hcfg hInfK1).comp (hφ.comp hψ).tendsto_atTop
  have hr_sub := (hrun.tendsto_r_zero hcfg).comp (hφ.comp hψ).tendsto_atTop
  have hinact : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 →
      Tendsto (fun n ↦ tr.s (φ (ψ n) + 1) i / ‖tr.s (φ (ψ n) + 1)‖) atTop (𝓝 0) := fun i hgi ↦ by
    have hg_sub : Tendsto (fun n ↦ P.lowerIneq (tr.x (φ (ψ n))) (tr.y (φ (ψ n) + 1)) i)
        atTop (𝓝 (P.lowerIneq xBar yBar i)) := by
      rw [hasStandingSmoothness_def] at hsmooth
      exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.comp
        hsmooth.2.2.2.2.continuous).tendsto _).comp (hconv.comp hψ.tendsto_atTop)
    have hprod0 : Tendsto (fun n ↦ (tr.s (φ (ψ n) + 1) i / ‖tr.s (φ (ψ n) + 1)‖) *
        P.lowerIneq (tr.x (φ (ψ n))) (tr.y (φ (ψ n) + 1)) i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hγ_sub.add (hr_sub.mul (tendsto_inv_atTop_zero.comp hnorm_top)))
      set k := φ (ψ n); have hk := hK1 (ψ n)
      have hpos_norm : 0 < ‖tr.s (k + 1)‖ := by linarith [hψ_gt n]
      have hu_nn : 0 ≤ tr.s (k + 1) i / ‖tr.s (k + 1)‖ :=
        div_nonneg (hrun.s_pos_succ hcfg k i).le hpos_norm.le
      have hu_le1 : tr.s (k + 1) i / ‖tr.s (k + 1)‖ ≤ 1 := (div_le_one hpos_norm).mpr
        (by simpa [Real.norm_eq_abs, abs_of_pos (hrun.s_pos_succ hcfg k i)] using
          PiLp.norm_apply_le (tr.s (k + 1)) i)
      have hzk : tr.s (k + 1) i *
          P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i = tr.r k := by
        rw [(hrunD.2.2.2.2 k hk).2.2.2.1, hrunD.2.2.1 k i, div_mul_eq_mul_div, mul_comm,
          P.sbalZ_mul_sbalKappa (hrun.r_pos hcfg k).le (hrun.ρ_pos hcfg k),
          mul_div_cancel_left₀ _ (hrun.ρ_pos hcfg k).ne']
      have hpsi_le : |P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i +
          P.lowerIneq (tr.x k) (tr.y (k + 1)) i| ≤ tr.γ k := by
        have hp := PiLp.norm_apply_le
          (P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)) i
        rw [Real.norm_eq_abs, sbalPsi_apply] at hp; exact hp.trans (EBSASequence.inK1_iff.mp hk)
      have hid : (tr.s (k + 1) i / ‖tr.s (k + 1)‖) * P.lowerIneq (tr.x k) (tr.y (k + 1)) i =
          (tr.s (k + 1) i / ‖tr.s (k + 1)‖) * (P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1))
            (tr.s k) i + P.lowerIneq (tr.x k) (tr.y (k + 1)) i) - tr.r k * (‖tr.s (k + 1)‖)⁻¹ := by
        calc (tr.s (k + 1) i / ‖tr.s (k + 1)‖) * P.lowerIneq (tr.x k) (tr.y (k + 1)) i
            = (tr.s (k + 1) i * P.sbalZ (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i -
                tr.r k) * (‖tr.s (k + 1)‖)⁻¹ +
              (tr.s (k + 1) i / ‖tr.s (k + 1)‖) * P.lowerIneq (tr.x k) (tr.y (k + 1)) i := by
              rw [hzk, sub_self, zero_mul, zero_add]
          _ = _ := by ring
      rw [Real.norm_eq_abs, hid]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hu_nn, abs_mul, abs_of_pos (hrun.r_pos hcfg k),
        abs_inv, abs_of_pos hpos_norm]
      nlinarith [hrun.γ_pos hcfg k]
    have hdiv := hprod0.div hg_sub hgi.ne; rw [zero_div] at hdiv
    exact hdiv.congr' (by
      filter_upwards [hg_sub.eventually_ne hgi.ne] with n hne; exact mul_div_cancel_right₀ _ hne)
  exact P.not_tendsto_norm_atTop_of_extendedLowerLICQ hsmooth (hconv.comp hψ.tendsto_atTop)
    hnorm_top (fun n ↦ by
      have hphi := hrunD.2.1 (φ (ψ n)); rw [sbalPhi_def] at hphi
      rwa [Finset.sum_congr rfl fun i _ ↦ by
        rw [(hrunD.2.2.2.2 (φ (ψ n)) (hK1 (ψ n))).2.2.2.1, hrunD.2.2.1 (φ (ψ n)) i]])
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hγ_sub.mul (tendsto_inv_atTop_zero.comp hnorm_top))
      (fun _ ↦ div_nonneg (hrun.γ_pos hcfg _).le (norm_nonneg _))
      (fun _ ↦ le_of_eq (div_eq_mul_inv _ _)))
    hinact hlicq
end BilevelProblem
/-- Genuine-carrier counterexample showing that subsequential convergence of $\{(x_k, y_{k+1})\}$
to an extended-LICQ point does not suffice for $K_1$ to be nonempty when iterates outside the
subsequence oscillate. -/
theorem exists_counterexample_thm_4_1_subsequence :
    ∃ (P : BilevelProblem 1 1 1 1 1) (cfg : EBSASettings) (tr : EBSASequence 1 1 1 1 1)
      (xBar : EuclideanSpace ℝ (Fin 1)) (yBar : EuclideanSpace ℝ (Fin 1)) (φ : ℕ → ℕ),
      P.HasStandingSmoothness ∧ P.HasUpperRegularity ∧ cfg.WellFormed ∧ P.IsEBSARun cfg tr ∧
        StrictMono φ ∧
        Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ j), tr.y (φ j + 1))) atTop
          (𝓝 (WithLp.toLp 2 (xBar, yBar))) ∧
        P.HasExtendedLowerLICQ xBar yBar ∧
        (∀ k : ℕ, ¬ tr.inK1 P k) ∧ (∀ k : ℕ, tr.γ k = tr.γ 0) ∧ 0 < tr.γ 0 := by
  let P : BilevelProblem 1 1 1 1 1 :=
    { upperObj := fun _ _ ↦ 0, upperIneq := fun _ _ ↦ 0, upperEq := fun _ _ ↦ 0
      lowerObj := fun _ _ ↦ 0
      lowerIneq := fun _ y ↦ WithLp.toLp 2 fun _ ↦ 9 + 11 * Real.sin (y 0) }
  let cfg : EBSASettings :=
    { ε := 1, β := 1 / 2, δ₀ := 1 / 2, δ₁ := 1 / 4, δ₂ := 1 / 2, ρBar := 1 / 2,
      lamMax := 1, muMin := -1, muMax := 1 }
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1)
    | 0 => 0 | k + 1 => WithLp.toLp 2 fun _ ↦ (-1 : ℝ) ^ (k + 1) * (Real.pi / 2)
  let rSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let ρSeq : ℕ → ℝ | 0 => 3 / 4 | _ + 1 => 1 / 2
  let sSeq : ℕ → ℝ := Nat.rec (20 : ℝ) fun k prev ↦ if Even k then rSeq k / 2 else
    P.sbalKappa (rSeq k) (ρSeq k) 0 (ySeq (k + 1)) (WithLp.toLp 2 fun _ ↦ prev) 0 / ρSeq k
  let tr : EBSASequence 1 1 1 1 1 :=
    { x := fun _ ↦ 0, y := ySeq, yTilde := fun _ ↦ 0, s := fun k ↦ WithLp.toLp 2 fun _ ↦ sSeq k,
      sTilde := fun k ↦ match k with
        | 0 => 0
        | k + 1 => WithLp.toLp 2 fun _ ↦ P.sbalKappa (rSeq k) (ρSeq k) 0 (ySeq (k + 1))
            (WithLp.toLp 2 fun _ ↦ sSeq k) 0 / ρSeq k,
      r := rSeq, ρ := ρSeq, c := fun _ ↦ 1, γ := fun _ ↦ 1 / 2, τ := fun _ ↦ 1,
      εSeq := fun _ ↦ 1, lam := fun _ ↦ 0, mu := fun _ ↦ 0, Vtilde := fun _ ↦ 0,
      dDir := fun _ ↦ 0, lStep := fun _ ↦ 0, α := fun _ ↦ 1 }
  let yBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -(Real.pi / 2)
  have hρ_pos : ∀ k, 0 < ρSeq k := fun k ↦ by cases k <;> norm_num [ρSeq]
  have hr_bounds : ∀ k, 0 < rSeq k ∧ rSeq k ≤ 1 := fun k ↦
    ⟨pow_pos (by norm_num) k, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hg_val (k : ℕ) : P.lowerIneq 0 (ySeq (k + 1)) 0 = 9 + 11 * (-1 : ℝ) ^ (k + 1) := by
    change 9 + 11 * Real.sin ((-1 : ℝ) ^ (k + 1) * (Real.pi / 2)) = _
    rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> rw [h] <;> simp [Real.sin_pi_div_two]
  have hg_even (j : ℕ) : P.lowerIneq 0 (ySeq (2 * j + 1)) 0 = -2 := by
    rw [hg_val, (show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_one_pow]; ring
  have hg_odd (j : ℕ) : P.lowerIneq 0 (ySeq (2 * j + 2)) 0 = 20 := by
    rw [hg_val, (show Even (2 * j + 2) from ⟨j + 1, by ring⟩).neg_one_pow]; ring
  have hs_even_ge : ∀ j : ℕ, 20 ≤ sSeq (2 * j) := fun j ↦ by
    cases j with | zero => norm_num [sSeq] | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring]; dsimp only [sSeq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)),
        BilevelProblem.sbalKappa_apply, hg_odd j]
      have := P.sbalZ_pos (hr_bounds (2 * j + 1)).1 (hρ_pos (2 * j + 1)) 0 (ySeq (2 * j + 2))
        (WithLp.toLp 2 fun _ ↦ sSeq (2 * j + 1)) 0
      have hs_odd : 0 < sSeq (2 * j + 1) := by
        dsimp only [sSeq]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul j) h)]
        exact half_pos (hr_bounds _).1
      rw [show ρSeq (2 * j + 1) = 1 / 2 from rfl]
      change (20 : ℝ) ≤ (_ + 20 + (1 / 2 : ℝ) * sSeq (2 * j + 1)) / (1 / 2); linarith
  have hnotK1 : ∀ k : ℕ, ¬ tr.inK1 P k := fun k ↦ by
    rw [EBSASequence.inK1_iff]; push Not
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · set t := ρSeq (2 * j) * sSeq (2 * j) + P.lowerIneq 0 (ySeq (2 * j + 1)) 0
      have hρ_lo : (1 / 2 : ℝ) ≤ ρSeq (2 * j) := by cases j <;> norm_num [ρSeq, Nat.mul_succ]
      have hρ_hi : ρSeq (2 * j) ≤ 3 / 4 := by cases j <;> norm_num [ρSeq, Nat.mul_succ]
      have ht : 8 ≤ t := by have := hs_even_ge j; dsimp [t]; rw [hg_even j]; nlinarith
      have hsq : Real.sqrt (t ^ 2 + 4 * rSeq (2 * j) * ρSeq (2 * j)) < t + 1 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ t + 1)]
        exact Real.sqrt_lt_sqrt
          (by have := (hr_bounds (2 * j)).1; have := hρ_pos (2 * j); positivity)
          (by nlinarith [(hr_bounds (2 * j)).2, (hr_bounds (2 * j)).1])
      have hpsi : P.sbalPsi (rSeq (2 * j)) (ρSeq (2 * j)) 0 (ySeq (2 * j + 1)) (tr.s (2 * j)) 0 <
          -3 / 2 := by
        rw [BilevelProblem.sbalPsi_apply, BilevelProblem.sbalZ_apply]
        have ht_eq : ρSeq (2 * j) * (tr.s (2 * j)).ofLp 0 + P.lowerIneq 0 (ySeq (2 * j + 1)) 0 =
            t := rfl
        rw [ht_eq, hg_even j]; linarith
      have hcoord := PiLp.norm_apply_le
        (P.sbalPsi (rSeq (2 * j)) (ρSeq (2 * j)) 0 (ySeq (2 * j + 1)) (tr.s (2 * j))) 0
      rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at hcoord
      change (1 / 2 : ℝ) < ‖P.sbalPsi (rSeq (2 * j)) (ρSeq (2 * j)) 0 (ySeq (2 * j + 1))
        (tr.s (2 * j))‖; linarith
    · have hz := P.sbalZ_pos (hr_bounds (2 * j + 1)).1 (hρ_pos (2 * j + 1)) 0 (ySeq (2 * j + 2))
        (tr.s (2 * j + 1)) 0
      have hpsi : 20 < P.sbalPsi (rSeq (2 * j + 1)) (ρSeq (2 * j + 1)) 0 (ySeq (2 * j + 2))
          (tr.s (2 * j + 1)) 0 := by
        rw [BilevelProblem.sbalPsi_apply, show 2 * j + 1 + 1 = 2 * j + 2 by ring, hg_odd j]
        linarith
      have hcoord := PiLp.norm_apply_le
        (P.sbalPsi (rSeq (2 * j + 1)) (ρSeq (2 * j + 1)) 0 (ySeq (2 * j + 2)) (tr.s (2 * j + 1))) 0
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hcoord
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring]
      change (1 / 2 : ℝ) < ‖P.sbalPsi (rSeq (2 * j + 1)) (ρSeq (2 * j + 1)) 0
        (ySeq (2 * j + 2)) (tr.s (2 * j + 1))‖; linarith
  have hgrad_zero : ∀ k : ℕ, ∇ (fun y' ↦ P.lowerIneq 0 y' 0) (ySeq (k + 1)) = 0 := fun k ↦ by
    let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcos : Real.cos (pr (ySeq (k + 1))) = 0 := by
      change Real.cos ((-1 : ℝ) ^ (k + 1) * (Real.pi / 2)) = 0
      rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> rw [h] <;> simp [Real.cos_pi_div_two]
    have hsin := (Real.hasDerivAt_sin (pr (ySeq (k + 1)))).comp_hasFDerivAt
      (ySeq (k + 1)) pr.hasFDerivAt
    rw [hcos, zero_smul] at hsin
    have hfd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ (P.lowerIneq 0 y') 0)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (ySeq (k + 1)) := by
      have h1 := ((hsin.const_mul (11 : ℝ)).const_add (9 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      rwa [smul_zero] at h1
    exact
      (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [InnerProductSpace.toDual] using hfd)).gradient
  refine ⟨P, cfg, tr, 0, yBar, fun j ↦ 2 * j, (BilevelProblem.hasStandingSmoothness_def P).mpr
      ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, ?_⟩,
    (BilevelProblem.hasUpperRegularity_def P).mpr ⟨contDiff_const, contDiff_const, contDiff_const,
      fun c lam _ _ ↦ ⟨(1 / (2 * c)) * (max (0 : ℝ) (lam 0) ^ 2 - lam 0 ^ 2), by
        rintro _ ⟨xy, rfl⟩; dsimp only; rw [BilevelProblem.upperAugLagrangian_def]; simp [P]⟩⟩,
    by rw [EBSASettings.wellFormed_def]; norm_num [cfg], ?_,
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab (by omega), ?_, ?_, hnotK1,
    fun _ ↦ rfl, by norm_num [tr]⟩
  · let pr2 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
    let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    rw [show (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        P.lowerIneq xy.ofLp.1 xy.ofLp.2) = fun xy ↦ emb (9 + 11 * Real.sin (pr2 xy)) by
      ext xy i; fin_cases i; simp [emb, P, pr2]]
    exact emb.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp pr2.contDiff)))
  · rw [BilevelProblem.isEBSARun_def]
    refine ⟨by norm_num [tr, cfg, rSeq, ρSeq], fun k ↦ ?_, fun k i ↦ by fin_cases i; rfl,
      fun k _ ↦ ⟨fun i ↦ ?_, by cases k <;> norm_num [tr, ρSeq, cfg],
        by change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k; rw [pow_succ'],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun k hK ↦ False.elim (hnotK1 k hK)⟩
    · rw [BilevelProblem.sbalPhi_def, show ∇ (P.lowerObj (tr.x k)) (tr.y (k + 1)) = 0 by
        change ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) _ = 0; simp, Fin.sum_univ_one,
        show tr.x k = 0 from rfl, show tr.y (k + 1) = ySeq (k + 1) from rfl, hgrad_zero k,
        smul_zero, add_zero, norm_zero]
      change (0 : ℝ) ≤ 1 / 2; norm_num
    · fin_cases i; change sSeq (k + 1) = if P.lowerIneq 0 (ySeq (k + 1)) 0 < -1 then
        -rSeq k / P.lowerIneq 0 (ySeq (k + 1)) 0 else _
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hg_even j]; norm_num) h), hg_even j]
        dsimp only [sSeq]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul j) h)]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h
          (by rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, hg_odd j]; norm_num))]
        dsimp only [sSeq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩))]
  · rw [show (fun j : ℕ ↦ WithLp.toLp 2 (tr.x (2 * j), tr.y (2 * j + 1))) =
        fun _ ↦ WithLp.toLp 2 (0, yBar) by
      ext j : 1; apply WithLp.ofLp_injective 2; ext : 1
      · rfl
      · ext i; fin_cases i; change (-1 : ℝ) ^ (2 * j + 1) * (Real.pi / 2) = -(Real.pi / 2)
        rw [(show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_one_pow, neg_one_mul]]
    exact tendsto_const_nhds
  · rw [BilevelProblem.hasExtendedLowerLICQ_def]
    have hempty : IsEmpty {i : Fin 1 // 0 ≤ P.lowerIneq 0 yBar i} := ⟨fun ⟨i, hi⟩ ↦ by
      fin_cases i; change 0 ≤ 9 + 11 * Real.sin (-(Real.pi / 2)) at hi
      rw [Real.sin_neg, Real.sin_pi_div_two] at hi; linarith⟩
    exact linearIndependent_empty_type

/-! ### Armijo Backtracking Existence and Uniform Step-Size Lower Bound -/

namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma line_deriv_zero_eq_neg_norm_sq (P : BilevelProblem d l m p q)
    (hU : P.HasUpperRegularity) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (V : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) :
    let dDir := -(∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x +
      V.adjoint (∇ (P.upperAugLagrangian c lam mu x) y))
    inner ℝ (∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y)))
      (WithLp.toLp 2 (dDir, V dDir)) = -‖dDir‖ ^ 2 := by
  intro dDir
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin l))).symm
  let θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → ℝ :=
    fun z ↦ P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2
  have hθ := hasGradientAt_iff_hasFDerivAt.mp
    (P.differentiableAt_upperAugLagrangian hU hc lam mu (e (x, y))).hasGradientAt
  have hgx : ∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x = (∇ θ (e (x, y))).ofLp.1 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hθ.comp x (e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)))
      using 1 <;> [ext x'; ext dx]
    · rfl
    · change inner ℝ (∇ θ (e (x, y))).ofLp.1 dx = inner ℝ (∇ θ (e (x, y))) (e (dx, 0))
      rw [show e (dx, 0) = WithLp.toLp 2 (dx, (0 : EuclideanSpace ℝ (Fin l))) from rfl,
        WithLp.prod_inner_apply]; simp
  have hgy : ∇ (P.upperAugLagrangian c lam mu x) y = (∇ θ (e (x, y))).ofLp.2 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hθ.comp y (e.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))
      using 1 <;> [ext y'; ext dy]
    · rfl
    · change inner ℝ (∇ θ (e (x, y))).ofLp.2 dy = inner ℝ (∇ θ (e (x, y))) (e (0, dy))
      rw [show e (0, dy) = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), dy) from rfl,
        WithLp.prod_inner_apply]; simp
  change inner ℝ (∇ θ (e (x, y))) (WithLp.toLp 2 (dDir, V dDir)) = -‖dDir‖ ^ 2
  rw [WithLp.prod_inner_apply]
  change inner ℝ (∇ θ (e (x, y))).ofLp.1 dDir + inner ℝ (∇ θ (e (x, y))).ofLp.2 (V dDir) = _
  rw [← hgx, ← hgy, ← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left,
    show ∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x +
      V.adjoint (∇ (P.upperAugLagrangian c lam mu x) y) = -dDir by simp [dDir],
    inner_neg_left, real_inner_self_eq_norm_sq]

/-- Armijo backtracking existence and explicit uniform step-size lower bound for the upper-level
augmented Lagrangian along $(d_k, V_k d_k)$. -/
theorem exists_armijo_step (P : BilevelProblem d l m p q) (hU : P.HasUpperRegularity)
    {cfg : EBSASettings} (hcfg : cfg.WellFormed) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (V : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) :
    let dDir := -(∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x +
      V.adjoint (∇ (P.upperAugLagrangian c lam mu x) y))
    let φ : ℝ → ℝ := fun α ↦ P.upperAugLagrangian c lam mu (x + α • dDir) (y + α • V dDir)
    (∃ l : ℕ, φ (cfg.β ^ l) - φ 0 ≤ -cfg.β ^ l * cfg.δ₀ * ‖dDir‖ ^ 2) ∧
      ∀ (R L_θ : ℝ), 0 < L_θ → WithLp.toLp 2 (x, y) ∈ Metric.closedBall 0 R →
        WithLp.toLp 2 (x + dDir, y + V dDir) ∈ Metric.closedBall 0 R →
        (∀ z₁ ∈ Metric.closedBall 0 R, ∀ z₂ ∈ Metric.closedBall 0 R,
          ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
              P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) z₁ -
            ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
              P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) z₂‖ ≤ L_θ * ‖z₁ - z₂‖) →
        min 1 (cfg.β * (2 * (1 - cfg.δ₀)) / (L_θ * (1 + ‖V‖ ^ 2))) ≤
          cfg.β ^ Optimization.backtrackArmijoExp φ cfg.β cfg.δ₀ (-‖dDir‖ ^ 2) := by
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  intro dDir φ
  let E := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))
  let z₀ : E := WithLp.toLp 2 (x, y); let w : E := WithLp.toLp 2 (dDir, V dDir)
  let θ : E → ℝ := fun z ↦ P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2
  have hlin := P.line_deriv_zero_eq_neg_norm_sq hU hc lam mu x y V
  have hd0 : HasDerivAt φ (-‖dDir‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun α : ℝ ↦ z₀ + α • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
    have hcomp := (hasGradientAt_iff_hasFDerivAt.mp (P.differentiableAt_upperAugLagrangian hU hc lam
      mu (z₀ + (0 : ℝ) • w)).hasGradientAt).comp_hasDerivAt (0 : ℝ) hline
    simp only [zero_smul, add_zero] at hcomp
    rw [show (θ ∘ fun α : ℝ ↦ z₀ + α • w) = φ from rfl, InnerProductSpace.toDual_apply_apply]
      at hcomp
    rwa [hlin] at hcomp
  refine ⟨?_, fun R L_θ hL hz0 hz1 hLip ↦ ?_⟩
  · by_cases hdz : dDir = 0
    · exact ⟨0, by simp [φ, hdz]⟩
    · obtain ⟨l, hl⟩ := Optimization.exists_armijo_backtrack_of_hasDerivWithinAt
        hd0.hasDerivWithinAt (neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hdz)))
        hcfgD.2.2.2.2.1 hcfgD.2.1 hcfgD.2.2.1
      exact ⟨l, by linarith⟩
  · by_cases hdz : dDir = 0
    · rw [Optimization.backtrackArmijoExp_eq_zero (by simp [φ, hdz]), pow_zero]
      exact min_le_left _ _
    · let C : ℝ := (L_θ / 2) * (1 + ‖V‖ ^ 2) * ‖dDir‖ ^ 2
      have hw_sq : ‖w‖ ^ 2 ≤ (1 + ‖V‖ ^ 2) * ‖dDir‖ ^ 2 := by
        have h1 : ‖w‖ ^ 2 = ‖dDir‖ ^ 2 + ‖V dDir‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm V dDir) 2]
      have hz1' : z₀ + w = WithLp.toLp 2 (x + dDir, y + V dDir) :=
        WithLp.ofLp_injective 2 (by ext <;> rfl)
      have hquad : ∀ α ∈ Set.Ioc (0 : ℝ) 1, φ α ≤ φ 0 + α * (-‖dDir‖ ^ 2) + C * α ^ 2 :=
        fun α hα ↦ by
          have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment hα.1.le
            (fun t ht ↦ by
              rw [show z₀ + t • w = (1 - t) • z₀ + t • (z₀ + w) by
                rw [sub_smul, one_smul, smul_add]; abel]
              exact convex_closedBall (0 : E) R hz0 (hz1' ▸ hz1)
                (by linarith [ht.2, hα.2]) ht.1 (by ring))
            (fun z _ ↦ P.differentiableAt_upperAugLagrangian hU hc lam mu z) hLip
          have hCw : (L_θ / 2) * α ^ 2 * ‖w‖ ^ 2 ≤ C * α ^ 2 :=
            (mul_le_mul_of_nonneg_left hw_sq (by positivity)).trans_eq (by dsimp [C]; ring)
          have hφa : φ α = θ (z₀ + α • w) := rfl; have hφ0 : φ 0 = θ z₀ := by simp [φ, θ, z₀]
          rw [hφa, hφ0]; rw [hlin] at hdesc; linarith
      set αRaw := 2 * (1 - cfg.δ₀) / (L_θ * (1 + ‖V‖ ^ 2))
      have harm : ∀ α ∈ Set.Ioc 0 (min 1 αRaw), φ α ≤ φ 0 + cfg.δ₀ * α * (-‖dDir‖ ^ 2) :=
        fun α hα ↦ Optimization.armijo_of_quad_bound hα.1
          (hquad α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩) <| by
            have hmul := (le_div_iff₀ (mul_pos hL (by positivity))).mp
              (hα.2.trans (min_le_right _ _))
            dsimp [C]; nlinarith [sq_nonneg ‖dDir‖]
      by_cases h1 : 1 ≤ αRaw
      · rw [Optimization.backtrackArmijoExp_eq_zero
          (by simpa using harm 1 ⟨zero_lt_one, le_min le_rfl h1⟩), pow_zero]; exact min_le_left _ _
      · push Not at h1
        have hmin := (Optimization.min_one_mul_le_pow_backtrackArmijoExp hcfgD.2.1 hcfgD.2.2.1
          (lt_min zero_lt_one
            (div_pos (by linarith [hcfgD.2.2.2.2.1]) (mul_pos hL (by positivity))))
          harm).2
        rw [min_eq_right h1.le] at hmin; dsimp [αRaw] at hmin; rwa [← mul_div_assoc] at hmin

/-- In any EBSA run at $k \in K_1$, `tr.lStep k` equals `Optimization.backtrackArmijoExp` and
`tr.α k` satisfies the uniform lower bound from `exists_armijo_step`. -/
theorem IsEBSARun.min_le_α {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hU : P.HasUpperRegularity)
    (hcfg : cfg.WellFormed) {k : ℕ} (hK : tr.inK1 P k) {R L_θ : ℝ} (hL : 0 < L_θ)
    (hz0 : WithLp.toLp 2 (tr.x k, tr.y (k + 1)) ∈ Metric.closedBall 0 R)
    (hz1 : WithLp.toLp 2 (tr.x k + tr.dDir k, tr.y (k + 1) + tr.V k (tr.dDir k)) ∈
      Metric.closedBall 0 R)
    (hLip : ∀ z₁ ∈ Metric.closedBall 0 R, ∀ z₂ ∈ Metric.closedBall 0 R,
      ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k) z.ofLp.1 z.ofLp.2) z₁ -
        ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k) z.ofLp.1 z.ofLp.2) z₂‖ ≤
        L_θ * ‖z₁ - z₂‖) :
    min 1 (cfg.β * (2 * (1 - cfg.δ₀)) / (L_θ * (1 + ‖tr.V k‖ ^ 2))) ≤ tr.α k := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hk := hrunD.2.2.2.2 k hK; have hd_eq := hk.2.2.2.2.2.1
  have harm := P.exists_armijo_step hU hcfg (hrun.c_pos hcfg k) (tr.lamBar cfg k) (tr.muBar cfg k)
    (tr.x k) (tr.y (k + 1)) (tr.V k)
  let φ : ℝ → ℝ := fun α ↦ P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k)
    (tr.x k + α • tr.dDir k) (tr.y (k + 1) + α • tr.V k (tr.dDir k))
  have hex_φ : ∃ l : ℕ, φ (cfg.β ^ l) ≤ φ 0 + cfg.δ₀ * cfg.β ^ l * (-‖tr.dDir k‖ ^ 2) := by
    obtain ⟨l, hl⟩ := hd_eq ▸ harm.1; exact ⟨l, by dsimp [φ] at *; linarith⟩
  set b := Optimization.backtrackArmijoExp φ cfg.β cfg.δ₀ (-‖tr.dDir k‖ ^ 2)
  have hlStep_eq : tr.lStep k = b := by
    rcases lt_trichotomy (tr.lStep k) b with hlt | heq | hgt
    · have hfail := Optimization.backtrackArmijoExp_min hlt; have hacc := hk.2.2.2.2.2.2.2.2.2.1
      rw [hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.1] at hacc
      simp only [φ, zero_smul, add_zero] at hfail; linarith
    · exact heq
    · have hspec := Optimization.backtrackArmijoExp_spec hex_φ
      have hmin := hk.2.2.2.2.2.2.2.2.2.2.1 b hgt
      simp only [φ, zero_smul, add_zero] at hspec; linarith
  rw [hk.2.2.2.2.2.2.1, hlStep_eq]
  have hbound := harm.2 R L_θ hL hz0 (hd_eq ▸ hz1) hLip; rwa [← hd_eq] at hbound
end BilevelProblem
end Papers.arxiv_2408_09661
