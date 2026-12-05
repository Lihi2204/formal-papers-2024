/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02893.Defs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2408_02893.BernsteinRegularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Shared Bernstein Cutoffs, Parabolic Barrier, and Differential Inequalities (`arXiv:2408.02893v1`)

This module provides shared Section 2 machinery used across `BernsteinSubcritical.lean` and
`Bernstein.lean`:

1. Uniform `R`- and `x₀`-independent Bernstein spatial cutoffs (`exists_bernstein_cutoff_uniform`).
2. Parabolic maximum-principle barrier comparison (`parabolic_bernstein_barrier_le`) for
   differential inequalities `∂ₜz - Δ z + ⟨H, ∇ z⟩ ≤ -c z^r + A₀` with `r > 1`.
3. Auxiliary function `bernsteinF`, transformation `bernsteinV`, critical coupling `bernsteinC`,
   gradient regularity `bernsteinV_grad_continuousOn_and_le`, and differential inequality
   `lz_diff_ineq_subcritical_critical` for `1 < q ≤ 2p / (p + 1)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section ToolsAndBarrier

theorem rpow_between_le_add {a r s t : ℝ} (ha : 0 < a) (hrs : r ≤ s) (hst : s ≤ t) :
    a ^ s ≤ a ^ r + a ^ t := by
  by_cases ha1 : a ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 hrs).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha.le t))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha1) hst).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le r))

/-- Optimal Young-inequality weight achieving `a * b ≤ W * a ^ r + C * b ^ (r / (r - 1))`. -/
def youngExactConst (r W : ℝ) : ℝ :=
  ((W * r) ^ (-(r⁻¹))) ^ (r / (r - 1)) / (r / (r - 1))

theorem youngExactConst_def (r W : ℝ) :
    youngExactConst r W = ((W * r) ^ (-(r⁻¹))) ^ (r / (r - 1)) / (r / (r - 1)) := by
  rw [youngExactConst]

private lemma youngExactConst_pos {r W : ℝ} (hr : 1 < r) (hW : 0 < W) :
    0 < youngExactConst r W := by
  dsimp [youngExactConst]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  exact div_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (mul_pos hW hr0) _) _)
    (div_pos hr0 hr1)

private lemma young_exact_weight {a b r W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 < r)
    (hW : 0 < W) :
    a * b ≤ W * a ^ r + youngExactConst r W * b ^ (r / (r - 1)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hconj : r.HolderConjugate (r / (r - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    field_simp [hr0.ne', hr1.ne']; ring
  let q : ℝ := r / (r - 1)
  let c : ℝ := (W * r) ^ (r⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos hW hr0) _
  have hmul : a * b = (c * a) * (c⁻¹ * b) := by field_simp [hc.ne']
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc.le ha)
    (mul_nonneg (inv_nonneg.mpr hc.le) hb) hconj
  rw [← hmul] at hy
  have h1 : (c * a) ^ r / r = W * a ^ r := by
    rw [Real.mul_rpow hc.le ha, ← Real.rpow_mul (mul_pos hW hr0).le, inv_mul_cancel₀ hr0.ne',
      Real.rpow_one]
    field_simp [hr0.ne']
  have h2 : (c⁻¹ * b) ^ q / q = youngExactConst r W * b ^ q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hb, ← Real.rpow_neg (mul_pos hW hr0).le]
    dsimp [youngExactConst, q]; ring
  dsimp only [q] at h2; rw [h1, h2] at hy; exact hy

theorem exists_young_rpow_weight {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∃ C > 0, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a * b ≤ ε * a ^ r + C * b ^ (r / (r - 1)) :=
  ⟨youngExactConst r ε, youngExactConst_pos hr hε, fun ha hb ↦ young_exact_weight ha hb hr hε⟩

private lemma parabolic_barrier_max_le {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {z : E → ℝ → ℝ} {ψ : ℝ → ℝ}
    {t₀ t₁ δ A : ℝ} (_hδ : 0 < δ) (hδt : δ < t₁ - t₀)
    (hz_cont : ContinuousOn (fun p : E × ℝ ↦ z p.1 p.2) (K ×ˢ Set.Icc (t₀ + δ) t₁))
    (hψ_cont : ContinuousOn ψ (Set.Icc δ (t₁ - t₀)))
    (hinit : ∀ y ∈ K, z y (t₀ + δ) - ψ δ ≤ A)
    (hlat : ∀ s ∈ Set.Icc δ (t₁ - t₀), ∀ y ∈ frontier K, z y (t₀ + s) - ψ s ≤ A)
    (hloc : ∀ s ∈ Set.Ioo δ (t₁ - t₀), ∀ y ∈ interior K, A < z y (t₀ + s) - ψ s →
      IsLocalMax (fun w ↦ z w (t₀ + s)) y →
      DifferentiableAt ℝ (z y) (t₀ + s) ∧ DifferentiableAt ℝ ψ s ∧
        deriv (z y) (t₀ + s) ≤ deriv ψ s) :
    ∀ y ∈ K, z y t₁ - ψ (t₁ - t₀) ≤ A := by
  let τ : ℝ := (t₁ - t₀) - δ
  have hτ : 0 < τ := sub_pos.mpr hδt
  let u : ℝ → E → ℝ := fun s y ↦ z y (t₀ + δ + s) - ψ (δ + s)
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 τ ×ˢ K) := by
    have hmap1 : ContinuousOn (fun p : ℝ × E ↦ (p.2, t₀ + δ + p.1)) (Set.Icc 0 τ ×ˢ K) :=
      (continuous_snd.prodMk (continuous_const.add continuous_fst)).continuousOn
    have hsub1 : MapsTo (fun p : ℝ × E ↦ (p.2, t₀ + δ + p.1))
        (Set.Icc 0 τ ×ˢ K) (K ×ˢ Set.Icc (t₀ + δ) t₁) := fun p hp ↦
      ⟨hp.2, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
    have hmap2 : ContinuousOn (fun p : ℝ × E ↦ δ + p.1) (Set.Icc 0 τ ×ˢ K) :=
      (continuous_const.add continuous_fst).continuousOn
    have hsub2 : MapsTo (fun p : ℝ × E ↦ δ + p.1) (Set.Icc 0 τ ×ˢ K) (Set.Icc δ (t₁ - t₀)) :=
      fun p hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    exact (hz_cont.comp hmap1 hsub1).sub (hψ_cont.comp hmap2 hsub2)
  have hbound : ∀ y ∈ K, ∀ ⦃s⦄, s ∈ Set.Icc 0 τ → u s y ≤ A := fun y hy s hs ↦ by
    refine TauCeti.le_of_continuousOn_of_forall_mem_Ico_le hu_cont hy
      (by simpa [u] using hinit y hy) (fun σ hσ ↦ ?_) hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := ε / (σ + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith [hσ.1])
    suffices h : u σ y - ε' * σ ≤ A by
      have hε_le : ε' * σ ≤ ε := by
        dsimp only [ε']
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hσ.1])]
        nlinarith [hε.le]
      linarith
    let w : ℝ × E → ℝ := fun p ↦ Function.uncurry u p - ε' * p.1
    have hsub' : Set.Icc 0 σ ×ˢ K ⊆ Set.Icc 0 τ ×ˢ K :=
      Set.prod_mono (Set.Icc_subset_Icc_right hσ.2.le) le_rfl
    have hw_cont : ContinuousOn w (Set.Icc 0 σ ×ˢ K) :=
      (hu_cont.mono hsub').sub (continuousOn_const.mul continuousOn_fst)
    obtain ⟨⟨s₀, y₀⟩, hmem, hmax⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨(σ, y), ⟨hσ.1, le_rfl⟩, hy⟩ hw_cont
    have hs₀ : s₀ ∈ Set.Icc 0 σ := hmem.1
    have hy₀ : y₀ ∈ K := hmem.2
    have hmax' : ∀ ⦃r⦄, r ∈ Set.Icc 0 σ → ∀ ⦃x⦄, x ∈ K → u r x - ε' * r ≤ u s₀ y₀ - ε' * s₀ :=
      fun r hr x hx ↦ isMaxOn_iff.mp hmax (r, x) ⟨hr, hx⟩
    refine (hmax' ⟨hσ.1, le_rfl⟩ hy).trans ?_
    rcases hs₀.1.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, sub_zero]; simpa [u] using hinit y₀ hy₀
    by_cases hfr : y₀ ∈ frontier K
    · have hlt := hlat (δ + s₀) ⟨by linarith [hs₀.1], by linarith [hs₀.2, hσ.2]⟩ y₀ hfr
      have hs₀_nn : 0 ≤ ε' * s₀ := mul_nonneg hε'.le hs₀.1
      dsimp only [u]; rw [add_assoc]; linarith only [hlt, hs₀_nn]
    by_contra hlt
    have hs₀_Ioo : δ + s₀ ∈ Set.Ioo δ (t₁ - t₀) := ⟨by linarith, by linarith [hs₀.2, hσ.2]⟩
    have hint : y₀ ∈ interior K := by rw [← self_sdiff_frontier]; exact ⟨hy₀, hfr⟩
    have hloc_u : IsLocalMax (fun x ↦ z x (t₀ + (δ + s₀))) y₀ := by
      refine Filter.eventually_of_mem (isOpen_interior.mem_nhds hint) fun x hx ↦ ?_
      have hmx := hmax' hs₀ (interior_subset hx)
      dsimp only [u] at hmx
      rw [add_assoc] at hmx
      linarith only [hmx]
    have hA_lt : A < z y₀ (t₀ + (δ + s₀)) - ψ (δ + s₀) := by
      dsimp only [u] at hlt; rw [add_assoc] at hlt; linarith [mul_nonneg hε'.le hs₀.1]
    obtain ⟨hz_d, hψ_d, hderiv_le⟩ := hloc (δ + s₀) hs₀_Ioo y₀ hint hA_lt hloc_u
    have hz_d' : HasDerivAt (fun s ↦ z y₀ (t₀ + δ + s)) (deriv (z y₀) (t₀ + (δ + s₀))) s₀ := by
      have h1 := HasDerivAt.comp_of_eq (x := s₀) hz_d.hasDerivAt
        ((hasDerivAt_id s₀).const_add (t₀ + δ)) (add_assoc t₀ δ s₀).symm
      exact h1.congr_deriv (mul_one _)
    have hψ_d' : HasDerivAt (fun s ↦ ψ (δ + s)) (deriv ψ (δ + s₀)) s₀ := by
      have h1 := hψ_d.hasDerivAt.comp s₀ ((hasDerivAt_id s₀).const_add δ)
      exact h1.congr_deriv (mul_one _)
    have hg : HasDerivAt (fun s ↦ u s y₀ - ε' * s)
        (deriv (z y₀) (t₀ + (δ + s₀)) - deriv ψ (δ + s₀) - ε') s₀ := by
      dsimp only [u]
      exact (hz_d'.sub hψ_d').sub (((hasDerivAt_id s₀).const_mul ε').congr_deriv (mul_one _))
    have hleft : IsLocalMaxOn (fun s ↦ u s y₀ - ε' * s) (Set.Iic s₀) s₀ :=
      Filter.mem_of_superset (Icc_mem_nhdsLE hpos) fun r hr ↦ hmax' ⟨hr.1, hr.2.trans hs₀.2⟩ hy₀
    linarith [hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt]
  intro y hy
  have htop := hbound y hy (Set.right_mem_Icc.mpr hτ.le)
  have h1 : t₀ + δ + τ = t₁ := by dsimp [τ]; ring
  have h2 : δ + τ = t₁ - t₀ := by dsimp [τ]; ring
  simpa [u, h1, h2] using htop


/-- Uniform Bernstein spatial cutoff `\eqref{dfi-eta}` (`main.tex:409-416`) with constant `C > 0`
independent of `x₀` and `R > 0`. -/
theorem exists_bernstein_cutoff_uniform {N : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
      ∃ η : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 2 η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x, ‖x - x₀‖ ≤ R / 2 → η x = 1) ∧
        (∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → η x = 0) ∧
        (∀ x, ‖x - x₀‖ < 3 * R / 4 → 0 < η x) ∧
        (∀ x, ‖x - x₀‖ < 3 * R / 4 → ‖gradient η x‖ ≤ C * R⁻¹ * η x ^ α) ∧
        (∀ x, ‖x - x₀‖ < 3 * R / 4 →
          ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤
            C * R ^ (-2 : ℝ) * η x ^ α) := by
  obtain ⟨C, hC, η₀, hη₀_cd, hη₀_rng, hη₀_one, hη₀_zero, hη₀_pos, hη₀_g, hη₀_d2⟩ :=
    exists_bernstein_cutoff (0 : EuclideanSpace ℝ (Fin N)) one_pos hα0 hα1
  refine ⟨C, hC, fun x₀ {R} hR ↦ ?_⟩
  let T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ R⁻¹ • (x - x₀)
  let η : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η₀ (T x)
  have hT_cd : ContDiff ℝ 2 T := (contDiff_const (c := R⁻¹)).smul (contDiff_id.sub contDiff_const)
  have hη_cd : ContDiff ℝ 2 η := hη₀_cd.comp hT_cd
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  have hT_fd : ∀ x, HasFDerivAt T A x := fun x ↦
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).const_smul R⁻¹
  have hη_fd : ∀ x, fderiv ℝ η x = R⁻¹ • fderiv ℝ η₀ (T x) := fun x ↦ by
    have hd := ((hη₀_cd.differentiable (by decide) (T x)).hasFDerivAt.comp x (hT_fd x)).fderiv
    change fderiv ℝ η x = (fderiv ℝ η₀ (T x)).comp A at hd
    rw [hd]; ext v; simp [A]
  have hη_fd_fn : fderiv ℝ η = fun x ↦ R⁻¹ • fderiv ℝ η₀ (T x) := funext hη_fd
  have hη_fd2 : ∀ x, fderiv ℝ (fderiv ℝ η) x = R⁻¹ • ((fderiv ℝ (fderiv ℝ η₀) (T x)).comp A) :=
    fun x ↦ by
      have hd2 := ((hη₀_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
        (T x)).hasFDerivAt
      have hcomp := (hd2.comp x (hT_fd x)).const_smul R⁻¹
      rw [hη_fd_fn]; exact hcomp.fderiv
  have hT_norm : ∀ x, ‖T x‖ = R⁻¹ * ‖x - x₀‖ := fun x ↦ by
    dsimp only [T]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  refine ⟨η, hη_cd, fun x ↦ hη₀_rng (T x), fun x hx ↦ hη₀_one (T x) ?_,
    fun x hx ↦ hη₀_zero (T x) ?_, fun x hx ↦ hη₀_pos (T x) ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [sub_zero, hT_norm]; calc R⁻¹ * ‖x - x₀‖ ≤ R⁻¹ * (R / 2) := by gcongr
      _ = 1 / 2 := by field_simp [hR.ne']
  · rw [sub_zero, hT_norm]; calc 3 * 1 / 4 = R⁻¹ * (3 * R / 4) := by field_simp [hR.ne']
      _ ≤ R⁻¹ * ‖x - x₀‖ := by gcongr
  · rw [sub_zero, hT_norm]; calc R⁻¹ * ‖x - x₀‖ < R⁻¹ * (3 * R / 4) := by gcongr
      _ = 3 * 1 / 4 := by field_simp [hR.ne']
  · have hy : ‖T x - 0‖ < 3 * 1 / 4 := by
      rw [sub_zero, hT_norm]; calc R⁻¹ * ‖x - x₀‖ < R⁻¹ * (3 * R / 4) := by gcongr
        _ = 3 * 1 / 4 := by field_simp [hR.ne']
    have hgrad : ‖gradient η x‖ = R⁻¹ * ‖gradient η₀ (T x)‖ := by
      rw [gradient, hη_fd x, map_smul, ← gradient, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hg0 := hη₀_g (T x) hy
    rw [inv_one, mul_one] at hg0
    rw [hgrad]
    exact (mul_le_mul_of_nonneg_left hg0 (inv_nonneg.mpr hR.le)).trans_eq (by ring)
  · have hy : ‖T x - 0‖ < 3 * 1 / 4 := by
      rw [sub_zero, hT_norm]; calc R⁻¹ * ‖x - x₀‖ < R⁻¹ * (3 * R / 4) := by gcongr
        _ = 3 * 1 / 4 := by field_simp [hR.ne']
    have hA_norm : ‖A‖ ≤ R⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v ↦ ?_
      simp [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hR2 : R⁻¹ ^ 2 = R ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hR.le, Real.rpow_two, inv_pow]
    have hd2_le : ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ R ^ (-2 : ℝ) * ‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ := by
      rw [hη_fd2 x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      calc R⁻¹ * ‖(fderiv ℝ (fderiv ℝ η₀) (T x)).comp A‖
          ≤ R⁻¹ * (‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ * ‖A‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (inv_nonneg.mpr hR.le)
        _ ≤ R⁻¹ * (‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ * R⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hA_norm (norm_nonneg _)) (inv_nonneg.mpr hR.le)
        _ = R⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ := by ring
        _ = R ^ (-2 : ℝ) * ‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ := by rw [hR2]
    have hgrad_le : (η x)⁻¹ * ‖gradient η x‖ ^ 2 =
        R ^ (-2 : ℝ) * ((η₀ (T x))⁻¹ * ‖gradient η₀ (T x)‖ ^ 2) := by
      rw [gradient, hη_fd x, map_smul, ← gradient, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow, ← hR2]
      dsimp only [η]; ring
    have hd0 := hη₀_d2 (T x) hy
    rw [Real.one_rpow, mul_one] at hd0
    calc ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2
        ≤ R ^ (-2 : ℝ) * (‖fderiv ℝ (fderiv ℝ η₀) (T x)‖ +
            (η₀ (T x))⁻¹ * ‖gradient η₀ (T x)‖ ^ 2) := by
          rw [hgrad_le, mul_add]; exact add_le_add hd2_le le_rfl
      _ ≤ R ^ (-2 : ℝ) * (C * η₀ (T x) ^ α) :=
          mul_le_mul_of_nonneg_left hd0 (Real.rpow_nonneg hR.le _)
      _ = C * R ^ (-2 : ℝ) * η x ^ α := by dsimp only [η]; ring

/-- Parabolic Bernstein barrier estimate: if `z` vanishes outside `ball x₀ (3 R / 4)`, is
continuous on `closedBall x₀ (3 R / 4) × (0, T)`, and satisfies
`∂ₜz - Δ z + ⟨H, ∇ z⟩ ≤ -c_ψ z^r + A₀` (`r > 1`, `c_ψ > 0`, `A₀ ≥ 0`) on `{z > 0}`, then
`z x t ≤ (2 A₀ / c_ψ)^{1/r} + ((c_ψ / 2) (r - 1))^{-1/(r-1)} t^{-1/(r-1)}`. -/
theorem parabolic_bernstein_barrier_le {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {R T r c_ψ A₀ : ℝ}
    (hR : 0 < R) (_hT : 0 < T) (hr : 1 < r) (hcψ : 0 < c_ψ) (hA₀ : 0 ≤ A₀)
    {z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hz_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ z p.1 p.2)
      (Metric.closedBall x₀ (3 * R / 4) ×ˢ Set.Ioo 0 T))
    (hz_bdry : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → ∀ t ∈ Set.Ioo 0 T, z x t ≤ 0)
    (hz_diff : ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, 0 < z x t →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
      DifferentiableAt ℝ (z x) t ∧
      ∃ H : EuclideanSpace ℝ (Fin N),
        deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
          -(c_ψ * z x t ^ r) + A₀) :
    ∀ x ∈ Metric.closedBall x₀ (3 * R / 4), ∀ t ∈ Set.Ioo 0 T,
      z x t ≤ (2 * A₀ / c_ψ) ^ (r⁻¹) +
        ((c_ψ / 2) * (r - 1)) ^ (-(r - 1)⁻¹) * t ^ (-(r - 1)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ (3 * R / 4)
  have hK_cpt : IsCompact K := isCompact_closedBall x₀ (3 * R / 4)
  let A : ℝ := (2 * A₀ / c_ψ) ^ r⁻¹
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let c_bar : ℝ := ((c_ψ / 2) * (r - 1)) ^ (-(r - 1)⁻¹)
  have hc_bar : 0 < c_bar := Real.rpow_pos_of_pos (by positivity) _
  let ψ : ℝ → ℝ := fun s ↦ c_bar * s ^ (-(r - 1)⁻¹)
  have hψ_cont : ∀ {a b : ℝ}, 0 < a → ContinuousOn ψ (Set.Icc a b) := fun {a b} ha ↦
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne')
  have hψ_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt ψ (-(c_ψ / 2) * ψ s ^ r) s := fun {s} hs ↦ by
    have hd := (Real.hasDerivAt_rpow_const (x := s) (p := -(r - 1)⁻¹) (Or.inl hs.ne')).const_mul
      c_bar
    refine hd.congr_deriv ?_
    have hexp : -(r - 1)⁻¹ - 1 = -(r / (r - 1)) := by field_simp [hr1.ne']; ring
    have hsr : (s ^ (-(r - 1)⁻¹)) ^ r = s ^ (-(r / (r - 1))) := by
      rw [← Real.rpow_mul hs.le]; congr 1; field_simp [hr1.ne']
    have hc_pow : c_bar ^ (r - 1) = ((c_ψ / 2) * (r - 1))⁻¹ := by
      dsimp only [c_bar]
      rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hr1.ne', Real.rpow_neg_one]
    have hcr : c_bar ^ r = c_bar ^ (r - 1) * c_bar := by
      conv_lhs => rw [show r = (r - 1) + 1 by ring]
      rw [Real.rpow_add_one hc_bar.ne']
    dsimp only [ψ]
    rw [Real.mul_rpow hc_bar.le (Real.rpow_nonneg hs.le _), hsr, hexp, hcr, hc_pow]
    field_simp [hcψ.ne', hr1.ne']
  intro x hx t₁ ht₁
  have h_step : ∀ n : ℕ, z x t₁ ≤ A + ψ (t₁ - t₁ / ((n : ℝ) + 2)) := by
    intro n
    let t₀ : ℝ := t₁ / ((n : ℝ) + 2)
    have ht₀_pos : 0 < t₀ := div_pos ht₁.1 (by positivity)
    have ht₀_lt : t₀ < t₁ := div_lt_self ht₁.1 (by linarith)
    have ht_sub : K ×ˢ Set.Icc t₀ t₁ ⊆ K ×ˢ Set.Ioo 0 T :=
      Set.prod_mono Subset.rfl fun s hs ↦ ⟨ht₀_pos.trans_le hs.1, hs.2.trans_lt ht₁.2⟩
    have hne : (K ×ˢ Set.Icc t₀ t₁).Nonempty :=
      ⟨(x₀, t₀), Metric.mem_closedBall_self (by positivity), Set.left_mem_Icc.mpr ht₀_lt.le⟩
    obtain ⟨⟨y_m, s_m⟩, _, hm_max⟩ :=
      (hK_cpt.prod isCompact_Icc).exists_isMaxOn hne (hz_cont.mono ht_sub)
    let M₀ : ℝ := max (z y_m s_m) 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hz_le_M₀ : ∀ y ∈ K, ∀ s ∈ Set.Icc t₀ t₁, z y s ≤ M₀ := fun y hy s hs ↦
      (isMaxOn_iff.mp hm_max (y, s) ⟨hy, hs⟩).trans (le_max_left _ _)
    let δ : ℝ := min ((t₁ - t₀) / 2) ((M₀ / c_bar) ^ (-(r - 1)))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos (sub_pos.mpr ht₀_lt)) (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_lt : δ < t₁ - t₀ := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr ht₀_lt))
    have hz_c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ z p.1 p.2)
        (K ×ˢ Set.Icc (t₀ + δ) t₁) :=
      hz_cont.mono (Set.prod_mono Subset.rfl fun s hs ↦
        ⟨by linarith [hs.1], hs.2.trans_lt ht₁.2⟩)
    have hinit : ∀ y ∈ K, z y (t₀ + δ) - ψ δ ≤ A := fun y hy ↦ by
      have hz_bd := hz_le_M₀ y hy (t₀ + δ) ⟨by linarith, by linarith⟩
      have hδ_r : M₀ ≤ ψ δ := by
        have h1 : ((M₀ / c_bar) ^ (-(r - 1))) ^ (-(r - 1)⁻¹) ≤ δ ^ (-(r - 1)⁻¹) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos (min_le_right _ _)
            (by linarith [show 0 < (r - 1)⁻¹ by positivity])
        have h2 : ((M₀ / c_bar) ^ (-(r - 1))) ^ (-(r - 1)⁻¹) = M₀ / c_bar := by
          rw [← Real.rpow_mul (by positivity), neg_mul_neg, mul_inv_cancel₀ hr1.ne', Real.rpow_one]
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 hc_bar.le
        rw [mul_div_cancel₀ M₀ hc_bar.ne'] at h3
        exact h3
      linarith
    have hlat : ∀ s ∈ Set.Icc δ (t₁ - t₀), ∀ y ∈ frontier K, z y (t₀ + s) - ψ s ≤ A :=
      fun s hs y hy ↦ by
        have hy_sph : y ∈ Metric.sphere x₀ (3 * R / 4) := frontier_closedBall_subset_sphere hy
        rw [Metric.mem_sphere, dist_eq_norm] at hy_sph
        have hz0 := hz_bdry y hy_sph.symm.le (t₀ + s)
          ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩
        have hψ0 : 0 < ψ s := mul_pos hc_bar (Real.rpow_pos_of_pos (by linarith [hs.1]) _)
        linarith
    have hloc : ∀ s ∈ Set.Ioo δ (t₁ - t₀), ∀ y ∈ interior K, A < z y (t₀ + s) - ψ s →
        IsLocalMax (fun w ↦ z w (t₀ + s)) y →
        DifferentiableAt ℝ (z y) (t₀ + s) ∧ DifferentiableAt ℝ ψ s ∧
          deriv (z y) (t₀ + s) ≤ deriv ψ s := fun s hs y hy hA hmax ↦ by
      have hyK : y ∈ K := interior_subset hy
      have hy_ball : y ∈ Metric.ball x₀ R := Metric.closedBall_subset_ball (by linarith) hyK
      have hts_Ioo : t₀ + s ∈ Set.Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩
      have hψ_pos : 0 < ψ s := mul_pos hc_bar (Real.rpow_pos_of_pos (lt_trans hδ_pos hs.1) _)
      have hz_pos : 0 < z y (t₀ + s) := by linarith
      obtain ⟨hz_cd2, hz_dt, H, hineq⟩ := hz_diff y hy_ball (t₀ + s) hts_Ioo hz_pos
      have hlap : Δ (fun w ↦ z w (t₀ + s)) y ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact TauCeti.not_isLocalMax_of_laplacian_add_fderiv_pos hz_cd2 (v := 0)
          (by simpa using hlt) hmax
      have hgrad0 : gradient (fun w ↦ z w (t₀ + s)) y = 0 := by
        rw [gradient, hmax.fderiv_eq_zero, map_zero]
      have hinner0 : ⟪H, gradient (fun w ↦ z w (t₀ + s)) y⟫_ℝ = 0 := by
        rw [hgrad0, inner_zero_right]
      have hA₀_eq : (c_ψ / 2) * A ^ r = A₀ := by
        dsimp only [A]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr0.ne', Real.rpow_one]
        field_simp [hcψ.ne']
      have hA_le : A ≤ z y (t₀ + s) := by linarith
      have hψ_le : ψ s ≤ z y (t₀ + s) := by linarith
      have hAr : A₀ ≤ (c_ψ / 2) * z y (t₀ + s) ^ r := by rw [← hA₀_eq]; gcongr
      have hψr : (c_ψ / 2) * ψ s ^ r ≤ (c_ψ / 2) * z y (t₀ + s) ^ r := by gcongr
      have hd_ψ := hψ_deriv (lt_trans hδ_pos hs.1)
      refine ⟨hz_dt, hd_ψ.differentiableAt, ?_⟩
      rw [hd_ψ.deriv]
      linarith
    have hbar := parabolic_barrier_max_le hK_cpt hδ_pos hδ_lt hz_c (hψ_cont hδ_pos)
      hinit hlat hloc x hx
    linarith
  have ht_tend : Tendsto (fun n : ℕ ↦ t₁ - t₁ / ((n : ℝ) + 2)) atTop (𝓝 t₁) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  have hψ_at : ContinuousAt ψ t₁ :=
    (hψ_cont (half_pos ht₁.1) (b := t₁ + 1)).continuousAt
      (Icc_mem_nhds (by linarith [ht₁.1]) (by linarith))
  change z x t₁ ≤ A + ψ t₁
  have htend : Tendsto (fun n : ℕ ↦ A + ψ (t₁ - t₁ / ((n : ℝ) + 2))) atTop (𝓝 (A + ψ t₁)) :=
    tendsto_const_nhds.add (hψ_at.tendsto.comp ht_tend)
  exact ge_of_tendsto htend (.of_forall h_step)


end ToolsAndBarrier

section BernsteinCore

/-- Bernstein comparison function `f(s) = m (s + 1)^γ - 2m` used in Theorem `them:q<`/`them:q=`. -/
def bernsteinF (m γ s : ℝ) : ℝ := m * (s + 1) ^ γ - 2 * m

theorem bernsteinF_def (m γ s : ℝ) : bernsteinF m γ s = m * (s + 1) ^ γ - 2 * m := by
  rw [bernsteinF]

/-- Transformed Bernstein test function `v = (2 - u / m)^{1/γ} - 1`. -/
def bernsteinV {N : ℕ} (m γ : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (2 - u x t / m) ^ γ⁻¹ - 1

theorem bernsteinV_def {N : ℕ} (m γ : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    bernsteinV m γ u x t = (2 - u x t / m) ^ γ⁻¹ - 1 := by
  rw [bernsteinV]

/-- Explicit constant `C(N, p, q)` in the Bernstein differential inequality for `v`. -/
def bernsteinC (N : ℕ) (p q : ℝ) : ℝ :=
  ((q - 1) / q) * (6 * p) ^ (q / (q - 1)) * (2 * (N : ℝ) / (q * (q - 1))) ^ (1 / (q - 1))

theorem bernsteinC_def (N : ℕ) (p q : ℝ) :
    bernsteinC N p q =
      ((q - 1) / q) * (6 * p) ^ (q / (q - 1)) * (2 * (N : ℝ) / (q * (q - 1))) ^ (1 / (q - 1)) := by
  rw [bernsteinC]

theorem bernsteinC_pos {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < bernsteinC N p q := by
  dsimp [bernsteinC]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

theorem bernsteinC_critical_eq_M0 {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) :
    let q : ℝ := 2 * p / (p + 1)
    (2 * (N : ℝ) * bernsteinC N p q / (q - 1)) ^ ((q - 1) / 2) = criticalCouplingM0 N p := by
  intro q
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : 0 < q - 1 := by dsimp [q]; rw [sub_pos, one_lt_div hp1p]; linarith
  have hq1_eq : q - 1 = (p - 1) / (p + 1) := by dsimp [q]; field_simp [hp1p.ne']; ring
  have h1q : 1 + 1 / (q - 1) = q / (q - 1) := by field_simp [hq1.ne']; ring
  have h1 : 2 * (N : ℝ) * bernsteinC N p q / (q - 1) =
      (12 * (N : ℝ) * p / q) ^ (q / (q - 1)) * (q - 1) ^ (-(1 / (q - 1))) := by
    have heq : 2 * (N : ℝ) * bernsteinC N p q / (q - 1) =
        (6 * p) ^ (q / (q - 1)) * ((2 * (N : ℝ) / q) ^ (1 : ℝ) *
          (2 * (N : ℝ) / q) ^ (1 / (q - 1))) * (q - 1) ^ (-(1 / (q - 1))) := by
      dsimp [bernsteinC]
      have hrp_ne : (q - 1) ^ (1 / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hq1 _).ne'
      rw [Real.rpow_one, (div_div (2 * (N : ℝ)) q (q - 1)).symm,
        Real.div_rpow (by positivity) hq1.le, Real.rpow_neg hq1.le]
      field_simp [hq.ne', hq1.ne', hrp_ne]
    rw [heq, ← Real.rpow_add (by positivity), h1q,
      ← Real.mul_rpow (by positivity) (by positivity),
      show 6 * p * (2 * (N : ℝ) / q) = 12 * (N : ℝ) * p / q by ring]
  rw [h1, Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hq1.le _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hq1.le,
    show q / (q - 1) * ((q - 1) / 2) = q / 2 by field_simp [hq1.ne'],
    show -(1 / (q - 1)) * ((q - 1) / 2) = -(1 / 2 : ℝ) by field_simp [hq1.ne'],
    Real.rpow_neg hq1.le, ← Real.inv_rpow hq1.le,
    show 12 * (N : ℝ) * p / q = 6 * (N : ℝ) * (p + 1) by
      dsimp [q]; field_simp [hp0.ne', hp1p.ne']; ring,
    show q / 2 = p / (p + 1) by dsimp [q]; ring,
    show (q - 1)⁻¹ = (p + 1) / (p - 1) by rw [hq1_eq, inv_div],
    criticalCouplingM0_def]

theorem bernsteinF_props {N : ℕ} (hN : 0 < N) {q m : ℝ} (hq : 1 < q) (hm : 0 < m) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let f : ℝ → ℝ := bernsteinF m γ
    1 < γ ∧
      ContDiffOn ℝ 3 f (Set.Ioi (-1 : ℝ)) ∧
      StrictMonoOn f (Set.Ioi (-1 : ℝ)) ∧
      (∀ s ∈ Set.Ioi (-1 : ℝ), deriv f s = m * γ * (s + 1) ^ (γ - 1)) ∧
      (∀ s ∈ Set.Ioi (-1 : ℝ), 0 < deriv f s) ∧
      (∀ s ∈ Set.Ioi (-1 : ℝ),
        deriv (deriv f) s = m * γ * (γ - 1) * (s + 1) ^ (γ - 2)) ∧
      (∀ s ∈ Set.Ioi (-1 : ℝ),
        deriv (fun t ↦ deriv (deriv f) t / deriv f t) s = -((γ - 1) * (s + 1) ^ (-2 : ℝ))) ∧
      (∀ s ∈ Set.Ioi (-1 : ℝ),
        deriv (fun t ↦ deriv (deriv f) t / deriv f t) s +
          (3 * (q - 1) / (N : ℝ)) * (deriv (deriv f) s / deriv f s) ^ 2 = 0) := by
  intro γ f
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hcd : ContDiffOn ℝ 3 f (Set.Ioi (-1 : ℝ)) := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
    exact (((Real.contDiffAt_rpow_const_of_ne hs1).comp s
      (contDiffAt_id.add contDiffAt_const)).const_smul m).sub contDiffAt_const |>.contDiffWithinAt
  have hd1 : ∀ s ∈ Set.Ioi (-1 : ℝ), HasDerivAt f (m * γ * (s + 1) ^ (γ - 1)) s := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
    have h1 := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs1)).comp s
      ((hasDerivAt_id s).add_const 1)).const_mul m |>.sub_const (2 * m)
    exact h1.congr_deriv (by ring)
  have hderiv1 : ∀ s ∈ Set.Ioi (-1 : ℝ), deriv f s = m * γ * (s + 1) ^ (γ - 1) :=
    fun s hs ↦ (hd1 s hs).deriv
  have hd1_pos : ∀ s ∈ Set.Ioi (-1 : ℝ), 0 < deriv f s := fun s hs ↦ by
    rw [hderiv1 s hs]
    exact mul_pos (mul_pos hm hγ0) (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hs]) _)
  have hmono : StrictMonoOn f (Set.Ioi (-1 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _) hcd.continuousOn fun s hs ↦ by
      rw [interior_Ioi] at hs; exact hd1_pos s hs
  have hd2 : ∀ s ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt (deriv f) (m * γ * (γ - 1) * (s + 1) ^ (γ - 2)) s := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
    have hev : deriv f =ᶠ[𝓝 s] fun t ↦ m * γ * (t + 1) ^ (γ - 1) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ hderiv1 t ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hs1)).comp s
      ((hasDerivAt_id s).add_const 1)).const_mul (m * γ)
    exact (h1.congr_of_eventuallyEq hev).congr_deriv (by
      rw [show γ - 1 - 1 = γ - 2 by ring]; ring)
  have hderiv2 : ∀ s ∈ Set.Ioi (-1 : ℝ),
      deriv (deriv f) s = m * γ * (γ - 1) * (s + 1) ^ (γ - 2) := fun s hs ↦ (hd2 s hs).deriv
  have hratio : ∀ s ∈ Set.Ioi (-1 : ℝ),
      deriv (deriv f) s / deriv f s = (γ - 1) * (s + 1) ^ (-1 : ℝ) := fun s hs ↦ by
    have hs1 : 0 < s + 1 := by linarith [Set.mem_Ioi.mp hs]
    rw [hderiv2 s hs, hderiv1 s hs, Real.rpow_neg_one]
    have hpow : (s + 1) ^ (γ - 2) / (s + 1) ^ (γ - 1) = (s + 1)⁻¹ := by
      rw [← Real.rpow_sub hs1, show (γ - 2) - (γ - 1) = -1 by ring, Real.rpow_neg_one]
    calc m * γ * (γ - 1) * (s + 1) ^ (γ - 2) / (m * γ * (s + 1) ^ (γ - 1))
        = (γ - 1) * ((s + 1) ^ (γ - 2) / (s + 1) ^ (γ - 1)) := by
          field_simp [hm.ne', hγ0.ne']
      _ = (γ - 1) * (s + 1)⁻¹ := by rw [hpow]
  have hdr : ∀ s ∈ Set.Ioi (-1 : ℝ),
      deriv (fun t ↦ deriv (deriv f) t / deriv f t) s = -((γ - 1) * (s + 1) ^ (-2 : ℝ)) :=
    fun s hs ↦ by
      have hs1 : s + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
      have hev : (fun t ↦ deriv (deriv f) t / deriv f t) =ᶠ[𝓝 s]
          fun t ↦ (γ - 1) * (t + 1) ^ (-1 : ℝ) :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ hratio t ht
      have h1 := ((Real.hasDerivAt_rpow_const (p := -1) (Or.inl hs1)).comp s
        ((hasDerivAt_id s).add_const 1)).const_mul (γ - 1)
      refine (h1.congr_of_eventuallyEq hev).deriv.trans ?_
      rw [show (-1 : ℝ) - 1 = -2 by ring]; ring
  refine ⟨hγ1, hcd, hmono, hderiv1, hd1_pos, hderiv2, hdr, fun s hs ↦ ?_⟩
  rw [hdr s hs, hratio s hs]
  have h1 : ((s + 1) ^ (-1 : ℝ)) ^ 2 = (s + 1) ^ (-2 : ℝ) := by
    have hs1 : 0 ≤ s + 1 := by linarith [Set.mem_Ioi.mp hs]
    rw [← Real.rpow_natCast ((s + 1) ^ (-1 : ℝ)) 2, ← Real.rpow_mul hs1]; norm_num
  have hcan : (3 * (q - 1) / (N : ℝ)) * (γ - 1) = 1 := by
    dsimp [γ]; field_simp [hNp.ne', hq1.ne']; ring
  calc -((γ - 1) * (s + 1) ^ (-2 : ℝ)) +
        3 * (q - 1) / (N : ℝ) * ((γ - 1) * (s + 1) ^ (-1 : ℝ)) ^ 2
      = (γ - 1) * (s + 1) ^ (-2 : ℝ) * (-1 + 3 * (q - 1) / (N : ℝ) * (γ - 1)) := by
          rw [mul_pow, h1]; ring
    _ = 0 := by rw [hcan]; ring

theorem bernsteinV_props {N : ℕ} (hN : 0 < N) {q m : ℝ} (hq : 1 < q) (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hu_bd : ∀ y ∈ Ω, ∀ s ∈ I, 0 ≤ u y s ∧ u y s ≤ m) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let f : ℝ → ℝ := bernsteinF m γ
    let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := bernsteinV m γ u
    (∀ y ∈ Ω, ∀ s ∈ I, v y s ∈ Set.Ioi (-1 : ℝ)) ∧
    (∀ y ∈ Ω, ∀ s ∈ I, -u y s = f (v y s)) ∧
    (∀ y ∈ Ω, ∀ s ∈ I, 1 ≤ v y s + 1 ∧ v y s + 1 ≤ 2) ∧
    (∀ y ∈ Ω, ∀ s ∈ I, m * γ ≤ deriv f (v y s) ∧ deriv f (v y s) ≤ 2 * γ * m) ∧
    (∀ y ∈ Ω, ∀ s ∈ I,
      0 < deriv (deriv f) (v y s) / deriv f (v y s) ∧
        deriv (deriv f) (v y s) / deriv f (v y s) ≤ γ - 1) ∧
    (∀ y ∈ Ω, ∀ s ∈ I,
      (deriv (deriv f) (v y s) / deriv f (v y s) ^ 2) * (-f (v y s)) ≤ 1) ∧
    (∀ y ∈ Ω, ∀ s ∈ I, q < 2 →
      (1 / 4 : ℝ) * (γ - 1) * m ^ (q - 1) ≤
        deriv f (v y s) ^ (q - 2) * deriv (deriv f) (v y s)) := by
  intro γ f v
  obtain ⟨hγ1, -, -, hd1, -, hd2, -, -⟩ := bernsteinF_props hN hq hm
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hv_rng : ∀ y ∈ Ω, ∀ s ∈ I, 1 ≤ v y s + 1 ∧ v y s + 1 ≤ 2 := fun y hy s hs ↦ by
    have hb := hu_bd y hy s hs
    have h1 : 1 ≤ 2 - u y s / m := by linarith [(div_le_one hm).mpr hb.2]
    have h2 : 2 - u y s / m ≤ 2 := by linarith [div_nonneg hb.1 hm.le]
    have hp1 : 1 ≤ (2 - u y s / m) ^ γ⁻¹ := Real.one_le_rpow h1 (by positivity)
    have hp2 : (2 - u y s / m) ^ γ⁻¹ ≤ 2 := by
      have h2le : (2 - u y s / m) ^ γ⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h2 (by positivity) |>.trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (inv_le_one_of_one_le₀ hγ1.le))
      simpa using h2le
    dsimp only [v, bernsteinV]
    exact ⟨by linarith, by linarith⟩
  have hv_mem : ∀ y ∈ Ω, ∀ s ∈ I, v y s ∈ Set.Ioi (-1 : ℝ) := fun y hy s hs ↦ by
    rw [Set.mem_Ioi]; linarith [(hv_rng y hy s hs).1]
  have hv_eq : ∀ y ∈ Ω, ∀ s ∈ I, -u y s = f (v y s) := fun y hy s hs ↦ by
    have hb := hu_bd y hy s hs
    have hpos : 0 ≤ 2 - u y s / m := by linarith [(div_le_one hm).mpr hb.2]
    dsimp only [f, bernsteinF, v, bernsteinV]
    rw [sub_add_cancel, ← Real.rpow_mul hpos, inv_mul_cancel₀ hγ0.ne', Real.rpow_one]
    field_simp [hm.ne']; ring
  have hd1_bd : ∀ y ∈ Ω, ∀ s ∈ I, m * γ ≤ deriv f (v y s) ∧ deriv f (v y s) ≤ 2 * γ * m :=
    fun y hy s hs ↦ by
      have hr := hv_rng y hy s hs
      rw [hd1 (v y s) (hv_mem y hy s hs)]
      have hlo : 1 ≤ (v y s + 1) ^ (γ - 1) := Real.one_le_rpow hr.1 (by linarith)
      have hhi : (v y s + 1) ^ (γ - 1) ≤ 2 := by
        have hbase : v y s + 1 ≤ (2 : ℝ) ^ γ⁻¹ := by
          dsimp [v, bernsteinV]; rw [sub_add_cancel]
          exact Real.rpow_le_rpow (by linarith [(div_le_one hm).mpr (hu_bd y hy s hs).2])
            (by linarith [div_nonneg (hu_bd y hy s hs).1 hm.le]) (by positivity)
        calc (v y s + 1) ^ (γ - 1) ≤ ((2 : ℝ) ^ γ⁻¹) ^ (γ - 1) :=
              Real.rpow_le_rpow (by linarith [hr.1]) hbase (by linarith)
          _ = (2 : ℝ) ^ ((γ - 1) / γ) := by
              rw [← Real.rpow_mul zero_le_two, inv_mul_eq_div]
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                ((div_le_one hγ0).mpr (by linarith))
          _ = 2 := Real.rpow_one 2
      constructor <;> nlinarith [mul_pos hm hγ0]
  have hrat_bd : ∀ y ∈ Ω, ∀ s ∈ I,
      0 < deriv (deriv f) (v y s) / deriv f (v y s) ∧
        deriv (deriv f) (v y s) / deriv f (v y s) ≤ γ - 1 := fun y hy s hs ↦ by
    have hm1 := hv_mem y hy s hs
    have hr := hv_rng y hy s hs
    rw [hd2 _ hm1, hd1 _ hm1]
    have hpow : (v y s + 1) ^ (γ - 2) / (v y s + 1) ^ (γ - 1) = (v y s + 1)⁻¹ := by
      have hs1 : 0 < v y s + 1 := by linarith [hr.1]
      rw [← Real.rpow_sub hs1, show (γ - 2) - (γ - 1) = -1 by ring, Real.rpow_neg_one]
    have heq : m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2) / (m * γ * (v y s + 1) ^ (γ - 1)) =
        (γ - 1) / (v y s + 1) := by
      calc m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2) / (m * γ * (v y s + 1) ^ (γ - 1))
          = (γ - 1) * ((v y s + 1) ^ (γ - 2) / (v y s + 1) ^ (γ - 1)) := by
            field_simp [hm.ne', hγ0.ne']
        _ = (γ - 1) / (v y s + 1) := by rw [hpow, div_eq_mul_inv]
    rw [heq]
    exact ⟨div_pos (by linarith) (by linarith [hr.1]), div_le_self (by linarith) hr.1⟩
  have hff_bd : ∀ y ∈ Ω, ∀ s ∈ I,
      (deriv (deriv f) (v y s) / deriv f (v y s) ^ 2) * (-f (v y s)) ≤ 1 := fun y hy s hs ↦ by
    have hm1 := hv_mem y hy s hs
    have hr := hv_rng y hy s hs
    have hs1 : 0 < v y s + 1 := by linarith [hr.1]
    have hu_eq : -f (v y s) = u y s := (neg_eq_iff_eq_neg.mp (hv_eq y hy s hs)).symm
    have hpow_g : 1 ≤ (v y s + 1) ^ γ := Real.one_le_rpow hr.1 hγ0.le
    rw [hu_eq, hd2 _ hm1, hd1 _ hm1]
    have hpow_s : (v y s + 1) ^ (γ - 2) / ((v y s + 1) ^ (γ - 1)) ^ 2 =
        ((v y s + 1) ^ γ)⁻¹ := by
      rw [← Real.rpow_natCast ((v y s + 1) ^ (γ - 1)) 2, ← Real.rpow_mul hs1.le,
        ← Real.rpow_sub hs1, ← Real.rpow_neg hs1.le]
      congr 1; push_cast; ring
    have h1 : m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2) / (m * γ * (v y s + 1) ^ (γ - 1)) ^ 2 *
        u y s = ((γ - 1) / γ) * (u y s / (m * (v y s + 1) ^ γ)) := by
      calc m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2) / (m * γ * (v y s + 1) ^ (γ - 1)) ^ 2 *
            u y s
          = ((γ - 1) / γ) * (u y s / m) *
              ((v y s + 1) ^ (γ - 2) / ((v y s + 1) ^ (γ - 1)) ^ 2) := by
            field_simp [hm.ne', hγ0.ne']
        _ = ((γ - 1) / γ) * (u y s / (m * (v y s + 1) ^ γ)) := by
            rw [hpow_s]; ring
    rw [h1]
    have hg1 : (γ - 1) / γ ≤ 1 := (div_le_one hγ0).mpr (by linarith)
    have hg2 : u y s / (m * (v y s + 1) ^ γ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (hu_bd y hy s hs).2.trans (le_mul_of_one_le_right hm.le hpow_g)
    have hnn2 : 0 ≤ u y s / (m * (v y s + 1) ^ γ) :=
      div_nonneg (hu_bd y hy s hs).1 (by positivity)
    exact (mul_le_mul hg1 hg2 hnn2 zero_le_one).trans_eq (one_mul 1)
  refine ⟨hv_mem, hv_eq, hv_rng, hd1_bd, hrat_bd, hff_bd, fun y hy s hs hq2 ↦ ?_⟩
  have hm1 := hv_mem y hy s hs
  have hr := hv_rng y hy s hs
  have hs1 : 0 < v y s + 1 := by linarith [hr.1]
  rw [hd1 _ hm1, hd2 _ hm1]
  have hsplit : (m * γ * (v y s + 1) ^ (γ - 1)) ^ (q - 2) *
        (m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2)) =
      m ^ (q - 1) * γ ^ (q - 1) * (γ - 1) *
        ((v y s + 1) ^ (γ * (q - 1)) * (v y s + 1) ^ (-q)) := by
    rw [Real.mul_rpow (mul_pos hm hγ0).le (Real.rpow_nonneg hs1.le _),
      Real.mul_rpow hm.le hγ0.le, ← Real.rpow_mul hs1.le]
    have hm_exp : m ^ (q - 2) * m = m ^ (q - 1) := by
      nth_rw 2 [← Real.rpow_one m]; rw [← Real.rpow_add hm]; congr 1; ring
    have hγ_exp : γ ^ (q - 2) * γ = γ ^ (q - 1) := by
      nth_rw 2 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ0]; congr 1; ring
    have hs_exp : (v y s + 1) ^ ((γ - 1) * (q - 2)) * (v y s + 1) ^ (γ - 2) =
        (v y s + 1) ^ (γ * (q - 1)) * (v y s + 1) ^ (-q) := by
      rw [← Real.rpow_add hs1, ← Real.rpow_add hs1]; congr 1; ring
    calc m ^ (q - 2) * γ ^ (q - 2) * (v y s + 1) ^ ((γ - 1) * (q - 2)) *
          (m * γ * (γ - 1) * (v y s + 1) ^ (γ - 2))
        = (m ^ (q - 2) * m) * (γ ^ (q - 2) * γ) * (γ - 1) *
            ((v y s + 1) ^ ((γ - 1) * (q - 2)) * (v y s + 1) ^ (γ - 2)) := by ring
      _ = _ := by rw [hm_exp, hγ_exp, hs_exp]
  rw [hsplit]
  have hγ_q1 : 1 ≤ γ ^ (q - 1) := Real.one_le_rpow hγ1.le (by linarith)
  have hvg_ge1 : 1 ≤ (v y s + 1) ^ (γ * (q - 1)) :=
    Real.one_le_rpow hr.1 (by positivity)
  have hvq_ge : (1 / 4 : ℝ) ≤ (v y s + 1) ^ (-q) := by
    have h2 : (v y s + 1) ^ (-q) ≥ (2 : ℝ) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hs1 hr.2 (by linarith)
    have h22 : (2 : ℝ) ^ (-q) ≥ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
    calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := hval.symm
      _ ≤ (2 : ℝ) ^ (-q) := h22
      _ ≤ (v y s + 1) ^ (-q) := h2
  have hm_nn : 0 ≤ m ^ (q - 1) := Real.rpow_nonneg hm.le _
  have h14 : (1 / 4 : ℝ) * (γ - 1) * m ^ (q - 1) =
      m ^ (q - 1) * 1 * (γ - 1) * (1 * (1 / 4 : ℝ)) := by ring
  rw [h14]
  gcongr


/-- Gradient chain rule, joint space-time continuity of `∇ v`, and pointwise estimate
`‖∇ u‖ ≤ 2 γ m ‖∇ v‖` on `B(x₀, R) × (0, T)`. -/
theorem bernsteinV_grad_continuousOn_and_le {N : ℕ} (hN : 0 < N) {q m : ℝ}
    (hq : 1 < q) (hm : 0 < m)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_c21 : IsClassicalC21On (Metric.ball x₀ R) (Set.Ioo 0 T) u)
    (hu_bd : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, 0 ≤ u y s ∧ u y s ≤ m) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := bernsteinV m γ u
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        gradient (fun y ↦ v y z.2) z.1) (Metric.ball x₀ R ×ˢ Set.Ioo 0 T) ∧
      (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T,
        ‖gradient (fun y ↦ u y t) x‖ ≤ 2 * γ * m * ‖gradient (fun y ↦ v y t) x‖) := by
  intro γ v
  let f : ℝ → ℝ := bernsteinF m γ
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  obtain ⟨-, -, hu_sp, -, hu_cont, hu_grad, -, -⟩ := isClassicalC21On_def.mp hu_c21
  obtain ⟨hv_mem, hv_eq, _, hd1_bd, -, -, -⟩ := bernsteinV_props hN hq hm hu_bd
  obtain ⟨-, hf_cd, -, -, hf_pos, -, -, -⟩ := bernsteinF_props hN hq hm
  have hgrad_v_eq : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T,
      gradient (fun a ↦ v a s) y =
        (-(γ⁻¹ * m⁻¹ * (2 - u y s / m) ^ (γ⁻¹ - 1))) • gradient (fun a ↦ u a s) y := by
    intro y hy s hs
    have hu_d : HasFDerivAt (fun a ↦ u a s) (fderiv ℝ (fun a ↦ u a s) y) y :=
      (((hu_sp s hs).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by decide)).hasFDerivAt
    have h2u : 0 < 2 - u y s / m := by linarith [(div_le_one hm).mpr (hu_bd y hy s hs).2]
    have hsub : HasFDerivAt (fun a ↦ 2 - u a s / m)
        ((-m⁻¹) • fderiv ℝ (fun a ↦ u a s) y) y := by
      simpa [div_eq_mul_inv, mul_comm, neg_smul] using ((hu_d.mul_const m⁻¹).const_sub (2 : ℝ))
    have hpow := ((Real.hasDerivAt_rpow_const (p := γ⁻¹) (Or.inl h2u.ne')).comp_hasFDerivAt y
      hsub).sub_const 1
    have hf_v : fderiv ℝ (fun a ↦ v a s) y =
        (-(γ⁻¹ * m⁻¹ * (2 - u y s / m) ^ (γ⁻¹ - 1))) • fderiv ℝ (fun a ↦ u a s) y := by
      refine hpow.fderiv.trans ?_; ext z; simp [smul_eq_mul]; ring
    rw [gradient, hf_v, map_smul, ← gradient]
  have hc_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      -(γ⁻¹ * m⁻¹ * (2 - u z.1 z.2 / m) ^ (γ⁻¹ - 1))) (Metric.ball x₀ R ×ˢ Set.Ioo 0 T) := by
    refine ContinuousOn.neg (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub (hu_cont.div_const m)) fun z hz ↦ ?_))
    exact Or.inl (by linarith [(div_le_one hm).mpr (hu_bd z.1 hz.1 z.2 hz.2).2] :
      2 - u z.1 z.2 / m ≠ 0)
  refine ⟨(hc_cont.smul hu_grad).congr fun z hz ↦ hgrad_v_eq z.1 hz.1 z.2 hz.2, ?_⟩
  intro x hx t ht
  have hu_d : HasFDerivAt (fun a ↦ u a t) (fderiv ℝ (fun a ↦ u a t) x) x :=
    (((hu_sp t ht).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
      (by decide)).hasFDerivAt
  have h2u : 0 < 2 - u x t / m := by linarith [(div_le_one hm).mpr (hu_bd x hx t ht).2]
  have hv_d : DifferentiableAt ℝ (fun a ↦ v a t) x := by
    have hsub : HasFDerivAt (fun a ↦ 2 - u a t / m) ((-m⁻¹) • fderiv ℝ (fun a ↦ u a t) x) x := by
      simpa [div_eq_mul_inv, mul_comm, neg_smul] using ((hu_d.mul_const m⁻¹).const_sub (2 : ℝ))
    exact (((Real.hasDerivAt_rpow_const (p := γ⁻¹) (Or.inl h2u.ne')).comp_hasFDerivAt x
      hsub).sub_const 1).differentiableAt
  have hf_at : HasDerivAt f (deriv f (v x t)) (v x t) :=
    ((hf_cd.contDiffAt (isOpen_Ioi.mem_nhds (hv_mem x hx t ht))).differentiableAt
      (by decide)).hasDerivAt
  have hcomp := (hf_at.neg.comp_hasFDerivAt x hv_d.hasFDerivAt).fderiv
  have hev : ((-f) ∘ fun a ↦ v a t) =ᶠ[𝓝 x] fun a ↦ u a t :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun a ha ↦ by
      simp only [Function.comp_apply, Pi.neg_apply]
      linarith [hv_eq a ha t ht]
  rw [hev.fderiv_eq] at hcomp
  have hgu : gradient (fun a ↦ u a t) x = -(deriv f (v x t)) • gradient (fun a ↦ v a t) x := by
    rw [gradient, hcomp, map_smul, ← gradient]
  have hfp := (hd1_bd x hx t ht).1
  have hf_pos' : 0 < deriv f (v x t) := lt_of_lt_of_le (mul_pos hm hγ0) hfp
  rw [hgu, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hf_pos']
  exact mul_le_mul_of_nonneg_right (hd1_bd x hx t ht).2 (norm_nonneg _)

/-- Uniform interior Bernstein gradient constant for subcritical and critical estimates. -/
def bernsteinBdConst (N : ℕ) (q M C_η : ℝ) : ℝ :=
  let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
  let ε₁ : ℝ := (γ - 1) / 24 * (q - 1)
  let C1_base : ℝ := youngExactConst ((q + 2) / 2) ε₁ * ((N + 4) * C_η) ^ ((q + 2) / q) *
    M ^ (-(2 / q))
  let C2_base : ℝ := youngExactConst ((q + 2) / (q + 1)) ε₁ *
    (q * (2 * γ) ^ (q - 1) * C_η) ^ (q + 2)
  let C3_base : ℝ := youngExactConst ((q + 2) / 3) ε₁ *
    (2 * (γ - 1) * C_η) ^ ((q + 2) / (q - 1)) * M ^ (-(3 / (q - 1)))
  max (max C1_base C2_base) C3_base

theorem bernsteinBdConst_def (N : ℕ) (q M C_η : ℝ) :
    bernsteinBdConst N q M C_η =
      let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
      let ε₁ : ℝ := (γ - 1) / 24 * (q - 1)
      let C1_base : ℝ := youngExactConst ((q + 2) / 2) ε₁ * ((N + 4) * C_η) ^ ((q + 2) / q) *
        M ^ (-(2 / q))
      let C2_base : ℝ := youngExactConst ((q + 2) / (q + 1)) ε₁ *
        (q * (2 * γ) ^ (q - 1) * C_η) ^ (q + 2)
      let C3_base : ℝ := youngExactConst ((q + 2) / 3) ε₁ *
        (2 * (γ - 1) * C_η) ^ ((q + 2) / (q - 1)) * M ^ (-(3 / (q - 1)))
      max (max C1_base C2_base) C3_base := by
  rw [bernsteinBdConst]

theorem bernsteinBdConst_pos {N : ℕ} (hN : 0 < N) {q M C_η : ℝ}
    (hq : 1 < q) (hM : 0 < M) (hC_η : 0 < C_η) : 0 < bernsteinBdConst N q M C_η := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
  let ε₁ : ℝ := (γ - 1) / 24 * (q - 1)
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hε₁ : 0 < ε₁ := by positivity
  have hcy1 : 0 < youngExactConst ((q + 2) / 2) ε₁ :=
    youngExactConst_pos (by linarith) hε₁
  have hc1 : 0 < youngExactConst ((q + 2) / 2) ε₁ * ((N + 4) * C_η) ^ ((q + 2) / q) *
      M ^ (-(2 / q)) := by
    positivity
  dsimp only [bernsteinBdConst]
  exact lt_of_lt_of_le hc1 ((le_max_left _ _).trans (le_max_left _ _))

private lemma sq_add_sub_ge {dt A B : ℝ} (hdt : 0 ≤ dt) (hA : 0 ≤ A) :
    A ^ 2 - 2 * A * B ≤ (dt + A - B) ^ 2 := by
  nlinarith only [sq_nonneg (dt - B), mul_nonneg hdt hA]

private lemma max3_lin_comb_le {c1 c2 c3 p1 p2 p3 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) :
    c1 * p1 + c2 * p2 + c3 * p3 ≤ max (max c1 c2) c3 * (p1 + p2 + p3) := by
  have hc1 : c1 ≤ max (max c1 c2) c3 := (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : c2 ≤ max (max c1 c2) c3 := (le_max_right _ _).trans (le_max_left _ _)
  have hc3 : c3 ≤ max (max c1 c2) c3 := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_right hc1 hp1
  have h2 := mul_le_mul_of_nonneg_right hc2 hp2
  have h3 := mul_le_mul_of_nonneg_right hc3 hp3
  linarith only [h1, h2, h3]

private lemma lz_diff_ineq_alg_step {N : ℕ} (hN : 0 < N)
    {p q M m C_η R ηx gη d2η hs_η ux w0 f0 f1 f2 f'df dvt Δv hs_v lhs : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hq2 : q < 2) (hM : 0 < M) (hm : 0 < m)
    (hC_η : 0 < C_η) (hR : 0 < R)
    (hηx : 0 < ηx) (hηx1 : ηx ≤ 1) (hgη0 : 0 ≤ gη) (hd2η0 : 0 ≤ d2η)
    (hhs_η : hs_η ≤ √(N : ℝ) * d2η)
    (hux_pos : 0 < ux) (hw_pos : 0 < w0)
    (hf0_eq : -f0 = ux) (hf1_pos : 0 < f1) (hf1_le : f1 ≤ 2 * (1 + (N : ℝ) / (3 * (q - 1))) * m)
    (hf2_pos : 0 < f2) (hrat1 : 0 < f2 / f1) (hrat2 : f2 / f1 ≤ (N : ℝ) / (3 * (q - 1)))
    (hff1 : (f2 / f1 ^ 2) * (-f0) ≤ 1)
    (hlow : (1 / 4 : ℝ) * ((N : ℝ) / (3 * (q - 1))) * m ^ (q - 1) ≤ f1 ^ (q - 2) * f2)
    (hode : f'df + (3 * (q - 1) / (N : ℝ)) * (f2 / f1) ^ 2 = 0)
    (hvt_nn : 0 ≤ dvt)
    (hpde_v : dvt - Δv = -((-f0) ^ p / f1) - M * f1 ^ (q - 1) * w0 ^ (q / 2) + (f2 / f1) * w0)
    (hcs : Δv ^ 2 ≤ (N : ℝ) * hs_v ^ 2)
    (hη_g : gη ≤ C_η * R⁻¹ * ηx ^ (3 / (q + 2)))
    (hη_d2 : d2η + ηx⁻¹ * gη ^ 2 ≤ C_η * R ^ (-2 : ℝ) * ηx ^ (3 / (q + 2)))
    (h_u_sign : bernsteinC N p q * M ^ (-(2 / (q - 1))) * ux ^ ((p - 1) * q / (q - 1)) -
      ((q - 1) / (2 * (N : ℝ))) * ux ^ (2 * p) ≤ 0)
    (hLz_ineq : lhs ≤ 2 * p * (-f0) ^ (p - 1) * w0 * ηx +
      2 * (f2 / f1 ^ 2) * (-f0) ^ p * w0 * ηx +
      2 * f'df * w0 ^ 2 * ηx -
      2 * (q - 1) * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) * ηx +
      √(N : ℝ) * hs_η * w0 +
      q * M * f1 ^ (q - 1) * gη * w0 ^ ((q + 1) / 2) +
      2 * |f2 / f1| * gη * w0 ^ ((3 : ℝ) / 2) +
      4 * gη ^ 2 * ηx⁻¹ * w0 -
      hs_v ^ 2 * ηx) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    lhs ≤ -((γ - 1) / 8 * (q - 1) * M * m ^ (q - 1) * (w0 * ηx) ^ ((q + 2) / 2)) +
      bernsteinBdConst N q M C_η *
        (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) +
          M * m ^ (q - 1) * R ^ (-(q + 2)) +
          m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) := by
  intro γ
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hγm1 : γ - 1 = (N : ℝ) / (3 * (q - 1)) := by dsimp [γ]; ring
  let ε₁ : ℝ := (γ - 1) / 24 * (q - 1)
  have hε₁ : 0 < ε₁ := by positivity
  let Cy1 : ℝ := youngExactConst ((q + 2) / 2) ε₁
  let Cy2 : ℝ := youngExactConst ((q + 2) / (q + 1)) ε₁
  let Cy3 : ℝ := youngExactConst ((q + 2) / 3) ε₁
  have hy1 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a * b ≤ ε₁ * a ^ ((q + 2) / 2) + Cy1 * b ^ (((q + 2) / 2) / ((q + 2) / 2 - 1)) :=
    fun ha hb ↦ young_exact_weight ha hb (by linarith only [hq0] : 1 < (q + 2) / 2) hε₁
  have hy2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a * b ≤ ε₁ * a ^ ((q + 2) / (q + 1)) +
        Cy2 * b ^ (((q + 2) / (q + 1)) / ((q + 2) / (q + 1) - 1)) :=
    fun ha hb ↦ young_exact_weight ha hb
      (show 1 < (q + 2) / (q + 1) by rw [one_lt_div (by linarith only [hq0])]; linarith only [hq0])
      hε₁
  have hy3 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a * b ≤ ε₁ * a ^ ((q + 2) / 3) + Cy3 * b ^ (((q + 2) / 3) / ((q + 2) / 3 - 1)) :=
    fun ha hb ↦ young_exact_weight ha hb
      (show 1 < (q + 2) / 3 by rw [one_lt_div (by norm_num)]; linarith only [hq]) hε₁
  let C1_base : ℝ := Cy1 * ((N + 4) * C_η) ^ ((q + 2) / q) * M ^ (-(2 / q))
  let C2_base : ℝ := Cy2 * (q * (2 * γ) ^ (q - 1) * C_η) ^ (q + 2)
  let C3_base : ℝ := Cy3 * (2 * (γ - 1) * C_η) ^ ((q + 2) / (q - 1)) * M ^ (-(3 / (q - 1)))
  have hhs_le : -(hs_v ^ 2) ≤ -((q - 1) / (2 * (N : ℝ))) * Δv ^ 2 := by
    have h1N : -(hs_v ^ 2) ≤ -(1 / (N : ℝ)) * Δv ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (1 / (N : ℝ)))
      have hdiv : (1 / (N : ℝ)) * ((N : ℝ) * hs_v ^ 2) = hs_v ^ 2 := by field_simp [hNp.ne']
      linarith only [this, hdiv]
    have hq_le : (q - 1) / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNp]; nlinarith only [hq2, hNp]
    have h2 := mul_le_mul_of_nonneg_right hq_le (sq_nonneg Δv)
    linarith only [h1N, h2]
  have hΔv_sq : (((-f0) ^ p / f1) ^ 2 + M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q +
        2 * M * (-f0) ^ p * f1 ^ (q - 2) * w0 ^ (q / 2) -
        2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0 -
        2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2)) ≤ Δv ^ 2 := by
    let A : ℝ := (-f0) ^ p / f1 + M * f1 ^ (q - 1) * w0 ^ (q / 2)
    let B : ℝ := (f2 / f1) * w0
    have hA_nn : 0 ≤ A := by dsimp only [A]; rw [hf0_eq]; positivity
    have hΔ_eq : Δv = dvt + A - B := by dsimp only [A, B]; linarith only [hpde_v]
    have hsq_ge : A ^ 2 - 2 * A * B ≤ Δv ^ 2 := by
      rw [hΔ_eq]; exact sq_add_sub_ge hvt_nn hA_nn
    have hexp_q : (f1 ^ (q - 1) * w0 ^ (q / 2)) ^ 2 = f1 ^ (2 * q - 2) * w0 ^ q := by
      rw [mul_pow, ← Real.rpow_natCast (f1 ^ (q - 1)) 2, ← Real.rpow_mul hf1_pos.le,
        ← Real.rpow_natCast (w0 ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le]
      congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
    have hexp_f1 : f1 ^ (q - 1) / f1 = f1 ^ (q - 2) := by
      nth_rw 2 [← Real.rpow_one f1]; rw [← Real.rpow_sub hf1_pos]; congr 1; ring
    have hexp_w : w0 ^ (q / 2) * w0 = w0 ^ ((q + 2) / 2) := by
      nth_rw 2 [← Real.rpow_one w0]; rw [← Real.rpow_add hw_pos]; congr 1; ring
    have hexp_fw : M * f1 ^ (q - 1) * w0 ^ (q / 2) * ((f2 / f1) * w0) =
        M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) := by
      calc M * f1 ^ (q - 1) * w0 ^ (q / 2) * ((f2 / f1) * w0)
          = M * (f1 ^ (q - 1) / f1) * f2 * (w0 ^ (q / 2) * w0) := by ring
        _ = _ := by rw [hexp_f1, hexp_w]
    have hid : A ^ 2 - 2 * A * B =
        (-f0) ^ (2 * p) / f1 ^ 2 + M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q +
          2 * M * (-f0) ^ p * f1 ^ (q - 2) * w0 ^ (q / 2) -
          2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0 -
          2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) := by
      dsimp only [A, B]
      have hf2p : ((-f0) ^ p) ^ 2 = (-f0) ^ (2 * p) := by
        rw [← Real.rpow_natCast ((-f0) ^ p) 2, ← Real.rpow_mul (by linarith only [hux_pos, hf0_eq])]
        congr 1; push_cast; ring
      linear_combination (M ^ 2) * hexp_q + (2 * M * (-f0) ^ p * w0 ^ (q / 2)) * hexp_f1 -
        2 * hexp_fw + (hf2p / f1 ^ 2)
    have hf2p_eq : ((-f0) ^ p / f1) ^ 2 = (-f0) ^ (2 * p) / f1 ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast ((-f0) ^ p) 2,
        ← Real.rpow_mul (by linarith only [hux_pos, hf0_eq])]
      congr 1; push_cast; ring
    linarith only [hsq_ge, hid, hf2p_eq]
  have hD2v_bound : -(hs_v ^ 2) * ηx ≤
      -((q - 1) / (2 * (N : ℝ))) * (((-f0) ^ p / f1) ^ 2) * ηx -
        ((q - 1) / (2 * (N : ℝ))) * (M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q) * ηx +
        ((q - 1) / (2 * (N : ℝ))) * (2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0) * ηx +
        ((q - 1) / (2 * (N : ℝ))) * (2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2)) * ηx := by
    have hpos_m : 0 ≤ 2 * M * (-f0) ^ p * f1 ^ (q - 2) * w0 ^ (q / 2) := by
      rw [hf0_eq]; positivity
    have hΔv_sq' : ((-f0) ^ p / f1) ^ 2 + M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q -
          2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0 -
          2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) ≤ Δv ^ 2 := by
      linarith only [hΔv_sq, hpos_m]
    have h1 := hhs_le.trans (mul_le_mul_of_nonpos_left hΔv_sq'
      (neg_nonpos.mpr (by positivity : 0 ≤ (q - 1) / (2 * (N : ℝ)))))
    have h2 := mul_le_mul_of_nonneg_right h1 hηx.le
    linarith only [h2]
  have hterm5 : 2 * p * (-f0) ^ (p - 1) * w0 * ηx +
      2 * (f2 / f1 ^ 2) * (-f0) ^ p * w0 * ηx +
      ((q - 1) / (2 * (N : ℝ))) * (2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0) * ηx ≤
      6 * p * (-f0) ^ (p - 1) * w0 * ηx := by
    have hf_pow : (f2 / f1 ^ 2) * (-f0) ^ p ≤ (-f0) ^ (p - 1) := by
      have hp_id : (-f0) ^ p = (-f0) * (-f0) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add (by linarith only [hux_pos, hf0_eq]), Real.rpow_one]
      rw [hp_id]
      calc (f2 / f1 ^ 2) * ((-f0) * (-f0) ^ (p - 1))
          = ((f2 / f1 ^ 2) * (-f0)) * (-f0) ^ (p - 1) := by ring
        _ ≤ 1 * (-f0) ^ (p - 1) := by
            gcongr; exact Real.rpow_nonneg (by linarith only [hux_pos, hf0_eq]) _
        _ = (-f0) ^ (p - 1) := one_mul _
    have hcoeff : 2 * (1 + (q - 1) / (2 * (N : ℝ))) ≤ 4 := by
      have hle : (q - 1) / (2 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith only [hq, hq2, hN1]
      linarith only [hle]
    have h_inner : 2 * p * (-f0) ^ (p - 1) * w0 + 2 * (f2 / f1 ^ 2) * (-f0) ^ p * w0 +
        ((q - 1) / (2 * (N : ℝ))) * (2 * (-f0) ^ p * (f2 / f1 ^ 2) * w0) ≤
        6 * p * (-f0) ^ (p - 1) * w0 := by
      have h1 : 2 * (1 + (q - 1) / (2 * (N : ℝ))) * ((f2 / f1 ^ 2) * (-f0) ^ p) ≤
          4 * (-f0) ^ (p - 1) :=
        mul_le_mul hcoeff hf_pow (by rw [hf0_eq]; positivity) zero_le_four
      have h4p : 4 * (-f0) ^ (p - 1) ≤ 4 * p * (-f0) ^ (p - 1) := by
        have hpow_nn : 0 ≤ (-f0) ^ (p - 1) := by rw [hf0_eq]; positivity
        nlinarith only [hp, hpow_nn]
      nlinarith only [h1, h4p, hw_pos.le]
    have h5m := mul_le_mul_of_nonneg_right h_inner hηx.le
    linarith only [h5m]
  have hterm6 : 6 * p * (-f0) ^ (p - 1) * w0 * ηx ≤
      ((q - 1) / (2 * (N : ℝ))) * (M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q) * ηx +
        bernsteinC N p q * M ^ (-(2 / (q - 1))) * (-f0) ^ ((p - 1) * q / (q - 1)) *
          f1 ^ (-2 : ℝ) * ηx := by
    let W : ℝ := (q - 1) * M ^ 2 / (2 * (N : ℝ))
    have hW : 0 < W := by positivity
    let A6 : ℝ := f1 ^ ((2 * q - 2) / q) * w0
    let B6 : ℝ := 6 * p * (-f0) ^ (p - 1) * f1 ^ (-((2 * q - 2) / q))
    have hAB : A6 * B6 = 6 * p * (-f0) ^ (p - 1) * w0 := by
      dsimp only [A6, B6]
      rw [show f1 ^ ((2 * q - 2) / q) * w0 *
            (6 * p * (-f0) ^ (p - 1) * f1 ^ (-((2 * q - 2) / q))) =
          6 * p * (-f0) ^ (p - 1) * w0 *
            (f1 ^ ((2 * q - 2) / q) * f1 ^ (-((2 * q - 2) / q))) by ring,
        ← Real.rpow_add hf1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hA6_pow : A6 ^ q = f1 ^ (2 * q - 2) * w0 ^ q := by
      dsimp only [A6]
      rw [Real.mul_rpow (Real.rpow_nonneg hf1_pos.le _) hw_pos.le, ← Real.rpow_mul hf1_pos.le]
      congr 1; field_simp [hq0.ne']
    have hB6_pow : B6 ^ (q / (q - 1)) =
        (6 * p) ^ (q / (q - 1)) * (-f0) ^ ((p - 1) * q / (q - 1)) * f1 ^ (-2 : ℝ) := by
      dsimp only [B6]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (by rw [hf0_eq]; positivity))
          (Real.rpow_nonneg hf1_pos.le _),
        Real.mul_rpow (by positivity) (by rw [hf0_eq]; positivity),
        ← Real.rpow_mul (by linarith only [hux_pos, hf0_eq]), ← Real.rpow_mul hf1_pos.le]
      congr 1
      · congr 1; ring
      · congr 1; field_simp [hq0.ne', hq1.ne']
    have hC6 : youngExactConst q W * (6 * p) ^ (q / (q - 1)) =
        bernsteinC N p q * M ^ (-(2 / (q - 1))) := by
      dsimp [youngExactConst, bernsteinC, W]
      have hWq : W * q = (q * (q - 1) / (2 * (N : ℝ))) * M ^ 2 := by
        dsimp [W]; field_simp [hNp.ne']
      rw [hWq, ← Real.rpow_mul (by positivity),
        show -(q⁻¹) * (q / (q - 1)) = -(1 / (q - 1)) by field_simp [hq0.ne', hq1.ne'],
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        show (q * (q - 1) / (2 * (N : ℝ)) * M ^ 2)⁻¹ =
          (2 * (N : ℝ) / (q * (q - 1))) * (M ^ 2)⁻¹ by field_simp,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg M)),
        Real.inv_rpow (sq_nonneg M), ← Real.rpow_neg (sq_nonneg M),
        ← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le,
        show ((2 : ℕ) : ℝ) * -(1 / (q - 1)) = -(2 / (q - 1)) by push_cast; ring,
        div_eq_mul_inv (a := _ * _), inv_div]
      ring
    have hy := young_exact_weight (by positivity : 0 ≤ A6)
      (by dsimp only [B6]; rw [hf0_eq]; positivity : 0 ≤ B6) hq hW
    have hterm6_aux : youngExactConst q W *
          ((6 * p) ^ (q / (q - 1)) * (-f0) ^ ((p - 1) * q / (q - 1)) * f1 ^ (-2 : ℝ)) =
        bernsteinC N p q * M ^ (-(2 / (q - 1))) * (-f0) ^ ((p - 1) * q / (q - 1)) *
          f1 ^ (-2 : ℝ) := by
      linear_combination ((-f0) ^ ((p - 1) * q / (q - 1)) * f1 ^ (-2 : ℝ)) * hC6
    rw [hAB, hA6_pow, hB6_pow, hterm6_aux] at hy
    have hm6 := mul_le_mul_of_nonneg_right hy hηx.le
    have hW_eq : W * (f1 ^ (2 * q - 2) * w0 ^ q) * ηx =
        ((q - 1) / (2 * (N : ℝ))) * (M ^ 2 * f1 ^ (2 * q - 2) * w0 ^ q) * ηx := by
      dsimp [W]; ring
    linarith only [hm6, hW_eq]
  have hterm_u_nonpos :
      bernsteinC N p q * M ^ (-(2 / (q - 1))) * (-f0) ^ ((p - 1) * q / (q - 1)) * f1 ^ (-2 : ℝ) *
          ηx -
        ((q - 1) / (2 * (N : ℝ))) * ((-f0) ^ p / f1) ^ 2 * ηx ≤ 0 := by
    have heq2 : ((-f0) ^ p / f1) ^ 2 = (-f0) ^ (2 * p) * f1 ^ (-2 : ℝ) := by
      rw [div_pow, div_eq_mul_inv, Real.rpow_neg hf1_pos.le, Real.rpow_two,
        ← Real.rpow_natCast ((-f0) ^ p) 2, ← Real.rpow_mul (by linarith only [hux_pos, hf0_eq])]
      congr 2; push_cast; ring
    have heq3 : bernsteinC N p q * M ^ (-(2 / (q - 1))) * (-f0) ^ ((p - 1) * q / (q - 1)) *
          f1 ^ (-2 : ℝ) * ηx -
        ((q - 1) / (2 * (N : ℝ))) * ((-f0) ^ p / f1) ^ 2 * ηx =
        (bernsteinC N p q * M ^ (-(2 / (q - 1))) * ux ^ ((p - 1) * q / (q - 1)) -
          ((q - 1) / (2 * (N : ℝ))) * ux ^ (2 * p)) * f1 ^ (-2 : ℝ) * ηx := by
      rw [heq2, hf0_eq]; ring
    rw [heq3]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h_u_sign (Real.rpow_nonneg hf1_pos.le _)) hηx.le
  have hterm_ode : 2 * f'df * w0 ^ 2 * ηx +
      ((q - 1) / (2 * (N : ℝ))) * (2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2)) * ηx -
      2 * (q - 1) * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) * ηx ≤
      -((γ - 1) / 4 * (q - 1) * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) := by
    have hneg_ode : f'df ≤ 0 := by
      have : 0 ≤ (3 * (q - 1) / (N : ℝ)) * (f2 / f1) ^ 2 := by positivity
      linarith only [hode, this]
    have hN1 : (q - 1) / (N : ℝ) ≤ q - 1 := div_le_self hq1.le (by exact_mod_cast hN)
    have h1 : 2 * f'df * w0 ^ 2 * ηx ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos two_pos.le hneg_ode) (sq_nonneg _)) hηx.le
    have h2 : ((q - 1) / (2 * (N : ℝ))) * (2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2)) * ηx -
        2 * (q - 1) * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) * ηx ≤
        -(q - 1) * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) * ηx := by
      have hc : (q - 1) / (N : ℝ) - 2 * (q - 1) ≤ -(q - 1) := by linarith only [hN1, hq1]
      calc ((q - 1) / (2 * (N : ℝ))) * (2 * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2)) * ηx -
            2 * (q - 1) * M * f1 ^ (q - 2) * f2 * w0 ^ ((q + 2) / 2) * ηx
          = ((q - 1) / (N : ℝ) - 2 * (q - 1)) * (M * (f1 ^ (q - 2) * f2) *
              w0 ^ ((q + 2) / 2) * ηx) := by ring
        _ ≤ -(q - 1) * (M * (f1 ^ (q - 2) * f2) * w0 ^ ((q + 2) / 2) * ηx) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    have h3 : -(q - 1) * M * (f1 ^ (q - 2) * f2) * w0 ^ ((q + 2) / 2) * ηx ≤
        -((γ - 1) / 4 * (q - 1) * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) := by
      have hlow' : (1 / 4 : ℝ) * (γ - 1) * m ^ (q - 1) ≤ f1 ^ (q - 2) * f2 := by
        rw [hγm1]; exact hlow
      have hm_le := mul_le_mul_of_nonneg_left hlow'
        (by positivity : 0 ≤ (q - 1) * M * w0 ^ ((q + 2) / 2) * ηx)
      linarith only [hm_le]
    linarith only [h1, h2, h3]
  have hbd_1 : √(N : ℝ) * hs_η * w0 + 4 * gη ^ 2 * ηx⁻¹ * w0 ≤
      ε₁ * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx +
        C1_base * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q))) := by
    have hη_pow : ηx ^ (3 / (q + 2)) ≤ ηx ^ (2 / (q + 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hηx hηx1
        (div_le_div_of_nonneg_right (by norm_num) (by linarith only [hq0]))
    have hcoef_le : √(N : ℝ) * hs_η + 4 * gη ^ 2 * ηx⁻¹ ≤
        ((N + 4) * C_η) * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2)) := by
      have h1 : √(N : ℝ) * hs_η ≤ (N : ℝ) * d2η := by
        calc √(N : ℝ) * hs_η
            ≤ √(N : ℝ) * (√(N : ℝ) * d2η) := mul_le_mul_of_nonneg_left hhs_η (Real.sqrt_nonneg _)
          _ = (N : ℝ) * d2η := by
              rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h4le : 4 * (gη ^ 2 * ηx⁻¹) ≤ (N + 4) * (ηx⁻¹ * gη ^ 2) := by
        nlinarith only [hN1, mul_nonneg (inv_nonneg.mpr hηx.le) (sq_nonneg gη)]
      have hNle : (N : ℝ) * d2η ≤ (N + 4) * d2η := by nlinarith only [hd2η0]
      calc √(N : ℝ) * hs_η + 4 * gη ^ 2 * ηx⁻¹
          ≤ (N + 4) * (d2η + ηx⁻¹ * gη ^ 2) := by linarith only [h1, hNle, h4le]
        _ ≤ (N + 4) * (C_η * R ^ (-2 : ℝ) * ηx ^ (3 / (q + 2))) :=
            mul_le_mul_of_nonneg_left hη_d2 (by positivity)
        _ ≤ (N + 4) * (C_η * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2))) := by gcongr
        _ = ((N + 4) * C_η) * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2)) := by ring
    let Mm := M * m ^ (q - 1)
    have hMm : 0 < Mm := by positivity
    let a1 : ℝ := Mm ^ (2 / (q + 2)) * ηx ^ (2 / (q + 2)) * w0
    let b1 : ℝ := (N + 4) * C_η * Mm ^ (-(2 / (q + 2))) * R ^ (-2 : ℝ)
    have hab1 : a1 * b1 = ((N + 4) * C_η) * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2)) * w0 := by
      dsimp only [a1, b1]
      rw [show Mm ^ (2 / (q + 2)) * ηx ^ (2 / (q + 2)) * w0 *
            ((N + 4) * C_η * Mm ^ (-(2 / (q + 2))) * R ^ (-2 : ℝ)) =
          ((N + 4) * C_η) * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2)) * w0 *
            (Mm ^ (2 / (q + 2)) * Mm ^ (-(2 / (q + 2)))) by ring,
        ← Real.rpow_add hMm, add_neg_cancel, Real.rpow_zero, mul_one]
    have ha1_pow : a1 ^ ((q + 2) / 2) = Mm * w0 ^ ((q + 2) / 2) * ηx := by
      dsimp only [a1]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _))
          hw_pos.le,
        Real.mul_rpow (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _),
        ← Real.rpow_mul hMm.le, ← Real.rpow_mul hηx.le,
        show 2 / (q + 2) * ((q + 2) / 2) = 1 by field_simp [(by linarith only [hq0] : q + 2 ≠ 0)],
        Real.rpow_one, Real.rpow_one]
      ring
    have hconj1 : ((q + 2) / 2) / ((q + 2) / 2 - 1) = (q + 2) / q := by
      rw [show (q + 2) / 2 - 1 = q / 2 by ring]; field_simp [hq0.ne']
    have hb1_pow : b1 ^ ((q + 2) / q) =
        ((N + 4) * C_η) ^ ((q + 2) / q) * M ^ (-(2 / q)) *
          (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q))) := by
      dsimp only [b1]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hMm.le _))
          (Real.rpow_nonneg hR.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hMm.le _),
        ← Real.rpow_mul hMm.le, ← Real.rpow_mul hR.le,
        show -(2 / (q + 2)) * ((q + 2) / q) = -(2 / q) by
          field_simp [(by linarith only [hq0] : q + 2 ≠ 0)],
        show (-2 : ℝ) * ((q + 2) / q) = -(2 * (q + 2) / q) by ring]
      dsimp only [Mm]
      rw [Real.rpow_neg (by positivity), Real.mul_rpow hM.le (Real.rpow_nonneg hm.le _),
        mul_inv, ← Real.rpow_neg hM.le, ← Real.rpow_neg (Real.rpow_nonneg hm.le _),
        ← Real.rpow_mul hm.le, show (q - 1) * -(2 / q) = -(2 * (q - 1) / q) by ring]
      ring
    have hy := hy1 (by positivity : 0 ≤ a1) (by positivity : 0 ≤ b1)
    rw [hab1, ha1_pow, hconj1, hb1_pow] at hy
    calc √(N : ℝ) * hs_η * w0 + 4 * gη ^ 2 * ηx⁻¹ * w0
        ≤ ((N + 4) * C_η) * R ^ (-2 : ℝ) * ηx ^ (2 / (q + 2)) * w0 :=
          by linarith only [mul_le_mul_of_nonneg_right hcoef_le hw_pos.le]
      _ ≤ _ := by dsimp [Mm, C1_base] at hy ⊢; linarith only [hy]
  have hbd_2 : q * M * f1 ^ (q - 1) * gη * w0 ^ ((q + 1) / 2) ≤
      ε₁ * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx +
        C2_base * (M * m ^ (q - 1) * R ^ (-(q + 2))) := by
    have hη_pow : ηx ^ (3 / (q + 2)) ≤ ηx ^ ((q + 1) / (q + 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hηx hηx1
        (div_le_div_of_nonneg_right (by linarith only [hq2]) (by linarith only [hq0]))
    have hf1_pow : f1 ^ (q - 1) ≤ (2 * γ) ^ (q - 1) * m ^ (q - 1) := by
      have hf1_le' : f1 ≤ 2 * γ * m := by dsimp only [γ]; linarith only [hf1_le]
      calc f1 ^ (q - 1) ≤ (2 * γ * m) ^ (q - 1) :=
            Real.rpow_le_rpow hf1_pos.le hf1_le' hq1.le
        _ = (2 * γ) ^ (q - 1) * m ^ (q - 1) := Real.mul_rpow (by positivity) hm.le
    have hgrad_bd : gη ≤ C_η * R⁻¹ * ηx ^ ((q + 1) / (q + 2)) :=
      hη_g.trans (mul_le_mul_of_nonneg_left hη_pow (by positivity))
    let Mm := M * m ^ (q - 1)
    have hMm : 0 < Mm := by positivity
    let a2 : ℝ := Mm ^ ((q + 1) / (q + 2)) * ηx ^ ((q + 1) / (q + 2)) * w0 ^ ((q + 1) / 2)
    let b2 : ℝ := q * (2 * γ) ^ (q - 1) * C_η * Mm ^ (1 / (q + 2)) * R⁻¹
    have hab2 : a2 * b2 =
        q * M * ((2 * γ) ^ (q - 1) * m ^ (q - 1)) * (C_η * R⁻¹ * ηx ^ ((q + 1) / (q + 2))) *
          w0 ^ ((q + 1) / 2) := by
      dsimp only [a2, b2]
      have hm1 : Mm ^ ((q + 1) / (q + 2)) * Mm ^ (1 / (q + 2)) = Mm := by
        rw [← Real.rpow_add hMm,
          show (q + 1) / (q + 2) + 1 / (q + 2) = 1 by
            field_simp [(by linarith only [hq0] : q + 2 ≠ 0)]; ring,
          Real.rpow_one]
      calc a2 * b2 = (q * (2 * γ) ^ (q - 1) * C_η * R⁻¹ * ηx ^ ((q + 1) / (q + 2)) *
              w0 ^ ((q + 1) / 2)) * (Mm ^ ((q + 1) / (q + 2)) * Mm ^ (1 / (q + 2))) := by
            dsimp only [a2, b2]; ring
        _ = _ := by rw [hm1]; dsimp only [Mm]; ring
    have ha2_pow : a2 ^ ((q + 2) / (q + 1)) = Mm * w0 ^ ((q + 2) / 2) * ηx := by
      dsimp only [a2]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _))
          (Real.rpow_nonneg hw_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _),
        ← Real.rpow_mul hMm.le, ← Real.rpow_mul hηx.le, ← Real.rpow_mul hw_pos.le,
        show (q + 1) / (q + 2) * ((q + 2) / (q + 1)) = 1 by
          field_simp [(by linarith only [hq0] : q + 2 ≠ 0), (by linarith only [hq0] : q + 1 ≠ 0)],
        Real.rpow_one, Real.rpow_one,
        show (q + 1) / 2 * ((q + 2) / (q + 1)) = (q + 2) / 2 by
          field_simp [(by linarith only [hq0] : q + 1 ≠ 0)]]
      ring
    have hconj2 : ((q + 2) / (q + 1)) / ((q + 2) / (q + 1) - 1) = q + 2 := by
      have : (q + 2) / (q + 1) - 1 = 1 / (q + 1) := by
        field_simp [(by linarith only [hq0] : q + 1 ≠ 0)]; ring
      rw [this]; field_simp [(by linarith only [hq0] : q + 1 ≠ 0)]
    have hb2_pow : b2 ^ (q + 2) =
        (q * (2 * γ) ^ (q - 1) * C_η) ^ (q + 2) * (M * m ^ (q - 1) * R ^ (-(q + 2))) := by
      dsimp only [b2]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hMm.le _))
          (inv_nonneg.mpr hR.le),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hMm.le _),
        ← Real.rpow_mul hMm.le, show 1 / (q + 2) * (q + 2) = 1 by
          field_simp [(by linarith only [hq0] : q + 2 ≠ 0)], Real.rpow_one,
        ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le, show (-1 : ℝ) * (q + 2) = -(q + 2) by ring]
      dsimp only [Mm]; ring
    have hy := hy2 (by positivity : 0 ≤ a2) (by positivity : 0 ≤ b2)
    rw [hab2, ha2_pow, hconj2, hb2_pow] at hy
    calc q * M * f1 ^ (q - 1) * gη * w0 ^ ((q + 1) / 2)
        ≤ q * M * ((2 * γ) ^ (q - 1) * m ^ (q - 1)) * (C_η * R⁻¹ * ηx ^ ((q + 1) / (q + 2))) *
            w0 ^ ((q + 1) / 2) := by
          gcongr
      _ ≤ _ := by dsimp [Mm, C2_base] at hy ⊢; linarith only [hy]
  have hbd_3 : 2 * |f2 / f1| * gη * w0 ^ ((3 : ℝ) / 2) ≤
      ε₁ * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx +
        C3_base * (m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) := by
    have habs_rat : |f2 / f1| ≤ γ - 1 := by
      rw [abs_of_pos hrat1, hγm1]; exact hrat2
    let Mm := M * m ^ (q - 1)
    have hMm : 0 < Mm := by positivity
    let a3 : ℝ := Mm ^ (3 / (q + 2)) * ηx ^ (3 / (q + 2)) * w0 ^ ((3 : ℝ) / 2)
    let b3 : ℝ := 2 * (γ - 1) * C_η * Mm ^ (-(3 / (q + 2))) * R⁻¹
    have hab3 : a3 * b3 =
        2 * (γ - 1) * (C_η * R⁻¹ * ηx ^ (3 / (q + 2))) * w0 ^ ((3 : ℝ) / 2) := by
      dsimp only [a3, b3]
      calc a3 * b3 = (2 * (γ - 1) * C_η * R⁻¹ * ηx ^ (3 / (q + 2)) * w0 ^ ((3 : ℝ) / 2)) *
              (Mm ^ (3 / (q + 2)) * Mm ^ (-(3 / (q + 2)))) := by dsimp only [a3, b3]; ring
        _ = _ := by rw [← Real.rpow_add hMm, add_neg_cancel, Real.rpow_zero, mul_one]; ring
    have ha3_pow : a3 ^ ((q + 2) / 3) = Mm * w0 ^ ((q + 2) / 2) * ηx := by
      dsimp only [a3]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _))
          (Real.rpow_nonneg hw_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hMm.le _) (Real.rpow_nonneg hηx.le _),
        ← Real.rpow_mul hMm.le, ← Real.rpow_mul hηx.le, ← Real.rpow_mul hw_pos.le,
        show 3 / (q + 2) * ((q + 2) / 3) = 1 by field_simp [(by linarith only [hq0] : q + 2 ≠ 0)],
        Real.rpow_one, Real.rpow_one, show (3 : ℝ) / 2 * ((q + 2) / 3) = (q + 2) / 2 by ring]
      ring
    have hconj3 : ((q + 2) / 3) / ((q + 2) / 3 - 1) = (q + 2) / (q - 1) := by
      rw [show (q + 2) / 3 - 1 = (q - 1) / 3 by ring]; field_simp [hq1.ne']
    have hb3_pow : b3 ^ ((q + 2) / (q - 1)) =
        (2 * (γ - 1) * C_η) ^ ((q + 2) / (q - 1)) * M ^ (-(3 / (q - 1))) *
          (m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) := by
      dsimp only [b3]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hMm.le _))
          (inv_nonneg.mpr hR.le),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hMm.le _),
        ← Real.rpow_mul hMm.le,
        show -(3 / (q + 2)) * ((q + 2) / (q - 1)) = -(3 / (q - 1)) by
          field_simp [(by linarith only [hq0] : q + 2 ≠ 0)],
        ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le,
        show (-1 : ℝ) * ((q + 2) / (q - 1)) = -((q + 2) / (q - 1)) by ring]
      dsimp only [Mm]
      rw [Real.rpow_neg (by positivity), Real.mul_rpow hM.le (Real.rpow_nonneg hm.le _),
        mul_inv, ← Real.rpow_neg hM.le, ← Real.rpow_neg (Real.rpow_nonneg hm.le _),
        ← Real.rpow_mul hm.le, show (q - 1) * -(3 / (q - 1)) = (-3 : ℝ) by
          field_simp [hq1.ne']]
      ring
    have hy := hy3 (by positivity : 0 ≤ a3) (by positivity : 0 ≤ b3)
    rw [hab3, ha3_pow, hconj3, hb3_pow] at hy
    calc 2 * |f2 / f1| * gη * w0 ^ ((3 : ℝ) / 2)
        ≤ 2 * (γ - 1) * (C_η * R⁻¹ * ηx ^ (3 / (q + 2))) * w0 ^ ((3 : ℝ) / 2) := by
          gcongr
      _ ≤ _ := by dsimp [Mm, C3_base] at hy ⊢; linarith only [hy]
  have hcb_le : C1_base * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q))) +
        C2_base * (M * m ^ (q - 1) * R ^ (-(q + 2))) +
        C3_base * (m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) ≤
      bernsteinBdConst N q M C_η * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) +
        M * m ^ (q - 1) * R ^ (-(q + 2)) +
        m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) := by
    dsimp only [bernsteinBdConst]
    exact max3_lin_comb_le (by positivity) (by positivity) (by positivity)
  have hz_pow_le : (w0 * ηx) ^ ((q + 2) / 2) ≤ w0 ^ ((q + 2) / 2) * ηx := by
    rw [Real.mul_rpow hw_pos.le hηx.le]
    have hη_exp : ηx ^ ((q + 2) / 2) ≤ ηx := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hηx hηx1
        (by linarith only [hq0] : (1 : ℝ) ≤ (q + 2) / 2)
    exact mul_le_mul_of_nonneg_left hη_exp (Real.rpow_nonneg hw_pos.le _)
  have hμ_comb : -((γ - 1) / 4 * (q - 1) * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) +
      3 * (ε₁ * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) ≤
      -((γ - 1) / 8 * (q - 1) * M * m ^ (q - 1) * (w0 * ηx) ^ ((q + 2) / 2)) := by
    have heq : -((γ - 1) / 4 * (q - 1) * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) +
        3 * (ε₁ * M * m ^ (q - 1) * w0 ^ ((q + 2) / 2) * ηx) =
        -((γ - 1) / 8 * (q - 1) * M * m ^ (q - 1) * (w0 ^ ((q + 2) / 2) * ηx)) := by
      dsimp [ε₁]; ring
    rw [heq]
    have hm_le := mul_le_mul_of_nonneg_left hz_pow_le
      (by positivity : 0 ≤ (γ - 1) / 8 * (q - 1) * M * m ^ (q - 1))
    linarith only [hm_le]
  linarith only [hLz_ineq, hD2v_bound, hterm5, hterm6, hterm_u_nonpos, hterm_ode,
    hbd_1, hbd_2, hbd_3, hcb_le, hμ_comb]

theorem lz_diff_ineq_subcritical_critical {N : ℕ} (hN : 0 < N) {p q M m C_η : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hq2 : q < 2) (hM : 0 < M) (hm : 0 < m) (hC_η : 0 < C_η)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_zero : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → η x = 0)
    (hη_g : ∀ x, ‖x - x₀‖ < 3 * R / 4 → ‖gradient η x‖ ≤ C_η * R⁻¹ * η x ^ (3 / (q + 2)))
    (hη_d2 : ∀ x, ‖x - x₀‖ < 3 * R / 4 →
      ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤
        C_η * R ^ (-2 : ℝ) * η x ^ (3 / (q + 2)))
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u)
    (hu_bd : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, u y s ≤ m)
    (hu_dt : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, deriv (u y) s ≤ 0)
    (h_u_sign : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T,
      bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ ((p - 1) * q / (q - 1)) -
        ((q - 1) / (2 * (N : ℝ))) * u y s ^ (2 * p) ≤ 0) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := bernsteinV m γ u
    let C_bd : ℝ := bernsteinBdConst N q M C_η
    ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T,
      let w : ℝ := ‖gradient (fun y ↦ v y t) x‖ ^ 2
      let z : ℝ := w * η x
      0 < z →
      0 < η x ∧
      gradient (fun y ↦ u y t) x ≠ 0 ∧
      ContDiffAt ℝ 2 (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x ∧
      DifferentiableAt ℝ (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2 * η x) t ∧
      ∃ H : EuclideanSpace ℝ (Fin N),
        deriv (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2 * η x) t -
          Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x +
          ⟪H, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x⟫_ℝ ≤
        -((γ - 1) / 8 * (q - 1) * M * m ^ (q - 1) * z ^ ((q + 2) / 2)) +
          C_bd * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) +
            M * m ^ (q - 1) * R ^ (-(q + 2)) +
            m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) := by
  intro γ v C_bd
  obtain ⟨-, hcd_f, hmono_f, -, hd1_pos_f, -, _, hode_f⟩ := bernsteinF_props hN hq hm
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1
  obtain ⟨hv_mem, hv_eq, _, hd1_v, hrat_v, hff_v, hlow_v⟩ :=
    bernsteinV_props hN hq hm fun y hy s hs ↦ ⟨hu_nn y hy s hs, hu_bd y hy s hs⟩
  intro x hx t ht w z hz
  have hηx : 0 < η x := by
    by_contra hle
    have hη0 : η x = 0 := le_antisymm (not_lt.mp hle) (hη_rng x).1
    dsimp only [z, w] at hz
    rw [hη0, mul_zero] at hz
    exact lt_irrefl 0 hz
  have hx_r34 : ‖x - x₀‖ < 3 * R / 4 := by
    by_contra hle; rw [hη_zero x (not_lt.mp hle)] at hηx; exact lt_irrefl 0 hηx
  have hg_ne0 : gradient (fun y ↦ u y t) x ≠ 0 := by
    intro hg0
    have hcd1_u : DifferentiableAt ℝ (fun y ↦ u y t) x :=
      (((isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1).2.2.1 t ht
        ).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have h2u : 0 < 2 - u x t / m := by
      linarith [(div_le_one hm).mpr (hu_bd x hx t ht)]
    have hchain : HasFDerivAt (fun y ↦ v y t)
        (-(γ⁻¹ * (2 - u x t / m) ^ (γ⁻¹ - 1) * m⁻¹) • fderiv ℝ (fun y ↦ u y t) x) x := by
      have hsub : HasFDerivAt (fun y ↦ 2 - u y t / m) (-m⁻¹ • fderiv ℝ (fun y ↦ u y t) x) x := by
        simpa [div_eq_mul_inv, mul_comm, neg_smul] using
          ((hcd1_u.hasFDerivAt.mul_const m⁻¹).const_sub (2 : ℝ))
      have hp_d := (Real.hasDerivAt_rpow_const (p := γ⁻¹) (Or.inl h2u.ne')).comp_hasFDerivAt x hsub
      refine (hp_d.sub_const 1).congr_fderiv ?_
      ext y; simp [smul_eq_mul]; ring
    have hg_v0 : gradient (fun y ↦ v y t) x = 0 := by
      have hf0 : fderiv ℝ (fun y ↦ u y t) x = 0 := by
        rw [← toDual_gradient (f := fun y ↦ u y t) (x := x), hg0, map_zero]
      rw [gradient, hchain.fderiv, hf0, smul_zero, map_zero]
    dsimp only [z, w] at hz
    rw [hg_v0, norm_zero, zero_pow two_ne_zero, zero_mul] at hz
    exact lt_irrefl 0 hz
  have hLz := lem_Lz hN hp hq hM hR hT hu isOpen_Ioi hcd_f hmono_f
    (fun s hs ↦ hd1_pos_f s hs) hv_mem hv_eq hη_cd hx ht hηx hg_ne0
  dsimp only at hLz
  obtain ⟨hux_pos, hw_pos, _, _, hz_cd2, hz_dt, _, hdt_u_eq, hpde_v, hLz_ineq⟩ := hLz
  set w0 : ℝ := ‖gradient (fun a ↦ v a t) x‖ ^ 2
  set f0 : ℝ := bernsteinF m γ (v x t)
  set f1 : ℝ := deriv (bernsteinF m γ) (v x t)
  set f2 : ℝ := deriv (deriv (bernsteinF m γ)) (v x t)
  set H : EuclideanSpace ℝ (Fin N) :=
    (q * M * f1 ^ (q - 1) * w0 ^ ((q - 2) / 2) - 2 * (f2 / f1)) •
      gradient (fun a ↦ v a t) x
  have hf0_eq : -f0 = u x t := by
    dsimp only [f0]
    linarith [hv_eq x hx t ht]
  have hf1_pos : 0 < f1 := hd1_pos_f (v x t) (hv_mem x hx t ht)
  have hf2_pos : 0 < f2 := by
    have := (hrat_v x hx t ht).1
    exact (div_pos_iff.mp this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_lt.mpr hf1_pos.le)
  have hvt_nn : 0 ≤ deriv (v x) t := by
    have hd := hu_dt x hx t ht
    rw [hdt_u_eq] at hd
    exact nonneg_of_mul_nonpos_right hd (neg_lt_zero.mpr hf1_pos)
  have hcs : Δ (fun y ↦ v y t) x ^ 2 ≤
      (N : ℝ) * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 := by
    simpa [finrank_euclideanSpace_fin] using laplacian_sq_le_card_mul_hs (fun y ↦ v y t) x
  have hhs_η : (fderiv ℝ (gradient η) x).hilbertSchmidtNorm ≤
      √(N : ℝ) * ‖fderiv ℝ (fderiv ℝ η) x‖ := by
    simpa [finrank_euclideanSpace_fin] using hilbertSchmidtNorm_fderiv_gradient_le η x
  refine ⟨hηx, hg_ne0, hz_cd2, hz_dt, H, ?_⟩
  exact lz_diff_ineq_alg_step hN hp hq hq2 hM hm hC_η hR hηx (hη_rng x).2
    (norm_nonneg _) (norm_nonneg _)
    hhs_η hux_pos hw_pos hf0_eq hf1_pos (hd1_v x hx t ht).2 hf2_pos
    (hrat_v x hx t ht).1 ((hrat_v x hx t ht).2.trans_eq (by ring))
    (hff_v x hx t ht) ((le_of_eq (by ring)).trans (hlow_v x hx t ht hq2))
    (hode_f (v x t) (hv_mem x hx t ht)) hvt_nn hpde_v hcs
    (hη_g x hx_r34) (hη_d2 x hx_r34) (h_u_sign x hx t ht) hLz_ineq

end BernsteinCore

end Papers.arxiv_2408_02893
