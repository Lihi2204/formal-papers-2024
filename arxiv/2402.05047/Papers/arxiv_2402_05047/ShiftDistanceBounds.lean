module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2402_05047.GraphCoordinates

/-!
# Domains with Hölder Boundary and Shifted Boundary-Distance Estimates

This module defines open sets in $\mathbb{C}^n$ with Hölder boundary (`HasHolderBoundary`),
establishes ball and punctured-ball benchmark examples, and proves the shifted boundary-separation
bounds, local boundary-distance inequalities, and two-sided shifted power estimates from Section
2 of
Tianlong Yu, *On the log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$*
(`arXiv:2402.05047`).

## Main declarations

* `Papers.arxiv_2402_05047.HasHolderBoundary`, `Papers.arxiv_2402_05047.hasHolderBoundary_def`,
  `Papers.arxiv_2402_05047.hasHolderBoundary_iff`,
  `Papers.arxiv_2402_05047.HasHolderBoundary.one_le_dim`,
  `Papers.arxiv_2402_05047.HasHolderBoundary.isOpen`: domains in $\mathbb{C}^n$ ($1 \le n$)
  whose boundaries are locally biholomorphic to Hölder graphs.
* `Papers.arxiv_2402_05047.hasHolderBoundary_ball`,
  `Papers.arxiv_2402_05047.not_hasHolderBoundary_punctured_ball`: positive and negative benchmark
  examples on Euclidean balls and punctured balls.
* `Papers.arxiv_2402_05047.holderRelShiftGap`, `Papers.arxiv_2402_05047.holderShiftGap`,
  `Papers.arxiv_2402_05047.holderRelShiftGap_bounds`,
  `Papers.arxiv_2402_05047.holderShiftGap_bounds`: boundary separation $C_{t, j}$ and power
  lower bound $t^\gamma \le C_{t, j} \le t$.
* `Papers.arxiv_2402_05047.infDist_holderGraphDomain_add_relShiftGap_le`,
  `Papers.arxiv_2402_05047.infDist_holderGraphDomain_add_shiftGap_le`,
  `Papers.arxiv_2402_05047.infDist_holderGraphDomain_le_add_shift`,
  `Papers.arxiv_2402_05047.infDist_holderGraphDomain_rpow_bounds`: shifted boundary-distance
  inequalities on `holderGraphDomain hn r g s ∩ Metric.ball 0 (2 * r)`.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 77–89 (`\label{eq:2.1}`–`\label{eq:2.3}`): `HasHolderBoundary`.
  - lines 93–97: `holderRelShiftGap`, `holderShiftGap`,
    `holderRelShiftGap_bounds`, `holderShiftGap_bounds`.
  - lines 112–120:
    `infDist_holderGraphDomain_add_relShiftGap_le`, `infDist_holderGraphDomain_add_shiftGap_le`,
    `infDist_holderGraphDomain_le_add_shift`.
  - lines 185–188: `infDist_holderGraphDomain_rpow_bounds`.

## Formalization Notes

None.
-/

public section

open Complex Filter InnerProductSpace Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2402_05047

section HolderBoundary

/-- An open subset $\Omega \subseteq \mathbb{C}^n$ has **Hölder boundary** (is a **Hölder domain**)
if $1 \le n$ and every boundary point $p \in \partial \Omega$ admits an open neighborhood $U \ni p$,
a scale $r > 0$, an exponent $\beta \in (0, 1)$ with Hölder constant $K \ge 0$, a biholomorphism
$\Phi : U \to B(0, 10 r)$ sending $p \mapsto 0$, and a $(K, \beta)$-Hölder function $g$ on
`holderBaseBall hn (10 * r)` with $g(0) = 0$ such that
$\Phi(U \cap \Omega) = \mathrm{holderGraphDomain}(r, g, 0)$. -/
def HasHolderBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ hn : 1 ≤ n, IsOpen Ω ∧
    ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℂ (Fin n)))
      (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (r : ℝ) (K β : ℝ≥0) (g : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen U ∧ p ∈ U ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧
      IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ p = 0 ∧
      HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
      Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0

/-- Explicit unfolding of `HasHolderBoundary`. -/
theorem hasHolderBoundary_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    HasHolderBoundary Ω = (∃ hn : 1 ≤ n, IsOpen Ω ∧
      ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℂ (Fin n)))
        (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
        (r : ℝ) (K β : ℝ≥0) (g : EuclideanSpace ℂ (Fin n) → ℝ),
        IsOpen U ∧ p ∈ U ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧
        IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ p = 0 ∧
        HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
        Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0) := by
  rw [HasHolderBoundary]

@[simp, grind =]
theorem hasHolderBoundary_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} :
    HasHolderBoundary Ω ↔ ∃ hn : 1 ≤ n, IsOpen Ω ∧
      ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℂ (Fin n)))
        (Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
        (r : ℝ) (K β : ℝ≥0) (g : EuclideanSpace ℂ (Fin n) → ℝ),
        IsOpen U ∧ p ∈ U ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧
        IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) ∧ Φ p = 0 ∧
        HolderOnWith K β g (holderBaseBall hn (10 * r)) ∧ g 0 = 0 ∧
        Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0 := by
  rw [HasHolderBoundary]

/-- Every domain with `HasHolderBoundary` lies in dimension $n \ge 1$. -/
theorem HasHolderBoundary.one_le_dim {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (h : HasHolderBoundary Ω) : 1 ≤ n :=
  (hasHolderBoundary_iff.mp h).choose

/-- Every domain with `HasHolderBoundary` is open. -/
theorem HasHolderBoundary.isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (h : HasHolderBoundary Ω) : IsOpen Ω :=
  (hasHolderBoundary_iff.mp h).choose_spec.1

private lemma exists_unitary_clm_apply_eq_imagNormal {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ z, ‖L z‖ = ‖z‖) ∧ L u = imagNormal hn := by
  classical
  let e : EuclideanSpace ℂ (Fin n) := imagNormal hn
  have he : ‖e‖ = 1 := norm_imagNormal hn
  by_cases hcol : ∃ c : ℂ, u = c • e
  · obtain ⟨c, rfl⟩ := hcol
    have hc_norm : ‖c‖ = 1 := by simpa [norm_smul, he] using hu
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_norm
    let L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc_ne))
    refine ⟨L, fun z ↦ ?_, ?_⟩
    · change ‖c⁻¹ • z‖ = ‖z‖
      rw [norm_smul, norm_inv, hc_norm, inv_one, one_mul]
    · change c⁻¹ • (c • e) = e
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  · push Not at hcol
    let ip : ℂ := @inner ℂ _ _ u e
    let α : ℂ := if ip = 0 then 1 else ip / (‖ip‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      dsimp only [α]
      split_ifs with hip
      · exact norm_one
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        exact div_self (norm_ne_zero_iff.mpr hip)
    have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_norm
    let u₁ : EuclideanSpace ℂ (Fin n) := α • u
    have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hα_norm, hu]
    have hu₁_ne : u₁ ≠ e := fun heq ↦ hcol α⁻¹ (by
      have := congrArg (α⁻¹ • ·) heq
      simpa [u₁, smul_smul, inv_mul_cancel₀ hα_ne] using this)
    have hip_im : (@inner ℂ _ _ u₁ e).im = 0 := by
      dsimp only [u₁]
      rw [inner_smul_left]
      dsimp only [α]
      split_ifs with hip
      · simp [ip, hip]
      · have hip_pos : 0 < ‖ip‖ := norm_pos_iff.mpr hip
        have hcalc : (starRingEnd ℂ) (ip / (‖ip‖ : ℂ)) * ip = (‖ip‖ : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hip_pos.ne')]
        rw [hcalc, Complex.ofReal_im]
    let q : EuclideanSpace ℂ (Fin n) := u₁ - e
    have hq_ne : q ≠ 0 := sub_ne_zero.mpr hu₁_ne
    have hq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq_ne)
    let c : ℝ := 2 / ‖q‖ ^ 2
    let H_clm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearMap.id ℂ _ - ((c : ℂ) • (innerSL ℂ q)).smulRight q
    have hH_apply : ∀ x, H_clm x = x - ((c : ℂ) * @inner ℂ _ _ q x) • q := fun x ↦ by
      simp [H_clm]
    have hH_inv : ∀ x, H_clm (H_clm x) = x := fun x ↦ by
      rw [hH_apply (H_clm x), hH_apply x, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      have hcoef : (c : ℂ) * (@inner ℂ _ _ q x - (c : ℂ) * @inner ℂ _ _ q x * (‖q‖ : ℂ) ^ 2) =
          -((c : ℂ) * @inner ℂ _ _ q x) := by
        have hc_mul : (c : ℂ) * (‖q‖ : ℂ) ^ 2 = 2 := by
          dsimp only [c]
          norm_cast
          exact div_mul_cancel₀ 2 hq_pos.ne'
        calc (c : ℂ) * (@inner ℂ _ _ q x - (c : ℂ) * @inner ℂ _ _ q x * (‖q‖ : ℂ) ^ 2)
            = (c : ℂ) * @inner ℂ _ _ q x * (1 - (c : ℂ) * (‖q‖ : ℂ) ^ 2) := by ring
          _ = -((c : ℂ) * @inner ℂ _ _ q x) := by rw [hc_mul]; ring
      change x - ((c : ℂ) * @inner ℂ _ _ q x) • q -
        ((c : ℂ) * (@inner ℂ _ _ q x - (c : ℂ) * @inner ℂ _ _ q x * (‖q‖ : ℂ) ^ 2)) • q = x
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hH_norm : ∀ x, ‖H_clm x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖H_clm x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hH_apply, @norm_sub_sq ℂ, RCLike.re_to_complex, norm_smul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < c)]
        have hre : (@inner ℂ _ _ x (((c : ℂ) * @inner ℂ _ _ q x) • q)).re =
            c * ‖@inner ℂ _ _ q x‖ ^ 2 := by
          rw [inner_smul_right]
          have hxq : @inner ℂ _ _ q x * @inner ℂ _ _ x q = ((‖@inner ℂ _ _ q x‖ ^ 2 : ℝ) : ℂ) := by
            rw [← inner_conj_symm x q, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
          rw [mul_assoc, hxq, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        have hc_def : c * ‖q‖ ^ 2 = 2 := div_mul_cancel₀ 2 hq_pos.ne'
        calc ‖x‖ ^ 2 - 2 * (c * ‖@inner ℂ _ _ q x‖ ^ 2) +
              (c * ‖@inner ℂ _ _ q x‖ * ‖q‖) ^ 2
            = ‖x‖ ^ 2 + (c * ‖q‖ ^ 2 - 2) * c * ‖@inner ℂ _ _ q x‖ ^ 2 := by ring
          _ = ‖x‖ ^ 2 := by rw [hc_def]; ring
      nlinarith [norm_nonneg (H_clm x), norm_nonneg x]
    have hH_u₁ : H_clm u₁ = e := by
      rw [hH_apply]
      let s : ℝ := (@inner ℂ _ _ u₁ e).re
      have hip_eq : @inner ℂ _ _ u₁ e = (s : ℂ) := by
        apply Complex.ext <;> simp [s, hip_im]
      have heu₁ : @inner ℂ _ _ e u₁ = (s : ℂ) := by
        rw [← inner_conj_symm e u₁, hip_eq, Complex.conj_ofReal]
      have hq_sq : ‖q‖ ^ 2 = 2 * (1 - s) := by
        dsimp only [q]
        rw [@norm_sub_sq ℂ, RCLike.re_to_complex, hu₁_norm, he, hip_eq, Complex.ofReal_re]
        ring
      have h1s_ne : 1 - s ≠ 0 := fun h0 ↦ hq_pos.ne' (by rw [hq_sq, h0, mul_zero])
      have hinner_qu₁ : @inner ℂ _ _ q u₁ = ((1 - s : ℝ) : ℂ) := by
        dsimp only [q]
        rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu₁_norm, heu₁]
        push_cast
        ring
      have hprod : (c : ℂ) * @inner ℂ _ _ q u₁ = 1 := by
        rw [hinner_qu₁]
        dsimp only [c]
        rw [hq_sq]
        norm_cast
        field_simp
      rw [hprod, one_smul]
      dsimp only [q]
      abel
    let H_cle : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearEquiv.equivOfInverse H_clm H_clm hH_inv hH_inv
    let S_cle : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 α hα_ne)
    refine ⟨S_cle.trans H_cle, fun z ↦ ?_, ?_⟩
    · change ‖H_clm (α • z)‖ = ‖z‖
      rw [hH_norm, norm_smul, hα_norm, one_mul]
    · exact hH_u₁

/-- **Positive intended-domain benchmark:** every open Euclidean ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R` ($1 \le n$, $0 < R$) has Hölder boundary. -/
theorem hasHolderBoundary_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    HasHolderBoundary (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    refine ⟨⟨0, imagNormal hn, fun h ↦ ?_⟩⟩
    have := congrArg norm h.symm
    simp [norm_imagNormal hn] at this
  refine hasHolderBoundary_iff.mpr ⟨hn, isOpen_ball, fun p hp ↦ ?_⟩
  rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) hR.ne'] at hp
  have hp_norm : ‖p‖ = R := mem_sphere_zero_iff_norm.mp hp
  let u : EuclideanSpace ℂ (Fin n) := ((R⁻¹ : ℝ) : ℂ) • p
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hp_norm,
      inv_mul_cancel₀ hR.ne']
  obtain ⟨L, hL_norm, hL_u⟩ := exists_unitary_clm_apply_eq_imagNormal hn hu_norm
  have hL_p : L p = (R : ℂ) • imagNormal hn := by
    have hpu : p = (R : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_smul]
    rw [hpu, map_smul, hL_u]
  let r : ℝ := R / 20
  have hr_pos : 0 < r := by positivity
  have h10r : 10 * r = R / 2 := by ring
  let v₀ : EuclideanSpace ℂ (Fin n) := (R : ℂ) • imagNormal hn
  let Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ L z - v₀
  let Ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ L.symm (w + v₀)
  let U : Set (EuclideanSpace ℂ (Fin n)) := Φ ⁻¹' Metric.ball 0 (10 * r)
  have hΦΨ : ∀ w, Φ (Ψ w) = w := fun w ↦ by
    dsimp only [Φ, Ψ]
    rw [L.apply_symm_apply, add_sub_cancel_right]
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z ↦ by
    dsimp only [Φ, Ψ]
    rw [sub_add_cancel, L.symm_apply_apply]
  have hU_open : IsOpen U := isOpen_ball.preimage (L.continuous.sub continuous_const)
  have hΦp : Φ p = 0 := by
    dsimp only [Φ, v₀]
    rw [hL_p, sub_self]
  have hpU : p ∈ U := by
    rw [mem_preimage, hΦp]
    exact mem_ball_self (by positivity)
  have hΦ_diff : DifferentiableOn ℂ Φ U :=
    L.differentiable.differentiableOn.sub (differentiableOn_const v₀)
  have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball 0 (10 * r)) :=
    L.symm.differentiable.differentiableOn.comp
      ((differentiableOn_id (𝕜 := ℂ)).add (differentiableOn_const v₀)) (mapsTo_univ _ _)
  have hΦ_bihol : IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)) :=
    IsBiholomorphicOn.of_inv hΦ_diff hΨ_diff (fun _ hz ↦ hz)
      (fun w hw ↦ by rw [mem_preimage, hΦΨ w]; exact hw)
      (fun z _ ↦ hΨΦ z) (fun w _ ↦ hΦΨ w)
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ Real.sqrt (R ^ 2 - ‖x‖ ^ 2) - R
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hR.le, sub_self]
  have hg_lip : LipschitzOnWith 1 g (holderBaseBall hn (10 * r)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx_lt : ‖x‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp (mem_holderBaseBall_iff.mp hx).1
    have hy_lt : ‖y‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp (mem_holderBaseBall_iff.mp hy).1
    have hAx : (R / 2) ^ 2 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hAy : (R / 2) ^ 2 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hsq_x : R / 2 ≤ Real.sqrt (R ^ 2 - ‖x‖ ^ 2) :=
      (Real.sqrt_sq (half_pos hR).le).symm.trans_le (Real.sqrt_le_sqrt hAx)
    have hsq_y : R / 2 ≤ Real.sqrt (R ^ 2 - ‖y‖ ^ 2) :=
      (Real.sqrt_sq (half_pos hR).le).symm.trans_le (Real.sqrt_le_sqrt hAy)
    have hsum_ge : R ≤ Real.sqrt (R ^ 2 - ‖x‖ ^ 2) + Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := by linarith
    have hsum_pos : 0 < Real.sqrt (R ^ 2 - ‖x‖ ^ 2) + Real.sqrt (R ^ 2 - ‖y‖ ^ 2) :=
      hR.trans_le hsum_ge
    have hdiff_sq :
        (Real.sqrt (R ^ 2 - ‖x‖ ^ 2) - Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) *
          (Real.sqrt (R ^ 2 - ‖x‖ ^ 2) + Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) =
        ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
      have h1 : Real.sqrt (R ^ 2 - ‖x‖ ^ 2) ^ 2 = R ^ 2 - ‖x‖ ^ 2 :=
        Real.sq_sqrt (by linarith [sq_nonneg (R / 2)])
      have h2 : Real.sqrt (R ^ 2 - ‖y‖ ^ 2) ^ 2 = R ^ 2 - ‖y‖ ^ 2 :=
        Real.sq_sqrt (by linarith [sq_nonneg (R / 2)])
      nlinarith
    have habs_prod :
        |g x - g y| * (Real.sqrt (R ^ 2 - ‖x‖ ^ 2) + Real.sqrt (R ^ 2 - ‖y‖ ^ 2)) ≤
          dist x y * R := by
      have hgxgy : g x - g y = Real.sqrt (R ^ 2 - ‖x‖ ^ 2) - Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := by
        dsimp only [g]; ring
      rw [hgxgy, ← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq]
      have hfactor : |‖y‖ ^ 2 - ‖x‖ ^ 2| = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
        rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
      rw [hfactor]
      have hnorm_sub : |‖y‖ - ‖x‖| ≤ dist x y := by
        rw [dist_comm, dist_eq_norm]
        exact abs_norm_sub_norm_le y x
      exact mul_le_mul hnorm_sub (by linarith) (add_nonneg (norm_nonneg y) (norm_nonneg x))
        dist_nonneg
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    nlinarith [abs_nonneg (g x - g y)]
  let D : ℝ≥0 := ⟨R, hR.le⟩
  have hdiam : ∀ x ∈ holderBaseBall hn (10 * r), ∀ y ∈ holderBaseBall hn (10 * r),
      edist x y ≤ D := fun x hx y hy ↦ by
    rw [edist_dist]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have hx_lt : ‖x‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp (mem_holderBaseBall_iff.mp hx).1
    have hy_lt : ‖y‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp (mem_holderBaseBall_iff.mp hy).1
    have htri : dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    change dist x y ≤ R
    linarith
  have hg_hold := hg_lip.holderOnWith.of_le hdiam (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  refine ⟨U, Φ, r, 1 * D ^ ((1 : ℝ≥0) - (1 / 2 : ℝ≥0) : ℝ), 1 / 2, g, hU_open, hpU, hr_pos,
    by norm_num, by norm_num, hΦ_bihol, hΦp, hg_hold, hg0, ?_⟩
  ext w
  simp only [mem_image, mem_inter_iff, mem_holderGraphDomain_iff, add_zero]
  constructor
  · rintro ⟨z, ⟨hzU, hzB⟩, rfl⟩
    refine ⟨hzU, ?_⟩
    have hLz : ‖Φ z + v₀‖ ^ 2 < R ^ 2 := by
      have heq_Lz : Φ z + v₀ = L z := sub_add_cancel _ _
      rw [heq_Lz, hL_norm]
      have hz_norm : ‖z‖ < R := mem_ball_zero_iff.mp hzB
      nlinarith [norm_nonneg z]
    dsimp only [v₀] at hLz
    rw [norm_sq_eq_realHyperplaneProj_add_imLast_sq hn, realHyperplaneProj_add_imagNormal,
      imLast_add_imagNormal] at hLz
    have him_pos : 0 < imLast hn (Φ z) + R := by
      have hw_lt : ‖Φ z‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp hzU
      have habs := abs_imLast_le_norm hn (Φ z)
      linarith [(abs_le.mp habs).1]
    have hlt_sqrt : imLast hn (Φ z) + R <
        Real.sqrt (R ^ 2 - ‖realHyperplaneProj hn (Φ z)‖ ^ 2) := by
      rw [← Real.sqrt_sq him_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    dsimp only [g]
    linarith
  · rintro ⟨hw_ball, hw_lt⟩
    refine ⟨Ψ w, ⟨?_, ?_⟩, hΦΨ w⟩
    · have hwU : Φ (Ψ w) ∈ Metric.ball 0 (10 * r) := by
        rw [hΦΨ w]
        exact hw_ball
      exact hwU
    · rw [mem_ball_zero_iff]
      have hΨ_norm : ‖Ψ w‖ = ‖w + v₀‖ := by
        have h1 : ‖L (Ψ w)‖ = ‖Ψ w‖ := hL_norm (Ψ w)
        dsimp only [Ψ] at h1 ⊢
        rw [L.apply_symm_apply] at h1
        exact h1.symm
      rw [hΨ_norm]
      have hw_r2 : ‖w‖ < R / 2 := h10r ▸ mem_ball_zero_iff.mp hw_ball
      have hx_le : ‖realHyperplaneProj hn w‖ < R / 2 :=
        (norm_realHyperplaneProj_le hn w).trans_lt hw_r2
      have hsub_pos : 0 ≤ R ^ 2 - ‖realHyperplaneProj hn w‖ ^ 2 := by
        nlinarith [norm_nonneg (realHyperplaneProj hn w)]
      have him_pos : 0 < imLast hn w + R := by
        have habs := abs_imLast_le_norm hn w
        linarith [(abs_le.mp habs).1]
      dsimp only [g] at hw_lt
      have hsq_lt : (imLast hn w + R) ^ 2 < R ^ 2 - ‖realHyperplaneProj hn w‖ ^ 2 := by
        have hlt' : imLast hn w + R < Real.sqrt (R ^ 2 - ‖realHyperplaneProj hn w‖ ^ 2) := by
          linarith
        have hsq := (sq_lt_sq₀ him_pos.le (Real.sqrt_nonneg _)).mpr hlt'
        rwa [Real.sq_sqrt hsub_pos] at hsq
      have hnorm_sq : ‖w + v₀‖ ^ 2 < R ^ 2 := by
        dsimp only [v₀]
        rw [norm_sq_eq_realHyperplaneProj_add_imLast_sq hn, realHyperplaneProj_add_imagNormal,
          imLast_add_imagNormal]
        linarith
      nlinarith [norm_nonneg (w + v₀)]

/-- **Negative benchmark:** the punctured ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R \ {0}` ($1 \le n$, $0 < R$) does not have Hölder
boundary, since the isolated puncture $0 \in \partial \Omega$ cannot be locally represented as the
boundary of a graph domain. -/
theorem not_hasHolderBoundary_punctured_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ¬ HasHolderBoundary (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R \ {0}) := by
  intro hhold
  obtain ⟨hn', _, hchart⟩ := hasHolderBoundary_iff.mp hhold
  let Ω : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball 0 R \ {0}
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have h0_fr : (0 : EuclideanSpace ℂ (Fin n)) ∈ frontier Ω := by
    rw [hΩ_open.frontier_eq]
    refine ⟨mem_closure_iff_nhds.mpr fun W hW ↦ ?_, fun h0 ↦ h0.2 (mem_singleton 0)⟩
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
    let δ : ℝ := min (ε / 2) (R / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hR)
    let w : EuclideanSpace ℂ (Fin n) := (δ : ℂ) • imagNormal hn
    have hw_norm : ‖w‖ = δ := by
      dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, norm_imagNormal,
        mul_one]
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hw_norm
      linarith
    refine ⟨w, hεW ?_, ⟨?_, hw_ne⟩⟩
    · rw [mem_ball_zero_iff, hw_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · rw [mem_ball_zero_iff, hw_norm]
      exact (min_le_right _ _).trans_lt (half_lt_self hR)
  obtain ⟨U, Φ, r, _, _, g, _, h0U, hr_pos, _, _, hΦ, hΦ0, _, hg0, hEq⟩ := hchart 0 h0_fr
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  obtain ⟨hΨd, hΨbij, _⟩ := isBiholomorphicOn_iff.mp hΨ
  have hΨ0 : Ψ 0 = 0 := by simpa [hΦ0] using hleft h0U
  have hΨ_cont : ContinuousAt Ψ 0 :=
    hΨd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hΨ0_ball : Ψ 0 ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R := by
    rw [hΨ0]
    exact mem_ball_self hR
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hΨ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hΨ0_ball))
  let t : ℝ := min (δ / 2) (5 * r)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
  let w : EuclideanSpace ℂ (Fin n) := (t : ℂ) • imagNormal hn'
  have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (10 * r) := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_imagNormal, mul_one]
    linarith [min_le_right (δ / 2) (5 * r)]
  have hw_δ : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_imagNormal, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hΨw_U : Ψ w ∈ U := hΨbij.mapsTo hw_ball
  have hΨw_ne : Ψ w ≠ 0 := fun h0 ↦ by
    have hw0 : w = 0 := by
      calc w = Φ (Ψ w) := (hright hw_ball).symm
        _ = Φ 0 := by rw [h0]
        _ = 0 := hΦ0
    have hnorm : ‖w‖ = 0 := by rw [hw0, norm_zero]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos, norm_imagNormal,
      mul_one] at hnorm
    linarith
  have hΨw_Ω : Ψ w ∈ Ω := ⟨hδ_sub hw_δ, hΨw_ne⟩
  have hw_mem : w ∈ holderGraphDomain hn' r g 0 := by
    rw [← hEq]
    exact ⟨Ψ w, ⟨hΨw_U, hΨw_Ω⟩, hright hw_ball⟩
  have hlt := (mem_holderGraphDomain_iff.mp hw_mem).2
  dsimp only [w] at hlt
  rw [imLast_smul_ofReal, imLast_imagNormal, mul_one, realHyperplaneProj_smul_ofReal,
    realHyperplaneProj_imagNormal, smul_zero, hg0, add_zero] at hlt
  linarith

end HolderBoundary

section ShiftedBoundaryDistances

/-- Relative Euclidean set-to-set gap
$d(\partial \Omega_s \cap B(0, 8 r), \partial \Omega_{s + t} \cap B(0, 9 r))$ between the interior
boundaries of `holderGraphDomain hn r g s` and `holderGraphDomain hn r g (s + t)`. -/
noncomputable def holderRelShiftGap {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (s t : ℝ) : ℝ :=
  sInf (Set.image2 dist
    (frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (8 * r))
    (frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (9 * r)))

/-- Explicit unfolding of `holderRelShiftGap`. -/
theorem holderRelShiftGap_def {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (s t : ℝ) :
    holderRelShiftGap hn r g s t =
      sInf (Set.image2 dist
        (frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (8 * r))
        (frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (9 * r))) := by
  rw [holderRelShiftGap]

/-- Unshifted boundary separation
$C_t = d(\partial \Omega_0 \cap B(0, 8 r), \partial \Omega_t \cap B(0, 9 r))$ between
`holderGraphDomain hn r g 0` and `holderGraphDomain hn r g t`. -/
noncomputable def holderShiftGap {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  holderRelShiftGap hn r g 0 t

/-- Explicit unfolding of `holderShiftGap`. -/
theorem holderShiftGap_def {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (t : ℝ) :
    holderShiftGap hn r g t = holderRelShiftGap hn r g 0 t := by
  rw [holderShiftGap]

@[simp, grind =]
theorem holderRelShiftGap_zero_left {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (t : ℝ) :
    holderRelShiftGap hn r g 0 t = holderShiftGap hn r g t := by
  rw [holderShiftGap]

private lemma imagNormal_smul_mem_frontier_holderGraphDomain {n : ℕ} {hn : 1 ≤ n} {r R : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (hg0 : g 0 = 0) {s : ℝ} (hsR : |s| < R) (hR : R ≤ 10 * r) :
    (s : ℂ) • imagNormal hn ∈ frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 R := by
  have hbR : (s : ℂ) • imagNormal hn ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_imagNormal, mul_one]
    exact hsR
  have hb10 : (s : ℂ) • imagNormal hn ∈ Metric.ball 0 (10 * r) := ball_subset_ball hR hbR
  have hmem : (s : ℂ) • imagNormal hn ∈
      frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (10 * r) := by
    rw [frontier_holderGraphDomain_inter_ball hg s]
    refine ⟨hb10, ?_⟩
    rw [imLast_smul_ofReal, imLast_imagNormal, mul_one, realHyperplaneProj_smul_ofReal,
      realHyperplaneProj_imagNormal, smul_zero, hg0, zero_add]
  exact ⟨hmem.1, hbR⟩

theorem holderRelShiftGap_le_dist {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} {s t : ℝ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (8 * r))
    (hy : y ∈ frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (9 * r)) :
    holderRelShiftGap hn r g s t ≤ dist x y := by
  rw [holderRelShiftGap_def]
  exact csInf_le ⟨0, by rintro _ ⟨u, _, v, _, rfl⟩; exact dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩

theorem le_holderRelShiftGap_iff {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (hg0 : g 0 = 0) {s t c : ℝ} (hs : |s| < 8 * r) (hst : |s + t| < 9 * r) :
    c ≤ holderRelShiftGap hn r g s t ↔
      ∀ x ∈ frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (8 * r),
        ∀ y ∈ frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (9 * r),
          c ≤ dist x y := by
  have hx0 := imagNormal_smul_mem_frontier_holderGraphDomain hg hg0 hs (by linarith)
  have hy0 := imagNormal_smul_mem_frontier_holderGraphDomain hg hg0 hst (by linarith)
  rw [holderRelShiftGap_def]
  refine ⟨fun h x hx y hy ↦ h.trans (csInf_le ⟨0, by rintro _ ⟨u, _, v, _, rfl⟩; exact dist_nonneg⟩
    ⟨x, hx, y, hy, rfl⟩), fun h ↦ le_csInf ⟨_, ⟨_, hx0, _, hy0, rfl⟩⟩ ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- **Shifted Hölder boundary separation (`\label{eq:2.5}` uniformly across base shifts).** If
$0 < r$, $0 < \beta < 1$, $g$ is $(K, \beta)$-Hölder on `holderBaseBall hn (10 * r)` with
$g(0) = 0$, and $2 / \beta \le \gamma$, then there exists $t_0 \in (0, r]$ (independent of $s$)
such that $t^\gamma \le \mathrm{holderRelShiftGap}(r, g, s, t) \le t$ for all $s \in [0, r]$ and
$t \in (0, t_0)$. -/
theorem holderRelShiftGap_bounds {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {K β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg : HolderOnWith K β g (holderBaseBall hn (10 * r))) (hg0 : g 0 = 0)
    {γ : ℝ} (hγ : 2 / (β : ℝ) ≤ γ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ r ∧
      ∀ s ∈ Set.Icc 0 r, ∀ t ∈ Set.Ioo 0 t₀,
        t ^ γ ≤ holderRelShiftGap hn r g s t ∧ holderRelShiftGap hn r g s t ≤ t := by
  have hβ_pos : 0 < (β : ℝ) := NNReal.coe_pos.mpr hβ0
  have hβ_lt1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  have hg_cont : ContinuousOn g (holderBaseBall hn (10 * r)) := hg.continuousOn hβ0
  let t₀ : ℝ := min r (min (1 / 2) (1 / (2 * (1 + (K : ℝ)))))
  have ht₀_pos : 0 < t₀ := lt_min hr (lt_min (by norm_num) (by positivity))
  refine ⟨t₀, ht₀_pos, min_le_left _ _, fun s hs t ht ↦ ?_⟩
  have hs_abs : |s| < 8 * r := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
  have ht_lt_r : t < r := ht.2.trans_le (min_le_left _ _)
  have ht_lt_half : t < 1 / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_K : t < 1 / (2 * (1 + (K : ℝ))) :=
    ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hst_abs : |s + t| < 9 * r := by
    rw [abs_of_nonneg (by linarith [hs.1, ht.1])]
    linarith [hs.2]
  refine ⟨(le_holderRelShiftGap_iff hr hg_cont hg0 hs_abs hst_abs).mpr fun x hx y hy ↦ ?_, ?_⟩
  · have hx_b10 : x ∈ Metric.ball 0 (10 * r) := ball_subset_ball (by linarith) hx.2
    have hy_b10 : y ∈ Metric.ball 0 (10 * r) := ball_subset_ball (by linarith) hy.2
    have hx_eq : imLast hn x = g (realHyperplaneProj hn x) + s := by
      have hmem : x ∈ frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (10 * r) :=
        ⟨hx.1, hx_b10⟩
      rw [frontier_holderGraphDomain_inter_ball hg_cont s] at hmem
      exact hmem.2
    have hy_eq : imLast hn y = g (realHyperplaneProj hn y) + (s + t) := by
      have hmem : y ∈ frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (10 * r) :=
        ⟨hy.1, hy_b10⟩
      rw [frontier_holderGraphDomain_inter_ball hg_cont (s + t)] at hmem
      exact hmem.2
    have hdiff_t : t = (imLast hn y - imLast hn x) +
        (g (realHyperplaneProj hn x) - g (realHyperplaneProj hn y)) := by linarith
    have hg_dist : |g (realHyperplaneProj hn x) - g (realHyperplaneProj hn y)| ≤
        (K : ℝ) * dist x y ^ (β : ℝ) := by
      rw [← Real.dist_eq]
      exact (hg.dist_le (realHyperplaneProj_mem_holderBaseBall hx_b10)
        (realHyperplaneProj_mem_holderBaseBall hy_b10)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (dist_realHyperplaneProj_le hn x y) β.coe_nonneg)
            K.coe_nonneg)
    have ht_le_sum : t ≤ dist x y + (K : ℝ) * dist x y ^ (β : ℝ) := by
      have him_le : imLast hn y - imLast hn x ≤ dist x y := by
        linarith [(abs_le.mp (abs_imLast_sub_le_dist hn y x)).2, dist_comm y x]
      have hg_le : g (realHyperplaneProj hn x) - g (realHyperplaneProj hn y) ≤
          (K : ℝ) * dist x y ^ (β : ℝ) :=
        (le_abs_self _).trans hg_dist
      linarith
    by_contra! hlt_rpow
    have h2_lt : 2 < 2 / (β : ℝ) := by
      rw [lt_div_iff₀ hβ_pos]
      linarith
    have h2_le_γ : 2 ≤ γ := h2_lt.le.trans hγ
    have ht_rpow_le : t ^ γ ≤ t ^ (2 / (β : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (by linarith) hγ
    have ht_rpow_sq : t ^ (2 / (β : ℝ)) ≤ t ^ 2 := by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 (by linarith) h2_lt.le
    have hdist_sq : dist x y < t ^ 2 := hlt_rpow.trans_le (ht_rpow_le.trans ht_rpow_sq)
    have hdist_β : dist x y ^ (β : ℝ) ≤ t ^ 2 := by
      calc dist x y ^ (β : ℝ)
          ≤ (t ^ (2 / (β : ℝ))) ^ (β : ℝ) :=
            Real.rpow_le_rpow dist_nonneg (hlt_rpow.le.trans ht_rpow_le) β.coe_nonneg
        _ = t ^ (2 / (β : ℝ) * (β : ℝ)) := (Real.rpow_mul ht.1.le _ _).symm
        _ = t ^ 2 := by rw [div_mul_cancel₀ 2 hβ_pos.ne', Real.rpow_two]
    have hprod_lt : (1 + (K : ℝ)) * t < 1 / 2 := by
      have hpos : 0 < 2 * (1 + (K : ℝ)) := by positivity
      have := (lt_div_iff₀ hpos).mp ht_K
      linarith
    have hsum_lt : dist x y + (K : ℝ) * dist x y ^ (β : ℝ) < t := by
      have hK_mul : (K : ℝ) * dist x y ^ (β : ℝ) ≤ (K : ℝ) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hdist_β K.coe_nonneg
      nlinarith [ht.1]
    linarith
  · have hx0 := imagNormal_smul_mem_frontier_holderGraphDomain hg_cont hg0 hs_abs (by linarith)
    have hy0 := imagNormal_smul_mem_frontier_holderGraphDomain hg_cont hg0 hst_abs (by linarith)
    refine (holderRelShiftGap_le_dist hx0 hy0).trans_eq ?_
    have hsub : (s : ℂ) • imagNormal hn - ((s + t : ℝ) : ℂ) • imagNormal hn =
        ((-t : ℝ) : ℂ) • imagNormal hn := by
      rw [← sub_smul]
      push_cast
      ring_nf
    rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht.1, norm_imagNormal, mul_one]

/-- **Unshifted Hölder boundary separation.** Under the hypotheses of
`holderRelShiftGap_bounds`, $t^\gamma \le \mathrm{holderShiftGap}(r, g, t) \le t$ for all
sufficiently small $t > 0$. -/
theorem holderShiftGap_bounds {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {K β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg : HolderOnWith K β g (holderBaseBall hn (10 * r))) (hg0 : g 0 = 0)
    {γ : ℝ} (hγ : 2 / (β : ℝ) ≤ γ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ r ∧
      ∀ t ∈ Set.Ioo 0 t₀,
        t ^ γ ≤ holderShiftGap hn r g t ∧ holderShiftGap hn r g t ≤ t := by
  obtain ⟨t₀, ht₀, ht₀r, h⟩ := holderRelShiftGap_bounds hr hβ0 hβ1 hg hg0 hγ
  exact ⟨t₀, ht₀, ht₀r, fun t ht ↦ by
    simpa only [holderRelShiftGap_zero_left] using h 0 ⟨le_rfl, hr.le⟩ t ht⟩

/-- **Lower shifted boundary-distance inequality (`\label{eq:2.9}` uniformly in $s \in [0, r]$).**
For $z \in \Omega_s \cap B(0, 2 r)$ and $t \in (0, r)$,
$d_s(z) + \mathrm{holderRelShiftGap}(r, g, s, t) \le d_{s + t}(z)$. -/
theorem infDist_holderGraphDomain_add_relShiftGap_le {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (hg0 : g 0 = 0) {s t : ℝ} (hs : s ∈ Set.Icc 0 r) (ht : t ∈ Set.Ioo 0 r)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ holderGraphDomain hn r g s ∩ Metric.ball 0 (2 * r)) :
    Metric.infDist z (frontier (holderGraphDomain hn r g s)) + holderRelShiftGap hn r g s t ≤
      Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) := by
  have hz_norm : ‖z‖ < 2 * r := mem_ball_zero_iff.mp hz.2
  have hst_abs : |s + t| < 9 * r := by
    rw [abs_of_nonneg (by linarith [hs.1, ht.1])]
    linarith [hs.2, ht.2]
  have hy0 := imagNormal_smul_mem_frontier_holderGraphDomain hg hg0 hst_abs (by linarith)
  have hfr_ne : (frontier (holderGraphDomain hn r g (s + t))).Nonempty := ⟨_, hy0.1⟩
  have hdt_lt : Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) < 4 * r := by
    refine (Metric.infDist_le_dist_of_mem hy0.1).trans_lt ?_
    have htri : dist z (((s + t : ℝ) : ℂ) • imagNormal hn) ≤
        ‖z‖ + ‖((s + t : ℝ) : ℂ) • imagNormal hn‖ := dist_le_norm_add_norm _ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hs.1, ht.1]), norm_imagNormal, mul_one] at htri
    linarith [hs.2, ht.2]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min ε r
  have hε'_pos : 0 < ε' := lt_min hε hr
  obtain ⟨w, hw_fr, hzw_lt⟩ := (Metric.infDist_lt_iff hfr_ne).mp
    (lt_add_of_pos_right (Metric.infDist z (frontier (holderGraphDomain hn r g (s + t)))) hε'_pos)
  have hzw_5r : dist z w < 5 * r := by linarith [min_le_right ε r]
  have hw_norm : ‖w‖ < 7 * r := by
    have htri : ‖w‖ ≤ ‖z‖ + dist z w := by rw [dist_comm, dist_eq_norm]; exact norm_le_insert' w z
    linarith
  have hw_b9 : w ∈ Metric.ball 0 (9 * r) := mem_ball_zero_iff.mpr (by linarith)
  have hw_b10 : w ∈ Metric.ball 0 (10 * r) := mem_ball_zero_iff.mpr (by linarith)
  have hw_eq : imLast hn w = g (realHyperplaneProj hn w) + (s + t) := by
    have hmem : w ∈ frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (10 * r) :=
      ⟨hw_fr, hw_b10⟩
    rw [frontier_holderGraphDomain_inter_ball hg (s + t)] at hmem
    exact hmem.2
  have hw_not_s : w ∉ holderGraphDomain hn r g s := fun hw_s ↦ by
    have := (mem_holderGraphDomain_iff.mp hw_s).2
    linarith [ht.1]
  let Ωs : Set (EuclideanSpace ℂ (Fin n)) := holderGraphDomain hn r g s
  have hΩs_open : IsOpen Ωs := isOpen_holderGraphDomain hg s
  let seg : ℝ → EuclideanSpace ℂ (Fin n) := fun u ↦ (1 - u) • z + u • w
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | seg u ∈ Ωs}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by
    have hseg0 : seg 0 = z := by simp [seg]
    change seg 0 ∈ Ωs
    rw [hseg0]
    exact hz.1⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ hu ↦ hu.1.2⟩
  let u₀ : ℝ := sSup T
  have hu₀_nn : 0 ≤ u₀ := le_csSup hT_bdd h0T
  have hu₀_le : u₀ ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ hu ↦ hu.1.2
  have hseg_cl : seg u₀ ∈ closure Ωs := mem_closure_iff_nhds.mpr fun W hW ↦ by
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hseg_cont.continuousAt.preimage_mem_nhds hW)
    obtain ⟨u, huT, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (by linarith : u₀ - δ < u₀)
    have hu_le : u ≤ u₀ := le_csSup hT_bdd huT
    refine ⟨seg u, hδW (mem_ball.mpr ?_), huT.2⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hseg_not : seg u₀ ∉ Ωs := fun hmem ↦ by
    have hu₀_lt : u₀ < 1 := lt_of_le_of_ne hu₀_le fun h1 ↦ hw_not_s (by
      have hseg1 : seg 1 = w := by simp [seg]
      rw [← hseg1, ← h1]
      exact hmem)
    obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp (hΩs_open.preimage hseg_cont) u₀ hmem
    let u₁ : ℝ := min (u₀ + δ / 2) 1
    have hu₁_gt : u₀ < u₁ := lt_min (by linarith) hu₀_lt
    have hu₁_ball : u₁ ∈ Metric.ball u₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu₁_gt)]
      linarith [min_le_left (u₀ + δ / 2) 1]
    exact (le_csSup hT_bdd ⟨⟨hu₀_nn.trans hu₁_gt.le, min_le_right _ _⟩, hδΩ hu₁_ball⟩).not_gt
      hu₁_gt
  have hseg_fr : seg u₀ ∈ frontier Ωs := by
    rw [hΩs_open.frontier_eq]
    exact ⟨hseg_cl, hseg_not⟩
  have hseg_b8 : seg u₀ ∈ Metric.ball 0 (8 * r) :=
    convex_ball (0 : EuclideanSpace ℂ (Fin n)) (8 * r)
      (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))
      (sub_nonneg.mpr hu₀_le) hu₀_nn (sub_add_cancel 1 u₀)
  have hdist_add : dist z (seg u₀) + dist (seg u₀) w = dist z w := by
    have h1 : z - seg u₀ = u₀ • (z - w) := by
      dsimp only [seg]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have h2 : seg u₀ - w = (1 - u₀) • (z - w) := by
      dsimp only [seg]
      module
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
      Real.norm_of_nonneg hu₀_nn, Real.norm_of_nonneg (sub_nonneg.mpr hu₀_le)]
    ring
  have hd_le : Metric.infDist z (frontier Ωs) ≤ dist z (seg u₀) :=
    Metric.infDist_le_dist_of_mem hseg_fr
  have hgap_le : holderRelShiftGap hn r g s t ≤ dist (seg u₀) w :=
    holderRelShiftGap_le_dist ⟨hseg_fr, hseg_b8⟩ ⟨hw_fr, hw_b9⟩
  have hε'_le : ε' ≤ ε := min_le_left ε r
  linarith

/-- **Unshifted lower boundary-distance inequality.** For
$z \in \Omega_0 \cap B(0, 2 r)$ and $t \in (0, r)$,
$d_0(z) + \mathrm{holderShiftGap}(r, g, t) \le d_t(z)$. -/
theorem infDist_holderGraphDomain_add_shiftGap_le {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (hg0 : g 0 = 0) {t : ℝ} (ht : t ∈ Set.Ioo 0 r) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ holderGraphDomain hn r g 0 ∩ Metric.ball 0 (2 * r)) :
    Metric.infDist z (frontier (holderGraphDomain hn r g 0)) + holderShiftGap hn r g t ≤
      Metric.infDist z (frontier (holderGraphDomain hn r g t)) := by
  simpa only [holderRelShiftGap_zero_left, zero_add] using
    infDist_holderGraphDomain_add_relShiftGap_le hr hg hg0 ⟨le_rfl, hr.le⟩ ht hz

/-- **Upper shifted boundary-distance inequality (`\label{eq:2.10}` uniformly in $s \in [0, r]$).**
For $z \in \Omega_s \cap B(0, 2 r)$ and $t \in [0, r)$, $d_{s + t}(z) \le d_s(z) + t$. -/
theorem infDist_holderGraphDomain_le_add_shift {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (hg0 : g 0 = 0) {s t : ℝ} (hs : s ∈ Set.Icc 0 r) (ht : t ∈ Set.Ico 0 r)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ holderGraphDomain hn r g s ∩ Metric.ball 0 (2 * r)) :
    Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) ≤
      Metric.infDist z (frontier (holderGraphDomain hn r g s)) + t := by
  have hz_norm : ‖z‖ < 2 * r := mem_ball_zero_iff.mp hz.2
  have hs_abs : |s| < 8 * r := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
  have hx0 := imagNormal_smul_mem_frontier_holderGraphDomain hg hg0 hs_abs (by linarith)
  have hfr_ne : (frontier (holderGraphDomain hn r g s)).Nonempty := ⟨_, hx0.1⟩
  have hds_lt : Metric.infDist z (frontier (holderGraphDomain hn r g s)) < 3 * r := by
    refine (Metric.infDist_le_dist_of_mem hx0.1).trans_lt ?_
    have htri : dist z ((s : ℂ) • imagNormal hn) ≤ ‖z‖ + ‖(s : ℂ) • imagNormal hn‖ :=
      dist_le_norm_add_norm _ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_imagNormal,
      mul_one] at htri
    linarith [hs.2]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min ε r
  have hε'_pos : 0 < ε' := lt_min hε hr
  obtain ⟨z', hz'_fr, hzz'_lt⟩ := (Metric.infDist_lt_iff hfr_ne).mp
    (lt_add_of_pos_right (Metric.infDist z (frontier (holderGraphDomain hn r g s))) hε'_pos)
  have hzz'_4r : dist z z' < 4 * r := by linarith [min_le_right ε r]
  have hz'_norm : ‖z'‖ < 6 * r := by
    have htri : ‖z'‖ ≤ ‖z‖ + dist z z' := by
      rw [dist_comm, dist_eq_norm]; exact norm_le_insert' z' z
    linarith
  have hz'_b10 : z' ∈ Metric.ball 0 (10 * r) := mem_ball_zero_iff.mpr (by linarith)
  have hz'_eq : imLast hn z' = g (realHyperplaneProj hn z') + s := by
    have hmem : z' ∈ frontier (holderGraphDomain hn r g s) ∩ Metric.ball 0 (10 * r) :=
      ⟨hz'_fr, hz'_b10⟩
    rw [frontier_holderGraphDomain_inter_ball hg s] at hmem
    exact hmem.2
  let z't : EuclideanSpace ℂ (Fin n) := z' + (t : ℂ) • imagNormal hn
  have hz't_b10 : z't ∈ Metric.ball 0 (10 * r) := by
    rw [mem_ball_zero_iff]
    have htri : ‖z't‖ ≤ ‖z'‖ + ‖(t : ℂ) • imagNormal hn‖ := norm_add_le _ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_imagNormal,
      mul_one] at htri
    linarith [ht.2]
  have hz't_fr : z't ∈ frontier (holderGraphDomain hn r g (s + t)) := by
    have hmem : z't ∈ frontier (holderGraphDomain hn r g (s + t)) ∩ Metric.ball 0 (10 * r) := by
      rw [frontier_holderGraphDomain_inter_ball hg (s + t)]
      refine ⟨hz't_b10, ?_⟩
      dsimp only [z't]
      rw [imLast_add_imagNormal, realHyperplaneProj_add_imagNormal, hz'_eq, add_assoc]
    exact hmem.1
  have hdist_z't : dist z z't ≤ dist z z' + t := by
    have hsub : dist z' z't = t := by
      have heq : z't - z' = (t : ℂ) • imagNormal hn := add_sub_cancel_left _ _
      rw [dist_comm, dist_eq_norm, heq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1, norm_imagNormal, mul_one]
    exact (dist_triangle z z' z't).trans_eq (by rw [hsub])
  have hdt_le : Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) ≤ dist z z't :=
    Metric.infDist_le_dist_of_mem hz't_fr
  linarith [min_le_left ε r]

/-- **Two-sided shifted boundary-distance power bounds.** Under the hypotheses
of `holderRelShiftGap_bounds`, there exists $t_0 \in (0, r]$ such that
$d_s(z) + t^\gamma \le d_{s + t}(z) \le d_s(z) + t$ for all $s \in [0, r]$, $t \in (0, t_0)$, and
$z \in \Omega_s \cap B(0, 2 r)$. -/
theorem infDist_holderGraphDomain_rpow_bounds {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {K β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg : HolderOnWith K β g (holderBaseBall hn (10 * r))) (hg0 : g 0 = 0)
    {γ : ℝ} (hγ : 2 / (β : ℝ) ≤ γ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ r ∧
      ∀ s ∈ Set.Icc 0 r, ∀ t ∈ Set.Ioo 0 t₀,
        ∀ z ∈ holderGraphDomain hn r g s ∩ Metric.ball 0 (2 * r),
          Metric.infDist z (frontier (holderGraphDomain hn r g s)) + t ^ γ ≤
            Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) ∧
          Metric.infDist z (frontier (holderGraphDomain hn r g (s + t))) ≤
            Metric.infDist z (frontier (holderGraphDomain hn r g s)) + t := by
  have hg_cont : ContinuousOn g (holderBaseBall hn (10 * r)) := hg.continuousOn hβ0
  obtain ⟨t₀, ht₀_pos, ht₀_le, hgap⟩ := holderRelShiftGap_bounds hr hβ0 hβ1 hg hg0 hγ
  refine ⟨t₀, ht₀_pos, ht₀_le, fun s hs t ht z hz ↦ ?_⟩
  have ht_r : t ∈ Set.Ioo 0 r := ⟨ht.1, ht.2.trans_le ht₀_le⟩
  have h1 := (hgap s hs t ht).1
  have h2 := infDist_holderGraphDomain_add_relShiftGap_le hr hg_cont hg0 hs ht_r hz
  have h3 := infDist_holderGraphDomain_le_add_shift hr hg_cont hg0 hs ⟨ht.1.le, ht_r.2⟩ hz
  exact ⟨by linarith, h3⟩

end ShiftedBoundaryDistances

end Papers.arxiv_2402_05047
