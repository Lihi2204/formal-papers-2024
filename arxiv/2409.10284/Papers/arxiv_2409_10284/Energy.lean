module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_10284.TracePoincare

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Cellwise Energy Identities and Boundary Flux Bounds

Formalizes the global cellwise integration-by-parts energy identity, linear-cutoff boundary flux
estimates, and sharp a priori stability estimates for 1D elliptic and singularly perturbed
multi-interface problems (Lemmas 1 and 2 of `appendix.tex`).

## Main declarations

* **Energy identity & boundary flux bounds**: `singular_energy_identity_1d`,
  `abs_eps_leftDerivTrace_le`, `abs_eps_rightDerivTrace_le`, `brokenH2SemiNormSq_le_of_ode`.
* **Repaired Lemma 1 (`\label{lemma1}`)**: `stability_estimate_1d`.
* **Repaired Lemma 2 (`\label{lemma2}`)**: `singular_stability_estimate_1d_homogeneous`,
  `singular_stability_estimate_1d`.

## Source correspondence

* Appendix B.1 (`appendix.tex:75-90`, `\label{lemma1}`): `stability_estimate_1d`.
* Appendix B.3 (`appendix.tex:183-198`, `\label{lemma2}`):
  `singular_stability_estimate_1d_homogeneous` and `singular_stability_estimate_1d`.

Addresses the missing coefficient positivity/boundedness and parameter-dependence hypotheses in
Lemmas 1 and 2 (`appendix.tex:75-90`, `appendix.tex:183-198`) documented in
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284
section EnergyAndStability

private lemma sum_endpoint_pairing_telescope {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) :
    ∑ j : Fin M,
        (rightTrace hx u j * rightDerivTrace hx u j -
          leftTrace hx u j * leftDerivTrace hx u j) =
      rightBdyTrace hx hM u * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ -
        leftBdyTrace hx hM u * leftDerivTrace hx u ⟨0, hM⟩ -
        ∑ i : Fin (M - 1),
          (leftTrace hx u (interiorRightCell i) * leftDerivTrace hx u (interiorRightCell i) -
            rightTrace hx u (interiorLeftCell i) * rightDerivTrace hx u (interiorLeftCell i)) := by
  let L : ℕ → ℝ := fun k ↦
    if hk : k < M then leftTrace hx u ⟨k, hk⟩ * leftDerivTrace hx u ⟨k, hk⟩ else 0
  let R : ℕ → ℝ := fun k ↦
    if hk : k < M then rightTrace hx u ⟨k, hk⟩ * rightDerivTrace hx u ⟨k, hk⟩ else 0
  have hsum_eq : ∑ j : Fin M,
      (rightTrace hx u j * rightDerivTrace hx u j -
        leftTrace hx u j * leftDerivTrace hx u j) =
      ∑ k ∈ Finset.range M, (R k - L k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ R k - L k) M]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [R, L, j.isLt]
  have hsum_jump : ∑ i : Fin (M - 1),
      (leftTrace hx u (interiorRightCell i) * leftDerivTrace hx u (interiorRightCell i) -
        rightTrace hx u (interiorLeftCell i) * rightDerivTrace hx u (interiorLeftCell i)) =
      ∑ k ∈ Finset.range (M - 1), (L (k + 1) - R k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ L (k + 1) - R k) (M - 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < M := by omega
    have hi1 : i.val + 1 < M := by omega
    simp [L, R, hi, hi1, interiorRightCell_def, interiorLeftCell_def]
  rw [hsum_eq, hsum_jump]
  have hsplit : ∑ k ∈ Finset.range M, (R k - L k) =
      (∑ k ∈ Finset.range (M - 1), (R k - L k)) + (R (M - 1) - L (M - 1)) := by
    have hM_eq : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_eq, Finset.sum_range_succ]
  have htele : (∑ k ∈ Finset.range (M - 1), (R k - L k)) +
      (∑ k ∈ Finset.range (M - 1), (L (k + 1) - R k)) = L (M - 1) - L 0 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (M - 1), (R k - L k) + (L (k + 1) - R k) = L (k + 1) - L k :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub L (M - 1)]
  have hL0 : L 0 = leftBdyTrace hx hM u * leftDerivTrace hx u ⟨0, hM⟩ := by
    simp [L, hM, leftBdyTrace_def]
  have hRM : R (M - 1) = rightBdyTrace hx hM u *
      rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
    simp [R, Nat.sub_lt hM Nat.one_pos, rightBdyTrace_def]
  linarith

private lemma intervalIntegrable_of_continuousOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hf.integrableOn_Icc

private lemma intervalIntegral_congr_cellInterval {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (j : Fin M) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (cellInterval x j : Set ℝ)] g) :
    ∫ t in (x j.castSucc)..(x j.succ), f t = ∫ t in (x j.castSucc)..(x j.succ), g t := by
  have hlt := hx.apply_castSucc_lt_succ j
  rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← coe_cellInterval]
  exact integral_congr_ae h

/-- **Global Cellwise Integration-by-Parts Energy Identity** for `-eps u'' + c u = f` on
`BrokenH2 x` with jump data `[u]|_{x_{i+1}} = aJump i`, `[eps u']|_{x_{i+1}} = bJump i`, and
boundary traces `u(a^+) = p₀`, `u(b^-) = q₀`. -/
theorem singular_energy_identity_1d {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    {eps : ℝ} {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    {aJump bJump : Fin (M - 1) → ℝ} {p₀ q₀ : ℝ} {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (hjmp : ∀ i : Fin (M - 1),
      interiorJump hx u i = aJump i ∧ eps * interiorDerivJump hx u i = bJump i)
    (hL : leftBdyTrace hx hM u = p₀) (hR : rightBdyTrace hx hM u = q₀) :
    eps * brokenH1SemiNormSq u +
      ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), c t * cellRep hx u j t ^ 2 =
    (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t) +
      eps * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ -
        p₀ * leftDerivTrace hx u ⟨0, hM⟩) -
      ∑ i : Fin (M - 1),
        (aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
          rightTrace hx u (interiorLeftCell i) * bJump i) := by
  have hcell : ∀ j : Fin M,
      eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 +
        ∫ t in (x j.castSucc)..(x j.succ), c t * cellRep hx u j t ^ 2 =
      (∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t) +
        eps * (rightTrace hx u j * rightDerivTrace hx u j -
          leftTrace hx u j * leftDerivTrace hx u j) := by
    intro j
    have hlt := hx.apply_castSucc_lt_succ j
    have hibp := integral_cellRep_mul_secondDeriv_eq_sub hx u u j
    have hsubIcc : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := cellIcc_subset_Icc hx j
    have hc_int : IntervalIntegrable (fun t ↦ c t * cellRep hx u j t ^ 2)
        volume (x j.castSucc) (x j.succ) :=
      intervalIntegrable_of_continuousOn hlt.le
        ((hcCont.mono hsubIcc).mul ((continuous_cellRep hx u j).pow 2).continuousOn)
    have hf_int : IntervalIntegrable (fun t ↦ f t * cellRep hx u j t)
        volume (x j.castSucc) (x j.succ) := by
      simpa only [mul_comm] using
        (hfInt j).continuousOn_mul (continuous_cellRep hx u j).continuousOn
    have hpair : ∫ t in (x j.castSucc)..(x j.succ),
        (-eps) * (cellRep hx u j t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1) =
        ∫ t in (x j.castSucc)..(x j.succ),
          (f t * cellRep hx u j t - c t * cellRep hx u j t ^ 2) := by
      refine intervalIntegral_congr_cellInterval hx j ?_
      filter_upwards [hpde j, cellRep_ae_eq_value hx u j] with t ht1 ht2
      rw [ht2] at ht1
      linear_combination cellRep hx u j t * ht1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hf_int hc_int] at hpair
    have hcomm : ∫ t in (x j.castSucc)..(x j.succ),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t * cellDerivRep hx u j t =
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
      rw [integral_cell_gradient_sq_eq hx u j]
      refine intervalIntegral_congr_cellInterval hx j ?_
      filter_upwards [cellDerivRep_ae_eq_gradient hx u j] with t ht
      rw [← ht, sq]
    rw [hcomm] at hibp
    linear_combination hpair + eps * hibp
  rw [brokenH1SemiNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_endpoint_pairing_telescope hx hM u, hL, hR]
  have hjump_id : ∀ i : Fin (M - 1),
      eps * (leftTrace hx u (interiorRightCell i) * leftDerivTrace hx u (interiorRightCell i) -
        rightTrace hx u (interiorLeftCell i) * rightDerivTrace hx u (interiorLeftCell i)) =
      aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
        rightTrace hx u (interiorLeftCell i) * bJump i := by
    intro i
    have ha := (hjmp i).1
    have hb := (hjmp i).2
    rw [interiorJump_def] at ha
    rw [interiorDerivJump_def] at hb
    linear_combination (eps * leftDerivTrace hx u (interiorRightCell i)) * ha +
      rightTrace hx u (interiorLeftCell i) * hb
  rw [mul_sub, Finset.mul_sum]
  simp_rw [hjump_id, Finset.sum_add_distrib]
  ring

private lemma cell_linear_cutoff_ibp {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M)
    (α β : ℝ) :
    ∫ t in (x j.castSucc)..(x j.succ),
        (α * t + β) * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 =
      (α * x j.succ + β) * rightDerivTrace hx u j -
        (α * x j.castSucc + β) * leftDerivTrace hx u j -
        α * (rightTrace hx u j - leftTrace hx u j) := by
  have hlt := hx.apply_castSucc_lt_succ j
  let φ : ℝ → ℝ := fun t ↦ α * t + β
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have hφ_deriv : deriv φ = fun _ ↦ α := funext fun t ↦ by
    have hd : HasDerivAt φ α t := by
      convert (((hasDerivAt_id t).const_mul α).add_const β) using 1
      · ext s; dsimp only [φ]; simp
      · ring
    exact hd.deriv
  have hφ_deriv2 : iteratedDeriv 2 φ = fun _ ↦ 0 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hφ_deriv]
    simp
  have hφ_mem : MemLp φ 2 (volume.restrict (Set.Ioo (x j.castSucc) (x j.succ))) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (hφ_cont.continuousOn (s := Set.Icc (x j.castSucc) (x j.succ)))
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have hα_mem : MemLp (fun _ : ℝ ↦ α) 2 (volume.restrict (Set.Ioo (x j.castSucc) (x j.succ))) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_const.continuousOn (s := Set.Icc (x j.castSucc) (x j.succ)))
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have h0_mem : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2
      (volume.restrict (Set.Ioo (x j.castSucc) (x j.succ))) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_const.continuousOn (s := Set.Icc (x j.castSucc) (x j.succ)))
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  obtain ⟨w, hw_val, hw_grad, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn
    (a := x j.castSucc) (b := x j.succ) (p := 2) (u := φ)
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    hφ_mem
    (hα_mem.ae_eq (Eventually.of_forall fun t ↦ (congrFun hφ_deriv t).symm))
    (h0_mem.ae_eq (Eventually.of_forall fun t ↦ (congrFun hφ_deriv2 t).symm))
  let wφ : TauCeti.W1p volume ⟨Set.Ioo (x j.castSucc) (x j.succ), isOpen_Ioo⟩ 2 :=
    TauCeti.Wkp.lowerOrder 1 w
  have hwφ_rep : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      TauCeti.W1p.intervalRepresentativeL hlt wφ (Set.projIcc (x j.castSucc) (x j.succ) hlt.le t) =
        φ t := by
    intro t ht
    let wc : C(Set.Icc (x j.castSucc) (x j.succ), ℝ) := ⟨fun s ↦ φ s.1,
      hφ_cont.continuousOn.domRestrict⟩
    have hae : (TauCeti.W1p.value wφ : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (x j.castSucc) (x j.succ))]
        fun s ↦ wc (Set.projIcc (x j.castSucc) (x j.succ) hlt.le s) := by
      filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      rw [TauCeti.Wkp.value_lowerOrder_one w, hs,
        Set.projIcc_of_mem hlt.le (Set.Ioo_subset_Icc_self hsI)]; rfl
    rw [(TauCeti.W1p.intervalRepresentativeL_eq_iff hlt wφ wc).2 hae,
      Set.projIcc_of_mem hlt.le ht]; rfl
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlt wφ
    (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (u j))
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
  have hL_eq : TauCeti.W1p.intervalRepresentativeL hlt wφ
      ⟨x j.castSucc, Set.left_mem_Icc.2 hlt.le⟩ = φ (x j.castSucc) := by
    simpa [Set.projIcc_of_mem hlt.le (Set.left_mem_Icc.2 hlt.le)] using
      hwφ_rep (x j.castSucc) (Set.left_mem_Icc.2 hlt.le)
  have hR_eq : TauCeti.W1p.intervalRepresentativeL hlt wφ
      ⟨x j.succ, Set.right_mem_Icc.2 hlt.le⟩ = φ (x j.succ) := by
    simpa [Set.projIcc_of_mem hlt.le (Set.right_mem_Icc.2 hlt.le)] using
      hwφ_rep (x j.succ) (Set.right_mem_Icc.2 hlt.le)
  rw [hL_eq, hR_eq, ← TauCeti.Wkp.derivIntervalRepresentativeL_def hlt (u j),
    ← leftDerivTrace_def hx, ← rightDerivTrace_def hx] at hibp
  have h1 : ∫ t in (x j.castSucc)..(x j.succ),
      TauCeti.W1p.intervalRepresentativeL hlt wφ (Set.projIcc (x j.castSucc) (x j.succ) hlt.le t) *
        TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (x j.castSucc) (x j.succ) 2 (u j)) t =
      ∫ t in (x j.castSucc)..(x j.succ),
        φ t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    refine integral_congr_ae ?_
    have hgrad := TauCeti.Wkp.gradient_derivW1pL_ae (a := x j.castSucc) (b := x j.succ) (p := 2)
      (u j)
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hgrad, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [hwφ_rep t (Set.Ioo_subset_Icc_self htI), ht]
  have h2 : ∫ t in (x j.castSucc)..(x j.succ),
      TauCeti.W1p.gradient wφ t *
        TauCeti.Wkp.derivIntervalRepresentativeL hlt (u j)
          (Set.projIcc (x j.castSucc) (x j.succ) hlt.le t) =
      α * (rightTrace hx u j - leftTrace hx u j) := by
    rw [← integral_cell_gradient_eq_sub hx u j, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
    refine integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hw_grad, cellDerivRep_ae_eq_gradient hx u j] with t ht1 ht2
    rw [ht1, hφ_deriv, ← cellDerivRep_def hx, ht2]
  rw [h1, h2] at hibp
  exact hibp

private lemma abs_integral_cutoff_mul_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (j : Fin M)
    {φ g : ℝ → ℝ} (hφ : Continuous φ)
    (hg : IntervalIntegrable g volume (x j.castSucc) (x j.succ))
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume (x j.castSucc) (x j.succ))
    (hφ_bd : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), |φ t| ≤ 1) :
    |∫ t in (x j.castSucc)..(x j.succ), φ t * g t| ≤
      Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), g t ^ 2) := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hw : 0 < cellWidth x j := cellWidth_pos hx j
  have habs1 : |∫ t in (x j.castSucc)..(x j.succ), φ t * g t| ≤
      ∫ t in (x j.castSucc)..(x j.succ), |φ t * g t| :=
    intervalIntegral.abs_integral_le_integral_abs hlt.le
  have hφg : IntervalIntegrable (fun t ↦ φ t * g t) volume (x j.castSucc) (x j.succ) := by
    simpa only [mul_comm] using hg.continuousOn_mul hφ.continuousOn
  have habs2 : ∫ t in (x j.castSucc)..(x j.succ), |φ t * g t| ≤
      ∫ t in (x j.castSucc)..(x j.succ), |g t| := by
    refine intervalIntegral.integral_mono_on hlt.le hφg.abs hg.abs fun t ht ↦ ?_
    rw [abs_mul]
    nlinarith [hφ_bd t ht, abs_nonneg (g t)]
  let I : ℝ := ∫ t in (x j.castSucc)..(x j.succ), |g t|
  let r : ℝ := I / cellWidth x j
  have hquad_nn : 0 ≤ ∫ t in (x j.castSucc)..(x j.succ), (|g t| - r) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  have hquad_eq : ∫ t in (x j.castSucc)..(x j.succ), (|g t| - r) ^ 2 =
      (∫ t in (x j.castSucc)..(x j.succ), g t ^ 2) - 2 * r * I + r ^ 2 * cellWidth x j := by
    have hfun : (fun t ↦ (|g t| - r) ^ 2) =
        fun t ↦ g t ^ 2 - 2 * r * |g t| + r ^ 2 := funext fun t ↦ by rw [← sq_abs (g t)]; ring
    rw [hfun, intervalIntegral.integral_add (hg2.sub (hg.abs.const_mul (2 * r)))
      intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg.abs.const_mul (2 * r)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← cellWidth_def]
    ring
  have hcs : I ^ 2 ≤ cellWidth x j * ∫ t in (x j.castSucc)..(x j.succ), g t ^ 2 := by
    rw [hquad_eq] at hquad_nn
    have hmul := mul_nonneg hw.le hquad_nn
    have hident : cellWidth x j *
        ((∫ t in (x j.castSucc)..(x j.succ), g t ^ 2) - 2 * r * I + r ^ 2 * cellWidth x j) =
        cellWidth x j * (∫ t in (x j.castSucc)..(x j.succ), g t ^ 2) - I ^ 2 := by
      dsimp only [r]; field_simp [hw.ne']; ring
    linarith
  have hsr : I ≤
      Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), g t ^ 2) := by
    rw [← Real.sqrt_mul hw.le]
    exact Real.le_sqrt_of_sq_le hcs
  exact (habs1.trans habs2).trans hsr

/-- **Linear-cutoff boundary flux bound at the left endpoint `x_j^+`**:
for `-eps u_j'' + c u_j = f` on `(x_j, x_{j+1})` with `0 ≤ eps ≤ 1` and `0 ≤ c ≤ cMax`,
`|eps * leftDerivTrace hx u j| ≤ (1 / √w_j) * (√eps * ‖u'_j‖_{L^2}) + √w_j * √(∫ f^2) +
  cMax * √w_j * ‖u_j‖_{L^2}`. -/
theorem abs_eps_leftDerivTrace_le {M : ℕ} {a b cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (j : Fin M) :
    |eps * leftDerivTrace hx u j| ≤
      (1 / Real.sqrt (cellWidth x j)) *
          (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) +
        Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
        cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hw : 0 < cellWidth x j := cellWidth_pos hx j
  have hsubIcc : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := cellIcc_subset_Icc hx j
  have hcMax_nn : 0 ≤ cMax :=
    (hc_nn _ (hsubIcc (Set.left_mem_Icc.2 hlt.le))).trans (hc_le _ (hsubIcc (Set.left_mem_Icc.2
      hlt.le)))
  let α : ℝ := -(1 / cellWidth x j)
  let β : ℝ := x j.succ / cellWidth x j
  let φ : ℝ → ℝ := fun t ↦ α * t + β
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have hφ_left : φ (x j.castSucc) = 1 := by
    dsimp only [φ, α, β]; rw [cellWidth_def]; field_simp [hw.ne']; ring
  have hφ_right : φ (x j.succ) = 0 := by
    dsimp only [φ, α, β]; field_simp [hw.ne']; ring
  have hφ_abs : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), |φ t| ≤ 1 := fun t ht ↦ by
    have hval : φ t = (x j.succ - t) / cellWidth x j := by
      dsimp only [φ, α, β]; field_simp [hw.ne']; ring
    rw [hval, abs_of_nonneg (div_nonneg (sub_nonneg.2 ht.2) hw.le), div_le_one hw, cellWidth_def]
    linarith [ht.1]
  have hibp := cell_linear_cutoff_ibp hx u j α β
  change ∫ t in (x j.castSucc)..(x j.succ), φ t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 =
      φ (x j.succ) * rightDerivTrace hx u j - φ (x j.castSucc) * leftDerivTrace hx u j -
        α * (rightTrace hx u j - leftTrace hx u j) at hibp
  rw [hφ_left, hφ_right] at hibp
  have hc_int : IntervalIntegrable (fun t ↦ φ t * (c t * cellRep hx u j t))
      volume (x j.castSucc) (x j.succ) :=
    intervalIntegrable_of_continuousOn hlt.le
      (hφ_cont.continuousOn.mul
        ((hcCont.mono hsubIcc).mul (continuous_cellRep hx u j).continuousOn))
  have hf_int : IntervalIntegrable (fun t ↦ φ t * f t) volume (x j.castSucc) (x j.succ) := by
    simpa only [mul_comm] using (hfInt j).continuousOn_mul hφ_cont.continuousOn
  have hpde_int : ∫ t in (x j.castSucc)..(x j.succ),
      (-eps) * (φ t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1) =
      ∫ t in (x j.castSucc)..(x j.succ), (φ t * f t - φ t * (c t * cellRep hx u j t)) := by
    refine intervalIntegral_congr_cellInterval hx j ?_
    filter_upwards [hpde j, cellRep_ae_eq_value hx u j] with t ht1 ht2
    rw [ht2] at ht1
    linear_combination φ t * ht1
  rw [intervalIntegral.integral_const_mul, hibp,
    intervalIntegral.integral_sub hf_int hc_int] at hpde_int
  have hexact : eps * leftDerivTrace hx u j =
      (-eps * α) * (rightTrace hx u j - leftTrace hx u j) +
        (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) -
        (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)) := by
    linarith
  have hdiff_bd : |(-eps * α) * (rightTrace hx u j - leftTrace hx u j)| ≤
      (1 / Real.sqrt (cellWidth x j)) *
        (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
    have hftc := integral_cell_gradient_eq_sub hx u j
    have hint_eq : ∫ t in (x j.castSucc)..(x j.succ),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t =
        ∫ t in (x j.castSucc)..(x j.succ), cellDerivRep hx u j t :=
      intervalIntegral_congr_cellInterval hx j (cellDerivRep_ae_eq_gradient hx u j)
    rw [hint_eq] at hftc
    have habs_int : |rightTrace hx u j - leftTrace hx u j| ≤
        Real.sqrt (cellWidth x j) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by
      rw [← hftc]
      have hcs := sq_integral_abs_le hlt.le (continuous_cellDerivRep hx u j)
      rw [← cellWidth_def, cellDerivRep_sq_eq_gradient_sq hx u j] at hcs
      refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
        ((Real.le_sqrt_of_sq_le hcs).trans_eq ?_)
      rw [Real.sqrt_mul hw.le, Real.sqrt_sq (norm_nonneg _)]
    have hcoeff : |-eps * α| = eps / cellWidth x j := by
      have hpos : -eps * α = eps / cellWidth x j := by dsimp only [α]; ring
      rw [hpos, abs_of_nonneg (div_nonneg heps0 hw.le)]
    rw [abs_mul, hcoeff]
    have hsr_le : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps1
    have hsr_w : Real.sqrt (cellWidth x j) ^ 2 = cellWidth x j := Real.sq_sqrt hw.le
    calc (eps / cellWidth x j) * |rightTrace hx u j - leftTrace hx u j|
        ≤ (eps / cellWidth x j) *
            (Real.sqrt (cellWidth x j) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) :=
          mul_le_mul_of_nonneg_left habs_int (div_nonneg heps0 hw.le)
      _ = (Real.sqrt eps / Real.sqrt (cellWidth x j)) *
            (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
          have hsrw_ne : Real.sqrt (cellWidth x j) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
          have heq_w : eps / cellWidth x j * Real.sqrt (cellWidth x j) =
              Real.sqrt eps * Real.sqrt eps / Real.sqrt (cellWidth x j) := by
            rw [Real.mul_self_sqrt heps0]
            calc eps / cellWidth x j * Real.sqrt (cellWidth x j)
                = eps * (Real.sqrt (cellWidth x j) / Real.sqrt (cellWidth x j) ^ 2) := by
                    rw [hsr_w]; ring
              _ = eps / Real.sqrt (cellWidth x j) := by field_simp [hsrw_ne]
          calc (eps / cellWidth x j) *
                (Real.sqrt (cellWidth x j) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖)
              = (eps / cellWidth x j * Real.sqrt (cellWidth x j)) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by ring
            _ = (Real.sqrt eps * Real.sqrt eps / Real.sqrt (cellWidth x j)) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by rw [heq_w]
            _ = (Real.sqrt eps / Real.sqrt (cellWidth x j)) *
                  (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
                    ring
      _ ≤ (1 / Real.sqrt (cellWidth x j)) *
            (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
          gcongr
  have hf_bd := abs_integral_cutoff_mul_le hx j hφ_cont (hfInt j) (hfSqInt j) hφ_abs
  have hc_cell_cont : ContinuousOn (fun t ↦ c t * cellRep hx u j t)
      (Set.Icc (x j.castSucc) (x j.succ)) :=
    (hcCont.mono hsubIcc).mul (continuous_cellRep hx u j).continuousOn
  have hc_bd1 := abs_integral_cutoff_mul_le hx j hφ_cont
    (intervalIntegrable_of_continuousOn hlt.le hc_cell_cont)
    (intervalIntegrable_of_continuousOn hlt.le (hc_cell_cont.pow 2)) hφ_abs
  have hc_int_le : ∫ t in (x j.castSucc)..(x j.succ), (c t * cellRep hx u j t) ^ 2 ≤
      cMax ^ 2 * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by
    rw [← cellRep_sq_eq_value_sq hx u j, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_of_continuousOn hlt.le (hc_cell_cont.pow 2))
      ((((continuous_cellRep hx u j).pow 2).const_mul (cMax ^ 2)).intervalIntegrable _ _) fun
        t ht ↦ ?_
    have hc_t := hc_nn t (hsubIcc ht)
    have hc_m := hc_le t (hsubIcc ht)
    have hsqc : c t ^ 2 ≤ cMax ^ 2 := pow_le_pow_left₀ hc_t hc_m 2
    nlinarith [sq_nonneg (cellRep hx u j t)]
  have hc_bd2 : Real.sqrt (cellWidth x j) *
      Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), (c t * cellRep hx u j t) ^ 2) ≤
      cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ := by
    have hsr := Real.sqrt_le_sqrt hc_int_le
    rw [Real.sqrt_mul (sq_nonneg cMax), Real.sqrt_sq hcMax_nn, Real.sqrt_sq (norm_nonneg _)] at hsr
    nlinarith [Real.sqrt_nonneg (cellWidth x j)]
  rw [hexact]
  have htri : |(-eps * α) * (rightTrace hx u j - leftTrace hx u j) +
      (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) -
      (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t))| ≤
      |(-eps * α) * (rightTrace hx u j - leftTrace hx u j)| +
        |∫ t in (x j.castSucc)..(x j.succ), φ t * f t| +
        |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := by
    calc |(-eps * α) * (rightTrace hx u j - leftTrace hx u j) +
          (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) -
          (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t))|
        ≤ |(-eps * α) * (rightTrace hx u j - leftTrace hx u j) +
            (∫ t in (x j.castSucc)..(x j.succ), φ t * f t)| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := abs_sub _ _
      _ ≤ |(-eps * α) * (rightTrace hx u j - leftTrace hx u j)| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * f t| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := by
          gcongr; exact abs_add_le _ _
  linarith

/-- **Linear-cutoff boundary flux bound at the right endpoint `x_{j+1}^-`**:
for `-eps u_j'' + c u_j = f` on `(x_j, x_{j+1})` with `0 ≤ eps ≤ 1` and `0 ≤ c ≤ cMax`,
`|eps * rightDerivTrace hx u j| ≤ (1 / √w_j) * (√eps * ‖u'_j‖_{L^2}) + √w_j * √(∫ f^2) +
  cMax * √w_j * ‖u_j‖_{L^2}`. -/
theorem abs_eps_rightDerivTrace_le {M : ℕ} {a b cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (j : Fin M) :
    |eps * rightDerivTrace hx u j| ≤
      (1 / Real.sqrt (cellWidth x j)) *
          (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) +
        Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
        cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hw : 0 < cellWidth x j := cellWidth_pos hx j
  have hsubIcc : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := cellIcc_subset_Icc hx j
  have hcMax_nn : 0 ≤ cMax :=
    (hc_nn _ (hsubIcc (Set.left_mem_Icc.2 hlt.le))).trans (hc_le _ (hsubIcc (Set.left_mem_Icc.2
      hlt.le)))
  let α : ℝ := 1 / cellWidth x j
  let β : ℝ := -(x j.castSucc / cellWidth x j)
  let φ : ℝ → ℝ := fun t ↦ α * t + β
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have hφ_left : φ (x j.castSucc) = 0 := by
    dsimp only [φ, α, β]; field_simp [hw.ne']; ring
  have hφ_right : φ (x j.succ) = 1 := by
    dsimp only [φ, α, β]; rw [cellWidth_def]; field_simp [hw.ne']; ring
  have hφ_abs : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ), |φ t| ≤ 1 := fun t ht ↦ by
    have hval : φ t = (t - x j.castSucc) / cellWidth x j := by
      dsimp only [φ, α, β]; field_simp [hw.ne']; ring
    rw [hval, abs_of_nonneg (div_nonneg (sub_nonneg.2 ht.1) hw.le), div_le_one hw, cellWidth_def]
    linarith [ht.2]
  have hibp := cell_linear_cutoff_ibp hx u j α β
  change ∫ t in (x j.castSucc)..(x j.succ), φ t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 =
      φ (x j.succ) * rightDerivTrace hx u j - φ (x j.castSucc) * leftDerivTrace hx u j -
        α * (rightTrace hx u j - leftTrace hx u j) at hibp
  rw [hφ_left, hφ_right] at hibp
  have hc_int : IntervalIntegrable (fun t ↦ φ t * (c t * cellRep hx u j t))
      volume (x j.castSucc) (x j.succ) :=
    intervalIntegrable_of_continuousOn hlt.le
      (hφ_cont.continuousOn.mul
        ((hcCont.mono hsubIcc).mul (continuous_cellRep hx u j).continuousOn))
  have hf_int : IntervalIntegrable (fun t ↦ φ t * f t) volume (x j.castSucc) (x j.succ) := by
    simpa only [mul_comm] using (hfInt j).continuousOn_mul hφ_cont.continuousOn
  have hpde_int : ∫ t in (x j.castSucc)..(x j.succ),
      (-eps) * (φ t * TauCeti.Wkp.iteratedGradient 1 (u j) t 1) =
      ∫ t in (x j.castSucc)..(x j.succ), (φ t * f t - φ t * (c t * cellRep hx u j t)) := by
    refine intervalIntegral_congr_cellInterval hx j ?_
    filter_upwards [hpde j, cellRep_ae_eq_value hx u j] with t ht1 ht2
    rw [ht2] at ht1
    linear_combination φ t * ht1
  rw [intervalIntegral.integral_const_mul, hibp,
    intervalIntegral.integral_sub hf_int hc_int] at hpde_int
  have hexact : eps * rightDerivTrace hx u j =
      (eps * α) * (rightTrace hx u j - leftTrace hx u j) -
        (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) +
        (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)) := by
    linarith
  have hdiff_bd : |(eps * α) * (rightTrace hx u j - leftTrace hx u j)| ≤
      (1 / Real.sqrt (cellWidth x j)) *
        (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
    have hftc := integral_cell_gradient_eq_sub hx u j
    have hint_eq : ∫ t in (x j.castSucc)..(x j.succ),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t =
        ∫ t in (x j.castSucc)..(x j.succ), cellDerivRep hx u j t :=
      intervalIntegral_congr_cellInterval hx j (cellDerivRep_ae_eq_gradient hx u j)
    rw [hint_eq] at hftc
    have habs_int : |rightTrace hx u j - leftTrace hx u j| ≤
        Real.sqrt (cellWidth x j) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by
      rw [← hftc]
      have hcs := sq_integral_abs_le hlt.le (continuous_cellDerivRep hx u j)
      rw [← cellWidth_def, cellDerivRep_sq_eq_gradient_sq hx u j] at hcs
      refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
        ((Real.le_sqrt_of_sq_le hcs).trans_eq ?_)
      rw [Real.sqrt_mul hw.le, Real.sqrt_sq (norm_nonneg _)]
    have hcoeff : |eps * α| = eps / cellWidth x j := by
      have hpos : eps * α = eps / cellWidth x j := by dsimp only [α]; ring
      rw [hpos, abs_of_nonneg (div_nonneg heps0 hw.le)]
    rw [abs_mul, hcoeff]
    have hsr_le : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps1
    have hsr_w : Real.sqrt (cellWidth x j) ^ 2 = cellWidth x j := Real.sq_sqrt hw.le
    calc (eps / cellWidth x j) * |rightTrace hx u j - leftTrace hx u j|
        ≤ (eps / cellWidth x j) *
            (Real.sqrt (cellWidth x j) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) :=
          mul_le_mul_of_nonneg_left habs_int (div_nonneg heps0 hw.le)
      _ = (Real.sqrt eps / Real.sqrt (cellWidth x j)) *
            (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
          have hsrw_ne : Real.sqrt (cellWidth x j) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
          have heq_w : eps / cellWidth x j * Real.sqrt (cellWidth x j) =
              Real.sqrt eps * Real.sqrt eps / Real.sqrt (cellWidth x j) := by
            rw [Real.mul_self_sqrt heps0]
            calc eps / cellWidth x j * Real.sqrt (cellWidth x j)
                = eps * (Real.sqrt (cellWidth x j) / Real.sqrt (cellWidth x j) ^ 2) := by
                    rw [hsr_w]; ring
              _ = eps / Real.sqrt (cellWidth x j) := by field_simp [hsrw_ne]
          calc (eps / cellWidth x j) *
                (Real.sqrt (cellWidth x j) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖)
              = (eps / cellWidth x j * Real.sqrt (cellWidth x j)) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by ring
            _ = (Real.sqrt eps * Real.sqrt eps / Real.sqrt (cellWidth x j)) *
                  ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ := by rw [heq_w]
            _ = (Real.sqrt eps / Real.sqrt (cellWidth x j)) *
                  (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
                    ring
      _ ≤ (1 / Real.sqrt (cellWidth x j)) *
            (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) := by
          gcongr
  have hf_bd := abs_integral_cutoff_mul_le hx j hφ_cont (hfInt j) (hfSqInt j) hφ_abs
  have hc_cell_cont : ContinuousOn (fun t ↦ c t * cellRep hx u j t)
      (Set.Icc (x j.castSucc) (x j.succ)) :=
    (hcCont.mono hsubIcc).mul (continuous_cellRep hx u j).continuousOn
  have hc_bd1 := abs_integral_cutoff_mul_le hx j hφ_cont
    (intervalIntegrable_of_continuousOn hlt.le hc_cell_cont)
    (intervalIntegrable_of_continuousOn hlt.le (hc_cell_cont.pow 2)) hφ_abs
  have hc_int_le : ∫ t in (x j.castSucc)..(x j.succ), (c t * cellRep hx u j t) ^ 2 ≤
      cMax ^ 2 * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by
    rw [← cellRep_sq_eq_value_sq hx u j, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_of_continuousOn hlt.le (hc_cell_cont.pow 2))
      ((((continuous_cellRep hx u j).pow 2).const_mul (cMax ^ 2)).intervalIntegrable _ _) fun
        t ht ↦ ?_
    have hc_t := hc_nn t (hsubIcc ht)
    have hc_m := hc_le t (hsubIcc ht)
    have hsqc : c t ^ 2 ≤ cMax ^ 2 := pow_le_pow_left₀ hc_t hc_m 2
    nlinarith [sq_nonneg (cellRep hx u j t)]
  have hc_bd2 : Real.sqrt (cellWidth x j) *
      Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), (c t * cellRep hx u j t) ^ 2) ≤
      cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ := by
    have hsr := Real.sqrt_le_sqrt hc_int_le
    rw [Real.sqrt_mul (sq_nonneg cMax), Real.sqrt_sq hcMax_nn, Real.sqrt_sq (norm_nonneg _)] at hsr
    nlinarith [Real.sqrt_nonneg (cellWidth x j)]
  rw [hexact]
  have htri : |(eps * α) * (rightTrace hx u j - leftTrace hx u j) -
      (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) +
      (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t))| ≤
      |(eps * α) * (rightTrace hx u j - leftTrace hx u j)| +
        |∫ t in (x j.castSucc)..(x j.succ), φ t * f t| +
        |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := by
    calc |(eps * α) * (rightTrace hx u j - leftTrace hx u j) -
          (∫ t in (x j.castSucc)..(x j.succ), φ t * f t) +
          (∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t))|
        ≤ |(eps * α) * (rightTrace hx u j - leftTrace hx u j) -
            (∫ t in (x j.castSucc)..(x j.succ), φ t * f t)| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := abs_add_le _ _
      _ ≤ |(eps * α) * (rightTrace hx u j - leftTrace hx u j)| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * f t| +
            |∫ t in (x j.castSucc)..(x j.succ), φ t * (c t * cellRep hx u j t)| := by
          gcongr; exact abs_sub _ _
  linarith

/-- Broken $H^2$ seminorm bound from the ODE `-u'' + c u = f` when `0 ≤ c(t) ≤ cMax`. -/
theorem brokenH2SemiNormSq_le_of_ode {M : ℕ} {a b cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    {c f : ℝ → ℝ} (_hcCont : ContinuousOn c (Set.Icc a b))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) +
        c t * TauCeti.Wkp.value 2 (u j) t = f t) :
    brokenH2SemiNormSq u ≤
      2 * cMax ^ 2 * brokenL2NormSq u +
        2 * ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := by
  rw [brokenH2SemiNormSq_def, brokenL2NormSq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ j
  have hsubIcc : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := cellIcc_subset_Icc hx j
  have hi1 : IntervalIntegrable (fun t ↦ 2 * cMax ^ 2 * cellRep hx u j t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (((continuous_cellRep hx u j).pow 2).const_mul (2 * cMax ^ 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ 2 * f t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (hfSqInt j).const_mul 2
  rw [norm_iteratedGradient_one_sq_eq_integral hx u j, ← cellRep_sq_eq_value_sq hx u j,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi1 hi2]
  rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
  refine integral_mono_ae ?_ ?_ ?_
  · have h2 : IntegrableOn (fun t ↦ (TauCeti.Wkp.iteratedGradient 1 (u j) t 1) ^ 2)
        (Set.Ioc (x j.castSucc) (x j.succ)) volume := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc, ← coe_cellInterval]
      have hmem := (MeasureTheory.Lp.memLp
        (TauCeti.Wkp.iteratedGradient 1 (u j))).integrable_norm_rpow (by norm_num) (by norm_num)
      have hclm : ∀ L : ℝ →L[ℝ] ℝ, ‖L‖ = |L 1| := fun L ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg (L 1)) fun v ↦ ?_
          have hv : L v = v * L 1 := by
            simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ℝ)
          rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        · simpa only [Real.norm_eq_abs, norm_one, mul_one] using L.le_opNorm (1 : ℝ)
      refine hmem.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofNat, Real.rpow_two, hclm, sq_abs]
    exact h2
  · exact (hi1.add hi2).1
  · have hrestrict : volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) =
        volume.restrict (cellInterval x j : Set ℝ) := by
      rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
    rw [hrestrict]
    filter_upwards [hpde j, cellRep_ae_eq_value hx u j,
      ae_restrict_mem (by rw [coe_cellInterval]; exact measurableSet_Ioo)] with t ht1 ht2 htI
    rw [ht2] at ht1
    have hct : c t ^ 2 ≤ cMax ^ 2 :=
      pow_le_pow_left₀ (hc_nn t (hsubIcc (Set.Ioo_subset_Icc_self htI)))
        (hc_le t (hsubIcc (Set.Ioo_subset_Icc_self htI))) 2
    have hquad : (TauCeti.Wkp.iteratedGradient 1 (u j) t 1) ^ 2 ≤
        2 * (c t * cellRep hx u j t) ^ 2 + 2 * f t ^ 2 := by
      have hid : TauCeti.Wkp.iteratedGradient 1 (u j) t 1 = c t * cellRep hx u j t - f t := by
        linarith
      rw [hid]
      nlinarith [sq_nonneg (c t * cellRep hx u j t + f t)]
    nlinarith [sq_nonneg (cellRep hx u j t)]

/-- Cellwise squared flux bound `(eps * u'_j(x_j^+))^2, (eps * u'_j(x_{j+1}^-))^2 ≤
Kflx * (W + Srhs)` derived from the ODE `-eps u_j'' + c u_j = f`. -/
theorem flux_sq_le_of_ode {M : ℕ} {a b cMax wMin eps W Srhs : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hwMin_pos : 0 < wMin) (hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j)
    (hW_nn : 0 ≤ W) (hSrhs_nn : 0 ≤ Srhs)
    {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (j : Fin M)
    (hv_le : ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ W)
    (hg_le : eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤ W)
    (hf_le : ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Srhs) :
    (eps * leftDerivTrace hx u j) ^ 2 ≤
      (3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1)) * (W + Srhs) ∧
    (eps * rightDerivTrace hx u j) ^ 2 ≤
      (3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1)) * (W + Srhs) := by
  have hba : 0 < b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.sum_pos (fun k _ ↦ cellWidth_pos hx k) ⟨j, Finset.mem_univ _⟩
  have hL_bd := abs_eps_leftDerivTrace_le hx heps0 heps1 hcCont hfInt hfSqInt hc_nn hc_le hpde j
  have hR_bd := abs_eps_rightDerivTrace_le hx heps0 heps1 hcCont hfInt hfSqInt hc_nn hc_le hpde j
  have hw_j := cellWidth_pos hx j
  have hw_le : cellWidth x j ≤ b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.single_le_sum (fun k _ ↦ (cellWidth_pos hx k).le) (Finset.mem_univ j)
  have hf_int_nn : 0 ≤ ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 :=
    intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hsq_bound : ∀ z : ℝ,
      |z| ≤ (1 / Real.sqrt (cellWidth x j)) *
          (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) +
        Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
        cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ →
      z ^ 2 ≤ (3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1)) * (W + Srhs) := by
    intro z hz
    have hz2 : z ^ 2 ≤
        ((1 / Real.sqrt (cellWidth x j)) *
            (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) +
          Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
          cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖) ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    have h1 : ((1 / Real.sqrt (cellWidth x j)) *
        (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖)) ^ 2 ≤
        (1 / wMin) * W := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hw_j.le, Real.sq_sqrt heps0]
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one hwMin_pos (hwMin_le j)) hg_le
        (by positivity) (by positivity)
    have h2 : (Real.sqrt (cellWidth x j) *
        Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)) ^ 2 ≤ (b - a) * Srhs := by
      rw [mul_pow, Real.sq_sqrt hw_j.le, Real.sq_sqrt hf_int_nn]
      exact mul_le_mul hw_le hf_le hf_int_nn hba.le
    have h3 : (cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖) ^ 2 ≤
        cMax ^ 2 * (b - a) * W := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hw_j.le]
      have hwv : cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ (b - a) * W :=
        mul_le_mul hw_le hv_le (sq_nonneg _) hba.le
      calc cMax ^ 2 * cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2
          = cMax ^ 2 * (cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) := by ring
        _ ≤ cMax ^ 2 * ((b - a) * W) := mul_le_mul_of_nonneg_left hwv (sq_nonneg cMax)
        _ = cMax ^ 2 * (b - a) * W := by ring
    let A := (1 / Real.sqrt (cellWidth x j)) *
      (Real.sqrt eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖)
    let B := Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)
    let D := cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖
    have h3sq : (A + B + D) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + D ^ 2) := by
      have hnonneg : 0 ≤ (A - B) ^ 2 + (A - D) ^ 2 + (B - D) ^ 2 := by positivity
      have hid : 3 * (A ^ 2 + B ^ 2 + D ^ 2) - (A + B + D) ^ 2 =
          (A - B) ^ 2 + (A - D) ^ 2 + (B - D) ^ 2 := by ring
      linarith
    have hextra : 0 ≤ (1 / wMin + cMax ^ 2 * (b - a)) * Srhs +
        ((b - a) + 1) * W + Srhs := by positivity
    calc z ^ 2 ≤ (A + B + D) ^ 2 := hz2
      _ ≤ 3 * (A ^ 2 + B ^ 2 + D ^ 2) := h3sq
      _ ≤ 3 * ((1 / wMin) * W + (b - a) * Srhs + cMax ^ 2 * (b - a) * W) := by linarith
      _ ≤ (3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1)) * (W + Srhs) := by
          have hid : (3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1)) * (W + Srhs) =
              3 * ((1 / wMin) * W + (b - a) * Srhs + cMax ^ 2 * (b - a) * W) +
                3 * ((1 / wMin + cMax ^ 2 * (b - a)) * Srhs +
                  ((b - a) + 1) * W + Srhs) := by ring
          linarith
  exact ⟨hsq_bound _ hL_bd, hsq_bound _ hR_bd⟩

/-- Coercive lower bound `c₀ * ‖u‖_{0,*}^2 ≤ ∑_j ∫ c(t) u_j(t)^2 dt` when `c₀ ≤ c(t)`. -/
theorem integral_c_cellRep_sq_ge {M : ℕ} {a b c₀ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (u : BrokenH2 x) :
    c₀ * brokenL2NormSq u ≤
      ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), c t * cellRep hx u j t ^ 2 := by
  rw [brokenL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ j
  have hsub := cellIcc_subset_Icc hx j
  rw [← cellRep_sq_eq_value_sq hx u j, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hlt.le
    (((continuous_cellRep hx u j).pow 2).const_mul c₀ |>.intervalIntegrable _ _)
    (intervalIntegrable_of_continuousOn hlt.le
      ((hcCont.mono hsub).mul ((continuous_cellRep hx u j).pow 2).continuousOn))
    fun t ht ↦ mul_le_mul_of_nonneg_right (hc_pos t (hsub ht)) (sq_nonneg _)

/-- Young-inequality pairing bound `∑_j ∫ f u_j ≤ γ ‖u‖_{0,*}^2 + (1 / (4γ)) ∑_j ∫ f^2`. -/
theorem integral_f_mul_cellRep_le {M : ℕ} {a b γ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    {f : ℝ → ℝ}
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hγ : 0 < γ) (u : BrokenH2 x) :
    ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t ≤
      γ * brokenL2NormSq u +
        (1 / (4 * γ)) * ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := by
  rw [brokenL2NormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlt := hx.apply_castSucc_lt_succ j
  have hi1 : IntervalIntegrable (fun t ↦ γ * cellRep hx u j t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    ((continuous_cellRep hx u j).pow 2).const_mul γ |>.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ (1 / (4 * γ)) * f t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (hfSqInt j).const_mul (1 / (4 * γ))
  have hf_cell : IntervalIntegrable (fun t ↦ f t * cellRep hx u j t)
      volume (x j.castSucc) (x j.succ) := by
    simpa only [mul_comm] using
      (hfInt j).continuousOn_mul (continuous_cellRep hx u j).continuousOn
  rw [← cellRep_sq_eq_value_sq hx u j, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_mono_on hlt.le hf_cell
    (hi1.add hi2) fun t _ ↦ ?_
  have hy := sq_nonneg (f t - 2 * γ * cellRep hx u j t)
  have h4 : 4 * γ * (γ * cellRep hx u j t ^ 2 + (1 / (4 * γ)) * f t ^ 2 -
      f t * cellRep hx u j t) = (f t - 2 * γ * cellRep hx u j t) ^ 2 := by
    field_simp [hγ.ne']; ring
  nlinarith

end EnergyAndStability

end Papers.arxiv_2409_10284

end
