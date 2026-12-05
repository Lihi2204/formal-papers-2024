module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07752.SyncBridge

/-!
# Positive-Delay One-Step Contraction and Perturbation Estimates (Section 3.3)

This module formalizes the one-step backward-profile, coordinate-contraction, activator
perturbation, and trajectory/finite-dimensional step estimates used in Proposition 3.1(ii)
(`MAINRES` (ii)) of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the
stability of cluster periodic orbits in populations of degrade-and-fire oscillators with common
activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.bwdLinearProfile_bounds_and_lip`: box invariance and uniform
  `β * A_max`-Lipschitz bound for `bwdLinearProfile`.
* `Papers.arxiv_2405_07752.coord_contraction_pos_delay`: positive-delay geometric contraction
  of the repressor deviations `‖x'‖_{N-1}`.
* `Papers.arxiv_2405_07752.activator_perturb_pos_delay`: Lipschitz perturbation estimate
  `|F_N(x, A)_A - F₁(A)| ≤ K_A ‖x‖_{N-1}`.
* `Papers.arxiv_2405_07752.returnMapTraj_step_eq_finDim`: single-step agreement of
  `returnMapIter` with `finDimReturnMap` and `bwdLinearProfile`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Positive-Delay Single-Step Contraction and Perturbation Estimates -/

theorem bwdLinearProfile_bounds_and_lip {R β ν τ A : ℝ} {N : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    (hτ : 0 ≤ τ) (hτR4 : τ < R / 4) {x : Fin N → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hm_le : meanConc x ≤ R / 4)
    (hA_lo : syncAFP R β ν 0 / 2 ≤ A)
    (hA_hi : A ≤ aMax R β ν - (aMax R β ν - syncAFP R β ν 0) / 2)
    (hτ1 : τ * (R / 4 + τ) ≤ syncAFP R β ν 0 / 4)
    (hτ2 : (aMax R β ν - (aMax R β ν - syncAFP R β ν 0) / 2) * Real.exp (β * τ) ≤ aMax R β ν) :
    bwdThreshold β τ x ≤ A ∧
      (∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν)) ∧
      LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩
        (bwdLinearProfile β x A) (Icc (-τ) 0) ∧
      |bwdLinearProfile β x A (-τ) - A| ≤
        aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) := by
  have hcond0 : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  have hcFP_pos : 0 < syncAFP R β ν 0 := syncAFP_pos hβ hν le_rfl hR hcond0
  have hcFP_lt : syncAFP R β ν 0 < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcond0
  have hm_nn : 0 ≤ meanConc x := meanConc_nonneg hx_nn
  let g : ℝ → ℝ := fun u ↦ Real.exp (-β * u) * (meanConc x + u)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int : ∀ t : ℝ, 0 ≤ t → t ≤ τ →
      0 ≤ ∫ u in (0 : ℝ)..t, g u ∧ ∫ u in (0 : ℝ)..t, g u ≤ t * (R / 4 + τ) := fun t ht0 htτ ↦
    ⟨intervalIntegral.integral_nonneg ht0 fun u hu ↦ mul_nonneg (Real.exp_nonneg _)
        (by linarith [hu.1]), by
      simpa [sub_zero, smul_eq_mul] using intervalIntegral.integral_mono_on ht0
        (hg_cont.intervalIntegrable 0 t) (intervalIntegrable_const (μ := volume))
        fun u hu ↦ (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
          (by linarith [hu.2]) (by linarith [hu.1]) zero_le_one).trans_eq (one_mul _)⟩
  have hthr : bwdThreshold β τ x ≤ A := by
    rw [bwdThreshold_def]; exact (hg_int τ hτ le_rfl).2.trans (hτ1.trans (by linarith))
  have hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν) := by
    intro s hs; let t := -s
    have ht : 0 ≤ t ∧ t ≤ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show s = -t by dsimp [t]; ring, bwdLinearProfile_neg_eq]
    have hi := hg_int t ht.1 ht.2
    have hit_le : ∫ u in (0 : ℝ)..t, g u ≤ syncAFP R β ν 0 / 4 :=
      hi.2.trans ((mul_le_mul_of_nonneg_right ht.2 (by linarith)).trans hτ1)
    refine ⟨mul_nonneg (by linarith) (Real.exp_nonneg _), ?_⟩
    calc (A - ∫ u in (0 : ℝ)..t, g u) * Real.exp (β * t)
        ≤ (aMax R β ν - (aMax R β ν - syncAFP R β ν 0) / 2) * Real.exp (β * τ) :=
          mul_le_mul (by linarith [hi.1])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hβ.le))
            (Real.exp_nonneg _) (by linarith [hcFP_pos])
      _ ≤ aMax R β ν := hτ2
  have hbwd_lip : LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩
      (bwdLinearProfile β x A) (Icc (-τ) 0) := by
    rw [show bwdLinearProfile β x A = fun u ↦ phiFlow β (fun v ↦ meanConc x - v) u A from
      funext (bwdLinearProfile_def β x A)]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun s ↦ (meanConc x - s) - β * phiFlow β (fun v ↦ meanConc x - v) s A)
      (convex_Icc (-τ) 0) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have hint : IntervalIntegrable (fun u ↦ Real.exp (β * u) * (meanConc x - u)) volume 0 s :=
        (by fun_prop : Continuous fun u ↦ Real.exp (β * u) * (meanConc x - u)).intervalIntegrable
          0 s
      exact (hasDerivAt_phiFlow_of_continuousOn hint isOpen_univ (mem_univ s)
        (continuous_const.sub continuous_id).continuousOn).hasDerivWithinAt
    · change ‖(meanConc x - s) - β * phiFlow β (fun v ↦ meanConc x - v) s A‖ ≤ β * aMax R β ν
      rw [← bwdLinearProfile_def]
      have hm_ub : meanConc x - s ≤ β * aMax R β ν := by
        have hid := add_mul_aMax_eq (R := R) hνβ
        linarith [hs.1, mul_nonneg hν.le (aMax_pos hR hνβ).le]
      have hb_mem := hbwd_Q s hs
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [hs.2, hb_mem.2], by nlinarith [hs.2, hb_mem.1]⟩
  have hdiff : |bwdLinearProfile β x A (-τ) - A| ≤
      aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) := by
    rw [bwdLinearProfile_neg_eq, show (A - ∫ u in (0 : ℝ)..τ, g u) * Real.exp (β * τ) - A =
        A * (Real.exp (β * τ) - 1) - (∫ u in (0 : ℝ)..τ, g u) * Real.exp (β * τ) by ring]
    have hi := hg_int τ hτ le_rfl
    have he1 : 0 ≤ Real.exp (β * τ) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le hτ))
    have h1 : |A * (Real.exp (β * τ) - 1)| ≤ aMax R β ν * (Real.exp (β * τ) - 1) := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [hcFP_pos, hA_lo]) he1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hcFP_lt, hA_hi]) he1
    have h2 : |(∫ u in (0 : ℝ)..τ, g u) * Real.exp (β * τ)| ≤
        τ * (R / 4 + τ) * Real.exp (β * τ) := by
      rw [abs_of_nonneg (mul_nonneg hi.1 (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_right hi.2 (Real.exp_nonneg _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  exact ⟨hthr, hbwd_Q, hbwd_lip, hdiff⟩

theorem coord_contraction_pos_delay {R β ν τ A : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondO : condOrder R β ν)
    (hτ : 0 < τ) (hτR4 : τ < R / 4) {x : Fin N → ℝ}
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (hx_nn : ∀ i, 0 ≤ x i)
    (hrx_tau : prefixSupNorm (N - 1) (Nat.sub_le N 1) x < τ)
    (hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν))
    (hbwd_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcondO)).le⟩
      (bwdLinearProfile β x A) (Icc (-τ) 0))
    (hB_near : 1 - ν * (β * bwdLinearProfile β x A (-τ) - τ) ≤
      (1 + (1 - ν * β * syncAFP R β ν 0)) / 2)
    (hrx_small : ν * (1 + (R / (2 * β) + 1 / β ^ 2 + aMax R β ν) * β ^ 2 / 2) *
      prefixSupNorm (N - 1) (Nat.sub_le N 1) x ≤ (1 - (1 - ν * β * syncAFP R β ν 0)) / 4) :
    let r_x := prefixSupNorm (N - 1) (Nat.sub_le N 1) x
    let γ₁ := (3 + (1 - ν * β * syncAFP R β ν 0)) / 4
    finDimReturnMapX R β ν τ x A ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
      (∀ i, 0 ≤ finDimReturnMapX R β ν τ x A i) ∧
      prefixSupNorm (N - 1) (Nat.sub_le N 1) (finDimReturnMapX R β ν τ x A) ≤ γ₁ * r_x := by
  intro r_x γ₁
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcondO
  have ha_pos := aMax_pos hR hνβ; have hcond_lt := condOrder_mul_aMax_lt_one hR hβ hcondO
  obtain ⟨hxi_le, _, _, hm_le⟩ := le_prefixSupNorm_of_last_zero hN hx_last hx_nn
  let B := bwdLinearProfile β x A (-τ); have hB_mem := hbwd_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
  have hγ₁_nn : 0 ≤ γ₁ := by
    have hlt := syncAFP_lt_aMax hβ hν le_rfl hR ((condSync_zero R β ν).mpr ⟨hR, hνβ⟩)
    have h1 : ν * β * syncAFP R β ν 0 ≤ ν * (β * aMax R β ν) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by simpa [aMax_def] using hlt.le) hβ.le) hν.le
    dsimp [γ₁]; linarith
  have hlast : finDimReturnMapX R β ν τ x A ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    rw [finDimReturnMapX_of_le_tau R β ν τ x A (i := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
      (by rw [hx_last]; exact hτ.le), hx_last]; simp
  have hnn : ∀ i : Fin N, 0 ≤ finDimReturnMapX R β ν τ x A i := fun i ↦ by
    rw [finDimReturnMapX_of_le_tau R β ν τ x A (i := i) ((hxi_le i).trans hrx_tau.le)]
    have hd := hbwd_lip.dist_le_mul (x i - τ)
      ⟨by linarith [hx_nn i], by linarith [hxi_le i, hrx_tau]⟩
      (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
    rw [Real.dist_eq, Real.dist_eq, show (x i - τ) - (-τ) = x i by ring,
      abs_of_nonneg (hx_nn i)] at hd
    change |bwdLinearProfile β x A (x i - τ) - bwdLinearProfile β x A (-τ)| ≤
      (β * aMax R β ν) * x i at hd
    nlinarith [(abs_le.mp hd).1, hx_nn i, hcond_lt]
  have hle_γ : ∀ i : Fin N, finDimReturnMapX R β ν τ x A i ≤ γ₁ * r_x := fun i ↦ by
    rw [finDimReturnMapX_of_le_tau R β ν τ x A (i := i) ((hxi_le i).trans hrx_tau.le)]
    have hc : Continuous (fun u : ℝ ↦ Real.exp (β * u) * (meanConc x - u)) := by fun_prop
    have hflow := phiFlow_add (β := β) (m := fun u ↦ meanConc x - u) (t₁ := -τ) (t₂ := x i) A
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [show -τ + x i = x i - τ by ring,
      show (fun s : ℝ ↦ meanConc x - (-τ + s)) = fun s ↦ (meanConc x + τ) - s from
        funext fun s ↦ by ring, ← bwdLinearProfile_def, ← bwdLinearProfile_def,
      phiFlow_affine hβ.ne'] at hflow
    let D : ℝ := (meanConc x + τ) / β + 1 / β ^ 2 - B; let u : ℝ := β * x i
    have hexp_err : |1 - Real.exp (-u) - u| ≤ u ^ 2 / 2 := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 := exp_neg_le_one_sub_add_sq (mul_nonneg hβ.le (hx_nn i))
      rw [show -(u) = -u by ring] at h2; rw [abs_le]; constructor <;> linarith
    have halg : x i + ν * (bwdLinearProfile β x A (x i - τ) - B) =
        x i * (1 - ν * (β * B - τ)) + ν * meanConc x * x i +
          ν * D * (1 - Real.exp (-u) - u) := by
      rw [hflow]; dsimp [D, B, u]; field_simp [hβ.ne']; ring
    have hD_abs : |D| ≤ R / (2 * β) + 1 / β ^ 2 + aMax R β ν := by
      have hmτ : (meanConc x + τ) / β ≤ R / (2 * β) :=
        (div_le_div_of_nonneg_right (show meanConc x + τ ≤ R / 2 by linarith) hβ.le).trans_eq
          (by ring)
      have hmτ_nn : 0 ≤ (meanConc x + τ) / β :=
        div_nonneg (by linarith [meanConc_nonneg hx_nn]) hβ.le
      dsimp [D]; rw [abs_le]; constructor <;>
        linarith [hB_mem.1, hB_mem.2, one_div_nonneg.mpr (sq_nonneg β)]
    have herr2 : ν * D * (1 - Real.exp (-u) - u) ≤
        ν * (R / (2 * β) + 1 / β ^ 2 + aMax R β ν) * (β ^ 2 / 2) * r_x * x i := by
      have h1 : ν * D * (1 - Real.exp (-u) - u) ≤ ν * |D| * (u ^ 2 / 2) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_of_pos hν]
          exact mul_le_mul_of_nonneg_left hexp_err (mul_nonneg hν.le (abs_nonneg _)))
      have hu2 : u ^ 2 / 2 ≤ (β ^ 2 / 2) * r_x * x i := by
        rw [show u ^ 2 / 2 = (β ^ 2 / 2) * (x i * x i) by dsimp [u]; ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hxi_le i) (hx_nn i))
          (by positivity : 0 ≤ β ^ 2 / 2)).trans_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_abs hν.le)
        (by positivity : 0 ≤ u ^ 2 / 2)
      have h3 := mul_le_mul_of_nonneg_left hu2
        (mul_nonneg hν.le (by positivity : 0 ≤ R / (2 * β) + 1 / β ^ 2 + aMax R β ν))
      linarith
    have herr1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hν.le) (hx_nn i)
    have hlin_ub : x i * (1 - ν * (β * B - τ)) ≤
        ((1 + (1 - ν * β * syncAFP R β ν 0)) / 2) * x i := by
      rw [mul_comm (x i)]; exact mul_le_mul_of_nonneg_right hB_near (hx_nn i)
    have hcomb : ν * meanConc x * x i + ν * D * (1 - Real.exp (-u) - u) ≤
        ((1 - (1 - ν * β * syncAFP R β ν 0)) / 4) * x i := by
      have hfac := mul_le_mul_of_nonneg_right hrx_small (hx_nn i); linarith
    have hxi_γ := mul_le_mul_of_nonneg_left (hxi_le i) hγ₁_nn
    rw [halg]
    linarith [hlin_ub, hcomb, hxi_γ, show ((1 + (1 - ν * β * syncAFP R β ν 0)) / 2) * x i +
        ((1 - (1 - ν * β * syncAFP R β ν 0)) / 4) * x i = γ₁ * x i by dsimp [γ₁]; ring]
  exact ⟨hlast, hnn, (prefixSupNorm_le_iff _ (mul_nonneg hγ₁_nn
    (prefixSupNorm_nonneg _ _ _))).mpr fun i ↦ by rw [abs_of_nonneg (hnn _)]; exact hle_γ _⟩

private theorem finDimReturnTime_diff_pos_delay {R β ν τ A : ℝ} {N : ℕ} (hN : 0 < N)
    (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 < τ) {x : Fin N → ℝ}
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (hx_nn : ∀ i, 0 ≤ x i)
    (hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν))
    (hbwd0_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β (0 : Fin N → ℝ) A s ∈ Icc 0 (aMax R β ν)) :
    let r_x := prefixSupNorm (N - 1) (Nat.sub_le N 1) x
    let tR := finDimReturnTime R β ν τ x A
    let tRs := finDimReturnTime R β ν τ (0 : Fin N → ℝ) A
    0 ≤ bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) - bwdLinearProfile β x A (-τ) ∧
      bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) - bwdLinearProfile β x A (-τ) ≤
        τ * Real.exp (β * τ) * r_x ∧
      R ≤ tR ∧ tR ≤ tRs ∧ tRs ≤ β * aMax R β ν ∧ tRs - tR ≤ ν * τ * Real.exp (β * τ) * r_x := by
  intro r_x tR tRs
  obtain ⟨_, _, _, hm_le⟩ := le_prefixSupNorm_of_last_zero hN hx_last hx_nn
  have hm_nn : 0 ≤ meanConc x := meanConc_nonneg hx_nn
  have hbwd_diff : bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) - bwdLinearProfile β x A (-τ) =
      (∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * meanConc x) * Real.exp (β * τ) := by
    rw [bwdLinearProfile_neg_eq, bwdLinearProfile_neg_eq, meanConc_zero]
    have hc1 : Continuous (fun s : ℝ ↦ Real.exp (-β * s) * (0 + s)) := by fun_prop
    have hc2 : Continuous (fun s : ℝ ↦ Real.exp (-β * s) * (meanConc x + s)) := by fun_prop
    rw [show (A - ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (0 + s)) * Real.exp (β * τ) -
        (A - ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (meanConc x + s)) * Real.exp (β * τ) =
        ((∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (meanConc x + s)) -
          ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (0 + s)) * Real.exp (β * τ) by ring,
      ← intervalIntegral.integral_sub (hc2.intervalIntegrable 0 τ) (hc1.intervalIntegrable 0 τ)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * meanConc x :=
    intervalIntegral.integral_nonneg hτ.le fun s _ ↦ mul_nonneg (Real.exp_nonneg _) hm_nn
  have hub := intervalIntegral.integral_mono_on hτ.le
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * s) * meanConc x).intervalIntegrable 0 τ)
    (intervalIntegrable_const (μ := volume) (c := r_x)) fun s hs ↦
      (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) hm_le hm_nn
        zero_le_one).trans_eq (one_mul r_x)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
  have hlo : 0 ≤ bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) - bwdLinearProfile β x A (-τ) := by
    rw [hbwd_diff]; exact mul_nonneg hnn (Real.exp_nonneg _)
  have hhi : bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) - bwdLinearProfile β x A (-τ) ≤
      τ * Real.exp (β * τ) * r_x := by
    rw [hbwd_diff]; linarith [mul_le_mul_of_nonneg_right hub (Real.exp_nonneg (β * τ))]
  have ht_diff : tRs - tR = ν * (bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) -
      bwdLinearProfile β x A (-τ)) := by
    dsimp [tRs, tR]; rw [finDimReturnTime_def, finDimReturnTime_def]; ring
  have htR_ge : R ≤ tR := by
    dsimp [tR]; rw [finDimReturnTime_def]
    linarith [mul_nonneg hν.le (hbwd_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).1]
  have htRs_le : tRs ≤ β * aMax R β ν := by
    dsimp [tRs]; rw [finDimReturnTime_def, ← add_mul_aMax_eq (R := R) hνβ]
    linarith [mul_le_mul_of_nonneg_left (hbwd0_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le]
  exact ⟨hlo, hhi, htR_ge, by linarith [ht_diff, mul_nonneg hν.le hlo], htRs_le,
    by rw [ht_diff]; linarith [mul_le_mul_of_nonneg_left hhi hν.le]⟩

theorem activator_perturb_pos_delay {R β ν τ A : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondO : condOrder R β ν)
    (hτ : 0 < τ) (hτR4 : τ < R / 4) {x : Fin N → ℝ}
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (hx_nn : ∀ i, 0 ≤ x i)
    (hrx_tau : prefixSupNorm (N - 1) (Nat.sub_le N 1) x < τ)
    (hrx_R4 : prefixSupNorm (N - 1) (Nat.sub_le N 1) x < R / 4)
    (hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν))
    (hbwd_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcondO)).le⟩
      (bwdLinearProfile β x A) (Icc (-τ) 0))
    (hbwd0_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β (0 : Fin N → ℝ) A s ∈ Icc 0 (aMax R β ν))
    (hA_sync : syncA0 β τ ≤ A) :
    let r_x := prefixSupNorm (N - 1) (Nat.sub_le N 1) x
    let K_A := β * aMax R β ν * (1 + ν * τ * Real.exp (β * τ)) +
      (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * (β * aMax R β ν)
    |finDimReturnMapA R β ν τ x A - syncReturnMap R β ν τ A| ≤ K_A * r_x := by
  intro r_x K_A
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcondO
  have ha_nn : 0 ≤ aMax R β ν := (aMax_pos hR hνβ).le
  obtain ⟨hxi_le, _, _, _⟩ := le_prefixSupNorm_of_last_zero hN hx_last hx_nn
  have hx_Q : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦
    ⟨hx_nn i, by linarith [hxi_le i, mul_nonneg hν.le ha_nn]⟩
  obtain ⟨hbwd_lo, hbwd_hi, htR_ge_R, htR_le_tRs, htRs_le, ht_diff_le⟩ :=
    finDimReturnTime_diff_pos_delay hN hβ hν hνβ hτ hx_last hx_nn hbwd_Q hbwd0_Q
  let tR := finDimReturnTime R β ν τ x A; let tRs := finDimReturnTime R β ν τ (0 : Fin N → ℝ) A
  have hrx_le_tR : r_x ≤ tR := (hrx_R4.trans (by linarith)).le.trans htR_ge_R
  have hrx_nn : 0 ≤ r_x := prefixSupNorm_nonneg _ _ _
  have htR_nn : 0 ≤ tR := hR.le.trans htR_ge_R
  let x_traj := dfTrajX R β ν τ x (bwdLinearProfile β x A)
  let A_traj := dfTrajA R β ν τ x (bwdLinearProfile β x A)
  let x_sync := dfTrajX R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A)
  let A_sync := dfTrajA R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A)
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le hx_nn fun s hs ↦ (hbwd_Q s hs).1
  have hsync := isDFTrajectory_dfTraj (β := β) (x₀ := (0 : Fin N → ℝ)) hN hR hν.le hτ.le
    (fun _ ↦ le_rfl) fun s hs ↦ (hbwd0_Q s hs).1
  have hbox_x := dfTraj_mem_box hN hR hν hνβ hτ.le hx_Q hbwd_Q
  have hbox_0 := dfTraj_mem_box hN hR hν hνβ hτ.le
    (fun _ ↦ ⟨le_rfl, by linarith [mul_nonneg hν.le ha_nn]⟩) hbwd0_Q
  have hbridge := finDimTraj_zero_vec_eq_sync hN hR hβ hν.le hτ.le hA_sync
  have hterm2 : |A_sync tR - A_sync tRs| ≤ β * aMax R β ν * (ν * τ * Real.exp (β * τ)) * r_x := by
    have hLip := dfTrajA_lipschitzOnWith_nonneg hN hR hν hνβ hτ.le
      (fun _ ↦ ⟨le_rfl, by linarith [mul_nonneg hν.le ha_nn]⟩) hbwd0_Q (T := tRs)
      (htR_nn.trans htR_le_tRs)
    have hd := hLip.dist_le_mul tR ⟨htR_nn, htR_le_tRs⟩ tRs ⟨htR_nn.trans htR_le_tRs, le_rfl⟩
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm tR tRs,
      abs_of_nonneg (sub_nonneg.mpr htR_le_tRs)] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left ht_diff_le (mul_nonneg hβ.le ha_nn)).trans_eq
      (by ring))
  have hf1 := htraj.mean_integrable tR htR_nn; have hf2 := hsync.mean_integrable tR htR_nn
  let kern : ℝ → ℝ :=
    fun s ↦ Real.exp (β * (s - tR)) * |meanConc (x_traj s) - meanConc (x_sync s)|
  have hkern_eq : kern = fun s ↦ Real.exp (-β * tR) *
      |Real.exp (β * s) * meanConc (x_traj s) - Real.exp (β * s) * meanConc (x_sync s)| :=
    funext fun s ↦ by dsimp [kern]; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
      ← mul_assoc, ← Real.exp_add]; ring_nf
  have hkern_ii : IntervalIntegrable kern volume 0 tR :=
    hkern_eq ▸ (hf1.sub hf2).abs.const_mul _
  have hkern1 := hkern_ii.mono_set (by
    rw [uIcc_of_le hrx_nn, uIcc_of_le htR_nn]; exact Icc_subset_Icc_right hrx_le_tR)
  have hkern2 := hkern_ii.mono_set (by
    rw [uIcc_of_le hrx_le_tR, uIcc_of_le htR_nn]; exact Icc_subset_Icc_left hrx_nn)
  have habs_sub : |A_traj tR - A_sync tR| ≤
      (∫ s in (0 : ℝ)..r_x, kern s) + ∫ s in r_x..tR, kern s := by
    have hsub_evol : A_traj tR - A_sync tR = Real.exp (-β * tR) * ∫ s in (0 : ℝ)..tR,
        (Real.exp (β * s) * meanConc (x_traj s) - Real.exp (β * s) * meanConc (x_sync s)) := by
      change dfTrajA R β ν τ x (bwdLinearProfile β x A) tR -
        dfTrajA R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A) tR = _
      rw [htraj.evol_A tR htR_nn, hsync.evol_A tR htR_nn,
        htraj.init_A 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩,
        hsync.init_A 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩,
        bwdLinearProfile_zero, bwdLinearProfile_zero, phiFlow_def, phiFlow_def,
        intervalIntegral.integral_sub hf1 hf2]; ring
    rw [intervalIntegral.integral_add_adjacent_intervals hkern1 hkern2, hsub_evol, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-β * tR) * |∫ s in (0 : ℝ)..tR, _|
        ≤ Real.exp (-β * tR) * ∫ s in (0 : ℝ)..tR,
            |Real.exp (β * s) * meanConc (x_traj s) - Real.exp (β * s) * meanConc (x_sync s)| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs htR_nn)
            (Real.exp_nonneg _)
      _ = ∫ s in (0 : ℝ)..tR, kern s := by rw [← intervalIntegral.integral_const_mul, hkern_eq]
  have hint_left : ∫ s in (0 : ℝ)..r_x, kern s ≤ β * aMax R β ν * r_x := by
    have hm_mem : ∀ {f : Fin N → ℝ}, (∀ i, f i ∈ Icc 0 (R + ν * aMax R β ν)) →
        meanConc f ∈ Icc 0 (β * aMax R β ν) := fun hf ↦
      add_mul_aMax_eq (R := R) hνβ ▸
        ⟨meanConc_nonneg fun i ↦ (hf i).1, meanConc_le_of_forall_le hN fun i ↦ (hf i).2⟩
    have hub := intervalIntegral.integral_mono_on hrx_nn hkern1
      (intervalIntegrable_const (μ := volume) (c := β * aMax R β ν)) fun s hs ↦ by
        have hm1 : meanConc (x_traj s) ∈ Icc 0 (β * aMax R β ν) := hm_mem (hbox_x.1 s hs.1)
        have hm2 : meanConc (x_sync s) ∈ Icc 0 (β * aMax R β ν) := hm_mem (hbox_0.1 s hs.1)
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2, hrx_le_tR]))
          (abs_le.mpr ⟨by linarith [hm1.1, hm2.2], by linarith [hm1.2, hm2.1]⟩)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
    exact hub.trans_eq (by ring)
  have hord := firingMap_order_preserved hN hR hν hνβ hcondO hτ.le htraj hx_Q hbwd_Q hbwd_lip
    hx_last (by dsimp [tR] at *; rw [finDimReturnTime_def] at htR_ge_R; linarith)
  have hint_right : ∫ s in r_x..tR, kern s ≤
      (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * (β * aMax R β ν) * r_x := by
    let C := (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * r_x
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hmono := MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrx_le_tR).mp hkern2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrx_le_tR).mp
        (intervalIntegrable_const (μ := volume) (c := C)))
      measurableSet_Ioc fun s (hs : s ∈ Ioc r_x tR) ↦ by
        have hs0 : 0 < s := hrx_nn.trans_lt hs.1
        have hdiff_s : ∀ i : Fin N, |x_traj s i - x_sync s i| ≤ C := fun i ↦ by
          have hxt := htraj.x_between_firings i 0 s
            (by rw [firingSeq_zero]; exact (hxi_le i).trans_lt hs.1)
            (hs.2.trans (by simpa [tR, finDimReturnTime_def] using (hord.1 i).2.1))
          have hxi_mem : x i - τ ∈ Icc (-τ) 0 :=
            ⟨by linarith [hx_nn i], by linarith [hxi_le i, hrx_tau]⟩
          rw [firingSeq_succ, firingSeq_zero, htraj.init_A (x i - τ) hxi_mem] at hxt
          have hxs := (hbridge.2.2.2 (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩ s hs0.le
            (hs.2.trans htR_le_tRs)).1 hs0 i
          rw [finDimTrajX_def] at hxs
          have hsub_eq : x_traj s i - x_sync s i = x i + ν * (bwdLinearProfile β x A (x i - τ) -
              bwdLinearProfile β (0 : Fin N → ℝ) A (-τ)) := by
            change dfTrajX R β ν τ x (bwdLinearProfile β x A) s i -
              dfTrajX R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A) s i = _
            rw [hxt, hxs, finDimReturnTime_def]; ring
          have hd_lip := hbwd_lip.dist_le_mul (x i - τ) hxi_mem
            (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
          rw [Real.dist_eq, Real.dist_eq, show (x i - τ) - (-τ) = x i by ring,
            abs_of_nonneg (hx_nn i)] at hd_lip
          change |bwdLinearProfile β x A (x i - τ) - bwdLinearProfile β x A (-τ)| ≤
            (β * aMax R β ν) * x i at hd_lip
          have h2 : |bwdLinearProfile β x A (-τ) - bwdLinearProfile β (0 : Fin N → ℝ) A (-τ)| ≤
              τ * Real.exp (β * τ) * r_x := by
            rw [abs_sub_comm, abs_of_nonneg hbwd_lo]; exact hbwd_hi
          have htri : |bwdLinearProfile β x A (x i - τ) -
              bwdLinearProfile β (0 : Fin N → ℝ) A (-τ)| ≤
              (β * aMax R β ν + τ * Real.exp (β * τ)) * r_x := by
            have h3 := abs_sub_le (bwdLinearProfile β x A (x i - τ))
              (bwdLinearProfile β x A (-τ)) (bwdLinearProfile β (0 : Fin N → ℝ) A (-τ))
            linarith [hd_lip, mul_le_mul_of_nonneg_left (hxi_le i) (mul_nonneg hβ.le ha_nn)]
          refine (hsub_eq ▸ abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (hx_nn i), abs_mul, abs_of_pos hν]
          have := mul_le_mul_of_nonneg_left htri hν.le
          have := hxi_le i; dsimp [C]; linarith
        have hm_diff : |meanConc (x_traj s) - meanConc (x_sync s)| ≤ C :=
          (abs_meanConc_sub_le hN (x_traj s) (x_sync s)).trans
            ((pi_norm_le_iff_of_nonneg hC_nn).mpr fun i ↦ by
              simpa [Real.norm_eq_abs] using hdiff_s i)
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) hm_diff (abs_nonneg _)
          zero_le_one).trans_eq (one_mul C)
    rw [← intervalIntegral.integral_of_le hrx_le_tR, ← intervalIntegral.integral_of_le hrx_le_tR,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_right (show tR - r_x ≤ β * aMax R β ν by linarith)
      hC_nn).trans_eq (by dsimp [C]; ring))
  have hret_eq : finDimReturnMapA R β ν τ x A = A_traj tR := by
    dsimp [A_traj, tR]; rw [finDimReturnMapA_def, finDimTrajA_def]
  have hsync_eq : syncReturnMap R β ν τ A = A_sync tRs := by
    dsimp [A_sync, tRs]; rw [← hbridge.2.1, finDimReturnMapA_def, finDimTrajA_def]
  rw [hret_eq, hsync_eq, show K_A * r_x = β * aMax R β ν * r_x +
      (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * (β * aMax R β ν) * r_x +
      β * aMax R β ν * (ν * τ * Real.exp (β * τ)) * r_x from by dsimp [K_A]; ring]
  exact (abs_sub_le _ (A_sync tR) _).trans (by linarith [habs_sub, hint_left, hint_right, hterm2])

theorem returnMapTraj_step_eq_finDim {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondO : condOrder R β ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) {x : Fin N → ℝ} {A : ℝ} {qA : ℝ → ℝ}
    (hqA : ∀ s ∈ Icc (-τ) 0, qA s = bwdLinearProfile β x A s)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt_Rtau : maxConc hN x < R - τ)
    (hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν))
    (hbwd_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcondO)).le⟩
      (bwdLinearProfile β x A) (Icc (-τ) 0)) :
    let x' := finDimReturnMapX R β ν τ x A
    let A' := finDimReturnMapA R β ν τ x A
    returnMapTrajX R β ν τ x qA = x' ∧
      ∀ s ∈ Icc (-τ) 0, returnMapTrajA R β ν τ x qA s = bwdLinearProfile β x' A' s := by
  intro x' A'
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcondO
  have ha_nn : 0 ≤ aMax R β ν := (aMax_pos hR hνβ).le
  have hmax_lt_R : maxConc hN x < R := by linarith
  have hx_Q : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦
    ⟨hx_nn i, by linarith [(le_maxConc hN x i).trans_lt hmax_lt_R, mul_nonneg hν.le ha_nn]⟩
  have hcong := returnMapTraj_congr_on_Icc (β := β) hN hR hν.le hτ hτR hx_nn
    (fun s hs ↦ by rw [hqA s hs]; exact (hbwd_Q s hs).1) (hqA 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)
    (fun i hxi ↦ hqA (x i - τ) ⟨by linarith [hx_nn i], by linarith⟩)
    (hqA (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)
  let tR := finDimReturnTime R β ν τ x A
  have htR_ge_R : R ≤ tR := by
    dsimp [tR]; rw [finDimReturnTime_def]
    linarith [mul_nonneg hν.le (hbwd_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1]
  have hmax_lt_tR : maxConc hN x < tR := hmax_lt_R.trans_le htR_ge_R
  have hfd := finDimReturnMap_eq_traj_of_no_firing hN hR hν hνβ hcondO hτ hx_Q hbwd_Q hbwd_lip
    hx_last hmax_lt_tR
  refine ⟨hcong.1.trans hfd.1, fun s hs ↦ ?_⟩
  rw [hcong.2 s hs, returnMapTrajA_apply]
  have htR_eq : returnTime R ν τ (bwdLinearProfile β x A) = tR := by
    dsimp [tR]; rw [returnTime_def, finDimReturnTime_def]
  rw [htR_eq]
  let x_traj := dfTrajX R β ν τ x (bwdLinearProfile β x A)
  let A_traj := dfTrajA R β ν τ x (bwdLinearProfile β x A)
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ hx_nn fun u hu ↦ (hbwd_Q u hu).1
  have hord := firingMap_order_preserved hN hR hν hνβ hcondO hτ htraj hx_Q hbwd_Q hbwd_lip
    hx_last (by simpa [tR, finDimReturnTime_def] using hmax_lt_tR)
  have hno : ∀ j : Fin N, ∀ u ∈ Ioo (tR + s) tR, x_traj u j ≠ 0 := fun j u hu hzero ↦ by
    have hu_nn : 0 ≤ u := by
      linarith [htR_ge_R, hs.1, hmax_lt_Rtau, le_maxConc hN x j, hx_nn j, hu.1]
    obtain ⟨k, hk⟩ := (htraj.x_eq_zero_iff_exists_firingSeq hR hν.le j hu_nn).mp hzero
    cases k with
    | zero =>
      rw [hk, firingSeq_zero] at hu
      linarith [(le_maxConc hN x j).trans_lt hmax_lt_Rtau, hu.1, hs.1, htR_ge_R]
    | succ k =>
      have hle := (firingSeq_strictMono hR hν.le (hx_nn j) htraj.A_nonneg).monotone
        (Nat.succ_le_succ (Nat.zero_le k))
      have h1 := (hord.1 j).2.1; rw [← finDimReturnTime_def] at h1; linarith [hu.2, hk, h1]
  have hb := traj_bwdLinearProfile_of_no_firing hN htraj hR hν.le (by linarith [htR_ge_R, hs.1])
    (by linarith [hs.2]) hno
  have hx_eq : x_traj tR = x' := by
    have h1 := hfd.1; rw [returnMapTrajX_def, htR_eq] at h1; exact h1
  have hA_eq : A_traj tR = A' := by
    have h2 := hfd.2; rw [returnMapTrajA_apply, add_zero, htR_eq] at h2; exact h2
  rw [hb, show tR + s - tR = s by ring]
  change bwdLinearProfile β (x_traj tR) (A_traj tR) s = _; rw [hx_eq, hA_eq]

end Papers.arxiv_2405_07752
