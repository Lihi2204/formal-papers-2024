module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.WassersteinSetup
public import Papers.arxiv_2412_17257.MomentOptimality
public import Papers.arxiv_2412_17257.RiskExamples

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Optimality under Wasserstein Ambiguity (`arXiv:2412.17257`, Section 5 & App. A.2)

This module completes the formalization of Section 5 and Appendix A.2 of `arXiv:2412.17257` for
2-Wasserstein ambiguity balls, all proved under standard Lean axioms:

1. **Lemma 3 (`lemma:risk-upper-wass`)**: `rho_dotProduct_posPart_le_wass`, bounding worst-case
   positive-part linear losses over the scaled 2-Wasserstein ambiguity ball via the Gelbrich outer
   approximation (`wassersteinAmbiguityBall_subset_outerMeanVarianceSet`) and Lemma 2.
2. **Proposition 8 (`prop:loss-upper-bound-wass`)**: `tldrCost_sub_tldrBarVal_le_wass_zero` and
   `tldrCost_sub_tldrBarVal_le_wass`, bounding the TLDR suboptimality gap `C - V̄` under `M₀` and
   `M_{ς, τ}` via `tldrBar_trunc_eq_high` (without assuming `v ≤ U d_h` at optimality).
3. **Proposition 9 (`prop:value-upper-bound-wass`)**: `tldrBarVal_dirac_eq_expectationLPVal_wass`
   and `tldrBarVal_sub_expectationLPVal_le_wass`, bounding `V̄ - V₀` via `tldrBarVal_dirac` and
   `tldrBarVal_sub_expectationLPVal_le`.
4. **Theorem 2 (`thm:W-opt`) & non-vacuity witness**: `eventually_droOpt_lt_zero_wass`,
   `tendsto_droObj_div_droOpt_wass`, `exists_tendsto_droObj_div_droOpt_wass`,
   `tendsto_natCast_droObj_div_droOpt_wass`, and the concrete 1D CVaR witness
   `thm_W_opt_nonvacuity_witness_fin1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

private theorem integral_coord_eq_of_memLp {P : Measure (DemandVec Nd)} [IsFiniteMeasure P]
    (hP : MemLp id 2 P) (i : Fin Nd) : (∫ d, d ∂P) i = ∫ d, d i ∂P := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hP.integrable one_le_two)).symm

private theorem tauMax_eq_of_exists_pos {Nd : ℕ} {μ ς : DemandVec Nd}
    (h : ∃ i : Fin Nd, 0 < ς i) {γ : ℝ} (hγ : ∀ hS,
      (Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS (fun i ↦ μ i / ς i) = γ) :
    tauMax μ ς = γ ^ 2 / (1 + γ ^ 2) := by
  have hdef : tauMax μ ς = @dite ℝ (∃ i : Fin Nd, 0 < ς i) (Classical.propDecidable _)
      (fun h' ↦
        have hS : (Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).Nonempty :=
          let ⟨i, hi⟩ := h'; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        ((Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS (fun i ↦ μ i / ς i)) ^ 2 /
          (1 + ((Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS
            (fun i ↦ μ i / ς i)) ^ 2)) (fun _ ↦ 1) := rfl
  rw [hdef, dite_eq_left h]
  dsimp only
  rw [hγ]

/-! ### Lemma 3: Worst-case risk bound under Wasserstein ambiguity (`lemma:risk-upper-wass`) -/

private theorem bddAbove_meanBall_dotProduct_posPart (μ₀ : DemandVec Nd) {r : ℝ} (hr : 0 ≤ r)
    {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j) (v : Fin Ny → ℝ)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j i, 0 ≤ U j i) :
    BddAbove ((fun μ' : DemandVec Nd ↦ ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j)) ''
      {μ' : DemandVec Nd | ‖μ' - μ₀‖ ≤ r}) := by
  let R : ℝ := r + ‖μ₀‖
  have hR_nonneg : 0 ≤ R := add_nonneg hr (norm_nonneg μ₀)
  refine ⟨∑ j : Fin Ny, p j * (max 0 (v j) + (∑ i : Fin Nd, U j i) * R), ?_⟩
  rintro _ ⟨μ', hμ', rfl⟩
  have hnorm_le : ‖μ'‖ ≤ R := by
    calc ‖μ'‖ = ‖(μ' - μ₀) + μ₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖μ' - μ₀‖ + ‖μ₀‖ := norm_add_le _ _
      _ ≤ r + ‖μ₀‖ := add_le_add hμ' le_rfl
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
  have hneg_mulVec_le : -(U *ᵥ μ') j ≤ (∑ i : Fin Nd, U j i) * R := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(U j i * μ' i) = U j i * (-μ' i) := by ring
      _ ≤ U j i * ‖μ'‖ := mul_le_mul_of_nonneg_left
          ((neg_le_abs (μ' i)).trans (PiLp.norm_apply_le μ' i)) (hU j i)
      _ ≤ U j i * R := mul_le_mul_of_nonneg_left hnorm_le (hU j i)
  refine max_le (add_nonneg (le_max_left 0 _)
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hU j i) hR_nonneg)) ?_
  linarith [le_max_right (0 : ℝ) (v j)]

private theorem rho_dotProduct_posPart_le_wass_mem {ρ : RiskFamily Nd}
    (hρ : RiskMeasureAssumption ρ) {Phat1 : Measure (DemandVec Nd)}
    {Phat : ℝ → Measure (DemandVec Nd)} {ε s k : ℝ}
    (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j) (v : Fin Ny → ℝ)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j i, 0 ≤ U j i)
    {P : Measure (DemandVec Nd)}
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
      (k ^ (s / 2) * ε)) :
    ρ P (fun d ↦ p ⬝ᵥ (fun j ↦ max 0 (v j - (U *ᵥ d) j))) ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ wassSigmaHat Phat1 ε)) +
        sSup ((fun μ' : DemandVec Nd ↦ ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j)) ''
          {μ' : DemandVec Nd | ‖μ' - k • (∫ d, d ∂Phat1)‖ ≤ k ^ (s / 2) * ε}) := by
  let μhat := ∫ d, d ∂Phat1
  let σhat := wassSigmaHat Phat1 ε
  have hP_out := wassersteinAmbiguityBall_subset_outerMeanVarianceSet hscale hk hP
  have hP2 := outerMeanVarianceSet.isFiniteSecondMomentProb hP_out
  have : IsProbabilityMeasure P := hP2.isProbabilityMeasure
  have hP_supp : P (nonnegDemandSet Nd)ᶜ = 0 :=
    (ChanceConstrained.mem_wassersteinAmbiguityBall_iff.mp hP).2.1
  have hP_mom : P ∈ momentAmbiguitySet (∫ d, d ∂P) ((k ^ (s / 2)) • σhat) := by
    refine ⟨hP2, hP_supp, rfl, fun i ↦ ?_⟩
    rw [integral_coord_eq_of_memLp hP2.memLp_id i]
    exact outerMeanVarianceSet.variance_coord_le hP_out i
  have hk_pow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (zero_le_one.trans hk) _
  have hσ_k : ∀ i, 0 ≤ ((k ^ (s / 2)) • σhat) i := fun i ↦
    mul_nonneg hk_pow_nn (wassSigmaHat_nonneg Phat1 ε i)
  have hlem2 := rho_dotProduct_posPart_le_moment hρ hσ_k hp v hU hP_mom
  have hmul_eq : p ⬝ᵥ (U *ᵥ ((k ^ (s / 2)) • σhat).ofLp) = k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σhat)) := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hmul_eq, ← mul_assoc] at hlem2
  have hbdd :=
    bddAbove_meanBall_dotProduct_posPart (k • μhat) (hscale.scaled_eps_nonneg hk) hp v hU
  have hsup : ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ (∫ d : DemandVec Nd, d ∂P).ofLp) j) ≤
      sSup ((fun μ' : DemandVec Nd ↦ ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j)) ''
        {μ' : DemandVec Nd | ‖μ' - k • μhat‖ ≤ k ^ (s / 2) * ε}) :=
    le_csSup hbdd ⟨∫ d, d ∂P, outerMeanVarianceSet.mean_dist_le hP_out, rfl⟩
  linarith

/-- Lemma 3 (`lemma:risk-upper-wass`, `main.tex:1283-1289`): worst-case risk upper bound for
positive-part linear losses over the scaled 2-Wasserstein ambiguity ball. -/
theorem rho_dotProduct_posPart_le_wass {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s k : ℝ}
    (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j) (v : Fin Ny → ℝ)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j i, 0 ≤ U j i) :
    sSup ((fun P ↦ ρ P (fun d ↦ p ⬝ᵥ (fun j ↦ max 0 (v j - (U *ᵥ d) j)))) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
        (k ^ (s / 2) * ε)) ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ wassSigmaHat Phat1 ε)) +
        sSup ((fun μ' : DemandVec Nd ↦ ∑ j : Fin Ny, p j * max 0 (v j - (U *ᵥ μ') j)) ''
          {μ' : DemandVec Nd | ‖μ' - k • (∫ d, d ∂Phat1)‖ ≤ k ^ (s / 2) * ε}) := by
  have hamb_ne : (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
      (k ^ (s / 2) * ε)).Nonempty :=
    ⟨Phat k, self_mem_wassersteinAmbiguityBall_of_nonneg (hscale.scaled_prob k hk)
      (hscale.scaled_supp k hk) _⟩
  refine csSup_le (hamb_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact rho_dotProduct_posPart_le_wass_mem hρ hscale hk hp v hU hP

/-! ### Proposition 8: TLDR loss upper bound (`prop:loss-upper-bound-wass`) -/

private theorem tldrCost_sub_tldrBarVal_le_wass_aux {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)}
    {ε s k : ℝ} (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {ς : DemandVec Nd} {τ : ℝ}
    (hP_M_supp : ∀ᵐ d ∂(twoPointMechanism (∫ d, d ∂Phat1) ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc (∫ d, d ∂Phat1) ς τ s k)
    (hd_h : twoPointHighLoc (∫ d, d ∂Phat1) ς τ s k ∈ nonnegDemandSet Nd)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x (v, U)) :
    tldrCost c p ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
          (k ^ (s / 2) * ε)) v U x -
        tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H *
          ‖wassSigmaHat Phat1 ε‖ +
        k ^ (s / 2) * wassSlopeBound p H * ε +
        wassSlopeBound p H * ‖twoPointHighLoc (∫ d, d ∂Phat1) ς τ s k - k • (∫ d, d ∂Phat1)‖ := by
  let μhat := ∫ d, d ∂Phat1
  let σhat := wassSigmaHat Phat1 ε
  let P_M := twoPointMechanism μhat ς τ s k
  let d_h := twoPointHighLoc μhat ς τ s k
  let amb := ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
    (k ^ (s / 2) * ε)
  let v' : Fin Ny → ℝ := fun j ↦ min (v j) ((U *ᵥ d_h) j)
  have htldr : tldrFeasible A H x v U := hmin.mem_feasible
  have hamb_spec : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 :=
    isFiniteSecondMomentProb_and_supp_of_mem_wassersteinAmbiguityBall
      (hscale.scaled_prob k hk) (k ^ (s / 2) * ε)
  obtain ⟨_, hv'_le_dh, hpol_eq, hcost_le⟩ :=
    tldrBar_trunc_eq_high c hp hA H hρ hamb_spec htldr hd_h
  have hP_M : IsFiniteSecondMomentProb P_M :=
    isFiniteSecondMomentProb_twoPointMechanism μhat ς τ s k
  have hrho_M_eq : ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
      ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) := by
    refine rho_congr_ae hρ hP_M (measurable_neg_dotProduct_tldrPolicy p v' U)
      (memLp_neg_dotProduct_tldrPolicy p v' U hP_M)
      (measurable_neg_dotProduct_tldrPolicy p v U)
      (memLp_neg_dotProduct_tldrPolicy p v U hP_M) ?_
    filter_upwards [hP_M_supp] with d ⟨hd_nn, hd_le⟩
    rw [hpol_eq d hd_nn hd_le]
  have hval_eq : tldrBarVal c p A H ρ P_M x =
      c ⬝ᵥ x + ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) := by
    rw [← hmin.obj_eq_val, hrho_M_eq]
  have hneg_v'_le : -(p ⬝ᵥ v') ≤ ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) := by
    refine le_rho_of_forall hρ hP_M (measurable_neg_dotProduct_tldrPolicy p v' U)
      (memLp_neg_dotProduct_tldrPolicy p v' U hP_M) fun d ↦ ?_
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hp j)
  have hamb_ne : amb.Nonempty :=
    ⟨Phat k, self_mem_wassersteinAmbiguityBall_of_nonneg (hscale.scaled_prob k hk)
      (hscale.scaled_supp k hk) _⟩
  have hk_pow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (zero_le_one.trans hk) _
  have hL_nn : 0 ≤ wassSlopeBound p H := wassSlopeBound_nonneg hH hHcol p
  have hmean_ball_ne : ({μ' : DemandVec Nd | ‖μ' - k • μhat‖ ≤ k ^ (s / 2) * ε}).Nonempty :=
    ⟨k • μhat, by simpa [sub_self, norm_zero] using hscale.scaled_eps_nonneg hk⟩
  have hmean_sup_le : sSup ((fun μ' : DemandVec Nd ↦
      ∑ j : Fin Ny, p j * max 0 (v' j - (U *ᵥ μ') j)) ''
        {μ' : DemandVec Nd | ‖μ' - k • μhat‖ ≤ k ^ (s / 2) * ε}) ≤
      k ^ (s / 2) * wassSlopeBound p H * ε + wassSlopeBound p H * ‖d_h - k • μhat‖ := by
    refine csSup_le (hmean_ball_ne.image _) ?_
    rintro _ ⟨μ', hμ', rfl⟩
    have hsum_le : ∑ j : Fin Ny, p j * max 0 (v' j - (U *ᵥ μ') j) ≤
        ∑ j : Fin Ny, p j * |(U *ᵥ (d_h - μ')) j| := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
      have hsub_le : v' j - (U *ᵥ μ') j ≤ (U *ᵥ (d_h - μ')) j := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        exact sub_le_sub_right (hv'_le_dh j) _
      exact max_le (abs_nonneg _) (hsub_le.trans (le_abs_self _))
    have hcs_le := sum_mul_abs_mulVec_le_wassSlopeBound_mul_norm hH hHcol hp
      htldr.U_nonneg htldr.H_mul_U_le (d_h - μ')
    have htri : ‖d_h - μ'‖ ≤ k ^ (s / 2) * ε + ‖d_h - k • μhat‖ := by
      calc ‖d_h - μ'‖ = ‖(k • μhat - μ') + (d_h - k • μhat)‖ := by
            congr 1; abel
        _ ≤ ‖k • μhat - μ'‖ + ‖d_h - k • μhat‖ := norm_add_le _ _
        _ = ‖μ' - k • μhat‖ + ‖d_h - k • μhat‖ := by rw [norm_sub_rev]
        _ ≤ k ^ (s / 2) * ε + ‖d_h - k • μhat‖ := add_le_add hμ' le_rfl
    have hL_tri : wassSlopeBound p H * ‖d_h - μ'‖ ≤
        k ^ (s / 2) * wassSlopeBound p H * ε + wassSlopeBound p H * ‖d_h - k • μhat‖ := by
      calc wassSlopeBound p H * ‖d_h - μ'‖
          ≤ wassSlopeBound p H * (k ^ (s / 2) * ε + ‖d_h - k • μhat‖) :=
            mul_le_mul_of_nonneg_left htri hL_nn
        _ = k ^ (s / 2) * wassSlopeBound p H * ε + wassSlopeBound p H * ‖d_h - k • μhat‖ := by
            ring
    exact hsum_le.trans (hcs_le.trans hL_tri)
  have hsigma_le : (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U *ᵥ σhat)) ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ := by
    have hcs := dotProduct_mulVec_le_wassSlopeBound_mul_norm hH hHcol hp
      htldr.U_nonneg htldr.H_mul_U_le σhat
    have hc_nn : 0 ≤ (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) :=
      mul_nonneg (by linarith [hρ.alphaNonneg]) hk_pow_nn
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs hc_nn
  have hcost'_le : tldrCost c p ρ amb v' U x ≤ tldrBarVal c p A H ρ P_M x +
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
      k ^ (s / 2) * wassSlopeBound p H * ε + wassSlopeBound p H * ‖d_h - k • μhat‖ := by
    rw [tldrCost_def, hval_eq]
    have hsup_le : sSup ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d))) '' amb) ≤
        ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) +
          (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
          k ^ (s / 2) * wassSlopeBound p H * ε + wassSlopeBound p H * ‖d_h - k • μhat‖ := by
      refine csSup_le (hamb_ne.image _) ?_
      rintro _ ⟨P, hP_mem, rfl⟩
      dsimp only
      have hP := (hamb_spec P hP_mem).1
      have : IsProbabilityMeasure P := hP.isProbabilityMeasure
      have hL_meas : ∀ j : Fin Ny, Measurable (fun d : DemandVec Nd ↦ v' j - (U *ᵥ d) j) :=
        fun j ↦ measurable_const.sub (Finset.measurable_sum Finset.univ fun m _ ↦
          measurable_const.mul (EuclideanSpace.proj m).continuous.measurable)
      have hpos_meas :
          Measurable (fun d : DemandVec Nd ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d) j))) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_const.max (hL_meas j))
      have hpos_lp :
          MemLp (fun d : DemandVec Nd ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d) j))) 2 P := by
        refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
        have hL_lp : MemLp (fun d : DemandVec Nd ↦ v' j - (U *ᵥ d) j) 2 P := by
          have hmul : MemLp (fun d : DemandVec Nd ↦ ∑ m : Fin Nd, U j m * d m) 2 P :=
            memLp_finsetSum Finset.univ fun m _ ↦ (hP.memLp_coord m).const_mul (U j m)
          change MemLp (fun d : DemandVec Nd ↦ (fun _ ↦ v' j) d -
            (fun d' : DemandVec Nd ↦ ∑ m : Fin Nd, U j m * d' m) d) 2 P
          exact (memLp_const (v' j)).sub hmul
        refine (hL_lp.norm.mono' (measurable_const.max (hL_meas j)).aestronglyMeasurable
          (.of_forall fun d ↦ ?_)).const_mul (p j)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (le_abs_self _)
      have hsplit : (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
          fun d : DemandVec Nd ↦ (p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d.ofLp) j))) +
            (-(p ⬝ᵥ v')) := by
        ext d
        have hpt : ∀ j, -(p j * tldrPolicy v' U d j) =
            p j * max 0 (v' j - (U *ᵥ d) j) + -(p j * v' j) := fun j ↦ by
          rw [tldrPolicy_apply]
          rcases le_total (v' j) ((U *ᵥ d) j) with hle | hle
          · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]; ring
          · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
        simp only [dotProduct, ← Finset.sum_neg_distrib, hpt, Finset.sum_add_distrib]
      have hP_eq : ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
          ρ P (fun d ↦ p ⬝ᵥ (fun j ↦ max 0 (v' j - (U *ᵥ d.ofLp) j))) + -(p ⬝ᵥ v') := by
        rw [hsplit, rho_add_const hρ hP hpos_meas hpos_lp (-(p ⬝ᵥ v'))]
      have hlem3 := rho_dotProduct_posPart_le_wass_mem hρ hscale hk hp v' htldr.U_nonneg hP_mem
      linarith
    linarith
  linarith

/-- Proposition 8(i) (`prop:loss-upper-bound-wass`, `main.tex:1321-1324`): loss upper bound under
the expectation mechanism (`τ = 0 ∨ ς = 0`). -/
theorem tldrCost_sub_tldrBarVal_le_wass_zero {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)}
    {ε s k : ℝ} (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {ς : DemandVec Nd} {τ : ℝ} (hzero : τ = 0 ∨ ς = 0)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x (v, U)) :
    tldrCost c p ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
          (k ^ (s / 2) * ε)) v U x -
        tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H *
          ‖wassSigmaHat Phat1 ε‖ +
        k ^ (s / 2) * wassSlopeBound p H * ε := by
  let μhat := ∫ d, d ∂Phat1
  have hmu : μhat ∈ nonnegDemandSet Nd := hscale.base_mean_mem_nonnegDemandSet
  have hd_h_eq : twoPointHighLoc μhat ς τ s k = k • μhat := by
    rw [twoPointHighLoc_def]
    split_ifs
    rfl
  have hd_h : twoPointHighLoc μhat ς τ s k ∈ nonnegDemandSet Nd := by
    rw [hd_h_eq]
    exact smul_mem_nonnegDemandSet hmu (zero_le_one.trans hk)
  have hP_M_supp : ∀ᵐ d ∂(twoPointMechanism μhat ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc μhat ς τ s k := by
    rw [twoPointMechanism_zero_eq_dirac μhat ς τ s k hzero, ae_dirac_iff]
    · exact ⟨smul_mem_nonnegDemandSet hmu (zero_le_one.trans hk), hd_h_eq ▸ le_rfl⟩
    · exact (measurableSet_nonnegDemandSet Nd).inter
        (isClosed_le continuous_id continuous_const).measurableSet
  have hbound := tldrCost_sub_tldrBarVal_le_wass_aux hρ hA hH hHcol hp hscale hk hP_M_supp hd_h
    hmin
  rw [hd_h_eq, sub_self, norm_zero, mul_zero, add_zero] at hbound
  exact hbound

/-- Proposition 8 (`prop:loss-upper-bound-wass`, `main.tex:1318-1330`): loss upper bound
`C - V̄` under the Wasserstein scaling scheme for both `M₀` and `M_{ς, τ}`. -/
theorem tldrCost_sub_tldrBarVal_le_wass {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)}
    {ε s k : ℝ} (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hmin : IsTldrBarMin c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x (v, U)) :
    ((τ = 0 ∨ ς = 0) →
      tldrCost c p ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) v U x -
          tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H *
            ‖wassSigmaHat Phat1 ε‖ +
          k ^ (s / 2) * wassSlopeBound p H * ε) ∧
    ((ς ≠ 0 ∧ 0 < τ) →
      tldrCost c p ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) v U x -
          tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H *
            ‖wassSigmaHat Phat1 ε‖ +
          k ^ (s / 2) * wassSlopeBound p H * ε +
          Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * wassSlopeBound p H * ‖ς‖) := by
  refine ⟨fun hzero ↦ tldrCost_sub_tldrBarVal_le_wass_zero hρ hA hH hHcol hp hscale hk hzero hmin,
    ?_⟩
  rintro ⟨hς_ne, hτ_pos⟩
  let μhat := ∫ d, d ∂Phat1
  have hmu : μhat ∈ nonnegDemandSet Nd := hscale.base_mean_mem_nonnegDemandSet
  have hne : ¬(τ = 0 ∨ ς = 0) := not_or.mpr ⟨hτ_pos.ne', hς_ne⟩
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0, hτ1.trans (tauMax_le_one μhat ς)⟩
  have hd_h : twoPointHighLoc μhat ς τ s k ∈ nonnegDemandSet Nd :=
    twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς
  have hd_l : twoPointLowLoc μhat ς τ s k ∈ nonnegDemandSet Nd :=
    twoPointLowLoc_mem_nonnegDemandSet hk hscale.s_mem hmu hς hτ1
  have hd_le : twoPointLowLoc μhat ς τ s k ≤ twoPointHighLoc μhat ς τ s k :=
    twoPointLowLoc_le_twoPointHighLoc (zero_le_one.trans hk) hς
  have hP_M_supp : ∀ᵐ d ∂(twoPointMechanism μhat ς τ s k),
      d ∈ nonnegDemandSet Nd ∧ d ≤ twoPointHighLoc μhat ς τ s k := by
    rw [twoPointMechanism_eq_bernoulli _ _ _ _ hτ_mem hτ_pos.ne' hς_ne, ae_iff]
    refine bernoulliMeasure_apply_of_notMem_of_notMem _
      ((measurableSet_nonnegDemandSet Nd).inter
        (isClosed_le continuous_id continuous_const).measurableSet).compl ?_ ?_
    · exact not_not.mpr ⟨hd_h, le_rfl⟩
    · exact not_not.mpr ⟨hd_l, hd_le⟩
  have hbound := tldrCost_sub_tldrBarVal_le_wass_aux hρ hA hH hHcol hp hscale hk hP_M_supp hd_h
    hmin
  have hdiff : twoPointHighLoc μhat ς τ s k - k • μhat =
      (Real.sqrt ((1 - τ) / τ) * k ^ (s / 2)) • ς := by
    rw [twoPointHighLoc_def, ite_eq_right hne, add_sub_cancel_left]
  have hk_pow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (zero_le_one.trans hk) _
  have hnorm_diff : ‖twoPointHighLoc μhat ς τ s k - k • μhat‖ =
      Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * ‖ς‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk_pow_nn)]
  rw [hnorm_diff] at hbound
  linarith

/-! ### Proposition 9: TLDR value upper bound (`prop:value-upper-bound-wass`) -/

/-- Proposition 9(i) (`prop:value-upper-bound-wass`, `main.tex:1400-1403`): under the expectation
mechanism `δ_{k μ̂}`, `V̄₀(b^(k), θ^(k)) = V₀(b^(k), θ^(k))`. -/
theorem tldrBarVal_dirac_eq_expectationLPVal_wass {G : Matrix (Fin K) (Fin Nx) ℝ}
    {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hH_uniq : HasUniqueNonzeroPerCol H)
    (hp : ∀ j, 0 ≤ p j) {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)}
    {ε s k : ℝ} (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 0 ≤ k)
    {x₀ : Fin Nx → ℝ} {y₀ : Fin Ny → ℝ}
    (hmin : IsExpectationLPMin G (k • b) c p A H (k • (∫ d, d ∂Phat1)) (x₀, y₀)) :
    tldrBarVal c p A H ρ (Measure.dirac (k • (∫ d, d ∂Phat1))) x₀ =
      expectationLPVal G (k • b) c p A H (k • (∫ d, d ∂Phat1)) :=
  tldrBarVal_dirac_eq_expectationLPVal hρ hA hH hH_uniq hp hscale.base_mean_mem_nonnegDemandSet
    hk hmin

private theorem tldrBarVal_sub_expectationLPVal_le_wass_zero {G : Matrix (Fin K) (Fin Nx) ℝ}
    {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hH_uniq : HasUniqueNonzeroPerCol H)
    (hp : ∀ j, 0 ≤ p j) {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)}
    {ε s k : ℝ} (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 0 ≤ k)
    {ς : DemandVec Nd} {τ : ℝ} (hzero : τ = 0 ∨ ς = 0) {x_k : Fin Nx → ℝ}
    (hx_k : IsLowerLevelMin G (k • b) c p A H ρ
      (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x_k) :
    tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x_k ≤
      expectationLPVal G (k • b) c p A H (k • (∫ d, d ∂Phat1)) := by
  let μhat := ∫ d, d ∂Phat1
  let P_M := twoPointMechanism μhat ς τ s k
  have hP_dirac : P_M = Measure.dirac (k • μhat) :=
    twoPointMechanism_zero_eq_dirac μhat ς τ s k hzero
  have hxk_feas := hx_k.mem_firstStageSet
  have hxk_nn : ∀ i, 0 ≤ x_k i := (mem_firstStageSet_iff.mp hxk_feas).1
  have hkμ := smul_mem_nonnegDemandSet hscale.base_mean_mem_nonnegDemandSet hk
  have hHcol := hH_uniq.hasNoZeroCol
  obtain ⟨y_k, hy_k, hy_k_eq⟩ := exists_secondStageOpt A hH hHcol hp hxk_nn hkμ
  have hxy_k_min : IsExpectationLPMin G (k • b) c p A H (k • μhat) (x_k, y_k) := by
    refine ⟨mem_expectationLPFeasible_iff_secondStage.mpr ⟨hxk_feas, hy_k⟩, fun xy' hxy' ↦ ?_⟩
    rw [mem_expectationLPFeasible_iff_secondStage] at hxy'
    have hlower_k : lowerLevelObj c p A H ρ P_M x_k = c ⬝ᵥ x_k - p ⬝ᵥ y_k := by
      rw [lowerLevelObj_def, hP_dirac, rho_dirac hρ (k • μhat)
        (measurable_secondStageCost p A hH hHcol hp hxk_nn), ← hy_k_eq]
      ring
    have hlower_x' : lowerLevelObj c p A H ρ P_M xy'.1 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2 := by
      rw [lowerLevelObj_def, hP_dirac, rho_dirac hρ (k • μhat)
        (measurable_secondStageCost p A hH hHcol hp (mem_firstStageSet_iff.mp hxy'.1).1)]
      linarith [secondStageCost_le_neg_dotProduct hH hHcol hp hxy'.2]
    linarith [hx_k.le_obj hxy'.1]
  have hbar_eq := hP_dirac ▸
    tldrBarVal_dirac_eq_expectationLPVal_wass hρ hA hH hH_uniq hp hscale hk hxy_k_min
  exact hbar_eq.le

/-- Proposition 9(ii) (`prop:value-upper-bound-wass`, `main.tex:1404-1409`): upper bound on
`V̄_{ς, τ}(x_k) - V₀(b^(k), θ^(k))` for any lower-level minimizer `x_k`, under both `M₀` and
`M_{ς, τ}`. -/
theorem tldrBarVal_sub_expectationLPVal_le_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hH_uniq : HasUniqueNonzeroPerCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s k : ℝ}
    (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) {x_k : Fin Nx → ℝ}
    (hx_k : IsLowerLevelMin G (k • b) c p A H ρ
      (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x_k) :
    ((τ = 0 ∨ ς = 0) →
      tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x_k ≤
        expectationLPVal G (k • b) c p A H (k • (∫ d, d ∂Phat1))) ∧
    ((ς ≠ 0 ∧ 0 < τ) →
      tldrBarVal c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) x_k -
          expectationLPVal G (k • b) c p A H (k • (∫ d, d ∂Phat1)) ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H *
            ‖wassSigmaHat Phat1 ε‖ +
          k ^ (s / 2) * wassSlopeBound p H * ε +
          (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) *
            wassSlopeBound p H * ‖ς‖) := by
  refine ⟨fun hzero ↦ tldrBarVal_sub_expectationLPVal_le_wass_zero hρ hA hH hH_uniq hp hscale
    (zero_le_one.trans hk) hzero hx_k, ?_⟩
  rintro ⟨hς_ne, hτ_pos⟩
  let μhat := ∫ d, d ∂Phat1
  let σhat := wassSigmaHat Phat1 ε
  have hmu := hscale.base_mean_mem_nonnegDemandSet
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hkμ := smul_mem_nonnegDemandSet hmu hk0
  have hHcol := hH_uniq.hasNoZeroCol
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := exists_expectationLPMin A ⟨x_k, hx_k.mem_firstStageSet⟩ hH hHcol
    hc hp hkμ
  obtain ⟨⟨v₀, U₀⟩, hvU₀⟩ := exists_isTldrBarMin_dirac c hA hH hHcol hp hρ hkμ
    (mem_firstStageSet_iff.mp hxy₀.mem_feasible.1).1
  obtain ⟨U_bar, hU_bar_nn, hHU_bar_le, hprop4⟩ := tldrBarVal_sub_expectationLPVal_le hρ hA hH
    hH_uniq hp hmu hς hςσ hk hscale.s_mem hς_ne hτ_pos hτ1 hx_k hxy₀ hvU₀
  have hU₀_le := dotProduct_mulVec_le_wassSlopeBound_mul_norm hH hHcol hp
    hvU₀.mem_feasible.U_nonneg hvU₀.mem_feasible.H_mul_U_le σhat
  have hU_bar_le := dotProduct_mulVec_le_wassSlopeBound_mul_norm hH hHcol hp
    hU_bar_nn hHU_bar_le ς
  have hk_pow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg hk0 _
  have h1 : (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U₀ *ᵥ σhat)) ≤
      (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ := by
    have hc_nn : 0 ≤ (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) :=
      mul_nonneg (by linarith [hρ.alphaNonneg]) hk_pow_nn
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hU₀_le hc_nn
  have h2 : (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) *
        (p ⬝ᵥ (U_bar *ᵥ ς)) ≤
      (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) *
        wassSlopeBound p H * ‖ς‖ := by
    have hc_nn : 0 ≤ (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) :=
      mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hk_pow_nn
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hU_bar_le hc_nn
  have h3 : 0 ≤ k ^ (s / 2) * wassSlopeBound p H * ε :=
    mul_nonneg (mul_nonneg hk_pow_nn (wassSlopeBound_nonneg hH hHcol p)) hscale.eps_nonneg
  linarith

/-! ### Theorem 2 (`thm:W-opt`, `main.tex:516-521`) & Non-Vacuity Witness -/

/-- Upper boundedness of the TLDR risk set over the scaled 2-Wasserstein ambiguity ball. -/
theorem bddAbove_tldrCost_wass {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {Phat_k : Measure (DemandVec Nd)} (hPhat_k : IsFiniteSecondMomentProb Phat_k) (ε_k : ℝ)
    {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hv : ∀ j, 0 ≤ v j) (hU : ∀ j m, 0 ≤ U j m) :
    BddAbove ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d))) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP_mem, rfl⟩
  obtain ⟨hP, hP_supp⟩ :=
    isFiniteSecondMomentProb_and_supp_of_mem_wassersteinAmbiguityBall hPhat_k ε_k P hP_mem
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  have hle0 : (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) ≤ᵐ[P] 0 := by
    filter_upwards [hae] with d hd
    rw [Pi.zero_apply, neg_nonpos, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (tldrPolicy_nonneg hv hU hd j)
  exact (rho_mono_ae hρ hP (measurable_neg_dotProduct_tldrPolicy p v U)
    (memLp_neg_dotProduct_tldrPolicy p v U hP) measurable_zero MemLp.zero hle0).trans_eq
    (rho_zero hρ hP)

private theorem droObj_wass_sandwich {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k)
        (x_sol k)) :
    ∃ C ≥ 0, ∀ k : ℝ, 1 ≤ k →
      k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) ≤
        droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) ∧
      droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) ≤
        droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) (x_sol k) ∧
      droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) (x_sol k) ≤
        k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (s / 2) := by
  let μhat := ∫ d, d ∂Phat1
  let σhat := wassSigmaHat Phat1 ε
  have hH_uniq := hModel.uniqueNonzeroPerCol
  have hHcol := hH_uniq.hasNoZeroCol
  have hL_nn : 0 ≤ wassSlopeBound p H := wassSlopeBound_nonneg hH hHcol p
  let C : ℝ := ((1 + 2 * standardRiskCoeff ρ) * ‖σhat‖ + 2 * ε +
    (2 * Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * ‖ς‖) * wassSlopeBound p H
  have hC_nn : 0 ≤ C := by
    refine mul_nonneg ?_ hL_nn
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith [hρ.alphaNonneg]) (norm_nonneg _))
      (mul_nonneg two_pos.le hscale.eps_nonneg)) (by positivity)
  refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
  let amb := ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
    (k ^ (s / 2) * ε)
  have hk_pos : 0 < k := by linarith
  have hmu := hscale.base_mean_mem_nonnegDemandSet
  have hamb_ne : amb.Nonempty :=
    ⟨Phat k, self_mem_wassersteinAmbiguityBall_of_nonneg (hscale.scaled_prob k hk)
      (hscale.scaled_supp k hk) _⟩
  have hV_eq := expectationLPVal_smul_eq G b c p A H μhat hk_pos
  have hlower : k * expectationLPVal G b c p A H μhat ≤ droOpt G (k • b) c p A H ρ amb :=
    hV_eq ▸ expectationLPVal_le_droOpt_wass_scaling hρ hge hH hHcol hc hp hb hscale hk
  have hxk_min := hx_sol k hk
  have hxk_feas := hxk_min.mem_firstStageSet
  have hxk_nn : ∀ i, 0 ≤ x_sol k i := (mem_firstStageSet_iff.mp hxk_feas).1
  have hopt_le := droOpt_le_droObj c p A H ρ amb
    (bddBelow_droObj_wass hρ hge hH hHcol hc hp (hscale.scaled_prob k hk)
      (hscale.scaled_supp k hk) (k ^ (s / 2) * ε))
    hxk_feas
  obtain ⟨⟨v_k, U_k⟩, hvUk_min⟩ := exists_isTldrBarMin_twoPointMechanism c hA hH hHcol hp hρ hk
    hscale.s_mem hmu hς hτ0 hτ1 hxk_nn
  have hobj_le_cost : droObj c p A H ρ amb (x_sol k) ≤ tldrCost c p ρ amb v_k U_k (x_sol k) :=
    droObj_le_tldrCost c hA hH hHcol hp hρ hamb_ne
      (isFiniteSecondMomentProb_and_supp_of_mem_wassersteinAmbiguityBall
        (hscale.scaled_prob k hk) (k ^ (s / 2) * ε))
      hxk_nn hvUk_min.mem_feasible
      (bddAbove_tldrCost_wass hp hρ (hscale.scaled_prob k hk) (k ^ (s / 2) * ε)
        hvUk_min.mem_feasible.v_nonneg hvUk_min.mem_feasible.U_nonneg)
  have hk_pow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg hk_pos.le _
  have hcost_le_bound : tldrCost c p ρ amb v_k U_k (x_sol k) ≤
      k * expectationLPVal G b c p A H μhat + C * k ^ (s / 2) := by
    by_cases hzero : τ = 0 ∨ ς = 0
    · have hprop8 := (tldrCost_sub_tldrBarVal_le_wass hρ hA hH hHcol hp hscale hk hς hτ0 hτ1
        hvUk_min).1 hzero
      have hprop9 := (tldrBarVal_sub_expectationLPVal_le_wass hρ hA hH hH_uniq hc hp hscale hk hς
        hςσ hτ1 hxk_min).1 hzero
      have h1 : (1 / 2 + standardRiskCoeff ρ) * ‖σhat‖ + ε ≤
          (1 + 2 * standardRiskCoeff ρ) * ‖σhat‖ + 2 * ε +
            (2 * Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * ‖ς‖ := by
        have hpos1 : 0 ≤ (1 / 2 + standardRiskCoeff ρ) * ‖σhat‖ :=
          mul_nonneg (by linarith [hρ.alphaNonneg]) (norm_nonneg _)
        have hpos2 : 0 ≤ (2 * Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * ‖ς‖ := by
          positivity
        linarith [hscale.eps_nonneg]
      have hsub_le : (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
          k ^ (s / 2) * wassSlopeBound p H * ε ≤ C * k ^ (s / 2) := by
        calc (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
              k ^ (s / 2) * wassSlopeBound p H * ε
            = (((1 / 2 + standardRiskCoeff ρ) * ‖σhat‖ + ε) * wassSlopeBound p H) *
                k ^ (s / 2) := by ring
          _ ≤ C * k ^ (s / 2) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 hL_nn) hk_pow_nn
      linarith
    · rcases not_or.mp hzero with ⟨hτ_ne, hς_ne⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
      have hprop8 := (tldrCost_sub_tldrBarVal_le_wass hρ hA hH hHcol hp hscale hk hς hτ0 hτ1
        hvUk_min).2 ⟨hς_ne, hτ_pos⟩
      have hprop9 := (tldrBarVal_sub_expectationLPVal_le_wass hρ hA hH hH_uniq hc hp hscale hk hς
        hςσ hτ1 hxk_min).2 ⟨hς_ne, hτ_pos⟩
      have hsum_eq :
          ((1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
            k ^ (s / 2) * wassSlopeBound p H * ε +
            Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * wassSlopeBound p H * ‖ς‖) +
          ((1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * wassSlopeBound p H * ‖σhat‖ +
            k ^ (s / 2) * wassSlopeBound p H * ε +
            (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) *
              wassSlopeBound p H * ‖ς‖) = C * k ^ (s / 2) := by
        dsimp only [C]
        ring
      linarith
  exact ⟨hlower, hopt_le, hobj_le_cost.trans hcost_le_bound⟩

private noncomputable def chooseWassLowerMin (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k') {μ ς : DemandVec Nd}
    {τ s : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (k : ℝ) : Fin Nx → ℝ :=
  if hk : 1 ≤ k then (exists_isLowerLevelMin_twoPointMechanism (G := G) (A := A) hρ hH hHcol
    hc hp hb hk hs hmu hς hτ0 hτ1).choose else 0

private theorem chooseWassLowerMin_spec (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k') {μ ς : DemandVec Nd}
    {τ s : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (k : ℝ) (hk : 1 ≤ k) :
    IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k)
      (chooseWassLowerMin G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1 k) := by
  rw [chooseWassLowerMin, dite_eq_left hk]
  exact (exists_isLowerLevelMin_twoPointMechanism (G := G) (A := A) hρ hH hHcol hc hp hb hk hs
    hmu hς hτ0 hτ1).choose_spec

private theorem eventually_wass_sandwich_neg {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k)
        (x_sol k)) :
    ∃ C ≥ 0, ∀ᶠ k : ℝ in atTop, 0 < k ∧
      k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) ≤
        droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) ∧
      droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) ≤
        droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) (x_sol k) ∧
      droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) (x_sol k) ≤
        k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (s / 2) ∧
      k ^ (s / 2) = k * k ^ (-(1 - s / 2)) ∧
      k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (s / 2) < 0 ∧
      droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) < 0 := by
  obtain ⟨C, hC_nn, hC⟩ := droObj_wass_sandwich hρ hge hModel hA hH hc hp hb hscale hς hςσ
    hτ0 hτ1 x_sol hx_sol
  have htend : Tendsto (fun k : ℝ ↦ C * k ^ (-(1 - s / 2))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith [hscale.s_lt_two])).const_mul C
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    htend.eventually (gt_mem_nhds (by linarith [hModel.expectationLPVal_neg] :
      (0 : ℝ) < -expectationLPVal G b c p A H (∫ d, d ∂Phat1) / 2))] with k hk hC_lt
  obtain ⟨hlower, hopt_le, hobj_le⟩ := hC k hk
  have hk_pos : 0 < k := by linarith
  have hk_pow : k ^ (s / 2) = k * k ^ (-(1 - s / 2)) := by
    conv_lhs => rw [show s / 2 = 1 + -(1 - s / 2) by ring, Real.rpow_add hk_pos, Real.rpow_one]
  have hsum_neg : k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (s / 2) < 0 := by
    rw [hk_pow,
      show k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * (k * k ^ (-(1 - s / 2))) =
        k * (expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (-(1 - s / 2))) by ring]
    exact mul_neg_of_pos_of_neg hk_pos (by linarith [hModel.expectationLPVal_neg])
  exact ⟨hk_pos, hlower, hopt_le, hobj_le, hk_pow, hsum_neg,
    hopt_le.trans_lt (hobj_le.trans_lt hsum_neg)⟩

/-- Under Assumptions 1, 3, and 4 with `ρ ≥ 𝔼` and the Wasserstein scaling scheme,
`OPT(b^(k), θ^(k))` is strictly negative for all sufficiently large `k`. -/
theorem eventually_droOpt_lt_zero_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s) :
    ∀ᶠ k : ℝ in atTop,
      droOpt G (k • b) c p A H ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
          (k ^ (s / 2) * ε)) < 0 := by
  have hHcol := hModel.uniqueNonzeroPerCol.hasNoZeroCol
  obtain ⟨_, _, hev⟩ := eventually_wass_sandwich_neg hρ hge hModel hA hH hc hp hb hscale
    (ς := 0) (τ := 0) (fun _ ↦ le_rfl) (wassSigmaHat_nonneg Phat1 ε) le_rfl
    (tauMax_nonneg _ _)
    (chooseWassLowerMin G b c A hρ hH hHcol hc hp hb hscale.s_mem
      hscale.base_mean_mem_nonnegDemandSet (fun _ ↦ le_rfl) le_rfl (tauMax_nonneg _ _))
    (chooseWassLowerMin_spec G b c A hρ hH hHcol hc hp hb hscale.s_mem
      hscale.base_mean_mem_nonnegDemandSet (fun _ ↦ le_rfl) le_rfl (tauMax_nonneg _ _))
  exact hev.mono fun _ h ↦ h.2.2.2.2.2.2

/-- Theorem 2 (`thm:W-opt`, `main.tex:516-521`): under Assumptions 1, 3, and 4, `ρ ≥ 𝔼` on `M₂`,
and the Wasserstein scaling scheme (`s ∈ [1, 2)`), for every `(ς, τ) ∈ [0, σ̂] × [0, τ̂_max]` and
any sequence of lower-level optimal first-stage solutions `x^{(k)}_{ς,τ}`, the cost ratio
`Obj(x^{(k)}_{ς,τ}, b^(k), θ^(k)) / OPT(b^(k), θ^(k))` converges to `1` as `k → ∞`. -/
theorem tendsto_droObj_div_droOpt_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k)
        (x_sol k)) :
    Tendsto (fun k : ℝ ↦
      droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) (x_sol k) /
        droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)))
      atTop (nhds 1) := by
  have hV₁_neg := hModel.expectationLPVal_neg
  obtain ⟨C, _, hev⟩ := eventually_wass_sandwich_neg hρ hge hModel hA hH hc hp hb hscale
    hς hςσ hτ0 hτ1 x_sol hx_sol
  have htend_lb : Tendsto (fun k : ℝ ↦
      1 + (C / expectationLPVal G b c p A H (∫ d, d ∂Phat1)) * k ^ (-(1 - s / 2)))
      atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop (by linarith [hscale.s_lt_two])).const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lb tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with k ⟨hk_pos, hlower, _, hobj_le, hk_pow, hsum_neg, hopt_neg⟩
    set S := k * expectationLPVal G b c p A H (∫ d, d ∂Phat1) + C * k ^ (s / 2)
    have h1 : 1 + (C / expectationLPVal G b c p A H (∫ d, d ∂Phat1)) * k ^ (-(1 - s / 2)) =
        S / (k * expectationLPVal G b c p A H (∫ d, d ∂Phat1)) := by
      dsimp only [S]
      rw [hk_pow]
      field_simp [hk_pos.ne', hV₁_neg.ne]
    have h2 : S / (k * expectationLPVal G b c p A H (∫ d, d ∂Phat1)) ≤
        S / droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_mul_neg S, ← neg_mul_neg S]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← inv_neg, ← inv_neg]
      exact inv_anti₀ (neg_pos.mpr hopt_neg) (neg_le_neg hlower)
    have h3 : S / droOpt G (k • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
            (k ^ (s / 2) * ε)) ≤
        droObj c p A H ρ
            (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
              (k ^ (s / 2) * ε)) (x_sol k) /
          droOpt G (k • b) c p A H ρ
            (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
              (k ^ (s / 2) * ε)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hobj_le (inv_nonpos.mpr hopt_neg.le)
    exact h1.trans_le (h2.trans h3)
  · filter_upwards [hev] with k ⟨_, _, hopt_le, _, _, _, hopt_neg⟩
    exact (div_le_one_of_neg hopt_neg).mpr hopt_le

/-- Existence form of Theorem 2 (`thm:W-opt`): there exists a choice of lower-level optimal
first-stage solutions `x_sol k` achieving asymptotic cost ratio `1`. -/
theorem exists_tendsto_droObj_div_droOpt_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) :
    ∃ x_sol : ℝ → (Fin Nx → ℝ),
      (∀ k : ℝ, 1 ≤ k →
        IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k)
          (x_sol k)) ∧
      Tendsto (fun k : ℝ ↦
        droObj c p A H ρ
            (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
              (k ^ (s / 2) * ε)) (x_sol k) /
          droOpt G (k • b) c p A H ρ
            (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
              (k ^ (s / 2) * ε)))
        atTop (nhds 1) :=
  ⟨_, chooseWassLowerMin_spec G b c A hρ hH hModel.uniqueNonzeroPerCol.hasNoZeroCol hc hp hb
      hscale.s_mem hscale.base_mean_mem_nonnegDemandSet hς hτ0 hτ1,
    tendsto_droObj_div_droOpt_wass hρ hge hModel hA hH hc hp hb hscale hς hςσ hτ0 hτ1 _
      (chooseWassLowerMin_spec G b c A hρ hH hModel.uniqueNonzeroPerCol.hasNoZeroCol hc hp hb
        hscale.s_mem hscale.base_mean_mem_nonnegDemandSet hς hτ0 hτ1)⟩

/-- `ℕ`-indexed corollary of Theorem 2 (`thm:W-opt`). -/
theorem tendsto_natCast_droObj_div_droOpt_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1))
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hscale : IsWassersteinScaling Phat1 Phat ε s)
    {ς : DemandVec Nd} {τ : ℝ} (hς : ∀ i, 0 ≤ ς i)
    (hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς) (x_sol : ℕ → (Fin Nx → ℝ))
    (hx_sol : ∀ n : ℕ, 1 ≤ n →
      IsLowerLevelMin G ((n : ℝ) • b) c p A H ρ
        (twoPointMechanism (∫ d, d ∂Phat1) ς τ s (n : ℝ)) (x_sol n)) :
    Tendsto (fun n : ℕ ↦
      droObj c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat (n : ℝ))
            ((n : ℝ) ^ (s / 2) * ε)) (x_sol n) /
        droOpt G ((n : ℝ) • b) c p A H ρ
          (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat (n : ℝ))
            ((n : ℝ) ^ (s / 2) * ε)))
      atTop (nhds 1) := by
  classical
  have hHcol := hModel.uniqueNonzeroPerCol.hasNoZeroCol
  let x_real : ℝ → (Fin Nx → ℝ) := fun r ↦
    if hn : ∃ n : ℕ, (n : ℝ) = r ∧ 1 ≤ n then x_sol hn.choose
    else chooseWassLowerMin G b c A hρ hH hHcol hc hp hb hscale.s_mem
      hscale.base_mean_mem_nonnegDemandSet hς hτ0 hτ1 r
  have hx_real : ∀ r : ℝ, 1 ≤ r →
      IsLowerLevelMin G (r • b) c p A H ρ
        (twoPointMechanism (∫ d, d ∂Phat1) ς τ s r) (x_real r) := fun r hr ↦ by
    dsimp only [x_real]
    split_ifs with hn
    · obtain ⟨h_eq, hn1⟩ := hn.choose_spec
      have h_res := hx_sol hn.choose hn1
      rwa [h_eq] at h_res
    · exact chooseWassLowerMin_spec G b c A hρ hH hHcol hc hp hb hscale.s_mem
        hscale.base_mean_mem_nonnegDemandSet hς hτ0 hτ1 r hr
  refine ((tendsto_droObj_div_droOpt_wass hρ hge hModel hA hH hc hp hb hscale hς hςσ hτ0 hτ1
    x_real hx_real).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_ex : ∃ m : ℕ, (m : ℝ) = (n : ℝ) ∧ 1 ≤ m := ⟨n, rfl, hn⟩
  have hxr : x_real (n : ℝ) = x_sol n := by
    dsimp only [x_real]
    rw [dite_eq_left h_ex, Nat.cast_injective h_ex.choose_spec.1]
  simp only [Function.comp_apply, hxr]

/-- Joint non-vacuity witness for Theorem 2 (`thm:W-opt`) on `K = Nx = Ny = Nd = 1` with
`CVaR_{1/2}` (`cvarRisk (1 / 2)`), `affineWassersteinNominal`, `Phat1 = (1/2) δ_6 + (1/2) δ_4`,
`ε = 1`, `s = 1`, `μ̂ = 5`, `σ̂ = 2`, `ς = 1`, `τ = 1 / 2`, and `V₀(b, μ̂) = -5 < 0`. -/
theorem thm_W_opt_nonvacuity_witness_fin1 :
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![10]
    let c : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![2]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Phat1 : Measure (DemandVec 1) :=
      ProbabilityTheory.bernoulliMeasure (WithLp.toLp 2 ![6]) (WithLp.toLp 2 ![4])
        ⟨1 / 2, by norm_num, by norm_num⟩
    let ε : ℝ := 1
    let s : ℝ := 1
    let Phat : ℝ → Measure (DemandVec 1) := affineWassersteinNominal Phat1 s
    let ς : DemandVec 1 := WithLp.toLp 2 ![1]
    let τ : ℝ := 1 / 2
    let ρ : RiskFamily 1 := cvarRisk (1 / 2)
    RiskMeasureAssumption ρ ∧
      (∀ P : Measure (DemandVec 1), IsFiniteSecondMomentProb P →
        ∀ Z : DemandVec 1 → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z) ∧
      ModelParamAssumption G b c p A H (∫ d, d ∂Phat1) ∧
      (∫ d, d ∂Phat1) = WithLp.toLp 2 ![5] ∧
      wassSigmaHat Phat1 ε = WithLp.toLp 2 ![2] ∧
      expectationLPVal G b c p A H (∫ d, d ∂Phat1) = -5 ∧
      (∀ i j, 0 ≤ A i j) ∧ (∀ k' j, 0 ≤ H k' j) ∧ (∀ i, 0 ≤ c i) ∧ (∀ j, 0 ≤ p j) ∧
      (∀ k', 0 ≤ b k') ∧ IsWassersteinScaling Phat1 Phat ε s ∧
      (∀ i, 0 ≤ ς i) ∧ (∀ i, ς i ≤ wassSigmaHat Phat1 ε i) ∧
      0 ≤ τ ∧ τ ≤ tauMax (∫ d, d ∂Phat1) ς ∧
      ∃ x_sol : ℝ → (Fin 1 → ℝ),
        (∀ k : ℝ, 1 ≤ k →
          IsLowerLevelMin G (k • b) c p A H ρ
            (twoPointMechanism (∫ d, d ∂Phat1) ς τ s k) (x_sol k)) ∧
        Tendsto (fun k : ℝ ↦
          droObj c p A H ρ
              (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet 1) (Phat k)
                (k ^ (s / 2) * ε)) (x_sol k) /
            droOpt G (k • b) c p A H ρ
              (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet 1) (Phat k)
                (k ^ (s / 2) * ε)))
          atTop (nhds 1) := by
  intro G b c p A H Phat1 ε s Phat ς τ ρ
  have hρ : RiskMeasureAssumption ρ :=
    riskMeasureAssumption_cvarRisk (Nd := 1) ⟨by norm_num, by norm_num⟩
  have hge : ∀ P : Measure (DemandVec 1), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec 1 → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z :=
    fun _ hP _ hZ hZLp ↦ cvarRisk_ge_expectation ⟨by norm_num, by norm_num⟩ hP hZ hZLp
  have hPhat1 : IsFiniteSecondMomentProb Phat1 :=
    isFiniteSecondMomentProb_bernoulliMeasure _ _ _
  have hPhat1_supp : Phat1 (nonnegDemandSet 1)ᶜ = 0 := by
    refine bernoulliMeasure_apply_of_notMem_of_notMem _
      (measurableSet_nonnegDemandSet 1).compl ?_ ?_
    · exact not_not.mpr fun i ↦ by fin_cases i; norm_num
    · exact not_not.mpr fun i ↦ by fin_cases i; norm_num
  have hscale : IsWassersteinScaling Phat1 Phat ε s :=
    isWassersteinScaling_affineWassersteinNominal hPhat1 hPhat1_supp ⟨le_rfl, one_lt_two⟩
      zero_le_one
  have hμ_eq : (∫ d, d ∂Phat1) = WithLp.toLp 2 ![5] := by
    dsimp only [Phat1]
    rw [integral_bernoulliMeasure]
    ext i
    fin_cases i
    norm_num
  have hcov_tr : (TauCeti.covMatrix Phat1).trace = 1 := by
    have h00 : TauCeti.covMatrix Phat1 0 0 = 1 := by
      have hcoord_mean : (∫ d, d ∂Phat1) 0 = 5 := by rw [hμ_eq]; norm_num
      rw [TauCeti.covMatrix_apply, covariance_self (hPhat1.memLp_coord 0).aemeasurable,
        variance_eq_integral (hPhat1.memLp_coord 0).aemeasurable,
        ← integral_coord_eq_of_memLp hPhat1.memLp_id 0, hcoord_mean]
      dsimp only [Phat1]
      rw [integral_bernoulliMeasure (WithLp.toLp 2 ![6]) (WithLp.toLp 2 ![4])
        ⟨1 / 2, by norm_num, by norm_num⟩ (fun d : DemandVec 1 ↦ (d 0 - 5) ^ 2)]
      norm_num
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] using h00
  have hσ_eq : wassSigmaHat Phat1 ε = WithLp.toLp 2 ![2] := by
    ext i
    fin_cases i
    rw [wassSigmaHat_apply, hcov_tr]
    norm_num [ε]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH_uniq : HasUniqueNonzeroPerCol H := fun j ↦ by
    fin_cases j
    exact ⟨0, by simp [H], fun i _ ↦ by fin_cases i; rfl⟩
  have hfeas55 : ((![5] : Fin 1 → ℝ), (![5] : Fin 1 → ℝ)) ∈
      expectationLPFeasible G b A H (∫ d, d ∂Phat1) := by
    rw [hμ_eq, mem_expectationLPFeasible_iff, mem_firstStageSet_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num,
        fun k' ↦ by fin_cases k'; simp [G, b]; norm_num⟩,
      fun j ↦ by fin_cases j; norm_num,
      fun i ↦ by fin_cases i; simp [A],
      fun m ↦ by fin_cases m; simp [H]⟩
  have hobj55 : c ⬝ᵥ (![5] : Fin 1 → ℝ) - p ⬝ᵥ (![5] : Fin 1 → ℝ) = -5 := by
    simp [c, p, dotProduct]
    norm_num
  have hV0_eq : expectationLPVal G b c p A H (∫ d, d ∂Phat1) = -5 := by
    rw [expectationLPVal_def]
    refine le_antisymm (csInf_le ⟨-10, ?_⟩ ⟨(![5], ![5]), hfeas55, hobj55⟩)
      (le_csInf ⟨-5, ⟨(![5], ![5]), hfeas55, hobj55⟩⟩ ?_) <;>
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [hμ_eq, mem_expectationLPFeasible_iff, mem_firstStageSet_iff] at hxy
      have hx0 := hxy.1.1 0
      have hy0 := hxy.2.1 0
      have hAy0 := hxy.2.2.1 0
      have hHy0 := hxy.2.2.2 0
      simp only [A, H, Matrix.one_mulVec, Matrix.cons_val_zero] at hAy0 hHy0
      simp only [c, p, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      linarith
  have hModel : ModelParamAssumption G b c p A H (∫ d, d ∂Phat1) :=
    ⟨hH_uniq, by rw [hV0_eq]; norm_num⟩
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i; fin_cases j; simp [A]
  have hH : ∀ k' j, 0 ≤ H k' j := fun k' j ↦ by fin_cases k'; fin_cases j; simp [H]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i; norm_num [c]
  have hp : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j; norm_num [p]
  have hb : ∀ k', 0 ≤ b k' := fun k' ↦ by fin_cases k'; norm_num [b]
  have hς : ∀ i, 0 ≤ ς i := fun i ↦ by fin_cases i; norm_num [ς]
  have hςσ : ∀ i, ς i ≤ wassSigmaHat Phat1 ε i := fun i ↦ by
    fin_cases i
    rw [hσ_eq]
    norm_num [ς]
  have hτ0 : 0 ≤ τ := by norm_num [τ]
  have hτ1 : τ ≤ tauMax (∫ d, d ∂Phat1) ς := by
    rw [hμ_eq, tauMax_eq_of_exists_pos ⟨0, by norm_num [ς]⟩ (γ := 5) fun hS ↦ le_antisymm
      ((Finset.inf'_le (fun i ↦ (WithLp.toLp 2 ![5] : DemandVec 1) i / ς i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num [ς]⟩)).trans_eq
        (by norm_num [ς]))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; norm_num [ς])]
    norm_num [τ]
  exact ⟨hρ, hge, hModel, hμ_eq, hσ_eq, hV0_eq, hA, hH, hc, hp, hb, hscale, hς, hςσ, hτ0, hτ1,
    exists_tendsto_droObj_div_droOpt_wass hρ hge hModel hA hH hc hp hb hscale hς hςσ hτ0 hτ1⟩

end Papers.arxiv_2412_17257
