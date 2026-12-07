module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2411_06309.MultipathBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Alternating Optimization Algorithm Monotonicity and Objective Convergence

This module formalizes Algorithm 1 from Sections VII-A and VII-B of Nerini–Gradoni–Clerckx
(`arXiv:2411.06309v2`) under standard Lean axioms for both the physics-compliant and widely used
multi-hop channel models: inner `(u, v)` / `θ` alternating steps, D-RIS single-RIS matrix updates
over `diagPhase`, cyclic multi-RIS outer coordinate sweeps over arbitrary unitary BD-RIS / D-RIS
constraint sets `S ⊆ U(N_I)`, uniform channel-gain bounds, monotone non-decrease, and objective
convergence.

## Main declarations

* `Papers.arxiv_2411_06309.dRISInnerStep`, `Papers.arxiv_2411_06309.dRISInnerStep_monotone`,
  `Papers.arxiv_2411_06309.dRISMatrixUpdate`, `Papers.arxiv_2411_06309.dRISMatrixUpdate_spec`,
  `Papers.arxiv_2411_06309.alg1Sweep`, `Papers.arxiv_2411_06309.alg1Sweep_monotone`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_sq_le_coarse`,
  `Papers.arxiv_2411_06309.alg1Iter_tendsto_gain`,
  `Papers.arxiv_2411_06309.alg1DRISIter_tendsto_gain`: physics-compliant inner alternating step,
  cyclic sweep monotonicity, and objective convergence (`\label{alg:opt}`, Section VII-A).
* `Papers.arxiv_2411_06309.widelyUsedDRISInnerStep`,
  `Papers.arxiv_2411_06309.widelyUsedDRISInnerStep_monotone`,
  `Papers.arxiv_2411_06309.widelyUsedDRISMatrixUpdate`,
  `Papers.arxiv_2411_06309.widelyUsedDRISMatrixUpdate_spec`,
  `Papers.arxiv_2411_06309.alg1WidelyUsedSweep`,
  `Papers.arxiv_2411_06309.alg1WidelyUsedSweep_monotone`,
  `Papers.arxiv_2411_06309.alg1WidelyUsedIter_tendsto_gain`,
  `Papers.arxiv_2411_06309.alg1WidelyUsedDRISIter_tendsto_gain`: widely used inner alternating
  step, cyclic sweep monotonicity, and objective convergence (Section VII-B).

## Source correspondence

* `main.tex`: `\label{alg:opt}` (Section VII-A) and the Section
  VII-B widely used adaptation (`main.tex:918-935`).

## Formalization Notes

None in the mathematical claims formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-! ### Physics-Compliant Alternating Optimization Algorithm -/

section PhysicsCompliantAlgorithm

/-- Single inner alternating iteration `(u, v, θ) ↦ (u', v', θ')` for the single-RIS D-RIS
subproblem: updates `θ'` in closed form for fixed `(u, v)`, then updates `(u', v')` as unit
dominant singular vectors of `H_{RI} (diagPhase θ' - I) H_{IT}`. -/
noncomputable def dRISInnerStep {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (state : EuclideanSpace ℂ (Fin N_R) × EuclideanSpace ℂ (Fin N_T) × (Fin N_I → ℝ)) :
    EuclideanSpace ℂ (Fin N_R) × EuclideanSpace ℂ (Fin N_T) × (Fin N_I → ℝ) :=
  let θ' := multipathStepIPhase (-(state.1.ofLp ⬝ᵥ ((H_RI * H_IT) *ᵥ state.2.1.ofLp)))
    (H_RIᵀ *ᵥ state.1.ofLp) (H_IT *ᵥ state.2.1.ofLp)
  let hdom := exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * (diagPhase θ' - 1) * H_IT)
  (hdom.choose_spec.choose, hdom.choose_spec.choose_spec.choose, θ')

/-- One inner alternating step produces unit vectors `(u', v')`, attains the exact spectral norm
`|u' H(θ') v'|^2 = ‖H(θ')‖^2`, and does not decrease the bilinear objective from any unit `(u, v)`.
-/
theorem dRISInnerStep_monotone {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    {u : EuclideanSpace ℂ (Fin N_R)} {v : EuclideanSpace ℂ (Fin N_T)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (θ : Fin N_I → ℝ) :
    let next := dRISInnerStep hNR hNT H_RI H_IT (u, v, θ)
    ‖next.1‖ = 1 ∧ ‖next.2.1‖ = 1 ∧
      ‖next.1.ofLp ⬝ᵥ ((H_RI * (diagPhase next.2.2 - 1) * H_IT) *ᵥ next.2.1.ofLp)‖ ^ 2 =
        ‖H_RI * (diagPhase next.2.2 - 1) * H_IT‖ ^ 2 ∧
      ‖u.ofLp ⬝ᵥ ((H_RI * (diagPhase θ - 1) * H_IT) *ᵥ v.ofLp)‖ ^ 2 ≤
        ‖H_RI * (diagPhase next.2.2 - 1) * H_IT‖ ^ 2 := by
  dsimp only [dRISInnerStep]
  let g_RT := -(u.ofLp ⬝ᵥ ((H_RI * H_IT) *ᵥ v.ofLp))
  let g_RI := H_RIᵀ *ᵥ u.ofLp
  let g_IT := H_IT *ᵥ v.ofLp
  let θ' := multipathStepIPhase g_RT g_RI g_IT
  rcases (exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * (diagPhase θ' - 1) * H_IT)).choose_spec.choose_spec.choose_spec with
    ⟨_, hu', hv', _, _, _, _, hsq'⟩
  refine ⟨hu', hv', hsq', (?_ : _ ≤ ‖u.ofLp ⬝ᵥ ((H_RI * (diagPhase θ' - 1) * H_IT) *ᵥ v.ofLp)‖ ^ 2
    ).trans (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv)⟩
  rw [bilinear_physics_eq_prob3 H_RI (diagPhase θ) H_IT u.ofLp v.ofLp,
    bilinear_physics_eq_prob3 H_RI (diagPhase θ') H_IT u.ofLp v.ofLp]
  have hopt := multipathStepIPhase_optimal g_RT g_RI g_IT
  exact (hopt.1 θ).trans_eq hopt.2.symm

/-- Single-RIS D-RIS matrix update: extracts unit dominant singular vectors of
`H_{RI} (Θ - I) H_{IT}` and applies the closed-form Step (i) phase update. -/
noncomputable def dRISMatrixUpdate {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ_curr : Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_I) (Fin N_I) ℂ :=
  let hdom := exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * (Θ_curr - 1) * H_IT)
  let u := hdom.choose_spec.choose
  let v := hdom.choose_spec.choose_spec.choose
  diagPhase (multipathStepIPhase (-(u.ofLp ⬝ᵥ ((H_RI * H_IT) *ᵥ v.ofLp)))
    (H_RIᵀ *ᵥ u.ofLp) (H_IT *ᵥ v.ofLp))

/-- `dRISMatrixUpdate` outputs a D-RIS matrix and never decreases `‖H_{RI} (Θ - I) H_{IT}‖^2`
when starting from a D-RIS matrix `Θ_curr = diagPhase θ`. -/
theorem dRISMatrixUpdate_spec {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    {Θ_curr : Matrix (Fin N_I) (Fin N_I) ℂ} (hD : ∃ θ : Fin N_I → ℝ, Θ_curr = diagPhase θ) :
    (∃ θ' : Fin N_I → ℝ, dRISMatrixUpdate hNR hNT H_RI H_IT Θ_curr = diagPhase θ') ∧
      ‖H_RI * (Θ_curr - 1) * H_IT‖ ^ 2 ≤
        ‖H_RI * (dRISMatrixUpdate hNR hNT H_RI H_IT Θ_curr - 1) * H_IT‖ ^ 2 := by
  rcases hD with ⟨θ, rfl⟩; dsimp only [dRISMatrixUpdate]
  rcases (exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * (diagPhase θ - 1) * H_IT)).choose_spec.choose_spec.choose_spec with
    ⟨_, hu, hv, _, _, _, _, hsq⟩
  exact ⟨⟨_, rfl⟩, hsq.symm.trans_le (dRISInnerStep_monotone hNR hNT H_RI H_IT hu hv θ).2.2.2⟩

/-- One outer cyclic coordinate sweep of Algorithm 1 across RIS indices `0, 1, ..., L - 1` using a
single-RIS update rule `update H_RI H_IT Θ_ℓ`. -/
noncomputable def alg1Sweep {N_T N_R L N_I : ℕ} (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ :=
  (List.finRange L).foldl (fun cur ℓ ↦ Function.update cur ℓ
    (update (equivChannelRI H_RI_L H_hop cur ℓ) (equivChannelIT H_hop H_IT_1 cur ℓ) (cur ℓ))) Θ

private lemma alg1Sweep_foldl_monotone {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ))
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * (M - 1) * H_IT‖ ^ 2 ≤ ‖H_RI * (update H_RI H_IT M - 1) * H_IT‖ ^ 2)
    (xs : List (Fin L)) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ : ∀ ℓ, Θ ℓ ∈ S) :
    let step := fun cur ℓ ↦ Function.update cur ℓ
      (update (equivChannelRI H_RI_L H_hop cur ℓ) (equivChannelIT H_hop H_IT_1 cur ℓ) (cur ℓ))
    (∀ ℓ, (xs.foldl step Θ) ℓ ∈ S) ∧
      ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelPhysics hL H_RI_L H_hop H_IT_1 (xs.foldl step Θ)‖ ^ 2 := by
  induction xs generalizing Θ with
  | nil => exact ⟨hΘ, le_rfl⟩
  | cons ℓ xs ih =>
    have hM' := hupd (equivChannelRI H_RI_L H_hop Θ ℓ) (equivChannelIT H_hop H_IT_1 Θ ℓ)
      (Θ ℓ) (hΘ ℓ)
    let Θ' := Function.update Θ ℓ
      (update (equivChannelRI H_RI_L H_hop Θ ℓ) (equivChannelIT H_hop H_IT_1 Θ ℓ) (Θ ℓ))
    have hΘ' : ∀ m, Θ' m ∈ S := fun m ↦ by
      by_cases hm : m = ℓ
      · subst hm; simpa [Θ'] using hM'.1
      · simp [Θ', Function.update_of_ne hm, hΘ m]
    have hgain : ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ'‖ ^ 2 := by
      rw [channelPhysics_eq_equiv_single_ris hL H_RI_L H_hop H_IT_1 Θ ℓ,
        channelPhysics_eq_equiv_single_ris hL H_RI_L H_hop H_IT_1 Θ' ℓ,
        equivChannelRI_update_self, equivChannelIT_update_self]
      simpa [Θ'] using hM'.2
    exact ⟨(ih Θ' hΘ').1, hgain.trans (ih Θ' hΘ').2⟩

/-- One cyclic sweep of Algorithm 1 preserves membership in the feasible constraint set `S` and
never decreases the physics-compliant channel gain `‖H(Θ)‖^2`. -/
theorem alg1Sweep_monotone {N_T N_R L N_I : ℕ} (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ))
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * (M - 1) * H_IT‖ ^ 2 ≤ ‖H_RI * (update H_RI H_IT M - 1) * H_IT‖ ^ 2)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ : ∀ ℓ, Θ ℓ ∈ S) :
    (∀ ℓ, alg1Sweep H_RI_L H_hop H_IT_1 update Θ ℓ ∈ S) ∧
      ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelPhysics hL H_RI_L H_hop H_IT_1 (alg1Sweep H_RI_L H_hop H_IT_1 update Θ)‖ ^ 2 :=
  alg1Sweep_foldl_monotone hL H_RI_L H_hop H_IT_1 S update hupd (List.finRange L) Θ hΘ

/-- Coarse uniform upper bound on `‖channelPhysics ... Θ‖^2` over all unitary scattering tuples:
`‖H(Θ)‖^2 ≤ (2^L ‖H_{RI,L}‖ (∏_p ‖H_{p+1,p}‖) ‖H_{IT,1}‖)^2`. -/
theorem l2_opNorm_channelPhysics_sq_le_coarse {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
      ((2 : ℝ) ^ L * ‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖) ^ 2 := by
  have hdesc : ‖descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) 0 (L - 1)‖ ≤
      (2 : ℝ) ^ (L - 1) * ∏ p : Fin (L - 1), ‖H_hop p‖ := by
    refine (l2_opNorm_descProd_le _ 0 (L - 1)).trans ?_
    rw [Finset.prod_fin_eq_prod_range (fun p : Fin (L - 1) ↦ ‖H_hop p‖),
      show (2 : ℝ) ^ (L - 1) * ∏ t ∈ Finset.range (L - 1),
        (if ht : t < L - 1 then ‖H_hop ⟨t, ht⟩‖ else 1) =
        ∏ t ∈ Finset.range (L - 1), ((2 : ℝ) * if ht : t < L - 1 then ‖H_hop ⟨t, ht⟩‖ else 1) by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht' : t < L - 1 := Finset.mem_range.mp ht
    simp only [Nat.zero_add, ht', ↓reduceDIte]
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_unitary_sub_one_le_two (hΘ _)) (norm_nonneg _))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [channelPhysics_def]
  have hpow : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  let D := descProd (fun p ↦ if hp : p < L - 1 then
    H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) 0 (L - 1)
  have h1 := (Matrix.l2_opNorm_mul (H_RI_L * (Θ ⟨L - 1, by omega⟩ - 1) * D) H_IT_1).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ D) (norm_nonneg _))
  have h2 : ‖H_RI_L * (Θ ⟨L - 1, by omega⟩ - 1)‖ ≤ ‖H_RI_L‖ * 2 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (l2_opNorm_unitary_sub_one_le_two (hΘ _)) (norm_nonneg _))
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul h2 hdesc (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (by positivity))) (norm_nonneg _)).trans_eq (by rw [hpow]; ring))

/-- Convergence of the channel-gain sequence produced by iterating Algorithm 1 over any unitary
constraint set `S ⊆ Matrix.unitaryGroup (Fin N_I) ℂ`. -/
theorem alg1Iter_tendsto_gain {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ)) (hS : S ⊆ Matrix.unitaryGroup (Fin N_I) ℂ)
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * (M - 1) * H_IT‖ ^ 2 ≤ ‖H_RI * (update H_RI H_IT M - 1) * H_IT‖ ^ 2)
    (Θ₀ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ₀ : ∀ ℓ, Θ₀ ℓ ∈ S) :
    let seq : ℕ → Fin L → Matrix (Fin N_I) (Fin N_I) ℂ :=
      fun t ↦ (alg1Sweep H_RI_L H_hop H_IT_1 update)^[t] Θ₀
    let gain : ℕ → ℝ := fun t ↦ ‖channelPhysics hL H_RI_L H_hop H_IT_1 (seq t)‖ ^ 2
    Monotone gain ∧ Filter.Tendsto gain Filter.atTop (nhds (⨆ t : ℕ, gain t)) := by
  intro seq gain
  have hmem : ∀ t ℓ, seq t ℓ ∈ S := fun t ↦ by
    induction t with
    | zero => exact hΘ₀
    | succ t ih =>
      intro ℓ; simpa [seq, Function.iterate_succ_apply'] using
        (alg1Sweep_monotone hL H_RI_L H_hop H_IT_1 S update hupd (seq t) ih).1 ℓ
  have hmono : Monotone gain := monotone_nat_of_le_succ fun t ↦ by
    simpa [gain, seq, Function.iterate_succ_apply'] using
      (alg1Sweep_monotone hL H_RI_L H_hop H_IT_1 S update hupd (seq t) (hmem t)).2
  refine ⟨hmono, tendsto_atTop_ciSup hmono ⟨((2 : ℝ) ^ L * ‖H_RI_L‖ *
    (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖) ^ 2, by
    rintro _ ⟨t, rfl⟩
    exact l2_opNorm_channelPhysics_sq_le_coarse hL H_RI_L H_hop H_IT_1 (seq t)
      fun ℓ ↦ hS (hmem t ℓ)⟩⟩

/-- Instantiation of Algorithm 1 convergence on D-RIS scattering matrices `Θ_ℓ = diagPhase θ_ℓ`
using the closed-form alternating update `dRISMatrixUpdate`. -/
theorem alg1DRISIter_tendsto_gain {N_T N_R L N_I : ℕ} (hL : 1 ≤ L) (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (θ₀ : Fin L → Fin N_I → ℝ) :
    let seq : ℕ → Fin L → Matrix (Fin N_I) (Fin N_I) ℂ := fun t ↦
      (alg1Sweep H_RI_L H_hop H_IT_1 (dRISMatrixUpdate hNR hNT))^[t] (fun ℓ ↦ diagPhase (θ₀ ℓ))
    let gain : ℕ → ℝ := fun t ↦ ‖channelPhysics hL H_RI_L H_hop H_IT_1 (seq t)‖ ^ 2
    Monotone gain ∧ Filter.Tendsto gain Filter.atTop (nhds (⨆ t : ℕ, gain t)) :=
  alg1Iter_tendsto_gain hL H_RI_L H_hop H_IT_1 {M | ∃ θ : Fin N_I → ℝ, M = diagPhase θ}
    (by rintro M ⟨θ, rfl⟩; exact diagPhase_mem_unitaryGroup θ) (dRISMatrixUpdate hNR hNT)
    (fun H_RI H_IT _ hM ↦ dRISMatrixUpdate_spec hNR hNT H_RI H_IT hM)
    (fun ℓ ↦ diagPhase (θ₀ ℓ)) (fun ℓ ↦ ⟨θ₀ ℓ, rfl⟩)

end PhysicsCompliantAlgorithm

/-! ### Widely Used Alternating Optimization Algorithm -/

section WidelyUsedAlgorithm

/-- Single inner alternating iteration `(u, v, θ) ↦ (u', v', θ')` for the widely used single-RIS
D-RIS subproblem: updates `θ'` via `widelyUsedStepIPhase` for fixed `(u, v)`, then updates
`(u', v')` as unit dominant singular vectors of `H'_{RI} diagPhase θ' H'_{IT}`. -/
noncomputable def widelyUsedDRISInnerStep {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (state : EuclideanSpace ℂ (Fin N_R) × EuclideanSpace ℂ (Fin N_T) × (Fin N_I → ℝ)) :
    EuclideanSpace ℂ (Fin N_R) × EuclideanSpace ℂ (Fin N_T) × (Fin N_I → ℝ) :=
  let θ' := widelyUsedStepIPhase (H_RIᵀ *ᵥ state.1.ofLp) (H_IT *ᵥ state.2.1.ofLp)
  let hdom := exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * diagPhase θ' * H_IT)
  (hdom.choose_spec.choose, hdom.choose_spec.choose_spec.choose, θ')

/-- One inner alternating step for the widely used channel produces unit vectors `(u', v')`,
attains `|u' (H'_{RI} diagPhase θ' H'_{IT}) v'|^2 = ‖H'_{RI} diagPhase θ' H'_{IT}‖^2`, and does
not decrease the bilinear objective from any unit `(u, v)`. -/
theorem widelyUsedDRISInnerStep_monotone {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    {u : EuclideanSpace ℂ (Fin N_R)} {v : EuclideanSpace ℂ (Fin N_T)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (θ : Fin N_I → ℝ) :
    let next := widelyUsedDRISInnerStep hNR hNT H_RI H_IT (u, v, θ)
    ‖next.1‖ = 1 ∧ ‖next.2.1‖ = 1 ∧
      ‖next.1.ofLp ⬝ᵥ ((H_RI * diagPhase next.2.2 * H_IT) *ᵥ next.2.1.ofLp)‖ ^ 2 =
        ‖H_RI * diagPhase next.2.2 * H_IT‖ ^ 2 ∧
      ‖u.ofLp ⬝ᵥ ((H_RI * diagPhase θ * H_IT) *ᵥ v.ofLp)‖ ^ 2 ≤
        ‖H_RI * diagPhase next.2.2 * H_IT‖ ^ 2 := by
  dsimp only [widelyUsedDRISInnerStep]
  let g_RI := H_RIᵀ *ᵥ u.ofLp
  let g_IT := H_IT *ᵥ v.ofLp
  let θ' := widelyUsedStepIPhase g_RI g_IT
  rcases (exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * diagPhase θ' * H_IT)).choose_spec.choose_spec.choose_spec with
    ⟨_, hu', hv', _, _, _, _, hsq'⟩
  refine ⟨hu', hv', hsq', (?_ : _ ≤ ‖u.ofLp ⬝ᵥ ((H_RI * diagPhase θ' * H_IT) *ᵥ v.ofLp)‖ ^ 2
    ).trans (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv)⟩
  rw [bilinear_widelyUsed_eq H_RI (diagPhase θ) H_IT u.ofLp v.ofLp,
    bilinear_widelyUsed_eq H_RI (diagPhase θ') H_IT u.ofLp v.ofLp]
  have hopt := widelyUsedStepIPhase_optimal g_RI g_IT
  exact (hopt.1 θ).trans_eq hopt.2.symm

/-- Single-RIS D-RIS matrix update for the widely used model: extracts unit dominant singular
vectors of `H'_{RI} Θ H'_{IT}` and applies `widelyUsedStepIPhase`. -/
noncomputable def widelyUsedDRISMatrixUpdate {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ_curr : Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_I) (Fin N_I) ℂ :=
  let hdom := exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * Θ_curr * H_IT)
  let u := hdom.choose_spec.choose
  let v := hdom.choose_spec.choose_spec.choose
  diagPhase (widelyUsedStepIPhase (H_RIᵀ *ᵥ u.ofLp) (H_IT *ᵥ v.ofLp))

/-- `widelyUsedDRISMatrixUpdate` outputs a D-RIS matrix and never decreases
`‖H'_{RI} Θ H'_{IT}‖^2` when starting from a D-RIS matrix `Θ_curr = diagPhase θ`. -/
theorem widelyUsedDRISMatrixUpdate_spec {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    {Θ_curr : Matrix (Fin N_I) (Fin N_I) ℂ} (hD : ∃ θ : Fin N_I → ℝ, Θ_curr = diagPhase θ) :
    (∃ θ' : Fin N_I → ℝ, widelyUsedDRISMatrixUpdate hNR hNT H_RI H_IT Θ_curr = diagPhase θ') ∧
      ‖H_RI * Θ_curr * H_IT‖ ^ 2 ≤
        ‖H_RI * widelyUsedDRISMatrixUpdate hNR hNT H_RI H_IT Θ_curr * H_IT‖ ^ 2 := by
  rcases hD with ⟨θ, rfl⟩; dsimp only [widelyUsedDRISMatrixUpdate]
  rcases (exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT
    (H_RI * diagPhase θ * H_IT)).choose_spec.choose_spec.choose_spec with
    ⟨_, hu, hv, _, _, _, _, hsq⟩
  exact ⟨⟨_, rfl⟩,
    hsq.symm.trans_le (widelyUsedDRISInnerStep_monotone hNR hNT H_RI H_IT hu hv θ).2.2.2⟩

/-- One outer cyclic coordinate sweep of the Section VII-B widely used adaptation of Algorithm 1
across RIS indices `0, 1, ..., L - 1`. -/
noncomputable def alg1WidelyUsedSweep {N_T N_R L N_I : ℕ} (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ :=
  (List.finRange L).foldl (fun cur ℓ ↦ Function.update cur ℓ
    (update (equivWidelyUsedRI H_RI_L H_hop cur ℓ)
      (equivWidelyUsedIT H_hop H_IT_1 cur ℓ) (cur ℓ))) Θ

private lemma alg1WidelyUsedSweep_foldl_monotone {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ))
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * M * H_IT‖ ^ 2 ≤ ‖H_RI * update H_RI H_IT M * H_IT‖ ^ 2)
    (xs : List (Fin L)) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ : ∀ ℓ, Θ ℓ ∈ S) :
    let step := fun cur ℓ ↦ Function.update cur ℓ
      (update (equivWidelyUsedRI H_RI_L H_hop cur ℓ)
        (equivWidelyUsedIT H_hop H_IT_1 cur ℓ) (cur ℓ))
    (∀ ℓ, (xs.foldl step Θ) ℓ ∈ S) ∧
      ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 (xs.foldl step Θ)‖ ^ 2 := by
  induction xs generalizing Θ with
  | nil => exact ⟨hΘ, le_rfl⟩
  | cons ℓ xs ih =>
    have hM' := hupd (equivWidelyUsedRI H_RI_L H_hop Θ ℓ) (equivWidelyUsedIT H_hop H_IT_1 Θ ℓ)
      (Θ ℓ) (hΘ ℓ)
    let Θ' := Function.update Θ ℓ
      (update (equivWidelyUsedRI H_RI_L H_hop Θ ℓ) (equivWidelyUsedIT H_hop H_IT_1 Θ ℓ) (Θ ℓ))
    have hΘ' : ∀ m, Θ' m ∈ S := fun m ↦ by
      by_cases hm : m = ℓ
      · subst hm; simpa [Θ'] using hM'.1
      · simp [Θ', Function.update_of_ne hm, hΘ m]
    have hgain : ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ'‖ ^ 2 := by
      rw [channelWidelyUsed_eq_equiv_single_ris hL H_RI_L H_hop H_IT_1 Θ ℓ,
        channelWidelyUsed_eq_equiv_single_ris hL H_RI_L H_hop H_IT_1 Θ' ℓ,
        equivWidelyUsedRI_update_self, equivWidelyUsedIT_update_self]
      simpa [Θ'] using hM'.2
    exact ⟨(ih Θ' hΘ').1, hgain.trans (ih Θ' hΘ').2⟩

/-- One cyclic sweep of the Section VII-B widely used adaptation of Algorithm 1 preserves membership
in `S` and never decreases the widely used channel gain `‖H'(Θ)‖^2`. -/
theorem alg1WidelyUsedSweep_monotone {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ))
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * M * H_IT‖ ^ 2 ≤ ‖H_RI * update H_RI H_IT M * H_IT‖ ^ 2)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ : ∀ ℓ, Θ ℓ ∈ S) :
    (∀ ℓ, alg1WidelyUsedSweep H_RI_L H_hop H_IT_1 update Θ ℓ ∈ S) ∧
      ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
        ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1
          (alg1WidelyUsedSweep H_RI_L H_hop H_IT_1 update Θ)‖ ^ 2 :=
  alg1WidelyUsedSweep_foldl_monotone hL H_RI_L H_hop H_IT_1 S update hupd (List.finRange L) Θ hΘ

/-- Convergence of the widely used channel-gain sequence produced by iterating Section VII-B's
adaptation of Algorithm 1 over any unitary constraint set `S ⊆ Matrix.unitaryGroup (Fin N_I) ℂ`.
-/
theorem alg1WidelyUsedIter_tendsto_gain {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ)) (hS : S ⊆ Matrix.unitaryGroup (Fin N_I) ℂ)
    (update : Matrix (Fin N_R) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_T) ℂ →
      Matrix (Fin N_I) (Fin N_I) ℂ → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hupd : ∀ H_RI H_IT M, M ∈ S → update H_RI H_IT M ∈ S ∧
      ‖H_RI * M * H_IT‖ ^ 2 ≤ ‖H_RI * update H_RI H_IT M * H_IT‖ ^ 2)
    (Θ₀ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (hΘ₀ : ∀ ℓ, Θ₀ ℓ ∈ S) :
    let seq : ℕ → Fin L → Matrix (Fin N_I) (Fin N_I) ℂ :=
      fun t ↦ (alg1WidelyUsedSweep H_RI_L H_hop H_IT_1 update)^[t] Θ₀
    let gain : ℕ → ℝ := fun t ↦ ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 (seq t)‖ ^ 2
    Monotone gain ∧ Filter.Tendsto gain Filter.atTop (nhds (⨆ t : ℕ, gain t)) := by
  intro seq gain
  have hmem : ∀ t ℓ, seq t ℓ ∈ S := fun t ↦ by
    induction t with
    | zero => exact hΘ₀
    | succ t ih =>
      intro ℓ; simpa [seq, Function.iterate_succ_apply'] using
        (alg1WidelyUsedSweep_monotone hL H_RI_L H_hop H_IT_1 S update hupd (seq t) ih).1 ℓ
  have hmono : Monotone gain := monotone_nat_of_le_succ fun t ↦ by
    simpa [gain, seq, Function.iterate_succ_apply'] using
      (alg1WidelyUsedSweep_monotone hL H_RI_L H_hop H_IT_1 S update hupd (seq t) (hmem t)).2
  refine ⟨hmono, tendsto_atTop_ciSup hmono ⟨‖H_RI_L‖ ^ 2 *
    (∏ p : Fin (L - 1), ‖H_hop p‖ ^ 2) * ‖H_IT_1‖ ^ 2, by
    rintro _ ⟨t, rfl⟩
    exact l2_opNorm_channelWidelyUsed_sq_le hL H_RI_L H_hop H_IT_1 (seq t)
      fun ℓ ↦ hS (hmem t ℓ)⟩⟩

/-- Instantiation of Section VII-B Algorithm 1 convergence for the widely used channel on D-RIS
scattering matrices `Θ_ℓ = diagPhase θ_ℓ` using `widelyUsedDRISMatrixUpdate`. -/
theorem alg1WidelyUsedDRISIter_tendsto_gain {N_T N_R L N_I : ℕ} (hL : 1 ≤ L)
    (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (θ₀ : Fin L → Fin N_I → ℝ) :
    let seq : ℕ → Fin L → Matrix (Fin N_I) (Fin N_I) ℂ := fun t ↦
      (alg1WidelyUsedSweep H_RI_L H_hop H_IT_1 (widelyUsedDRISMatrixUpdate hNR hNT))^[t]
        (fun ℓ ↦ diagPhase (θ₀ ℓ))
    let gain : ℕ → ℝ := fun t ↦ ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 (seq t)‖ ^ 2
    Monotone gain ∧ Filter.Tendsto gain Filter.atTop (nhds (⨆ t : ℕ, gain t)) :=
  alg1WidelyUsedIter_tendsto_gain hL H_RI_L H_hop H_IT_1 {M | ∃ θ : Fin N_I → ℝ, M = diagPhase θ}
    (by rintro M ⟨θ, rfl⟩; exact diagPhase_mem_unitaryGroup θ) (widelyUsedDRISMatrixUpdate hNR hNT)
    (fun H_RI H_IT _ hM ↦ widelyUsedDRISMatrixUpdate_spec hNR hNT H_RI H_IT hM)
    (fun ℓ ↦ diagPhase (θ₀ ℓ)) (fun ℓ ↦ ⟨θ₀ ℓ, rfl⟩)

end WidelyUsedAlgorithm

end Papers.arxiv_2411_06309
