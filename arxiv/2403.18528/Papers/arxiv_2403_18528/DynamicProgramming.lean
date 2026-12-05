module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.BellmanMoments

import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Dynamic Programming Value Functions and Optimal Policies

Constructs the backward dynamic programming value coefficients $h_t(\Lambda_t, \bm{f}_t)$ and
post-signal value coefficients $h_{t+}(\Lambda_t, \bm{\lambda}_t, \bm{f}_t, \tilde{\bm{s}}_{t+})$,
establishes joint continuity, strict positivity, and explicit upper bounds, and constructs the
Borel-measurable optimal attention allocation policy $\bm{\lambda}_t^\star$ and linear feedback
control policy $\bm{u}_{t+}^\star$ (Section 3 of Cui, Gao, and Kong, `arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.dpValueCoeff`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpPostVal`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpPreVal`: dynamic programming value
  coefficients and stage expectations.
- `Papers.arxiv_2403_18528.AttentionLQProblem.dpOptAttnAlloc`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpOptCtrl`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpOptPolicy`: optimal attention allocation
  policy $\bm{\lambda}_t^\star$, optimal control $\bm{u}_{t+}^\star$, and admissible policy pair.
- `Papers.arxiv_2403_18528.AttentionLQProblem.continuous_dpValueCoeff`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpValueCoeff_pos`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.dpValueCoeff_le`: regularity and bounds of
  $h_t(\Lambda_t, \bm{f}_t)$.

## Source correspondence

- Section 3, Theorem 3.1 (`thm:opt`) backward value recursion and optimal policies:
  all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section PosDefAndContinuityHelpers

private lemma measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (fun A : Matrix m m ℝ ↦ A⁻¹) := by
  have hformula : (fun A : Matrix m m ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j; simp [Matrix.inv_def]
  rw [hformula]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

private lemma continuous_min_over_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {G : X → Y → ℝ} (hG : Continuous (Function.uncurry G))
    {v : X → ℝ} (hv : ∀ x : X, ∃ y ∈ K, v x = G x y ∧ ∀ z ∈ K, v x ≤ G x z) :
    Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y₀, hy₀K, hv₀, hmin₀⟩ := hv x₀
  have hUpper : ∀ᶠ x in 𝓝 x₀, v x < v x₀ + ε := by
    have hcont_y₀ : ContinuousAt (fun x ↦ G x y₀) x₀ :=
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt
    filter_upwards [hcont_y₀.eventually (gt_mem_nhds (by linarith : G x₀ y₀ < v x₀ + ε))]
      with x hx
    exact lt_of_le_of_lt ((hv x).choose_spec.2.2 y₀ hy₀K) hx
  have hLower : ∀ᶠ x in 𝓝 x₀, v x₀ - ε < v x := by
    let W : Set (X × Y) := {p : X × Y | v x₀ - ε < G p.1 p.2}
    have hW_open : IsOpen W := isOpen_lt continuous_const hG
    have hsub : {x₀} ×ˢ K ⊆ W := by
      rintro ⟨x, y⟩ ⟨rfl, hyK⟩
      exact lt_of_lt_of_le (sub_lt_self _ hε) (hmin₀ y hyK)
    obtain ⟨U, V, hUo, _, hx₀U, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK hW_open hsub
    filter_upwards [hUo.mem_nhds (hx₀U rfl)] with x hxU
    obtain ⟨y, hyK, hvy, _⟩ := hv x
    rw [hvy]
    exact hUV (Set.mk_mem_prod hxU (hKV hyK))
  filter_upwards [hUpper, hLower] with x hxU hxL
  simpa only [Real.dist_eq, abs_lt] using ⟨by linarith, by linarith⟩

private lemma dotProduct_conj_mulVec {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) (S : Matrix b b ℝ) (v : a → ℝ) :
    v ⬝ᵥ ((M * S * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v)) := by
  calc v ⬝ᵥ ((M * S * Mᵀ) *ᵥ v)
      = v ⬝ᵥ (M *ᵥ (S *ᵥ (Mᵀ *ᵥ v))) := by simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (v ᵥ* M) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v)) := dotProduct_mulVec _ _ _
    _ = (Mᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v)) := by rw [← Matrix.mulVec_transpose M v]

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Under `HasPosDefPostReturnCov P`, the posterior return covariance matrix `P.postReturnCov lam`
is positive definite for every vector `lam : Fin k → ℝ`. -/
lemma posDef_postReturnCov_all [HasPosDefPostReturnCov P] (lam : Fin k → ℝ) :
    (P.postReturnCov lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (P.posSemidef_postReturnCov lam).isHermitian ?_
  intro u hu
  by_contra hle
  have hnonpos : star u ⬝ᵥ P.postReturnCov lam *ᵥ u ≤ 0 := not_lt.mp hle
  have hnonneg : 0 ≤ star u ⬝ᵥ P.postReturnCov lam *ᵥ u :=
    (P.posSemidef_postReturnCov lam).dotProduct_mulVec_nonneg u
  have hzero : u ⬝ᵥ (P.postReturnCov lam *ᵥ u) = 0 := by
    simpa only [star_trivial] using le_antisymm hnonpos hnonneg
  let w : Fin k → ℝ := P.Dᵀ *ᵥ u
  have hsplit : u ⬝ᵥ (P.postReturnCov lam *ᵥ u) =
      w ⬝ᵥ (P.postFactorCov lam *ᵥ w) + u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
    rw [postReturnCov_def, Matrix.add_mulVec, dotProduct_add, dotProduct_conj_mulVec]
  have hw_nn : 0 ≤ w ⬝ᵥ (P.postFactorCov lam *ᵥ w) := by
    simpa only [star_trivial] using (P.posSemidef_postFactorCov lam).dotProduct_mulVec_nonneg w
  have heps_nn : 0 ≤ u ⬝ᵥ (P.sigmaEps *ᵥ u) := by
    simpa only [star_trivial] using P.sigmaEps_posSemidef.dotProduct_mulVec_nonneg u
  have hw0 : w ⬝ᵥ (P.postFactorCov lam *ᵥ w) = 0 := by linarith
  have heps0 : u ⬝ᵥ (P.sigmaEps *ᵥ u) = 0 := by linarith
  let H := signalObsMat P.theta lam
  let K := P.signalGain lam
  have hjoseph : P.postFactorCov lam =
      (1 - K * H) * P.sigmaEta * (1 - K * H)ᵀ + K * P.signalBaseCov * Kᵀ := by
    dsimp only [H, K]; rw [postFactorCov_def, signalGain_def]
    exact kalmanMeasUpdateCov_eq_joseph (signalObsMat P.theta lam)
      P.sigmaEta_posSemidef P.posDef_signalBaseCov
  have hJquad : w ⬝ᵥ (P.postFactorCov lam *ᵥ w) =
      ((1 - K * H)ᵀ *ᵥ w) ⬝ᵥ (P.sigmaEta *ᵥ ((1 - K * H)ᵀ *ᵥ w)) +
        (Kᵀ *ᵥ w) ⬝ᵥ (P.signalBaseCov *ᵥ (Kᵀ *ᵥ w)) := by
    rw [hjoseph, Matrix.add_mulVec, dotProduct_add,
      dotProduct_conj_mulVec (1 - K * H) P.sigmaEta w,
      dotProduct_conj_mulVec K P.signalBaseCov w]
  have h1_nn : 0 ≤ ((1 - K * H)ᵀ *ᵥ w) ⬝ᵥ (P.sigmaEta *ᵥ ((1 - K * H)ᵀ *ᵥ w)) := by
    simpa only [star_trivial] using P.sigmaEta_posSemidef.dotProduct_mulVec_nonneg _
  have h2_nn : 0 ≤ (Kᵀ *ᵥ w) ⬝ᵥ (P.signalBaseCov *ᵥ (Kᵀ *ᵥ w)) := by
    simpa only [star_trivial] using P.posDef_signalBaseCov.posSemidef.dotProduct_mulVec_nonneg _
  have h2_0 : (Kᵀ *ᵥ w) ⬝ᵥ (P.signalBaseCov *ᵥ (Kᵀ *ᵥ w)) = 0 := by linarith
  have hKtw : Kᵀ *ᵥ w = 0 := by
    by_contra hnz
    have hpos := P.posDef_signalBaseCov.dotProduct_mulVec_pos hnz
    simp only [star_trivial] at hpos; linarith
  have h1_eq : (1 - K * H)ᵀ *ᵥ w = w := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hKtw, Matrix.mulVec_zero, sub_zero]
  have hw_eta0 : w ⬝ᵥ (P.sigmaEta *ᵥ w) = 0 := by
    have h1_0 : ((1 - K * H)ᵀ *ᵥ w) ⬝ᵥ (P.sigmaEta *ᵥ ((1 - K * H)ᵀ *ᵥ w)) = 0 := by linarith
    simpa only [h1_eq] using h1_0
  have hprior0 : u ⬝ᵥ (P.priorReturnCov *ᵥ u) = 0 := by
    rw [priorReturnCov_def, Matrix.add_mulVec, dotProduct_add,
      dotProduct_conj_mulVec P.D P.sigmaEta u, hw_eta0, heps0, add_zero]
  have hprior_pos := (posDef_priorReturnCov_of_hasPosDefPostReturnCov P).dotProduct_mulVec_pos hu
  simp only [star_trivial] at hprior_pos; linarith

private lemma signalObsMat_clampPos (lam : Fin k → ℝ) :
    signalObsMat P.theta (fun j ↦ max 0 (lam j)) = signalObsMat P.theta lam := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [signalObsMat_def, Matrix.diagonal_apply_eq]
    by_cases h0 : 0 ≤ lam i
    · rw [max_eq_right h0]
    · have hlt : lam i < 0 := not_le.mp h0
      have hexp : Real.exp (lam i * P.theta i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le (P.theta_pos i).le)
      rw [max_eq_left hlt.le, zero_mul, Real.exp_zero, sub_self, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hexp)]
  · simp [signalObsMat_def, hij]

/-- Strict positive definiteness of the Bellman block quadratic matrix for arbitrary
`lam : Fin k → ℝ` and `0 ≤ ΛNext`. -/
lemma posDef_dpBlockCost_all [HasPosDefPostReturnCov P] (t : Fin T)
    {h : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry h))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ h Λ f ∧ h Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < h Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (stageCostMatrix (P.A t + P.dpReturnSecondMoment h lam f sNorm ΛNext)
      (P.p t + P.a t • P.dpReturnFirstMoment h lam f sNorm ΛNext)
      (P.q t + P.a t ^ 2 * P.dpWeightExpectation h lam f sNorm ΛNext)).PosDef := by
  let lamPos : Fin k → ℝ := fun j ↦ max 0 (lam j)
  let ΛBig : ℝ := max P.lambda0 (∑ j, lamPos j)
  let P' : AttentionLQProblem n k T :=
    { P with
      lambda0 := ΛBig
      lambda0_nonneg := le_max_of_le_left P.lambda0_nonneg }
  have hPD' : HasPosDefPostReturnCov P' := ⟨fun μ _ ↦ P.posDef_postReturnCov_all μ⟩
  have hlamPos : lamPos ∈ attentionSimplex k P'.lambda0 :=
    ⟨fun j ↦ le_max_left 0 (lam j), le_max_right _ _⟩
  have hObs : signalObsMat P'.theta lamPos = signalObsMat P.theta lam :=
    P.signalObsMat_clampPos lam
  have hBase : P'.signalBaseCov = P.signalBaseCov := rfl
  have hlaw : P'.postFactorLaw lamPos f sNorm = P.postFactorLaw lam f sNorm := by
    simp [P', postFactorLaw_def, postFactorCov_def, postFactorMean_def, priorFactorMean_def,
      signalGain_def, hBase, hObs]
  have hM22 : P'.dpReturnSecondMoment h lamPos f sNorm ΛNext =
      P.dpReturnSecondMoment h lam f sNorm ΛNext := by simp [P', dpReturnSecondMoment_def, hlaw]
  have hm1 : P'.dpReturnFirstMoment h lamPos f sNorm ΛNext =
      P.dpReturnFirstMoment h lam f sNorm ΛNext := by simp [P', dpReturnFirstMoment_def, hlaw]
  have hm0 : P'.dpWeightExpectation h lamPos f sNorm ΛNext =
      P.dpWeightExpectation h lam f sNorm ΛNext := by simp [P', dpWeightExpectation_def, hlaw]
  simpa only [P', hM22, hm1, hm0] using
    @posDef_dpBlockCost n k T P' hPD' t h C hC hh_cont hh_bound hh_pos lamPos hlamPos f sNorm
      ΛNext hΛNext

end AttentionLQProblem

end PosDefAndContinuityHelpers

section BackwardRecursion

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Bellman quadratic gain matrix
$\bm{A}_t + E_{t+}[h_{t+1}(\Lambda', \bm{f}_{t+1}) \bm{b}_{t+1} \bm{b}_{t+1}^\top]$. -/
noncomputable def dpGainMatrix (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.A t + P.dpReturnSecondMoment hNext lam f sNorm ΛNext

/-- Definitional unfolding of `dpGainMatrix`. -/
lemma dpGainMatrix_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpGainMatrix t hNext lam f sNorm ΛNext =
      P.A t + P.dpReturnSecondMoment hNext lam f sNorm ΛNext :=
  rfl

/-- Bellman quadratic cross vector
$\bm{p}_t + a_{t+1} E_{t+}[h_{t+1}(\Lambda', \bm{f}_{t+1}) \bm{b}_{t+1}]$. -/
noncomputable def dpCrossVec (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : Fin n → ℝ :=
  P.p t + P.a t • P.dpReturnFirstMoment hNext lam f sNorm ΛNext

/-- Definitional unfolding of `dpCrossVec`. -/
lemma dpCrossVec_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpCrossVec t hNext lam f sNorm ΛNext =
      P.p t + P.a t • P.dpReturnFirstMoment hNext lam f sNorm ΛNext :=
  rfl

/-- Bellman quadratic state scalar coefficient
$q_t + a_{t+1}^2 E_{t+}[h_{t+1}(\Lambda', \bm{f}_{t+1})]$. -/
noncomputable def dpStateCoeff (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) : ℝ :=
  P.q t + P.a t ^ 2 * P.dpWeightExpectation hNext lam f sNorm ΛNext

/-- Definitional unfolding of `dpStateCoeff`. -/
lemma dpStateCoeff_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (lam f sNorm : Fin k → ℝ) (ΛNext : ℝ) :
    P.dpStateCoeff t hNext lam f sNorm ΛNext =
      P.q t + P.a t ^ 2 * P.dpWeightExpectation hNext lam f sNorm ΛNext :=
  rfl

/-- Post-signal Bellman Schur-complement coefficient
$h_{t+}(\Lambda, \bm{\lambda}, \bm{f}, \tilde{\bm{s}})$ evaluated at
$\Lambda' = \max(0, \Lambda - \sum_j \lambda_j)$. -/
noncomputable def dpPostVal (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (lam f sNorm : Fin k → ℝ) : ℝ :=
  let ΛNext := max 0 (Λ - ∑ j, lam j)
  let M22 := P.dpGainMatrix t hNext lam f sNorm ΛNext
  let m1 := P.dpCrossVec t hNext lam f sNorm ΛNext
  let m0 := P.dpStateCoeff t hNext lam f sNorm ΛNext
  m0 - m1 ⬝ᵥ (M22⁻¹ *ᵥ m1)

/-- Definitional unfolding of `dpPostVal`. -/
lemma dpPostVal_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (lam f sNorm : Fin k → ℝ) :
    P.dpPostVal t hNext Λ lam f sNorm =
      let ΛNext := max 0 (Λ - ∑ j, lam j)
      let M22 := P.dpGainMatrix t hNext lam f sNorm ΛNext
      let m1 := P.dpCrossVec t hNext lam f sNorm ΛNext
      let m0 := P.dpStateCoeff t hNext lam f sNorm ΛNext
      m0 - m1 ⬝ᵥ (M22⁻¹ *ᵥ m1) :=
  rfl

/-- Pre-signal stage attention objective
$E_t[h_{t+}(\max(0, \Lambda), \bm{\lambda}, \bm{f}, \tilde{\bm{s}})]$ under `signalLaw P lam f`. -/
noncomputable def dpPreVal (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (f lam : Fin k → ℝ) : ℝ :=
  ∫ sVec : EuclideanSpace ℝ (Fin k), P.dpPostVal t hNext (max 0 Λ) lam f sVec.ofLp
    ∂(P.signalLaw lam f)

/-- Definitional unfolding of `dpPreVal`. -/
lemma dpPreVal_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (f lam : Fin k → ℝ) :
    P.dpPreVal t hNext Λ f lam =
      ∫ sVec : EuclideanSpace ℝ (Fin k), P.dpPostVal t hNext (max 0 Λ) lam f sVec.ofLp
        ∂(P.signalLaw lam f) :=
  rfl

/-- Measurable attention minimizer for one Bellman stage over `attentionSimplex k Λ`. -/
noncomputable def dpStageOptAlloc (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ) :
    ℝ → (Fin k → ℝ) → (Fin k → ℝ) := by
  classical
  exact if h : ∃ opt : ℝ → (Fin k → ℝ) → (Fin k → ℝ),
      Measurable (Function.uncurry opt) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, opt Λ f ∈ attentionSimplex k Λ) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
          P.dpPreVal t hNext Λ f (opt Λ f) ≤ P.dpPreVal t hNext Λ f lam)
    then h.choose
    else fun _ _ ↦ 0

/-- Optimal pre-signal stage value coefficient
$h_t(\Lambda, \bm{f}) = \min_{\bm{\lambda} \in \Delta_{\mathrm{att}}(\max(0, \Lambda))}
E_t[h_{t+}(\max(0, \Lambda), \bm{\lambda}, \bm{f}, \tilde{\bm{s}})]$. -/
noncomputable def dpStageVal (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) : ℝ :=
  P.dpPreVal t hNext (max 0 Λ) f (P.dpStageOptAlloc t hNext (max 0 Λ) f)

/-- Definitional unfolding of `dpStageVal`. -/
lemma dpStageVal_def (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpStageVal t hNext Λ f =
      P.dpPreVal t hNext (max 0 Λ) f (P.dpStageOptAlloc t hNext (max 0 Λ) f) :=
  rfl

/-- Congruence of `dpStageOptAlloc` whenever `dpPreVal` agrees across two problem instances. -/
lemma dpStageOptAlloc_congr {Q : AttentionLQProblem n k T} (t : Fin T)
    {hP hQ : ℝ → (Fin k → ℝ) → ℝ} (hpre : P.dpPreVal t hP = Q.dpPreVal t hQ) :
    P.dpStageOptAlloc t hP = Q.dpStageOptAlloc t hQ := by
  classical
  simp only [dpStageOptAlloc, hpre]

/-- Congruence of `dpStageVal` whenever `dpPreVal` agrees across two problem instances. -/
lemma dpStageVal_congr {Q : AttentionLQProblem n k T} (t : Fin T)
    {hP hQ : ℝ → (Fin k → ℝ) → ℝ} (hpre : P.dpPreVal t hP = Q.dpPreVal t hQ) (Λ : ℝ)
    (f : Fin k → ℝ) :
    P.dpStageVal t hP Λ f = Q.dpStageVal t hQ Λ f := by
  rw [dpStageVal_def, dpStageVal_def, P.dpStageOptAlloc_congr t hpre, hpre]

private lemma continuous_dpArgMap :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      ((q.1.1.1 - ∑ r, q.1.2 r, q.1.1.2), (q.1.2, q.2))) :=
  (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
    (continuous_finsetSum _ fun r _ ↦
      (continuous_apply r).comp (continuous_snd.comp continuous_fst))).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

private lemma continuous_dpGainMatrix {t : Fin T} {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpGainMatrix t hNext q.1.2 q.1.1.2 q.2 (max 0 (q.1.1.1 - ∑ j, q.1.2 j))) := by
  refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
  have hcomp := (P.continuous_dpReturnSecondMoment hC hh_cont hh_bound i j).comp continuous_dpArgMap
  exact hcomp

private lemma continuous_dpCrossVec {t : Fin T} {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpCrossVec t hNext q.1.2 q.1.1.2 q.2 (max 0 (q.1.1.1 - ∑ j, q.1.2 j))) := by
  refine continuous_const.add (continuous_pi fun i ↦ continuous_const.mul ?_)
  have hcomp := (P.continuous_dpReturnFirstMoment hC hh_cont hh_bound i).comp continuous_dpArgMap
  exact hcomp

private lemma continuous_dpStateCoeff {t : Fin T} {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpStateCoeff t hNext q.1.2 q.1.1.2 q.2 (max 0 (q.1.1.1 - ∑ j, q.1.2 j))) := by
  refine continuous_const.add (continuous_const.mul ?_)
  have hcomp := (P.continuous_dpWeightExpectation hC hh_cont hh_bound).comp continuous_dpArgMap
  exact hcomp

lemma posDef_dpGainMatrix [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (lam f sNorm : Fin k → ℝ) {ΛNext : ℝ} (hΛNext : 0 ≤ ΛNext) :
    (P.dpGainMatrix t hNext lam f sNorm ΛNext).PosDef := by
  have hPD := P.posDef_dpBlockCost_all t hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hsub : (stageCostMatrix (P.dpGainMatrix t hNext lam f sNorm ΛNext)
      (P.dpCrossVec t hNext lam f sNorm ΛNext)
      (P.dpStateCoeff t hNext lam f sNorm ΛNext)).submatrix Sum.inl Sum.inl =
      P.dpGainMatrix t hNext lam f sNorm ΛNext := by ext i j; rfl
  rw [← hsub]; exact hPD.submatrix Sum.inl_injective

lemma dpPostVal_bounds [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f) (Λ : ℝ) (lam f sNorm : Fin k → ℝ) :
    0 < P.dpPostVal t hNext Λ lam f sNorm ∧
      P.dpPostVal t hNext Λ lam f sNorm ≤ P.q t + P.a t ^ 2 * C := by
  let ΛNext := max 0 (Λ - ∑ j, lam j)
  have hΛNext : 0 ≤ ΛNext := le_max_left 0 _
  have hpos := schur_complement_pos
    (P.posDef_dpBlockCost_all t hC hh_cont hh_bound hh_pos lam f sNorm hΛNext)
  have hGainPD := P.posDef_dpGainMatrix t hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
  have hquad_nn : 0 ≤ P.dpCrossVec t hNext lam f sNorm ΛNext ⬝ᵥ
      ((P.dpGainMatrix t hNext lam f sNorm ΛNext)⁻¹ *ᵥ
        P.dpCrossVec t hNext lam f sNorm ΛNext) := by
    simpa only [star_trivial] using hGainPD.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hint0 := (P.dpMoment_integrable_of_bound hC hh_cont hh_bound lam f sNorm hΛNext).1
  have hm0_le : P.dpWeightExpectation hNext lam f sNorm ΛNext ≤ C := by
    rw [dpWeightExpectation_def]
    calc ∫ fVec : EuclideanSpace ℝ (Fin k), hNext ΛNext fVec.ofLp ∂(P.postFactorLaw lam f sNorm)
        ≤ ∫ _ : EuclideanSpace ℝ (Fin k), C ∂(P.postFactorLaw lam f sNorm) :=
          integral_mono hint0 (integrable_const C) fun fVec ↦ (hh_bound ΛNext fVec.ofLp hΛNext).2
      _ = C := by simp
  have hstate_le : P.dpStateCoeff t hNext lam f sNorm ΛNext ≤ P.q t + P.a t ^ 2 * C := by
    rw [dpStateCoeff]; nlinarith [sq_nonneg (P.a t)]
  exact ⟨hpos, by change P.dpStateCoeff t hNext lam f sNorm ΛNext - _ ≤ _; linarith⟩

lemma continuous_dpPostVal [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f) :
    Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpPostVal t hNext q.1.1.1 q.1.2 q.1.1.2 q.2) := by
  have hGainCont := P.continuous_dpGainMatrix hC hh_cont hh_bound (t := t)
  have hCrossCont := P.continuous_dpCrossVec hC hh_cont hh_bound (t := t)
  have hStateCont := P.continuous_dpStateCoeff hC hh_cont hh_bound (t := t)
  have hInvCont : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      (P.dpGainMatrix t hNext q.1.2 q.1.1.2 q.2 (max 0 (q.1.1.1 - ∑ j, q.1.2 j)))⁻¹) := by
    rw [show (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        (P.dpGainMatrix t hNext q.1.2 q.1.1.2 q.2 (max 0 (q.1.1.1 - ∑ j, q.1.2 j)))⁻¹) =
        fun q ↦ (P.dpGainMatrix t hNext q.1.2 q.1.1.2 q.2
            (max 0 (q.1.1.1 - ∑ j, q.1.2 j))).det⁻¹ •
          (P.dpGainMatrix t hNext q.1.2 q.1.1.2 q.2
            (max 0 (q.1.1.1 - ∑ j, q.1.2 j))).adjugate from funext fun q ↦ by
      ext i j; simp [Matrix.inv_def], continuous_iff_continuousAt]
    intro q
    have hGainPD := P.posDef_dpGainMatrix t hC hh_cont hh_bound hh_pos q.1.2 q.1.1.2 q.2
      (le_max_left 0 (q.1.1.1 - ∑ j, q.1.2 j))
    exact (hGainCont.matrix_det.continuousAt.inv₀ hGainPD.det_pos.ne').smul
      hGainCont.matrix_adjugate.continuousAt
  exact hStateCont.sub (hCrossCont.dotProduct (hInvCont.matrix_mulVec hCrossCont))

private lemma continuous_dpPreVal [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f) :
    Continuous (fun p : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpPreVal t hNext p.1.1 p.1.2 p.2) := by
  have hPostCont := P.continuous_dpPostVal t hC hh_cont hh_bound hh_pos
  have hC' : 0 ≤ P.q t + P.a t ^ 2 * C := by nlinarith [P.q_nonneg t, sq_nonneg (P.a t)]
  have hg_cont : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpPostVal t hNext q.1.1.1 q.1.2 q.1.1.2 q.2) := hPostCont
  have hmap : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      (((q.1.1.1, q.1.1.2), q.1.2), q.2)) := by fun_prop
  simpa only [dpPreVal] using P.continuous_signalIntegral_of_bound hC' (hg_cont.comp hmap)
    fun Λ f lam sNorm _ ↦
      ⟨(P.dpPostVal_bounds t hC hh_cont hh_bound hh_pos Λ lam f sNorm).1.le,
        (P.dpPostVal_bounds t hC hh_cont hh_bound hh_pos Λ lam f sNorm).2⟩

private lemma dpPreVal_bounds [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f) (Λ : ℝ) (f lam : Fin k → ℝ) :
    0 < P.dpPreVal t hNext Λ f lam ∧ P.dpPreVal t hNext Λ f lam ≤ P.q t + P.a t ^ 2 * C := by
  have hPostCont := P.continuous_dpPostVal t hC hh_cont hh_bound hh_pos
  have hPostBound := P.dpPostVal_bounds t hC hh_cont hh_bound hh_pos
  have hg_cont : Continuous (fun sNorm : Fin k → ℝ ↦
      P.dpPostVal t hNext (max 0 Λ) lam f sNorm) := by
    let φ : (Fin k → ℝ) → ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) :=
      fun sNorm ↦ (((max 0 Λ, f), lam), sNorm)
    have hEq : (fun sNorm : Fin k → ℝ ↦ P.dpPostVal t hNext (max 0 Λ) lam f sNorm) =
        (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
          P.dpPostVal t hNext q.1.1.1 q.1.2 q.1.1.2 q.2) ∘ φ := rfl
    rw [hEq]; exact hPostCont.comp (continuous_const.prodMk continuous_id)
  have hStd : P.dpPreVal t hNext Λ f lam =
      ∫ z : EuclideanSpace ℝ (Fin k),
        P.dpPostVal t hNext (max 0 Λ) lam f
          (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
            CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    P.signalLaw_integral_eq_stdGaussian hg_cont lam f
  have hpos : 0 < P.dpPreVal t hNext Λ f lam := by
    rw [hStd]
    let Ψ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ P.dpPostVal t hNext (max 0 Λ) lam f
      (signalObsMat P.theta lam *ᵥ P.priorFactorMean f + CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
    have hΨ_cont : Continuous Ψ := hg_cont.comp
      (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).comp (by fun_prop)))
    have hΨ_int : Integrable Ψ (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
      refine (integrable_const (P.q t + P.a t ^ 2 * C)).mono' hΨ_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hb := hPostBound (max 0 Λ) lam f
        (signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
          CFC.sqrt (P.signalInnovCov lam) *ᵥ z.ofLp)
      rw [Real.norm_of_nonneg hb.1.le]; exact hb.2
    have hΨ_nn : ∀ z, 0 ≤ Ψ z := fun z ↦ (hPostBound _ _ _ _).1.le
    have hΨ_0 : Ψ 0 ≠ 0 := (hPostBound _ _ _ _).1.ne'
    let : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      stdGaussian_isOpenPosMeasure k
    exact integral_pos_of_integrable_nonneg_ne_zero hΨ_cont hΨ_int hΨ_nn hΨ_0
  have hint_sig : Integrable (fun sVec : EuclideanSpace ℝ (Fin k) ↦
      P.dpPostVal t hNext (max 0 Λ) lam f sVec.ofLp) (P.signalLaw lam f) := by
    refine (integrable_const (P.q t + P.a t ^ 2 * C)).mono'
      ((hg_cont.comp (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun sVec ↦ ?_)
    have hb := hPostBound (max 0 Λ) lam f sVec.ofLp
    rw [Real.norm_of_nonneg hb.1.le]; exact hb.2
  have hle : P.dpPreVal t hNext Λ f lam ≤ P.q t + P.a t ^ 2 * C := by
    rw [dpPreVal]
    calc ∫ sVec : EuclideanSpace ℝ (Fin k),
            P.dpPostVal t hNext (max 0 Λ) lam f sVec.ofLp ∂(P.signalLaw lam f)
        ≤ ∫ _ : EuclideanSpace ℝ (Fin k), P.q t + P.a t ^ 2 * C ∂(P.signalLaw lam f) :=
          integral_mono hint_sig (integrable_const _) fun sVec ↦ (hPostBound _ _ _ _).2
      _ = P.q t + P.a t ^ 2 * C := by simp
  exact ⟨hpos, hle⟩

private lemma dpStageStep_spec [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f) :
    Measurable (Function.uncurry (P.dpStageOptAlloc t hNext)) ∧
    (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, P.dpStageOptAlloc t hNext Λ f ∈ attentionSimplex k Λ) ∧
    (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
      P.dpPreVal t hNext Λ f (P.dpStageOptAlloc t hNext Λ f) ≤ P.dpPreVal t hNext Λ f lam) ∧
    Continuous (Function.uncurry (P.dpStageVal t hNext)) ∧
    (∀ Λ f, 0 < P.dpStageVal t hNext Λ f ∧ P.dpStageVal t hNext Λ f ≤ P.q t + P.a t ^ 2 * C) := by
  have hPreCont := P.continuous_dpPreVal t hC hh_cont hh_bound hh_pos
  have hPreBounds := P.dpPreVal_bounds t hC hh_cont hh_bound hh_pos
  have hex : ∃ opt : ℝ → (Fin k → ℝ) → (Fin k → ℝ),
      Measurable (Function.uncurry opt) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, opt Λ f ∈ attentionSimplex k Λ) ∧
        (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
          P.dpPreVal t hNext Λ f (opt Λ f) ≤ P.dpPreVal t hNext Λ f lam) :=
    exists_measurable_argmin_attentionSimplex hPreCont
  have hOpt : Measurable (Function.uncurry (P.dpStageOptAlloc t hNext)) ∧
      (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, P.dpStageOptAlloc t hNext Λ f ∈ attentionSimplex k Λ) ∧
      (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
        P.dpPreVal t hNext Λ f (P.dpStageOptAlloc t hNext Λ f) ≤ P.dpPreVal t hNext Λ f lam) := by
    classical
    rw [dpStageOptAlloc]; split_ifs; exact Classical.choose_spec hex
  have hStageCont : Continuous (Function.uncurry (P.dpStageVal t hNext)) := by
    let G : (ℝ × (Fin k → ℝ)) → (Fin k → ℝ) → ℝ := fun x mu ↦
      P.dpPreVal t hNext (max 0 x.1) x.2 (max 0 x.1 • mu)
    have hG : Continuous (Function.uncurry G) := by
      let φ : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) → (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) :=
        fun q ↦ ((max 0 q.1.1, q.1.2), max 0 q.1.1 • q.2)
      have hmax : Continuous (fun q : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦ max (0 : ℝ) q.1.1) :=
        continuous_const.max (continuous_fst.comp continuous_fst)
      have hmap : Continuous φ :=
        (hmax.prodMk (continuous_snd.comp continuous_fst)).prodMk (hmax.smul continuous_snd)
      have hG_eq : Function.uncurry G = (fun p : (ℝ × (Fin k → ℝ)) × (Fin k → ℝ) ↦
          P.dpPreVal t hNext p.1.1 p.1.2 p.2) ∘ φ := rfl
      rw [hG_eq]; exact hPreCont.comp hmap
    refine continuous_min_over_compact (isCompact_unitAttentionSimplex k) hG fun ⟨Λ, f⟩ ↦ ?_
    have hΛ' : 0 ≤ max 0 Λ := le_max_left 0 Λ
    have hmem := hOpt.2.1 hΛ' f
    rw [← smul_image_unitAttentionSimplex hΛ'] at hmem
    rcases hmem with ⟨mu, hmuK, hmu_eq⟩
    refine ⟨mu, hmuK, ?_, fun z hzK ↦ ?_⟩
    · dsimp only [Function.uncurry_apply_pair, G, dpStageVal]; rw [← hmu_eq]
    · have hz_mem : max 0 Λ • z ∈ attentionSimplex k (max 0 Λ) := by
        rw [← smul_image_unitAttentionSimplex hΛ']; exact ⟨z, hzK, rfl⟩
      dsimp only [G, dpStageVal]; exact hOpt.2.2 hΛ' f (max 0 Λ • z) hz_mem
  have hStageBounds : ∀ Λ f,
      0 < P.dpStageVal t hNext Λ f ∧ P.dpStageVal t hNext Λ f ≤ P.q t + P.a t ^ 2 * C :=
    fun Λ f ↦ hPreBounds (max 0 Λ) f (P.dpStageOptAlloc t hNext (max 0 Λ) f)
  exact ⟨hOpt.1, hOpt.2.1, hOpt.2.2, hStageCont, hStageBounds⟩

/-- Dynamic programming value function coefficient $h_t(\Lambda, \bm{f})$ defined by backward
recursion from $h_T(\Lambda, \bm{f}) = q_T$. -/
noncomputable def dpValueCoeff (t : ℕ) (Λ : ℝ) (f : Fin k → ℝ) : ℝ :=
  if ht : t < T then P.dpStageVal ⟨t, ht⟩ (dpValueCoeff (t + 1)) Λ f else P.qT
termination_by T - t

/-- Explicit deterministic upper bound sequence for `dpValueCoeff t Λ f`. -/
def dpUpperBound (t : ℕ) : ℝ :=
  if ht : t < T then P.q ⟨t, ht⟩ + P.a ⟨t, ht⟩ ^ 2 * dpUpperBound (t + 1) else P.qT
termination_by T - t

lemma dpUpperBound_T : P.dpUpperBound T = P.qT := by rw [dpUpperBound]; simp

/-- Value identity `dpUpperBound t = qT` for `T ≤ t`. -/
lemma dpUpperBound_of_ge {t : ℕ} (ht : T ≤ t) : P.dpUpperBound t = P.qT := by
  rw [dpUpperBound]; simp [not_lt.mpr ht]

lemma dpUpperBound_succ {t : ℕ} (ht : t < T) :
    P.dpUpperBound t = P.q ⟨t, ht⟩ + P.a ⟨t, ht⟩ ^ 2 * P.dpUpperBound (t + 1) := by
  rw [dpUpperBound]; simp [ht]

lemma dpUpperBound_pos (t : ℕ) : 0 < P.dpUpperBound t := by
  by_cases ht : t < T
  · have ih := dpUpperBound_pos (t + 1); rw [P.dpUpperBound_succ ht]
    have hq := P.q_nonneg ⟨t, ht⟩; have ha := sq_pos_iff.mpr (P.a_pos ⟨t, ht⟩).ne'; nlinarith
  · rw [dpUpperBound]; simp [ht, P.qT_pos]
termination_by T - t

/-- Terminal value identity $h_T(\Lambda, \bm{f}) = q_T$. -/
@[simp] lemma dpValueCoeff_T (Λ : ℝ) (f : Fin k → ℝ) : P.dpValueCoeff T Λ f = P.qT := by
  rw [dpValueCoeff]; simp

/-- Value identity $h_t(\Lambda, \bm{f}) = q_T$ for $t \ge T$. -/
lemma dpValueCoeff_of_ge {t : ℕ} (ht : T ≤ t) (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpValueCoeff t Λ f = P.qT := by rw [dpValueCoeff]; simp [not_lt.mpr ht]

/-- One-step backward Bellman recursion equation for $h_t(\Lambda, \bm{f})$ when $t < T$. -/
lemma dpValueCoeff_succ {t : ℕ} (ht : t < T) (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpValueCoeff t Λ f = P.dpStageVal ⟨t, ht⟩ (P.dpValueCoeff (t + 1)) Λ f := by
  rw [dpValueCoeff]; simp [ht]

/-- Joint continuity, strict positivity, and explicit upper bound for `dpValueCoeff t`. -/
lemma dpValueCoeff_properties [HasPosDefPostReturnCov P] (t : ℕ) :
    Continuous (Function.uncurry (P.dpValueCoeff t)) ∧
      (∀ Λ f, 0 < P.dpValueCoeff t Λ f) ∧ (∀ Λ f, P.dpValueCoeff t Λ f ≤ P.dpUpperBound t) := by
  by_cases ht : t < T
  · obtain ⟨ih_cont, ih_pos, ih_le⟩ := dpValueCoeff_properties (t + 1)
    have hstep := P.dpStageStep_spec ⟨t, ht⟩ (P.dpUpperBound_pos (t + 1)).le ih_cont
      (fun Λ f _ ↦ ⟨(ih_pos Λ f).le, ih_le Λ f⟩) (fun Λ f _ ↦ ih_pos Λ f)
    rw [show P.dpValueCoeff t = P.dpStageVal ⟨t, ht⟩ (P.dpValueCoeff (t + 1)) from
        funext fun Λ ↦ funext fun f ↦ P.dpValueCoeff_succ ht Λ f, P.dpUpperBound_succ ht]
    exact ⟨hstep.2.2.2.1, fun Λ f ↦ (hstep.2.2.2.2 Λ f).1, fun Λ f ↦ (hstep.2.2.2.2 Λ f).2⟩
  · rw [show P.dpValueCoeff t = fun _ _ ↦ P.qT from
        funext fun Λ ↦ funext fun f ↦ P.dpValueCoeff_of_ge (not_lt.mp ht) Λ f,
      show P.dpUpperBound t = P.qT by rw [dpUpperBound]; simp [ht]]
    exact ⟨continuous_const, fun _ _ ↦ P.qT_pos, fun _ _ ↦ le_rfl⟩
termination_by T - t

/-- Joint continuity of $(\Lambda, \bm{f}) \mapsto h_t(\Lambda, \bm{f})$. -/
theorem continuous_dpValueCoeff [HasPosDefPostReturnCov P] (t : ℕ) :
    Continuous (Function.uncurry (P.dpValueCoeff t)) := (P.dpValueCoeff_properties t).1

/-- Strict positivity $h_t(\Lambda, \bm{f}) > 0$. -/
theorem dpValueCoeff_pos [HasPosDefPostReturnCov P] (t : ℕ) (Λ : ℝ) (f : Fin k → ℝ) :
    0 < P.dpValueCoeff t Λ f := (P.dpValueCoeff_properties t).2.1 Λ f

/-- Explicit upper bound $h_t(\Lambda, \bm{f}) \le \text{dpUpperBound}_t$. -/
theorem dpValueCoeff_le [HasPosDefPostReturnCov P] (t : ℕ) (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpValueCoeff t Λ f ≤ P.dpUpperBound t :=
  (P.dpValueCoeff_properties t).2.2 Λ f

/-- Optimal attention allocation policy $\bm{\lambda}_t^\star(\Lambda_t, \bm{f}_t)$ at period
`t : Fin T`. -/
noncomputable def dpOptAttnAlloc (t : Fin T) (Λ : ℝ) (f : Fin k → ℝ) : Fin k → ℝ :=
  P.dpStageOptAlloc t (P.dpValueCoeff (t.1 + 1)) Λ f

/-- Definitional unfolding of `dpOptAttnAlloc`. -/
lemma dpOptAttnAlloc_def (t : Fin T) (Λ : ℝ) (f : Fin k → ℝ) :
    P.dpOptAttnAlloc t Λ f = P.dpStageOptAlloc t (P.dpValueCoeff (t.1 + 1)) Λ f :=
  rfl

/-- Optimal feedback control vector $\bm{u}_{t+}^\star(x_t, \Lambda_t, \bm{f}_t,
\tilde{\bm{s}}_{t+})$ at period `t : Fin T`. -/
noncomputable def dpOptCtrl (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) : Fin n → ℝ :=
  let lam := P.dpOptAttnAlloc t Λ f
  let ΛNext := max 0 (Λ - ∑ j, lam j)
  let M22 := P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext
  let m1 := P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext
  (-x) • (M22⁻¹ *ᵥ m1)

/-- Definitional unfolding of `dpOptCtrl`. -/
lemma dpOptCtrl_eq (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    P.dpOptCtrl t x Λ f sNorm =
      let lam := P.dpOptAttnAlloc t Λ f
      let ΛNext := max 0 (Λ - ∑ j, lam j)
      let M22 := P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext
      let m1 := P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext
      (-x) • (M22⁻¹ *ᵥ m1) :=
  rfl

private lemma dpStageStep_dpValueCoeff [HasPosDefPostReturnCov P] (t : Fin T) :
    Measurable (Function.uncurry (P.dpOptAttnAlloc t)) ∧
    (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, P.dpOptAttnAlloc t Λ f ∈ attentionSimplex k Λ) ∧
    (∀ {Λ : ℝ}, 0 ≤ Λ → ∀ f, ∀ lam ∈ attentionSimplex k Λ,
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f (P.dpOptAttnAlloc t Λ f) ≤
        P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f lam) ∧
    Continuous (Function.uncurry (P.dpStageVal t (P.dpValueCoeff (t.1 + 1)))) ∧
    (∀ Λ f, 0 < P.dpStageVal t (P.dpValueCoeff (t.1 + 1)) Λ f ∧
      P.dpStageVal t (P.dpValueCoeff (t.1 + 1)) Λ f ≤
        P.q t + P.a t ^ 2 * P.dpUpperBound (t.1 + 1)) :=
  let ih := P.dpValueCoeff_properties (t.1 + 1)
  P.dpStageStep_spec t (P.dpUpperBound_pos (t.1 + 1)).le ih.1
    (fun Λ f _ ↦ ⟨(ih.2.1 Λ f).le, ih.2.2 Λ f⟩) (fun Λ f _ ↦ ih.2.1 Λ f)

lemma measurable_dpOptAttnAlloc [HasPosDefPostReturnCov P] (t : Fin T) :
    Measurable (Function.uncurry (P.dpOptAttnAlloc t)) :=
  (P.dpStageStep_dpValueCoeff t).1

lemma dpOptAttnAlloc_mem_simplex [HasPosDefPostReturnCov P] (t : Fin T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f : Fin k → ℝ) : P.dpOptAttnAlloc t Λ f ∈ attentionSimplex k Λ :=
  (P.dpStageStep_dpValueCoeff t).2.1 hΛ f

lemma dpOptAttnAlloc_isMin [HasPosDefPostReturnCov P] (t : Fin T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f : Fin k → ℝ) {lam : Fin k → ℝ} (hlam : lam ∈ attentionSimplex k Λ) :
    P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f (P.dpOptAttnAlloc t Λ f) ≤
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f lam :=
  (P.dpStageStep_dpValueCoeff t).2.2.1 hΛ f lam hlam

lemma dpValueCoeff_eq_dpPreVal_opt (t : Fin T) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (f : Fin k → ℝ) :
    P.dpValueCoeff t.1 Λ f =
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f (P.dpOptAttnAlloc t Λ f) := by
  rw [P.dpValueCoeff_succ t.isLt, dpStageVal, max_eq_right hΛ]; rfl

/-- Optimal attention allocation policy packaged as an `AttentionPolicy k T`. -/
noncomputable def dpOptAttnPolicy [HasPosDefPostReturnCov P] : AttentionPolicy k T where
  alloc := P.dpOptAttnAlloc
  measurable_alloc := P.measurable_dpOptAttnAlloc
  mem_simplex := fun t _ hΛ f ↦ P.dpOptAttnAlloc_mem_simplex t hΛ f

/-- Definitional unfolding of `dpOptAttnPolicy`. -/
lemma dpOptAttnPolicy_def [HasPosDefPostReturnCov P] :
    P.dpOptAttnPolicy =
      { alloc := P.dpOptAttnAlloc
        measurable_alloc := P.measurable_dpOptAttnAlloc
        mem_simplex := fun t _ hΛ f ↦ P.dpOptAttnAlloc_mem_simplex t hΛ f } :=
  rfl

lemma measurable_ctrlFormula [HasPosDefPostReturnCov P] (t : Fin T)
    {qMap : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) →
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ)} (hq : Measurable qMap) :
    Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦ (-z.1.1.1) •
      ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j)))⁻¹ *ᵥ
        P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j)))) := by
  have ih := P.dpValueCoeff_properties (t.1 + 1)
  have hC := (P.dpUpperBound_pos (t.1 + 1)).le
  have hh_bd : ∀ Λ f, 0 ≤ Λ → 0 ≤ P.dpValueCoeff (t.1 + 1) Λ f ∧
      P.dpValueCoeff (t.1 + 1) Λ f ≤ P.dpUpperBound (t.1 + 1) :=
    fun Λ f _ ↦ ⟨(ih.2.1 Λ f).le, ih.2.2 Λ f⟩
  have hM22 := (P.continuous_dpGainMatrix hC ih.1 hh_bd (t := t)).measurable.comp hq
  have hm1 := (P.continuous_dpCrossVec hC ih.1 hh_bd (t := t)).measurable.comp hq
  exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).neg.smul
    ((continuous_fst.matrix_mulVec continuous_snd).measurable.comp
      ((measurable_matrix_inv.comp hM22).prodMk hm1))

lemma measurable_dpOptCtrl [HasPosDefPostReturnCov P] (t : Fin T) :
    Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpOptCtrl t z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let qMap : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) →
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) := fun z ↦
    (((z.1.1.2, z.1.2), P.dpOptAttnAlloc t z.1.1.2 z.1.2), z.2)
  have hlam : Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpOptAttnAlloc t z.1.1.2 z.1.2) :=
    (P.measurable_dpOptAttnAlloc t).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
  have hq : Measurable qMap :=
    (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk hlam).prodMk measurable_snd
  have hCtrl_eq : (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.dpOptCtrl t z.1.1.1 z.1.1.2 z.1.2 z.2) = fun z ↦ (-z.1.1.1) •
      ((P.dpGainMatrix t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j)))⁻¹ *ᵥ
        P.dpCrossVec t (P.dpValueCoeff (t.1 + 1)) (qMap z).1.2 (qMap z).1.1.2 (qMap z).2
          (max 0 ((qMap z).1.1.1 - ∑ j, (qMap z).1.2 j))) := rfl
  rw [hCtrl_eq]
  exact P.measurable_ctrlFormula t hq

/-- Optimal admissible attention and control policy pair $(\bm{\lambda}^\star, \bm{u}^\star)$
for $(P_{AC})$. -/
noncomputable def dpOptPolicy [HasPosDefPostReturnCov P] : AdmissiblePolicy n k T where
  attn := P.dpOptAttnPolicy
  ctrl := P.dpOptCtrl
  measurable_ctrl := P.measurable_dpOptCtrl

/-- Definitional unfolding of `dpOptPolicy`. -/
lemma dpOptPolicy_def [HasPosDefPostReturnCov P] :
    P.dpOptPolicy =
      { attn := P.dpOptAttnPolicy
        ctrl := P.dpOptCtrl
        measurable_ctrl := P.measurable_dpOptCtrl } :=
  rfl

end AttentionLQProblem

end BackwardRecursion

end Papers.arxiv_2403_18528
