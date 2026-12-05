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

public import Papers.arxiv_2403_18528.Optimality

/-!
# Dynamic Mean-Variance Specialization, Policies, and Dual Concavity

Formalizes the cumulative risk-free return factor $\rho_t$, the auxiliary problem construction
`withInitialState` and `mvLQProblem`, the optimal Lagrange multiplier $\mu^\star$, the optimal
portfolio policy $\bm{u}_{t+}^\star$ and its literal paper variant, the specialized Theorem 4.1
attention objective (`eq:lambda-2`), the efficient frontier variance formula and monotonicity on
$d \ge \rho_0 x_0$, strong dual concavity, and the shifted-trajectory policy wrapper (Section 4 of
Cui, Gao, and Kong, `arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.cumRiskFreeReturn`: cumulative risk-free return
  factor $\rho_t = \prod_{s=t}^{T-1} a_{s+1}$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.withInitialState`,
  `Papers.arxiv_2403_18528.mvLQProblem`: auxiliary problem specialization with shifted initial
  state $y_0$ and mean-variance cost parameters $\bm{A}_t = 0$, $\bm{p}_t = 0$, $q_t = 0$,
  $q_T = 1$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.mvOptMultiplier`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvOptCtrl`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvPaperLiteralCtrl`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvOptCtrl_eq_formula`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mv_dpPreVal_eq_formula`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvOptAttnAlloc_isMin_formula`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvOptPolicy`: optimal portfolio and attention
  allocation policies for problem $(MV)$ (Theorem 4.1, `eq:lambda-2`).
- `Papers.arxiv_2403_18528.AttentionLQProblem.mvEfficientVariance`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mvDualObj`: efficient frontier variance,
  monotonicity for $d \ge \rho_0 x_0$, and dual Lagrangian concavity.
- `Papers.arxiv_2403_18528.AttentionLQProblem.mvShiftedPolicy`: auxiliary shifted policy
  connecting trajectories $x_t$ and $y_t = x_t - (d - \mu)\rho_t^{-1}$.

## Source correspondence

- Section 4, problem $(MV)$, auxiliary problem $(\mathcal{A}_\mu)$, and Theorem 4.1 (`eq:lambda-2`,
  `MMV_learning_one_column.tex`, lines 300–342): all declarations in this module.

## Formalization Notes

- In Theorem 4.1 (`eq:lambda-2`, line 317), the optimal portfolio formula prints
  $a_{t+1}(x_t - \rho_t(d - \mu^\star))$ with $\rho_t$ instead of $\rho_t^{-1}$, whereas line
  306 defines $y_t = x_t - (d - \mu)\rho_t^{-1}$. See `mvPaperLiteralCtrl` and `Witnesses.lean`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section CumulativeReturnAndMVProblem

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Cumulative risk-free return factor $\rho_t = \prod_{s=t}^{T-1} a_{s+1}$ for `t ≤ T`,
with $\rho_T = 1$. -/
def cumRiskFreeReturn (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ t ≤ s.1), P.a s

/-- Definitional unfolding of `cumRiskFreeReturn`. -/
lemma cumRiskFreeReturn_def (t : ℕ) :
    P.cumRiskFreeReturn t =
      ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ t ≤ s.1), P.a s := by
  rfl

/-- Value of `cumRiskFreeReturn` for `t ≥ T`. -/
lemma cumRiskFreeReturn_of_ge {t : ℕ} (ht : T ≤ t) : P.cumRiskFreeReturn t = 1 := by
  have hempty : Finset.univ.filter (fun s : Fin T ↦ t ≤ s.1) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    omega
  simp [cumRiskFreeReturn_def, hempty]

/-- Terminal value $\rho_T = 1$. -/
@[simp] lemma cumRiskFreeReturn_T : P.cumRiskFreeReturn T = 1 :=
  P.cumRiskFreeReturn_of_ge le_rfl

/-- One-step recursion $\rho_t = a_{t+1} \rho_{t+1}$ for `t < T`. -/
lemma cumRiskFreeReturn_eq_mul_succ {t : ℕ} (ht : t < T) :
    P.cumRiskFreeReturn t = P.a ⟨t, ht⟩ * P.cumRiskFreeReturn (t + 1) := by
  have hsplit : Finset.univ.filter (fun s : Fin T ↦ t ≤ s.1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin T ↦ t + 1 ≤ s.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨t, ht⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T ↦ t + 1 ≤ s.1) := by
    simp
  rw [cumRiskFreeReturn_def, hsplit, Finset.prod_insert hnot, cumRiskFreeReturn_def]

/-- Strict positivity $\rho_t > 0$. -/
lemma cumRiskFreeReturn_pos (t : ℕ) : 0 < P.cumRiskFreeReturn t :=
  Finset.prod_pos fun s _ ↦ P.a_pos s

/-- Strict inequality $1 < \rho_t$ when $1 < a_{s+1}$ for every period `s : Fin T` and
`t < T`. -/
lemma one_lt_cumRiskFreeReturn (ha : ∀ s : Fin T, 1 < P.a s) {t : ℕ} (ht : t < T) :
    1 < P.cumRiskFreeReturn t := by
  have hge1 : ∀ S : Finset (Fin T), 1 ≤ ∏ s ∈ S, P.a s := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s hxs ih =>
      rw [Finset.prod_insert hxs]
      exact le_trans (ha x).le (le_mul_of_one_le_right (P.a_pos x).le ih)
  rw [P.cumRiskFreeReturn_eq_mul_succ ht, P.cumRiskFreeReturn_def]
  exact lt_of_lt_of_le (ha ⟨t, ht⟩) (le_mul_of_one_le_right (P.a_pos ⟨t, ht⟩).le (hge1 _))

/-- Replace the initial state `x0` of `P` with `y0` while preserving all other parameters. -/
@[expose] def withInitialState (y0 : ℝ) : AttentionLQProblem n k T where
  a := P.a
  A := P.A
  p := P.p
  q := P.q
  qT := P.qT
  c := P.c
  D := P.D
  phi := P.phi
  sigmaEps := P.sigmaEps
  sigmaEta := P.sigmaEta
  theta := P.theta
  x0 := y0
  lambda0 := P.lambda0
  f0 := P.f0
  a_pos := P.a_pos
  B_posSemidef := P.B_posSemidef
  qT_pos := P.qT_pos
  sigmaEps_posSemidef := P.sigmaEps_posSemidef
  sigmaEta_posSemidef := P.sigmaEta_posSemidef
  sigmaEta_diag_pos := P.sigmaEta_diag_pos
  theta_pos := P.theta_pos
  lambda0_nonneg := P.lambda0_nonneg

instance instHasPosDefPostReturnCov_withInitialState [hPD : HasPosDefPostReturnCov P] (y0 : ℝ) :
    HasPosDefPostReturnCov (P.withInitialState y0) where
  posDef_postReturnCov lam hlam := hPD.posDef_postReturnCov lam hlam

@[simp] lemma withInitialState_a (y0 : ℝ) : (P.withInitialState y0).a = P.a := rfl
@[simp] lemma withInitialState_A (y0 : ℝ) : (P.withInitialState y0).A = P.A := rfl
@[simp] lemma withInitialState_p (y0 : ℝ) : (P.withInitialState y0).p = P.p := rfl
@[simp] lemma withInitialState_q (y0 : ℝ) : (P.withInitialState y0).q = P.q := rfl
@[simp] lemma withInitialState_qT (y0 : ℝ) : (P.withInitialState y0).qT = P.qT := rfl
@[simp] lemma withInitialState_c (y0 : ℝ) : (P.withInitialState y0).c = P.c := rfl
@[simp] lemma withInitialState_D (y0 : ℝ) : (P.withInitialState y0).D = P.D := rfl
@[simp] lemma withInitialState_phi (y0 : ℝ) : (P.withInitialState y0).phi = P.phi := rfl
@[simp] lemma withInitialState_sigmaEps (y0 : ℝ) :
    (P.withInitialState y0).sigmaEps = P.sigmaEps := rfl
@[simp] lemma withInitialState_sigmaEta (y0 : ℝ) :
    (P.withInitialState y0).sigmaEta = P.sigmaEta := rfl
@[simp] lemma withInitialState_theta (y0 : ℝ) : (P.withInitialState y0).theta = P.theta := rfl
@[simp] lemma withInitialState_x0 (y0 : ℝ) : (P.withInitialState y0).x0 = y0 := rfl
@[simp] lemma withInitialState_lambda0 (y0 : ℝ) :
    (P.withInitialState y0).lambda0 = P.lambda0 := rfl
@[simp] lemma withInitialState_f0 (y0 : ℝ) : (P.withInitialState y0).f0 = P.f0 := rfl

end AttentionLQProblem

/-- Construct an `AttentionLQProblem` for the dynamic mean-variance auxiliary problem
$(\mathcal{A}_\mu)$ with $\bm{A}_t = 0$, $\bm{p}_t = 0$, $q_t = 0$, and $q_T = 1$. -/
@[expose] def mvLQProblem {n k T : ℕ} (a : Fin T → ℝ) (c : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (phi : Matrix (Fin k) (Fin k) ℝ)
    (sigmaEps : Matrix (Fin n) (Fin n) ℝ) (sigmaEta : Matrix (Fin k) (Fin k) ℝ)
    (theta : Fin k → ℝ) (x0 lambda0 : ℝ) (f0 : Fin k → ℝ)
    (ha : ∀ t, 0 < a t) (hEps : sigmaEps.PosSemidef) (hEta : sigmaEta.PosSemidef)
    (hEtaDiag : ∀ j, 0 < sigmaEta j j) (hTheta : ∀ j, 0 < theta j)
    (hLam0 : 0 ≤ lambda0) : AttentionLQProblem n k T where
  a := a
  A := fun _ ↦ 0
  p := fun _ ↦ 0
  q := fun _ ↦ 0
  qT := 1
  c := c
  D := D
  phi := phi
  sigmaEps := sigmaEps
  sigmaEta := sigmaEta
  theta := theta
  x0 := x0
  lambda0 := lambda0
  f0 := f0
  a_pos := ha
  B_posSemidef := fun _ ↦ by
    have h0 : stageCostMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 = 0 := by
      ext (i | _) (j | _) <;> simp [stageCostMatrix_def]
    rw [h0]
    exact Matrix.PosSemidef.zero
  qT_pos := zero_lt_one
  sigmaEps_posSemidef := hEps
  sigmaEta_posSemidef := hEta
  sigmaEta_diag_pos := hEtaDiag
  theta_pos := hTheta
  lambda0_nonneg := hLam0

section MvLQProblemSimp

variable {n k T : ℕ} (a : Fin T → ℝ) (c : Fin n → ℝ)
  (D : Matrix (Fin n) (Fin k) ℝ) (phi : Matrix (Fin k) (Fin k) ℝ)
  (sigmaEps : Matrix (Fin n) (Fin n) ℝ) (sigmaEta : Matrix (Fin k) (Fin k) ℝ)
  (theta : Fin k → ℝ) (x0 lambda0 : ℝ) (f0 : Fin k → ℝ)
  (ha : ∀ t, 0 < a t) (hEps : sigmaEps.PosSemidef) (hEta : sigmaEta.PosSemidef)
  (hEtaDiag : ∀ j, 0 < sigmaEta j j) (hTheta : ∀ j, 0 < theta j)
  (hLam0 : 0 ≤ lambda0)

@[simp] lemma mvLQProblem_a :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).a = a := rfl
@[simp] lemma mvLQProblem_A :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).A = fun _ ↦ 0 := rfl
@[simp] lemma mvLQProblem_p :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).p = fun _ ↦ 0 := rfl
@[simp] lemma mvLQProblem_q :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).q = fun _ ↦ 0 := rfl
@[simp] lemma mvLQProblem_qT :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).qT = 1 := rfl
@[simp] lemma mvLQProblem_c :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).c = c := rfl
@[simp] lemma mvLQProblem_D :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).D = D := rfl
@[simp] lemma mvLQProblem_phi :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).phi = phi := rfl
@[simp] lemma mvLQProblem_sigmaEps :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).sigmaEps = sigmaEps := rfl
@[simp] lemma mvLQProblem_sigmaEta :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).sigmaEta = sigmaEta := rfl
@[simp] lemma mvLQProblem_theta :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).theta = theta := rfl
@[simp] lemma mvLQProblem_x0 :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).x0 = x0 := rfl
@[simp] lemma mvLQProblem_lambda0 :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).lambda0 = lambda0 := rfl
@[simp] lemma mvLQProblem_f0 :
    (mvLQProblem a c D phi sigmaEps sigmaEta theta x0 lambda0 f0
      ha hEps hEta hEtaDiag hTheta hLam0).f0 = f0 := rfl

end MvLQProblemSimp

end CumulativeReturnAndMVProblem

section MeanVariancePoliciesAndDual

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Optimal Lagrange multiplier $\mu^\star = \frac{h_0(\Lambda_0, \bm{f}_0)(\rho_0 x_0 - d)}
{\rho_0^2 - h_0(\Lambda_0, \bm{f}_0)}$ for the dynamic mean-variance problem $(MV)$
(Theorem 4.1). -/
noncomputable def mvOptMultiplier (d : ℝ) : ℝ :=
  let h0 := P.dpValueCoeff 0 P.lambda0 P.f0
  let rho0 := P.cumRiskFreeReturn 0
  h0 * (rho0 * P.x0 - d) / (rho0 ^ 2 - h0)

/-- Definitional unfolding of `mvOptMultiplier`. -/
lemma mvOptMultiplier_def (d : ℝ) :
    P.mvOptMultiplier d =
      P.dpValueCoeff 0 P.lambda0 P.f0 * (P.cumRiskFreeReturn 0 * P.x0 - d) /
        (P.cumRiskFreeReturn 0 ^ 2 - P.dpValueCoeff 0 P.lambda0 P.f0) := by
  rfl

/-- Repaired optimal mean-variance portfolio policy $\bm{u}_{t+}^\star(x_t, \Lambda_t, \bm{f}_t,
\tilde{\bm{s}}_{t+})$ using $\rho_t^{-1}(d - \mu^\star)$ (Theorem 4.1). -/
noncomputable def mvOptCtrl (d : ℝ) (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    Fin n → ℝ :=
  P.dpOptCtrl t (x - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn t.1)⁻¹) Λ f sNorm

/-- Definitional unfolding of `mvOptCtrl`. -/
lemma mvOptCtrl_def (d : ℝ) (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    P.mvOptCtrl d t x Λ f sNorm =
      P.dpOptCtrl t (x - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn t.1)⁻¹) Λ f sNorm := by
  rfl

/-- Literal portfolio formula printed in Theorem 4.1 (`eq:lambda-2`, line 317) with uninverted
$\rho_t(d - \mu^\star)$ instead of $\rho_t^{-1}(d - \mu^\star)$. -/
noncomputable def mvPaperLiteralCtrl (d : ℝ) (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    Fin n → ℝ :=
  P.dpOptCtrl t (x - (d - P.mvOptMultiplier d) * P.cumRiskFreeReturn t.1) Λ f sNorm

/-- Definitional unfolding of `mvPaperLiteralCtrl`. -/
lemma mvPaperLiteralCtrl_def (d : ℝ) (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    P.mvPaperLiteralCtrl d t x Λ f sNorm =
      P.dpOptCtrl t (x - (d - P.mvOptMultiplier d) * P.cumRiskFreeReturn t.1) Λ f sNorm := by
  rfl

/-- Specialized Theorem 4.1 optimal portfolio formula (`eq:lambda-2`, line 317, with repaired
factor $\rho_t^{-1}$) under $\bm{A}_t = 0$ and $\bm{p}_t = 0$. -/
theorem mvOptCtrl_eq_formula (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0)
    (d : ℝ) (t : Fin T) (x Λ : ℝ) (f sNorm : Fin k → ℝ) :
    let lam := P.dpOptAttnAlloc t Λ f
    let ΛNext := max 0 (Λ - ∑ j, lam j)
    P.mvOptCtrl d t x Λ f sNorm =
      (-(P.a t * (x - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn t.1)⁻¹))) •
        ((P.dpReturnSecondMoment (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext)⁻¹ *ᵥ
          P.dpReturnFirstMoment (P.dpValueCoeff (t.1 + 1)) lam f sNorm ΛNext) := by
  intro lam ΛNext
  have hA0 : P.A t = 0 := congrFun hA t
  have hp0 : P.p t = 0 := congrFun hp t
  rw [mvOptCtrl_def, dpOptCtrl_eq]
  dsimp only [lam, ΛNext]
  rw [dpGainMatrix_def, dpCrossVec_def, hA0, hp0, zero_add, zero_add, Matrix.mulVec_smul,
    smul_smul]
  congr 1
  ring

/-- Specialized Theorem 4.1 attention allocation objective (`eq:lambda-2`, lines 319–320) under
$\bm{A}_t = 0$, $\bm{p}_t = 0$, and $q_t = 0$. -/
theorem mv_dpPreVal_eq_formula (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0)
    (hq : P.q = fun _ ↦ 0) (t : Fin T) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f lam : Fin k → ℝ) :
    P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f lam =
      P.a t ^ 2 * ∫ sVec : EuclideanSpace ℝ (Fin k),
        (P.dpWeightExpectation (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
            (max 0 (Λ - ∑ j, lam j)) -
          P.dpReturnFirstMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
            (max 0 (Λ - ∑ j, lam j)) ⬝ᵥ
            ((P.dpReturnSecondMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
              (max 0 (Λ - ∑ j, lam j)))⁻¹ *ᵥ
              P.dpReturnFirstMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
                (max 0 (Λ - ∑ j, lam j))))
        ∂(P.signalLaw lam f) := by
  have hA0 : P.A t = 0 := congrFun hA t
  have hp0 : P.p t = 0 := congrFun hp t
  have hq0 : P.q t = 0 := congrFun hq t
  rw [dpPreVal_def, max_eq_right hΛ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun sVec ↦ ?_)
  simp only [dpPostVal_def, dpStateCoeff_def, dpCrossVec_def, dpGainMatrix_def, hA0, hp0, hq0,
    zero_add, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Optimality of `P.dpOptAttnAlloc t Λ f` for the specialized mean-variance attention allocation
problem (`eq:lambda-2`, lines 318–321) over `attentionSimplex k Λ`. -/
theorem mvOptAttnAlloc_isMin_formula [HasPosDefPostReturnCov P]
    (hA : P.A = fun _ ↦ 0) (hp : P.p = fun _ ↦ 0) (hq : P.q = fun _ ↦ 0)
    (t : Fin T) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : Fin k → ℝ) :
    let obj : (Fin k → ℝ) → ℝ := fun lam ↦
      P.a t ^ 2 * ∫ sVec : EuclideanSpace ℝ (Fin k),
        (P.dpWeightExpectation (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
            (max 0 (Λ - ∑ j, lam j)) -
          P.dpReturnFirstMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
            (max 0 (Λ - ∑ j, lam j)) ⬝ᵥ
            ((P.dpReturnSecondMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
              (max 0 (Λ - ∑ j, lam j)))⁻¹ *ᵥ
              P.dpReturnFirstMoment (P.dpValueCoeff (t.1 + 1)) lam f sVec.ofLp
                (max 0 (Λ - ∑ j, lam j))))
        ∂(P.signalLaw lam f)
    P.dpOptAttnAlloc t Λ f ∈ attentionSimplex k Λ ∧
      obj (P.dpOptAttnAlloc t Λ f) = P.dpValueCoeff t.1 Λ f ∧
      ∀ lam ∈ attentionSimplex k Λ, obj (P.dpOptAttnAlloc t Λ f) ≤ obj lam := by
  intro obj
  have hmin : ∀ lam ∈ attentionSimplex k Λ,
      P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f (P.dpOptAttnAlloc t Λ f) ≤
        P.dpPreVal t (P.dpValueCoeff (t.1 + 1)) Λ f lam :=
    fun lam hlam ↦ P.dpOptAttnAlloc_isMin t hΛ f hlam
  simp_rw [P.mv_dpPreVal_eq_formula hA hp hq t hΛ f] at hmin
  refine ⟨P.dpOptAttnAlloc_mem_simplex t hΛ f, ?_, hmin⟩
  dsimp only [obj]
  rw [← P.mv_dpPreVal_eq_formula hA hp hq t hΛ f (P.dpOptAttnAlloc t Λ f),
    ← P.dpValueCoeff_eq_dpPreVal_opt t hΛ f]

/-- Measurability of the optimal mean-variance portfolio policy `mvOptCtrl`. -/
lemma measurable_mvOptCtrl [HasPosDefPostReturnCov P] (d : ℝ) (t : Fin T) :
    Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.mvOptCtrl d t z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let shift : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) →
      ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) := fun z ↦
    (((z.1.1.1 - (d - P.mvOptMultiplier d) * (P.cumRiskFreeReturn t.1)⁻¹, z.1.1.2), z.1.2), z.2)
  have hshift : Measurable shift :=
    ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub measurable_const).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have heq : (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.mvOptCtrl d t z.1.1.1 z.1.1.2 z.1.2 z.2) =
      (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.dpOptCtrl t z.1.1.1 z.1.1.2 z.1.2 z.2) ∘ shift := by
    funext z; simp [mvOptCtrl_def, shift]
  rw [heq]
  exact (P.measurable_dpOptCtrl t).comp hshift

/-- Optimal admissible policy pair $(\bm{\lambda}^\star, \bm{u}^\star)$ for the dynamic
mean-variance problem $(MV)$ with target expected terminal wealth `d` (Theorem 4.1). -/
noncomputable def mvOptPolicy [HasPosDefPostReturnCov P] (d : ℝ) : AdmissiblePolicy n k T where
  attn := P.dpOptAttnPolicy
  ctrl := P.mvOptCtrl d
  measurable_ctrl := P.measurable_mvOptCtrl d

/-- Attention component of `mvOptPolicy`. -/
@[simp] lemma mvOptPolicy_attn [HasPosDefPostReturnCov P] (d : ℝ) :
    (P.mvOptPolicy d).attn = P.dpOptAttnPolicy := by
  rfl

/-- Control component of `mvOptPolicy`. -/
@[simp] lemma mvOptPolicy_ctrl [HasPosDefPostReturnCov P] (d : ℝ) :
    (P.mvOptPolicy d).ctrl = P.mvOptCtrl d := by
  rfl

/-- Mean-variance efficient frontier variance formula
$\mathrm{Var}_0(x_T) = \frac{h_0(\Lambda_0, \bm{f}_0)(d - \rho_0 x_0)^2}
{\rho_0^2 - h_0(\Lambda_0, \bm{f}_0)}$ from Theorem 4.1. -/
noncomputable def mvEfficientVariance (d : ℝ) : ℝ :=
  let h0 := P.dpValueCoeff 0 P.lambda0 P.f0
  let rho0 := P.cumRiskFreeReturn 0
  h0 * (d - rho0 * P.x0) ^ 2 / (rho0 ^ 2 - h0)

/-- Definitional unfolding of `mvEfficientVariance`. -/
lemma mvEfficientVariance_def (d : ℝ) :
    P.mvEfficientVariance d =
      P.dpValueCoeff 0 P.lambda0 P.f0 * (d - P.cumRiskFreeReturn 0 * P.x0) ^ 2 /
        (P.cumRiskFreeReturn 0 ^ 2 - P.dpValueCoeff 0 P.lambda0 P.f0) := by
  rfl

/-- Nonnegativity of `mvEfficientVariance d` when $h_0(\Lambda_0, \bm{f}_0) < \rho_0^2$. -/
lemma mvEfficientVariance_nonneg [HasPosDefPostReturnCov P]
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d : ℝ) :
    0 ≤ P.mvEfficientVariance d := by
  rw [mvEfficientVariance_def]
  exact div_nonneg
    (mul_nonneg (P.dpValueCoeff_pos 0 P.lambda0 P.f0).le (sq_nonneg _))
    (sub_pos.mpr hh0).le

/-- Strict monotonicity of the efficient-frontier variance in target expected terminal wealth on
$[ \rho_0 x_0, \infty )$. -/
lemma mvEfficientVariance_strictMonoOn [HasPosDefPostReturnCov P]
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) :
    StrictMonoOn P.mvEfficientVariance (Set.Ici (P.cumRiskFreeReturn 0 * P.x0)) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hden : 0 < P.cumRiskFreeReturn 0 ^ 2 - P.dpValueCoeff 0 P.lambda0 P.f0 := sub_pos.mpr hh0
  have hh_pos : 0 < P.dpValueCoeff 0 P.lambda0 P.f0 := P.dpValueCoeff_pos 0 P.lambda0 P.f0
  have hsq : (d₁ - P.cumRiskFreeReturn 0 * P.x0) ^ 2 < (d₂ - P.cumRiskFreeReturn 0 * P.x0) ^ 2 := by
    have h0 : 0 ≤ d₁ - P.cumRiskFreeReturn 0 * P.x0 := sub_nonneg.mpr hd₁
    nlinarith
  rw [mvEfficientVariance_def, mvEfficientVariance_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hh_pos) hden

/-- Dual Lagrangian objective $h_0(\Lambda_0, \bm{f}_0)(x_0 - \rho_0^{-1}(d - \mu))^2 - \mu^2$
from the proof of Theorem 4.1 (`MMV_learning_one_column.tex`, line 332). -/
noncomputable def mvDualObj (d μ : ℝ) : ℝ :=
  P.dpValueCoeff 0 P.lambda0 P.f0 * (P.x0 - (P.cumRiskFreeReturn 0)⁻¹ * (d - μ)) ^ 2 - μ ^ 2

/-- Definitional unfolding of `mvDualObj`. -/
lemma mvDualObj_def (d μ : ℝ) :
    P.mvDualObj d μ =
      P.dpValueCoeff 0 P.lambda0 P.f0 *
        (P.x0 - (P.cumRiskFreeReturn 0)⁻¹ * (d - μ)) ^ 2 - μ ^ 2 := by
  rfl

private lemma mvDualObj_eq_mvEfficientVariance_sub
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d μ : ℝ) :
    P.mvDualObj d μ =
      P.mvEfficientVariance d -
        (1 - P.dpValueCoeff 0 P.lambda0 P.f0 * ((P.cumRiskFreeReturn 0)⁻¹) ^ 2) *
          (μ - P.mvOptMultiplier d) ^ 2 := by
  let h0 := P.dpValueCoeff 0 P.lambda0 P.f0
  let rho0 := P.cumRiskFreeReturn 0
  let μs := P.mvOptMultiplier d
  have hrho0_ne : rho0 ≠ 0 := (P.cumRiskFreeReturn_pos 0).ne'
  have hden_ne : rho0 ^ 2 - h0 ≠ 0 := (sub_pos.mpr hh0).ne'
  have hμs_mul : (rho0 ^ 2 - h0) * μs = h0 * (rho0 * P.x0 - d) := by
    dsimp only [μs, h0, rho0]
    rw [mvOptMultiplier_def]
    exact mul_div_cancel₀ _ hden_ne
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hrho0_ne) hden_ne)
  have hinv1 : rho0 * rho0⁻¹ = 1 := mul_inv_cancel₀ hrho0_ne
  have hLHS :
      rho0 ^ 2 * (rho0 ^ 2 - h0) * P.mvDualObj d μ =
        (rho0 ^ 2 - h0) * (h0 * (rho0 * P.x0 - (d - μ)) ^ 2 - (rho0 * μ) ^ 2) := by
    dsimp only [h0, rho0]
    rw [mvDualObj_def]
    calc rho0 ^ 2 * (rho0 ^ 2 - h0) * (h0 * (P.x0 - rho0⁻¹ * (d - μ)) ^ 2 - μ ^ 2)
        = (rho0 ^ 2 - h0) *
            (h0 * (rho0 * P.x0 - (rho0 * rho0⁻¹) * (d - μ)) ^ 2 - (rho0 * μ) ^ 2) := by ring
      _ = (rho0 ^ 2 - h0) * (h0 * (rho0 * P.x0 - (d - μ)) ^ 2 - (rho0 * μ) ^ 2) := by
          simp only [hinv1, one_mul]
  have hEff :
      rho0 ^ 2 * (rho0 ^ 2 - h0) * P.mvEfficientVariance d =
        rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) := by
    dsimp only [h0, rho0]
    rw [mvEfficientVariance_def, mul_assoc, mul_div_cancel₀ _ hden_ne]
  have hQuad :
      rho0 ^ 2 * (rho0 ^ 2 - h0) *
          ((1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2) =
        (rho0 ^ 2 - h0) ^ 2 * (μ - μs) ^ 2 := by
    calc rho0 ^ 2 * (rho0 ^ 2 - h0) * ((1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2)
        = (rho0 ^ 2 - h0) * (rho0 ^ 2 - h0 * (rho0 * rho0⁻¹) ^ 2) * (μ - μs) ^ 2 := by ring
      _ = (rho0 ^ 2 - h0) ^ 2 * (μ - μs) ^ 2 := by simp only [hinv1, one_pow, mul_one]; ring
  have hRHS :
      rho0 ^ 2 * (rho0 ^ 2 - h0) *
          (P.mvEfficientVariance d -
            (1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2) =
        rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) -
          (rho0 ^ 2 - h0) ^ 2 * (μ - μs) ^ 2 := by
    rw [mul_sub, hEff, hQuad]
  rw [hLHS]
  change _ = rho0 ^ 2 * (rho0 ^ 2 - h0) *
      (P.mvEfficientVariance d - (1 - h0 * (rho0⁻¹) ^ 2) * (μ - μs) ^ 2)
  rw [hRHS]
  have hid :
      (rho0 ^ 2 - h0) * (h0 * (rho0 * P.x0 - (d - μ)) ^ 2 - (rho0 * μ) ^ 2) =
        rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) -
          (rho0 ^ 2 - h0) * ((rho0 ^ 2 - h0) * μ ^ 2 - 2 * ((rho0 ^ 2 - h0) * μs) * μ +
            (rho0 ^ 2 - h0) * μs ^ 2) := by
    have hμs_sq : (rho0 ^ 2 - h0) ^ 2 * μs ^ 2 = (h0 * (rho0 * P.x0 - d)) ^ 2 := by
      calc (rho0 ^ 2 - h0) ^ 2 * μs ^ 2 = ((rho0 ^ 2 - h0) * μs) ^ 2 := by ring
        _ = (h0 * (rho0 * P.x0 - d)) ^ 2 := by rw [hμs_mul]
    rw [hμs_mul]
    calc (rho0 ^ 2 - h0) * (h0 * (rho0 * P.x0 - (d - μ)) ^ 2 - (rho0 * μ) ^ 2)
        = rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) -
            ((rho0 ^ 2 - h0) * ((rho0 ^ 2 - h0) * μ ^ 2 - 2 * (h0 * (rho0 * P.x0 - d)) * μ) +
              (h0 * (rho0 * P.x0 - d)) ^ 2) := by ring
      _ = rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) -
            ((rho0 ^ 2 - h0) * ((rho0 ^ 2 - h0) * μ ^ 2 - 2 * (h0 * (rho0 * P.x0 - d)) * μ) +
              (rho0 ^ 2 - h0) ^ 2 * μs ^ 2) := by rw [← hμs_sq]
      _ = rho0 ^ 2 * (h0 * (d - rho0 * P.x0) ^ 2) -
            (rho0 ^ 2 - h0) * ((rho0 ^ 2 - h0) * μ ^ 2 - 2 * (h0 * (rho0 * P.x0 - d)) * μ +
              (rho0 ^ 2 - h0) * μs ^ 2) := by ring
  rw [hid]
  ring

/-- Dual objective value at $\mu = \mu^\star$ equals `P.mvEfficientVariance d` (Theorem 4.1). -/
theorem mvDualObj_mvOptMultiplier_eq
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d : ℝ) :
    P.mvDualObj d (P.mvOptMultiplier d) = P.mvEfficientVariance d := by
  rw [P.mvDualObj_eq_mvEfficientVariance_sub hh0 d (P.mvOptMultiplier d), sub_self,
    zero_pow two_ne_zero, mul_zero, sub_zero]

/-- Global concavity bound: `P.mvDualObj d μ ≤ P.mvEfficientVariance d` for all
$\mu \in \mathbb{R}$, showing `P.mvOptMultiplier d` maximizes the dual objective (line 332). -/
theorem mvDualObj_le_mvEfficientVariance
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2) (d μ : ℝ) :
    P.mvDualObj d μ ≤ P.mvEfficientVariance d := by
  rw [P.mvDualObj_eq_mvEfficientVariance_sub hh0 d μ]
  have hrho0_ne : P.cumRiskFreeReturn 0 ≠ 0 := (P.cumRiskFreeReturn_pos 0).ne'
  have hA_pos : 0 < 1 - P.dpValueCoeff 0 P.lambda0 P.f0 * ((P.cumRiskFreeReturn 0)⁻¹) ^ 2 := by
    have heq : 1 - P.dpValueCoeff 0 P.lambda0 P.f0 * ((P.cumRiskFreeReturn 0)⁻¹) ^ 2 =
        (P.cumRiskFreeReturn 0 ^ 2 - P.dpValueCoeff 0 P.lambda0 P.f0) /
          P.cumRiskFreeReturn 0 ^ 2 := by
      field_simp [hrho0_ne]
    rw [heq]
    exact div_pos (sub_pos.mpr hh0) (sq_pos_iff.mpr hrho0_ne)
  nlinarith [sq_nonneg (μ - P.mvOptMultiplier d)]

/-- Strict concavity of `P.mvDualObj d`: `P.mvDualObj d μ < P.mvEfficientVariance d` whenever
$\mu \neq \mu^\star$. -/
theorem mvDualObj_lt_mvEfficientVariance
    (hh0 : P.dpValueCoeff 0 P.lambda0 P.f0 < P.cumRiskFreeReturn 0 ^ 2)
    (d : ℝ) {μ : ℝ} (hμ : μ ≠ P.mvOptMultiplier d) :
    P.mvDualObj d μ < P.mvEfficientVariance d := by
  rw [P.mvDualObj_eq_mvEfficientVariance_sub hh0 d μ]
  have hrho0_ne : P.cumRiskFreeReturn 0 ≠ 0 := (P.cumRiskFreeReturn_pos 0).ne'
  have hA_pos : 0 < 1 - P.dpValueCoeff 0 P.lambda0 P.f0 * ((P.cumRiskFreeReturn 0)⁻¹) ^ 2 := by
    have heq : 1 - P.dpValueCoeff 0 P.lambda0 P.f0 * ((P.cumRiskFreeReturn 0)⁻¹) ^ 2 =
        (P.cumRiskFreeReturn 0 ^ 2 - P.dpValueCoeff 0 P.lambda0 P.f0) /
          P.cumRiskFreeReturn 0 ^ 2 := by
      field_simp [hrho0_ne]
    rw [heq]
    exact div_pos (sub_pos.mpr hh0) (sq_pos_iff.mpr hrho0_ne)
  have hsq : 0 < (μ - P.mvOptMultiplier d) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hμ)
  nlinarith

/-- Shift an admissible policy `pol` on initial state `P.x0` to an admissible policy for the
auxiliary state $y_t = x_t - (d - \mu)\rho_t^{-1}$. -/
noncomputable def mvShiftedPolicy (d μ : ℝ) (pol : AdmissiblePolicy n k T) :
    AdmissiblePolicy n k T where
  attn := pol.attn
  ctrl := fun t y Λ f sNorm ↦ pol.ctrl t (y + (d - μ) * (P.cumRiskFreeReturn t.1)⁻¹) Λ f sNorm
  measurable_ctrl t := by
    let unshift : ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) →
        ((ℝ × ℝ) × (Fin k → ℝ)) × (Fin k → ℝ) := fun z ↦
      (((z.1.1.1 + (d - μ) * (P.cumRiskFreeReturn t.1)⁻¹, z.1.1.2), z.1.2), z.2)
    have hunshift : Measurable unshift :=
      ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).add measurable_const).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact (pol.measurable_ctrl t).comp hunshift

/-- Attention component of `mvShiftedPolicy`. -/
@[simp] lemma mvShiftedPolicy_attn (d μ : ℝ) (pol : AdmissiblePolicy n k T) :
    (P.mvShiftedPolicy d μ pol).attn = pol.attn := by
  rfl

/-- Control component of `mvShiftedPolicy`. -/
@[simp] lemma mvShiftedPolicy_ctrl (d μ : ℝ) (pol : AdmissiblePolicy n k T)
    (t : Fin T) (y Λ : ℝ) (f sNorm : Fin k → ℝ) :
    (P.mvShiftedPolicy d μ pol).ctrl t y Λ f sNorm =
      pol.ctrl t (y + (d - μ) * (P.cumRiskFreeReturn t.1)⁻¹) Λ f sNorm := by
  rfl

end AttentionLQProblem

end MeanVariancePoliciesAndDual

end Papers.arxiv_2403_18528
