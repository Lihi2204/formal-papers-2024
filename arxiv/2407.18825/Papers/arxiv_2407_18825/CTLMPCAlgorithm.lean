module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time Implementation
   of Continuous-Time Linear-Quadratic Model Predictive Control", arXiv:2407.18825,
   https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18825.ObjectivesAndConstraints
public import Papers.arxiv_2407_18825.StochasticFilter

/-!
# CT-LMPC Quadratic Program Assembly, Algorithms 1 & 2, and Sampling-Time Scaling

Formalization of Section 2.5 and the mathematical scaling analysis of Sections 3–4 of Zhanhao
Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, and John Bagterp Jørgensen, *"Numerical
Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive Control"*
(`arXiv:2407.18825`), under standard Lean axioms:

1. **Full CT-LMPC QP assembly (Eqs. (39)–(40))**: block-diagonal
   Hessian `ctlmpcQPHessian` ($H = \mathrm{diag}(H_{\tilde z} + H_{\tilde u}, H_{\tilde s})$),
   gradient `ctlmpcQPGradient` ($g = [g_{\tilde z} + g_{\tilde u}; g_{\tilde s}]$), exact total
   objective equivalence `ctlmpcTotalObjective_eq_qpObj`, complete 8-block polyhedral constraint
   assembly (`ctlmpcConstraintMat`, `ctlmpcConstraintRhs`) with equivalence
   `isQPFeasible_ctlmpc_iff`, convexity `posSemidef_ctlmpcQPHessian`, strict convexity
   `posDef_ctlmpcQPHessian`, unique global QP minimizer existence
   `existsUnique_ctlmpcQP_minimizer`, and KKT characterization
   `isQPPrimalOpt_ctlmpc_iff_exists_isQPKKT`.
2. **Offline Design (Algorithm 1) and Online Receding-Horizon Implementation (Algorithm 2)**:
   `designCTLMPCOffline` (Algorithm 1) and `implementCTLMPCOnline`
   (Algorithm 2), together with end-to-end consistency
   `implementCTLMPCOnline_matches_ctlmpcQP`.
3. **CT-LMPC vs. conventional DT-LMPC sampling-time scaling and concrete benchmark instantiation**:
   `dtlmpcObj` (Section 3.1), exact sampling-time scaling
   theorem `ctlmpc_vs_dtlmpc_samplingTime_scaling`, and joint intended-domain non-vacuity witness
   `ctlmpc_siso_delayed_benchmark_instantiation` on a fractionally delayed SISO system
   ($\tau = 5/2$, $T_s = 5$, $N = 2$).

## Main declarations

- `Papers.arxiv_2407_18825.ctlmpcQPHessian`, `Papers.arxiv_2407_18825.ctlmpcQPGradient`,
  `Papers.arxiv_2407_18825.ctlmpcTotalObjective`,
  `Papers.arxiv_2407_18825.ctlmpcTotalObjective_eq_qpObj`,
  `Papers.arxiv_2407_18825.CTLMPCConstraintIdx`,
  `Papers.arxiv_2407_18825.ctlmpcConstraintMat`, `Papers.arxiv_2407_18825.ctlmpcConstraintRhs`,
  `Papers.arxiv_2407_18825.isQPFeasible_ctlmpc_iff`.
- `Papers.arxiv_2407_18825.posSemidef_ctlmpcQPHessian`,
  `Papers.arxiv_2407_18825.posDef_ctlmpcQPHessian`,
  `Papers.arxiv_2407_18825.existsUnique_ctlmpcQP_minimizer`,
  `Papers.arxiv_2407_18825.isQPPrimalOpt_ctlmpc_iff_exists_isQPKKT`.
- `Papers.arxiv_2407_18825.designCTLMPCOffline`,
  `Papers.arxiv_2407_18825.implementCTLMPCOnline`,
  `Papers.arxiv_2407_18825.implementCTLMPCOnline_matches_ctlmpcQP`.
- `Papers.arxiv_2407_18825.dtlmpcObj`,
  `Papers.arxiv_2407_18825.ctlmpc_vs_dtlmpc_samplingTime_scaling`,
  `Papers.arxiv_2407_18825.ctlmpc_siso_delayed_benchmark_instantiation`.

## Source correspondence

Compiled source in `arXiv:2407.18825` (`NumericalMethods_ZHAZ.tex`,
`NumericalExperiments_ZHAZ.tex`):
- Eqs. (39)–(41):
  `ctlmpcQPHessian`, `ctlmpcQPGradient`, `ctlmpcTotalObjective`,
  `ctlmpcTotalObjective_eq_qpObj`, `ctlmpcConstraintMat`, `ctlmpcConstraintRhs`,
  `isQPFeasible_ctlmpc_iff`, `existsUnique_ctlmpcQP_minimizer`,
  `isQPPrimalOpt_ctlmpc_iff_exists_isQPKKT`.
- Algorithms 1 & 2:
  `designCTLMPCOffline`, `implementCTLMPCOnline`, `implementCTLMPCOnline_matches_ctlmpcQP`.
- Sections 3–4 sampling-time comparison:
  `dtlmpcObj`, `ctlmpc_vs_dtlmpc_samplingTime_scaling`,
  `ctlmpc_siso_delayed_benchmark_instantiation`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18825

open Filter Dynamics ProbabilityTheory Optimization PaperLib.Dynamics
open scoped Matrix Topology

section FullCTLMPCQP

/-- Joint QP decision index type `(Fin N × nu) ⊕ ((Fin N × nz) ⊕ (Fin N × nz))` for
$[u; \xi; \eta]$. -/
abbrev CTLMPCVarIdx (N : ℕ) (nu nz : Type*) : Type _ :=
  (Fin N × nu) ⊕ ((Fin N × nz) ⊕ (Fin N × nz))

/-- Full block-diagonal CT-LMPC QP Hessian
$H = \begin{bmatrix} H_{\tilde z} + H_{\tilde u} & 0 \\ 0 & H_{\tilde s} \end{bmatrix}$. -/
def ctlmpcQPHessian {N : ℕ} {nu nz : Type*}
    (Hz Hu : Matrix (Fin N × nu) (Fin N × nu) ℝ)
    (Hs : Matrix ((Fin N × nz) ⊕ (Fin N × nz)) ((Fin N × nz) ⊕ (Fin N × nz)) ℝ) :
    Matrix (CTLMPCVarIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ :=
  Matrix.fromBlocks (Hz + Hu) 0 0 Hs

/-- Full stacked CT-LMPC QP gradient
$g = \begin{bmatrix} g_{\tilde z} + g_{\tilde u} \\ g_{\tilde s} \end{bmatrix}$. -/
def ctlmpcQPGradient {N : ℕ} {nu nz : Type*}
    (gz gu : (Fin N × nu) → ℝ) (gs : ((Fin N × nz) ⊕ (Fin N × nz)) → ℝ) :
    CTLMPCVarIdx N nu nz → ℝ :=
  Sum.elim (gz + gu) gs

/-- Total discrete CT-LMPC objective $\phi = (\phi_z + \phi_u) + (\phi_{\Delta u} + \phi_{eco}) +
(\phi_\xi + \phi_\eta)$. -/
noncomputable def ctlmpcTotalObjective (N : ℕ) {nx nu nz : Type*}
    [Fintype nx] [Fintype nu] [Fintype nz]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (q : Fin N → (nx ⊕ nu) → ℝ) (ρ : Fin N → ℝ)
    (Q_du : Matrix nu nu ℝ) (q_eco : nu → ℝ) (u_prev0 : nu → ℝ)
    (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta : nz → ℝ)
    (x₀ : nx → ℝ) (u : (Fin N × nu) → ℝ) (xi eta : (Fin N × nz) → ℝ) : ℝ :=
  (∑ k : Fin N,
      sampledLQStageCost Q (q k) (ρ k)
        (Matrix.controlTrajectory A B x₀
          (fun t j ↦ if ht : t < N then u (⟨t, ht⟩, j) else 0) k.1)
        (fun j ↦ u (k, j))) +
    (∑ k : Fin N,
      romEcoStageCost Q_du q_eco (fun j ↦ u (k, j))
        (if hk : 0 < k.1 then fun j ↦ u (⟨k.1 - 1, by omega⟩, j) else u_prev0)) +
    (∑ k : Fin N,
      softSlackPenaltyStageCost Q_xi Q_eta q_xi q_eta
        (fun i ↦ xi (k, i)) (fun i ↦ eta (k, i)))

/-- **Exact QP representation of the combined CT-LMPC objective**:
$\phi(u, \xi, \eta) = \mathrm{qpObj}\,H\,g\,[u; \xi; \eta] + c_0$ with input-independent offset
$c_0$. -/
theorem ctlmpcTotalObjective_eq_qpObj (N : ℕ) {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ} (hQ : Q.IsSymm) (q : Fin N → (nx ⊕ nu) → ℝ)
    (ρ : Fin N → ℝ) {Q_du : Matrix nu nu ℝ} (hQdu : Q_du.IsSymm) (q_eco : nu → ℝ)
    (u_prev0 : nu → ℝ) (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta : nz → ℝ)
    (x₀ : nx → ℝ) (u : (Fin N × nu) → ℝ) (xi eta : (Fin N × nz) → ℝ) :
    ctlmpcTotalObjective N A B Q q ρ Q_du q_eco u_prev0 Q_xi Q_eta q_xi q_eta x₀ u xi eta =
      qpObj
        (ctlmpcQPHessian (trackingQPHessian N A B Q) (romEcoQPHessian N Q_du)
          (softSlackQPHessian N Q_xi Q_eta))
        (ctlmpcQPGradient (trackingQPGradient N A B Q q x₀)
          (romEcoQPGradient N Q_du q_eco u_prev0) (softSlackQPGradient N q_xi q_eta))
        (Sum.elim u (Sum.elim xi eta)) +
      ((∑ k : Fin N,
          ((1 / 2 : ℝ) * (Sum.elim (rolloutFreeResponse A x₀ k.1) 0 ⬝ᵥ
              (Q *ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0)) +
            (q k ⬝ᵥ Sum.elim (rolloutFreeResponse A x₀ k.1) 0) + ρ k)) +
        (if 0 < N then (1 / 2 : ℝ) * (u_prev0 ⬝ᵥ (Q_du *ᵥ u_prev0)) else 0)) := by
  rw [ctlmpcTotalObjective, sum_trackingStageCost_eq_qpObj N A B hQ q ρ x₀ u,
    sum_romEcoStageCost_eq_qpObj N hQdu q_eco u_prev0 u,
    sum_softSlackPenalty_eq_qpObj N Q_xi Q_eta q_xi q_eta xi eta,
    qpObj_def, qpObj_def, qpObj_def, qpObj_def, ctlmpcQPHessian, ctlmpcQPGradient,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Pi.add_apply, Matrix.add_mulVec, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- Positive semidefiniteness of the full CT-LMPC QP Hessian $H$. -/
theorem posSemidef_ctlmpcQPHessian {N : ℕ} {nu nz : Type*} [Finite nu] [Finite nz]
    {Hz Hu : Matrix (Fin N × nu) (Fin N × nu) ℝ}
    {Hs : Matrix ((Fin N × nz) ⊕ (Fin N × nz)) ((Fin N × nz) ⊕ (Fin N × nz)) ℝ}
    (hHz : Hz.PosSemidef) (hHu : Hu.PosSemidef) (hHs : Hs.PosSemidef) :
    (ctlmpcQPHessian Hz Hu Hs).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nu
  let _ := Fintype.ofFinite nz
  have hzu : (Hz + Hu).PosSemidef := hHz.add hHu
  have hzu_symm : (Hz + Hu).IsSymm := Matrix.isHermitian_iff_isSymm.mp hzu.1
  have hHs_symm : Hs.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHs.1
  have hsym : (ctlmpcQPHessian Hz Hu Hs).IsSymm := by
    ext (i | i) (j | j) <;> simp [ctlmpcQPHessian, hzu_symm.apply, hHs_symm.apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun w ↦ ?_
  rw [star_trivial,
    show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from by ext (p | p) <;> rfl,
    ctlmpcQPHessian, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type]
  have h1 : 0 ≤ (w ∘ Sum.inl) ⬝ᵥ ((Hz + Hu) *ᵥ (w ∘ Sum.inl)) := by
    simpa [star_trivial] using hzu.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ (w ∘ Sum.inr) ⬝ᵥ (Hs *ᵥ (w ∘ Sum.inr)) := by
    simpa [star_trivial] using hHs.dotProduct_mulVec_nonneg _
  simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    at h1 h2 ⊢
  linarith

/-- **Strict positive definiteness of the full CT-LMPC QP Hessian $H$** when $H_{\tilde z} +
$H_{\tilde u} \succ 0$ and $H_{\tilde s} \succ 0$. -/
theorem posDef_ctlmpcQPHessian {N : ℕ} {nu nz : Type*} [Finite nu] [Finite nz]
    {Hz Hu : Matrix (Fin N × nu) (Fin N × nu) ℝ}
    {Hs : Matrix ((Fin N × nz) ⊕ (Fin N × nz)) ((Fin N × nz) ⊕ (Fin N × nz)) ℝ}
    (hHzu : (Hz + Hu).PosDef) (hHs : Hs.PosDef) :
    (ctlmpcQPHessian Hz Hu Hs).PosDef := by
  classical
  let _ := Fintype.ofFinite nu
  let _ := Fintype.ofFinite nz
  have hpsd := posSemidef_ctlmpcQPHessian (Hz := Hz + Hu) (Hu := 0)
    hHzu.posSemidef Matrix.PosSemidef.zero hHs.posSemidef
  rw [ctlmpcQPHessian, add_zero] at hpsd
  change (ctlmpcQPHessian Hz Hu Hs).PosSemidef at hpsd
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun w hw ↦ ?_
  rw [star_trivial,
    show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from by ext (p | p) <;> rfl,
    ctlmpcQPHessian, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type]
  have h1 : 0 ≤ (w ∘ Sum.inl) ⬝ᵥ ((Hz + Hu) *ᵥ (w ∘ Sum.inl)) := by
    simpa [star_trivial] using hHzu.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ (w ∘ Sum.inr) ⬝ᵥ (Hs *ᵥ (w ∘ Sum.inr)) := by
    simpa [star_trivial] using hHs.posSemidef.dotProduct_mulVec_nonneg _
  by_cases hu0 : (w ∘ Sum.inl) = 0
  · have hs0 : (w ∘ Sum.inr) ≠ 0 := fun hs ↦ hw (by
      ext (p | p)
      · exact congr_fun hu0 p
      · exact congr_fun hs p)
    have h2pos : 0 < (w ∘ Sum.inr) ⬝ᵥ (Hs *ᵥ (w ∘ Sum.inr)) := by
      simpa [star_trivial] using hHs.dotProduct_mulVec_pos hs0
    simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
      at h1 h2pos ⊢
    linarith
  · have h1pos : 0 < (w ∘ Sum.inl) ⬝ᵥ ((Hz + Hu) *ᵥ (w ∘ Sum.inl)) := by
      simpa [star_trivial] using hHzu.dotProduct_mulVec_pos hu0
    simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
      at h1pos h2 ⊢
    linarith

/-- Polyhedral inequality constraint index type for `\label{eq:LQOCP-MPC}`:
input lower/upper bounds, ROM lower/upper bounds, soft output lower/upper bounds, and
nonnegativity of $\xi, \eta$. -/
inductive CTLMPCConstraintIdx (N : ℕ) (nu nz : Type*) : Type _
  | inputLower (k : Fin N) (j : nu)
  | inputUpper (k : Fin N) (j : nu)
  | romLower (k : Fin N) (j : nu)
  | romUpper (k : Fin N) (j : nu)
  | outputLower (r : Fin N) (i : nz)
  | outputUpper (r : Fin N) (i : nz)
  | slackXiNonneg (r : Fin N) (i : nz)
  | slackEtaNonneg (r : Fin N) (i : nz)

/-- Equivalence decomposing `CTLMPCConstraintIdx` into an 8-way disjoint sum. -/
def ctlmpcConstraintIdxEquiv (N : ℕ) (nu nz : Type*) :
    CTLMPCConstraintIdx N nu nz ≃
      ((Fin N × nu) ⊕ (Fin N × nu) ⊕ (Fin N × nu) ⊕ (Fin N × nu)) ⊕
        ((Fin N × nz) ⊕ (Fin N × nz) ⊕ (Fin N × nz) ⊕ (Fin N × nz)) where
  toFun
    | .inputLower k j => Sum.inl (Sum.inl (k, j))
    | .inputUpper k j => Sum.inl (Sum.inr (Sum.inl (k, j)))
    | .romLower k j => Sum.inl (Sum.inr (Sum.inr (Sum.inl (k, j))))
    | .romUpper k j => Sum.inl (Sum.inr (Sum.inr (Sum.inr (k, j))))
    | .outputLower r i => Sum.inr (Sum.inl (r, i))
    | .outputUpper r i => Sum.inr (Sum.inr (Sum.inl (r, i)))
    | .slackXiNonneg r i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, i))))
    | .slackEtaNonneg r i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, i))))
  invFun
    | Sum.inl (Sum.inl (k, j)) => .inputLower k j
    | Sum.inl (Sum.inr (Sum.inl (k, j))) => .inputUpper k j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (k, j)))) => .romLower k j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (k, j)))) => .romUpper k j
    | Sum.inr (Sum.inl (r, i)) => .outputLower r i
    | Sum.inr (Sum.inr (Sum.inl (r, i))) => .outputUpper r i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, i)))) => .slackXiNonneg r i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, i)))) => .slackEtaNonneg r i
  left_inv idx := by cases idx <;> rfl
  right_inv x := by
    rcases x with
      (⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩) | (⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩ | ⟨r, i⟩) <;> rfl

instance instFintypeCTLMPCConstraintIdx (N : ℕ) (nu nz : Type*) [Fintype nu] [Fintype nz] :
    Fintype (CTLMPCConstraintIdx N nu nz) :=
  Fintype.ofEquiv _ (ctlmpcConstraintIdxEquiv N nu nz).symm

/-- Polyhedral constraint matrix $A_{\mathrm{qp}}$ for the full CT-LMPC QP `\label{eq:LQOCP-MPC}`.
-/
def ctlmpcConstraintMat (N : ℕ) {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [DecidableEq nz]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nz nx ℝ) (D : Matrix nz nu ℝ) :
    Matrix (CTLMPCConstraintIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ :=
  Matrix.of fun idx w ↦ match idx, w with
    | .inputLower k j, Sum.inl (k', j') => if k' = k ∧ j' = j then -1 else 0
    | .inputUpper k j, Sum.inl (k', j') => if k' = k ∧ j' = j then 1 else 0
    | .romLower k j, Sum.inl (k', j') =>
        (if k' = k ∧ j' = j then -1 else 0) +
          (if _hk : 0 < k.1 then if k'.1 = k.1 - 1 ∧ j' = j then 1 else 0 else 0)
    | .romUpper k j, Sum.inl (k', j') =>
        (if k' = k ∧ j' = j then 1 else 0) +
          (if _hk : 0 < k.1 then if k'.1 = k.1 - 1 ∧ j' = j then -1 else 0 else 0)
    | .outputLower r i, Sum.inl p =>
        -((C * rolloutInputMap N A B (r.1 + 1)) i p) -
          (if p.1 = r then D i p.2 else 0)
    | .outputLower r i, Sum.inr (Sum.inl (r', i')) => if r' = r ∧ i' = i then -1 else 0
    | .outputUpper r i, Sum.inl p =>
        (C * rolloutInputMap N A B (r.1 + 1)) i p +
          (if p.1 = r then D i p.2 else 0)
    | .outputUpper r i, Sum.inr (Sum.inr (r', i')) => if r' = r ∧ i' = i then -1 else 0
    | .slackXiNonneg r i, Sum.inr (Sum.inl (r', i')) => if r' = r ∧ i' = i then -1 else 0
    | .slackEtaNonneg r i, Sum.inr (Sum.inr (r', i')) => if r' = r ∧ i' = i then -1 else 0
    | _, _ => 0

/-- Polyhedral constraint right-hand side $b_{\mathrm{qp}}$ for `\label{eq:LQOCP-MPC}`,
incorporating the stochastic output prediction shift $\hat z^s_{k+j|k}$. -/
def ctlmpcConstraintRhs (N : ℕ) {nx nu nz : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ) (x₀ : nx → ℝ) (u_prev0 : nu → ℝ)
    (uMin uMax duMin duMax : Fin N → nu → ℝ)
    (zMin zMax zHat_s : Fin N → nz → ℝ) :
    CTLMPCConstraintIdx N nu nz → ℝ
  | .inputLower k j => -uMin k j
  | .inputUpper k j => uMax k j
  | .romLower k j => -duMin k j - (if k.1 = 0 then u_prev0 j else 0)
  | .romUpper k j => duMax k j + (if k.1 = 0 then u_prev0 j else 0)
  | .outputLower r i => (C *ᵥ rolloutFreeResponse A x₀ (r.1 + 1)) i - zMin r i + zHat_s r i
  | .outputUpper r i => zMax r i - zHat_s r i - (C *ᵥ rolloutFreeResponse A x₀ (r.1 + 1)) i
  | .slackXiNonneg _ _ => 0
  | .slackEtaNonneg _ _ => 0

private lemma sum_prod_single_val {N : ℕ} {nu : Type*} [Fintype nu] [DecidableEq nu]
    (f : (Fin N × nu) → ℝ) (k : Fin N) (j : nu) (c : ℝ) :
    (∑ p : Fin N × nu, (if p.1 = k ∧ p.2 = j then c else 0) * f p) = c * f (k, j) := by
  rw [Finset.sum_eq_single (k, j)]
  · simp
  · intro p _ hne
    have hnot : ¬ (p.1 = k ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_prod_single_idx {N : ℕ} {nu : Type*} [Fintype nu] [DecidableEq nu]
    (f : (Fin N × nu) → ℝ) {m : ℕ} (hm : m < N) (j : nu) (c : ℝ) :
    (∑ p : Fin N × nu, (if p.1.1 = m ∧ p.2 = j then c else 0) * f p) = c * f (⟨m, hm⟩, j) := by
  rw [Finset.sum_eq_single (⟨m, hm⟩, j)]
  · simp
  · intro p _ hne
    have hnot : ¬ (p.1.1 = m ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext (Fin.ext h1) h2)
    simp [hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Exact polyhedral equivalence for the full CT-LMPC constraint system**:
`Optimization.IsQPFeasible A_qp b_qp [u; ξ; η]` holds if and only if $(u, \xi, \eta)$ satisfies
all input box bounds, input ROM bounds, NS-shifted soft output bounds, and slack nonnegativity
constraints of `\label{eq:LQOCP-MPC}`. -/
theorem isQPFeasible_ctlmpc_iff (N : ℕ) {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz] [DecidableEq nz]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nz nx ℝ) (D : Matrix nz nu ℝ)
    (x₀ : nx → ℝ) (u_prev0 : nu → ℝ)
    (uMin uMax duMin duMax : Fin N → nu → ℝ)
    (zMin zMax zHat_s : Fin N → nz → ℝ)
    (u : (Fin N × nu) → ℝ) (xi eta : (Fin N × nz) → ℝ) :
    IsQPFeasible (ctlmpcConstraintMat N A B C D)
        (ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s)
        (Sum.elim u (Sum.elim xi eta)) ↔
      (∀ (k : Fin N) (j : nu), uMin k j ≤ u (k, j) ∧ u (k, j) ≤ uMax k j) ∧
      (∀ (k : Fin N) (j : nu),
        let uPrev := if hk : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else u_prev0 j
        duMin k j ≤ u (k, j) - uPrev ∧ u (k, j) - uPrev ≤ duMax k j) ∧
      (∀ (r : Fin N) (i : nz),
        let zPred := (C *ᵥ (rolloutFreeResponse A x₀ (r.1 + 1) +
          rolloutInputMap N A B (r.1 + 1) *ᵥ u) + D *ᵥ fun j ↦ u (r, j)) i
        zMin r i - zHat_s r i - xi (r, i) ≤ zPred ∧
          zPred ≤ zMax r i - zHat_s r i + eta (r, i)) ∧
      (∀ (r : Fin N) (i : nz), 0 ≤ xi (r, i) ∧ 0 ≤ eta (r, i)) := by
  have hrow_in_lo : ∀ (k : Fin N) (j : nu),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.inputLower k j) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.inputLower k j) ↔ uMin k j ≤ u (k, j) := by
    intro k j
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_prod_single_val]
    constructor <;> intro h <;> linarith
  have hrow_in_hi : ∀ (k : Fin N) (j : nu),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.inputUpper k j) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.inputUpper k j) ↔ u (k, j) ≤ uMax k j := by
    intro k j
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_prod_single_val]
    constructor <;> intro h <;> linarith
  have hrow_rom_lo : ∀ (k : Fin N) (j : nu),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.romLower k j) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.romLower k j) ↔
        duMin k j ≤ u (k, j) -
          (if hk : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else u_prev0 j) := by
    intro k j
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_single_val]
    by_cases hk : 0 < k.1
    · have hk0 : k.1 ≠ 0 := Nat.ne_of_gt hk
      simp only [hk, ↓reduceDIte, hk0, ↓reduceIte, sub_zero]
      rw [sum_prod_single_idx u (by omega) j 1]
      constructor <;> intro h <;> linarith
    · have hk0 : k.1 = 0 := Nat.eq_zero_of_not_pos hk
      simp only [hk0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        add_zero]
      constructor <;> intro h <;> linarith
  have hrow_rom_hi : ∀ (k : Fin N) (j : nu),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.romUpper k j) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.romUpper k j) ↔
        u (k, j) - (if hk : 0 < k.1 then u (⟨k.1 - 1, by omega⟩, j) else u_prev0 j) ≤
          duMax k j := by
    intro k j
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_single_val]
    by_cases hk : 0 < k.1
    · have hk0 : k.1 ≠ 0 := Nat.ne_of_gt hk
      simp only [hk, ↓reduceDIte, hk0, ↓reduceIte, add_zero]
      rw [sum_prod_single_idx u (by omega) j (-1)]
      constructor <;> intro h <;> linarith
    · have hk0 : k.1 = 0 := Nat.eq_zero_of_not_pos hk
      simp only [hk0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        add_zero]
      constructor <;> intro h <;> linarith
  have hrow_out_lo : ∀ (r : Fin N) (i : nz),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.outputLower r i) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.outputLower r i) ↔
        zMin r i - zHat_s r i - xi (r, i) ≤
          (C *ᵥ (rolloutFreeResponse A x₀ (r.1 + 1) +
            rolloutInputMap N A B (r.1 + 1) *ᵥ u) + D *ᵥ fun j ↦ u (r, j)) i := by
    intro r i
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [sum_prod_single_val xi r i (-1)]
    have hCG : (∑ p : Fin N × nu, (C * rolloutInputMap N A B (r.1 + 1)) i p * u p) =
        (C *ᵥ (rolloutInputMap N A B (r.1 + 1) *ᵥ u)) i := by
      rw [Matrix.mulVec_mulVec]; rfl
    have hDu : (∑ p : Fin N × nu, (if p.1 = r then D i p.2 else 0) * u p) =
        (D *ᵥ fun j ↦ u (r, j)) i := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [Matrix.mulVec, dotProduct]
      · intro r' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hCG, hDu, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
    change -(C *ᵥ (rolloutInputMap N A B (r.1 + 1) *ᵥ u)) i - (D *ᵥ fun j ↦ u (r, j)) i +
        -1 * xi (r, i) ≤ (C *ᵥ rolloutFreeResponse A x₀ (r.1 + 1)) i - zMin r i + zHat_s r i ↔ _
    constructor <;> intro h <;> linarith
  have hrow_out_hi : ∀ (r : Fin N) (i : nz),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.outputUpper r i) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.outputUpper r i) ↔
        (C *ᵥ (rolloutFreeResponse A x₀ (r.1 + 1) +
          rolloutInputMap N A B (r.1 + 1) *ᵥ u) + D *ᵥ fun j ↦ u (r, j)) i ≤
          zMax r i - zHat_s r i + eta (r, i) := by
    intro r i
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add, add_mul, Finset.sum_add_distrib]
    rw [sum_prod_single_val eta r i (-1)]
    have hCG : (∑ p : Fin N × nu, (C * rolloutInputMap N A B (r.1 + 1)) i p * u p) =
        (C *ᵥ (rolloutInputMap N A B (r.1 + 1) *ᵥ u)) i := by
      rw [Matrix.mulVec_mulVec]; rfl
    have hDu : (∑ p : Fin N × nu, (if p.1 = r then D i p.2 else 0) * u p) =
        (D *ᵥ fun j ↦ u (r, j)) i := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [Matrix.mulVec, dotProduct]
      · intro r' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hCG, hDu, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
    change (C *ᵥ (rolloutInputMap N A B (r.1 + 1) *ᵥ u)) i + (D *ᵥ fun j ↦ u (r, j)) i +
        -1 * eta (r, i) ≤ zMax r i - zHat_s r i - (C *ᵥ rolloutFreeResponse A x₀ (r.1 + 1)) i ↔ _
    constructor <;> intro h <;> linarith
  have hrow_xi : ∀ (r : Fin N) (i : nz),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.slackXiNonneg r i) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.slackXiNonneg r i) ↔ 0 ≤ xi (r, i) := by
    intro r i
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [sum_prod_single_val]
    constructor <;> intro h <;> linarith
  have hrow_eta : ∀ (r : Fin N) (i : nz),
      (ctlmpcConstraintMat N A B C D *ᵥ Sum.elim u (Sum.elim xi eta)) (.slackEtaNonneg r i) ≤
        ctlmpcConstraintRhs N A C x₀ u_prev0 uMin uMax duMin duMax zMin zMax zHat_s
          (.slackEtaNonneg r i) ↔ 0 ≤ eta (r, i) := by
    intro r i
    simp only [ctlmpcConstraintMat, ctlmpcConstraintRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero]
    simp only [zero_add]
    rw [sum_prod_single_val]
    constructor <;> intro h <;> linarith
  rw [isQPFeasible_iff]
  refine ⟨fun h ↦ ⟨fun k j ↦ ⟨(hrow_in_lo k j).mp (h _), (hrow_in_hi k j).mp (h _)⟩,
      fun k j ↦ ⟨(hrow_rom_lo k j).mp (h _), (hrow_rom_hi k j).mp (h _)⟩,
      fun r i ↦ ⟨(hrow_out_lo r i).mp (h _), (hrow_out_hi r i).mp (h _)⟩,
      fun r i ↦ ⟨(hrow_xi r i).mp (h _), (hrow_eta r i).mp (h _)⟩⟩,
    fun ⟨h1, h2, h3, h4⟩ idx ↦ ?_⟩
  cases idx with
  | inputLower k j => exact (hrow_in_lo k j).mpr (h1 k j).1
  | inputUpper k j => exact (hrow_in_hi k j).mpr (h1 k j).2
  | romLower k j => exact (hrow_rom_lo k j).mpr (h2 k j).1
  | romUpper k j => exact (hrow_rom_hi k j).mpr (h2 k j).2
  | outputLower r i => exact (hrow_out_lo r i).mpr (h3 r i).1
  | outputUpper r i => exact (hrow_out_hi r i).mpr (h3 r i).2
  | slackXiNonneg r i => exact (hrow_xi r i).mpr (h4 r i).1
  | slackEtaNonneg r i => exact (hrow_eta r i).mpr (h4 r i).2

/-- **Existence and uniqueness of the globally optimal CT-LMPC QP plan**
$w^* = [u^*; \xi^*; \eta^*]$ whenever the polyhedral feasible set is nonempty and $H \succ 0$. -/
theorem existsUnique_ctlmpcQP_minimizer {N : ℕ} {nu nz : Type*}
    [Fintype nu] [Fintype nz]
    {H : Matrix (CTLMPCVarIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ} (hH : H.PosDef)
    (g : CTLMPCVarIdx N nu nz → ℝ)
    (A_qp : Matrix (CTLMPCConstraintIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ)
    (b_qp : CTLMPCConstraintIdx N nu nz → ℝ)
    (hfeas : ∃ w₀ : CTLMPCVarIdx N nu nz → ℝ, IsQPFeasible A_qp b_qp w₀) :
    ∃! wStar : CTLMPCVarIdx N nu nz → ℝ, IsQPPrimalOpt H g A_qp b_qp wStar :=
  existsUnique_isQPPrimalOpt_of_posDef hH g A_qp b_qp hfeas

/-- **KKT optimality characterization for the CT-LMPC quadratic program**: $w^*$ is a global
primal minimizer if and only if there exists a dual multiplier vector $\lambda \ge 0$ satisfying
the first-order Karush–Kuhn–Tucker conditions. -/
theorem isQPPrimalOpt_ctlmpc_iff_exists_isQPKKT {N : ℕ} {nu nz : Type*}
    [Fintype nu] [Fintype nz]
    {H : Matrix (CTLMPCVarIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ} (hH : H.PosSemidef)
    (g : CTLMPCVarIdx N nu nz → ℝ)
    (A_qp : Matrix (CTLMPCConstraintIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ)
    (b_qp : CTLMPCConstraintIdx N nu nz → ℝ) (wStar : CTLMPCVarIdx N nu nz → ℝ) :
    IsQPPrimalOpt H g A_qp b_qp wStar ↔
      ∃ lam : CTLMPCConstraintIdx N nu nz → ℝ, IsQPKKT H g A_qp b_qp wStar lam :=
  isQPPrimalOpt_iff_exists_isQPKKT hH g A_qp b_qp wStar

end FullCTLMPCQP

section AlgorithmsOneAndTwo

/-- **Algorithm 1 (`\label{algo:DesignOfLQMPC}`, offline CT-LMPC design)**: computes the discrete
stochastic matrices $(A^s, R_{ww})$, stationary Kalman gain $K_{fx}$, horizon rollout operators
$(b, \Gamma)$, condensed QP Hessian $H$, and slack gradient $g_{\tilde s}$ at sampling time $T_s$.
-/
noncomputable def designCTLMPCOffline (N : ℕ) {nx nu nz ns nw : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz] [DecidableEq nz]
    [Fintype ns] [DecidableEq ns] [Fintype nw]
    (Ad : Matrix nx nx ℝ) (Bd : Matrix nx nu ℝ)
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cs : Matrix nz ns ℝ)
    (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ)
    (Q_du : Matrix nu nu ℝ) (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta : nz → ℝ)
    (Ts : ℝ) (x₀ : nx → ℝ) :
    Matrix ns ns ℝ × Matrix ns ns ℝ × Matrix ns nz ℝ ×
      (Fin N → nx → ℝ) × (Fin N → Matrix nx (Fin N × nu) ℝ) ×
      Matrix (CTLMPCVarIdx N nu nz) (CTLMPCVarIdx N nu nz) ℝ ×
      (((Fin N × nz) ⊕ (Fin N × nz)) → ℝ) :=
  let As := zohStateMat Ac_s Ts
  let Rww := sampledProcessCov Ac_s Bc_s Ts
  let Kfx := nsKalmanGain Cs Rvv Ps
  let b := fun k : Fin N ↦ rolloutFreeResponse Ad x₀ k.1
  let Gamma := fun k : Fin N ↦ rolloutInputMap N Ad Bd k.1
  let H := ctlmpcQPHessian (trackingQPHessian N Ad Bd Q) (romEcoQPHessian N Q_du)
    (softSlackQPHessian N Q_xi Q_eta)
  let gs := softSlackQPGradient N q_xi q_eta
  (As, Rww, Kfx, b, Gamma, H, gs)

/-- **Algorithm 2 (`\label{algo:ImplementationOfLQMPC}`, online CT-LMPC step)**: runs the NS Kalman
filter update $\hat x^s_{k|k}$, predicts $\hat z^s_{k+j|k}$ for $j = 1, \dots, N$, updates the
reference-shifted linear terms $q_{k+j} = M [\bar z_{k+j}; \bar u_{k+j}]$, assembles the online
QP gradient $g = [g_{\tilde z} + g_{\tilde u}; g_{\tilde s}]$ and constraint RHS $b_{\mathrm{qp}}$,
and extracts the applied control $u_k = u^*_0$ from the optimal QP decision $w^*$. -/
noncomputable def implementCTLMPCOnline (N : ℕ) [NeZero N] {nx nu nz ns : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz]
    [Fintype ns] [DecidableEq ns]
    (Ad : Matrix nx nx ℝ) (Bd : Matrix nx nu ℝ) (Cd : Matrix nz nx ℝ)
    (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ) (Kfx : Matrix ns nz ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (M : Matrix (nx ⊕ nu) (nz ⊕ nu) ℝ)
    (Q_du : Matrix nu nu ℝ) (q_eco : nu → ℝ)
    (gs : ((Fin N × nz) ⊕ (Fin N × nz)) → ℝ)
    (x_d : nx → ℝ) (zHat_d : nz → ℝ) (y_k : nz → ℝ) (xHat_s_prior : ns → ℝ)
    (u_prev : nu → ℝ) (zBar : Fin N → nz → ℝ) (uBar : Fin N → nu → ℝ)
    (uMin uMax duMin duMax : Fin N → nu → ℝ) (zMin zMax : Fin N → nz → ℝ)
    (wStar : CTLMPCVarIdx N nu nz → ℝ) :
    (nu → ℝ) × (ns → ℝ) × (CTLMPCVarIdx N nu nz → ℝ) × (CTLMPCConstraintIdx N nu nz → ℝ) :=
  let y_s := nsStochMeas y_k zHat_d
  let e_k := nsInnovation Cs xHat_s_prior y_s
  let xHat_s_post := nsKalmanFilterUpdate xHat_s_prior Kfx e_k
  let zHat_s_pred := fun j : Fin N ↦ nsStochOutputPred As Cs xHat_s_post (j.1 + 1)
  let q_stage := fun j : Fin N ↦ M *ᵥ Sum.elim (zBar j - zHat_s_pred j) (uBar j)
  let gz := trackingQPGradient N Ad Bd Q q_stage x_d
  let gu := romEcoQPGradient N Q_du q_eco u_prev
  let g := ctlmpcQPGradient gz gu gs
  let b_qp := ctlmpcConstraintRhs N Ad Cd x_d u_prev uMin uMax duMin duMax zMin zMax zHat_s_pred
  let u_k := fun j : nu ↦ wStar (Sum.inl (⟨0, NeZero.pos N⟩, j))
  (u_k, xHat_s_post, g, b_qp)

/-- **End-to-end consistency of Algorithm 1 and Algorithm 2**: the offline Hessian and online
gradient/RHS produced by `designCTLMPCOffline` and `implementCTLMPCOnline` match `ctlmpcQPHessian`,
`ctlmpcQPGradient`, and `ctlmpcConstraintRhs` with certainty-equivalence shifted references
$\bar z_{k+j} - \hat z^s_{k+j|k}$. -/
theorem implementCTLMPCOnline_matches_ctlmpcQP (N : ℕ) [NeZero N] {nx nu nz ns nw : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz] [DecidableEq nz]
    [Fintype ns] [DecidableEq ns] [Fintype nw]
    (Ad : Matrix nx nx ℝ) (Bd : Matrix nx nu ℝ) (Cd : Matrix nz nx ℝ)
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cs : Matrix nz ns ℝ)
    (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ)
    (Q : Matrix (nx ⊕ nu) (nx ⊕ nu) ℝ) (M : Matrix (nx ⊕ nu) (nz ⊕ nu) ℝ)
    (Q_du : Matrix nu nu ℝ) (q_eco : nu → ℝ)
    (Q_xi Q_eta : Matrix nz nz ℝ) (q_xi q_eta : nz → ℝ)
    (Ts : ℝ) (x_d : nx → ℝ) (zHat_d : nz → ℝ) (y_k : nz → ℝ) (xHat_s_prior : ns → ℝ)
    (u_prev : nu → ℝ) (zBar : Fin N → nz → ℝ) (uBar : Fin N → nu → ℝ)
    (uMin uMax duMin duMax : Fin N → nu → ℝ) (zMin zMax : Fin N → nz → ℝ)
    (wStar : CTLMPCVarIdx N nu nz → ℝ) :
    let off := designCTLMPCOffline N Ad Bd Ac_s Bc_s Cs Rvv Ps Q Q_du Q_xi Q_eta q_xi q_eta Ts x_d
    let onl := implementCTLMPCOnline N Ad Bd Cd off.1 Cs off.2.2.1 Q M Q_du q_eco
      off.2.2.2.2.2.2 x_d zHat_d y_k xHat_s_prior u_prev zBar uBar uMin uMax duMin duMax zMin zMax
      wStar
    let zHat_s_pred := fun j : Fin N ↦ nsStochOutputPred off.1 Cs onl.2.1 (j.1 + 1)
    let q_stage := fun j : Fin N ↦ M *ᵥ Sum.elim (zBar j - zHat_s_pred j) (uBar j)
    off.2.2.2.2.2.1 =
        ctlmpcQPHessian (trackingQPHessian N Ad Bd Q) (romEcoQPHessian N Q_du)
          (softSlackQPHessian N Q_xi Q_eta) ∧
      onl.2.2.1 =
        ctlmpcQPGradient (trackingQPGradient N Ad Bd Q q_stage x_d)
          (romEcoQPGradient N Q_du q_eco u_prev) (softSlackQPGradient N q_xi q_eta) ∧
      onl.2.2.2 =
        ctlmpcConstraintRhs N Ad Cd x_d u_prev uMin uMax duMin duMax zMin zMax zHat_s_pred := by
  exact ⟨rfl, rfl, rfl⟩

end AlgorithmsOneAndTwo

section SamplingTimeScalingAndBenchmark

/-- Conventional discrete-time LMPC objective
with sampling-time-invariant weights $Q_{cz}$ and $Q_{c\Delta u}$. -/
def dtlmpcObj (N : ℕ) {nz nu : Type*} [Fintype nz] [Fintype nu]
    (Qcz : Matrix nz nz ℝ) (Qc_du : Matrix nu nu ℝ)
    (z : Fin N → nz → ℝ) (zBar : Fin N → nz → ℝ)
    (u : Fin N → nu → ℝ) (u_prev0 : nu → ℝ) : ℝ :=
  ∑ k : Fin N,
    (((z k - zBar k) ⬝ᵥ (Qcz *ᵥ (z k - zBar k))) +
      ((u k - if hk : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else u_prev0) ⬝ᵥ
        (Qc_du *ᵥ (u k - if hk : 0 < k.1 then u ⟨k.1 - 1, by omega⟩ else u_prev0))))

/-- **Sampling-time scaling contrast between CT-LMPC and conventional DT-LMPC** (Sections 3–4):
in CT-LMPC, the tracking weight $Q(T_s)$ scales linearly with $T_s$ ($T_s^{-1} Q(T_s) \to
\tilde C^\top Q_{c\tilde z} \tilde C$ as $T_s \to 0$) while the discrete ROM penalty
$Q_{\Delta u}(T_s) = T_s^{-1} Q_{c\Delta u}$ scales inversely with $T_s$ ($T_s \cdot
Q_{\Delta u}(T_s) = Q_{c\Delta u}$), whereas conventional DT-LMPC (`dtlmpcObj`) holds both
weights independent of $T_s$. -/
theorem ctlmpc_vs_dtlmpc_samplingTime_scaling {nx nu nz : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu] [Fintype nz]
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ) (Cc : Matrix nz nx ℝ) (Dc : Matrix nz nu ℝ)
    (Qcz : Matrix nz nz ℝ) (Qcu : Matrix nu nu ℝ) (Qc_du : Matrix nu nu ℝ) :
    Filter.Tendsto
        (fun Ts : ℝ ↦ Ts⁻¹ • sampledLQWeight Ac Bc (augTrackingOutputMat Cc)
          (augTrackingFeedthroughMat Dc) (diagTrackingWeight Qcz Qcu) Ts)
        (nhdsWithin 0 {0}ᶜ)
        (nhds ((Matrix.fromCols (augTrackingOutputMat Cc) (augTrackingFeedthroughMat Dc))ᵀ *
          diagTrackingWeight Qcz Qcu *
          Matrix.fromCols (augTrackingOutputMat Cc) (augTrackingFeedthroughMat Dc))) ∧
      ∀ {Ts : ℝ}, Ts ≠ 0 → Ts • (Ts⁻¹ • Qc_du) = Qc_du :=
  ⟨tendsto_inv_smul_sampledLQWeight Ac Bc (augTrackingOutputMat Cc)
      (augTrackingFeedthroughMat Dc) (diagTrackingWeight Qcz Qcu),
    fun hTs ↦ smul_inv_smul₀ hTs Qc_du⟩

private lemma dotProduct_diagTrackingWeight_sumElim_nonneg {nz nu : Type*} [Fintype nz] [Fintype nu]
    {Qcz : Matrix nz nz ℝ} {Qcu : Matrix nu nu ℝ}
    (hcz : Qcz.PosSemidef) (hcu : Qcu.PosSemidef) (ez : nz → ℝ) (eu : nu → ℝ) :
    0 ≤ Sum.elim ez eu ⬝ᵥ (diagTrackingWeight Qcz Qcu *ᵥ Sum.elim ez eu) := by
  have h := dotProduct_diagTrackingWeight_sumElim Qcz Qcu ez eu
  have h1 : 0 ≤ ez ⬝ᵥ (Qcz *ᵥ ez) := by simpa using hcz.dotProduct_mulVec_nonneg ez
  have h2 : 0 ≤ eu ⬝ᵥ (Qcu *ᵥ eu) := by simpa using hcu.dotProduct_mulVec_nonneg eu
  linarith

/-- **Joint intended-domain non-vacuity and benchmark instantiation** (Section 3.1 delayed SISO
structure): for a first-order plant ($n_x = 1, n_u = 1, n_z = 1$) with fractional input delay
$\tau = 5/2 > 0$, sampling time $T_s = 5 > 0$ ($m = 0, \theta = 5/2 \in (0, T_s)$), horizon
$N = 2$, and positive weights $Q_{cz} = 20 I_1, Q_{cu} = I_1, Q_{c\Delta u} = I_1,
Q_{c\xi} = Q_{c\eta} = 100 I_1$:
1. the ZOH plant state-transition matrix $\Phi(A_c, T_s) = e^{-1/4} I_1$ is invertible;
2. the stochastic filter has $R_{ww} \succ 0$, $(A^s, C^s)$ observable/detectable, $(A^s, G_w)$
   stabilizable, and a unique stationary stabilizing DARE solution $P^s$;
3. the full CT-LMPC QP Hessian $H$ is strictly positive definite ($H \succ 0$);
4. the 8-block CT-LMPC polyhedron $A_{\mathrm{qp}} w \le b_{\mathrm{qp}}$ is nonempty; and
5. there exists a unique globally optimal CT-LMPC QP solution $w^* = [u^*; \xi^*; \eta^*]$. -/
theorem ctlmpc_siso_delayed_benchmark_instantiation :
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := -(1 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Bc : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cc : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Dc : Matrix (Fin 1) (Fin 1) ℝ := 0
    let τ : ℝ := 5 / 2
    let Ts : ℝ := 5
    let m := zohDelaySteps τ Ts
    let θ := zohDelayRem τ Ts
    let Ad := delayedZohStateMat Ac Bc Ts m θ
    let Bd := delayedZohInputMat Ac Bc Ts m θ
    let Cd := delayedZohOutputMat Cc Dc m θ
    let Dd := delayedZohFeedthroughMat Dc m θ
    let Ac_s : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Bc_s : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Rvv : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q := sampledLQWeight Ad Bd (augTrackingOutputMat Cd)
      (augTrackingFeedthroughMat Dd)
      (diagTrackingWeight ((20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1) Ts
    let Q_du : Matrix (Fin 1) (Fin 1) ℝ := (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Q_xi : Matrix (Fin 1) (Fin 1) ℝ := (500 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Q_eta : Matrix (Fin 1) (Fin 1) ℝ := (500 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let H := ctlmpcQPHessian (trackingQPHessian 2 Ad Bd Q) (romEcoQPHessian 2 Q_du)
      (softSlackQPHessian 2 Q_xi Q_eta)
    let g := ctlmpcQPGradient (trackingQPGradient 2 Ad Bd Q 0 0)
      (romEcoQPGradient 2 Q_du 0 0) (softSlackQPGradient 2 0 0)
    let A_qp := ctlmpcConstraintMat 2 Ad Bd Cd Dd
    let b_qp := ctlmpcConstraintRhs 2 Ad Cd 0 0 (fun _ _ ↦ -1) (fun _ _ ↦ 1)
      (fun _ _ ↦ -1) (fun _ _ ↦ 1) (fun _ _ ↦ -2) (fun _ _ ↦ 2) 0
    m = 0 ∧ θ = 5 / 2 ∧ IsUnit (zohStateMat Ac Ts) ∧
      (sampledProcessCov Ac_s Bc_s Ts).PosDef ∧
      (∃! Ps : Matrix (Fin 1) (Fin 1) ℝ,
        IsStationaryKalmanDARE (zohStateMat Ac_s Ts) Cs (Bc_s * Bc_sᵀ) Rvv Ps) ∧
      H.PosDef ∧
      (∃ w₀ : CTLMPCVarIdx 2 (Fin 1) (Fin 1) → ℝ, IsQPFeasible A_qp b_qp w₀) ∧
      (∃! wStar : CTLMPCVarIdx 2 (Fin 1) (Fin 1) → ℝ, IsQPPrimalOpt H g A_qp b_qp wStar) := by
  intro Ac Bc Cc Dc τ Ts m θ Ad Bd Cd Dd Ac_s Bc_s Cs Rvv Q Q_du Q_xi Q_eta H g A_qp b_qp
  have hm : m = 0 := by
    rw [show m = zohDelaySteps τ Ts from rfl, zohDelaySteps_def, Nat.floor_eq_zero]
    norm_num [τ, Ts]
  have hθ : θ = 5 / 2 := by
    rw [show θ = zohDelayRem τ Ts from rfl, zohDelayRem_def,
      show zohDelaySteps τ Ts = m from rfl, hm]
    norm_num [τ, Ts]
  have hAd_unit : IsUnit (zohStateMat Ac Ts) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h00 : (zohStateMat Ac Ts) 0 0 = Real.exp (-(1 / 4 : ℝ)) := by
      have h1 := zohStateMat_fin_one_neg_smul (1 / 20 : ℝ) 5
      have h100 := congr_fun (congr_fun h1 0) 0
      simp only [Ac, Ts] at h100 ⊢
      convert h100 using 2
      norm_num
    have hdet : (zohStateMat Ac Ts).det = Real.exp (-(1 / 4 : ℝ)) := by
      rw [Matrix.det_fin_one]; exact h00
    rw [hdet]
    exact IsUnit.mk0 _ (Real.exp_ne_zero _)
  have hTs_pos : (0 : ℝ) < Ts := by norm_num [Ts]
  have hAs_schur : (zohStateMat Ac_s Ts).IsSchurStable := by
    have h1 := zohStateMat_fin_one_neg_smul 1 5
    have hAd_eq : zohStateMat Ac_s Ts = Real.exp (-5) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simpa [Ac_s, Ts] using congr_fun (congr_fun h1 0) 0
    rw [hAd_eq]
    refine Matrix.isSchurStable_smul_one ?_
    rw [abs_of_pos (Real.exp_pos (-5)), Real.exp_lt_one_iff]; norm_num
  have hctrl : Matrix.IsControllable Ac_s Bc_s :=
    Matrix.isControllable_iff_forall_exists_control.mpr fun x₀ xf ↦
      ⟨1, fun _ ↦ xf - Ac_s *ᵥ x₀, by simp [Bc_s]⟩
  have hobs : Matrix.IsObservable (zohStateMat Ac_s Ts) Cs :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun _ hx ↦ by simpa [Cs] using hx 0
  have hdare_ex : ∃! Ps : Matrix (Fin 1) (Fin 1) ℝ,
      IsStationaryKalmanDARE (zohStateMat Ac_s Ts) Cs (Bc_s * Bc_sᵀ) Rvv Ps :=
    existsUnique_isStationaryKalmanDARE Matrix.PosDef.one hobs.isDetectable
      (hAs_schur.isStabilizable Bc_s)
  have hQ_psd : Q.PosSemidef := by
    have h1 : ((20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 20)).posSemidef
    have h2 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
    have hsym := isSymm_diagTrackingWeight
      (Matrix.isHermitian_iff_isSymm.mp h1.1) (Matrix.isHermitian_iff_isSymm.mp h2.1)
    have hdiag : (diagTrackingWeight
        ((20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v ↦ by
          rw [star_trivial,
            show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) from by ext (i | i) <;> rfl]
          exact dotProduct_diagTrackingWeight_sumElim_nonneg h1 h2 (v ∘ Sum.inl) (v ∘ Sum.inr)
    exact posSemidef_sampledLQWeight Ad Bd _ _ hdiag (by norm_num [Ts])
  have hHz_psd : (trackingQPHessian 2 Ad Bd Q).PosSemidef :=
    posSemidef_trackingQPHessian 2 Ad Bd hQ_psd
  have hHu_pd : (romEcoQPHessian 2 Q_du).PosDef :=
    posDef_romEcoQPHessian_of_posDef 2 (Matrix.PosDef.one.smul (by norm_num))
  have hHs_pd : (softSlackQPHessian 2 Q_xi Q_eta).PosDef :=
    posDef_softSlackQPHessian 2 (Matrix.PosDef.one.smul (by norm_num))
      (Matrix.PosDef.one.smul (by norm_num))
  have hHzu_pd : (trackingQPHessian 2 Ad Bd Q + romEcoQPHessian 2 Q_du).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((hHz_psd.add hHu_pd.posSemidef).isHermitian) fun u hu ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have h1 : 0 ≤ u ⬝ᵥ (trackingQPHessian 2 Ad Bd Q *ᵥ u) := by
      simpa [star_trivial] using hHz_psd.dotProduct_mulVec_nonneg u
    have h2 : 0 < u ⬝ᵥ (romEcoQPHessian 2 Q_du *ᵥ u) := by
      simpa [star_trivial] using hHu_pd.dotProduct_mulVec_pos hu
    linarith
  have hH_pd : H.PosDef := posDef_ctlmpcQPHessian hHzu_pd hHs_pd
  have hfeas : ∃ w₀ : CTLMPCVarIdx 2 (Fin 1) (Fin 1) → ℝ, IsQPFeasible A_qp b_qp w₀ := by
    refine ⟨0, ?_⟩
    rw [show (0 : CTLMPCVarIdx 2 (Fin 1) (Fin 1) → ℝ) =
        Sum.elim (0 : (Fin 2 × Fin 1) → ℝ)
          (Sum.elim (0 : (Fin 2 × Fin 1) → ℝ) (0 : (Fin 2 × Fin 1) → ℝ)) by
      ext (p | (p | p)) <;> rfl, isQPFeasible_ctlmpc_iff]
    refine ⟨fun _ _ ↦ by norm_num, fun k _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    · split_ifs <;> simp
    · simp [rolloutFreeResponse_def, rolloutInputMap_def, Matrix.mulVec, dotProduct]
  exact ⟨hm, hθ, hAd_unit, posDef_sampledProcessCov_of_isControllable hctrl hTs_pos,
    hdare_ex, hH_pd, hfeas, existsUnique_ctlmpcQP_minimizer hH_pd g A_qp b_qp hfeas⟩

end SamplingTimeScalingAndBenchmark

end Papers.arxiv_2407_18825
