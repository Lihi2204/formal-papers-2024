module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Papers.arxiv_2403_04291.Projection

/-!
# CNFDP Scheme with Discrete $L^2$ Projection (Section 2.2)

Formalization of the Crank–Nicolson finite-difference prediction-projection scheme (CNFDP) from
Section 2.2 of Tong and Cai (arXiv:2403.04291): mass-compatible initialization `\eqref{eq:ini}`,
first-step startup `\eqref{ps1a}`, three-level Crank–Nicolson / Adams–Bashforth predictor
`\eqref{pseca}`–`\eqref{psecb}`, discrete $L^2$ projection `\eqref{ps2}`–`\eqref{projmass}`,
Poisson update `\eqref{pphi}`, unique solvability, Lemma 2.4, and
Lemma 2.5.

## Main declarations

* `CNFDPIterate`, `cnfdpInitMass`, `cnfdpInit`, `cnfdpStep0`, `cnfdpStep`, `cnfdpSeq`.
* `cnfdpSeq_p_nonneg`, `cnfdpSeq_n_nonneg`, `cnfdpSeq_p_mass`, `cnfdpSeq_n_mass`,
  `cnfdpSeq_pTilde_mass`, `cnfdpSeq_nTilde_mass`, `cnfdpSeq_phi_isMeanZero`,
  `cnfdpSeq_poisson_eq`, `cnfdpSeq_isL2KKT_p`, `cnfdpSeq_isL2KKT_n`, `cnfdpSeq_coupled_isMinOn`,
  `cnfdpSeq_step0_p_eq`, `cnfdpSeq_step0_n_eq`, `cnfdpSeq_step_p_eq`, `cnfdpSeq_step_n_eq`.
* `IsCNFDPSolution`, `isCNFDPSolution_cnfdpSeq`, `eq_cnfdpSeq_of_isCNFDPSolution`,
  `existsUnique_cnfdp_solution`.
* `cnfdp_multipliers_eq`, `cnfdp_multipliers_nonneg` (Lemma 2.4 / `\label{lem:lampoistive}`).
* `cnfdp_projection_energy_eq`, `cnfdp_projection_energy_bound`
  (Lemma 2.5 / `\label{lem:solucomp}`).

## Source correspondence

* `PNP_mp_arxiv.tex` (arXiv:2403.04291), Section 2.2:
  * `\eqref{eq:ini}`: `cnfdpInitMass`, `cnfdpInit`, `cnfdpInit_p_mass`, `cnfdpInit_n_mass`,
    `cnfdpInit_poisson_eq`.
  * `\eqref{ps1a}`, `\eqref{pseca}`–`\eqref{pphi}`: `cnfdpStep0`, `cnfdpStep`, `cnfdpSeq`,
    `IsCNFDPSolution`, `existsUnique_cnfdp_solution`.
  * Lemma 2.4: `cnfdp_multipliers_eq`, `cnfdp_multipliers_nonneg`.
  * Lemma 2.5: `cnfdp_projection_energy_eq`,
    `cnfdp_projection_energy_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04291

/-! ### 1. Time-Level Iterate and Mass-Compatible Initialization (`\eqref{eq:ini}`) -/

section Init

/-- Single time-level iterate of the CNFDP scheme (Section 2.2 of arXiv:2403.04291), bundling the
projected ion concentrations `(p, n)`, intermediate predictor values `(pTilde, nTilde)`, mean-zero
electric potential `phi`, positivity multipliers `(lam, eta)`, and mass multipliers `(xi, gamma)`.
-/
@[ext]
structure CNFDPIterate (N : ℕ) where
  /-- Projected positive ion concentration $p_h^k \in X$. -/
  p : GridFun N
  /-- Projected negative ion concentration $n_h^k \in X$. -/
  n : GridFun N
  /-- Intermediate Crank–Nicolson predictor $\tilde{p}_h^k \in X$. -/
  pTilde : GridFun N
  /-- Intermediate Crank–Nicolson predictor $\tilde{n}_h^k \in X$. -/
  nTilde : GridFun N
  /-- Mean-zero discrete electric potential $\phi_h^k \in X_0$. -/
  phi : GridFun N
  /-- Positivity Lagrange multiplier $\lambda_h^k \in X$ associated with $p_h^k$. -/
  lam : GridFun N
  /-- Positivity Lagrange multiplier $\eta_h^k \in X$ associated with $n_h^k$. -/
  eta : GridFun N
  /-- Mass-conservation Lagrange multiplier $\xi^k \in \mathbb{R}$ associated with $p_h^k$. -/
  xi : ℝ
  /-- Mass-conservation Lagrange multiplier $\gamma^k \in \mathbb{R}$ associated with $n_h^k$. -/
  gamma : ℝ

/-- Conserved discrete initial mass
$M_0 = \max\{\langle p_0, 1 \rangle, \langle n_0, 1 \rangle\}$ for `\eqref{eq:ini}`. -/
noncomputable def cnfdpInitMass (L : ℝ) (N : ℕ) [NeZero N] (p0 n0 : GridFun N) : ℝ :=
  max (l2Inner L N p0 (constOne N)) (l2Inner L N n0 (constOne N))

theorem cnfdpInitMass_def (L : ℝ) (N : ℕ) [NeZero N] (p0 n0 : GridFun N) :
    cnfdpInitMass L N p0 n0 =
      max (l2Inner L N p0 (constOne N)) (l2Inner L N n0 (constOne N)) := rfl

theorem cnfdpInitMass_pos {L : ℝ} {N : ℕ} [NeZero N] {p0 n0 : GridFun N}
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    0 < cnfdpInitMass L N p0 n0 :=
  lt_of_lt_of_le (lt_min hp0 hn0) ((min_le_left _ _).trans (le_max_left _ _))

/-- Mass-compatible initialization `\eqref{eq:ini}` at time level $k = 0$:
$p_h^0 = (M_0 / \langle p_0, 1 \rangle) p_0$, $n_h^0 = (M_0 / \langle n_0, 1 \rangle) n_0$,
and $-\Delta_h \phi_h^0 = p_h^0 - n_h^0$ with $\phi_h^0 \in X_0$. -/
noncomputable def cnfdpInit (L : ℝ) (N : ℕ) [NeZero N] (p0 n0 : GridFun N) : CNFDPIterate N :=
  let M₀ := cnfdpInitMass L N p0 n0
  let p₀ := (M₀ / l2Inner L N p0 (constOne N)) • p0
  let n₀ := (M₀ / l2Inner L N n0 (constOne N)) • n0
  { p := p₀, n := n₀, pTilde := p₀, nTilde := n₀, phi := solvePoisson L N (p₀ - n₀)
    lam := 0, eta := 0, xi := 0, gamma := 0 }

theorem cnfdpInit_phi_isMeanZero (L : ℝ) (N : ℕ) [NeZero N] (p0 n0 : GridFun N) :
    IsMeanZero (cnfdpInit L N p0 n0).phi := solvePoisson_isMeanZero L N _

variable {L : ℝ} {N : ℕ} [NeZero N] {p0 n0 : GridFun N}

theorem cnfdpInit_p_nonneg (hp0_nn : ∀ q, 0 ≤ p0 q) (hp0 : 0 < l2Inner L N p0 (constOne N))
    (q : ZMod N × ZMod N) : 0 ≤ (cnfdpInit L N p0 n0).p q :=
  mul_nonneg (div_nonneg (lt_of_lt_of_le hp0 (le_max_left _ _)).le hp0.le) (hp0_nn q)
theorem cnfdpInit_n_nonneg (hn0_nn : ∀ q, 0 ≤ n0 q) (hn0 : 0 < l2Inner L N n0 (constOne N))
    (q : ZMod N × ZMod N) : 0 ≤ (cnfdpInit L N p0 n0).n q :=
  mul_nonneg (div_nonneg (lt_of_lt_of_le hn0 (le_max_right _ _)).le hn0.le) (hn0_nn q)
theorem cnfdpInit_p_mass (hp0 : 0 < l2Inner L N p0 (constOne N)) :
    l2Inner L N (cnfdpInit L N p0 n0).p (constOne N) = cnfdpInitMass L N p0 n0 := by
  change l2Inner L N ((cnfdpInitMass L N p0 n0 / l2Inner L N p0 (constOne N)) • p0) (constOne N) = _
  rw [l2Inner_smul_left, div_mul_cancel₀ _ hp0.ne']
theorem cnfdpInit_n_mass (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    l2Inner L N (cnfdpInit L N p0 n0).n (constOne N) = cnfdpInitMass L N p0 n0 := by
  change l2Inner L N ((cnfdpInitMass L N p0 n0 / l2Inner L N n0 (constOne N)) • n0) (constOne N) = _
  rw [l2Inner_smul_left, div_mul_cancel₀ _ hn0.ne']
theorem cnfdpInit_poisson_eq (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N))
    (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    -laplacianH L N (cnfdpInit L N p0 n0).phi =
      (cnfdpInit L N p0 n0).p - (cnfdpInit L N p0 n0).n := by
  refine solvePoisson_spec hL ?_
  rw [isMeanZero_iff_l2Inner_constOne hL, l2Inner_sub_left, l2Inner_smul_left, l2Inner_smul_left,
    div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hn0.ne', sub_self]

end Init

/-! ### 2. CNFDP Time-Stepping Operators and Solution Sequence -/

section Stepping

private lemma step0_eq_iff {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (u v g : GridFun N) :
    τ⁻¹ • (u - v) = laplacianH L N u + g ↔ u - τ • laplacianH L N u = v + τ • g := by
  constructor <;> intro h <;> ext q <;> have hq := congrFun h q <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢
  · have hm := congrArg (τ * ·) hq; rw [mul_inv_cancel_left₀ hτ] at hm; linarith
  · rw [show u q - v q = τ * (laplacianH L N u q + g q) by linarith, inv_mul_cancel_left₀ hτ]
private lemma step0_sub_iff {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (u v g : GridFun N) :
    τ⁻¹ • (u - v) = laplacianH L N u - g ↔ u - τ • laplacianH L N u = v - τ • g := by
  rw [show laplacianH L N u - g = laplacianH L N u + -g from sub_eq_add_neg _ _,
    show v - τ • g = v + τ • (-g) by rw [smul_neg, sub_eq_add_neg]]; exact step0_eq_iff hτ u v (-g)
private lemma step_eq_iff {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (u v g : GridFun N) :
    τ⁻¹ • (u - v) = (1 / 2 : ℝ) • laplacianH L N (u + v) + g ↔
      u - (τ / 2) • laplacianH L N u = v + (τ / 2) • laplacianH L N v + τ • g := by
  rw [laplacianH_add]
  constructor <;> intro h <;> ext q <;> have hq := congrFun h q <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢
  · have hm := congrArg (τ * ·) hq; rw [mul_inv_cancel_left₀ hτ] at hm; linarith
  · rw [show u q - v q = τ * ((1 / 2 : ℝ) * (laplacianH L N u q + laplacianH L N v q) + g q) by
      linarith, inv_mul_cancel_left₀ hτ]
private lemma step_sub_iff {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} (hτ : τ ≠ 0) (u v g : GridFun N) :
    τ⁻¹ • (u - v) = (1 / 2 : ℝ) • laplacianH L N (u + v) - g ↔
      u - (τ / 2) • laplacianH L N u = v + (τ / 2) • laplacianH L N v - τ • g := by
  rw [show (1 / 2 : ℝ) • laplacianH L N (u + v) - g =
      (1 / 2 : ℝ) • laplacianH L N (u + v) + -g from sub_eq_add_neg _ _,
    show v + (τ / 2) • laplacianH L N v - τ • g =
      v + (τ / 2) • laplacianH L N v + τ • (-g) by rw [smul_neg, sub_eq_add_neg]]
  exact step_eq_iff hτ u v (-g)
private lemma l2Inner_solveShiftedLaplacian_constOne (L : ℝ) (N : ℕ) [NeZero N] {c : ℝ}
    (hc : 0 ≤ c) (f : GridFun N) :
    l2Inner L N (solveShiftedLaplacian L N c f) (constOne N) = l2Inner L N f (constOne N) := by
  have h := congrArg (fun u ↦ l2Inner L N u (constOne N)) (solveShiftedLaplacian_spec L N hc f)
  simpa only [l2Inner_sub_left, l2Inner_smul_left, l2Inner_laplacianH_constOne, mul_zero,
    sub_zero] using h

/-- First-order startup step `\eqref{ps1a}` followed by the discrete $L^2$ projection
`\eqref{ps2}` and discrete Poisson update `\eqref{pphi}` (step $k = 0 \to 1$). -/
noncomputable def cnfdpStep0 (L : ℝ) (N : ℕ) [NeZero N] (τ M₀ : ℝ)
    (s0 : CNFDPIterate N) : CNFDPIterate N :=
  let pTilde := solveShiftedLaplacian L N τ (s0.p + τ • divAvgGrad L N s0.p s0.phi)
  let nTilde := solveShiftedLaplacian L N τ (s0.n - τ • divAvgGrad L N s0.n s0.phi)
  let p := l2Proj L N M₀ pTilde; let n := l2Proj L N M₀ nTilde
  { p := p, n := n, pTilde := pTilde, nTilde := nTilde, phi := solvePoisson L N (p - n)
    lam := l2ProjDual L N M₀ pTilde, eta := l2ProjDual L N M₀ nTilde
    xi := l2ProjMultiplier L N M₀ pTilde, gamma := l2ProjMultiplier L N M₀ nTilde }

/-- Three-level Crank–Nicolson / Adams–Bashforth step `\eqref{pseca}`–`\eqref{psecb}` followed by
the discrete $L^2$ projection `\eqref{ps2}` and discrete Poisson update `\eqref{pphi}`
(step $k + 1 \to k + 2$). -/
noncomputable def cnfdpStep (L : ℝ) (N : ℕ) [NeZero N] (τ M₀ : ℝ)
    (sPrev sCurr : CNFDPIterate N) : CNFDPIterate N :=
  let pStar := (3 / 2 : ℝ) • sCurr.p - (1 / 2 : ℝ) • sPrev.p
  let nStar := (3 / 2 : ℝ) • sCurr.n - (1 / 2 : ℝ) • sPrev.n
  let phiStar := (3 / 2 : ℝ) • sCurr.phi - (1 / 2 : ℝ) • sPrev.phi
  let pTilde := solveShiftedLaplacian L N (τ / 2)
    (sCurr.p + (τ / 2) • laplacianH L N sCurr.p + τ • divAvgGrad L N pStar phiStar)
  let nTilde := solveShiftedLaplacian L N (τ / 2)
    (sCurr.n + (τ / 2) • laplacianH L N sCurr.n - τ • divAvgGrad L N nStar phiStar)
  let p := l2Proj L N M₀ pTilde; let n := l2Proj L N M₀ nTilde
  { p := p, n := n, pTilde := pTilde, nTilde := nTilde, phi := solvePoisson L N (p - n)
    lam := l2ProjDual L N M₀ pTilde, eta := l2ProjDual L N M₀ nTilde
    xi := l2ProjMultiplier L N M₀ pTilde, gamma := l2ProjMultiplier L N M₀ nTilde }

/-- Canonical sequence of iterates generated by the CNFDP scheme `\eqref{eq:ini}`, `\eqref{ps1a}`,
and `\eqref{pseca}`–`\eqref{pphi}`. -/
noncomputable def cnfdpSeq (L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p0 n0 : GridFun N) :
    ℕ → CNFDPIterate N
  | 0 => cnfdpInit L N p0 n0
  | 1 => cnfdpStep0 L N τ (cnfdpInitMass L N p0 n0) (cnfdpInit L N p0 n0)
  | k + 2 => cnfdpStep L N τ (cnfdpInitMass L N p0 n0)
      (cnfdpSeq L N τ p0 n0 k) (cnfdpSeq L N τ p0 n0 (k + 1))

variable (L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p0 n0 : GridFun N)

theorem cnfdpSeq_zero : cnfdpSeq L N τ p0 n0 0 = cnfdpInit L N p0 n0 := rfl
theorem cnfdpSeq_one : cnfdpSeq L N τ p0 n0 1 =
    cnfdpStep0 L N τ (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 0) := rfl
theorem cnfdpSeq_succ_succ (k : ℕ) : cnfdpSeq L N τ p0 n0 (k + 2) =
    cnfdpStep L N τ (cnfdpInitMass L N p0 n0)
      (cnfdpSeq L N τ p0 n0 k) (cnfdpSeq L N τ p0 n0 (k + 1)) := rfl
theorem cnfdpSeq_succ_p (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).p =
    l2Proj L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).pTilde := by cases k <;> rfl
theorem cnfdpSeq_succ_n (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).n =
    l2Proj L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).nTilde := by cases k <;> rfl
theorem cnfdpSeq_succ_lam (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).lam =
    l2ProjDual L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).pTilde := by
  cases k <;> rfl
theorem cnfdpSeq_succ_eta (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).eta =
    l2ProjDual L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).nTilde := by
  cases k <;> rfl
theorem cnfdpSeq_succ_xi (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).xi =
    l2ProjMultiplier L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).pTilde := by
  cases k <;> rfl
theorem cnfdpSeq_succ_gamma (k : ℕ) : (cnfdpSeq L N τ p0 n0 (k + 1)).gamma =
    l2ProjMultiplier L N (cnfdpInitMass L N p0 n0) (cnfdpSeq L N τ p0 n0 (k + 1)).nTilde := by
  cases k <;> rfl
theorem cnfdpSeq_phi (k : ℕ) : (cnfdpSeq L N τ p0 n0 k).phi =
    solvePoisson L N ((cnfdpSeq L N τ p0 n0 k).p - (cnfdpSeq L N τ p0 n0 k).n) := by
  rcases k with _ | _ | k <;> rfl
theorem cnfdpSeq_phi_isMeanZero (k : ℕ) : IsMeanZero (cnfdpSeq L N τ p0 n0 k).phi := by
  rw [cnfdpSeq_phi]; exact solvePoisson_isMeanZero ..

end Stepping

/-! ### 3. Positivity, Mass Conservation, KKT Optimality, and Predictor Equations -/

section StepEqs

variable (L : ℝ) (N : ℕ) [NeZero N] {τ : ℝ} (p0 n0 : GridFun N)

/-- First-step predictor equation `\eqref{ps1a}` for $\tilde{p}_h^1$. -/
theorem cnfdpSeq_step0_p_eq (hτ : 0 < τ) :
    τ⁻¹ • ((cnfdpSeq L N τ p0 n0 1).pTilde - (cnfdpSeq L N τ p0 n0 0).p) =
      laplacianH L N (cnfdpSeq L N τ p0 n0 1).pTilde +
        divAvgGrad L N (cnfdpSeq L N τ p0 n0 0).p (cnfdpSeq L N τ p0 n0 0).phi :=
  (step0_eq_iff hτ.ne' _ _ _).mpr (solveShiftedLaplacian_spec L N hτ.le _)
/-- First-step predictor equation `\eqref{ps1a}` for $\tilde{n}_h^1$. -/
theorem cnfdpSeq_step0_n_eq (hτ : 0 < τ) :
    τ⁻¹ • ((cnfdpSeq L N τ p0 n0 1).nTilde - (cnfdpSeq L N τ p0 n0 0).n) =
      laplacianH L N (cnfdpSeq L N τ p0 n0 1).nTilde -
        divAvgGrad L N (cnfdpSeq L N τ p0 n0 0).n (cnfdpSeq L N τ p0 n0 0).phi :=
  (step0_sub_iff hτ.ne' _ _ _).mpr (solveShiftedLaplacian_spec L N hτ.le _)
/-- Three-level Crank–Nicolson predictor equation `\eqref{pseca}` for $\tilde{p}_h^{k+2}$. -/
theorem cnfdpSeq_step_p_eq (hτ : 0 < τ) (k : ℕ) :
    τ⁻¹ • ((cnfdpSeq L N τ p0 n0 (k + 2)).pTilde - (cnfdpSeq L N τ p0 n0 (k + 1)).p) =
      (1 / 2 : ℝ) • laplacianH L N
          ((cnfdpSeq L N τ p0 n0 (k + 2)).pTilde + (cnfdpSeq L N τ p0 n0 (k + 1)).p) +
        divAvgGrad L N
          ((3 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 (k + 1)).p -
            (1 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 k).p)
          ((3 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 (k + 1)).phi -
            (1 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 k).phi) :=
  (step_eq_iff hτ.ne' _ _ _).mpr (solveShiftedLaplacian_spec L N (div_nonneg hτ.le zero_le_two) _)
/-- Three-level Crank–Nicolson predictor equation `\eqref{psecb}` for $\tilde{n}_h^{k+2}$. -/
theorem cnfdpSeq_step_n_eq (hτ : 0 < τ) (k : ℕ) :
    τ⁻¹ • ((cnfdpSeq L N τ p0 n0 (k + 2)).nTilde - (cnfdpSeq L N τ p0 n0 (k + 1)).n) =
      (1 / 2 : ℝ) • laplacianH L N
          ((cnfdpSeq L N τ p0 n0 (k + 2)).nTilde + (cnfdpSeq L N τ p0 n0 (k + 1)).n) -
        divAvgGrad L N
          ((3 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 (k + 1)).n -
            (1 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 k).n)
          ((3 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 (k + 1)).phi -
            (1 / 2 : ℝ) • (cnfdpSeq L N τ p0 n0 k).phi) :=
  (step_sub_iff hτ.ne' _ _ _).mpr (solveShiftedLaplacian_spec L N (div_nonneg hτ.le zero_le_two) _)

end StepEqs

section Invariants

variable {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p0 n0 : GridFun N}

/-- Pointwise positivity $p_h^k \ge 0$ for all $k \ge 0$. -/
theorem cnfdpSeq_p_nonneg (hp0_nn : ∀ q, 0 ≤ p0 q) (hp0 : 0 < l2Inner L N p0 (constOne N)) :
    ∀ (k : ℕ) (q : ZMod N × ZMod N), 0 ≤ (cnfdpSeq L N τ p0 n0 k).p q
  | 0, q => cnfdpInit_p_nonneg hp0_nn hp0 q
  | k + 1, q => by rw [cnfdpSeq_succ_p]; exact l2Proj_nonneg _ _ _ _ q
/-- Pointwise positivity $n_h^k \ge 0$ for all $k \ge 0$. -/
theorem cnfdpSeq_n_nonneg (hn0_nn : ∀ q, 0 ≤ n0 q) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    ∀ (k : ℕ) (q : ZMod N × ZMod N), 0 ≤ (cnfdpSeq L N τ p0 n0 k).n q
  | 0, q => cnfdpInit_n_nonneg hn0_nn hn0 q
  | k + 1, q => by rw [cnfdpSeq_succ_n]; exact l2Proj_nonneg _ _ _ _ q
/-- Exact discrete mass conservation $\langle p_h^k, 1 \rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdpSeq_p_mass (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) :
    ∀ k : ℕ, l2Inner L N (cnfdpSeq L N τ p0 n0 k).p (constOne N) = cnfdpInitMass L N p0 n0
  | 0 => cnfdpInit_p_mass hp0
  | k + 1 => by rw [cnfdpSeq_succ_p]; exact l2Proj_mass hL (lt_of_lt_of_le hp0 (le_max_left _ _)) _
/-- Exact discrete mass conservation $\langle n_h^k, 1 \rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdpSeq_n_mass (hL : 0 < L) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    ∀ k : ℕ, l2Inner L N (cnfdpSeq L N τ p0 n0 k).n (constOne N) = cnfdpInitMass L N p0 n0
  | 0 => cnfdpInit_n_mass hn0
  | k + 1 => by rw [cnfdpSeq_succ_n]; exact l2Proj_mass hL (lt_of_lt_of_le hn0 (le_max_right _ _)) _

/-- Predictor mass conservation $\langle \tilde{p}_h^k, 1 \rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdpSeq_pTilde_mass (hL : 0 < L) (hτ : 0 < τ) (hp0 : 0 < l2Inner L N p0 (constOne N)) :
    ∀ k : ℕ, l2Inner L N (cnfdpSeq L N τ p0 n0 k).pTilde (constOne N) = cnfdpInitMass L N p0 n0
  | 0 => cnfdpInit_p_mass hp0
  | 1 => by
      change l2Inner L N (solveShiftedLaplacian L N τ _) (constOne N) = _
      simpa only [l2Inner_solveShiftedLaplacian_constOne L N hτ.le, l2Inner_add_left,
        l2Inner_smul_left, l2Inner_divAvgGrad_constOne, mul_zero, add_zero] using
        cnfdpInit_p_mass hp0
  | k + 2 => by
      change l2Inner L N (solveShiftedLaplacian L N (τ / 2) _) (constOne N) = _
      simpa only [l2Inner_solveShiftedLaplacian_constOne L N (div_nonneg hτ.le zero_le_two),
        l2Inner_add_left, l2Inner_smul_left, l2Inner_laplacianH_constOne,
        l2Inner_divAvgGrad_constOne, mul_zero, add_zero] using cnfdpSeq_p_mass hL hp0 (k + 1)
/-- Predictor mass conservation $\langle \tilde{n}_h^k, 1 \rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdpSeq_nTilde_mass (hL : 0 < L) (hτ : 0 < τ) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    ∀ k : ℕ, l2Inner L N (cnfdpSeq L N τ p0 n0 k).nTilde (constOne N) = cnfdpInitMass L N p0 n0
  | 0 => cnfdpInit_n_mass hn0
  | 1 => by
      change l2Inner L N (solveShiftedLaplacian L N τ _) (constOne N) = _
      simpa only [l2Inner_solveShiftedLaplacian_constOne L N hτ.le, l2Inner_sub_left,
        l2Inner_smul_left, l2Inner_divAvgGrad_constOne, mul_zero, sub_zero] using
        cnfdpInit_n_mass hn0
  | k + 2 => by
      change l2Inner L N (solveShiftedLaplacian L N (τ / 2) _) (constOne N) = _
      simpa only [l2Inner_solveShiftedLaplacian_constOne L N (div_nonneg hτ.le zero_le_two),
        l2Inner_sub_left, l2Inner_add_left, l2Inner_smul_left, l2Inner_laplacianH_constOne,
        l2Inner_divAvgGrad_constOne, mul_zero, add_zero, sub_zero] using
        cnfdpSeq_n_mass hL hn0 (k + 1)

/-- Discrete Poisson equation `\eqref{pphi}`: $-\Delta_h \phi_h^k = p_h^k - n_h^k$ for all $k$. -/
theorem cnfdpSeq_poisson_eq (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N))
    (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    -laplacianH L N (cnfdpSeq L N τ p0 n0 k).phi =
      (cnfdpSeq L N τ p0 n0 k).p - (cnfdpSeq L N τ p0 n0 k).n := by
  rw [cnfdpSeq_phi]; refine solvePoisson_spec hL ?_
  rw [isMeanZero_iff_l2Inner_constOne hL, l2Inner_sub_left,
    cnfdpSeq_p_mass hL hp0 k, cnfdpSeq_n_mass hL hn0 k, sub_self]

/-- Discrete $L^2$ KKT optimality `\eqref{pproj}`–`\eqref{projmass}` for $p_h^{k+1}$. -/
theorem cnfdpSeq_isL2KKT_p (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    IsL2KKT L N (cnfdpInitMass L N p0 n0)
      (cnfdpSeq L N τ p0 n0 (k + 1)).pTilde (cnfdpSeq L N τ p0 n0 (k + 1)).p
      (cnfdpSeq L N τ p0 n0 (k + 1)).lam (cnfdpSeq L N τ p0 n0 (k + 1)).xi := by
  rw [cnfdpSeq_succ_p, cnfdpSeq_succ_lam, cnfdpSeq_succ_xi]
  exact isL2KKT_l2Proj hL (lt_of_lt_of_le hp0 (le_max_left _ _)) _
/-- Discrete $L^2$ KKT optimality `\eqref{pproj}`–`\eqref{projmass}` for $n_h^{k+1}$. -/
theorem cnfdpSeq_isL2KKT_n (hL : 0 < L) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    IsL2KKT L N (cnfdpInitMass L N p0 n0)
      (cnfdpSeq L N τ p0 n0 (k + 1)).nTilde (cnfdpSeq L N τ p0 n0 (k + 1)).n
      (cnfdpSeq L N τ p0 n0 (k + 1)).eta (cnfdpSeq L N τ p0 n0 (k + 1)).gamma := by
  rw [cnfdpSeq_succ_n, cnfdpSeq_succ_eta, cnfdpSeq_succ_gamma]
  exact isL2KKT_l2Proj hL (lt_of_lt_of_le hn0 (le_max_right _ _)) _

/-- Coupled two-species minimization property `\eqref{ps2}` of `(p_h^{k+1}, n_h^{k+1})`. -/
theorem cnfdpSeq_coupled_isMinOn (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    let M₀ := cnfdpInitMass L N p0 n0; let s := cnfdpSeq L N τ p0 n0 (k + 1)
    IsMinOn (fun q : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (l2Norm L N (q.1 - s.pTilde) ^ 2 + l2Norm L N (q.2 - s.nTilde) ^ 2))
      (AdmissibleMass L N M₀ ×ˢ AdmissibleMass L N M₀) (s.p, s.n) := by
  dsimp only; rw [cnfdpSeq_succ_p, cnfdpSeq_succ_n]
  have hM : 0 < cnfdpInitMass L N p0 n0 := lt_of_lt_of_le hp0 (le_max_left _ _)
  exact l2Proj_coupled_isMinOn hL hM hM _ _

end Invariants

/-! ### 4. Direct Specification and Unique Solvability of CNFDP -/

section UniqueSolvability

/-- Direct specification predicate for a CNFDP solution sequence encoding `\eqref{eq:ini}`,
`\eqref{ps1a}`, `\eqref{pseca}`–`\eqref{psecb}`, the discrete $L^2$ projection KKT system
`\eqref{pproj}`–`\eqref{projmass}` (equivalent to `\eqref{ps2}`), and `\eqref{pphi}`. -/
def IsCNFDPSolution (L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p0 n0 : GridFun N)
    (seq : ℕ → CNFDPIterate N) : Prop :=
  let M₀ := cnfdpInitMass L N p0 n0
  (seq 0).p = (M₀ / l2Inner L N p0 (constOne N)) • p0 ∧
  (seq 0).n = (M₀ / l2Inner L N n0 (constOne N)) • n0 ∧
  (seq 0).pTilde = (seq 0).p ∧ (seq 0).nTilde = (seq 0).n ∧
  (seq 0).lam = 0 ∧ (seq 0).eta = 0 ∧ (seq 0).xi = 0 ∧ (seq 0).gamma = 0 ∧
  τ⁻¹ • ((seq 1).pTilde - (seq 0).p) =
    laplacianH L N (seq 1).pTilde + divAvgGrad L N (seq 0).p (seq 0).phi ∧
  τ⁻¹ • ((seq 1).nTilde - (seq 0).n) =
    laplacianH L N (seq 1).nTilde - divAvgGrad L N (seq 0).n (seq 0).phi ∧
  (∀ k : ℕ, τ⁻¹ • ((seq (k + 2)).pTilde - (seq (k + 1)).p) =
    (1 / 2 : ℝ) • laplacianH L N ((seq (k + 2)).pTilde + (seq (k + 1)).p) +
      divAvgGrad L N ((3 / 2 : ℝ) • (seq (k + 1)).p - (1 / 2 : ℝ) • (seq k).p)
        ((3 / 2 : ℝ) • (seq (k + 1)).phi - (1 / 2 : ℝ) • (seq k).phi)) ∧
  (∀ k : ℕ, τ⁻¹ • ((seq (k + 2)).nTilde - (seq (k + 1)).n) =
    (1 / 2 : ℝ) • laplacianH L N ((seq (k + 2)).nTilde + (seq (k + 1)).n) -
      divAvgGrad L N ((3 / 2 : ℝ) • (seq (k + 1)).n - (1 / 2 : ℝ) • (seq k).n)
        ((3 / 2 : ℝ) • (seq (k + 1)).phi - (1 / 2 : ℝ) • (seq k).phi)) ∧
  (∀ k : ℕ, IsL2KKT L N M₀
    (seq (k + 1)).pTilde (seq (k + 1)).p (seq (k + 1)).lam (seq (k + 1)).xi) ∧
  (∀ k : ℕ, IsL2KKT L N M₀
    (seq (k + 1)).nTilde (seq (k + 1)).n (seq (k + 1)).eta (seq (k + 1)).gamma) ∧
  (∀ k : ℕ, IsMeanZero (seq k).phi ∧ -laplacianH L N (seq k).phi = (seq k).p - (seq k).n)

variable {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p0 n0 : GridFun N}

/-- The constructed sequence `cnfdpSeq` satisfies `IsCNFDPSolution`. -/
theorem isCNFDPSolution_cnfdpSeq (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    IsCNFDPSolution L N τ p0 n0 (cnfdpSeq L N τ p0 n0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    cnfdpSeq_step0_p_eq L N p0 n0 hτ, cnfdpSeq_step0_n_eq L N p0 n0 hτ,
    fun k ↦ cnfdpSeq_step_p_eq L N p0 n0 hτ k, fun k ↦ cnfdpSeq_step_n_eq L N p0 n0 hτ k,
    fun k ↦ cnfdpSeq_isL2KKT_p hL hp0 k, fun k ↦ cnfdpSeq_isL2KKT_n hL hn0 k,
    fun k ↦ ⟨cnfdpSeq_phi_isMeanZero L N τ p0 n0 k, cnfdpSeq_poisson_eq hL hp0 hn0 k⟩⟩

/-- Any sequence satisfying `IsCNFDPSolution` coincides identically with `cnfdpSeq`. -/
theorem eq_cnfdpSeq_of_isCNFDPSolution (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N))
    {seq : ℕ → CNFDPIterate N} (hseq : IsCNFDPSolution L N τ p0 n0 seq) :
    seq = cnfdpSeq L N τ p0 n0 := by
  have hM := cnfdpInitMass_pos hp0 hn0
  rcases hseq with ⟨hp0_eq, hn0_eq, hpT0, hnT0, hlam0, heta0, hxi0, hgam0,
    hs0p, hs0n, hsp, hsn, hkktp, hkktn, hpois⟩
  have hproj : ∀ m : ℕ, (seq (m + 1)).pTilde = (cnfdpSeq L N τ p0 n0 (m + 1)).pTilde →
      (seq (m + 1)).nTilde = (cnfdpSeq L N τ p0 n0 (m + 1)).nTilde →
      seq (m + 1) = cnfdpSeq L N τ p0 n0 (m + 1) := fun m hpT hnT ↦ by
    have hkp := hkktp m; rw [hpT] at hkp
    rcases isL2KKT_unique hL hM hkp (cnfdpSeq_isL2KKT_p hL hp0 m) with ⟨hp, hlam, hxi⟩
    have hkn := hkktn m; rw [hnT] at hkn
    rcases isL2KKT_unique hL hM hkn (cnfdpSeq_isL2KKT_n hL hn0 m) with ⟨hn, heta, hgam⟩
    have hphi : (seq (m + 1)).phi = (cnfdpSeq L N τ p0 n0 (m + 1)).phi := by
      rw [solvePoisson_unique hL (hpois (m + 1)).1 (hpois (m + 1)).2, hp, hn, cnfdpSeq_phi]
    exact CNFDPIterate.ext hp hn hpT hnT hphi hlam heta hxi hgam
  have hpair : ∀ k : ℕ,
      seq k = cnfdpSeq L N τ p0 n0 k ∧ seq (k + 1) = cnfdpSeq L N τ p0 n0 (k + 1) := by
    intro k; induction k with
    | zero =>
      have h0 : seq 0 = cnfdpSeq L N τ p0 n0 0 := by
        have hphi0 : (seq 0).phi = (cnfdpSeq L N τ p0 n0 0).phi := by
          have hp_eq : (seq 0).p = (cnfdpSeq L N τ p0 n0 0).p := hp0_eq
          have hn_eq : (seq 0).n = (cnfdpSeq L N τ p0 n0 0).n := hn0_eq
          rw [solvePoisson_unique hL (hpois 0).1 (hpois 0).2, hp_eq, hn_eq, cnfdpSeq_phi]
        exact CNFDPIterate.ext hp0_eq hn0_eq (hpT0.trans hp0_eq) (hnT0.trans hn0_eq)
          hphi0 hlam0 heta0 hxi0 hgam0
      rw [h0] at hs0p hs0n
      exact ⟨h0, hproj 0
        (solveShiftedLaplacian_unique L N hτ.le ((step0_eq_iff hτ.ne' _ _ _).mp hs0p))
        (solveShiftedLaplacian_unique L N hτ.le ((step0_sub_iff hτ.ne' _ _ _).mp hs0n))⟩
    | succ k ih =>
      have hp_eq := hsp k; have hn_eq := hsn k; rw [ih.1, ih.2] at hp_eq hn_eq
      have hhalf : 0 ≤ τ / 2 := div_nonneg hτ.le zero_le_two
      exact ⟨ih.2, hproj (k + 1)
        (solveShiftedLaplacian_unique L N hhalf ((step_eq_iff hτ.ne' _ _ _).mp hp_eq))
        (solveShiftedLaplacian_unique L N hhalf ((step_sub_iff hτ.ne' _ _ _).mp hn_eq))⟩
  exact funext fun k ↦ (hpair k).1

/-- Unique solvability of the CNFDP scheme `\eqref{eq:ini}`, `\eqref{ps1a}`, and
`\eqref{pseca}`–`\eqref{pphi}` (Section 2.2 of arXiv:2403.04291). -/
theorem existsUnique_cnfdp_solution (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    ∃! seq : ℕ → CNFDPIterate N, IsCNFDPSolution L N τ p0 n0 seq :=
  ⟨cnfdpSeq L N τ p0 n0, isCNFDPSolution_cnfdpSeq hL hτ hp0 hn0,
    fun _ hseq ↦ eq_cnfdpSeq_of_isCNFDPSolution hL hτ hp0 hn0 hseq⟩

end UniqueSolvability

/-! ### 5. Lemma 2.4 and Lemma 2.5 -/

section Lemmas24_25

private lemma l2Proj_energy_eq (L : ℝ) (N : ℕ) [NeZero N] (M₀ : ℝ) (v : GridFun N) :
    (l2Norm L N (l2Proj L N M₀ v) ^ 2 + l2Norm L N (l2Proj L N M₀ v - v) ^ 2 -
        l2Norm L N v ^ 2) / 2 =
      l2Inner L N (l2ProjDual L N M₀ v) (l2Proj L N M₀ v) -
        l2ProjMultiplier L N M₀ v * l2Inner L N (l2Proj L N M₀ v) (constOne N) := by
  have hdiff : l2Proj L N M₀ v - v = l2ProjDual L N M₀ v - l2ProjMultiplier L N M₀ v • constOne N :=
    funext fun q ↦ by
      have hq := congrFun (l2Proj_eq_add_dual_sub_mult L N M₀ v) q
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hq ⊢; linarith
  have hinner : l2Inner L N (l2Proj L N M₀ v - v) (l2Proj L N M₀ v) =
      l2Inner L N (l2ProjDual L N M₀ v) (l2Proj L N M₀ v) -
        l2ProjMultiplier L N M₀ v * l2Inner L N (l2Proj L N M₀ v) (constOne N) := by
    rw [hdiff, l2Inner_sub_left, l2Inner_smul_left, l2Inner_comm L N (constOne N)]
  linarith [l2Inner_sub_self_eq L N (l2Proj L N M₀ v) v]

/-- Exact energy-testing identities from the proof of Lemma 2.5. -/
theorem cnfdp_projection_energy_eq (L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    let s := cnfdpSeq L N τ p0 n0 (k + 1)
    (l2Norm L N s.p ^ 2 + l2Norm L N (s.p - s.pTilde) ^ 2 - l2Norm L N s.pTilde ^ 2) / 2 =
        l2Inner L N s.lam s.p - s.xi * l2Inner L N s.p (constOne N) ∧
      (l2Norm L N s.n ^ 2 + l2Norm L N (s.n - s.nTilde) ^ 2 - l2Norm L N s.nTilde ^ 2) / 2 =
        l2Inner L N s.eta s.n - s.gamma * l2Inner L N s.n (constOne N) :=
  ⟨by rw [cnfdpSeq_succ_p, cnfdpSeq_succ_lam, cnfdpSeq_succ_xi]; exact l2Proj_energy_eq ..,
   by rw [cnfdpSeq_succ_n, cnfdpSeq_succ_eta, cnfdpSeq_succ_gamma]; exact l2Proj_energy_eq ..⟩

variable {L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p0 n0 : GridFun N}

/-- Mass-multiplier identities (Lemma 2.4 / `\label{lem:lampoistive}`):
$\xi^{k+1} = \langle \lambda_h^{k+1}, 1 \rangle / L^2$ and
$\gamma^{k+1} = \langle \eta_h^{k+1}, 1 \rangle / L^2$. -/
theorem cnfdp_multipliers_eq (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    let s := cnfdpSeq L N τ p0 n0 (k + 1)
    s.xi = l2Inner L N s.lam (constOne N) / L ^ 2 ∧
      s.gamma = l2Inner L N s.eta (constOne N) / L ^ 2 := by
  dsimp only; have hM := cnfdpInitMass_pos hp0 hn0
  exact ⟨by rw [cnfdpSeq_succ_xi, cnfdpSeq_succ_lam]
            exact l2ProjMultiplier_eq_of_mass hL hM (cnfdpSeq_pTilde_mass hL hτ hp0 (k + 1)),
         by rw [cnfdpSeq_succ_gamma, cnfdpSeq_succ_eta]
            exact l2ProjMultiplier_eq_of_mass hL hM (cnfdpSeq_nTilde_mass hL hτ hn0 (k + 1))⟩

/-- **Lemma 2.4**: $\xi^{k+1} \ge 0$ and $\gamma^{k+1} \ge 0$
for all $k \ge 0$. -/
theorem cnfdp_multipliers_nonneg (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    0 ≤ (cnfdpSeq L N τ p0 n0 (k + 1)).xi ∧ 0 ≤ (cnfdpSeq L N τ p0 n0 (k + 1)).gamma := by
  have hM := cnfdpInitMass_pos hp0 hn0
  exact ⟨cnfdpSeq_succ_xi L N τ p0 n0 k ▸
      l2ProjMultiplier_nonneg_of_mass hL hM (cnfdpSeq_pTilde_mass hL hτ hp0 (k + 1)),
    cnfdpSeq_succ_gamma L N τ p0 n0 k ▸
      l2ProjMultiplier_nonneg_of_mass hL hM (cnfdpSeq_nTilde_mass hL hτ hn0 (k + 1))⟩

/-- **Lemma 2.5**: Discrete $L^2$ projection energy dissipation:
$\|p_h^{k+1}\|^2 + \|p_h^{k+1} - \tilde{p}_h^{k+1}\|^2 \le \|\tilde{p}_h^{k+1}\|^2$ and
$\|n_h^{k+1}\|^2 + \|n_h^{k+1} - \tilde{n}_h^{k+1}\|^2 \le \|\tilde{n}_h^{k+1}\|^2$. -/
theorem cnfdp_projection_energy_bound (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    let s := cnfdpSeq L N τ p0 n0 (k + 1)
    l2Norm L N s.p ^ 2 + l2Norm L N (s.p - s.pTilde) ^ 2 ≤ l2Norm L N s.pTilde ^ 2 ∧
      l2Norm L N s.n ^ 2 + l2Norm L N (s.n - s.nTilde) ^ 2 ≤ l2Norm L N s.nTilde ^ 2 := by
  dsimp only; have hM := cnfdpInitMass_pos hp0 hn0
  exact ⟨cnfdpSeq_succ_p L N τ p0 n0 k ▸
      l2Proj_norm_sq_add_sub_sq_le hL hM (cnfdpSeq_pTilde_mass hL hτ hp0 (k + 1)),
    cnfdpSeq_succ_n L N τ p0 n0 k ▸
      l2Proj_norm_sq_add_sub_sq_le hL hM (cnfdpSeq_nTilde_mass hL hτ hn0 (k + 1))⟩

end Lemmas24_25

end Papers.arxiv_2403_04291
