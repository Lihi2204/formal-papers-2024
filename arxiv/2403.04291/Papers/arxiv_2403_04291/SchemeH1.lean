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

import Mathlib.Tactic.Linarith

/-!
# CNFDP2 Finite-Difference Scheme with Discrete $H^1$ Projection

The Crank–Nicolson Adams–Bashforth scheme with discrete $H^1$ projection (**CNFDP2**, Section 4
of Tong and Cai, arXiv:2403.04291): unique solvability, positivity, mass conservation, Section 4
Lemma 4.1 (multiplier nonnegativity), and Section 4 Lemma 4.2 ($H^1$ projection energy bound).

## Main declarations

* `CNFDP2Iterate`: single time-level iterate $(p_h^k, n_h^k, \tilde{p}_h^k, \tilde{n}_h^k, \phi_h^k,
  \lambda_h^k, \eta_h^k, \xi^k, \gamma^k)$.
* `cnfdp2InitMass`, `cnfdp2Init`, `cnfdp2Step0`, `cnfdp2Step`, `cnfdp2Seq`: `\eqref{eq:ini}`,
  `\eqref{ps1a}`, `\eqref{pseca}`–`\eqref{psecb}`, `\eqref{h1min}`–`\eqref{hpproj}`, `\eqref{pphi}`.
* `cnfdp2Seq_p_nonneg`, `cnfdp2Seq_n_nonneg`, `cnfdp2Seq_p_mass`, `cnfdp2Seq_n_mass`,
  `cnfdp2Seq_pTilde_mass`, `cnfdp2Seq_nTilde_mass`, `cnfdp2Seq_phi_isMeanZero`,
  `cnfdp2Seq_poisson_eq`, `cnfdp2Seq_isH1KKT_p`, `cnfdp2Seq_isH1KKT_n`, `cnfdp2Seq_step0_p_eq`,
  `cnfdp2Seq_step0_n_eq`, `cnfdp2Seq_step_p_eq`, `cnfdp2Seq_step_n_eq`.
* `IsCNFDP2Solution`, `isCNFDP2Solution_cnfdp2Seq`, `eq_cnfdp2Seq_of_isCNFDP2Solution`,
  `existsUnique_cnfdp2_solution`, `cnfdp2Seq_xi_eq`, `cnfdp2Seq_gamma_eq`,
  `cnfdp2_multipliers_nonneg` (Lemma 4.1), `cnfdp2_projection_energy_bound` (Lemma 4.2).

## Source correspondence

* `PNP_mp_arxiv.tex` (arXiv:2403.04291): Section 2.2
  (`\eqref{eq:ini}`, `\eqref{pseca}`–`\eqref{psecb}`, `\eqref{pphi}`, `\eqref{ps1a}`) and
  Section 4 (`\eqref{h1min}`–`\eqref{hpproj}`, Lemmas 4.1–4.2, lines 687–701).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04291

/-! ### 1. CNFDP2 Iterate, Initialization, and Time-Stepping Operators -/

/-- Discrete iterate of the CNFDP2 scheme (Section 4 of Tong–Cai) at a single time level $t_k$,
recording projected densities, intermediate predictor densities, electric potential, and $H^1$
projection Lagrange multipliers. -/
@[ext]
structure CNFDP2Iterate (N : ℕ) where
  /-- Projected cation concentration $p_h^k \in X$. -/
  p : GridFun N
  /-- Projected anion concentration $n_h^k \in X$. -/
  n : GridFun N
  /-- Intermediate predicted cation concentration $\tilde{p}_h^k \in X$. -/
  pTilde : GridFun N
  /-- Intermediate predicted anion concentration $\tilde{n}_h^k \in X$. -/
  nTilde : GridFun N
  /-- Discrete electric potential $\phi_h^k \in X_0$. -/
  phi : GridFun N
  /-- Cation positivity Lagrange multiplier $\lambda_h^k \in X$. -/
  lam : GridFun N
  /-- Anion positivity Lagrange multiplier $\eta_h^k \in X$. -/
  eta : GridFun N
  /-- Cation mass-conservation Lagrange multiplier $\xi^k \in \mathbb{R}$. -/
  xi : ℝ
  /-- Anion mass-conservation Lagrange multiplier $\gamma^k \in \mathbb{R}$. -/
  gamma : ℝ

section SchemeDefs

variable (L : ℝ) (N : ℕ) [NeZero N]

/-- Compatible initial discrete mass $M_0 = \max\{\langle p_0, 1\rangle, \langle n_0, 1\rangle\}$
from `\eqref{eq:ini}`. -/
noncomputable def cnfdp2InitMass (p0 n0 : GridFun N) : ℝ :=
  max (l2Inner L N p0 (constOne N)) (l2Inner L N n0 (constOne N))
theorem cnfdp2InitMass_def (p0 n0 : GridFun N) :
    cnfdp2InitMass L N p0 n0 = max (l2Inner L N p0 (constOne N)) (l2Inner L N n0 (constOne N)) :=
  rfl

/-- Compatible initialization `\eqref{eq:ini}` for CNFDP2: scales $p_0, n_0$ to common mass $M_0$
and solves $-\Delta_h \phi_h^0 = p_h^0 - n_h^0$ in $X_0$. -/
noncomputable def cnfdp2Init (p0 n0 : GridFun N) : CNFDP2Iterate N :=
  let M₀ := cnfdp2InitMass L N p0 n0
  let p₀ := (M₀ / l2Inner L N p0 (constOne N)) • p0
  let n₀ := (M₀ / l2Inner L N n0 (constOne N)) • n0
  { p := p₀, n := n₀, pTilde := p₀, nTilde := n₀, phi := solvePoisson L N (p₀ - n₀),
    lam := 0, eta := 0, xi := 0, gamma := 0 }

/-- First time step ($k = 0 \to 1$) of CNFDP2: first-order predictor `\eqref{ps1a}`, $H^1$
projection `\eqref{h1min}`–`\eqref{hpproj}`, and discrete Poisson solve `\eqref{pphi}`. -/
noncomputable def cnfdp2Step0 (τ M₀ : ℝ) (s0 : CNFDP2Iterate N) : CNFDP2Iterate N :=
  let pTilde := solveShiftedLaplacian L N τ (s0.p + τ • divAvgGrad L N s0.p s0.phi)
  let nTilde := solveShiftedLaplacian L N τ (s0.n - τ • divAvgGrad L N s0.n s0.phi)
  let p := h1Proj L N M₀ pTilde; let n := h1Proj L N M₀ nTilde
  { p := p, n := n, pTilde := pTilde, nTilde := nTilde, phi := solvePoisson L N (p - n),
    lam := h1ProjDual L N M₀ pTilde, eta := h1ProjDual L N M₀ nTilde,
    xi := h1ProjMultiplier L N M₀ pTilde, gamma := h1ProjMultiplier L N M₀ nTilde }

/-- General time step ($k, k + 1 \to k + 2$) of CNFDP2: Crank–Nicolson Adams–Bashforth predictor
`\eqref{pseca}`–`\eqref{psecb}`, $H^1$ projection `\eqref{h1min}`–`\eqref{hpproj}`, and Poisson
solve `\eqref{pphi}`. -/
noncomputable def cnfdp2Step (τ M₀ : ℝ) (sPrev sCurr : CNFDP2Iterate N) : CNFDP2Iterate N :=
  let pStar := (3 / 2 : ℝ) • sCurr.p - (1 / 2 : ℝ) • sPrev.p
  let nStar := (3 / 2 : ℝ) • sCurr.n - (1 / 2 : ℝ) • sPrev.n
  let phiStar := (3 / 2 : ℝ) • sCurr.phi - (1 / 2 : ℝ) • sPrev.phi
  let pTilde := solveShiftedLaplacian L N (τ / 2)
    (sCurr.p + (τ / 2) • laplacianH L N sCurr.p + τ • divAvgGrad L N pStar phiStar)
  let nTilde := solveShiftedLaplacian L N (τ / 2)
    (sCurr.n + (τ / 2) • laplacianH L N sCurr.n - τ • divAvgGrad L N nStar phiStar)
  let p := h1Proj L N M₀ pTilde; let n := h1Proj L N M₀ nTilde
  { p := p, n := n, pTilde := pTilde, nTilde := nTilde, phi := solvePoisson L N (p - n),
    lam := h1ProjDual L N M₀ pTilde, eta := h1ProjDual L N M₀ nTilde,
    xi := h1ProjMultiplier L N M₀ pTilde, gamma := h1ProjMultiplier L N M₀ nTilde }

/-- Full CNFDP2 discrete time-stepping sequence generated by `\eqref{eq:ini}`, `\eqref{ps1a}`,
`\eqref{pseca}`–`\eqref{psecb}`, `\eqref{h1min}`–`\eqref{hpproj}`, and `\eqref{pphi}`. -/
noncomputable def cnfdp2Seq (τ : ℝ) (p0 n0 : GridFun N) : ℕ → CNFDP2Iterate N
  | 0 => cnfdp2Init L N p0 n0
  | 1 => cnfdp2Step0 L N τ (cnfdp2InitMass L N p0 n0) (cnfdp2Init L N p0 n0)
  | k + 2 => cnfdp2Step L N τ (cnfdp2InitMass L N p0 n0)
      (cnfdp2Seq τ p0 n0 k) (cnfdp2Seq τ p0 n0 (k + 1))

theorem cnfdp2Init_p (p0 n0 : GridFun N) :
    (cnfdp2Init L N p0 n0).p = (cnfdp2InitMass L N p0 n0 / l2Inner L N p0 (constOne N)) • p0 := rfl
theorem cnfdp2Init_n (p0 n0 : GridFun N) :
    (cnfdp2Init L N p0 n0).n = (cnfdp2InitMass L N p0 n0 / l2Inner L N n0 (constOne N)) • n0 := rfl
theorem cnfdp2Init_pTilde (p0 n0 : GridFun N) :
    (cnfdp2Init L N p0 n0).pTilde = (cnfdp2Init L N p0 n0).p := rfl
theorem cnfdp2Init_nTilde (p0 n0 : GridFun N) :
    (cnfdp2Init L N p0 n0).nTilde = (cnfdp2Init L N p0 n0).n := rfl
theorem cnfdp2Init_phi (p0 n0 : GridFun N) : (cnfdp2Init L N p0 n0).phi =
    solvePoisson L N ((cnfdp2Init L N p0 n0).p - (cnfdp2Init L N p0 n0).n) := rfl
@[simp] theorem cnfdp2Init_lam (p0 n0 : GridFun N) : (cnfdp2Init L N p0 n0).lam = 0 := rfl
@[simp] theorem cnfdp2Init_eta (p0 n0 : GridFun N) : (cnfdp2Init L N p0 n0).eta = 0 := rfl
@[simp] theorem cnfdp2Init_xi (p0 n0 : GridFun N) : (cnfdp2Init L N p0 n0).xi = 0 := rfl
@[simp] theorem cnfdp2Init_gamma (p0 n0 : GridFun N) : (cnfdp2Init L N p0 n0).gamma = 0 := rfl
theorem cnfdp2Seq_zero (τ : ℝ) (p0 n0 : GridFun N) :
    cnfdp2Seq L N τ p0 n0 0 = cnfdp2Init L N p0 n0 := rfl
theorem cnfdp2Seq_one (τ : ℝ) (p0 n0 : GridFun N) : cnfdp2Seq L N τ p0 n0 1 =
    cnfdp2Step0 L N τ (cnfdp2InitMass L N p0 n0) (cnfdp2Init L N p0 n0) := rfl
theorem cnfdp2Seq_succ_succ (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    cnfdp2Seq L N τ p0 n0 (k + 2) = cnfdp2Step L N τ (cnfdp2InitMass L N p0 n0)
      (cnfdp2Seq L N τ p0 n0 k) (cnfdp2Seq L N τ p0 n0 (k + 1)) := rfl
theorem cnfdp2Seq_succ_p (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) : (cnfdp2Seq L N τ p0 n0 (k + 1)).p =
    h1Proj L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_succ_n (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) : (cnfdp2Seq L N τ p0 n0 (k + 1)).n =
    h1Proj L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_succ_lam (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).lam =
      h1ProjDual L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_succ_eta (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).eta =
      h1ProjDual L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_succ_xi (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).xi =
      h1ProjMultiplier L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_succ_gamma (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).gamma =
      h1ProjMultiplier L N (cnfdp2InitMass L N p0 n0) (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde := by
  cases k <;> rfl
theorem cnfdp2Seq_phi_eq (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) : (cnfdp2Seq L N τ p0 n0 k).phi =
    solvePoisson L N ((cnfdp2Seq L N τ p0 n0 k).p - (cnfdp2Seq L N τ p0 n0 k).n) := by
  match k with | 0 | 1 | _ + 2 => rfl
/-- Every CNFDP2 discrete potential lies in the mean-zero subspace $X_0$. -/
theorem cnfdp2Seq_phi_isMeanZero (τ : ℝ) (p0 n0 : GridFun N) (k : ℕ) :
    IsMeanZero (cnfdp2Seq L N τ p0 n0 k).phi := by
  rw [cnfdp2Seq_phi_eq]; exact solvePoisson_isMeanZero L N _

end SchemeDefs

/-! ### 2. Predictor Equations and Structural Invariants of `cnfdp2Seq` -/

section AlgebraicHelpers

private lemma inv_smul_sub_eq_iff {τ : ℝ} {N : ℕ} (hτ : 0 < τ) (u v w : GridFun N) :
    τ⁻¹ • (u - v) = w ↔ u - v = τ • w := by
  constructor <;> intro h <;> ext q <;> have hq := congrFun h q <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢
  · have hm := congrArg (τ * ·) hq; rwa [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at hm
  · rw [hq, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

variable {L τ : ℝ} {N : ℕ} [NeZero N]

private lemma l2Inner_solveShiftedLaplacian_constOne {c : ℝ} (hc : 0 ≤ c) (f : GridFun N) :
    l2Inner L N (solveShiftedLaplacian L N c f) (constOne N) = l2Inner L N f (constOne N) := by
  have h := congrArg (fun u ↦ l2Inner L N u (constOne N)) (solveShiftedLaplacian_spec L N hc f)
  simpa only [l2Inner_sub_left, l2Inner_smul_left, l2Inner_laplacianH_constOne, mul_zero,
    sub_zero] using h
private lemma step0_diffQuot_add_iff (hτ : 0 < τ) (u v rhs : GridFun N) :
    τ⁻¹ • (u - v) = laplacianH L N u + rhs ↔ u - τ • laplacianH L N u = v + τ • rhs := by
  rw [inv_smul_sub_eq_iff hτ]
  constructor <;> intro h <;> ext q <;> have hq := congrFun h q <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢ <;> linarith
private lemma step0_diffQuot_sub_iff (hτ : 0 < τ) (u v rhs : GridFun N) :
    τ⁻¹ • (u - v) = laplacianH L N u - rhs ↔ u - τ • laplacianH L N u = v - τ • rhs := by
  simpa only [sub_eq_add_neg, smul_neg] using step0_diffQuot_add_iff (L := L) hτ u v (-rhs)
private lemma step_diffQuot_add_iff (hτ : 0 < τ) (u v rhs : GridFun N) :
    τ⁻¹ • (u - v) = (1 / 2 : ℝ) • laplacianH L N (u + v) + rhs ↔
      u - (τ / 2) • laplacianH L N u = v + (τ / 2) • laplacianH L N v + τ • rhs := by
  rw [inv_smul_sub_eq_iff hτ, laplacianH_add]
  constructor <;> intro h <;> ext q <;> have hq := congrFun h q <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢ <;> linarith
private lemma step_diffQuot_sub_iff (hτ : 0 < τ) (u v rhs : GridFun N) :
    τ⁻¹ • (u - v) = (1 / 2 : ℝ) • laplacianH L N (u + v) - rhs ↔
      u - (τ / 2) • laplacianH L N u = v + (τ / 2) • laplacianH L N v - τ • rhs := by
  simpa only [sub_eq_add_neg, smul_neg] using step_diffQuot_add_iff (L := L) hτ u v (-rhs)

end AlgebraicHelpers

section PredictorEqs

variable (L : ℝ) (N : ℕ) [NeZero N]

/-- First-order cation predictor equation `\eqref{ps1a}` at $k = 0 \to 1$. -/
theorem cnfdp2Seq_step0_p_eq {τ : ℝ} (hτ : 0 < τ) (p0 n0 : GridFun N) :
    τ⁻¹ • ((cnfdp2Seq L N τ p0 n0 1).pTilde - (cnfdp2Seq L N τ p0 n0 0).p) =
      laplacianH L N (cnfdp2Seq L N τ p0 n0 1).pTilde +
        divAvgGrad L N (cnfdp2Seq L N τ p0 n0 0).p (cnfdp2Seq L N τ p0 n0 0).phi :=
  (step0_diffQuot_add_iff hτ _ _ _).mpr (solveShiftedLaplacian_spec L N hτ.le _)
/-- First-order anion predictor equation `\eqref{ps1a}` at $k = 0 \to 1$. -/
theorem cnfdp2Seq_step0_n_eq {τ : ℝ} (hτ : 0 < τ) (p0 n0 : GridFun N) :
    τ⁻¹ • ((cnfdp2Seq L N τ p0 n0 1).nTilde - (cnfdp2Seq L N τ p0 n0 0).n) =
      laplacianH L N (cnfdp2Seq L N τ p0 n0 1).nTilde -
        divAvgGrad L N (cnfdp2Seq L N τ p0 n0 0).n (cnfdp2Seq L N τ p0 n0 0).phi :=
  (step0_diffQuot_sub_iff hτ _ _ _).mpr (solveShiftedLaplacian_spec L N hτ.le _)
/-- Crank–Nicolson Adams–Bashforth cation predictor equation `\eqref{pseca}` for $k \ge 0$. -/
theorem cnfdp2Seq_step_p_eq {τ : ℝ} (hτ : 0 < τ) (p0 n0 : GridFun N) (k : ℕ) :
    τ⁻¹ • ((cnfdp2Seq L N τ p0 n0 (k + 2)).pTilde - (cnfdp2Seq L N τ p0 n0 (k + 1)).p) =
      (1 / 2 : ℝ) • laplacianH L N
          ((cnfdp2Seq L N τ p0 n0 (k + 2)).pTilde + (cnfdp2Seq L N τ p0 n0 (k + 1)).p) +
        divAvgGrad L N
          ((3 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 (k + 1)).p -
            (1 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 k).p)
          ((3 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 (k + 1)).phi -
            (1 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 k).phi) :=
  (step_diffQuot_add_iff hτ _ _ _).mpr (solveShiftedLaplacian_spec L N (by linarith : 0 ≤ τ / 2) _)
/-- Crank–Nicolson Adams–Bashforth anion predictor equation `\eqref{psecb}` for $k \ge 0$. -/
theorem cnfdp2Seq_step_n_eq {τ : ℝ} (hτ : 0 < τ) (p0 n0 : GridFun N) (k : ℕ) :
    τ⁻¹ • ((cnfdp2Seq L N τ p0 n0 (k + 2)).nTilde - (cnfdp2Seq L N τ p0 n0 (k + 1)).n) =
      (1 / 2 : ℝ) • laplacianH L N
          ((cnfdp2Seq L N τ p0 n0 (k + 2)).nTilde + (cnfdp2Seq L N τ p0 n0 (k + 1)).n) -
        divAvgGrad L N
          ((3 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 (k + 1)).n -
            (1 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 k).n)
          ((3 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 (k + 1)).phi -
            (1 / 2 : ℝ) • (cnfdp2Seq L N τ p0 n0 k).phi) :=
  (step_diffQuot_sub_iff hτ _ _ _).mpr (solveShiftedLaplacian_spec L N (by linarith : 0 ≤ τ / 2) _)

end PredictorEqs

section StructuralInvariants

variable {L τ : ℝ} {N : ℕ} [NeZero N] {p0 n0 : GridFun N}

/-- Positivity of `cnfdp2InitMass` when $\langle p_0, 1\rangle > 0$. -/
theorem cnfdp2InitMass_pos (hp0 : 0 < l2Inner L N p0 (constOne N)) :
    0 < cnfdp2InitMass L N p0 n0 := lt_max_of_lt_left hp0
/-- Positivity of `cnfdp2InitMass` when $\langle n_0, 1\rangle > 0$. -/
theorem cnfdp2InitMass_pos_of_n0 (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    0 < cnfdp2InitMass L N p0 n0 := lt_max_of_lt_right hn0

/-- Pointwise nonnegativity $p_h^k \ge 0$ of CNFDP2 cation iterates for all $k \ge 0$. -/
theorem cnfdp2Seq_p_nonneg (hL : 0 < L) (hp0_nn : ∀ q, 0 ≤ p0 q)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) (q : ZMod N × ZMod N) :
    0 ≤ (cnfdp2Seq L N τ p0 n0 k).p q := by
  cases k with
  | zero =>
    rw [cnfdp2Seq_zero, cnfdp2Init_p, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg (cnfdp2InitMass_pos hp0).le hp0.le) (hp0_nn q)
  | succ k => rw [cnfdp2Seq_succ_p]; exact h1Proj_nonneg hL (cnfdp2InitMass_pos hp0) _ q
/-- Pointwise nonnegativity $n_h^k \ge 0$ of CNFDP2 anion iterates for all $k \ge 0$. -/
theorem cnfdp2Seq_n_nonneg (hL : 0 < L) (hn0_nn : ∀ q, 0 ≤ n0 q)
    (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) (q : ZMod N × ZMod N) :
    0 ≤ (cnfdp2Seq L N τ p0 n0 k).n q := by
  cases k with
  | zero =>
    rw [cnfdp2Seq_zero, cnfdp2Init_n, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg (cnfdp2InitMass_pos_of_n0 hn0).le hn0.le) (hn0_nn q)
  | succ k => rw [cnfdp2Seq_succ_n]; exact h1Proj_nonneg hL (cnfdp2InitMass_pos_of_n0 hn0) _ q
/-- Discrete mass conservation $\langle p_h^k, 1\rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdp2Seq_p_mass (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    l2Inner L N (cnfdp2Seq L N τ p0 n0 k).p (constOne N) = cnfdp2InitMass L N p0 n0 := by
  cases k with
  | zero => rw [cnfdp2Seq_zero, cnfdp2Init_p, l2Inner_smul_left, div_mul_cancel₀ _ hp0.ne']
  | succ k => rw [cnfdp2Seq_succ_p]; exact h1Proj_mass hL (cnfdp2InitMass_pos hp0) _
/-- Discrete mass conservation $\langle n_h^k, 1\rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdp2Seq_n_mass (hL : 0 < L) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    l2Inner L N (cnfdp2Seq L N τ p0 n0 k).n (constOne N) = cnfdp2InitMass L N p0 n0 := by
  cases k with
  | zero => rw [cnfdp2Seq_zero, cnfdp2Init_n, l2Inner_smul_left, div_mul_cancel₀ _ hn0.ne']
  | succ k => rw [cnfdp2Seq_succ_n]; exact h1Proj_mass hL (cnfdp2InitMass_pos_of_n0 hn0) _
/-- Predictor cation mass conservation $\langle \tilde{p}_h^k, 1\rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdp2Seq_pTilde_mass (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    l2Inner L N (cnfdp2Seq L N τ p0 n0 k).pTilde (constOne N) = cnfdp2InitMass L N p0 n0 := by
  match k with
  | 0 => exact cnfdp2Seq_p_mass (τ := τ) hL hp0 0
  | 1 =>
    rw [cnfdp2Seq_one, cnfdp2Step0, l2Inner_solveShiftedLaplacian_constOne hτ.le]
    simp only [l2Inner_add_left, l2Inner_smul_left, l2Inner_divAvgGrad_constOne, mul_zero, add_zero]
    exact cnfdp2Seq_p_mass (τ := τ) hL hp0 0
  | k + 2 =>
    rw [cnfdp2Seq_succ_succ, cnfdp2Step,
      l2Inner_solveShiftedLaplacian_constOne (by linarith : 0 ≤ τ / 2)]
    simp only [l2Inner_add_left, l2Inner_smul_left, l2Inner_laplacianH_constOne,
      l2Inner_divAvgGrad_constOne, mul_zero, add_zero]
    exact cnfdp2Seq_p_mass hL hp0 (k + 1)
/-- Predictor anion mass conservation $\langle \tilde{n}_h^k, 1\rangle = M_0$ for all $k \ge 0$. -/
theorem cnfdp2Seq_nTilde_mass (hL : 0 < L) (hτ : 0 < τ)
    (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    l2Inner L N (cnfdp2Seq L N τ p0 n0 k).nTilde (constOne N) = cnfdp2InitMass L N p0 n0 := by
  match k with
  | 0 => exact cnfdp2Seq_n_mass (τ := τ) hL hn0 0
  | 1 =>
    rw [cnfdp2Seq_one, cnfdp2Step0, l2Inner_solveShiftedLaplacian_constOne hτ.le]
    simp only [l2Inner_sub_left, l2Inner_smul_left, l2Inner_divAvgGrad_constOne, mul_zero, sub_zero]
    exact cnfdp2Seq_n_mass (τ := τ) hL hn0 0
  | k + 2 =>
    rw [cnfdp2Seq_succ_succ, cnfdp2Step,
      l2Inner_solveShiftedLaplacian_constOne (by linarith : 0 ≤ τ / 2)]
    simp only [l2Inner_sub_left, l2Inner_add_left, l2Inner_smul_left, l2Inner_laplacianH_constOne,
      l2Inner_divAvgGrad_constOne, mul_zero, sub_zero, add_zero]
    exact cnfdp2Seq_n_mass hL hn0 (k + 1)
/-- Discrete Poisson equation `\eqref{pphi}`: $-\Delta_h \phi_h^k = p_h^k - n_h^k$. -/
theorem cnfdp2Seq_poisson_eq (hL : 0 < L)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    -laplacianH L N (cnfdp2Seq L N τ p0 n0 k).phi =
      (cnfdp2Seq L N τ p0 n0 k).p - (cnfdp2Seq L N τ p0 n0 k).n := by
  rw [cnfdp2Seq_phi_eq]
  refine solvePoisson_spec hL ((isMeanZero_iff_l2Inner_constOne hL _).mpr ?_)
  rw [l2Inner_sub_left, cnfdp2Seq_p_mass hL hp0 k, cnfdp2Seq_n_mass hL hn0 k, sub_self]
/-- Cation $H^1$ KKT conditions `\eqref{hproj}`–`\eqref{hpproj}` at every step $k + 1$. -/
theorem cnfdp2Seq_isH1KKT_p (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    IsH1KKT L N (cnfdp2InitMass L N p0 n0)
      (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde (cnfdp2Seq L N τ p0 n0 (k + 1)).p
      (cnfdp2Seq L N τ p0 n0 (k + 1)).lam (cnfdp2Seq L N τ p0 n0 (k + 1)).xi := by
  rw [cnfdp2Seq_succ_p, cnfdp2Seq_succ_lam, cnfdp2Seq_succ_xi]
  exact isH1KKT_h1Proj hL (cnfdp2InitMass_pos hp0) _
/-- Anion $H^1$ KKT conditions `\eqref{hproj}`–`\eqref{hpproj}` at every step $k + 1$. -/
theorem cnfdp2Seq_isH1KKT_n (hL : 0 < L) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    IsH1KKT L N (cnfdp2InitMass L N p0 n0)
      (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde (cnfdp2Seq L N τ p0 n0 (k + 1)).n
      (cnfdp2Seq L N τ p0 n0 (k + 1)).eta (cnfdp2Seq L N τ p0 n0 (k + 1)).gamma := by
  rw [cnfdp2Seq_succ_n, cnfdp2Seq_succ_eta, cnfdp2Seq_succ_gamma]
  exact isH1KKT_h1Proj hL (cnfdp2InitMass_pos_of_n0 hn0) _
/-- Coupled two-species $H^1$ projection optimality `\eqref{h1min}` at every step $k + 1$. -/
theorem cnfdp2Seq_coupled_isMinOn (hL : 0 < L) (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    IsMinOn (fun q : GridFun N × GridFun N ↦
        (1 / 2 : ℝ) * (h1Norm L N (q.1 - (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde) ^ 2 +
          h1Norm L N (q.2 - (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde) ^ 2))
      (AdmissibleMass L N (cnfdp2InitMass L N p0 n0) ×ˢ
        AdmissibleMass L N (cnfdp2InitMass L N p0 n0))
      ((cnfdp2Seq L N τ p0 n0 (k + 1)).p, (cnfdp2Seq L N τ p0 n0 (k + 1)).n) := by
  rw [cnfdp2Seq_succ_p, cnfdp2Seq_succ_n]
  exact h1Proj_coupled_isMinOn hL (cnfdp2InitMass_pos hp0) (cnfdp2InitMass_pos hp0) _ _

end StructuralInvariants

/-! ### 3. Complete CNFDP2 Specification and Unique Solvability -/

/-- Complete specification predicate for a discrete solution sequence of the CNFDP2 scheme
(Section 4 of Tong–Cai, arXiv:2403.04291): compatible initialization `\eqref{eq:ini}`, first-order
predictor `\eqref{ps1a}`, Crank–Nicolson Adams–Bashforth predictor `\eqref{pseca}`–`\eqref{psecb}`,
coupled $H^1$ minimization `\eqref{h1min}`, $H^1$ KKT system `\eqref{hproj}`–`\eqref{hpproj}`, and
mean-zero discrete Poisson equation `\eqref{pphi}`. -/
def IsCNFDP2Solution (L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p0 n0 : GridFun N)
    (seq : ℕ → CNFDP2Iterate N) : Prop :=
  let M₀ := cnfdp2InitMass L N p0 n0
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
  (∀ k : ℕ, IsMinOn (fun q : GridFun N × GridFun N ↦
      (1 / 2 : ℝ) * (h1Norm L N (q.1 - (seq (k + 1)).pTilde) ^ 2 +
        h1Norm L N (q.2 - (seq (k + 1)).nTilde) ^ 2))
    (AdmissibleMass L N M₀ ×ˢ AdmissibleMass L N M₀) ((seq (k + 1)).p, (seq (k + 1)).n)) ∧
  (∀ k : ℕ,
    IsH1KKT L N M₀ (seq (k + 1)).pTilde (seq (k + 1)).p (seq (k + 1)).lam (seq (k + 1)).xi) ∧
  (∀ k : ℕ,
    IsH1KKT L N M₀ (seq (k + 1)).nTilde (seq (k + 1)).n (seq (k + 1)).eta (seq (k + 1)).gamma) ∧
  (∀ k : ℕ, IsMeanZero (seq k).phi ∧ -laplacianH L N (seq k).phi = (seq k).p - (seq k).n)

section UniqueSolvability

variable {L τ : ℝ} {N : ℕ} [NeZero N] {p0 n0 : GridFun N}

/-- The constructed sequence `cnfdp2Seq` satisfies the full CNFDP2 specification. -/
theorem isCNFDP2Solution_cnfdp2Seq (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    IsCNFDP2Solution L N τ p0 n0 (cnfdp2Seq L N τ p0 n0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    cnfdp2Seq_step0_p_eq L N hτ p0 n0, cnfdp2Seq_step0_n_eq L N hτ p0 n0,
    cnfdp2Seq_step_p_eq L N hτ p0 n0, cnfdp2Seq_step_n_eq L N hτ p0 n0,
    cnfdp2Seq_coupled_isMinOn hL hp0, cnfdp2Seq_isH1KKT_p hL hp0, cnfdp2Seq_isH1KKT_n hL hn0,
    fun k ↦ ⟨cnfdp2Seq_phi_isMeanZero L N τ p0 n0 k, cnfdp2Seq_poisson_eq hL hp0 hn0 k⟩⟩

private lemma iterate_eq_of_tildes_kkt_poisson {M₀ : ℝ} (hL : 0 < L) (hM0 : 0 < M₀)
    {s₁ s₂ : CNFDP2Iterate N} (hpT : s₁.pTilde = s₂.pTilde) (hnT : s₁.nTilde = s₂.nTilde)
    (hp1 : IsH1KKT L N M₀ s₁.pTilde s₁.p s₁.lam s₁.xi)
    (hp2 : IsH1KKT L N M₀ s₂.pTilde s₂.p s₂.lam s₂.xi)
    (hn1 : IsH1KKT L N M₀ s₁.nTilde s₁.n s₁.eta s₁.gamma)
    (hn2 : IsH1KKT L N M₀ s₂.nTilde s₂.n s₂.eta s₂.gamma)
    (hφ1_mz : IsMeanZero s₁.phi) (hφ1_eq : -laplacianH L N s₁.phi = s₁.p - s₁.n)
    (hφ2_mz : IsMeanZero s₂.phi) (hφ2_eq : -laplacianH L N s₂.phi = s₂.p - s₂.n) :
    s₁ = s₂ := by
  rw [hpT] at hp1; rw [hnT] at hn1
  rcases isH1KKT_unique hL hM0 hp1 hp2 with ⟨hp, hlam, hxi⟩
  rcases isH1KKT_unique hL hM0 hn1 hn2 with ⟨hn, heta, hgamma⟩
  have hφ : s₁.phi = s₂.phi := by
    rw [solvePoisson_unique hL hφ1_mz hφ1_eq, solvePoisson_unique hL hφ2_mz hφ2_eq, hp, hn]
  exact CNFDP2Iterate.ext hp hn hpT hnT hφ hlam heta hxi hgamma

/-- Any solution of the CNFDP2 equations coincides with `cnfdp2Seq`. -/
theorem eq_cnfdp2Seq_of_isCNFDP2Solution {seq : ℕ → CNFDP2Iterate N}
    (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N))
    (hsol : IsCNFDP2Solution L N τ p0 n0 seq) :
    seq = cnfdp2Seq L N τ p0 n0 := by
  rcases hsol with ⟨hp_init, hn_init, hpT_init, hnT_init, hlam_init, heta_init, hxi_init,
    hgamma_init, hstep0_p, hstep0_n, hstep_p, hstep_n, _, hkkt_p, hkkt_n, hpois⟩
  have hM0 : 0 < cnfdp2InitMass L N p0 n0 := cnfdp2InitMass_pos hp0
  funext k; refine Nat.strong_induction_on k fun m ih ↦ ?_
  match m with
  | 0 =>
    have hφ0 : (seq 0).phi = (cnfdp2Seq L N τ p0 n0 0).phi := by
      rw [solvePoisson_unique hL (hpois 0).1 (hpois 0).2,
        solvePoisson_unique hL (cnfdp2Seq_phi_isMeanZero L N τ p0 n0 0)
          (cnfdp2Seq_poisson_eq hL hp0 hn0 0), hp_init, hn_init]; rfl
    exact CNFDP2Iterate.ext hp_init hn_init (hpT_init.trans hp_init) (hnT_init.trans hn_init)
      hφ0 hlam_init heta_init hxi_init hgamma_init
  | 1 =>
    have h0 : seq 0 = cnfdp2Seq L N τ p0 n0 0 := ih 0 (by omega)
    rw [h0] at hstep0_p hstep0_n
    exact iterate_eq_of_tildes_kkt_poisson hL hM0
      (solveShiftedLaplacian_unique L N hτ.le ((step0_diffQuot_add_iff hτ _ _ _).mp hstep0_p))
      (solveShiftedLaplacian_unique L N hτ.le ((step0_diffQuot_sub_iff hτ _ _ _).mp hstep0_n))
      (hkkt_p 0) (cnfdp2Seq_isH1KKT_p hL hp0 0) (hkkt_n 0) (cnfdp2Seq_isH1KKT_n hL hn0 0)
      (hpois 1).1 (hpois 1).2 (cnfdp2Seq_phi_isMeanZero L N τ p0 n0 1)
      (cnfdp2Seq_poisson_eq hL hp0 hn0 1)
  | j + 2 =>
    have hj : seq j = cnfdp2Seq L N τ p0 n0 j := ih j (by omega)
    have hj1 : seq (j + 1) = cnfdp2Seq L N τ p0 n0 (j + 1) := ih (j + 1) (by omega)
    have hpj := hstep_p j; have hnj := hstep_n j; rw [hj, hj1] at hpj hnj
    exact iterate_eq_of_tildes_kkt_poisson hL hM0
      (solveShiftedLaplacian_unique L N (by linarith : 0 ≤ τ / 2)
        ((step_diffQuot_add_iff hτ _ _ _).mp hpj))
      (solveShiftedLaplacian_unique L N (by linarith : 0 ≤ τ / 2)
        ((step_diffQuot_sub_iff hτ _ _ _).mp hnj))
      (hkkt_p (j + 1)) (cnfdp2Seq_isH1KKT_p hL hp0 (j + 1))
      (hkkt_n (j + 1)) (cnfdp2Seq_isH1KKT_n hL hn0 (j + 1))
      (hpois (j + 2)).1 (hpois (j + 2)).2 (cnfdp2Seq_phi_isMeanZero L N τ p0 n0 (j + 2))
      (cnfdp2Seq_poisson_eq hL hp0 hn0 (j + 2))

/-- Unique solvability of the CNFDP2 scheme for $L > 0$, $\tau > 0$, and initial data with positive
discrete masses $\langle p_0, 1\rangle > 0$ and $\langle n_0, 1\rangle > 0$. -/
theorem existsUnique_cnfdp2_solution (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) :
    ∃! seq : ℕ → CNFDP2Iterate N, IsCNFDP2Solution L N τ p0 n0 seq :=
  ⟨cnfdp2Seq L N τ p0 n0, isCNFDP2Solution_cnfdp2Seq hL hτ hp0 hn0,
    fun _ hsol ↦ eq_cnfdp2Seq_of_isCNFDP2Solution hL hτ hp0 hn0 hsol⟩

end UniqueSolvability

/-! ### 4. Section 4 Lemmas 4.1 and 4.2: Multipliers and $H^1$ Projection Stability -/

section Section4Lemmas

variable {L τ : ℝ} {N : ℕ} [NeZero N] {p0 n0 : GridFun N}

/-- Exact cation mass-multiplier identity $\xi^{k+1} = \langle \lambda_h^{k+1}, 1\rangle / L^2$
(Section 4 Lemma 4.1). -/
theorem cnfdp2Seq_xi_eq (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).xi =
      l2Inner L N (cnfdp2Seq L N τ p0 n0 (k + 1)).lam (constOne N) / L ^ 2 := by
  rw [cnfdp2Seq_succ_xi, cnfdp2Seq_succ_lam]
  exact h1ProjMultiplier_eq_of_mass hL (cnfdp2InitMass_pos hp0)
    (cnfdp2Seq_pTilde_mass hL hτ hp0 (k + 1))
/-- Exact anion mass-multiplier identity $\gamma^{k+1} = \langle \eta_h^{k+1}, 1\rangle / L^2$
(Section 4 Lemma 4.1). -/
theorem cnfdp2Seq_gamma_eq (hL : 0 < L) (hτ : 0 < τ)
    (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    (cnfdp2Seq L N τ p0 n0 (k + 1)).gamma =
      l2Inner L N (cnfdp2Seq L N τ p0 n0 (k + 1)).eta (constOne N) / L ^ 2 := by
  rw [cnfdp2Seq_succ_gamma, cnfdp2Seq_succ_eta]
  exact h1ProjMultiplier_eq_of_mass hL (cnfdp2InitMass_pos_of_n0 hn0)
    (cnfdp2Seq_nTilde_mass hL hτ hn0 (k + 1))
/-- **Section 4 Lemma 4.1**: nonnegativity of the discrete $H^1$ mass Lagrange multipliers
$\xi^{k+1} \ge 0$ and $\gamma^{k+1} \ge 0$ for all $k \ge 0$ in CNFDP2. -/
theorem cnfdp2_multipliers_nonneg (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    0 ≤ (cnfdp2Seq L N τ p0 n0 (k + 1)).xi ∧ 0 ≤ (cnfdp2Seq L N τ p0 n0 (k + 1)).gamma :=
  ⟨by rw [cnfdp2Seq_succ_xi]; exact h1ProjMultiplier_nonneg_of_mass hL (cnfdp2InitMass_pos hp0)
        (cnfdp2Seq_pTilde_mass hL hτ hp0 (k + 1)),
   by rw [cnfdp2Seq_succ_gamma]
      exact h1ProjMultiplier_nonneg_of_mass hL (cnfdp2InitMass_pos_of_n0 hn0)
        (cnfdp2Seq_nTilde_mass hL hτ hn0 (k + 1))⟩
/-- **Section 4 Lemma 4.2**: discrete $H^1$ projection energy dissipation
$\|p_h^{k+1}\|_{H^1}^2 + \|p_h^{k+1} - \tilde{p}_h^{k+1}\|_{H^1}^2 \le
\|\tilde{p}_h^{k+1}\|_{H^1}^2$ and
$\|n_h^{k+1}\|_{H^1}^2 + \|n_h^{k+1} - \tilde{n}_h^{k+1}\|_{H^1}^2 \le
\|\tilde{n}_h^{k+1}\|_{H^1}^2$ for all $k \ge 0$ in CNFDP2. -/
theorem cnfdp2_projection_energy_bound (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N p0 (constOne N)) (hn0 : 0 < l2Inner L N n0 (constOne N)) (k : ℕ) :
    h1Norm L N (cnfdp2Seq L N τ p0 n0 (k + 1)).p ^ 2 +
        h1Norm L N ((cnfdp2Seq L N τ p0 n0 (k + 1)).p -
          (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde) ^ 2 ≤
      h1Norm L N (cnfdp2Seq L N τ p0 n0 (k + 1)).pTilde ^ 2 ∧
    h1Norm L N (cnfdp2Seq L N τ p0 n0 (k + 1)).n ^ 2 +
        h1Norm L N ((cnfdp2Seq L N τ p0 n0 (k + 1)).n -
          (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde) ^ 2 ≤
      h1Norm L N (cnfdp2Seq L N τ p0 n0 (k + 1)).nTilde ^ 2 :=
  ⟨by rw [cnfdp2Seq_succ_p]; exact h1Proj_norm_sq_add_sub_sq_le hL (cnfdp2InitMass_pos hp0)
        (cnfdp2Seq_pTilde_mass hL hτ hp0 (k + 1)),
   by rw [cnfdp2Seq_succ_n]; exact h1Proj_norm_sq_add_sub_sq_le hL (cnfdp2InitMass_pos_of_n0 hn0)
        (cnfdp2Seq_nTilde_mass hL hτ hn0 (k + 1))⟩

end Section4Lemmas

end Papers.arxiv_2403_04291
