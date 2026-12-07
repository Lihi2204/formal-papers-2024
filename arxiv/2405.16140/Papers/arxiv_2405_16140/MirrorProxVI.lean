module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin,
   Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh, "Higher Degree Inexact Model for
   Optimization problems", arXiv:2405.16140, https://arxiv.org/abs/2405.16140. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2405_16140.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Generalized Mirror Prox with Higher-Degree Inexact $(\delta, L, q)$-Models for VIs

Formalizes abstract variational inequalities, $(\delta, L, q)$-models for VIs, adaptive
Generalized Mirror Prox line-search termination, the zero-degree Stonyakin et al. bound, a
counterexample, and repaired $O(1/N + \delta / N^{q/2})$ rates for `arXiv:2405.16140v3`
under standard Lean axioms.

## Main declarations
- `IsAbstractVISol`, `IsAbstractMonotoneOn`, `IsWeakAbstractVISol`, `isAbstractVISol_inner_iff`,
  `isAbstractMonotoneOn_inner_iff`: abstract VIs and Hilbert-space operator bridges.
- `IsVIInexactModelOn`, `IsVIInexactModelOn.generalizedSmooth_reduced`,
  `IsVIInexactModelOn.to_zero_deg`: $(\delta, L, q)$-models for VIs and Young reduction.
- `MirrorProxExitCond`, `MirrorProxStepOn`, `IsMirrorProxTraj`, `exists_isMirrorProxTraj`,
  `mirrorProxStepSum`, `mirrorProxAvg`, `mirrorProxAvg_mem`: adaptive Generalized Mirror Prox.
- `mirrorProx_neg_psiModel_sum_le`, `mirrorProx_zero_deg_dual_le`, `mirrorProx_vi_rate_zero_deg`,
  `mirrorProxOptRho`, `inf_rho_mirrorProx_bound`, `thmm1inexact_pointwise`, `thmm1inexact_sSup`.
- `counterexample_thmm1inexact_literal`, `exists_mirrorProx_planarSkew_witness`: counterexample
  and 2D skew-symmetric `GameTheory.planarSkew` witness.

## Source correspondence
Section 7 (`\label{Sect:VI}`, `\eqref{VI_prob_1}`–`\eqref{VI_max}`, `\label{Def_Model_VI}`,
`\eqref{eq:abstr_monot_delta}`, `\eqref{VIeq20}`, `\label{Alg:UMPModel}`,
`\eqref{eqUMP23}`–`\eqref{eq_Alg3}`, `\label{thmm1inexact}`, `\eqref{rate_VIs}`) of
`main_arxiv.tex` (`arXiv:2405.16140v3`).

## Formalization notes
1. Convexity of $x \mapsto \psi(x, u)$ on $Q$ is required for the ergodic Jensen step (and
   solutions of Eq. (7.1), not Eq. (7.2), solve Eq. (7.3)).
2. Initial step bound $L_0 \le 2\widehat{L}$ ($L_0 \le 2L$ when $\delta = 0$) ensures
   $L_{k+1} \le 2\widehat{L}$ and $S_N \ge N / (2\widehat{L})$ from step $k = 0$.
3. For $q > 0$, Remark 7.2 absorbs the step error $\frac{\delta}{2}(\|w_k - z_k\|^q +
   \|w_k - z_{k+1}\|^q)$ in Definition 7.1(v), whereas non-step $\delta \|w_k - u\|^q$ terms in
   (i) and (iv) do not decay as $N^{-q/2}$ (`counterexample_thmm1inexact_literal`); when (i) and
   (iv) hold with reduced tolerance $\widehat{\delta}(\rho^*)$ (e.g. $\psi_{\mathrm{model}} =
   \psi$),
   Algorithm 4 achieves Theorem 7.3, Eq. (7.10) (`thmm1inexact_pointwise`, `thmm1inexact_sSup`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_16140

open Set Filter Topology BigOperators
open scoped InnerProductSpace

/-! ### 1. Abstract variational inequalities and Hilbert-space operator bridges -/

/-- Strong abstract VI solution on $Q$: $x_* \in Q$ and $\psi(x, x_*) \ge 0$ for all $x \in Q$. -/
def IsAbstractVISol {E : Type*} (Q : Set E) (ψ : E → E → ℝ) (xStar : E) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, 0 ≤ ψ x xStar
theorem isAbstractVISol_def {E : Type*} (Q : Set E) (ψ : E → E → ℝ) (xStar : E) :
    IsAbstractVISol Q ψ xStar = (xStar ∈ Q ∧ ∀ x ∈ Q, 0 ≤ ψ x xStar) := by rfl
@[simp, grind =] theorem isAbstractVISol_iff {E : Type*} {Q : Set E} {ψ : E → E → ℝ} {xStar : E} :
    IsAbstractVISol Q ψ xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, 0 ≤ ψ x xStar := by rfl

/-- Abstract monotonicity on $Q$: $\psi(x, y) + \psi(y, x) \le 0$ for all $x, y \in Q$. -/
def IsAbstractMonotoneOn {E : Type*} (Q : Set E) (ψ : E → E → ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ψ x y + ψ y x ≤ 0
theorem isAbstractMonotoneOn_def {E : Type*} (Q : Set E) (ψ : E → E → ℝ) :
    IsAbstractMonotoneOn Q ψ = (∀ x ∈ Q, ∀ y ∈ Q, ψ x y + ψ y x ≤ 0) := by rfl
@[simp, grind =] theorem isAbstractMonotoneOn_iff {E : Type*} {Q : Set E} {ψ : E → E → ℝ} :
    IsAbstractMonotoneOn Q ψ ↔ ∀ x ∈ Q, ∀ y ∈ Q, ψ x y + ψ y x ≤ 0 := by rfl

/-- Weak abstract VI solution on $Q$: $x_* \in Q$ and $\psi(x_*, x) \le 0$ for all $x \in Q$. -/
def IsWeakAbstractVISol {E : Type*} (Q : Set E) (ψ : E → E → ℝ) (xStar : E) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, ψ xStar x ≤ 0
theorem isWeakAbstractVISol_def {E : Type*} (Q : Set E) (ψ : E → E → ℝ) (xStar : E) :
    IsWeakAbstractVISol Q ψ xStar = (xStar ∈ Q ∧ ∀ x ∈ Q, ψ xStar x ≤ 0) := by rfl
@[simp, grind =] theorem isWeakAbstractVISol_iff {E : Type*} {Q : Set E} {ψ : E → E → ℝ}
    {xStar : E} : IsWeakAbstractVISol Q ψ xStar ↔ xStar ∈ Q ∧ ∀ x ∈ Q, ψ xStar x ≤ 0 := by rfl

/-- Under abstract monotonicity on $Q$, every strong abstract VI solution is a weak solution. -/
theorem IsAbstractVISol.isWeakAbstractVISol {E : Type*} {Q : Set E} {ψ : E → E → ℝ} {xStar : E}
    (hsol : IsAbstractVISol Q ψ xStar) (hmono : IsAbstractMonotoneOn Q ψ) :
    IsWeakAbstractVISol Q ψ xStar :=
  ⟨hsol.1, fun x hx ↦ by linarith [hsol.2 x hx, hmono x hx xStar hsol.1]⟩

/-- Strong abstract VI solutions for $\langle g(y), x - y \rangle$ match standard VI solutions. -/
theorem isAbstractVISol_inner_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {g : E → E} {xStar : E} :
    IsAbstractVISol Q (fun x y ↦ ⟪g y, x - y⟫_ℝ) xStar ↔
      GameTheory.IsVariationalInequalitySol Q g xStar := by
  rw [isAbstractVISol_iff, GameTheory.isVariationalInequalitySol_iff]

/-- Abstract monotonicity of $\langle g(y), x - y \rangle$ matches `IsMonotoneOperatorOn`. -/
theorem isAbstractMonotoneOn_inner_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {g : E → E} :
    IsAbstractMonotoneOn Q (fun x y ↦ ⟪g y, x - y⟫_ℝ) ↔ GameTheory.IsMonotoneOperatorOn Q g := by
  rw [isAbstractMonotoneOn_iff, GameTheory.isMonotoneOperatorOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [show ⟪g y, x - y⟫_ℝ + ⟪g x, y - x⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Higher-degree $(\delta, L, q)$-models for VIs and Young reduction -/

section VIModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Higher-degree $(\delta, L, q)$-model $\psi_{\mathrm{model}}$ for VIs on $Q \subseteq E$. -/
def IsVIInexactModelOn (Q : Set E) (δ L q : ℝ) (ψ ψModel : E → E → ℝ) : Prop :=
  0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ψ x y ≤ ψModel x y + δ * ‖x - y‖ ^ q) ∧
    (∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) ∧ (∀ x ∈ Q, ψModel x x = 0) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q)
theorem isVIInexactModelOn_def (Q : Set E) (δ L q : ℝ) (ψ ψModel : E → E → ℝ) :
    IsVIInexactModelOn Q δ L q ψ ψModel = (0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ψ x y ≤ ψModel x y + δ * ‖x - y‖ ^ q) ∧
      (∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) ∧ (∀ x ∈ Q, ψModel x x = 0) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
        L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q)) := by rfl
@[simp, grind =] theorem isVIInexactModelOn_iff {Q : Set E} {δ L q : ℝ} {ψ ψModel : E → E → ℝ} :
    IsVIInexactModelOn Q δ L q ψ ψModel ↔ 0 ≤ δ ∧ 0 < L ∧ q ∈ Set.Ico (0 : ℝ) 2 ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ψ x y ≤ ψModel x y + δ * ‖x - y‖ ^ q) ∧
      (∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) ∧ (∀ x ∈ Q, ψModel x x = 0) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ψModel x y + ψModel y x ≤ δ * ‖x - y‖ ^ q) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
        L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q) := by rfl

/-- Young reduction of generalized relative smoothness to $(\widehat{L}, \widehat{\delta})$. -/
theorem IsVIInexactModelOn.generalizedSmooth_reduced {Q : Set E} {δ L q ρ : ℝ}
    {ψ ψModel : E → E → ℝ} (h : IsVIInexactModelOn Q δ L q ψ ψModel) (hρ : 0 < ρ)
    {x y z : E} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
    ψModel x y ≤ ψModel x z + ψModel z y +
      reducedLip L q ρ / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + reducedDelta δ q ρ := by
  rcases isVIInexactModelOn_iff.mp h with ⟨hδ, _, hq, _, _, _, _, hsmooth⟩; rw [reducedLip_def]
  linarith [hsmooth x hx y hy z hz, young_rpow_norm_le hδ hρ hq z x,
    young_rpow_norm_le hδ hρ hq z y,
    mul_nonneg (mul_nonneg hq.1 hρ.le) (add_nonneg (sq_nonneg ‖z - x‖) (sq_nonneg ‖z - y‖))]

/-- Reduction of a $(\delta, L, q)$-model to $(\widehat{\delta}, \widehat{L}, 0)$ under reduced
slack in conditions (i) and (iv). -/
theorem IsVIInexactModelOn.to_zero_deg {Q : Set E} {δ L q ρ : ℝ} {ψ ψModel : E → E → ℝ}
    (h : IsVIInexactModelOn Q δ L q ψ ψModel) (hρ : 0 < ρ)
    (hslack : ∀ x ∈ Q, ∀ y ∈ Q,
      ψ x y ≤ ψModel x y + reducedDelta δ q ρ ∧ ψModel x y + ψModel y x ≤ reducedDelta δ q ρ) :
    IsVIInexactModelOn Q (reducedDelta δ q ρ) (reducedLip L q ρ) 0 ψ ψModel := by
  have hi := isVIInexactModelOn_iff.mp h; rw [isVIInexactModelOn_iff]
  refine ⟨reducedDelta_nonneg hi.1 hi.2.2.1 hρ, reducedLip_pos hi.2.1 hi.2.2.1.1 hρ,
    ⟨le_rfl, zero_lt_two⟩, fun x hx y hy ↦ by simpa using (hslack x hx y hy).1, hi.2.2.2.2.1,
    hi.2.2.2.2.2.1, fun x hx y hy ↦ by simpa using (hslack x hx y hy).2, fun x hx y hy z hz ↦ ?_⟩
  have hr := h.generalizedSmooth_reduced hρ hx hy hz; simp only [Real.rpow_zero]; linarith

end VIModel

/-! ### 3. Generalized Mirror Prox: adaptive line search, trajectories, and ergodic average -/

section MirrorProxDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- Backtracking line-search exit inequality for Generalized Mirror Prox at `Lnext`. -/
def MirrorProxExitCond (ψModel : E → E → ℝ) (δ q Lnext : ℝ) (zk wk zk1 : E) : Prop :=
  ψModel zk1 zk ≤ ψModel zk1 wk + ψModel wk zk +
    Lnext / 2 * (‖wk - zk‖ ^ 2 + ‖wk - zk1‖ ^ 2) + δ / 2 * (‖wk - zk‖ ^ q + ‖wk - zk1‖ ^ q)
theorem mirrorProxExitCond_def (ψModel : E → E → ℝ) (δ q Lnext : ℝ) (zk wk zk1 : E) :
    MirrorProxExitCond ψModel δ q Lnext zk wk zk1 = (ψModel zk1 zk ≤
      ψModel zk1 wk + ψModel wk zk + Lnext / 2 * (‖wk - zk‖ ^ 2 + ‖wk - zk1‖ ^ 2) +
      δ / 2 * (‖wk - zk‖ ^ q + ‖wk - zk1‖ ^ q)) := by rfl
@[simp, grind =] theorem mirrorProxExitCond_iff {ψModel : E → E → ℝ} {δ q Lnext : ℝ}
    {zk wk zk1 : E} : MirrorProxExitCond ψModel δ q Lnext zk wk zk1 ↔ ψModel zk1 zk ≤
      ψModel zk1 wk + ψModel wk zk + Lnext / 2 * (‖wk - zk‖ ^ 2 + ‖wk - zk1‖ ^ 2) +
      δ / 2 * (‖wk - zk‖ ^ q + ‖wk - zk1‖ ^ q) := by rfl

private theorem mirrorProxExitCond_of_le {Q : Set E} {ψModel : E → E → ℝ} {δ L q Lcand : ℝ}
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q))
    {zk wC zC : E} (hzk : zk ∈ Q) (hw : wC ∈ Q) (hz : zC ∈ Q) (hL : L ≤ Lcand) :
    MirrorProxExitCond ψModel δ q Lcand zk wC zC := by
  rw [mirrorProxExitCond_iff]
  linarith [hsmooth zC hz zk hzk wC hw, mul_le_mul_of_nonneg_right
    (show L / 2 ≤ Lcand / 2 by linarith) (add_nonneg (sq_nonneg ‖wC - zC‖) (sq_nonneg ‖wC - zk‖))]

/-- Single adaptive backtracking step of Generalized Mirror Prox on $Q$. -/
def MirrorProxStepOn (Q : Set E) (ψModel : E → E → ℝ) (δ q Lk Lnext : ℝ) (ik : ℕ)
    (zk wk zk1 : E) : Prop :=
  Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧
    wk ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x zk) Lnext zk) Q wk ∧
    zk1 ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x wk) Lnext zk) Q zk1 ∧
    MirrorProxExitCond ψModel δ q Lnext zk wk zk1 ∧ ∀ j < ik, ∃ wC ∈ Q, ∃ zC ∈ Q,
      IsMinOn (proxModelObj (fun x ↦ ψModel x zk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q wC ∧
      IsMinOn (proxModelObj (fun x ↦ ψModel x wC) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q zC ∧
      ¬ MirrorProxExitCond ψModel δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk wC zC
theorem mirrorProxStepOn_def (Q : Set E) (ψModel : E → E → ℝ) (δ q Lk Lnext : ℝ) (ik : ℕ)
    (zk wk zk1 : E) : MirrorProxStepOn Q ψModel δ q Lk Lnext ik zk wk zk1 =
      (Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧
        wk ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x zk) Lnext zk) Q wk ∧
        zk1 ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x wk) Lnext zk) Q zk1 ∧
        MirrorProxExitCond ψModel δ q Lnext zk wk zk1 ∧ ∀ j < ik, ∃ wC ∈ Q, ∃ zC ∈ Q,
          IsMinOn (proxModelObj (fun x ↦ ψModel x zk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q wC ∧
          IsMinOn (proxModelObj (fun x ↦ ψModel x wC) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q zC ∧
          ¬ MirrorProxExitCond ψModel δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk wC zC) := by rfl
@[simp, grind =] theorem mirrorProxStepOn_iff {Q : Set E} {ψModel : E → E → ℝ} {δ q Lk Lnext : ℝ}
    {ik : ℕ} {zk wk zk1 : E} : MirrorProxStepOn Q ψModel δ q Lk Lnext ik zk wk zk1 ↔
      Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧
        wk ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x zk) Lnext zk) Q wk ∧
        zk1 ∈ Q ∧ IsMinOn (proxModelObj (fun x ↦ ψModel x wk) Lnext zk) Q zk1 ∧
        MirrorProxExitCond ψModel δ q Lnext zk wk zk1 ∧ ∀ j < ik, ∃ wC ∈ Q, ∃ zC ∈ Q,
          IsMinOn (proxModelObj (fun x ↦ ψModel x zk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q wC ∧
          IsMinOn (proxModelObj (fun x ↦ ψModel x wC) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk) Q zC ∧
          ¬ MirrorProxExitCond ψModel δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) zk wC zC := by rfl

/-- Full trajectory predicate for Generalized Mirror Prox on $Q$. -/
def IsMirrorProxTraj (Q : Set E) (ψModel : E → E → ℝ) (δ q L0 : ℝ) (z w : ℕ → E)
    (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) : Prop :=
  0 < L0 ∧ z 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ,
    MirrorProxStepOn Q ψModel δ q (Lseq k) (Lseq (k + 1)) (iseq k) (z k) (w k) (z (k + 1))
theorem isMirrorProxTraj_def (Q : Set E) (ψModel : E → E → ℝ) (δ q L0 : ℝ) (z w : ℕ → E)
    (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq =
      (0 < L0 ∧ z 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ, MirrorProxStepOn Q ψModel δ q (Lseq k)
        (Lseq (k + 1)) (iseq k) (z k) (w k) (z (k + 1))) := by rfl
@[simp, grind =] theorem isMirrorProxTraj_iff {Q : Set E} {ψModel : E → E → ℝ} {δ q L0 : ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} :
    IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq ↔ 0 < L0 ∧ z 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ,
      MirrorProxStepOn Q ψModel δ q (Lseq k) (Lseq (k + 1)) (iseq k) (z k) (w k) (z (k + 1)) := by
  rfl

private theorem mirrorProx_mem_and_pos {Q : Set E} {ψModel : E → E → ℝ} {δ q L0 : ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) (k : ℕ) :
    z k ∈ Q ∧ w k ∈ Q ∧ 0 < Lseq k := by
  rcases isMirrorProxTraj_iff.mp htraj with ⟨hL0, hz0, h0, hs⟩
  refine ⟨Nat.casesOn k hz0 fun m ↦ (mirrorProxStepOn_iff.mp (hs m)).2.2.2.1,
    (mirrorProxStepOn_iff.mp (hs k)).2.1, ?_⟩
  induction k with
  | zero => rwa [h0]
  | succ m ih =>
    rw [(mirrorProxStepOn_iff.mp (hs m)).1]; exact mul_pos (zpow_pos (by norm_num) _) ih

private theorem lseq_le_two_mul {Q : Set E} {ψModel : E → E → ℝ} {δ L q L0 : ℝ} {z w : ℕ → E}
    {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} (hL_pos : 0 < L)
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q))
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) (hL0 : L0 ≤ 2 * L) (k : ℕ) :
    Lseq k ≤ 2 * L := by
  rcases isMirrorProxTraj_iff.mp htraj with ⟨_, _, h0, hs⟩
  induction k with
  | zero => rwa [h0]
  | succ m ih =>
    have hsm := mirrorProxStepOn_iff.mp (hs m); rw [hsm.1]
    rcases eq_or_ne (iseq m) 0 with hi0 | hipos
    · rw [hi0]; norm_num; linarith
    · obtain ⟨j, _⟩ := Nat.exists_eq_succ_of_ne_zero hipos
      obtain ⟨wC, hw_m, zC, hz_m, _, _, hnot⟩ := hsm.2.2.2.2.2.2 j (by omega)
      have hMj_lt : (2 : ℝ) ^ ((j : ℤ) - 1) * Lseq m < L := by
        by_contra hge; exact hnot (mirrorProxExitCond_of_le hsmooth
          (mirrorProx_mem_and_pos htraj m).1 hw_m hz_m (le_of_not_gt hge))
      rw [show ((iseq m : ℤ) - 1) = 1 + ((j : ℤ) - 1) by omega, zpow_add₀ (by norm_num),
        zpow_one, mul_assoc]; linarith

end MirrorProxDefs

/-- Cumulative inverse step-size sum $S_N = \sum_{k=0}^{N-1} L_{k+1}^{-1}$ in Mirror Prox. -/
def mirrorProxStepSum (N : ℕ) (Lseq : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹
theorem mirrorProxStepSum_def (N : ℕ) (Lseq : ℕ → ℝ) :
    mirrorProxStepSum N Lseq = ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ := by rfl
@[simp, grind =] theorem mirrorProxStepSum_apply (N : ℕ) (Lseq : ℕ → ℝ) :
    mirrorProxStepSum N Lseq = ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ := by rfl

/-- Step-weighted ergodic output $\widehat{w}_N = S_N^{-1} \sum_{k=0}^{N-1} L_{k+1}^{-1} w_k$. -/
def mirrorProxAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (w : ℕ → E)
    (Lseq : ℕ → ℝ) : E :=
  (mirrorProxStepSum N Lseq)⁻¹ • ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • w k
theorem mirrorProxAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ) (w : ℕ → E)
    (Lseq : ℕ → ℝ) : mirrorProxAvg N w Lseq =
      (mirrorProxStepSum N Lseq)⁻¹ • ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • w k := by rfl
@[simp, grind =] theorem mirrorProxAvg_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (w : ℕ → E) (Lseq : ℕ → ℝ) : mirrorProxAvg N w Lseq =
      (mirrorProxStepSum N Lseq)⁻¹ • ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • w k := by rfl

/-- Feasibility of `mirrorProxAvg N w Lseq ∈ Q` on convex $Q$ for $N \ge 1$. -/
theorem mirrorProxAvg_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E} (hQ : Convex ℝ Q)
    {N : ℕ} (hN : 1 ≤ N) {w : ℕ → E} {Lseq : ℕ → ℝ} (hL : ∀ k, 0 < Lseq (k + 1))
    (hw : ∀ k, w k ∈ Q) : mirrorProxAvg N w Lseq ∈ Q := by
  rw [mirrorProxAvg_def, mirrorProxStepSum_def, Finset.smul_sum]
  set S : ℝ := ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹
  have hS : 0 < S := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hL k))
    (Finset.nonempty_range_iff.mpr (by omega))
  simpa only [smul_smul] using hQ.sum_mem
    (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hS.le) (inv_nonneg.mpr (hL k).le))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']) (fun k _ ↦ hw k)

private theorem stepSum_ge {E : Type*} [NormedAddCommGroup E] {Q : Set E} {ψModel : E → E → ℝ}
    {δ L q L0 : ℝ} {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} (hL_pos : 0 < L)
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q))
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) (hL0 : L0 ≤ 2 * L) (N : ℕ) :
    (N : ℝ) / (2 * L) ≤ mirrorProxStepSum N Lseq := by
  rw [mirrorProxStepSum_def]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv] using
    Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ inv_anti₀
      (mirrorProx_mem_and_pos htraj (k + 1)).2.2
      (lseq_le_two_mul hL_pos hsmooth htraj hL0 (k + 1))

/-- Finite termination of the outer stopping criterion $S_N \ge \frac{D}{2\varepsilon}$ for
$\varepsilon > 0$. -/
theorem IsMirrorProxTraj.exists_stopping_step {E : Type*} [NormedAddCommGroup E] {Q : Set E}
    {ψModel : E → E → ℝ} {δ L q L0 D ε : ℝ} {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (hQ_ne : Q.Nonempty) (hL_pos : 0 < L)
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q))
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) (hL0 : L0 ≤ 2 * L)
    (hD : ∀ x ∈ Q, ‖x - z 0‖ ^ 2 ≤ D) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ D / (2 * ε) ≤ mirrorProxStepSum N Lseq ∧
      sSup ((fun x ↦ ‖x - z 0‖ ^ 2) '' Q) / (2 * ε) ≤ mirrorProxStepSum N Lseq := by
  let N : ℕ := max 1 (Nat.ceil (D * L / ε))
  have hDL : D * L / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_max_right 1 (Nat.ceil (D * L / ε)))
  have hstep : D / (2 * ε) ≤ mirrorProxStepSum N Lseq :=
    calc D / (2 * ε) = (D * L / ε) / (2 * L) := by field_simp [hL_pos.ne', hε.ne']
      _ ≤ (N : ℝ) / (2 * L) := div_le_div_of_nonneg_right hDL (by positivity)
      _ ≤ mirrorProxStepSum N Lseq := stepSum_ge hL_pos hsmooth htraj hL0 N
  exact ⟨N, le_max_left _ _, hstep, (div_le_div_of_nonneg_right
    (csSup_le (hQ_ne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hD x hx) (by positivity)).trans hstep⟩

section MirrorProxCore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of a Generalized Mirror-Prox trajectory on nonempty compact convex $Q$. -/
theorem exists_isMirrorProxTraj {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {ψModel : E → E → ℝ} (hψ_reg : ∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y) ∧
      ContinuousOn (fun x ↦ ψModel x y) Q) {δ L q L0 : ℝ} (hL_pos : 0 < L)
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, ψModel x y ≤ ψModel x z + ψModel z y +
      L / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δ / 2 * (‖z - x‖ ^ q + ‖z - y‖ ^ q))
    {z0 : E} (hz0 : z0 ∈ Q) (hL0 : 0 < L0) :
    ∃ (z w : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ), z 0 = z0 ∧
      IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq ∧ (L0 ≤ 2 * L → ∀ k, Lseq k ≤ 2 * L) := by
  classical
  have hex : ∀ p : {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2}, ∃ ik : ℕ, ∃ wk zk1 : E,
      MirrorProxStepOn Q ψModel δ q p.1.2 ((2 : ℝ) ^ ((ik : ℤ) - 1) * p.1.2) ik p.1.1 wk zk1 := by
    rintro ⟨⟨zk, Lk⟩, hzk, hLk⟩
    let M (i : ℕ) : ℝ := (2 : ℝ) ^ ((i : ℤ) - 1) * Lk
    have hM (i : ℕ) : 0 < M i := mul_pos (zpow_pos (by norm_num) _) hLk
    have hw (i : ℕ) := (existsUnique_proxModel_min hQ_ne hQ_comp (hψ_reg zk hzk).1
      (hψ_reg zk hzk).2 (hM i) zk).exists
    let wC (i : ℕ) : E := (hw i).choose
    have hz (i : ℕ) := (existsUnique_proxModel_min hQ_ne hQ_comp
      (hψ_reg (wC i) (hw i).choose_spec.1).1 (hψ_reg (wC i) (hw i).choose_spec.1).2 (hM i)
      zk).exists
    let zC (i : ℕ) : E := (hz i).choose
    let m := Nat.ceil (L / Lk) + 1
    have hm : L ≤ M m := by
      dsimp only [M]; rw [show ((m : ℤ) - 1) = (Nat.ceil (L / Lk) : ℤ) by omega, zpow_natCast]
      exact (div_le_iff₀ hLk).mp ((Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.ceil (L / Lk)).lt_two_pow_self.le))
    have hexP : ∃ i, MirrorProxExitCond ψModel δ q (M i) zk (wC i) (zC i) :=
      ⟨m, mirrorProxExitCond_of_le hsmooth hzk (hw m).choose_spec.1 (hz m).choose_spec.1 hm⟩
    let ik := Nat.find hexP
    exact ⟨ik, wC ik, zC ik, mirrorProxStepOn_iff.mpr ⟨rfl, (hw ik).choose_spec.1,
      (hw ik).choose_spec.2, (hz ik).choose_spec.1, (hz ik).choose_spec.2, Nat.find_spec hexP,
      fun j hj ↦ ⟨wC j, (hw j).choose_spec.1, zC j, (hz j).choose_spec.1, (hw j).choose_spec.2,
        (hz j).choose_spec.2, Nat.find_min hexP hj⟩⟩⟩
  let st : ℕ → {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2} := Nat.rec ⟨(z0, L0), hz0, hL0⟩ fun _ p ↦
    ⟨((hex p).choose_spec.choose_spec.choose, (2 : ℝ) ^ (((hex p).choose : ℤ) - 1) * p.1.2),
      (mirrorProxStepOn_iff.mp (hex p).choose_spec.choose_spec.choose_spec).2.2.2.1,
      mul_pos (zpow_pos (by norm_num) _) p.2.2⟩
  have htraj : IsMirrorProxTraj Q ψModel δ q L0 (fun k ↦ (st k).1.1)
      (fun k ↦ (hex (st k)).choose_spec.choose) (fun k ↦ (st k).1.2)
      (fun k ↦ (hex (st k)).choose) := isMirrorProxTraj_iff.mpr
    ⟨hL0, hz0, rfl, fun k ↦ (hex (st k)).choose_spec.choose_spec.choose_spec⟩
  exact ⟨_, _, _, _, rfl, htraj, fun hle k ↦ lseq_le_two_mul hL_pos hsmooth htraj hle k⟩

/-! ### 4. Core Mirror-Prox step inequality and zero-degree Stonyakin et al. bound -/

/-- Core one-step Mirror-Prox telescoping inequality on $Q$. -/
theorem mirrorProx_neg_psiModel_sum_le {Q : Set E} {ψModel : E → E → ℝ} {δ q L0 : ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (hconv : ∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y))
    (htraj : IsMirrorProxTraj Q ψModel δ q L0 z w Lseq iseq) (k : ℕ) {u : E} (hu : u ∈ Q) :
    -ψModel u (w k) ≤ Lseq (k + 1) / 2 * (‖u - z k‖ ^ 2 - ‖u - z (k + 1)‖ ^ 2) +
      δ / 2 * (‖w k - z k‖ ^ q + ‖w k - z (k + 1)‖ ^ q) := by
  have hs := mirrorProxStepOn_iff.mp ((isMirrorProxTraj_iff.mp htraj).2.2.2 k)
  have hM := (mirrorProx_mem_and_pos htraj (k + 1)).2.2
  have hw_3pt := proxModel_three_point_le (hconv (z k) (mirrorProx_mem_and_pos htraj k).1) hM.le
    hs.2.1 hs.2.2.1 hs.2.2.2.1
  rw [norm_sub_rev (z (k + 1)) (w k)] at hw_3pt
  linarith [proxModel_three_point_le (hconv (w k) hs.2.1) hM.le hs.2.2.2.1 hs.2.2.2.2.1 hu,
    mirrorProxExitCond_iff.mp hs.2.2.2.2.2.1]

/-- Core ergodic dual bound at degree $q = 0$: the step-weighted average of
$-\psi_{\mathrm{model}}(u, w_k)$ is at most $\frac{\widehat{L} D}{N} + \widehat{\delta}$. -/
theorem mirrorProx_zero_deg_dual_le {Q : Set E} {ψModel : E → E → ℝ} {δHat LHat L0 D : ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hconv : ∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψModel x y)) (hLHat : 0 < LHat)
    (hsmooth : ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q,
      ψModel x y ≤ ψModel x z + ψModel z y + LHat / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) + δHat)
    (htraj : IsMirrorProxTraj Q ψModel δHat 0 L0 z w Lseq iseq) (hL0 : L0 ≤ 2 * LHat)
    (hD : ∀ u ∈ Q, ‖u - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N) {u : E} (hu : u ∈ Q) :
    ∑ k ∈ Finset.range N,
        ((mirrorProxStepSum N Lseq)⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel u (w k)) ≤
      LHat * D / (N : ℝ) + δHat := by
  set S : ℝ := mirrorProxStepSum N Lseq
  have hS_ge : (N : ℝ) / (2 * LHat) ≤ S := stepSum_ge hLHat
    (fun x hx y hy z hz ↦ by simp only [Real.rpow_zero]; linarith [hsmooth x hx y hy z hz])
    htraj hL0 N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  have hD_nn : 0 ≤ D := (sq_nonneg _).trans (hD (z 0) (isMirrorProxTraj_iff.mp htraj).2.1)
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ by
    have hM := (mirrorProx_mem_and_pos htraj (k + 1)).2.2
    have h1 := mirrorProx_neg_psiModel_sum_le hconv htraj k hu; simp only [Real.rpow_zero] at h1
    exact show (Lseq (k + 1))⁻¹ * (-ψModel u (w k)) ≤
        (1 / 2 * ‖u - z k‖ ^ 2 - 1 / 2 * ‖u - z (k + 1)‖ ^ 2) + (Lseq (k + 1))⁻¹ * δHat by
      linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le),
        show (Lseq (k + 1))⁻¹ * (Lseq (k + 1) / 2 * (‖u - z k‖ ^ 2 - ‖u - z (k + 1)‖ ^ 2) +
          δHat / 2 * (1 + 1)) = (1 / 2 * ‖u - z k‖ ^ 2 - 1 / 2 * ‖u - z (k + 1)‖ ^ 2) +
            (Lseq (k + 1))⁻¹ * δHat by field_simp [hM.ne']; ring]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ 1 / 2 * ‖u - z k‖ ^ 2),
    ← Finset.sum_mul, ← mirrorProxStepSum_def] at hsum
  have hle : ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ * (-ψModel u (w k)) ≤ D / 2 + S * δHat := by
    linarith [hD u hu, show (0 : ℝ) ≤ 1 / 2 * ‖u - z N‖ ^ 2 by positivity]
  rw [show ∑ k ∈ Finset.range N, (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel u (w k)) =
      S⁻¹ * ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ * (-ψModel u (w k)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  linarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hS_pos.le),
    show S⁻¹ * (D / 2 + S * δHat) = (D / 2) / S + δHat by field_simp [hS_pos.ne'],
    div_le_div_of_nonneg_left (div_nonneg hD_nn zero_le_two) (by positivity) hS_ge,
    show (D / 2) / ((N : ℝ) / (2 * LHat)) = LHat * D / (N : ℝ) by
      field_simp [hN_pos.ne', hLHat.ne']]

/-- Stonyakin et al. zero-degree ($q = 0$) Mirror-Prox weak-VI rate:
$\psi(\widehat{w}_N, u) \le \frac{\widehat{L} D}{N} + 3\widehat{\delta}$ for all $u \in Q$. -/
theorem mirrorProx_vi_rate_zero_deg {Q : Set E} {ψ ψModel : E → E → ℝ} {δHat LHat L0 D : ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hmod : IsVIInexactModelOn Q δHat LHat 0 ψ ψModel)
    (hψ_conv : ∀ u ∈ Q, ConvexOn ℝ Q (fun x ↦ ψ x u))
    (htraj : IsMirrorProxTraj Q ψModel δHat 0 L0 z w Lseq iseq) (hL0 : L0 ≤ 2 * LHat)
    (hD : ∀ u ∈ Q, ‖u - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N) {u : E} (hu : u ∈ Q) :
    ψ (mirrorProxAvg N w Lseq) u ≤ LHat * D / (N : ℝ) + 3 * δHat := by
  rcases isVIInexactModelOn_iff.mp hmod with ⟨_, hLHat, _, hupper, hconv, _, hmono, hsmooth0⟩
  have hdual := mirrorProx_zero_deg_dual_le hconv hLHat
    (fun x hx y hy z hz ↦ by
      have h5 := hsmooth0 x hx y hy z hz; simp only [Real.rpow_zero] at h5; linarith)
    htraj hL0 hD hN hu
  set S : ℝ := mirrorProxStepSum N Lseq
  have hS : 0 < S := Finset.sum_pos
    (fun k _ ↦ inv_pos.mpr (mirrorProx_mem_and_pos htraj (k + 1)).2.2)
    (Finset.nonempty_range_iff.mpr (by omega))
  have hw_nn : ∀ k ∈ Finset.range N, 0 ≤ S⁻¹ * (Lseq (k + 1))⁻¹ := fun k _ ↦ mul_nonneg
    (inv_nonneg.mpr hS.le) (inv_nonneg.mpr (mirrorProx_mem_and_pos htraj (k + 1)).2.2.le)
  have hw_sum : ∑ k ∈ Finset.range N, S⁻¹ * (Lseq (k + 1))⁻¹ = 1 := by
    rw [← Finset.mul_sum, ← mirrorProxStepSum_def, inv_mul_cancel₀ hS.ne']
  have hjensen : ψ (mirrorProxAvg N w Lseq) u ≤
      ∑ k ∈ Finset.range N, (S⁻¹ * (Lseq (k + 1))⁻¹) * ψ (w k) u := by
    rw [mirrorProxAvg_def, Finset.smul_sum]; simpa only [smul_smul, smul_eq_mul] using
      (hψ_conv u hu).map_sum_le hw_nn hw_sum fun k _ ↦ (mirrorProx_mem_and_pos htraj k).2.1
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun k hk ↦ by
    have hwk := (mirrorProx_mem_and_pos htraj k).2.1
    have h1 := hupper (w k) hwk u hu; have h4 := hmono (w k) hwk u hu
    simp only [Real.rpow_zero, mul_one] at h1 h4
    have hbd : ψ (w k) u ≤ -ψModel u (w k) + 2 * δHat := by linarith
    exact show (S⁻¹ * (Lseq (k + 1))⁻¹) * ψ (w k) u ≤
        (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel u (w k)) + (S⁻¹ * (Lseq (k + 1))⁻¹) * (2 * δHat) by
      linarith [mul_le_mul_of_nonneg_left hbd (hw_nn k hk),
        show (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel u (w k) + 2 * δHat) =
          (S⁻¹ * (Lseq (k + 1))⁻¹) * (-ψModel u (w k)) +
            (S⁻¹ * (Lseq (k + 1))⁻¹) * (2 * δHat) by ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hsum; linarith

/-! ### 5. Optimal $\rho^*$ trade-off and repaired higher-degree Mirror-Prox VI rates -/

/-- Optimal Young-reduction parameter $\rho^* = \left(\frac{3}{2D}\right)^{(2 - q)/2}
\frac{\delta}{N^{(q - 2)/2}}$ for Generalized Mirror Prox. -/
def mirrorProxOptRho (D q δ : ℝ) (N : ℕ) : ℝ :=
  (3 / (2 * D)) ^ ((2 - q) / 2) * δ / (N : ℝ) ^ ((q - 2) / 2)
theorem mirrorProxOptRho_def (D q δ : ℝ) (N : ℕ) : mirrorProxOptRho D q δ N =
    (3 / (2 * D)) ^ ((2 - q) / 2) * δ / (N : ℝ) ^ ((q - 2) / 2) := by rfl
@[simp, grind =] theorem mirrorProxOptRho_apply (D q δ : ℝ) (N : ℕ) : mirrorProxOptRho D q δ N =
    (3 / (2 * D)) ^ ((2 - q) / 2) * δ / (N : ℝ) ^ ((q - 2) / 2) := by rfl

/-- Strict positivity of `mirrorProxOptRho D q δ N` when $D > 0$, $\delta > 0$, and $N \ge 1$. -/
theorem mirrorProxOptRho_pos {D : ℝ} (q : ℝ) {δ : ℝ} {N : ℕ} (hD : 0 < D) (hδ : 0 < δ)
    (hN : 1 ≤ N) : 0 < mirrorProxOptRho D q δ N := by
  rw [mirrorProxOptRho_def]; have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); positivity

/-- Nonnegativity of `reducedDelta δ q (mirrorProxOptRho D q δ N)` for $\delta \ge 0$,
$q \in [0, 2)$, $D > 0$, and $N \ge 1$. -/
theorem reducedDelta_optRho_nonneg {D q δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2)
    (hD : 0 < D) (hN : 1 ≤ N) : 0 ≤ reducedDelta δ q (mirrorProxOptRho D q δ N) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp [Real.zero_rpow (show (2 : ℝ) / (2 - q) ≠ 0 by have := sub_pos.mpr hq.2; positivity)]
  · exact reducedDelta_nonneg hδ hq (mirrorProxOptRho_pos q hD hδ_pos hN)

/-- Exact algebraic evaluation of $\frac{\widehat{L}(\rho^*) D}{N} + 3\widehat{\delta}(\rho^*)$
at $\rho^* = \mathrm{mirrorProxOptRho}(D, q, \delta, N)$. -/
theorem mirrorProx_optRho_eval_eq {L D q δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2)
    (hD : 0 < D) (hN : 1 ≤ N) :
    reducedLip L q (mirrorProxOptRho D q δ N) * D / (N : ℝ) +
        3 * reducedDelta δ q (mirrorProxOptRho D q δ N) =
      L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ := by
  have h2q : 0 < 2 - q := sub_pos.mpr hq.2
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [mirrorProxOptRho_apply, mul_zero, zero_div, reducedLip_apply, add_zero,
      reducedDelta_apply, Real.zero_rpow (show (2 : ℝ) / (2 - q) ≠ 0 by positivity)]
  · set A : ℝ := Real.sqrt (2 * D / 3); set B : ℝ := (N : ℝ)
    set ρ : ℝ := mirrorProxOptRho D q δ N
    have hA : 0 < A := by positivity
    have hB : 0 < B := Nat.cast_pos.mpr (by omega)
    have hA2 : 2 * D / 3 = A ^ (2 : ℝ) := by rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
    have hρ : ρ = A ^ (q - 2) * B ^ ((2 - q) / 2) * δ := by
      simp only [ρ, mirrorProxOptRho_def]; rw [div_eq_mul_inv,
        show (3 / (2 * D)) ^ ((2 - q) / 2) = A ^ (q - 2) by
          rw [show 3 / (2 * D) = (A ^ (2 : ℝ))⁻¹ by rw [← hA2]; field_simp,
            Real.inv_rpow (by positivity), ← Real.rpow_mul hA.le, ← Real.rpow_neg hA.le]; congr 1
          ring,
        show (B ^ ((q - 2) / 2))⁻¹ = B ^ ((2 - q) / 2) by
          rw [← Real.rpow_neg hB.le]; congr 1; ring]; ring
    have ht1 : q * ρ * D / B = 3 * q / 2 * A ^ q * (1 / B ^ (q / 2)) * δ := by
      rw [hρ, show D = 3 / 2 * A ^ (2 : ℝ) by linarith [hA2],
        show q * (A ^ (q - 2) * B ^ ((2 - q) / 2) * δ) * (3 / 2 * A ^ (2 : ℝ)) / B =
          3 * q / 2 * (A ^ (q - 2) * A ^ (2 : ℝ)) * (B ^ ((2 - q) / 2) / B ^ (1 : ℝ)) * δ by
          rw [Real.rpow_one]; ring,
        ← Real.rpow_add hA, sub_add_cancel, ← Real.rpow_sub hB,
        show (2 - q) / 2 - 1 = -(q / 2) by ring, Real.rpow_neg hB.le, one_div]
    have hρp : ρ ^ (q / (2 - q)) = (A ^ q)⁻¹ * B ^ (q / 2) * δ ^ (q / (2 - q)) := by
      rw [hρ, Real.mul_rpow (by positivity) hδ_pos.le, Real.mul_rpow (by positivity)
          (by positivity), ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le,
        show (q - 2) * (q / (2 - q)) = -q by field_simp [h2q.ne']; ring,
        show (2 - q) / 2 * (q / (2 - q)) = q / 2 by field_simp [h2q.ne'], Real.rpow_neg hA.le]
    have hAq := (Real.rpow_pos_of_pos hA q).ne'; have hBq := (Real.rpow_pos_of_pos hB (q / 2)).ne'
    have hδq := (Real.rpow_pos_of_pos hδ_pos (q / (2 - q))).ne'
    have ht2 : 3 * reducedDelta δ q ρ = 3 * (2 - q) / 2 * A ^ q * (1 / B ^ (q / 2)) * δ := by
      rw [show 3 * reducedDelta δ q ρ = 3 * (2 - q) / 2 * A ^ q * (1 / B ^ (q / 2)) *
          (δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q))) by
        rw [reducedDelta_def, hρp]; field_simp [hAq, hBq, hδq],
        ← Real.rpow_sub hδ_pos, show 2 / (2 - q) - q / (2 - q) = 1 by field_simp [h2q.ne'],
        Real.rpow_one]
    rw [show reducedLip L q ρ * D / B + 3 * reducedDelta δ q ρ =
      L * D / B + (q * ρ * D / B) + 3 * reducedDelta δ q ρ by rw [reducedLip_def]; ring,
      ht1, ht2]; ring

/-- Scalar $\rho$-minimization lemma for Generalized Mirror Prox. -/
theorem inf_rho_mirrorProx_bound {gap δ L q D : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (hq : q ∈ Ico (0 : ℝ) 2) (hD : 0 < D) (hN : 1 ≤ N)
    (hbound : ∀ ρ > 0, gap ≤ reducedLip L q ρ * D / (N : ℝ) + 3 * reducedDelta δ q ρ) :
    gap ≤ L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hq.2; positivity
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [mul_zero, add_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set K : ℝ := (q + 1) * D / (N : ℝ); have hK : 0 < K := by have := hq.1; positivity
    have hb := hbound (ε / K) (div_pos hε hK)
    rw [show reducedDelta 0 q (ε / K) = 0 by simp [Real.zero_rpow h2q], reducedLip_def] at hb
    linarith [show L * D / (N : ℝ) + K * (ε / K) - (L + q * (ε / K)) * D / (N : ℝ) =
        D / (N : ℝ) * (ε / K) by simp only [K]; ring,
      show 0 ≤ D / (N : ℝ) * (ε / K) by positivity, mul_div_cancel₀ ε hK.ne']
  · exact (hbound _ (mirrorProxOptRho_pos q hD hδ_pos hN)).trans_eq
      (mirrorProx_optRho_eval_eq hδ hq hD hN)

/-- Pointwise higher-degree Mirror-Prox VI convergence rate when conditions (i) and (iv) hold
with reduced tolerance $\widehat{\delta}(\rho^*)$ on $Q$. -/
theorem thmm1inexact_pointwise {Q : Set E} {δ L q L0 D : ℝ} {ψ ψModel : E → E → ℝ}
    {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hmod : IsVIInexactModelOn Q δ L q ψ ψModel)
    (hslack : ∀ x ∈ Q, ∀ y ∈ Q,
      ψ x y ≤ ψModel x y + reducedDelta δ q (mirrorProxOptRho D q δ N) ∧
        ψModel x y + ψModel y x ≤ reducedDelta δ q (mirrorProxOptRho D q δ N))
    (hψ_conv : ∀ u ∈ Q, ConvexOn ℝ Q (fun x ↦ ψ x u))
    (htraj : IsMirrorProxTraj Q ψModel (reducedDelta δ q (mirrorProxOptRho D q δ N)) 0 L0 z w
      Lseq iseq)
    (hL0 : L0 ≤ 2 * reducedLip L q (mirrorProxOptRho D q δ N))
    (hD_pos : 0 < D) (hD : ∀ u ∈ Q, ‖u - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N) {u : E} (hu : u ∈ Q) :
    ψ (mirrorProxAvg N w Lseq) u ≤
      L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ := by
  have hi := isVIInexactModelOn_iff.mp hmod
  have hmod0 : IsVIInexactModelOn Q (reducedDelta δ q (mirrorProxOptRho D q δ N))
      (reducedLip L q (mirrorProxOptRho D q δ N)) 0 ψ ψModel := by
    rcases eq_or_lt_of_le hi.1 with rfl | hδ_pos
    · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hi.2.2.1.2; positivity
      simp only [mirrorProxOptRho_apply, mul_zero, zero_div, reducedDelta_apply,
        Real.zero_rpow h2q, reducedLip_apply, add_zero, isVIInexactModelOn_iff] at hi hslack ⊢
      exact ⟨le_rfl, hi.2.1, ⟨le_rfl, zero_lt_two⟩,
        fun x hx y hy ↦ by simpa using (hslack x hx y hy).1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
        fun x hx y hy ↦ by simpa using (hslack x hx y hy).2,
        fun x hx y hy z hz ↦ by simpa using hi.2.2.2.2.2.2.2 x hx y hy z hz⟩
    · exact hmod.to_zero_deg (mirrorProxOptRho_pos q hD_pos hδ_pos hN) hslack
  exact (mirrorProx_vi_rate_zero_deg hmod0 hψ_conv htraj hL0 hD hN hu).trans_eq
    (mirrorProx_optRho_eval_eq hi.1 hi.2.2.1 hD_pos hN)

/-- Supremum weak-VI residual bound $\sup_{u \in Q} \psi(\widehat{w}_N, u) \le \frac{L D}{N} +
\left(\sqrt{\frac{2D}{3}}\right)^q \frac{3}{N^{q/2}} \delta$ on nonempty compact $Q$. -/
theorem thmm1inexact_sSup {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q L0 D : ℝ} {ψ ψModel : E → E → ℝ} {z w : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {N : ℕ}
    (hmod : IsVIInexactModelOn Q δ L q ψ ψModel)
    (hslack : ∀ x ∈ Q, ∀ y ∈ Q,
      ψ x y ≤ ψModel x y + reducedDelta δ q (mirrorProxOptRho D q δ N) ∧
        ψModel x y + ψModel y x ≤ reducedDelta δ q (mirrorProxOptRho D q δ N))
    (hψ_conv : ∀ u ∈ Q, ConvexOn ℝ Q (fun x ↦ ψ x u))
    (hψ_cont : ContinuousOn (fun u ↦ ψ (mirrorProxAvg N w Lseq) u) Q)
    (htraj : IsMirrorProxTraj Q ψModel (reducedDelta δ q (mirrorProxOptRho D q δ N)) 0 L0 z w
      Lseq iseq)
    (hL0 : L0 ≤ 2 * reducedLip L q (mirrorProxOptRho D q δ N))
    (hD_pos : 0 < D) (hD : ∀ u ∈ Q, ‖u - z 0‖ ^ 2 ≤ D) (hN : 1 ≤ N) :
    BddAbove ((fun u ↦ ψ (mirrorProxAvg N w Lseq) u) '' Q) ∧
      sSup ((fun u ↦ ψ (mirrorProxAvg N w Lseq) u) '' Q) ≤
        L * D / (N : ℝ) + (Real.sqrt (2 * D / 3)) ^ q * (3 / (N : ℝ) ^ (q / 2)) * δ :=
  ⟨hQ_comp.bddAbove_image hψ_cont, csSup_le (hQ_ne.image _) fun _ ⟨_, hu, h⟩ ↦
    h ▸ thmm1inexact_pointwise hmod hslack hψ_conv htraj hL0 hD_pos hD hN hu⟩

end MirrorProxCore

/-! ### 6. Counterexample and non-degenerate 2D skew-symmetric VI witness -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private def pt1 (t : ℝ) : E1 := WithLp.toLp 2 ![t]
@[simp] private theorem pt1_apply (t : ℝ) : pt1 t 0 = t := rfl
private theorem norm_e1 (v : E1) : ‖v‖ = |v 0| := (sq_eq_sq₀ (norm_nonneg v) (abs_nonneg _)).mp
  (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs])

/-- 1D monotone linear VI counterexample showing that unreduced $\delta \|x - y\|^q$ slack in
conditions (i) and (iv) at $q = 1$ violates the $O(1/N + \delta / N^{q/2})$ rate at $N = 100$. -/
theorem counterexample_thmm1inexact_literal :
    let E := EuclideanSpace ℝ (Fin 1); let Q : Set E := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let ψ : E → E → ℝ := fun x y ↦ y 0 - x 0; let ψModel : E → E → ℝ := fun _ _ ↦ 0
    let z0 : E := WithLp.toLp 2 ![0]; let z : ℕ → E := fun _ ↦ z0; let w : ℕ → E := fun _ ↦ z0
    let Lseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)); let iseq : ℕ → ℕ := fun _ ↦ 0
    (∀ x y : E, ψ x y = ⟪WithLp.toLp 2 ![-1], x - y⟫_ℝ) ∧
      IsVIInexactModelOn Q 1 1 1 ψ ψModel ∧ IsAbstractMonotoneOn Q ψ ∧
      (∀ u ∈ Q, ConvexOn ℝ Q (fun x ↦ ψ x u)) ∧ (∀ u ∈ Q, ‖u - z0‖ ^ 2 ≤ 1) ∧
      IsMirrorProxTraj Q ψModel 1 1 1 z w Lseq iseq ∧ WithLp.toLp 2 ![1] ∈ Q ∧
      1 * 1 / (100 : ℝ) + (Real.sqrt (2 * 1 / 3)) ^ (1 : ℝ) *
          (3 / (100 : ℝ) ^ ((1 : ℝ) / 2)) * 1 <
        ψ (mirrorProxAvg 100 w Lseq) (WithLp.toLp 2 ![1]) := by
  dsimp only; set z0 : E1 := WithLp.toLp 2 ![0]; set Q : Set E1 := {x | x 0 ∈ Icc (0 : ℝ) 1}
  set Lseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
  have hz0 : z0 = (0 : E1) := by ext i; fin_cases i; rfl
  have hQ_conv : Convex ℝ Q := (convex_Icc (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  have hinner : ∀ x y : E1, y 0 - x 0 = ⟪pt1 (-1), x - y⟫_ℝ := fun x y ↦ by
    simp [pt1, PiLp.inner_apply]
  have hmod : IsVIInexactModelOn Q 1 1 1 (fun x y : E1 ↦ y 0 - x 0) (fun _ _ ↦ 0) := by
    rw [isVIInexactModelOn_iff]; refine ⟨zero_le_one, zero_lt_one, ⟨zero_le_one, one_lt_two⟩,
      fun x _ y _ ↦ ?_, fun _ _ ↦ convexOn_const 0 hQ_conv, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ by simp only [add_zero]; positivity,
      fun _ _ _ _ _ _ ↦ by simp only [add_zero]; positivity⟩
    simp only [zero_add, one_mul, Real.rpow_one, norm_e1, PiLp.sub_apply]
    linarith [neg_abs_le (x 0 - y 0)]
  have htraj : IsMirrorProxTraj Q (fun _ _ ↦ 0) 1 1 1 (fun _ ↦ z0) (fun _ ↦ z0) Lseq
      (fun _ ↦ 0) := by
    rw [isMirrorProxTraj_iff]; refine ⟨zero_lt_one, ⟨le_rfl, zero_le_one⟩, by simp [Lseq],
      fun k ↦ mirrorProxStepOn_iff.mpr ?_⟩
    have hM_pos : 0 < Lseq (k + 1) := zpow_pos (by norm_num) _
    have hmin : IsMinOn (proxModelObj (fun _ ↦ (0 : ℝ)) (Lseq (k + 1)) z0) Q z0 := fun x _ ↦ by
      change proxModelObj _ _ _ z0 ≤ proxModelObj _ _ _ x
      simp only [proxModelObj_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
      positivity
    exact ⟨by simp only [Lseq, Nat.cast_zero, zero_sub]; rw [← zpow_add₀ (by norm_num)]; congr 1
              omega, ⟨le_rfl, zero_le_one⟩, hmin, ⟨le_rfl, zero_le_one⟩, hmin,
      mirrorProxExitCond_iff.mpr (by simp only [add_zero]; positivity), fun j hj ↦ by simp at hj⟩
  have havg : mirrorProxAvg 100 (fun _ ↦ z0) Lseq = (0 : E1) := by
    rw [show (fun _ : ℕ ↦ z0) = fun _ ↦ (0 : E1) from funext fun _ ↦ hz0]; simp
  refine ⟨hinner, hmod, fun _ _ _ _ ↦ by simp,
    fun u _ ↦ by simpa only [hinner] using convexOn_inner_sub hQ_conv (pt1 (-1)) u,
    fun u hu ↦ by rw [hz0, sub_zero, norm_e1, sq_abs]; nlinarith [hu.1, hu.2],
    htraj, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [havg, PiLp.zero_apply, sub_zero, Real.rpow_one, show (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num]
  change _ < (1 : ℝ); linarith [Real.sqrt_le_one.mpr (by norm_num : (2 : ℝ) * 1 / 3 ≤ 1)]

/-- Non-degenerate 2D skew-symmetric monotone VI witness with `GameTheory.planarSkew`. -/
theorem exists_mirrorProx_planarSkew_witness (N : ℕ) (hN : 1 ≤ N) :
    let V := EuclideanSpace ℝ (Fin 2); let Q : Set V := Metric.closedBall 0 1
    let ψ : V → V → ℝ := fun x y ↦ ⟪GameTheory.planarSkew y, x - y⟫_ℝ
    let z0 : V := WithLp.toLp 2 ![1, 0]; let ρStar : ℝ := mirrorProxOptRho 4 1 (1 / 10) N
    z0 ≠ 0 ∧ z0 ∈ Q ∧ GameTheory.IsVariationalInequalitySol Q GameTheory.planarSkew 0 ∧
      ¬ GameTheory.IsStrictlyMonotoneOperatorOn Q GameTheory.planarSkew ∧
      IsVIInexactModelOn Q (1 / 10) 1 1 ψ ψ ∧
      ∃ (z w : ℕ → V) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
        z 0 = z0 ∧ IsMirrorProxTraj Q ψ (reducedDelta (1 / 10) 1 ρStar) 0 1 z w Lseq iseq ∧
        sSup ((fun u ↦ ψ (mirrorProxAvg N w Lseq) u) '' Q) ≤ 1 * 4 / (N : ℝ) +
          (Real.sqrt (2 * 4 / 3)) ^ (1 : ℝ) * (3 / (N : ℝ) ^ ((1 : ℝ) / 2)) * (1 / 10) := by
  intro V Q ψ z0 ρStar
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by have h := congr_arg (fun v ↦ v 0) h0; simp [z0] at h
  have hz0_m : z0 ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, z0]
  have h0_m : (0 : V) ∈ Q := Metric.mem_closedBall_self zero_le_one
  have hmono : IsAbstractMonotoneOn Q ψ :=
    isAbstractMonotoneOn_inner_iff.mpr (GameTheory.isMonotoneOperatorOn_planarSkew Q)
  have hmod : IsVIInexactModelOn Q (1 / 10) 1 1 ψ ψ := by
    rw [isVIInexactModelOn_iff]; refine ⟨by norm_num, zero_lt_one, ⟨zero_le_one, one_lt_two⟩,
      fun x _ y _ ↦ by rw [Real.rpow_one]; linarith [norm_nonneg (x - y)],
      fun y _ ↦ convexOn_inner_sub (convex_closedBall 0 1) (GameTheory.planarSkew y) y,
      fun x _ ↦ by simp [ψ],
      fun x hx y hy ↦ by rw [Real.rpow_one]; linarith [hmono x hx y hy, norm_nonneg (x - y)],
      fun x _ y _ z _ ↦ ?_⟩
    have hlip : ‖GameTheory.planarSkew y - GameTheory.planarSkew z‖ ≤ ‖z - y‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev y z] using
        GameTheory.lipschitzWith_one_planarSkew.dist_le_mul y z
    have hamgm : ‖z - y‖ * ‖x - z‖ ≤ 1 / 2 * (‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) := by
      rw [norm_sub_rev x z]; nlinarith [sq_nonneg (‖z - x‖ - ‖z - y‖)]
    linarith [show ψ x y - ψ x z - ψ z y =
        ⟪GameTheory.planarSkew y - GameTheory.planarSkew z, x - z⟫_ℝ by
        simp only [ψ, inner_sub_left, inner_sub_right]; ring,
      real_inner_le_norm (GameTheory.planarSkew y - GameTheory.planarSkew z) (x - z),
      mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - z)),
      show 0 ≤ (1 / 10 : ℝ) / 2 * (‖z - x‖ ^ (1 : ℝ) + ‖z - y‖ ^ (1 : ℝ)) by positivity]
  have hρ : 0 < ρStar := mirrorProxOptRho_pos 1 (by norm_num) (by norm_num) hN
  have hslack : ∀ x ∈ Q, ∀ y ∈ Q, ψ x y ≤ ψ x y + reducedDelta (1 / 10) 1 ρStar ∧
      ψ x y + ψ y x ≤ reducedDelta (1 / 10) 1 ρStar := fun x hx y hy ↦ by
    have := reducedDelta_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) ⟨zero_le_one, one_lt_two⟩ hρ
    exact ⟨by linarith, by linarith [hmono x hx y hy]⟩
  have hmod0 := hmod.to_zero_deg hρ hslack
  have hψ_reg : ∀ y ∈ Q, ConvexOn ℝ Q (fun x ↦ ψ x y) ∧ ContinuousOn (fun x ↦ ψ x y) Q :=
    fun y _ ↦ ⟨convexOn_inner_sub (convex_closedBall 0 1) (GameTheory.planarSkew y) y,
      ((innerSL ℝ (GameTheory.planarSkew y)).continuous.comp
        (continuous_id.sub continuous_const)).continuousOn⟩
  obtain ⟨z, w, Lseq, iseq, hz_init, htraj, _⟩ := exists_isMirrorProxTraj ⟨0, h0_m⟩
    (isCompact_closedBall 0 1) hψ_reg (isVIInexactModelOn_iff.mp hmod0).2.1
    (isVIInexactModelOn_iff.mp hmod0).2.2.2.2.2.2.2 hz0_m zero_lt_one
  have hD : ∀ u ∈ Q, ‖u - z 0‖ ^ 2 ≤ 4 := fun u hu ↦ by
    rw [hz_init]; have := mem_closedBall_zero_iff.mp hu; have := mem_closedBall_zero_iff.mp hz0_m
    have := norm_sub_le u z0; nlinarith [norm_nonneg (u - z0)]
  exact ⟨hz0_ne, hz0_m, (GameTheory.isVariationalInequalitySol_closedBall_planarSkew_iff 0).mpr
    rfl, GameTheory.not_isStrictlyMonotoneOperatorOn_closedBall_planarSkew, hmod, z, w, Lseq,
    iseq, hz_init, htraj, (thmm1inexact_sSup ⟨0, h0_m⟩ (isCompact_closedBall 0 1) hmod hslack
      (fun u hu ↦ (hψ_reg u hu).1) (Continuous.inner
        GameTheory.lipschitzWith_one_planarSkew.continuous
        (continuous_const.sub continuous_id)).continuousOn htraj
      (by rw [reducedLip_def]; linarith [hρ]) (by norm_num) hD hN).2⟩

/- Compiled kernel witness directly instantiating `thmm1inexact_pointwise` on the 2D
   skew-symmetric `GameTheory.planarSkew` variational inequality at `N = 4`. -/
example :
    let V := EuclideanSpace ℝ (Fin 2)
    let Q : Set V := Metric.closedBall 0 1
    let ψ : V → V → ℝ := fun x y ↦ ⟪GameTheory.planarSkew y, x - y⟫_ℝ
    let z0 : V := WithLp.toLp 2 ![1, 0]
    let ρStar : ℝ := mirrorProxOptRho 4 1 (1 / 10) 4
    ∃ (z w : ℕ → V) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
      z 0 = z0 ∧ IsMirrorProxTraj Q ψ (reducedDelta (1 / 10) 1 ρStar) 0 1 z w Lseq iseq ∧
      ∀ u ∈ Q, ψ (mirrorProxAvg 4 w Lseq) u ≤
        1 * 4 / (4 : ℝ) +
          (Real.sqrt (2 * 4 / 3)) ^ (1 : ℝ) * (3 / (4 : ℝ) ^ ((1 : ℝ) / 2)) * (1 / 10) := by
  intro V Q ψ z0 ρStar
  obtain ⟨_, hz0_m, _, _, hmod, z, w, Lseq, iseq, hz_init, htraj, _⟩ :=
    exists_mirrorProx_planarSkew_witness 4 (by norm_num)
  have hρ : 0 < ρStar := mirrorProxOptRho_pos 1 (by norm_num) (by norm_num) (by norm_num)
  have hδ_nn : 0 ≤ reducedDelta (1 / 10) 1 ρStar :=
    reducedDelta_nonneg (by norm_num) ⟨zero_le_one, one_lt_two⟩ hρ
  have hmono : IsAbstractMonotoneOn Q ψ :=
    isAbstractMonotoneOn_inner_iff.mpr (GameTheory.isMonotoneOperatorOn_planarSkew Q)
  refine ⟨z, w, Lseq, iseq, hz_init, htraj, fun u hu ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using
    thmm1inexact_pointwise (D := 4) (N := 4) hmod
      (fun x hx y hy ↦ ⟨by linarith, by linarith [hmono x hx y hy]⟩)
      (fun v _ ↦ convexOn_inner_sub (convex_closedBall 0 1) (GameTheory.planarSkew v) v)
      htraj (by rw [reducedLip_def]; linarith [hρ]) (by norm_num)
      (fun v hv ↦ by
        rw [hz_init]
        have := mem_closedBall_zero_iff.mp hv
        have := mem_closedBall_zero_iff.mp hz0_m
        have := norm_sub_le v z0
        nlinarith [norm_nonneg (v - z0)])
      (by norm_num) hu

end Papers.arxiv_2405_16140
