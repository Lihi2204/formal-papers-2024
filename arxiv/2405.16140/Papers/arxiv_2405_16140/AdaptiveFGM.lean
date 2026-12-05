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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2405_16140.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
/-!
# Adaptive Inexact Fast Gradient Method and Strongly Convex Restarts
Formalizes the adaptive inexact fast gradient method under standard Lean axioms.
- **Main declarations**: `fgmAlpha`, `AdapFGMExitCond`, `IsAdapFGMTraj`, `IsMinimalFGMLineSearch`,
  `exists_adapFGMTraj`, `adapFGM_potential_step`, `adapFGM_universal_bound`, `fgmOptimalRho`,
  `theo_Adaptive_FGM_reduced`, `fgmRestartInnerSteps`, `IsReducedAdapFGMRun`, `fgmRestartDelta`,
  `adapFGM_restarts_bound`, `adapFGM_restarts_eps`, `repairedAccuracyEps_lt_at_zero`.
- **Source correspondence**: Section 5 (`\label{alg2_FGM}`–`\label{eq1204lkj}`,
  `\label{refdf5215}`) of `arXiv:2405.16140v1`.
- **Formalization notes**: (1) $A_{k+1} = A_k + \alpha_{k+1}$, $L_0 \le 2\widehat{L}$, and reduced
  $(\widehat{\delta}(\rho^*), 0)$ exit (`counterexample_theo_Adaptive_FGM_literal`); (2) inner
  ceiling $N = \lceil 4\sqrt{L/\mu}\rceil$ in $N^{1 - 3q/2}$ and $N^{3q/2 - 1}$,
  $\varepsilon \le 2 r^2$, and $2 r < N^{3/2}$ (`counterexample_subsect_5_2_ceiling`).
-/
public section
noncomputable section
namespace Papers.arxiv_2405_16140
open Set Filter Topology BigOperators
open scoped InnerProductSpace
/-! ### 1. Step size root, exit condition, and adaptive fast gradient trajectories -/
/-- Largest root $\alpha_{k+1} = (1 + \sqrt{1 + 4 L_1 A_k}) / (2 L_1)$. -/
def fgmAlpha (Lnext Ak : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * Lnext * Ak)) / (2 * Lnext)
theorem fgmAlpha_def : fgmAlpha = fun L A ↦ (1 + Real.sqrt (1 + 4 * L * A)) / (2 * L) := by rfl
@[simp, grind =] theorem fgmAlpha_apply (L A : ℝ) : fgmAlpha L A = (1 + Real.sqrt (1 + 4 * L * A))
  / (2 * L) := by rfl
/-- Positivity of `fgmAlpha Lnext Ak` when $L_{\mathrm{next}} > 0$ and $A_k \ge 0$. -/
theorem fgmAlpha_pos {Lnext Ak : ℝ} (hL : 0 < Lnext) (_hA : 0 ≤ Ak) : 0 < fgmAlpha Lnext Ak := by
  rw [fgmAlpha_apply]; exact div_pos (by linarith [Real.sqrt_nonneg (1 + 4 * Lnext * Ak)])
    (by positivity)
/-- Quadratic identity $L_{\mathrm{next}} \alpha^2 = \alpha + A_k$ satisfied by `fgmAlpha`. -/
theorem fgmAlpha_quad_eq {Lnext Ak : ℝ} (hL : 0 < Lnext) (hA : 0 ≤ Ak) : Lnext * fgmAlpha Lnext Ak
  ^ 2 = fgmAlpha Lnext Ak + Ak := by
  rw [fgmAlpha_apply]; set s := Real.sqrt (1 + 4 * Lnext * Ak); have hs : s ^ 2 = 1 + 4 * Lnext *
    Ak := Real.sq_sqrt (by positivity); field_simp [(show 2 * Lnext ≠ 0 by positivity)]; nlinarith
/-- Initial step size value $\alpha_1 = 1 / L_1$ when $A_0 = 0$. -/
theorem fgmAlpha_at_zero (Lnext : ℝ) : fgmAlpha Lnext 0 = 1 / Lnext := by
  rw [fgmAlpha_apply, mul_zero, add_zero, Real.sqrt_one]; ring
/-- Adaptive fast gradient line-search exit inequality at candidate pair $(y_{k+1}, x_{k+1})$. -/
def AdapFGMExitCond {E : Type*} [SeminormedAddCommGroup E] (fm : E → ℝ) (ψ : E → E → ℝ)
  (δk q L1 : ℝ) (y1 x1 : E) : Prop := fm x1 ≤ fm y1 + ψ x1 y1 + L1 / 2 * ‖x1 - y1‖ ^ 2 + δk *
  ‖x1 - y1‖ ^ q
theorem adapFGMExitCond_def {E : Type*} [SeminormedAddCommGroup E] (fm : E → ℝ) (ψ : E → E → ℝ)
  (δk q L1 : ℝ) (y1 x1 : E) : AdapFGMExitCond fm ψ δk q L1 y1 x1 = (fm x1 ≤ fm y1 + ψ x1 y1 +
  L1 / 2 * ‖x1 - y1‖ ^ 2 + δk * ‖x1 - y1‖ ^ q) := by rfl
@[simp, grind =] theorem adapFGMExitCond_iff {E : Type*} [SeminormedAddCommGroup E] {fm : E → ℝ}
  {ψ : E → E → ℝ} {δk q L1 : ℝ} {y1 x1 : E} : AdapFGMExitCond fm ψ δk q L1 y1 x1 ↔ fm x1 ≤ fm y1 +
  ψ x1 y1 + L1 / 2 * ‖x1 - y1‖ ^ 2 + δk * ‖x1 - y1‖ ^ q := by rfl
section TrajDefs
variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
/-- Valid trajectory of the adaptive inexact fast gradient method with time-varying models. -/
def IsAdapFGMTraj (Q : Set E) (fm : ℕ → E → ℝ) (ψ : ℕ → E → E → ℝ) (δs : ℕ → ℝ) (q L0 : ℝ) (x y u
  : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : Prop := 0 < L0 ∧ x 0 ∈ Q ∧ y 0 = x 0 ∧ u 0 = x 0 ∧ α 0
  = 0 ∧ A 0 = 0 ∧ Ls 0 = L0 ∧ ∀ k : ℕ, Ls (k + 1) = (2 : ℝ) ^ ((is k : ℤ) - 1) * Ls k ∧ α (k + 1)
  = fgmAlpha (Ls (k + 1)) (A k) ∧ A (k + 1) = A k + α (k + 1) ∧ y (k + 1) = (A (k + 1))⁻¹ • (α (k
  + 1) • u k + A k • x k) ∧ u (k + 1) ∈ Q ∧ IsMinOn (fun z ↦ α (k + 1) * ψ k z (y (k + 1)) + 1 / 2
  * ‖z - u k‖ ^ 2) Q (u (k + 1)) ∧ x (k + 1) = (A (k + 1))⁻¹ • (α (k + 1) • u (k + 1) + A k • x k)
  ∧ AdapFGMExitCond (fm k) (ψ k) (δs k) q (Ls (k + 1)) (y (k + 1)) (x (k + 1))
theorem isAdapFGMTraj_def (Q : Set E) (fm : ℕ → E → ℝ) (ψ : ℕ → E → E → ℝ) (δs : ℕ → ℝ) (q L0 : ℝ)
  (x y u : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is =
  (0 < L0 ∧ x 0 ∈ Q ∧ y 0 = x 0 ∧ u 0 = x 0 ∧ α 0 = 0 ∧ A 0 = 0 ∧ Ls 0 = L0 ∧ ∀ k : ℕ, Ls (k + 1)
  = (2 : ℝ) ^ ((is k : ℤ) - 1) * Ls k ∧ α (k + 1) = fgmAlpha (Ls (k + 1)) (A k) ∧ A (k + 1) = A k
  + α (k + 1) ∧ y (k + 1) = (A (k + 1))⁻¹ • (α (k + 1) • u k + A k • x k) ∧ u (k + 1) ∈ Q ∧
  IsMinOn (fun z ↦ α (k + 1) * ψ k z (y (k + 1)) + 1 / 2 * ‖z - u k‖ ^ 2) Q (u (k + 1)) ∧ x (k +
  1) = (A (k + 1))⁻¹ • (α (k + 1) • u (k + 1) + A k • x k) ∧ AdapFGMExitCond (fm k) (ψ k) (δs k) q
  (Ls (k + 1)) (y (k + 1)) (x (k + 1))) := by rfl
@[simp, grind =] theorem isAdapFGMTraj_iff {Q : Set E} {fm : ℕ → E → ℝ} {ψ : ℕ → E → E → ℝ} {δs :
  ℕ → ℝ} {q L0 : ℝ} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} : IsAdapFGMTraj Q fm ψ δs q L0 x
  y u α A Ls is ↔ 0 < L0 ∧ x 0 ∈ Q ∧ y 0 = x 0 ∧ u 0 = x 0 ∧ α 0 = 0 ∧ A 0 = 0 ∧ Ls 0 = L0 ∧ ∀ k :
  ℕ, Ls (k + 1) = (2 : ℝ) ^ ((is k : ℤ) - 1) * Ls k ∧ α (k + 1) = fgmAlpha (Ls (k + 1)) (A k) ∧ A
  (k + 1) = A k + α (k + 1) ∧ y (k + 1) = (A (k + 1))⁻¹ • (α (k + 1) • u k + A k • x k) ∧ u (k +
  1) ∈ Q ∧ IsMinOn (fun z ↦ α (k + 1) * ψ k z (y (k + 1)) + 1 / 2 * ‖z - u k‖ ^ 2) Q (u (k + 1)) ∧
  x (k + 1) = (A (k + 1))⁻¹ • (α (k + 1) • u (k + 1) + A k • x k) ∧ AdapFGMExitCond (fm k) (ψ k)
  (δs k) q (Ls (k + 1)) (y (k + 1)) (x (k + 1)) := by rfl
/-- Minimality of the backtracking exponent $i_k$ at every iteration $k$. -/
def IsMinimalFGMLineSearch (Q : Set E) (fm : ℕ → E → ℝ) (ψ : ℕ → E → E → ℝ) (δs : ℕ → ℝ) (q : ℝ)
    (x u : ℕ → E) (A Ls : ℕ → ℝ) (is : ℕ → ℕ) : Prop := ∀ k : ℕ, ∀ i < is k,
  let Lc := (2 : ℝ) ^ ((i : ℤ) - 1) * Ls k; let αc := fgmAlpha Lc (A k); let Ac := A k + αc
  let yc := Ac⁻¹ • (αc • u k + A k • x k); ∃ uc ∈ Q,
    IsMinOn (fun z ↦ αc * ψ k z yc + 1 / 2 * ‖z - u k‖ ^ 2) Q uc ∧
      ¬ AdapFGMExitCond (fm k) (ψ k) (δs k) q Lc yc (Ac⁻¹ • (αc • uc + A k • x k))
theorem isMinimalFGMLineSearch_def (Q : Set E) (fm : ℕ → E → ℝ) (ψ : ℕ → E → E → ℝ) (δs : ℕ → ℝ)
    (q : ℝ) (x u : ℕ → E) (A Ls : ℕ → ℝ) (is : ℕ → ℕ) :
    IsMinimalFGMLineSearch Q fm ψ δs q x u A Ls is = (∀ k : ℕ, ∀ i < is k,
      let Lc := (2 : ℝ) ^ ((i : ℤ) - 1) * Ls k; let αc := fgmAlpha Lc (A k); let Ac := A k + αc
      let yc := Ac⁻¹ • (αc • u k + A k • x k); ∃ uc ∈ Q,
        IsMinOn (fun z ↦ αc * ψ k z yc + 1 / 2 * ‖z - u k‖ ^ 2) Q uc ∧
          ¬ AdapFGMExitCond (fm k) (ψ k) (δs k) q Lc yc (Ac⁻¹ • (αc • uc + A k • x k))) := by rfl
@[simp, grind =] theorem isMinimalFGMLineSearch_iff {Q : Set E} {fm : ℕ → E → ℝ}
    {ψ : ℕ → E → E → ℝ} {δs : ℕ → ℝ} {q : ℝ} {x u : ℕ → E} {A Ls : ℕ → ℝ} {is : ℕ → ℕ} :
    IsMinimalFGMLineSearch Q fm ψ δs q x u A Ls is ↔ ∀ k : ℕ, ∀ i < is k,
      let Lc := (2 : ℝ) ^ ((i : ℤ) - 1) * Ls k; let αc := fgmAlpha Lc (A k); let Ac := A k + αc
      let yc := Ac⁻¹ • (αc • u k + A k • x k); ∃ uc ∈ Q,
        IsMinOn (fun z ↦ αc * ψ k z yc + 1 / 2 * ‖z - u k‖ ^ 2) Q uc ∧
          ¬ AdapFGMExitCond (fm k) (ψ k) (δs k) q Lc yc (Ac⁻¹ • (αc • uc + A k • x k)) := by rfl
end TrajDefs
section TimeVarying
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {f : E → ℝ}
  {fm : ℕ → E → ℝ} {ψ : ℕ → E → E → ℝ} {δs Ltrue : ℕ → ℝ} {q L0 R : ℝ} {x y u : ℕ → E}
  {α A Ls : ℕ → ℝ} {is : ℕ → ℕ}
/-- Sufficient condition $L_{\mathrm{true}} \le L_{\mathrm{next}}$ for `AdapFGMExitCond`. -/
theorem adapFGMExitCond_of_le {fm0 : E → ℝ} {ψm : E → E → ℝ} {δk L1 Lnext : ℝ} {y1 x1 : E} (hy :
  IsInexactModelAt Q δk L1 q f (fm0 y1) (fun z ↦ ψm z y1) y1) (hx_mem : x1 ∈ Q) (hx_le : fm0 x1 ≤
  f x1) (hL : L1 ≤ Lnext) : AdapFGMExitCond fm0 ψm δk q Lnext y1 x1 := by
  rw [adapFGMExitCond_iff]; nlinarith [(isInexactModelAt_iff.mp hy).2.2.2.2.2.2 x1 hx_mem,
    sq_nonneg ‖x1 - y1‖]
private theorem smul_add_mem_of_convex (hQ : Convex ℝ Q) {z xk : E} (hz : z ∈ Q) (hx : xk ∈ Q) {αc
  Ak Ac : ℝ} (hα : 0 ≤ αc) (hAk : 0 ≤ Ak) (hAc : 0 < Ac) (hsum : Ac = Ak + αc) : Ac⁻¹ • (αc • z +
  Ak • xk) ∈ Q := by
  rw [smul_add, smul_smul, smul_smul]; refine hQ hz hx (by positivity) (by positivity) ?_; rw [←
    mul_add, add_comm, ← hsum, inv_mul_cancel₀ hAc.ne']
/-- Positivity of $L_k$, $\alpha_{k+1}$, and $A_k$ along `IsAdapFGMTraj`. -/
theorem IsAdapFGMTraj.pos_invariants (h : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) : (∀ k, 0
  ≤ A k) ∧ (∀ k, 0 < α (k + 1)) ∧ (∀ k ≥ 1, 0 < A k) ∧ ∀ k, 0 < Ls k := by
  obtain ⟨hL0, _, _, _, _, hA0, hLs0, hs⟩ := isAdapFGMTraj_iff.mp h; have hL : ∀ k, 0 < Ls k :=
    Nat.rec (hLs0.symm ▸ hL0) fun m ih ↦ (hs m).1.symm ▸ mul_pos (zpow_pos two_pos _) ih; have hA
    : ∀ k, 0 ≤ A k := Nat.rec (hA0.symm ▸ le_rfl) fun m ih ↦ by
      rw [(hs m).2.2.1, (hs m).2.1]; exact add_nonneg ih (fgmAlpha_pos (hL (m + 1)) ih).le
  have hα (k : ℕ) : 0 < α (k + 1) := (hs k).2.1 ▸ fgmAlpha_pos (hL (k + 1)) (hA k); refine ⟨hA,
    hα, fun k hk ↦ ?_, hL⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [(hs m).2.2.1];
    linarith [hA m, hα m]
/-- Feasibility and positivity invariants along `IsAdapFGMTraj` on convex $Q$. -/
theorem IsAdapFGMTraj.mem_Q (h : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) (hQ : Convex ℝ Q) :
  (∀ k, x k ∈ Q ∧ y k ∈ Q ∧ u k ∈ Q) ∧ (∀ k ≥ 1, 0 < A k) ∧ ∀ k, 0 < Ls k := by
  obtain ⟨hA_nn, hα, hA_pos, hL⟩ := h.pos_invariants; rw [isAdapFGMTraj_iff] at h; refine ⟨Nat.rec
    ⟨h.2.1, h.2.2.1.symm ▸ h.2.1, h.2.2.2.1.symm ▸ h.2.1⟩ fun k ih ↦ ?_, hA_pos, hL⟩; have hk :=
    h.2.2.2.2.2.2.2 k; have hA1 := hA_pos (k + 1) (Nat.le_add_left 1 k); exact ⟨hk.2.2.2.2.2.2.1 ▸
    smul_add_mem_of_convex hQ hk.2.2.2.2.1 ih.1 (hα k).le (hA_nn k) hA1 hk.2.2.1, hk.2.2.2.1 ▸
    smul_add_mem_of_convex hQ ih.2.2 ih.1 (hα k).le (hA_nn k) hA1 hk.2.2.1, hk.2.2.2.2.1⟩
/-- Monotonicity $A_k \le A_n$ for $k \le n$ along `IsAdapFGMTraj`. -/
theorem IsAdapFGMTraj.A_mono (h : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) : Monotone A := by
  obtain ⟨_, hα, _, _⟩ := h.pos_invariants; rw [isAdapFGMTraj_iff] at h
  exact monotone_nat_of_le_succ fun k ↦ by rw [(h.2.2.2.2.2.2.2 k).2.2.1]; linarith [hα k]
/-- Under minimal backtracking, $L_{k+1} \le \max(L_k / 2, 2 L_{\mathrm{true},k})$. -/
theorem IsMinimalFGMLineSearch.Lseq_succ_le (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is)
  (hMin : IsMinimalFGMLineSearch Q fm ψ δs q x u A Ls is) {k : ℕ} {Lk : ℝ} (hMod :
  IsConvexInexactModelOn Q (δs k) Lk q f (fm k) (ψ k)) : Ls (k + 1) ≤ max (Ls k / 2) (2 * Lk)
  := by
  have hQ : Convex ℝ Q := (isConvexInexactModelOn_iff.mp hMod).1.1; obtain ⟨hmem, _, hLpos⟩ :=
    hTraj.mem_Q hQ; obtain ⟨hA_nn, _, _, _⟩ := hTraj.pos_invariants; have hLk_eq :=
    ((isAdapFGMTraj_iff.mp hTraj).2.2.2.2.2.2.2 k).1; rcases eq_or_ne (is k) 0 with hi0 | hi_pos
  · rw [hLk_eq, hi0]; exact le_max_of_le_left (by norm_num; linarith)
  · refine le_max_of_le_right ?_; by_contra! hgt; obtain ⟨uc, huc_mem, _, hnot⟩ :=
      isMinimalFGMLineSearch_iff.mp hMin k (is k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hi_pos)
      zero_lt_one); set Lc := (2 : ℝ) ^ (((is k - 1 : ℕ) : ℤ) - 1) * Ls k; have hL2 : Ls (k + 1) =
      2 * Lc := by
        rw [hLk_eq, show ((is k : ℤ) - 1) = (((is k - 1 : ℕ) : ℤ) - 1) + 1 by omega,
          zpow_add₀ two_ne_zero, zpow_one]; ring
    have hαc := fgmAlpha_pos (show 0 < Lc from mul_pos (zpow_pos two_pos _) (hLpos k)) (hA_nn k);
      have hAc : 0 < A k + fgmAlpha Lc (A k) := (by linarith [hA_nn k]); have hyc :=
      smul_add_mem_of_convex hQ (hmem k).2.2 (hmem k).1 hαc.le (hA_nn k) hAc rfl; have hxc :=
      smul_add_mem_of_convex hQ huc_mem (hmem k).1 hαc.le (hA_nn k) hAc rfl; have hm :=
      (isConvexInexactModelOn_iff.mp hMod).2.2.2.2; exact hnot (adapFGMExitCond_of_le
      (isConvexInexactModelAt_iff.mp (hm _ hyc)).2.1 hxc (hm _ hxc).fy_le (by linarith))
/-- Minimal backtracking maintains $L_k \le 2 \widehat{L}$ when $L_0 \le 2 \widehat{L}$. -/
theorem IsMinimalFGMLineSearch.Lseq_le_two_mul {LHat : ℝ} (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x
    y u α A Ls is) (hMin : IsMinimalFGMLineSearch Q fm ψ δs q x u A Ls is) (hL0 : L0 ≤ 2 * LHat)
    (hMod : ∀ k, IsConvexInexactModelOn Q (δs k) LHat q f (fm k) (ψ k)) : ∀ k, Ls k ≤ 2 * LHat :=
  Nat.rec ((isAdapFGMTraj_iff.mp hTraj).2.2.2.2.2.2.1.symm ▸ hL0) fun k _ ↦ (hMin.Lseq_succ_le
    hTraj (hMod k)).trans (max_le (by linarith [hTraj.pos_invariants.2.2.2 k]) le_rfl)
/-- Trajectory existence on nonempty compact convex $Q$ under model continuity. -/
theorem exists_adapFGMTraj (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) {x0 : E} (hx0 : x0 ∈ Q)
  (hL0 : 0 < L0) (hMod : ∀ k, IsConvexInexactModelOn Q (δs k) (Ltrue k) q f (fm k) (ψ k)) (hCont :
  ∀ k, ∀ y ∈ Q, ContinuousOn (fun z ↦ ψ k z y) Q) : ∃ (x y u : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ →
  ℕ), x 0 = x0 ∧ IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is ∧ IsMinimalFGMLineSearch Q fm ψ δs q
  x u A Ls is := by
  classical
  have hQ : Convex ℝ Q := (isConvexInexactModelOn_iff.mp (hMod 0)).1.1
  let S := {st : E × E × ℝ × ℝ // st.1 ∈ Q ∧ st.2.1 ∈ Q ∧ 0 ≤ st.2.2.1 ∧ 0 < st.2.2.2}
  set Lc : S → ℕ → ℝ := fun s i ↦ (2 : ℝ) ^ ((i : ℤ) - 1) * s.1.2.2.2; set αc : S → ℕ → ℝ := fun s
    i ↦ fgmAlpha (Lc s i) s.1.2.2.1; set Ac : S → ℕ → ℝ := fun s i ↦ s.1.2.2.1 + αc s i; set yc :
    S → ℕ → E := fun s i ↦ (Ac s i)⁻¹ • (αc s i • s.1.2.1 + s.1.2.2.1 • s.1.1)
  have hcand (k : ℕ) (s : S) (i : ℕ) : 0 < Lc s i ∧ 0 < Ac s i ∧ yc s i ∈ Q ∧ ∃ uc ∈ Q, IsMinOn
    (fun z ↦ αc s i * ψ k z (yc s i) + 1 / 2 * ‖z - s.1.2.1‖ ^ 2) Q uc ∧ (Ac s i)⁻¹ • (αc s i • uc
    + s.1.2.2.1 • s.1.1) ∈ Q := by
    obtain ⟨hx, hu, hA, hL⟩ := s.2; have hLc : 0 < Lc s i := mul_pos (zpow_pos two_pos _) hL; have
      hαc : 0 < αc s i := fgmAlpha_pos hLc hA; have hAc := add_pos_of_nonneg_of_pos hA hαc; have
      hyc : yc s i ∈ Q := smul_add_mem_of_convex hQ hu hx hαc.le hA hAc rfl; have hm :=
      (isConvexInexactModelOn_iff.mp (hMod k)).2.2.2.2 (yc s i) hyc; have hψ :=
      (isInexactModelAt_iff.mp (isConvexInexactModelAt_iff.mp hm).2.1).2.2.2.2.1; obtain ⟨uc,
      ⟨huc_m, huc_min⟩, _⟩ := existsUnique_proxModel_min hQ_ne hQ_comp (hψ.smul hαc.le)
      ((continuous_const.mul continuous_id).comp_continuousOn (hCont k _ hyc)) zero_lt_one s.1.2.1
    exact ⟨hLc, hAc, hyc, uc, huc_m, (funext fun z ↦ proxModelObj_apply (fun w ↦ αc s i * ψ k w
      (yc s i)) 1 s.1.2.1 z) ▸ huc_min, smul_add_mem_of_convex hQ huc_m hx hαc.le hA hAc rfl⟩
  set uc_fn : ℕ → S → ℕ → E := fun k s i ↦ (hcand k s i).2.2.2.choose; have huc (k : ℕ) (s : S) (i
    : ℕ) := (hcand k s i).2.2.2.choose_spec; have hex_i (k : ℕ) (s : S) : ∃ i : ℕ, AdapFGMExitCond
    (fm k) (ψ k) (δs k) q (Lc s i) (yc s i) ((Ac s i)⁻¹ • (αc s i • uc_fn k s i + s.1.2.2.1 •
    s.1.1)) := by
      set m := Nat.ceil (Ltrue k / s.1.2.2.2); have hm := (isConvexInexactModelOn_iff.mp (hMod
        k)).2.2.2.2; refine ⟨m + 1, adapFGMExitCond_of_le (isConvexInexactModelAt_iff.mp (hm _
        (hcand k s (m + 1)).2.2.1)).2.1 (huc k s (m + 1)).2.2 (hm _ (huc k s (m + 1)).2.2).fy_le
        ?_⟩; dsimp only [Lc]; rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast];
        exact (div_le_iff₀ s.2.2.2.2).mp ((Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le))
  set ik : ℕ → S → ℕ := fun k s ↦ Nat.find (hex_i k s)
  let seq : ℕ → S := Nat.rec ⟨(x0, x0, 0, L0), hx0, hx0, le_rfl, hL0⟩ fun k s ↦
    let i := ik k s; ⟨((Ac s i)⁻¹ • (αc s i • uc_fn k s i + s.1.2.2.1 • s.1.1), uc_fn k s i,
      Ac s i, Lc s i), (huc k s i).2.2, (huc k s i).1, (hcand k s i).2.1.le, (hcand k s i).1⟩
  exact ⟨fun k ↦ (seq k).1.1, fun | 0 => x0 | k + 1 => yc (seq k) (ik k (seq k)), fun k ↦ (seq
    k).1.2.1, fun | 0 => 0 | k + 1 => αc (seq k) (ik k (seq k)), fun k ↦ (seq k).1.2.2.1, fun k ↦
    (seq k).1.2.2.2, fun k ↦ ik k (seq k), rfl, isAdapFGMTraj_iff.mpr ⟨hL0, hx0, rfl, rfl, rfl,
    rfl, rfl, fun k ↦ ⟨rfl, rfl, rfl, rfl, (huc k (seq k) _).1, (huc k (seq k) _).2.1, rfl,
    Nat.find_spec (hex_i k (seq k))⟩⟩, isMinimalFGMLineSearch_iff.mpr fun k i hi ↦ ⟨uc_fn k (seq
    k) i, (huc k (seq k) i).1, (huc k (seq k) i).2.1, Nat.find_min (hex_i k (seq k)) hi⟩⟩
/-! ### 2. Time-varying potential step and telescoped bounds -/
/-- One-step Lyapunov potential inequality for `IsAdapFGMTraj` at iteration $k$. -/
theorem adapFGM_potential_step (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) {k : ℕ}
  {Lk_true : ℝ} (hy : IsConvexInexactModelAt Q (δs k) Lk_true q f (fm k (y (k + 1))) (fun z ↦ ψ k
  z (y (k + 1))) (y (k + 1))) (_hx : IsConvexInexactModelAt Q (δs k) Lk_true q f (fm k (x (k +
  1))) (fun z ↦ ψ k z (x (k + 1))) (x (k + 1))) {xs : E} (hxs : xs ∈ Q) : A (k + 1) * (f (x (k +
  1)) - f xs) - A k * (f (x k) - f xs) ≤ 1 / 2 * ‖xs - u k‖ ^ 2 - 1 / 2 * ‖xs - u (k + 1)‖ ^ 2 + A
  (k + 1) * δs k * ‖x (k + 1) - y (k + 1)‖ ^ q + A (k + 1) * (f (x (k + 1)) - fm k (x (k + 1)))
  := by
  have hya := isConvexInexactModelAt_iff.mp hy; obtain ⟨hmem, hAp, hLp⟩ := hTraj.mem_Q hya.1.1;
    obtain ⟨hAn, hαp, _, _⟩ := hTraj.pos_invariants; obtain ⟨_, hαe, hAe, hye, _, hum, hxe, hex⟩
    := (isAdapFGMTraj_iff.mp hTraj).2.2.2.2.2.2.2 k; set α1 := α (k + 1); set A0 := A k; set A1 :=
    A (k + 1); set L1 := Ls (k + 1); have hA1 : 0 < A1 := hAp (k + 1) (Nat.le_add_left 1 k); have
    hα1 : 0 < α1 := hαp k; have hA0 : 0 ≤ A0 := hAn k; have hψy := (isInexactModelAt_iff.mp
    hya.2.1).2.2.2.2.1; have hquad : L1 * α1 ^ 2 = A1 :=
    (by have hq := fgmAlpha_quad_eq (hLp (k + 1)) hA0; rw [← hαe] at hq; linarith [hAe]); have
    h3pt := proxModel_three_point_le (hψy.smul hα1.le) zero_le_one (hmem (k + 1)).2.2 ((funext fun
    z ↦ proxModelObj_apply (fun w ↦ α1 * ψ k w (y (k + 1))) 1 (u k) z).symm ▸ hum) hxs; dsimp only
    [smul_eq_mul] at h3pt; have hdiff : x (k + 1) - y (k + 1) = (A1⁻¹ * α1) • (u (k + 1) - u k) :=
    (by rw [hxe, hye, ← smul_sub, add_sub_add_right_eq_sub, ← smul_sub, smul_smul])
  have hnr : A1 * (L1 / 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2) = 1 / 2 * ‖u (k + 1) - u k‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; field_simp [hA1.ne']; rw
      [hquad]
  have hc := hψy.2 (hmem (k + 1)).2.2 (hmem k).1 (by positivity : 0 ≤ A1⁻¹ * α1)
    (by positivity : 0 ≤ A1⁻¹ * A0) (by rw [← mul_add, add_comm, ← hAe, inv_mul_cancel₀ hA1.ne']);
    rw [← smul_smul, ← smul_smul, ← smul_add, ← hxe] at hc; dsimp only [smul_eq_mul] at hc; have
    hc' := (mul_le_mul_of_nonneg_left hc hA1.le).trans_eq
    (by field_simp [hA1.ne'] : _ = α1 * ψ k (u (k + 1)) (y (k + 1)) + A0 * ψ k (x k) (y (k + 1)));
    have hsp (c : ℝ) : A1 * c = A0 * c + α1 * c := (by rw [hAe]; ring); linarith [hsp (fm k (y (k
    + 1))), hsp (f xs), mul_le_mul_of_nonneg_left (adapFGMExitCond_iff.mp hex) hA1.le,
    mul_le_mul_of_nonneg_left (hya.2.2 xs hxs) hα1.le, mul_le_mul_of_nonneg_left (hya.2.2 (x k)
    (hmem k).1) hA0]
private theorem adapFGM_bound_of_err (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) (hMod
  : ∀ k, IsConvexInexactModelOn Q (δs k) (Ltrue k) q f (fm k) (ψ k)) {xs : E} (hxs : xs ∈ Q) (hR0
  : 1 / 2 * ‖x 0 - xs‖ ^ 2 ≤ R ^ 2) {B : ℝ} (herr : ∀ k, δs k * ‖x (k + 1) - y (k + 1)‖ ^ q + (f
  (x (k + 1)) - fm k (x (k + 1))) ≤ 2 * B * δs k) {N : ℕ} (hN : 1 ≤ N) : f (x N) - f xs ≤ R ^ 2 /
  A N + 2 * B * (∑ k ∈ Finset.range N, δs k * A (k + 1)) / A N := by
  obtain ⟨hmem, hA_pos, _⟩ := hTraj.mem_Q (isConvexInexactModelOn_iff.mp (hMod 0)).1.1; have htr
    := isAdapFGMTraj_iff.mp hTraj; have htel : ∀ M : ℕ, A M * (f (x M) - f xs) ≤ 1 / 2 * ‖xs - u
    0‖ ^ 2 - 1 / 2 * ‖xs - u M‖ ^ 2 + ∑ k ∈ Finset.range M, 2 * B * (δs k * A (k + 1)) := Nat.rec
    (by simp [htr.2.2.2.2.2.1]) fun n ih ↦ by
      have hm := (isConvexInexactModelOn_iff.mp (hMod n)).2.2.2.2; have hp :=
        adapFGM_potential_step hTraj (hm _ (hmem (n + 1)).2.1) (hm _ (hmem (n + 1)).1) hxs; have
        he := mul_le_mul_of_nonneg_left (herr n) (hA_pos (n + 1) (Nat.le_add_left 1 n)).le; rw
        [Finset.sum_range_succ]; linarith
  have hN_tel := htel N; rw [htr.2.2.2.1, norm_sub_rev, ← Finset.mul_sum] at hN_tel; rw [←
    add_div, le_div_iff₀ (hA_pos N hN)]; linarith [sq_nonneg ‖xs - u N‖]
/-- Time-varying potential bound on a bounded-diameter convex set $Q$ after $N \ge 1$ steps. -/
theorem adapFGM_universal_bound (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is) (hMod : ∀
  k, IsConvexInexactModelOn Q (δs k) (Ltrue k) q f (fm k) (ψ k)) {xs : E} (hxs : xs ∈ Q) (hR : 0 ≤
  R) (hR0 : 1 / 2 * ‖x 0 - xs‖ ^ 2 ≤ R ^ 2) (hDiam : ∀ a ∈ Q, ∀ b ∈ Q, 1 / 2 * ‖a - b‖ ^ 2 ≤ R ^
  2) {N : ℕ} (hN : 1 ≤ N) : f (x N) - f xs ≤ R ^ 2 / A N + 2 * (Real.sqrt 2 * R) ^ q * (∑ k ∈
  Finset.range N, δs k * A (k + 1)) / A N := by
  obtain ⟨hmem, _, _⟩ := hTraj.mem_Q (isConvexInexactModelOn_iff.mp (hMod 0)).1.1; refine
    adapFGM_bound_of_err hTraj hMod hxs hR0 (fun k ↦ ?_) hN; have hm :=
    isConvexInexactModelOn_iff.mp (hMod k); have hsq : ‖x (k + 1) - y (k + 1)‖ ^ 2 ≤ (Real.sqrt 2
    * R) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith [hDiam (x (k + 1)) (hmem (k + 1)).1 (y (k +
        1)) (hmem (k + 1)).2.1]
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) (abs_le_of_sq_le_sq' hsq (by positivity)).2
    hm.2.2.2.1.1; linarith [mul_le_mul_of_nonneg_left hrpow hm.2.1, (hm.2.2.2.2 (x (k + 1)) (hmem
    (k + 1)).1).sub_fy_le_rpow hR]
/-- Unbounded-diameter zero-degree ($q = 0$) potential bound after $N \ge 1$ steps. -/
theorem adapFGM_zero_deg_potential_bound (hTraj : IsAdapFGMTraj Q fm ψ δs 0 L0 x y u α A Ls is)
  (hMod : ∀ k, IsConvexInexactModelOn Q (δs k) (Ltrue k) 0 f (fm k) (ψ k)) {xs : E} (hxs : xs ∈ Q)
  (hR0 : 1 / 2 * ‖x 0 - xs‖ ^ 2 ≤ R ^ 2) {N : ℕ} (hN : 1 ≤ N) : f (x N) - f xs ≤ R ^ 2 / A N + 2 *
  (∑ k ∈ Finset.range N, δs k * A (k + 1)) / A N := by
  obtain ⟨hmem, _, _⟩ := hTraj.mem_Q (isConvexInexactModelOn_iff.mp (hMod 0)).1.1
  simpa only [mul_one] using adapFGM_bound_of_err (B := 1) hTraj hMod hxs hR0 (fun k ↦ by
    have hfx := ((isConvexInexactModelOn_iff.mp (hMod k)).2.2.2.2 _
      (hmem (k + 1)).1).sub_fy_le_rpow zero_le_one
    rw [Real.rpow_zero] at hfx ⊢; linarith) hN
end TimeVarying
/-! ### 3. Smooth convex convergence rate and literal-statement counterexample -/
private theorem two_mul_rpow_two (a : ℝ) : 2 * (2 : ℝ) ^ a = (2 : ℝ) ^ (a + 1) := by
  nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos, add_comm]
private theorem rpow_two_succ (a b : ℝ) (h : a = b + 1) : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ b := by
  rw [h, ← two_mul_rpow_two]
private theorem rpow_inv {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) : x ^ (a - b) = (x ^ (b - a))⁻¹ := by
  rw [← Real.rpow_neg hx, neg_sub]
section SmoothConvexFGM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {f fm : E → ℝ}
  {ψ : E → E → ℝ} {δ L q L0 R : ℝ} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} {N : ℕ}
/-- Quadratic bound $A_N \ge (N + 1)^2 / (8 \widehat{L})$ when $L_{k+1} \le 2 \widehat{L}$. -/
theorem fgm_A_ge_sq_div_eight {LHat : ℝ} (hLHat : 0 < LHat) (hN : 1 ≤ N) (hA0 : A 0 = 0) (hRec : ∀
  k < N, α (k + 1) = fgmAlpha (Ls (k + 1)) (A k) ∧ A (k + 1) = A k + α (k + 1)) (hL : ∀ k < N, 0 <
  Ls (k + 1) ∧ Ls (k + 1) ≤ 2 * LHat) : ((N : ℝ) + 1) ^ 2 / (8 * LHat) ≤ A N := by
  have hA_nn : ∀ n ≤ N, 0 ≤ A n := Nat.rec (fun _ ↦ hA0.symm ▸ le_rfl) fun m ih hn ↦ by
    have hm := Nat.lt_of_succ_le hn; rw [(hRec m hm).2, (hRec m hm).1]; exact add_nonneg (ih
      hm.le) (fgmAlpha_pos (hL m hm).1 (ih hm.le)).le
  have hsqrt : ∀ n, 1 ≤ n → n ≤ N → ((n : ℝ) + 1) / Real.sqrt (8 * LHat) ≤ Real.sqrt (A n) := by
    intro n hn1 hnN; induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have hA1 : A 1 = 1 / Ls 1 :=
          (by rw [(hRec 0 hnN).2, (hRec 0 hnN).1, hA0, zero_add, fgmAlpha_at_zero]); refine
          (Real.le_sqrt (by positivity) (hA_nn 1 hnN)).mpr ?_; have h1e : (((0 + 1 : ℕ) : ℝ) + 1)
          ^ 2 / (8 * LHat) = 1 / (2 * LHat) := (by push_cast; ring); rw [div_pow, Real.sq_sqrt
          (by positivity), hA1, h1e]; exact one_div_le_one_div_of_le (hL 0 hnN).1 (hL 0 hnN).2
      · have hmN := Nat.lt_of_succ_le hnN; have hAm := hA_nn m hmN.le; have hα : 0 < α (m + 1) :=
          (hRec m hmN).1 ▸ fgmAlpha_pos (hL m hmN).1 hAm; have hAm1 : 0 < A (m + 1) :=
          (by rw [(hRec m hmN).2]; linarith); have hquad : A (m + 1) ≤ 2 * LHat * α (m + 1) ^ 2
          := by
            have hq := fgmAlpha_quad_eq (hL m hmN).1 hAm; rw [← (hRec m hmN).1] at hq; nlinarith
              [(hRec m hmN).2, (hL m hmN).2, sq_nonneg (α (m + 1))]
        set s1 := Real.sqrt (A (m + 1)); set s0 := Real.sqrt (A m); set s8 := Real.sqrt (8 *
          LHat); have hs1 := Real.sq_sqrt hAm1.le; have hs0 := Real.sq_sqrt hAm; have hs8 : 0 < s8
          := Real.sqrt_pos.mpr (by positivity)
        have hstep_s : 1 / s8 ≤ s1 - s0 := by
          by_contra! hlt; have h1 : (s1 - s0) * s8 < 1 := (lt_div_iff₀ hs8).mp hlt; have hα_le : α
            (m + 1) ≤ 2 * s1 * (s1 - s0) := by
              nlinarith [(hRec m hmN).2, Real.sqrt_nonneg (A m), Real.sqrt_le_sqrt
                (show A m ≤ A (m + 1) by linarith [(hRec m hmN).2])]
          have h2 : α (m + 1) * s8 < 2 * s1 :=
            (by nlinarith [mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hAm1)]); nlinarith
            [mul_self_lt_mul_self (by positivity) h2, Real.sq_sqrt
            (show 0 ≤ 8 * LHat by positivity)]
        rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring, add_div]; linarith
          [ih hm_pos hmN.le]
  have hsq := mul_self_le_mul_self (by positivity) (hsqrt N hN le_rfl); rwa [← sq, ← sq, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (hA_nn N le_rfl)] at hsq
/-- Zero-degree adaptive fast gradient convergence bound. -/
theorem adapFGM_rate_zero_deg {δHat LHat : ℝ} (hTraj : IsAdapFGMTraj Q (fun _ ↦ fm) (fun _ ↦ ψ)
  (fun _ ↦ δHat) 0 L0 x y u α A Ls is) (hMod : IsConvexInexactModelOn Q δHat LHat 0 f fm ψ)
  (hL_bound : ∀ k < N, Ls (k + 1) ≤ 2 * LHat) {xs : E} (hxs : xs ∈ Q) (hR0 : 1 / 2 * ‖x 0 - xs‖ ^
  2 ≤ R ^ 2) (hN : 1 ≤ N) : f (x N) - f xs ≤ 8 * LHat * R ^ 2 / ((N : ℝ) + 1) ^ 2 + 2 * (N : ℝ) *
  δHat := by
  have hm := isConvexInexactModelOn_iff.mp hMod; have hLHat : 0 < LHat := hm.2.2.1; have hpot :=
    adapFGM_zero_deg_potential_bound hTraj (fun _ ↦ hMod) hxs hR0 hN; obtain ⟨_, hA_pos, hL_pos⟩
    := hTraj.mem_Q hm.1.1; have hAN_pos : 0 < A N := hA_pos N hN; have htr := isAdapFGMTraj_iff.mp
    hTraj; have hAN_ge := fgm_A_ge_sq_div_eight hLHat hN htr.2.2.2.2.2.1 (fun k _ ↦
    ⟨(htr.2.2.2.2.2.2.2 k).2.1, (htr.2.2.2.2.2.2.2 k).2.2.1⟩) (fun k hk ↦ ⟨hL_pos (k + 1),
    hL_bound k hk⟩); have hterm1 := (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
    hAN_ge).trans_eq (by field_simp [hLHat.ne'] : _ = 8 * LHat * R ^ 2 / ((N : ℝ) + 1) ^ 2); have
    hsum_le : ∑ k ∈ Finset.range N, δHat * A (k + 1) ≤ (N : ℝ) * (δHat * A N) :=
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hTraj.A_mono (Nat.succ_le_of_lt
    (Finset.mem_range.mp hk))) hm.2.1).trans_eq (by simp); linarith [(div_le_iff₀ hAN_pos).mpr
    (show 2 * ∑ k ∈ Finset.range N, δHat * A (k + 1) ≤ 2 * (N : ℝ) * δHat * A N by linarith)]
/-- Counterexample showing raw $(\delta, q)$ exit fails when $R$ bounds only $\|x_0 - x_*\|$. -/
theorem counterexample_theo_Adaptive_FGM_literal :
    let Q : Set ℝ := Icc 0 1; let f : ℝ → ℝ := fun x ↦ 9 * x
    let g := fun y : ℝ ↦ if y = 0 then (-1 : ℝ) else 9
    let ψ : ℝ → ℝ → ℝ := fun x y ↦ ⟪g y, x - y⟫_ℝ
    ∃ (x y u : ℕ → ℝ) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ), IsConvexInexactModelOn Q 10 1 1 f f ψ ∧
      0 ∈ Q ∧ IsMinOn f Q 0 ∧ 1 / 2 * ‖x 0 - (0 : ℝ)‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 ∧
      IsAdapFGMTraj Q (fun _ ↦ f) (fun _ ↦ ψ) (fun _ ↦ 10) 1 1 x y u α A Ls is ∧
      IsMinimalFGMLineSearch Q (fun _ ↦ f) (fun _ ↦ ψ) (fun _ ↦ 10) 1 x u A Ls is ∧
      8 * (1 : ℝ) * (1 / 100 : ℝ) ^ 2 / ((1 : ℝ) + 1) ^ 2 + 2 * (2 * Real.sqrt 2 *
        (1 / 100 : ℝ)) ^ (1 : ℝ) / (1 : ℝ) ^ (3 * (1 : ℝ) / 2 - 1) * 10 < f (x 1) - f 0 := by
  dsimp only; set Q : Set ℝ := Icc 0 1; set f : ℝ → ℝ := fun x ↦ 9 * x; set g : ℝ → ℝ := fun y ↦
    if y = 0 then -1 else 9; set ψ : ℝ → ℝ → ℝ := fun x y ↦ ⟪g y, x - y⟫_ℝ
  have hMod : IsConvexInexactModelOn Q 10 1 1 f f ψ :=
    isConvexInexactOracleOn_iff_isConvexInexactModelOn.mp <| isConvexInexactOracleOn_iff.mpr
      ⟨(convexOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 9), by norm_num, zero_lt_one,
        ⟨by norm_num, by norm_num⟩, fun y _ ↦ ⟨fun z hz ↦ by
          simp only [f, g, RCLike.inner_apply, conj_trivial]; split_ifs <;> linarith [hz.1],
        fun z hz ↦ by
          rw [Real.norm_eq_abs, Real.rpow_one]; simp only [f, g, RCLike.inner_apply, conj_trivial]
          split_ifs with h0
          · rw [h0, sub_zero, abs_of_nonneg hz.1]; nlinarith [sq_nonneg z]
          · nlinarith [abs_nonneg (z - y), sq_nonneg |z - y|]⟩⟩
  have h0_mem : (0 : ℝ) ∈ Q := ⟨le_rfl, zero_le_one⟩; obtain ⟨x, y, u, α, A, Ls, is, hx0, hTraj,
    hMin⟩ := exists_adapFGMTraj ⟨0, h0_mem⟩ isCompact_Icc h0_mem zero_lt_one (fun _ ↦ hMod) fun _
    y _ ↦ ((innerSL ℝ (g y)).continuous.comp (continuous_id.sub continuous_const)).continuousOn;
    obtain ⟨_, _, _, hu0, _, hA0, hL0, hst⟩ := isAdapFGMTraj_iff.mp hTraj; obtain ⟨hL1, hα1e,
    hA1e, hy1e, hu1Q, hu1m, hx1e, _⟩ := hst 0
  have his0 : is 0 = 0 := by
    by_contra hne; obtain ⟨uc, huc, _, hnot⟩ := isMinimalFGMLineSearch_iff.mp hMin 0 0 (by omega);
      have hh : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * 1 = 1 / 2 := (by norm_num); have huce : (1 / (1 /
      2) : ℝ)⁻¹ * (1 / (1 / 2) * uc) = uc := (by ring); rw [hL0, hA0, hu0, hx0, hh,
      fgmAlpha_at_zero] at hnot; simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hnot; rw
      [huce] at hnot; apply hnot; rw [adapFGMExitCond_iff, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg huc.1, Real.rpow_one]; simp only [f, ψ, g, ite_true, sub_zero,
      RCLike.inner_apply, conj_trivial, mul_zero]; nlinarith [sq_nonneg uc]
  have hα1 : α 1 = 2 := (by rw [hα1e, hL1, his0, hL0, hA0, fgmAlpha_at_zero]; norm_num)
  have hu1 : u 1 = 1 := by
    have hm1 := hu1m (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Q); have hy1 : y 1 = 0 :=
      (by rw [hy1e, hu0, hx0]; simp); rw [hα1, hy1, hu0, hx0] at hm1; change 2 * ψ (u 1) 0 + 1 / 2
      * ‖u 1 - 0‖ ^ 2 ≤ 2 * ψ 1 0 + 1 / 2 * ‖(1 : ℝ) - 0‖ ^ 2 at hm1; simp only [ψ, g, ite_true,
      sub_zero, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at hm1; nlinarith
      [hu1Q.1, hu1Q.2]
  have hx1 : x 1 = 1 := (by rw [hx1e, hA1e, hA0, hα1, hu1]; norm_num [smul_eq_mul]); refine ⟨x, y,
    u, α, A, Ls, is, hMod, h0_mem, fun z hz ↦ (by change 9 * 0 ≤ 9 * z; linarith [hz.1]),
    (by simp [hx0]), hTraj, hMin, ?_⟩; rw [Real.rpow_one, Real.one_rpow]; have hs2 : Real.sqrt 2 ≤
    2 := Real.sqrt_le_iff.mpr ⟨(by norm_num), (by norm_num)⟩; have hfx1 : f (x 1) - f 0 = 9 :=
    (by simp [f, hx1]); linarith
/-- Optimal Young-reduction parameter $\rho^*$ for horizon $N$. -/
def fgmOptimalRho (δ q R : ℝ) (N : ℕ) : ℝ := (2 * Real.sqrt 2 * R) ^ (q - 2) * ((N : ℝ) * ((N : ℝ)
  + 1) ^ 2) ^ ((2 - q) / 2) * δ
theorem fgmOptimalRho_def : fgmOptimalRho = fun δ q R (N : ℕ) ↦ (2 * Real.sqrt 2 * R) ^ (q - 2) *
  ((N : ℝ) * ((N : ℝ) + 1) ^ 2) ^ ((2 - q) / 2) * δ := by rfl
@[simp, grind =] theorem fgmOptimalRho_apply (δ q R : ℝ) (N : ℕ) : fgmOptimalRho δ q R N = (2 *
  Real.sqrt 2 * R) ^ (q - 2) * ((N : ℝ) * ((N : ℝ) + 1) ^ 2) ^ ((2 - q) / 2) * δ := by rfl
/-- Algebraic evaluation and upper bound for $\varphi_1(\rho^*)$. -/
theorem fgm_phi1_bound (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2) (hR : 0 < R) (hN : 1 ≤ N) : 8 * q * R
  ^ 2 / ((N : ℝ) + 1) ^ 2 * fgmOptimalRho δ q R N + 2 * (N : ℝ) * reducedDelta δ q (fgmOptimalRho
  δ q R N) ≤ 2 * (2 * Real.sqrt 2 * R) ^ q / (N : ℝ) ^ (3 * q / 2 - 1) * δ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)); have hN1 : (0 : ℝ) <
    (N : ℝ) + 1 := (by linarith); have h2q : 0 < 2 - q := sub_pos.mpr hq.2; rcases eq_or_lt_of_le
    hδ with rfl | hδp
  · rw [fgmOptimalRho_apply, mul_zero, reducedDelta_def, Real.zero_rpow (div_pos zero_lt_two
      h2q).ne']; simp
  · set a : ℝ := 2 * Real.sqrt 2 * R; have hap : 0 < a := (by positivity); have ha2 : a ^ 2 = 8 *
      R ^ 2 := (by simp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring); set M :
      ℝ := (N : ℝ) * ((N : ℝ) + 1) ^ 2; have hMp : 0 < M := (by positivity); set S : ℝ := a ^ q *
      (N : ℝ) / M ^ (q / 2) * δ
    have ht1 : 8 * q * R ^ 2 / ((N : ℝ) + 1) ^ 2 * fgmOptimalRho δ q R N = q * S := by
      have hapr : a ^ 2 * a ^ (q - 2) = a ^ q :=
        (by rw [← Real.rpow_natCast a 2, ← Real.rpow_add hap]; congr 1; push_cast; ring); have hMd
        : M ^ ((2 - q) / 2) / M = 1 / M ^ (q / 2) :=
        (by rw [← Real.rpow_sub_one hMp.ne', one_div, ← Real.rpow_neg hMp.le]; congr 1; ring);
        have h0 : 8 * q * R ^ 2 / ((N : ℝ) + 1) ^ 2 * fgmOptimalRho δ q R N = q * (a ^ 2 * a ^ (q
        - 2)) * ((N : ℝ) * (M ^ ((2 - q) / 2) / M)) * δ :=
        (by rw [fgmOptimalRho_apply, ha2]; simp only [a, M]; field_simp [hNp.ne', hN1.ne']); rw
        [h0, hapr, hMd]; simp only [S]; ring
    have ht2 : 2 * (N : ℝ) * reducedDelta δ q (fgmOptimalRho δ q R N) = (2 - q) * S := by
      have hρp : fgmOptimalRho δ q R N ^ (q / (2 - q)) = a ^ (-q) * M ^ (q / 2) * δ ^ (q / (2 -
        q)) := by
        rw [fgmOptimalRho_apply, Real.mul_rpow (by positivity) hδp.le,
          Real.mul_rpow (Real.rpow_nonneg hap.le _) (Real.rpow_nonneg hMp.le _),
          ← Real.rpow_mul hap.le, ← Real.rpow_mul hMp.le,
          show (q - 2) * (q / (2 - q)) = -q by field_simp [h2q.ne']; ring,
          show (2 - q) / 2 * (q / (2 - q)) = q / 2 by field_simp [h2q.ne']]
      have h21 : 2 / (2 - q) = 1 + q / (2 - q) := (by field_simp [h2q.ne']; ring); have hδe : δ ^
        (2 / (2 - q)) = δ * δ ^ (q / (2 - q)) := (by rw [h21, Real.rpow_add hδp, Real.rpow_one]);
        rw [reducedDelta_def, hρp, hδe, Real.rpow_neg hap.le]; simp only [S]; field_simp
        [(Real.rpow_pos_of_pos hap q).ne', (Real.rpow_pos_of_pos hMp (q / 2)).ne',
        (Real.rpow_pos_of_pos hδp (q / (2 - q))).ne']
    have hS : q * S + (2 - q) * S = 2 * a ^ q * δ * ((N : ℝ) / M ^ (q / 2)) :=
      (by simp only [S]; ring); rw [ht1, ht2, hS]; have h3q : 3 * q / 2 = ((3 : ℕ) : ℝ) * (q / 2)
      := (by push_cast; ring); have hMg : (N : ℝ) ^ (3 * q / 2) ≤ M ^ (q / 2) := by
        rw [h3q, Real.rpow_mul hNp.le, Real.rpow_natCast]; exact Real.rpow_le_rpow (by positivity)
          (by simp only [M]; nlinarith [sq_nonneg (N : ℝ)]) (by linarith [hq.1])
    have hdN : (N : ℝ) / (N : ℝ) ^ (3 * q / 2) = 1 / (N : ℝ) ^ (3 * q / 2 - 1) :=
      (by nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_sub hNp, one_div, rpow_inv hNp.le]);
      have hle := div_le_div_of_nonneg_left hNp.le (Real.rpow_pos_of_pos hNp _) hMg; exact
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by rw [hdN]; ring)
/-- Reduction of a convex $(\delta, L, q)$-model at `fgmOptimalRho` to degree $0$. -/
theorem IsConvexInexactModelOn.to_zero_deg_optimalRho (hMod : IsConvexInexactModelOn Q δ L q f fm
  ψ) (hR : 0 < R) (hN : 1 ≤ N) : IsConvexInexactModelOn Q (reducedDelta δ q (fgmOptimalRho δ q R
  N)) (reducedLip L q (fgmOptimalRho δ q R N)) 0 f fm ψ := by
  have hm := isConvexInexactModelOn_iff.mp hMod; rcases eq_or_lt_of_le hm.2.1 with hδ0 | hδ_pos
  · subst hδ0; have h2q : 0 < 2 - q := sub_pos.mpr hm.2.2.2.1.2
    rw [show reducedDelta 0 q (fgmOptimalRho 0 q R N) = 0 by
        rw [reducedDelta_def, Real.zero_rpow (div_pos zero_lt_two h2q).ne']; ring,
      show reducedLip L q (fgmOptimalRho 0 q R N) = L by
        rw [reducedLip_def, fgmOptimalRho_apply]; ring, isConvexInexactModelOn_iff]
    refine ⟨hm.1, le_rfl, hm.2.2.1, ⟨le_rfl, zero_lt_two⟩, fun y hy ↦ ?_⟩; obtain ⟨hc, hin, hlo⟩
      := isConvexInexactModelAt_iff.mp (hm.2.2.2.2 y hy); obtain ⟨_, _, _, _, hψc, hψ0, hup⟩ :=
      isInexactModelAt_iff.mp hin; rw [isConvexInexactModelAt_iff, isInexactModelAt_iff]
    exact ⟨hc, ⟨le_rfl, hm.2.2.1, ⟨le_rfl, zero_lt_two⟩, hy, hψc, hψ0,
      fun x hx ↦ by linarith [hup x hx]⟩, hlo⟩
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)); exact
      hMod.to_zero_deg (by rw [fgmOptimalRho_apply]; positivity)
/-- Smooth convex convergence rate under the reduced $(\widehat{\delta}(\rho^*), 0)$ exit test. -/
theorem theo_Adaptive_FGM_reduced (hMod : IsConvexInexactModelOn Q δ L q f fm ψ) (hR : 0 < R) (hN
  : 1 ≤ N) (hTraj : IsAdapFGMTraj Q (fun _ ↦ fm) (fun _ ↦ ψ) (fun _ ↦ reducedDelta δ q
  (fgmOptimalRho δ q R N)) 0 L0 x y u α A Ls is) (hMin : IsMinimalFGMLineSearch Q (fun _ ↦ fm)
  (fun _ ↦ ψ) (fun _ ↦ reducedDelta δ q (fgmOptimalRho δ q R N)) 0 x u A Ls is) (hL0 : L0 ≤ 2 *
  reducedLip L q (fgmOptimalRho δ q R N)) {xs : E} (hxs : xs ∈ Q) (hR0 : 1 / 2 * ‖x 0 - xs‖ ^ 2 ≤
  R ^ 2) : f (x N) - f xs ≤ 8 * L * R ^ 2 / ((N : ℝ) + 1) ^ 2 + 2 * (2 * Real.sqrt 2 * R) ^ q / (N
  : ℝ) ^ (3 * q / 2 - 1) * δ := by
  have hm := isConvexInexactModelOn_iff.mp hMod; have hMod0 := hMod.to_zero_deg_optimalRho hR hN;
    have hL_le := hMin.Lseq_le_two_mul hTraj hL0 (fun _ ↦ hMod0); have hzero :=
    adapFGM_rate_zero_deg hTraj hMod0 (fun k _ ↦ hL_le (k + 1)) hxs hR0 hN; rw [reducedLip_def,
    mul_add, add_mul, add_div] at hzero; have h1 : 8 * (q * fgmOptimalRho δ q R N) * R ^ 2 / ((N :
    ℝ) + 1) ^ 2 = 8 * q * R ^ 2 / ((N : ℝ) + 1) ^ 2 * fgmOptimalRho δ q R N := (by ring); linarith
    [fgm_phi1_bound hm.2.1 hm.2.2.2.1 hR hN]
end SmoothConvexFGM
/-! ### 4. Smooth strongly convex case and restarts -/
/-- Inner iteration count $N = \lceil 4 \sqrt{L / \mu} \rceil$ per restart epoch. -/
def fgmRestartInnerSteps (L μ : ℝ) : ℕ := Nat.ceil (4 * Real.sqrt (L / μ))
theorem fgmRestartInnerSteps_def : fgmRestartInnerSteps = fun L μ ↦ Nat.ceil (4 * Real.sqrt (L /
  μ)) := by rfl
@[simp, grind =] theorem fgmRestartInnerSteps_apply (L μ : ℝ) : fgmRestartInnerSteps L μ =
  Nat.ceil (4 * Real.sqrt (L / μ)) := by rfl
/-- Positivity of `fgmRestartInnerSteps L μ` when $L > 0$ and $\mu > 0$. -/
theorem fgmRestartInnerSteps_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) : 0 < fgmRestartInnerSteps L
  μ := by
  rw [fgmRestartInnerSteps_apply, Nat.ceil_pos]; have := div_pos hL hμ; positivity
section RestartSeqDef
variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
/-- Reduced zero-degree trajectory run with minimal backtracking at parameter $\rho$. -/
def IsReducedAdapFGMRun (Q : Set E) (fm : E → ℝ) (ψ : E → E → ℝ) (δ L q ρ L0 : ℝ) (x y u : ℕ → E)
  (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : Prop := L0 ≤ 2 * reducedLip L q ρ ∧ IsAdapFGMTraj Q (fun _ ↦ fm)
  (fun _ ↦ ψ) (fun _ ↦ reducedDelta δ q ρ) 0 L0 x y u α A Ls is ∧ IsMinimalFGMLineSearch Q (fun _
  ↦ fm) (fun _ ↦ ψ) (fun _ ↦ reducedDelta δ q ρ) 0 x u A Ls is
theorem isReducedAdapFGMRun_def (Q : Set E) (fm : E → ℝ) (ψ : E → E → ℝ) (δ L q ρ L0 : ℝ) (x y u :
  ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : IsReducedAdapFGMRun Q fm ψ δ L q ρ L0 x y u α A Ls is =
  (L0 ≤ 2 * reducedLip L q ρ ∧ IsAdapFGMTraj Q (fun _ ↦ fm) (fun _ ↦ ψ) (fun _ ↦ reducedDelta δ q
  ρ) 0 L0 x y u α A Ls is ∧ IsMinimalFGMLineSearch Q (fun _ ↦ fm) (fun _ ↦ ψ) (fun _ ↦
  reducedDelta δ q ρ) 0 x u A Ls is) := by rfl
@[simp, grind =] theorem isReducedAdapFGMRun_iff {Q : Set E} {fm : E → ℝ} {ψ : E → E → ℝ} {δ L q ρ
  L0 : ℝ} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} : IsReducedAdapFGMRun Q fm ψ δ L q ρ L0 x
  y u α A Ls is ↔ L0 ≤ 2 * reducedLip L q ρ ∧ IsAdapFGMTraj Q (fun _ ↦ fm) (fun _ ↦ ψ) (fun _ ↦
  reducedDelta δ q ρ) 0 L0 x y u α A Ls is ∧ IsMinimalFGMLineSearch Q (fun _ ↦ fm) (fun _ ↦ ψ)
  (fun _ ↦ reducedDelta δ q ρ) 0 x u A Ls is := by rfl
end RestartSeqDef
section StronglyConvexRestarts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {f fm : E → ℝ}
  {ψ : E → E → ℝ} {δ L μ q L0 r : ℝ} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} {N : ℕ}
/-- Single-epoch objective bound when $\|x_0 - x_*\| \le r$ ($r > 0$), tuned at $r / \sqrt{2}$. -/
theorem adapFGM_stronglyConvex_epoch_bound (hMod : IsConvexInexactModelOn Q δ L q f fm ψ) (hr : 0
  < r) (hN : 1 ≤ N) (hRun : IsReducedAdapFGMRun Q fm ψ δ L q (fgmOptimalRho δ q (r / Real.sqrt 2)
  N) L0 x y u α A Ls is) {xs : E} (hxs : xs ∈ Q) (hx0_r : ‖x 0 - xs‖ ≤ r) : f (x N) - f xs ≤ 4 * L
  * ‖x 0 - xs‖ ^ 2 / ((N : ℝ) + 1) ^ 2 + 2 * (2 * r) ^ q / (N : ℝ) ^ (3 * q / 2 - 1) * δ ∧ f (x N)
  - f xs ≤ 4 * L * ‖x 0 - xs‖ ^ 2 / (N : ℝ) ^ 2 + (2 : ℝ) ^ (q + 1) * r ^ q / (N : ℝ) ^ (3 * q / 2
  - 1) * δ := by
  obtain ⟨hL0, hTraj, hMin⟩ := isReducedAdapFGMRun_iff.mp hRun; have hm :=
    isConvexInexactModelOn_iff.mp hMod; set R_r := r / Real.sqrt 2; have hRr_pos : 0 < R_r :=
    (by positivity); set ρStar := fgmOptimalRho δ q R_r N; have hMod0 :=
    hMod.to_zero_deg_optimalRho hRr_pos hN; have hL_le := hMin.Lseq_le_two_mul hTraj hL0 (fun _ ↦
    hMod0); have hR0_eq : 1 / 2 * ‖x 0 - xs‖ ^ 2 ≤ (‖x 0 - xs‖ / Real.sqrt 2) ^ 2 :=
    (by rw [div_pow, Real.sq_sqrt zero_le_two]; linarith); have hzero := adapFGM_rate_zero_deg
    hTraj hMod0 (fun k _ ↦ hL_le (k + 1)) hxs hR0_eq hN; rw [div_pow, Real.sq_sqrt zero_le_two]
    at hzero; have hρ_nn : 0 ≤ ρStar :=
    (by simp only [ρStar, fgmOptimalRho_apply]; have := hm.2.1; positivity); have hRr2 : 2 * R_r ^
    2 = r ^ 2 := (by simp only [R_r]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring); have hnsq :
    ‖x 0 - xs‖ ^ 2 ≤ 2 * R_r ^ 2 := hRr2.symm ▸ pow_le_pow_left₀ (norm_nonneg _) hx0_r 2; set D :=
    ((N : ℝ) + 1) ^ 2; have hqp := mul_nonneg hm.2.2.2.1.1 hρ_nn; have hnum : 8 * reducedLip L q
    ρStar * (‖x 0 - xs‖ ^ 2 / 2) ≤ 4 * L * ‖x 0 - xs‖ ^ 2 + 8 * q * R_r ^ 2 * ρStar :=
    (by rw [reducedLip_def]; linarith [mul_le_mul_of_nonneg_left hnsq hqp]); have hstep1 :=
    (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ D)).trans_eq
    (by ring : (_ + _) / D = 4 * L * ‖x 0 - xs‖ ^ 2 / D + 8 * q * R_r ^ 2 / D * ρStar); have hphi
    := fgm_phi1_bound hm.2.1 hm.2.2.2.1 hRr_pos hN; rw
    [show 2 * Real.sqrt 2 * R_r = 2 * r by simp only [R_r]; field_simp] at hphi; have hb1 : f (x
    N) - f xs ≤ 4 * L * ‖x 0 - xs‖ ^ 2 / D + 2 * (2 * r) ^ q / (N : ℝ) ^ (3 * q / 2 - 1) * δ :=
    (by linarith); refine ⟨hb1, hb1.trans ?_⟩; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (by omega)); have ht1 := div_le_div_of_nonneg_left
    (show 0 ≤ 4 * L * ‖x 0 - xs‖ ^ 2 by have := hm.2.2.1; positivity) (sq_pos_of_pos hN_pos)
    (pow_le_pow_left₀ hN_pos.le (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith) 2); have h2r : 2 * (2 *
    r) ^ q = (2 : ℝ) ^ (q + 1) * r ^ q :=
    (by rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc, two_mul_rpow_two]); rw [← h2r]; linarith
/-- Squared-distance contraction after $N$ iterations for a $\mu$-strongly convex function $f$. -/
theorem adapFGM_norm_sq_contraction (hf_sc : StrongConvexOn Q μ f) (hμ : 0 < μ) (hMod :
  IsConvexInexactModelOn Q δ L q f fm ψ) (hr : 0 < r) (hN : 1 ≤ N) (hRun : IsReducedAdapFGMRun Q
  fm ψ δ L q (fgmOptimalRho δ q (r / Real.sqrt 2) N) L0 x y u α A Ls is) {xs : E} (hxs : xs ∈ Q)
  (hMinStar : IsMinOn f Q xs) (hx0_r : ‖x 0 - xs‖ ≤ r) : ‖x N - xs‖ ^ 2 ≤ 8 * L * ‖x 0 - xs‖ ^ 2 /
  (μ * (N : ℝ) ^ 2) + (2 : ℝ) ^ (q + 2) * r ^ q / (μ * (N : ℝ) ^ (3 * q / 2 - 1)) * δ := by
  have hsc := add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn hf_sc hxs hMinStar
    (((isReducedAdapFGMRun_iff.mp hRun).2.1.mem_Q hf_sc.1).1 N).1; have hepoch :=
    (adapFGM_stronglyConvex_epoch_bound hMod hr hN hRun hxs hx0_r).2; set E1 := (N : ℝ) ^ (3 * q /
    2 - 1); have hμx : μ / 2 * ‖x N - xs‖ ^ 2 ≤ 4 * L * ‖x 0 - xs‖ ^ 2 / (N : ℝ) ^ 2 + (2 : ℝ) ^
    (q + 1) * r ^ q / E1 * δ := (by linarith); have hmul := mul_le_mul_of_nonneg_left hμx
    (by positivity : 0 ≤ 2 / μ); have h1 : 2 / μ * (μ / 2 * ‖x N - xs‖ ^ 2) = ‖x N - xs‖ ^ 2 :=
    (by field_simp [hμ.ne']); have h2 : 2 / μ * (4 * L * ‖x 0 - xs‖ ^ 2 / (N : ℝ) ^ 2 + (2 : ℝ) ^
    (q + 1) * r ^ q / E1 * δ) = 8 * L * ‖x 0 - xs‖ ^ 2 / (μ * (N : ℝ) ^ 2) + (2 : ℝ) ^ (q + 2) * r
    ^ q / (μ * E1) * δ := (by rw [rpow_two_succ (q + 2) (q + 1) (by ring)]; ring); linarith
/-- Outer ceiling underestimates $N^{1 - 3q/2}$ and violates the half-accuracy equation. -/
theorem counterexample_subsect_5_2_ceiling :
    let L := (2601 / 1600 : ℝ); let μ := (1 : ℝ); let q := (2 / 9 : ℝ); let r := (1 : ℝ)
    let ε := (1 : ℝ); let δ_lit := μ * ε / ((2 : ℝ) ^ (q + 4) * r ^ q) *
      (Nat.ceil ((4 * Real.sqrt (L / μ)) ^ (3 * q / 2 - 1)) : ℝ)
    0 < μ ∧ μ < L ∧ q ∈ Ico (0 : ℝ) 2 ∧ (Nat.ceil ((4 * Real.sqrt (L / μ)) ^ (1 - 3 * q / 2)) : ℝ)
      < (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) ∧ (2 : ℝ) ^ (q + 3) * r ^ q / μ *
        (Nat.ceil ((4 * Real.sqrt (L / μ)) ^ (1 - 3 * q / 2)) : ℝ) * δ_lit ≠ ε / 2 := by
  dsimp only; have hcube (v : ℝ) (hv : 0 ≤ v) : (v ^ (2 / 3 : ℝ)) ^ 3 = v ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hv,
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hs0 : Real.sqrt (2601 / 1600) = 51 / 40 :=
    (by rw [show (2601 / 1600 : ℝ) = (51 / 40) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]); have
    hsqrt : 4 * Real.sqrt ((2601 / 1600 : ℝ) / 1) = 51 / 10 := (by rw [div_one, hs0]; norm_num);
    have hN : fgmRestartInnerSteps (2601 / 1600) 1 = 6 := (Nat.ceil_eq_iff (by omega)).mpr
    ⟨(by rw [hsqrt]; norm_num), (by rw [hsqrt]; norm_num)⟩; have hc3 : Nat.ceil ((51 / 10 : ℝ) ^
    (2 / 3 : ℝ)) = 3 := (Nat.ceil_eq_iff (by omega)).mpr ⟨lt_of_pow_lt_pow_left₀ (n := 3)
    (by positivity) (by rw [hcube _ (by norm_num)]; norm_num), le_of_pow_le_pow_left₀ (n := 3)
    (by omega) (by positivity) (by rw [hcube _ (by norm_num)]; norm_num)⟩
  have hc1 : Nat.ceil ((51 / 10 : ℝ) ^ (-2 / 3 : ℝ)) = 1 := (Nat.ceil_eq_iff (by omega)).mpr
    ⟨(by push_cast; positivity),
      (by push_cast; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))⟩
  have he1 : (1 : ℝ) - 3 * (2 / 9 : ℝ) / 2 = 2 / 3 := (by norm_num); have he2 : 3 * (2 / 9 : ℝ) /
    2 - 1 = -2 / 3 := (by norm_num); refine
    ⟨(by norm_num), (by norm_num), ⟨(by norm_num), (by norm_num)⟩, ?_, ?_⟩
  · rw [hsqrt, he1, hc3, hN, Nat.cast_ofNat]; exact lt_of_pow_lt_pow_left₀ (n := 3)
      (by positivity) (by rw [hcube _ (by norm_num)]; norm_num)
  · rw [hsqrt, he1, he2, hc3, hc1, Real.one_rpow, rpow_two_succ (2 / 9 + 4) (2 / 9 + 3) (by ring)]
    push_cast; field_simp [(Real.rpow_pos_of_pos two_pos (2 / 9 + 3 : ℝ)).ne']; norm_num
/-- Repaired single-epoch contraction with $N = \mathrm{fgmRestartInnerSteps}\;L\;\mu$. -/
theorem adapFGM_restart_one_epoch (hf_sc : StrongConvexOn Q μ f) (hμ : 0 < μ) (hMod :
  IsConvexInexactModelOn Q δ L q f fm ψ) (hr : 0 < r) (hRun : IsReducedAdapFGMRun Q fm ψ δ L q
  (fgmOptimalRho δ q (r / Real.sqrt 2) (fgmRestartInnerSteps L μ)) L0 x y u α A Ls is) {xs : E}
  (hxs : xs ∈ Q) (hMinStar : IsMinOn f Q xs) (hx0_r : ‖x 0 - xs‖ ≤ r) : ‖x (fgmRestartInnerSteps L
  μ) - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 / 2 + (2 : ℝ) ^ (q + 2) * r ^ q / μ * (fgmRestartInnerSteps L μ :
  ℝ) ^ (1 - 3 * q / 2) * δ := by
  set N1 := fgmRestartInnerSteps L μ; have hL : 0 < L := (isConvexInexactModelOn_iff.mp
    hMod).2.2.1; have hN_pos : 0 < N1 := fgmRestartInnerSteps_pos hL hμ; have hcont :=
    adapFGM_norm_sq_contraction hf_sc hμ hMod hr hN_pos hRun hxs hMinStar hx0_r
  have hhalf : 8 * L / (μ * (N1 : ℝ) ^ 2) ≤ 1 / 2 := by
    have hceil : 4 * Real.sqrt (L / μ) ≤ (N1 : ℝ) := Nat.le_ceil _; have hsq :=
      mul_self_le_mul_self (by positivity) hceil; rw [← sq, ← sq, mul_pow, Real.sq_sqrt
      (div_nonneg hL.le hμ.le)] at hsq; have hN_rpos : (0 : ℝ) < N1 := Nat.cast_pos.mpr hN_pos; rw
      [div_le_iff₀ (by positivity)]; have hcancel : μ * (4 ^ 2 * (L / μ)) = 16 * L :=
      (by field_simp [hμ.ne']; ring); linarith [mul_le_mul_of_nonneg_left hsq hμ.le]
  have ht1 : 8 * L * ‖x 0 - xs‖ ^ 2 / (μ * (N1 : ℝ) ^ 2) ≤ ‖x 0 - xs‖ ^ 2 / 2 :=
    (by rw [mul_div_right_comm]; nlinarith [sq_nonneg ‖x 0 - xs‖]); rw [rpow_inv (Nat.cast_nonneg
    N1) 1 (3 * q / 2)]; have heq : (2 : ℝ) ^ (q + 2) * r ^ q / (μ * (N1 : ℝ) ^ (3 * q / 2 - 1)) *
    δ = (2 : ℝ) ^ (q + 2) * r ^ q / μ * ((N1 : ℝ) ^ (3 * q / 2 - 1))⁻¹ * δ := (by ring); linarith
/-- Multi-epoch restart contraction across $p$ epochs, preserving $\|x^{(p)} - x_*\| \le r$. -/
theorem adapFGM_restarts_bound {x0 xs : E} {xEp : ℕ → E} {p : ℕ} (hf_sc : StrongConvexOn Q μ f)
  (hμ : 0 < μ) (hMod : IsConvexInexactModelOn Q δ L q f fm ψ) (hr : 0 < r) (hx0 : xEp 0 = x0) (hEp
  : ∀ m < p, ∃ (L0 : ℝ) (x y u : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ), x 0 = xEp m ∧ xEp (m + 1) =
  x (fgmRestartInnerSteps L μ) ∧ IsReducedAdapFGMRun Q fm ψ δ L q (fgmOptimalRho δ q (r /
  Real.sqrt 2) (fgmRestartInnerSteps L μ)) L0 x y u α A Ls is) (hxs : xs ∈ Q) (hMinStar : IsMinOn
  f Q xs) (hx0_r : ‖x0 - xs‖ ≤ r) (hδ_r : (2 : ℝ) ^ (q + 3) * r ^ q / μ * (fgmRestartInnerSteps L
  μ : ℝ) ^ (1 - 3 * q / 2) * δ ≤ r ^ 2) : ‖xEp p - xs‖ ≤ r ∧ ‖xEp p - xs‖ ^ 2 ≤ ‖x0 - xs‖ ^ 2 / (2
  : ℝ) ^ p + (2 : ℝ) ^ (q + 3) * r ^ q / μ * (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) * δ
  ∧ (0 < δ → ‖xEp p - xs‖ ^ 2 < ‖x0 - xs‖ ^ 2 / (2 : ℝ) ^ p + (2 : ℝ) ^ (q + 3) * r ^ q / μ *
  (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) * δ) := by
  set N1 := fgmRestartInnerSteps L μ; have hm := isConvexInexactModelOn_iff.mp hMod; set C := (2 :
    ℝ) ^ (q + 2) * r ^ q / μ * (N1 : ℝ) ^ (1 - 3 * q / 2) * δ; have h2C : 2 * C = (2 : ℝ) ^ (q +
    3) * r ^ q / μ * (N1 : ℝ) ^ (1 - 3 * q / 2) * δ :=
    (by simp only [C]; rw [rpow_two_succ (q + 3) (q + 2) (by ring)]; ring); have hC_nn : 0 ≤ C :=
    (by simp only [C]; have := hm.2.1; positivity)
  have hexact : ∀ m ≤ p, ‖xEp m - xs‖ ≤ r ∧ ‖xEp m - xs‖ ^ 2 ≤ ‖x0 - xs‖ ^ 2 / (2 : ℝ) ^ m + 2 * C
    * (1 - 1 / (2 : ℝ) ^ m) := by
    intro m hmp; induction m with
    | zero => rw [hx0]; simp [hx0_r]
    | succ k ih =>
      obtain ⟨L0', xk, yk, uk, αk, Ak, Lk, ik, hx_i, hx_o, hRun⟩ := hEp k (Nat.lt_of_succ_le hmp);
        have ihk := ih (Nat.le_of_succ_le hmp); have hone := adapFGM_restart_one_epoch hf_sc hμ
        hMod hr hRun hxs hMinStar (hx_i.symm ▸ ihk.1); rw [hx_i, ← hx_o] at hone; have halg : (‖x0
        - xs‖ ^ 2 / (2 : ℝ) ^ k + 2 * C * (1 - 1 / (2 : ℝ) ^ k)) / 2 + C = ‖x0 - xs‖ ^ 2 / (2 : ℝ)
        ^ (k + 1) + 2 * C * (1 - 1 / (2 : ℝ) ^ (k + 1)) :=
        (by rw [pow_succ 2 k]; field_simp; ring); have hsq_r : ‖xEp (k + 1) - xs‖ ^ 2 ≤ r ^ 2 :=
        (by linarith [pow_le_pow_left₀ (norm_nonneg _) ihk.1 2, h2C, hδ_r])
      exact ⟨(abs_le_of_sq_le_sq' hsq_r hr.le).2, by linarith [ihk.2]⟩
  have hp_ex := hexact p le_rfl; have hinv_pos : 0 < 1 / (2 : ℝ) ^ p := (by positivity); refine
    ⟨hp_ex.1, (by rw [← h2C]; nlinarith [hp_ex.2]), fun hδ_pos ↦ ?_⟩; rw [← h2C]; have hN_pos : (0
    : ℝ) < N1 := Nat.cast_pos.mpr (fgmRestartInnerSteps_pos hm.2.2.1 hμ); have hC_pos : 0 < C :=
    (by simp only [C]; positivity); nlinarith [hp_ex.2, mul_pos hC_pos hinv_pos]
/-- Repaired oracle tolerance $\delta = \frac{\mu \varepsilon}{2^{q+4} r^q} N^{3q/2 - 1}$. -/
def fgmRestartDelta (μ ε q r L : ℝ) : ℝ := μ * ε / ((2 : ℝ) ^ (q + 4) * r ^ q) *
  (fgmRestartInnerSteps L μ : ℝ) ^ (3 * q / 2 - 1)
theorem fgmRestartDelta_def : fgmRestartDelta = fun μ ε q r L ↦ μ * ε / ((2 : ℝ) ^ (q + 4) * r ^
  q) * (fgmRestartInnerSteps L μ : ℝ) ^ (3 * q / 2 - 1) := by rfl
@[simp, grind =] theorem fgmRestartDelta_apply (μ ε q r L : ℝ) : fgmRestartDelta μ ε q r L = μ * ε
  / ((2 : ℝ) ^ (q + 4) * r ^ q) * (fgmRestartInnerSteps L μ : ℝ) ^ (3 * q / 2 - 1) := by rfl
/-- Repaired achievable accuracy $\varepsilon(q) = 2^{q+4} r^q \mu^{-1} N^{1 - 3q/2} \delta$. -/
def repairedAccuracyEps (μ r L δ q : ℝ) : ℝ := (2 : ℝ) ^ (q + 4) * r ^ q / μ *
  (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) * δ
theorem repairedAccuracyEps_def : repairedAccuracyEps = fun μ r L δ q ↦ (2 : ℝ) ^ (q + 4) * r ^ q
  / μ * (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) * δ := by rfl
@[simp, grind =] theorem repairedAccuracyEps_apply (μ r L δ q : ℝ) : repairedAccuracyEps μ r L δ q
  = (2 : ℝ) ^ (q + 4) * r ^ q / μ * (fgmRestartInnerSteps L μ : ℝ) ^ (1 - 3 * q / 2) * δ := by rfl
/-- Target accuracy $\|x^{(p)} - x_*\|^2 \le \varepsilon$ under `fgmRestartDelta`. -/
theorem adapFGM_restarts_eps {ε : ℝ} {x0 xs : E} {xEp : ℕ → E} {p : ℕ} (hf_sc : StrongConvexOn Q μ
  f) (hμ : 0 < μ) (hMod : IsConvexInexactModelOn Q (fgmRestartDelta μ ε q r L) L q f fm ψ) (hr : 0
  < r) (hε : 0 < ε) (hε_r : ε ≤ 2 * r ^ 2) (hx0 : xEp 0 = x0) (hEp : ∀ m < p, ∃ (L0 : ℝ) (x y u :
  ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ), x 0 = xEp m ∧ xEp (m + 1) = x (fgmRestartInnerSteps L μ) ∧
  IsReducedAdapFGMRun Q fm ψ (fgmRestartDelta μ ε q r L) L q (fgmOptimalRho (fgmRestartDelta μ ε q
  r L) q (r / Real.sqrt 2) (fgmRestartInnerSteps L μ)) L0 x y u α A Ls is) (hxs : xs ∈ Q)
  (hMinStar : IsMinOn f Q xs) (hx0_r : ‖x0 - xs‖ ≤ r) (hp : Real.logb 2 (‖x0 - xs‖ ^ 2 / ε) + 1 ≤
  (p : ℝ)) : ‖xEp p - xs‖ ^ 2 ≤ ε := by
  have hL : 0 < L := (isConvexInexactModelOn_iff.mp hMod).2.2.1; set N1 : ℝ :=
    (fgmRestartInnerSteps L μ : ℝ); have hN_pos : 0 < N1 := Nat.cast_pos.mpr
    (fgmRestartInnerSteps_pos hL hμ)
  have hfloor : (2 : ℝ) ^ (q + 3) * r ^ q / μ * N1 ^ (1 - 3 * q / 2) * fgmRestartDelta μ ε q r L =
    ε / 2 := by
    rw [fgmRestartDelta_apply, rpow_two_succ (q + 4) (q + 3) (by ring), rpow_inv hN_pos.le 1 (3 *
      q / 2), show (fgmRestartInnerSteps L μ : ℝ) = N1 from rfl]; field_simp [hμ.ne',
      (Real.rpow_pos_of_pos hr q).ne', (Real.rpow_pos_of_pos two_pos (q + 3)).ne',
      (Real.rpow_pos_of_pos hN_pos (3 * q / 2 - 1)).ne']
  have hbound := (adapFGM_restarts_bound hf_sc hμ hMod hr hx0 hEp hxs hMinStar hx0_r
    (by dsimp only [N1] at hfloor; rw [hfloor]; linarith)).2.1; dsimp only [N1] at hfloor; rw
    [hfloor] at hbound; have hinit_half : ‖x0 - xs‖ ^ 2 / (2 : ℝ) ^ p ≤ ε / 2 := by
      rcases eq_or_lt_of_le (sq_nonneg ‖x0 - xs‖) with h0 | hpos
      · rw [← h0, zero_div]; positivity
      · have hpow_le := Real.rpow_le_rpow_of_exponent_le one_le_two
          (show Real.logb 2 (‖x0 - xs‖ ^ 2 / ε) ≤ (p : ℝ) - 1 by linarith); rw [Real.rpow_logb
          two_pos (by norm_num) (div_pos hpos hε), Real.rpow_sub two_pos, Real.rpow_natCast,
          Real.rpow_one, div_le_div_iff₀ hε two_pos] at hpow_le; exact (div_le_div_iff₀
          (by positivity) two_pos).mpr (by linarith)
  linarith
/-- Higher-degree accuracy advantage $\varepsilon(q) < \varepsilon(0)$ for $q \in (2/3, 2)$. -/
theorem repairedAccuracyEps_lt_at_zero (hL : 0 < L) (hμ : 0 < μ) (hr : 0 < r) (hδ : 0 < δ) (hq : q
  ∈ Ioo (2 / 3 : ℝ) 2) (hrN : 2 * r < (fgmRestartInnerSteps L μ : ℝ) ^ (3 / 2 : ℝ)) :
  repairedAccuracyEps μ r L δ q < repairedAccuracyEps μ r L δ 0 := by
  set N1 : ℝ := (fgmRestartInnerSteps L μ : ℝ); have hN_pos : 0 < N1 := Nat.cast_pos.mpr
    (fgmRestartInnerSteps_pos hL hμ); have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 :=
    (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num); have h0_eq :
    repairedAccuracyEps μ r L δ 0 = 16 / μ * N1 * δ :=
    (by rw [repairedAccuracyEps_apply]; dsimp only [N1]; norm_num [h16])
  have hNq : N1 ^ (1 - 3 * q / 2) = N1 / (N1 ^ (3 / 2 : ℝ)) ^ q := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one, ← Real.rpow_mul hN_pos.le,
      show 3 * q / 2 = 3 / 2 * q by ring]
  have hq_eq : repairedAccuracyEps μ r L δ q = (16 / μ * N1 * δ) * ((2 * r / N1 ^ (3 / 2 : ℝ)) ^
    q) := by
    rw [repairedAccuracyEps_apply, add_comm q 4, Real.rpow_add two_pos, h16]; dsimp only [N1]; rw
      [hNq, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two hr.le]; ring
  rw [h0_eq, hq_eq]; have hratio_lt : (2 * r / N1 ^ (3 / 2 : ℝ)) ^ q < 1 := (Real.rpow_lt_rpow
    (by positivity) ((div_lt_one (Real.rpow_pos_of_pos hN_pos _)).mpr hrN)
    (by linarith [hq.1])).trans_eq (Real.one_rpow q); have hbase_pos : 0 < 16 / μ * N1 * δ :=
    (by positivity); nlinarith
/-- Specialization of `repairedAccuracyEps_lt_at_zero` when $r \le 1$ and $\mu \le L$. -/
theorem repairedAccuracyEps_lt_at_zero_of_le_one (hμ : 0 < μ) (hμL : μ ≤ L) (hr : 0 < r) (hr1 : r
  ≤ 1) (hδ : 0 < δ) (hq : q ∈ Ioo (2 / 3 : ℝ) 2) : repairedAccuracyEps μ r L δ q <
  repairedAccuracyEps μ r L δ 0 := by
  refine repairedAccuracyEps_lt_at_zero (hμ.trans_le hμL) hμ hr hδ hq ?_; have hN4 : (4 : ℝ) ≤
    fgmRestartInnerSteps L μ := by
      have h1 := Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL); rw [Real.sqrt_one] at h1; exact
        (show (4 : ℝ) ≤ _ by linarith).trans (Nat.le_ceil _)
  have hNr := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ fgmRestartInnerSteps L μ)
    (by norm_num : (1 : ℝ) ≤ 3 / 2); rw [Real.rpow_one] at hNr; linarith
end StronglyConvexRestarts
/-! ### 5. Non-degenerate intended-domain witness -/
/-- Intended-domain witness on $\mathbb{R}^2$ with $Q = \overline{B}(0, 2)$. -/
theorem exists_adapFGM_intended_witness :
    let E2 := EuclideanSpace ℝ (Fin 2); let Q : Set E2 := Metric.closedBall 0 2
    let f : E2 → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2; let ψ : E2 → E2 → ℝ := fun x y ↦ ⟪y, x - y⟫_ℝ
    StrongConvexOn Q 1 f ∧ IsMinOn f Q 0 ∧ IsConvexInexactModelOn Q (1 / 10) 1 1 f f ψ ∧
      ∃ (x y u : ℕ → E2) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ), x 0 = EuclideanSpace.single 0 1 ∧
        IsReducedAdapFGMRun Q f ψ (1 / 10) 1 1 (fgmOptimalRho (1 / 10) 1 (2 / Real.sqrt 2) 4) 1
          x y u α A Ls is := by
  dsimp only; set E2 := EuclideanSpace ℝ (Fin 2); set Q : Set E2 := Metric.closedBall 0 2; set f :
    E2 → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2; set ψ : E2 → E2 → ℝ := fun x y ↦ ⟪y, x - y⟫_ℝ; have hf_eq :
    proxModelObj (fun _ : E2 ↦ (0 : ℝ)) 1 (0 : E2) = f :=
    (by ext x; simp [f]); have hf_sc : StrongConvexOn Q 1 f :=
    hf_eq ▸ strongConvexOn_proxModelObj (convexOn_const (0 : ℝ) (convex_closedBall 0 2))
      zero_le_one 0; have hf_min :
    IsMinOn f Q 0 := fun x _ ↦ by
      change 1 / 2 * ‖(0 : E2)‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2; rw [norm_zero]; nlinarith [sq_nonneg ‖x‖]
  have hquad (x y : E2) : f x - (f y + ψ x y) = 1 / 2 * ‖x - y‖ ^ 2 := by
    simp only [f, ψ]; rw [inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq];
      linarith [norm_sub_sq_real x y]
  have hMod : IsConvexInexactModelOn Q (1 / 10) 1 1 f f ψ :=
    isConvexInexactOracleOn_iff_isConvexInexactModelOn.mp <| isConvexInexactOracleOn_iff.mpr
      ⟨strongConvexOn_zero.mp (hf_sc.mono zero_le_one), by norm_num, by norm_num,
        ⟨by norm_num, by norm_num⟩, fun y _ ↦ ⟨fun x _ ↦ by
          change 0 ≤ f x - (f y + ψ x y); rw [hquad]; positivity, fun x _ ↦ by
          change f x - (f y + ψ x y) ≤ _; rw [hquad]
          linarith [show 0 ≤ (1 / 10 : ℝ) * ‖x - y‖ ^ (1 : ℝ) by positivity]⟩⟩
  have hx0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Q := (by simp [Q]); set ρ :=
    fgmOptimalRho (1 / 10) 1 (2 / Real.sqrt 2) 4; have hMod0 := hMod.to_zero_deg_optimalRho (R :=
    2 / Real.sqrt 2) (by positivity) (N := 4) (by omega); obtain ⟨x, y, u, α, A, Ls, is, hx0,
    hTraj, hMin⟩ := exists_adapFGMTraj ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    (isCompact_closedBall 0 2) hx0_mem zero_lt_one (fun _ ↦ hMod0) fun _ y _ ↦ ((innerSL ℝ
    y).continuous.comp (continuous_id.sub continuous_const)).continuousOn; have hρ : 0 ≤ ρ :=
    (by simp only [ρ, fgmOptimalRho_apply]; positivity); have hL0 : (1 : ℝ) ≤ 2 * reducedLip 1 1 ρ
    := (by rw [reducedLip_def]; linarith); exact ⟨hf_sc, hf_min, hMod, x, y, u, α, A, Ls, is, hx0,
    isReducedAdapFGMRun_iff.mpr ⟨hL0, hTraj, hMin⟩⟩
end Papers.arxiv_2405_16140
