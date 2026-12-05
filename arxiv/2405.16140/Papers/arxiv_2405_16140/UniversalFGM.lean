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
public import Papers.arxiv_2405_16140.AdaptiveFGM
public import Papers.arxiv_2405_16140.Examples
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
/-!
# Universal Fast Gradient Method and Non-Smooth Distance-Objective Instantiations
Formalizes the Universal Fast Gradient Method (UFGM) for convex functions with Hölder-continuous
subgradients and its non-smooth distance-objective instantiations under standard Lean axioms.
- **Main declarations**: `norm_rpow_le_sqrt_two_mul`, `ufgmDelta`, `sum_ufgmDelta_mul_A`,
  `ufgm_accuracy_split`, `ufgm_holder_accuracy_split`, `ufgm_zero_deg_accuracy_split`,
  `AdapFGMTrialFails`, `IsUFGMTraj`, `fgmAlpha_anti_left`, `exists_isUFGMTraj`,
  `counterexample_ufgm_A_N_pos_q`, `ufgm_step_scale_bound`, `ufgm_A_N_lower_bound`,
  `ufgmComplexity`, `ufgm_residual_le_half_eps`, `ufgm_suboptimality_le_eps`,
  `ufgm_iteration_bound`, `ufgm_bestApproxObj_closedBall_suboptimality`,
  `exists_ufgm_bestApproxObj_dim2`, `fermatTorricelliSubgrad`,
  `hasHolderSubgradOn_fermatTorricelliObj`, `ufgm_fermatTorricelliObj_closedBall_suboptimality`.
- **Source correspondence**: Subsection 5.3 (`\label{subsect:Universal_mothod}`,
  `\eqref{holder_condd}`, `\eqref{refdf5215}`, `\eqref{refdf1201}`, `\eqref{bound_Universal}`)
  and Section 9.1–9.2 (`\eqref{best_approx_prob}`, `\eqref{Fermat_prob}`) of `arXiv:2405.16140v1`.
- **Formalization notes**: Eqs. (5.14)–(5.15) hold for all $q \in [0, 2)$, while the $q$- and
  $R$-independent lower bound on $A_N$ and Eq. (5.16) hold at $q = 0$ with
  $L_0 \le 2 L_{\mathrm{rep}}(\varepsilon / 4)$; for $q > 0$, $\delta_k \propto R^{-q}$
  (`counterexample_ufgm_A_N_pos_q`).
-/
public section
noncomputable section
namespace Papers.arxiv_2405_16140
open Set Filter Topology BigOperators
open scoped InnerProductSpace
/-! ### 1. Bounded-diameter power bound and universal tolerance schedule -/
section BoundedPower
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Bounded-diameter power implication: $\frac{1}{2}\|x - y\|^2 \le R^2 \Rightarrow
\|x - y\|^q \le (\sqrt{2} R)^q$ for $R \ge 0$ and $q \in [0, 2)$. -/
theorem norm_rpow_le_sqrt_two_mul {R q : ℝ} (hR : 0 ≤ R) (hq : q ∈ Ico (0 : ℝ) 2) {x y : E}
    (hxy : 1 / 2 * ‖x - y‖ ^ 2 ≤ R ^ 2) : ‖x - y‖ ^ q ≤ (Real.sqrt 2 * R) ^ q := by
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 :=
    (by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith)
  exact Real.rpow_le_rpow (norm_nonneg _) (abs_le_of_sq_le_sq' hsq (by positivity)).2 hq.1
end BoundedPower
/-- Universal fast gradient step tolerance
$\delta_k = \frac{\alpha_{k+1}\varepsilon}{4(\sqrt{2}R)^q A_{k+1}}$. -/
def ufgmDelta (ε R q αNext ANext : ℝ) : ℝ := αNext * ε / (4 * (Real.sqrt 2 * R) ^ q * ANext)
theorem ufgmDelta_def (ε R q αNext ANext : ℝ) :
    ufgmDelta ε R q αNext ANext = αNext * ε / (4 * (Real.sqrt 2 * R) ^ q * ANext) := by rfl
@[simp, grind =] theorem ufgmDelta_apply (ε R q αNext ANext : ℝ) :
    ufgmDelta ε R q αNext ANext = αNext * ε / (4 * (Real.sqrt 2 * R) ^ q * ANext) := by rfl
/-- Zero-degree specialization `ufgmDelta ε R 0 αNext ANext = αNext * ε / (4 * ANext)`. -/
theorem ufgmDelta_zero_deg (ε R αNext ANext : ℝ) :
    ufgmDelta ε R 0 αNext ANext = αNext * ε / (4 * ANext) := by
  rw [ufgmDelta_apply, Real.rpow_zero, mul_one]
/-- Positivity of `ufgmDelta` for positive parameters. -/
theorem ufgmDelta_pos {ε R q αNext ANext : ℝ} (hε : 0 < ε) (hR : 0 < R) (hα : 0 < αNext)
    (hA : 0 < ANext) : 0 < ufgmDelta ε R q αNext ANext := by rw [ufgmDelta_apply]; positivity
/-- Telescoping weighted error sum $\sum_{k=0}^{N-1} \delta_k A_{k+1} =
\frac{\varepsilon A_N}{4(\sqrt{2}R)^q}$ under `ufgmDelta`. -/
theorem sum_ufgmDelta_mul_A {ε R q : ℝ} {δs α A : ℕ → ℝ} {N : ℕ} (hR : 0 < R) (hA0 : A 0 = 0)
    (hRec : ∀ k < N, 0 < A (k + 1) ∧ A (k + 1) = A k + α (k + 1))
    (hδs : ∀ k < N, δs k = ufgmDelta ε R q (α (k + 1)) (A (k + 1))) :
    ∑ k ∈ Finset.range N, δs k * A (k + 1) = ε * A N / (4 * (Real.sqrt 2 * R) ^ q) := by
  have hRq : (Real.sqrt 2 * R) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by positivity) q).ne'
  have hterm : ∀ k ∈ Finset.range N, δs k * A (k + 1) =
      (A (k + 1) - A k) * (ε / (4 * (Real.sqrt 2 * R) ^ q)) := fun k hk ↦ by
    have hkN := Finset.mem_range.mp hk; have hA1 := (hRec k hkN).1.ne'
    rw [hδs k hkN, ufgmDelta_apply, show α (k + 1) = A (k + 1) - A k by linarith [(hRec k hkN).2]]
    field_simp [hA1, hRq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_range_sub A N, hA0, sub_zero]; ring
section AccuracySplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {f : E → ℝ}
  {fm : ℕ → E → ℝ} {ψ : ℕ → E → E → ℝ} {δs Ltrue : ℕ → ℝ} {ν Lν ε R q L0 : ℝ} {g : E → E}
  {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} {xStar : E} {N : ℕ}
/-- Universal accuracy split for every $q \in [0, 2)$ on bounded-diameter convex $Q$:
$f(x_N) - f(x_*) \le \frac{R^2}{A_N} + \frac{\varepsilon}{2}$ for all $N \ge 1$. -/
theorem ufgm_accuracy_split (hTraj : IsAdapFGMTraj Q fm ψ δs q L0 x y u α A Ls is)
    (hMod : ∀ k, IsConvexInexactModelOn Q (δs k) (Ltrue k) q f (fm k) (ψ k))
    (hδs : ∀ k < N, δs k = ufgmDelta ε R q (α (k + 1)) (A (k + 1))) (hxStar : xStar ∈ Q)
    (hR : 0 < R) (hR0 : 1 / 2 * ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2)
    (hDiam : ∀ a ∈ Q, ∀ b ∈ Q, 1 / 2 * ‖a - b‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) :
    f (x N) - f xStar ≤ R ^ 2 / A N + ε / 2 := by
  have hpot := adapFGM_universal_bound hTraj hMod hxStar hR.le hR0 hDiam hN
  have hpos := hTraj.pos_invariants; have htr := isAdapFGMTraj_iff.mp hTraj
  have hsum := sum_ufgmDelta_mul_A hR htr.2.2.2.2.2.1
    (fun k _ ↦ ⟨hpos.2.2.1 (k + 1) (Nat.le_add_left 1 k), (htr.2.2.2.2.2.2.2 k).2.2.1⟩) hδs
  have hAN : A N ≠ 0 := (hpos.2.2.1 N hN).ne'
  have hRq : (Real.sqrt 2 * R) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by positivity) q).ne'
  have hc : 2 * (Real.sqrt 2 * R) ^ q * (ε * A N / (4 * (Real.sqrt 2 * R) ^ q)) / A N =
      ε / 2 := by field_simp [hAN, hRq]; ring
  rwa [hsum, hc] at hpot
/-- Specialization of `ufgm_accuracy_split` to `HasHolderSubgradOn` for $q \in [0, 1 + \nu)$. -/
theorem ufgm_holder_accuracy_split (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g)
    (hε : 0 < ε) (hR : 0 < R) (hq : q ∈ Ico (0 : ℝ) (1 + ν))
    (hTraj : IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ) δs q L0 x y u α A Ls is)
    (hδs : ∀ k, δs k = ufgmDelta ε R q (α (k + 1)) (A (k + 1))) (hxStar : xStar ∈ Q)
    (hR0 : 1 / 2 * ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2)
    (hDiam : ∀ a ∈ Q, ∀ b ∈ Q, 1 / 2 * ‖a - b‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) :
    f (x N) - f xStar ≤ R ^ 2 / A N + ε / 2 := by
  have hpos := hTraj.pos_invariants; refine ufgm_accuracy_split hTraj (fun k ↦
    isConvexInexactModelOn_of_hasHolderSubgradOn hQ hf ?_ hq) (fun k _ ↦ hδs k) hxStar hR hR0
    hDiam hN; rw [hδs k]
  exact ufgmDelta_pos hε hR (hpos.2.1 k) (hpos.2.2.1 (k + 1) (Nat.le_add_left 1 k))
/-- Unbounded-diameter zero-degree ($q = 0$) accuracy split under
$\delta_k = \frac{\alpha_{k+1}\varepsilon}{4 A_{k+1}}$. -/
theorem ufgm_zero_deg_accuracy_split (hTraj : IsAdapFGMTraj Q fm ψ δs 0 L0 x y u α A Ls is)
    (hMod : ∀ k, IsConvexInexactModelOn Q (δs k) (Ltrue k) 0 f (fm k) (ψ k))
    (hδs : ∀ k < N, δs k = α (k + 1) * ε / (4 * A (k + 1))) (hxStar : xStar ∈ Q)
    (hR0 : 1 / 2 * ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) :
    f (x N) - f xStar ≤ R ^ 2 / A N + ε / 2 := by
  have hpot := adapFGM_zero_deg_potential_bound hTraj hMod hxStar hR0 hN
  have hpos := hTraj.pos_invariants; have htr := isAdapFGMTraj_iff.mp hTraj
  have hsum := sum_ufgmDelta_mul_A (R := 1) zero_lt_one htr.2.2.2.2.2.1
    (fun k _ ↦ ⟨hpos.2.2.1 (k + 1) (Nat.le_add_left 1 k), (htr.2.2.2.2.2.2.2 k).2.2.1⟩)
    (fun k hk ↦ (hδs k hk).trans (ufgmDelta_zero_deg ε 1 (α (k + 1)) (A (k + 1))).symm)
  rw [Real.rpow_zero, mul_one] at hsum; have hAN : A N ≠ 0 := (hpos.2.2.1 N hN).ne'
  have hc : 2 * (ε * A N / 4) / A N = ε / 2 := (by field_simp [hAN]; ring); rwa [hsum, hc] at hpot
end AccuracySplit
/-! ### 2. Universal fast gradient trajectories, termination, and $q > 0$ counterexample -/
section UFGMDefs
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Rejection of a candidate smoothness trial $L_c$ with tolerance $\delta_c(\alpha_c, A_c)$. -/
def AdapFGMTrialFails (Q : Set E) (f : E → ℝ) (g : E → E) (δfn : ℝ → ℝ → ℝ) (q Lc Ak : ℝ)
    (xk uk : E) : Prop :=
  let αc := fgmAlpha Lc Ak; let Ac := Ak + αc; let yc := Ac⁻¹ • (αc • uk + Ak • xk)
  ∃ uc ∈ Q, IsMinOn (fun z ↦ αc * ⟪g yc, z - yc⟫_ℝ + 1 / 2 * ‖z - uk‖ ^ 2) Q uc ∧
    ¬ AdapFGMExitCond f (fun z w ↦ ⟪g w, z - w⟫_ℝ) (δfn αc Ac) q Lc yc
      (Ac⁻¹ • (αc • uc + Ak • xk))
theorem adapFGMTrialFails_def (Q : Set E) (f : E → ℝ) (g : E → E) (δfn : ℝ → ℝ → ℝ) (q Lc Ak : ℝ)
    (xk uk : E) : AdapFGMTrialFails Q f g δfn q Lc Ak xk uk = (let αc := fgmAlpha Lc Ak
      let Ac := Ak + αc; let yc := Ac⁻¹ • (αc • uk + Ak • xk)
      ∃ uc ∈ Q, IsMinOn (fun z ↦ αc * ⟪g yc, z - yc⟫_ℝ + 1 / 2 * ‖z - uk‖ ^ 2) Q uc ∧
        ¬ AdapFGMExitCond f (fun z w ↦ ⟪g w, z - w⟫_ℝ) (δfn αc Ac) q Lc yc
          (Ac⁻¹ • (αc • uc + Ak • xk))) := by rfl
@[simp, grind =] theorem adapFGMTrialFails_iff {Q : Set E} {f : E → ℝ} {g : E → E}
    {δfn : ℝ → ℝ → ℝ} {q Lc Ak : ℝ} {xk uk : E} : AdapFGMTrialFails Q f g δfn q Lc Ak xk uk ↔
      let αc := fgmAlpha Lc Ak; let Ac := Ak + αc; let yc := Ac⁻¹ • (αc • uk + Ak • xk)
      ∃ uc ∈ Q, IsMinOn (fun z ↦ αc * ⟪g yc, z - yc⟫_ℝ + 1 / 2 * ‖z - uk‖ ^ 2) Q uc ∧
        ¬ AdapFGMExitCond f (fun z w ↦ ⟪g w, z - w⟫_ℝ) (δfn αc Ac) q Lc yc
          (Ac⁻¹ • (αc • uc + Ak • xk)) := by rfl
/-- Zero-degree ($q = 0$) Universal Fast Gradient trajectory on $Q$ with radius-free tolerance. -/
def IsUFGMTraj (Q : Set E) (f : E → ℝ) (g : E → E) (ε L0 : ℝ) (x y u : ℕ → E) (α A Ls : ℕ → ℝ)
    (is : ℕ → ℕ) : Prop :=
  IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ)
      (fun k ↦ α (k + 1) * ε / (4 * A (k + 1))) 0 L0 x y u α A Ls is ∧
    ∀ k : ℕ, ∀ i < is k, AdapFGMTrialFails Q f g (fun αc Ac ↦ αc * ε / (4 * Ac)) 0
      ((2 : ℝ) ^ ((i : ℤ) - 1) * Ls k) (A k) (x k) (u k)
theorem isUFGMTraj_def (Q : Set E) (f : E → ℝ) (g : E → E) (ε L0 : ℝ) (x y u : ℕ → E)
    (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : IsUFGMTraj Q f g ε L0 x y u α A Ls is =
      (IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ)
          (fun k ↦ α (k + 1) * ε / (4 * A (k + 1))) 0 L0 x y u α A Ls is ∧
        ∀ k : ℕ, ∀ i < is k, AdapFGMTrialFails Q f g (fun αc Ac ↦ αc * ε / (4 * Ac)) 0
          ((2 : ℝ) ^ ((i : ℤ) - 1) * Ls k) (A k) (x k) (u k)) := by rfl
@[simp, grind =] theorem isUFGMTraj_iff {Q : Set E} {f : E → ℝ} {g : E → E} {ε L0 : ℝ}
    {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} : IsUFGMTraj Q f g ε L0 x y u α A Ls is ↔
      IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ)
          (fun k ↦ α (k + 1) * ε / (4 * A (k + 1))) 0 L0 x y u α A Ls is ∧
        ∀ k : ℕ, ∀ i < is k, AdapFGMTrialFails Q f g (fun αc Ac ↦ αc * ε / (4 * Ac)) 0
          ((2 : ℝ) ^ ((i : ℤ) - 1) * Ls k) (A k) (x k) (u k) := by rfl
end UFGMDefs
/-- Antitonicity of `fgmAlpha L Ak` in the smoothness trial $L > 0$ for fixed $A_k \ge 0$. -/
theorem fgmAlpha_anti_left {L₁ L₂ Ak : ℝ} (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (hA : 0 ≤ Ak) :
    fgmAlpha L₂ Ak ≤ fgmAlpha L₁ Ak := by
  have hL₂ := hL₁.trans_le hL; have hs := fgmAlpha_pos hL₂ hA; have ht := fgmAlpha_pos hL₁ hA
  have hqs := fgmAlpha_quad_eq hL₂ hA; have hqt := fgmAlpha_quad_eq hL₁ hA
  set s := fgmAlpha L₂ Ak; set t := fgmAlpha L₁ Ak; have hLs : 1 ≤ L₂ * s := (by nlinarith)
  have hprod : (s - t) * (L₂ * (s + t) - 1) ≤ 0 := (by nlinarith [sq_nonneg t]); by_contra! hgt
  linarith [mul_pos (sub_pos.mpr hgt) (show 0 < L₂ * (s + t) - 1 by linarith [mul_pos hL₂ ht])]
private theorem repairedHolderLip_mul_delta {Lν ν q r δ : ℝ} (hν : ν ∈ Ico (0 : ℝ) 1)
    (hq : q < 1 + ν) (hr : 0 < r) (hδ : 0 < δ) : repairedHolderLip Lν ν q (r * δ) =
      repairedHolderLip Lν ν q δ / r ^ ((1 - ν) / (1 + ν - q)) := by
  have h1m : 0 < 1 - ν := sub_pos.mpr hν.2; have h2q : 0 < 2 - q := by linarith [hq, hν.2]
  rw [repairedHolderLip_def, repairedHolderLip_def, paperHolderLip_def, paperHolderLip_def,
    show (1 - ν) / (r * δ * (2 - q)) = ((1 - ν) / (δ * (2 - q))) / r by
      field_simp [hr.ne', hδ.ne', h2q.ne'], Real.div_rpow (by positivity) hr.le]; ring
private theorem smul_add_mem_convex {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) {z xk : E} (hz : z ∈ Q) (hx : xk ∈ Q) {αc Ak Ac : ℝ}
    (hα : 0 ≤ αc) (hAk : 0 ≤ Ak) (hAc : 0 < Ac) (hsum : Ac = Ak + αc) :
    Ac⁻¹ • (αc • z + Ak • xk) ∈ Q := by
  rw [smul_add, smul_smul, smul_smul]; refine hQ hz hx (by positivity) (by positivity) ?_
  rw [← mul_add, add_comm, ← hsum, inv_mul_cancel₀ hAc.ne']
section UFGMTermination
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E}
  {ν Lν ε R q L0 : ℝ} {f : E → ℝ} {g : E → E} {x0 : E}
private theorem exists_ufgm_adap_traj (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (hQ : Convex ℝ Q) (hx0 : x0 ∈ Q) (hf : HasHolderSubgradOn Q ν Lν f g) (hε : 0 < ε)
    (hR : 0 < R) (hL0 : 0 < L0) (hq : q ∈ Ico (0 : ℝ) ((1 + 3 * ν) / 2)) :
    ∃ (x y u : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ), x 0 = x0 ∧
      IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ)
        (fun k ↦ ufgmDelta ε R q (α (k + 1)) (A (k + 1))) q L0 x y u α A Ls is ∧
      ∀ k : ℕ, ∀ i < is k, AdapFGMTrialFails Q f g (ufgmDelta ε R q) q
        ((2 : ℝ) ^ ((i : ℤ) - 1) * Ls k) (A k) (x k) (u k) := by
  classical
  obtain ⟨hν, hLν, _⟩ := hasHolderSubgradOn_iff.mp hf
  have hq_nu : q ∈ Ico (0 : ℝ) (1 + ν) := ⟨hq.1, by linarith [hq.2, hν.2]⟩
  let S := {st : E × E × ℝ × ℝ // st.1 ∈ Q ∧ st.2.1 ∈ Q ∧ 0 ≤ st.2.2.1 ∧ 0 < st.2.2.2}
  set Lc : S → ℕ → ℝ := fun s i ↦ (2 : ℝ) ^ ((i : ℤ) - 1) * s.1.2.2.2
  set αc : S → ℕ → ℝ := fun s i ↦ fgmAlpha (Lc s i) s.1.2.2.1
  set Ac : S → ℕ → ℝ := fun s i ↦ s.1.2.2.1 + αc s i
  set δc : S → ℕ → ℝ := fun s i ↦ ufgmDelta ε R q (αc s i) (Ac s i)
  set yc : S → ℕ → E := fun s i ↦ (Ac s i)⁻¹ • (αc s i • s.1.2.1 + s.1.2.2.1 • s.1.1)
  have hcand (s : S) (i : ℕ) : 0 < Lc s i ∧ 0 < αc s i ∧ 0 < Ac s i ∧ 0 < δc s i ∧ yc s i ∈ Q ∧
      ∃ uc ∈ Q, IsMinOn (fun z ↦ αc s i * ⟪g (yc s i), z - yc s i⟫_ℝ +
        1 / 2 * ‖z - s.1.2.1‖ ^ 2) Q uc ∧ (Ac s i)⁻¹ • (αc s i • uc + s.1.2.2.1 • s.1.1) ∈ Q := by
    obtain ⟨hx, hu, hA, hL⟩ := s.2; have hLc : 0 < Lc s i := mul_pos (zpow_pos two_pos _) hL
    have hαc : 0 < αc s i := fgmAlpha_pos hLc hA
    have hAc : 0 < Ac s i := add_pos_of_nonneg_of_pos hA hαc
    have hδc : 0 < δc s i := ufgmDelta_pos hε hR hαc hAc
    have hyc : yc s i ∈ Q := smul_add_mem_convex hQ hu hx hαc.le hA hAc rfl
    have hψc : ContinuousOn (fun z ↦ αc s i * ⟪g (yc s i), z - yc s i⟫_ℝ) Q :=
      (continuous_const.mul ((innerSL ℝ (g (yc s i))).continuous.comp
        (continuous_id.sub continuous_const))).continuousOn
    obtain ⟨uc, ⟨huc_m, huc_min⟩, _⟩ := existsUnique_proxModel_min hQ_ne hQ_comp
      ((convexOn_inner_sub hQ (g (yc s i)) (yc s i)).smul hαc.le) hψc zero_lt_one s.1.2.1
    exact ⟨hLc, hαc, hAc, hδc, hyc, uc, huc_m, (funext fun z ↦ proxModelObj_apply
      (fun w ↦ αc s i * ⟪g (yc s i), w - yc s i⟫_ℝ) 1 s.1.2.1 z) ▸ huc_min,
      smul_add_mem_convex hQ huc_m hx hαc.le hA hAc rfl⟩
  set uc_fn : S → ℕ → E := fun s i ↦ (hcand s i).2.2.2.2.2.choose
  have huc (s : S) (i : ℕ) := (hcand s i).2.2.2.2.2.choose_spec
  have hex_i (s : S) : ∃ i : ℕ, AdapFGMExitCond f (fun z w ↦ ⟪g w, z - w⟫_ℝ) (δc s i) q (Lc s i)
      (yc s i) ((Ac s i)⁻¹ • (αc s i • uc_fn s i + s.1.2.2.1 • s.1.1)) := by
    suffices hsuff : ∃ i : ℕ, repairedHolderLip Lν ν q (δc s i) ≤ Lc s i by
      obtain ⟨i, hi⟩ := hsuff; have hm := (isConvexInexactModelOn_iff.mp
        (isConvexInexactModelOn_of_hasHolderSubgradOn hQ hf (hcand s i).2.2.2.1 hq_nu)).2.2.2.2
      exact ⟨i, adapFGMExitCond_of_le (isConvexInexactModelAt_iff.mp
        (hm _ (hcand s i).2.2.2.2.1)).2.1 (huc s i).2.2 le_rfl hi⟩
    have hex_ge (B : ℝ) : ∃ i : ℕ, B ≤ Lc s i := by
      set m := Nat.ceil (B / s.1.2.2.2); refine ⟨m + 1, ?_⟩; dsimp only [Lc]
      rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
      exact (div_le_iff₀ s.2.2.2.2).mp ((Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le))
    rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
    · obtain ⟨i, hi⟩ := hex_ge Lν
      exact ⟨i, (repairedHolderLip_one Lν (δc s i) (by linarith [hq_nu.2])).le.trans hi⟩
    · set δb := ε / (4 * (Real.sqrt 2 * R) ^ q); have hδb : 0 < δb := by positivity
      set p := (1 - ν) / (1 + ν - q); have hden : 0 < 1 + ν - q := sub_pos.mpr hq_nu.2
      have hp_pos : 0 < p := div_pos (sub_pos.mpr hν_lt) hden
      have hp_lt2 : p < 2 := (div_lt_iff₀ hden).mpr (by linarith [hq.2])
      have hδ_eq (i : ℕ) : δc s i = (αc s i / Ac s i) * δb := by
        dsimp only [δc, δb]; rw [ufgmDelta_apply, div_mul_div_comm, mul_comm (Ac s i)]
      set Ak := s.1.2.2.1; set Amax := Ak + fgmAlpha 1 Ak
      have hAmax : 0 < Amax :=
        add_pos_of_nonneg_of_pos s.2.2.2.1 (fgmAlpha_pos zero_lt_one s.2.2.2.1)
      set C0 := Amax ^ (-p / 2); have hC0 : 0 < C0 := Real.rpow_pos_of_pos hAmax _
      have hexp_pos : 0 < 1 - p / 2 := by linarith
      obtain ⟨i, hi⟩ :=
        hex_ge (max 1 ((repairedHolderLip Lν ν q δb / C0) ^ (1 / (1 - p / 2))))
      refine ⟨i, ?_⟩; have hLc := (hcand s i).1; have hαc := (hcand s i).2.1
      have hAc := (hcand s i).2.2.1; have hLc1 : 1 ≤ Lc s i := (le_max_left _ _).trans hi
      have hAc_le : Ac s i ≤ Amax := by
        dsimp only [Ac, Amax, αc, Ak]; linarith [fgmAlpha_anti_left zero_lt_one hLc1 s.2.2.2.1]
      have hquad : Lc s i * αc s i ^ 2 = Ac s i := by
        dsimp only [Ac]; linarith [fgmAlpha_quad_eq hLc s.2.2.2.1]
      have hrat_sq : (Amax * Lc s i)⁻¹ ≤ (αc s i / Ac s i) ^ 2 := by
        rw [div_pow, inv_eq_one_div, show αc s i ^ 2 / Ac s i ^ 2 = 1 / (Ac s i * Lc s i) by
          rw [show Ac s i ^ 2 = Ac s i * (Lc s i * αc s i ^ 2) by rw [hquad]; ring]
          field_simp [hAc.ne', hLc.ne', hαc.ne']]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hAc_le hLc.le)
      have hrat_p : C0 * (Lc s i) ^ (-p / 2) ≤ (αc s i / Ac s i) ^ p := by
        have hr1 := Real.rpow_le_rpow (by positivity) hrat_sq (by positivity : 0 ≤ p / 2)
        rwa [← Real.rpow_natCast (αc s i / Ac s i) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, mul_inv,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hAmax.le,
          Real.inv_rpow hLc.le, ← Real.rpow_neg hAmax.le, ← Real.rpow_neg hLc.le,
          show -(p / 2) = -p / 2 by ring] at hr1
      have hnn := div_nonneg (repairedHolderLip_pos hν hLν hδb hq_nu).le hC0.le
      have hLpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
        ((le_max_right _ _).trans hi) hexp_pos.le
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one,
        div_le_iff₀ hC0] at hLpow
      have hLc_sp : Lc s i ^ (1 - p / 2) * C0 = C0 * (Lc s i * Lc s i ^ (-p / 2)) := by
        nth_rw 2 [← Real.rpow_one (Lc s i)]
        rw [← Real.rpow_add hLc, show 1 + -p / 2 = 1 - p / 2 by ring, mul_comm]
      rw [hδ_eq i, repairedHolderLip_mul_delta ⟨hν.1, hν_lt⟩ hq_nu.2 (div_pos hαc hAc) hδb,
        div_le_iff₀ (Real.rpow_pos_of_pos (div_pos hαc hAc) p)]
      linarith [mul_le_mul_of_nonneg_left hrat_p hLc.le]
  set ik : S → ℕ := fun s ↦ Nat.find (hex_i s)
  let seq : ℕ → S := Nat.rec ⟨(x0, x0, 0, L0), hx0, hx0, le_rfl, hL0⟩ fun _ s ↦
    let i := ik s; ⟨((Ac s i)⁻¹ • (αc s i • uc_fn s i + s.1.2.2.1 • s.1.1), uc_fn s i, Ac s i,
      Lc s i), (huc s i).2.2, (huc s i).1, (hcand s i).2.2.1.le, (hcand s i).1⟩
  exact ⟨fun k ↦ (seq k).1.1, fun | 0 => x0 | k + 1 => yc (seq k) (ik (seq k)),
    fun k ↦ (seq k).1.2.1, fun | 0 => 0 | k + 1 => αc (seq k) (ik (seq k)),
    fun k ↦ (seq k).1.2.2.1, fun k ↦ (seq k).1.2.2.2, fun k ↦ ik (seq k), rfl,
    isAdapFGMTraj_iff.mpr ⟨hL0, hx0, rfl, rfl, rfl, rfl, rfl, fun k ↦
      ⟨rfl, rfl, rfl, rfl, (huc (seq k) _).1, (huc (seq k) _).2.1, rfl,
        Nat.find_spec (hex_i (seq k))⟩⟩, fun k i hi ↦ adapFGMTrialFails_iff.mpr
      ⟨uc_fn (seq k) i, (huc (seq k) i).1, (huc (seq k) i).2.1, Nat.find_min (hex_i (seq k)) hi⟩⟩
/-- Existence of a zero-degree Universal Fast Gradient trajectory (`IsUFGMTraj`) on nonempty
compact convex $Q$ for any function satisfying `HasHolderSubgradOn Q ν Lν f g`. -/
theorem exists_isUFGMTraj (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ : Convex ℝ Q)
    (hx0 : x0 ∈ Q) (hf : HasHolderSubgradOn Q ν Lν f g) (hε : 0 < ε) (hL0 : 0 < L0) :
    ∃ (x y u : ℕ → E) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ),
      x 0 = x0 ∧ IsUFGMTraj Q f g ε L0 x y u α A Ls is := by
  have hν0 := (hasHolderSubgradOn_iff.mp hf).1.1
  obtain ⟨x, y, u, α, A, Ls, is, hx0_eq, hTr, hMin⟩ := exists_ufgm_adap_traj hQ_ne hQ_comp hQ hx0
    hf hε zero_lt_one hL0 (q := 0) ⟨le_rfl, by linarith⟩
  simp only [ufgmDelta_zero_deg] at hTr
  simp only [adapFGMTrialFails_iff, ufgmDelta_zero_deg] at hMin
  exact ⟨x, y, u, α, A, Ls, is, hx0_eq, isUFGMTraj_iff.mpr ⟨hTr, fun k i hi ↦
    adapFGMTrialFails_iff.mpr (hMin k i hi)⟩⟩
end UFGMTermination
/-- Counterexample showing that for $q > 0$, `ufgmDelta` violates the $q$- and $R$-independent
lower bound on $A_N$ ($\nu = 0$, $L_\nu = 2$, $q = 1 / 4$, $\varepsilon = 100$, $N = 1$). -/
theorem counterexample_ufgm_A_N_pos_q :
    let E1 := EuclideanSpace ℝ (Fin 1); let Rb : ℝ := 5 * 10 ^ 7
    let Q : Set E1 := Metric.closedBall 0 Rb; let R : ℝ := Rb * Real.sqrt 2
    let Apt : E1 := WithLp.toLp 2 ![1]; let f : E1 → ℝ := bestApproxObj Apt
    let g : E1 → E1 := normSubgrad Apt; let q : ℝ := 1 / 4; let ε : ℝ := 100
    let bound : ℝ := (1 : ℝ) ^ ((1 + 3 * (0 : ℝ)) / (1 + 0)) * ε ^ ((1 - (0 : ℝ)) / (1 + 0)) /
      ((2 : ℝ) ^ ((2 + 4 * (0 : ℝ)) / (1 + 0)) * (2 : ℝ) ^ (2 / (1 + (0 : ℝ))))
    let IsTraj (L0 : ℝ) (x y u : ℕ → E1) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ) : Prop := x 0 = 0 ∧
      IsAdapFGMTraj Q (fun _ ↦ f) (fun _ z w ↦ ⟪g w, z - w⟫_ℝ)
        (fun k ↦ ufgmDelta ε R q (α (k + 1)) (A (k + 1))) q L0 x y u α A Ls is
    Convex ℝ Q ∧ IsCompact Q ∧ 0 < R ∧ (∀ a ∈ Q, ∀ b ∈ Q, 1 / 2 * ‖a - b‖ ^ 2 ≤ R ^ 2) ∧
      HasHolderSubgradOn Q 0 2 f g ∧ 0 < q ∧ q ∈ Ico (0 : ℝ) (1 + 0) ∧
      (1 : ℝ) ≤ 2 * paperHolderLip 2 0 q (ε / (4 * (Real.sqrt 2 * R) ^ q)) ∧
      (1 : ℝ) ≤ 2 * repairedHolderLip 2 0 q (ε / (4 * (Real.sqrt 2 * R) ^ q)) ∧
      (∃ x y u α A Ls is, IsTraj 1 x y u α A Ls is ∧ A 1 < bound) ∧
      ∀ L0 x y u α A Ls is, IsTraj L0 x y u α A Ls is → A 1 < bound := by
  intro E1 Rb Q R Apt f g q ε bound IsTraj
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 Rb
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 Rb; have hR_pos : 0 < R := by positivity
  have hDiam : ∀ a ∈ Q, ∀ b ∈ Q, 1 / 2 * ‖a - b‖ ^ 2 ≤ R ^ 2 := fun a ha b hb ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at ha hb
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (show ‖a - b‖ ≤ 2 * Rb by linarith [norm_sub_le a b]) 2
    have hR2 : R ^ 2 = 2 * Rb ^ 2 := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    linarith
  have hHolder : HasHolderSubgradOn Q 0 2 f g := hasHolderSubgradOn_bestApproxObj Q Apt
  have hRq_val : (Real.sqrt 2 * R) ^ q = 100 := by
    have h1 : Real.sqrt 2 * R = (100 : ℝ) ^ (4 : ℕ) := by
      dsimp only [R, Rb]
      rw [show Real.sqrt 2 * (5 * 10 ^ 7 * Real.sqrt 2) =
        5 * 10 ^ 7 * (Real.sqrt 2 * Real.sqrt 2) by ring, Real.mul_self_sqrt zero_le_two]
      norm_num
    rw [h1, ← Real.rpow_natCast 100 4, ← Real.rpow_mul (by norm_num)]; dsimp only [q]; norm_num
  have hδ0_val : ε / (4 * (Real.sqrt 2 * R) ^ q) = 1 / 4 := by
    rw [hRq_val]; dsimp only [ε]; norm_num
  have hpaper_ge : (1 : ℝ) ≤ 2 * paperHolderLip 2 0 q (1 / 4) := by
    rw [paperHolderLip_def, show (1 : ℝ) + 0 - q = 3 / 4 by dsimp only [q]; norm_num,
      show (2 : ℝ) - q = 7 / 4 by dsimp only [q]; norm_num,
      show (2 : ℝ) / (1 + 0) = 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num,
      show (1 : ℝ) / ((1 / 4 : ℝ) * (7 / 4)) = 16 / 7 by norm_num]
    have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ ((7 / 4 : ℝ) / (3 / 4)) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 : ℝ) ≤ (7 / 4) / (3 / 4))
    have h16p : (1 : ℝ) ≤ (16 / 7 : ℝ) ^ ((1 : ℝ) / (3 / 4)) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith [mul_le_mul h2p h16p zero_le_one (by positivity)]
  have hrep_ge : (1 : ℝ) ≤ 2 * repairedHolderLip 2 0 q (1 / 4) := by
    rw [repairedHolderLip_def]; linarith
  have hrhs_val : bound = 25 / 4 := by dsimp only [bound, ε]; norm_num
  have hnorm_E1 (z : E1) : ‖z‖ = |z 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hApt_in (z : E1) : ⟪Apt, z⟫_ℝ = z 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [Apt]
  have hApt_norm : ‖Apt‖ = 1 := by rw [hnorm_E1]; simp [Apt]
  have hall : ∀ L0 x y u α A Ls is, IsTraj L0 x y u α A Ls is → A 1 < 25 / 4 := by
    rintro L0 x y u α A Ls is ⟨hx0, hTraj⟩; have hpos := hTraj.pos_invariants
    obtain ⟨_, _, _, hu0, _, hA0, _, hst⟩ := isAdapFGMTraj_iff.mp hTraj
    obtain ⟨_, hα1e, hA1e, hy1e, hu1Q, hu1min, hx1e, hexit⟩ := hst 0
    have hA1_eq : A 1 = α 1 := by rw [hA1e, hA0, zero_add]
    have hα1_inv : α 1 = 1 / Ls 1 := by rw [hα1e, hA0, fgmAlpha_at_zero]
    have hL1_pos : 0 < Ls 1 := hpos.2.2.2 1; have hα1_pos : 0 < α 1 := hpos.2.1 0
    have hy1_zero : y 1 = 0 := by rw [hy1e, hu0, hx0]; simp
    have hx1_u1 : x 1 = u 1 := by
      rw [hx1e, hA1_eq, hA0, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hα1_pos.ne']
      exact one_smul ℝ (u 1)
    have hg0 : g 0 = -Apt := by
      dsimp only [g]; rw [normSubgrad_apply, zero_sub, norm_neg, hApt_norm, inv_one, one_smul]
    by_contra! hge; set t : ℝ := min Rb (α 1)
    have ht_ge : 25 / 4 ≤ t := le_min (by dsimp only [Rb]; norm_num) (hA1_eq ▸ hge)
    set w : E1 := WithLp.toLp 2 ![t]; have hw0 : w 0 = t := rfl
    have hw_mem : w ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_E1, hw0, abs_of_nonneg (by linarith)]
      exact min_le_left Rb (α 1)
    have hmin_w := hu1min hw_mem
    change α 1 * ⟪g (y 1), u 1 - y 1⟫_ℝ + 1 / 2 * ‖u 1 - u 0‖ ^ 2 ≤
      α 1 * ⟪g (y 1), w - y 1⟫_ℝ + 1 / 2 * ‖w - u 0‖ ^ 2 at hmin_w
    rw [hy1_zero, hu0, hx0, sub_zero, sub_zero, hg0, inner_neg_left, inner_neg_left, hApt_in,
      hApt_in, hnorm_E1, hnorm_E1, sq_abs, sq_abs, hw0] at hmin_w
    have hu1_le_Rb : u 1 0 ≤ Rb := by
      have hm := hu1Q; rw [Metric.mem_closedBall, dist_zero_right, hnorm_E1] at hm
      exact (le_abs_self _).trans hm
    have hprod_nn : 0 ≤ (t - α 1) * (u 1 0 - t) := by
      dsimp only [t]; rcases le_or_gt (α 1) Rb with hle | hgt
      · rw [min_eq_right hle, sub_self, zero_mul]
      · rw [min_eq_left hgt.le]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hu1_eq_t : u 1 0 = t := by nlinarith [sq_nonneg (u 1 0 - t)]
    rw [adapFGMExitCond_iff, hy1_zero, hx1_u1, sub_zero, hg0, inner_neg_left, hApt_in, hu1_eq_t]
      at hexit
    have hfu1 : f (u 1) = t - 1 := by
      dsimp only [f]; rw [bestApproxObj_apply, hnorm_E1]
      have hsub0 : (u 1 - Apt) 0 = t - 1 := by change u 1 0 - Apt 0 = t - 1; simp [Apt, hu1_eq_t]
      rw [hsub0, abs_of_nonneg (by linarith)]
    have hf0 : f 0 = 1 := by
      dsimp only [f]; rw [bestApproxObj_apply, zero_sub, norm_neg, hApt_norm]
    have hnorm_u1 : ‖u 1‖ = t := by rw [hnorm_E1, hu1_eq_t, abs_of_nonneg (by linarith)]
    have hδ0_eq : ufgmDelta ε R q (α 1) (A 1) = 1 / 4 := by
      rw [ufgmDelta_apply, hA1_eq, hRq_val]; dsimp only [ε]; field_simp [hα1_pos.ne']
    have hquad_le : Ls 1 / 2 * t ^ 2 ≤ t / 2 := by
      have ht_le_α : t ≤ α 1 := min_le_right Rb (α 1)
      have h1 := mul_le_mul_of_nonneg_left ht_le_α hL1_pos.le
      rw [hα1_inv, mul_one_div_cancel hL1_pos.ne'] at h1; nlinarith
    have hrpow_le : t ^ q ≤ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ t) (by dsimp only [q]; norm_num : q ≤ 1)
    rw [hfu1, hf0, hnorm_u1, hδ0_eq] at hexit; linarith
  have h0_mem : (0 : E1) ∈ Q := Metric.mem_closedBall_self (by dsimp only [Rb]; norm_num)
  have hε_pos : 0 < ε := by dsimp only [ε]; norm_num
  have hq_pos : 0 < q := by dsimp only [q]; norm_num
  obtain ⟨x, y, u, α, A, Ls, is, hx0, hTr, _⟩ := exists_ufgm_adap_traj ⟨0, h0_mem⟩ hQ_comp hQ_conv
    h0_mem hHolder hε_pos hR_pos zero_lt_one ⟨hq_pos.le, by dsimp only [q]; norm_num⟩
  exact ⟨hQ_conv, hQ_comp, hR_pos, hDiam, hHolder, hq_pos,
    ⟨hq_pos.le, by dsimp only [q]; norm_num⟩, hδ0_val.symm ▸ hpaper_ge, hδ0_val.symm ▸ hrep_ge,
    ⟨x, y, u, α, A, Ls, is, ⟨hx0, hTr⟩, hrhs_val ▸ hall 1 x y u α A Ls is ⟨hx0, hTr⟩⟩,
    fun L0' x' y' u' α' A' Ls' is' htr' ↦ hrhs_val ▸ hall L0' x' y' u' α' A' Ls' is' htr'⟩
/-! ### 3. Universal $A_N$ growth bound and optimal complexity bound ($q = 0$) -/
private theorem hasDerivAt_affine_mul_log {a b x : ℝ} (hne : a + b * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (a + b * t) * Real.log (a + b * t))
      (b * (Real.log (a + b * x) + 1)) x := by
  have h1 := ((hasDerivAt_id x).const_mul b).const_add a; rw [mul_one] at h1
  have hc := (Real.hasDerivAt_mul_log hne).comp x h1; rwa [mul_comm] at hc
private theorem hasDerivAt_affine_log {a b x : ℝ} (hne : a + b * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a + b * t) + 1) (b * (a + b * x)⁻¹) x := by
  have h1 := ((hasDerivAt_id x).const_mul b).const_add a; rw [mul_one] at h1
  have hc := ((Real.hasDerivAt_log hne).comp x h1).add_const 1; rwa [mul_comm] at hc
private theorem ufgm_holder_const_rpow_le {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    (1 + 3 * ν) ^ (1 + 3 * ν) * (1 - ν) ^ (1 - ν) ≤
      (1 + ν) ^ (2 + 2 * ν) * (2 : ℝ) ^ (4 * ν) := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · norm_num
  · set φ : ℝ → ℝ := fun x ↦ (1 + 3 * x) * Real.log (1 + 3 * x) + (1 + (-1 : ℝ) * x) *
      Real.log (1 + (-1 : ℝ) * x) - 2 * ((1 + 1 * x) * Real.log (1 + 1 * x)) - 4 * Real.log 2 * x
    set φ' : ℝ → ℝ := fun x ↦ 3 * (Real.log (1 + 3 * x) + 1) + (-1 : ℝ) *
      (Real.log (1 + (-1 : ℝ) * x) + 1) - 2 * (1 * (Real.log (1 + 1 * x) + 1)) - 4 * Real.log 2
    set φ'' : ℝ → ℝ := fun x ↦ 3 * (3 * (1 + 3 * x)⁻¹) + (-1 : ℝ) *
      ((-1 : ℝ) * (1 + (-1 : ℝ) * x)⁻¹) - 2 * (1 * (1 * (1 + 1 * x)⁻¹)) - 0
    have hmc (a b : ℝ) : Continuous (fun x : ℝ ↦ (a + b * x) * Real.log (a + b * x)) :=
      Real.continuous_mul_log.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hφ_cont : ContinuousOn φ (Icc 0 1) := ((((hmc 1 3).add (hmc 1 (-1))).sub
      (continuous_const.mul (hmc 1 1))).sub (continuous_const.mul continuous_id)).continuousOn
    have hφ_d1 : ∀ x ∈ interior (Icc (0 : ℝ) 1),
        HasDerivWithinAt φ (φ' x) (interior (Icc 0 1)) x := by
      rw [interior_Icc]; intro x hx; have hd4 := (hasDerivAt_id x).const_mul (4 * Real.log 2)
      rw [mul_one] at hd4; exact ((((hasDerivAt_affine_mul_log (by linarith [hx.1])).add
        (hasDerivAt_affine_mul_log (by linarith [hx.2]))).sub
        ((hasDerivAt_affine_mul_log (by linarith [hx.1])).const_mul 2)).sub hd4).hasDerivWithinAt
    have hφ_d2 : ∀ x ∈ interior (Icc (0 : ℝ) 1),
        HasDerivWithinAt φ' (φ'' x) (interior (Icc 0 1)) x := by
      rw [interior_Icc]; intro x hx
      exact (((((hasDerivAt_affine_log (by linarith [hx.1])).const_mul 3).add
        ((hasDerivAt_affine_log (by linarith [hx.2])).const_mul (-1))).sub
        (((hasDerivAt_affine_log (by linarith [hx.1])).const_mul 1).const_mul 2)).sub
        (hasDerivAt_const x (4 * Real.log 2))).hasDerivWithinAt
    have hφ_nn : ∀ x ∈ interior (Icc (0 : ℝ) 1), 0 ≤ φ'' x := by
      rw [interior_Icc]; intro x hx; have h1 : 0 < 1 + 3 * x := (by linarith [hx.1])
      have h2 : 0 < 1 - x := (by linarith [hx.2]); have h3 : 0 < 1 + x := by linarith [hx.1]
      have heq : φ'' x = 8 / ((1 + 3 * x) * (1 - x) * (1 + x)) := by
        dsimp only [φ'']
        rw [show 1 + (-1 : ℝ) * x = 1 - x by ring, show 1 + 1 * x = 1 + x by ring]
        field_simp [h1.ne', h2.ne', h3.ne']; ring
      rw [heq]; positivity
    have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hφ_cont hφ_d1 hφ_d2 hφ_nn
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 0 := by
      dsimp only [φ]; rw [show (1 : ℝ) + 3 * 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
        show (1 : ℝ) + (-1 : ℝ) * 1 = 0 by ring, Real.log_zero, show (1 : ℝ) + 1 * 1 = 2 by ring]
      push_cast; ring
    have hφ_le : φ ν ≤ 0 := by
      have h := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr hν.2) hν.1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hφ0, hφ1, add_zero] at h; exact h
    rw [Real.rpow_def_of_pos (by linarith [hν.1]), Real.rpow_def_of_pos (sub_pos.mpr hν_lt),
      ← Real.exp_add, Real.rpow_def_of_pos (by linarith [hν.1]), Real.rpow_def_of_pos two_pos,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_; dsimp only [φ] at hφ_le
    rw [show 1 + (-1 : ℝ) * ν = 1 - ν by ring, show 1 + 1 * ν = 1 + ν by ring] at hφ_le
    linarith [mul_comm (Real.log (1 + 3 * ν)) (1 + 3 * ν),
      mul_comm (Real.log (1 - ν)) (1 - ν), mul_comm (Real.log (1 + ν)) (2 + 2 * ν),
      show Real.log (1 + ν) * (2 + 2 * ν) = 2 * ((1 + ν) * Real.log (1 + ν)) by ring,
      mul_comm (Real.log 2) (4 * ν)]
section UFGMGrowth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E} {ν Lν ε L0 : ℝ}
  {f : E → ℝ} {g : E → E} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} {N : ℕ}
private theorem ufgm_prev_lip_lt (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g)
    (hε : 0 < ε) (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) {k : ℕ} (hik : is k ≠ 0) :
    let Lc := (2 : ℝ) ^ (((is k - 1 : ℕ) : ℤ) - 1) * Ls k; let αc := fgmAlpha Lc (A k)
    Ls (k + 1) = 2 * Lc ∧ Lc < repairedHolderLip Lν ν 0 (αc * ε / (4 * (A k + αc))) := by
  obtain ⟨hTraj, hMin⟩ := isUFGMTraj_iff.mp hUFGM
  obtain ⟨hν, _, _⟩ := hasHolderSubgradOn_iff.mp hf
  obtain ⟨hmem, _, hL_pos⟩ := hTraj.mem_Q hQ; obtain ⟨hA_nn, _, _, _⟩ := hTraj.pos_invariants
  have htr := isAdapFGMTraj_iff.mp hTraj; obtain ⟨uc, huc_m, _, hnot⟩ := adapFGMTrialFails_iff.mp
    (hMin k (is k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hik) zero_lt_one))
  set Lc := (2 : ℝ) ^ (((is k - 1 : ℕ) : ℤ) - 1) * Ls k; set αc := fgmAlpha Lc (A k)
  set Ac := A k + αc; have hL2 : Ls (k + 1) = 2 * Lc := by
    rw [(htr.2.2.2.2.2.2.2 k).1,
      show ((is k : ℤ) - 1) = (((is k - 1 : ℕ) : ℤ) - 1) + 1 by omega,
      zpow_add₀ two_ne_zero, zpow_one]; ring
  have hLc_pos : 0 < Lc := mul_pos (zpow_pos two_pos _) (hL_pos k)
  have hαc_pos : 0 < αc := fgmAlpha_pos hLc_pos (hA_nn k)
  have hAc_pos : 0 < Ac := add_pos_of_nonneg_of_pos (hA_nn k) hαc_pos
  have hδc_pos : 0 < αc * ε / (4 * Ac) := by positivity
  have hyc := smul_add_mem_convex hQ (hmem k).2.2 (hmem k).1 hαc_pos.le (hA_nn k) hAc_pos rfl
  have hxc := smul_add_mem_convex hQ huc_m (hmem k).1 hαc_pos.le (hA_nn k) hAc_pos rfl
  refine ⟨hL2, ?_⟩; by_contra! hge
  have hm := (isConvexInexactModelOn_iff.mp (isConvexInexactModelOn_of_hasHolderSubgradOn hQ hf
    hδc_pos ⟨le_rfl, by linarith [hν.1]⟩)).2.2.2.2
  exact hnot (adapFGMExitCond_of_le (isConvexInexactModelAt_iff.mp (hm _ hyc)).2.1 hxc le_rfl hge)
/-- Stepwise line-search scaling invariant along `IsUFGMTraj` for $\nu \in [0, 1)$. -/
theorem ufgm_step_scale_bound (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g)
    (hν_lt : ν < 1) (hε : 0 < ε) (hL0 : L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4))
    (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) :
    ∀ k : ℕ, Ls (k + 1) * (α (k + 1) / A (k + 1)) ^ ((1 - ν) / (1 + ν)) ≤
      2 * repairedHolderLip Lν ν 0 (ε / 4) := by
  have hTraj := (isUFGMTraj_iff.mp hUFGM).1; obtain ⟨hν, _, _⟩ := hasHolderSubgradOn_iff.mp hf
  obtain ⟨_, hA_pos, hL_pos⟩ := hTraj.mem_Q hQ
  obtain ⟨hA_nn, hα_pos, _, _⟩ := hTraj.pos_invariants
  have htr := isAdapFGMTraj_iff.mp hTraj; set p := (1 - ν) / (1 + ν)
  have hp_pos : 0 < p := div_pos (sub_pos.mpr hν_lt) (by linarith [hν.1])
  have hp_le1 : p ≤ 1 := (div_le_one (by linarith [hν.1])).mpr (by linarith [hν.1])
  set M := 2 * repairedHolderLip Lν ν 0 (ε / 4)
  have hstep_pos_is (k : ℕ) (hik : is k ≠ 0) : Ls (k + 1) * (α (k + 1) / A (k + 1)) ^ p ≤ M := by
    obtain ⟨hL2, hLc_lt⟩ := ufgm_prev_lip_lt hQ hf hε hUFGM hik
    set Lc := (2 : ℝ) ^ (((is k - 1 : ℕ) : ℤ) - 1) * Ls k; set αc := fgmAlpha Lc (A k)
    set Ac := A k + αc; have hLc_pos : 0 < Lc := mul_pos (zpow_pos two_pos _) (hL_pos k)
    have hαc_pos : 0 < αc := fgmAlpha_pos hLc_pos (hA_nn k)
    have hAc_pos : 0 < Ac := add_pos_of_nonneg_of_pos (hA_nn k) hαc_pos
    have h2Lc : Ls (k + 1) * (αc / Ac) ^ p ≤ M := by
      have h1 : Ls (k + 1) ≤ 2 * repairedHolderLip Lν ν 0 ((αc / Ac) * (ε / 4)) := by
        rw [show (αc / Ac) * (ε / 4) = αc * ε / (4 * Ac) by rw [div_mul_div_comm, mul_comm Ac]]
        linarith
      rwa [repairedHolderLip_mul_delta ⟨hν.1, hν_lt⟩ (by linarith [hν.1]) (div_pos hαc_pos
        hAc_pos) (by positivity), sub_zero, mul_div_assoc',
        le_div_iff₀ (Real.rpow_pos_of_pos (div_pos hαc_pos hAc_pos) p)] at h1
    have hα_le : α (k + 1) ≤ αc :=
      (htr.2.2.2.2.2.2.2 k).2.1 ▸ fgmAlpha_anti_left hLc_pos (by linarith) (hA_nn k)
    have hA1_pos : 0 < A (k + 1) := hA_pos (k + 1) (Nat.le_add_left 1 k)
    have hα1_pos : 0 < α (k + 1) := hα_pos k
    have hrat_le : α (k + 1) / A (k + 1) ≤ αc / Ac := by
      rw [div_le_div_iff₀ hA1_pos hAc_pos, (htr.2.2.2.2.2.2.2 k).2.2.1]
      dsimp only [Ac]; nlinarith [hA_nn k]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrat_le hp_pos.le)
      (hL_pos (k + 1)).le).trans h2Lc
  intro k; induction k with
  | zero =>
    rcases eq_or_ne (is 0) 0 with hi0 | hi_pos
    · have hL1 : Ls 1 = L0 / 2 := by
        rw [(htr.2.2.2.2.2.2.2 0).1, hi0, htr.2.2.2.2.2.2.1]; norm_num; ring
      have hA1 : A 1 = α 1 := by rw [(htr.2.2.2.2.2.2.2 0).2.2.1, htr.2.2.2.2.2.1, zero_add]
      rw [hL1, hA1, div_self (hα_pos 0).ne', Real.one_rpow, mul_one]; linarith
    · exact hstep_pos_is 0 hi_pos
  | succ m ih =>
    rcases eq_or_ne (is (m + 1)) 0 with hi0 | hi_pos
    · set L1 := Ls (m + 1); set L2 := Ls (m + 2); set α1 := α (m + 1); set α2 := α (m + 2)
      set A1 := A (m + 1); set A2 := A (m + 2); have hL1_p : 0 < L1 := hL_pos (m + 1)
      have hL2_p : 0 < L2 := hL_pos (m + 2); have hα1_p : 0 < α1 := hα_pos m
      have hα2_p : 0 < α2 := hα_pos (m + 1)
      have hA1_p : 0 < A1 := hA_pos (m + 1) (Nat.le_add_left 1 m)
      have hL2_eq : L2 = L1 / 2 := by
        dsimp only [L1, L2]; rw [(htr.2.2.2.2.2.2.2 (m + 1)).1, hi0]; norm_num; ring
      have hq1 : L1 * α1 ^ 2 = A1 := by
        have hq := fgmAlpha_quad_eq hL1_p (hA_nn m)
        rw [← (htr.2.2.2.2.2.2.2 m).2.1] at hq; linarith [(htr.2.2.2.2.2.2.2 m).2.2.1]
      have hq2 : L2 * α2 ^ 2 = A2 := by
        have hq := fgmAlpha_quad_eq hL2_p hA1_p.le
        rw [← (htr.2.2.2.2.2.2.2 (m + 1)).2.1] at hq; linarith [(htr.2.2.2.2.2.2.2 (m + 1)).2.2.1]
      have hA2_eq : A2 = A1 + α2 := (htr.2.2.2.2.2.2.2 (m + 1)).2.2.1
      have hA2_p : 0 < A2 := (by linarith); have hα1_le_α2 : α1 ≤ α2 := by
        have hL2α2 : 1 < L2 * α2 := (by nlinarith)
        have hdiff : (α1 - α2) * (L2 * (α1 + α2) - 1) < 0 := by nlinarith
        by_contra! hgt
        linarith [mul_pos (sub_pos.mpr hgt)
          (show 0 < L2 * (α1 + α2) - 1 by linarith [mul_pos hL2_p hα1_p])]
      have hrat2 : α2 / A2 ≤ 2 * (α1 / A1) := by
        rw [← hq2, ← hq1, hL2_eq,
          show α2 / (L1 / 2 * α2 ^ 2) = 2 / (L1 * α2) by field_simp [hL1_p.ne', hα2_p.ne'],
          show 2 * (α1 / (L1 * α1 ^ 2)) = 2 / (L1 * α1) by field_simp [hL1_p.ne', hα1_p.ne']]
        exact div_le_div_of_nonneg_left zero_le_two (mul_pos hL1_p hα1_p)
          (mul_le_mul_of_nonneg_left hα1_le_α2 hL1_p.le)
      have hrp : (α2 / A2) ^ p ≤ 2 * (α1 / A1) ^ p :=
        (Real.rpow_le_rpow (by positivity) hrat2 hp_pos.le).trans <|
          (Real.mul_rpow zero_le_two (by positivity)).trans_le <| mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le one_le_two hp_le1).trans_eq (Real.rpow_one 2))
            (by positivity)
      exact (mul_le_mul_of_nonneg_left hrp hL2_p.le).trans
        (by rw [hL2_eq, show L1 / 2 * (2 * (α1 / A1) ^ p) = L1 * (α1 / A1) ^ p by ring]; exact ih)
    · exact hstep_pos_is (m + 1) hi_pos
/-- Universal lower bound on $A_N$ along `IsUFGMTraj` ($q = 0$) when
$L_0 \le 2 L_{\mathrm{rep}}(L_\nu, \nu, 0, \varepsilon / 4)$. -/
theorem ufgm_A_N_lower_bound (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g) (hε : 0 < ε)
    (hL0 : L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4))
    (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) (hN : 1 ≤ N) :
    (N : ℝ) ^ ((1 + 3 * ν) / (1 + ν)) * ε ^ ((1 - ν) / (1 + ν)) /
      ((2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) ≤ A N := by
  have hTraj := (isUFGMTraj_iff.mp hUFGM).1; obtain ⟨hν, hLν, _⟩ := hasHolderSubgradOn_iff.mp hf
  obtain ⟨_, hA_pos, hL_pos⟩ := hTraj.mem_Q hQ
  obtain ⟨hA_nn, hα_pos, _, _⟩ := hTraj.pos_invariants; have htr := isAdapFGMTraj_iff.mp hTraj
  rcases eq_or_lt_of_le hν.2 with rfl | hν_lt
  · rw [repairedHolderLip_one Lν (ε / 4) zero_lt_two] at hL0; have hL_le : ∀ k, Ls k ≤ 2 * Lν :=
      Nat.rec (htr.2.2.2.2.2.2.1.symm ▸ hL0) fun k ih ↦ by
        rcases eq_or_ne (is k) 0 with hi0 | hi_pos
        · rw [(htr.2.2.2.2.2.2.2 k).1, hi0]; norm_num; linarith
        · obtain ⟨hL2, hLc_lt⟩ := ufgm_prev_lip_lt hQ hf hε hUFGM hi_pos
          rw [repairedHolderLip_one Lν _ zero_lt_two] at hLc_lt; linarith
    have hsq := fgm_A_ge_sq_div_eight hLν hN htr.2.2.2.2.2.1
      (fun k _ ↦ ⟨(htr.2.2.2.2.2.2.2 k).2.1, (htr.2.2.2.2.2.2.2 k).2.2.1⟩)
      (fun k _ ↦ ⟨hL_pos (k + 1), hL_le (k + 1)⟩)
    rw [show ((1 : ℝ) + 3 * 1) / (1 + 1) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      show ((1 : ℝ) - 1) / (1 + 1) = 0 by norm_num, Real.rpow_zero, mul_one,
      show ((2 : ℝ) + 4 * 1) / (1 + 1) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) / (1 + 1) = 1 by norm_num, Real.rpow_one, show (2 : ℝ) ^ 3 = 8 by norm_num]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith) 2)
      (by positivity)).trans hsq
  · have hscale := ufgm_step_scale_bound hQ hf hν_lt hε hL0 hUFGM; have hν0 : 0 ≤ ν := hν.1
    have h1p : 0 < 1 + ν := (by linarith); have h1m : 0 < 1 - ν := sub_pos.mpr hν_lt
    have h13 : 0 < 1 + 3 * ν := by linarith
    set p := (1 - ν) / (1 + ν); set γ := (1 + ν) / (1 + 3 * ν)
    have hγ_pos : 0 < γ := div_pos h1p h13
    have hγ_le1 : γ ≤ 1 := (div_le_one h13).mpr (by linarith)
    set M := 2 * repairedHolderLip Lν ν 0 (ε / 4)
    have hM_pos : 0 < M :=
      mul_pos two_pos (repairedHolderLip_pos hν hLν (by positivity) ⟨le_rfl, by linarith⟩)
    have hdiff_step : ∀ k : ℕ, γ / M ^ γ ≤ A (k + 1) ^ γ - A k ^ γ := fun k ↦ by
      set α1 := α (k + 1); set A0 := A k; set A1 := A (k + 1); set L1 := Ls (k + 1)
      have hα1 : 0 < α1 := hα_pos k; have hA0 : 0 ≤ A0 := hA_nn k
      have hA1 : 0 < A1 := hA_pos (k + 1) (Nat.le_add_left 1 k)
      have hL1 : 0 < L1 := hL_pos (k + 1)
      have hA1_eq : A1 = A0 + α1 := (htr.2.2.2.2.2.2.2 k).2.2.1
      have hq1 : L1 * α1 ^ 2 = A1 := by
        have hq := fgmAlpha_quad_eq hL1 hA0; rw [← (htr.2.2.2.2.2.2.2 k).2.1] at hq; linarith
      set s := α1 / A1; have hs : 0 < s := div_pos hα1 hA1
      have hsA : s * A1 = α1 := div_mul_cancel₀ α1 hA1.ne'
      have hmul_sq := mul_le_mul_of_nonneg_left (hscale k) (sq_nonneg α1)
      have hsp_s : s ^ 2 = s ^ p * s ^ (2 - p) := by
        rw [← Real.rpow_add hs, show p + (2 - p) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
      have h1_le : 1 ≤ M * A1 * s ^ (2 - p) := by
        have hrew : α1 ^ 2 * (L1 * s ^ p) = A1 * s ^ p := by
          calc α1 ^ 2 * (L1 * s ^ p) = (L1 * α1 ^ 2) * s ^ p := by ring
            _ = A1 * s ^ p := by rw [hq1]
        have hrhs : α1 ^ 2 * M = (M * A1 * s ^ (2 - p)) * (A1 * s ^ p) := by
          rw [← hsA, mul_pow, hsp_s]; ring
        rw [hrew, hrhs] at hmul_sq
        exact le_of_mul_le_mul_right (by linarith) (mul_pos hA1 (Real.rpow_pos_of_pos hs p))
      have hrγ := Real.rpow_le_rpow zero_le_one h1_le hγ_pos.le
      rw [Real.one_rpow, Real.mul_rpow (mul_nonneg hM_pos.le hA1.le) (by positivity),
        Real.mul_rpow hM_pos.le hA1.le, ← Real.rpow_mul hs.le,
        show (2 - p) * γ = 1 by dsimp only [p, γ]; field_simp; ring, Real.rpow_one] at hrγ
      set u0 := A0 / A1; have hu0_nn : 0 ≤ u0 := div_nonneg hA0 hA1.le
      have hbern : γ * s ≤ 1 - u0 ^ γ := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hγ_pos.le (sub_nonneg.mpr hγ_le1)
          hu0_nn zero_le_one (by ring)
        have h1mu : 1 - u0 = s := by dsimp only [u0, s]; rw [one_sub_div hA1.ne', hA1_eq]; ring
        rw [Real.one_rpow, mul_one, mul_one] at hgm; nlinarith
      have hmul_A1 := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hA1.le γ)
      rw [show A1 ^ γ * (1 - u0 ^ γ) = A1 ^ γ - A0 ^ γ by
        dsimp only [u0]
        rw [Real.div_rpow hA0 hA1.le, mul_sub, mul_one,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hA1 γ).ne']] at hmul_A1
      have hlow_step : γ / M ^ γ ≤ A1 ^ γ * (γ * s) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hM_pos γ)).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left hrγ hγ_pos.le])
      exact hlow_step.trans hmul_A1
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hdiff_step k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun k ↦ A k ^ γ) N, htr.2.2.2.2.2.1, Real.zero_rpow hγ_pos.ne',
      sub_zero] at hsum
    set r := (1 + 3 * ν) / (1 + ν); have hr_pos : 0 < r := div_pos h13 h1p
    have hden_le : (M ^ γ / γ) ^ r ≤
        (2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) / ε ^ p := by
      have hc := Real.rpow_le_rpow (by positivity) (ufgm_holder_const_rpow_le hν)
        (by positivity : 0 ≤ 1 / (1 + ν))
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul h13.le, ← Real.rpow_mul h1m.le, ← Real.rpow_mul h1p.le,
        ← Real.rpow_mul two_pos.le, show (1 + 3 * ν) * (1 / (1 + ν)) = r by dsimp only [r]; ring,
        show (1 - ν) * (1 / (1 + ν)) = p by dsimp only [p]; ring,
        show (2 + 2 * ν) * (1 / (1 + ν)) = r + p by dsimp only [r, p]; field_simp; ring,
        Real.rpow_add h1p] at hc
      have hc2 : ((1 + 3 * ν) / (1 + ν)) ^ r * ((1 - ν) / (1 + ν)) ^ p ≤
          (2 : ℝ) ^ (4 * ν * (1 / (1 + ν))) := by
        rw [Real.div_rpow h13.le h1p.le, Real.div_rpow h1m.le h1p.le, div_mul_div_comm,
          div_le_iff₀ (by positivity)]; linarith
      have h2_eq : 2 * (2 : ℝ) ^ p * (2 : ℝ) ^ (4 * ν * (1 / (1 + ν))) =
          (2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) := by
        nth_rw 1 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; dsimp only [p]; field_simp; ring
      have hLHS : (M ^ γ / γ) ^ r = 2 * (2 : ℝ) ^ p * (((1 + 3 * ν) / (1 + ν)) ^ r *
          ((1 - ν) / (1 + ν)) ^ p) * (Lν ^ (2 / (1 + ν)) / ε ^ p) := by
        have hMeq : M = 2 * (((1 - ν) / (1 + ν)) ^ p * (2 : ℝ) ^ p *
            (Lν ^ (2 / (1 + ν)) / ε ^ p)) := by
          dsimp only [M, p]; rw [repairedHolderLip_zero_eq hν hLν.le (by positivity),
            Optimization.holderQuadraticScale_def, show (2 : ℝ) * (ε / 4) = ε / 2 by ring,
            show (1 - ν) / ((1 + ν) * (ε / 2)) = ((1 - ν) / (1 + ν)) * (2 / ε) by
              field_simp [h1p.ne', hε.ne'], Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow zero_le_two hε.le]; ring
        rw [Real.div_rpow (Real.rpow_nonneg hM_pos.le _) hγ_pos.le, ← Real.rpow_mul hM_pos.le,
          show γ * r = 1 by dsimp only [γ, r]; field_simp, Real.rpow_one, div_eq_mul_inv,
          ← Real.inv_rpow hγ_pos.le,
          show γ⁻¹ = (1 + 3 * ν) / (1 + ν) by dsimp only [γ]; field_simp, hMeq]; ring
      rw [hLHS, ← h2_eq, ← mul_div_assoc']; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc2 (by positivity)) (by positivity)
    have hAN_pos : 0 < A N := hA_pos N hN
    have hfin := Real.rpow_le_rpow (by positivity)
      ((show (N : ℝ) / (M ^ γ / γ) = (N : ℝ) * (γ / M ^ γ) by
        field_simp [hγ_pos.ne']).trans_le hsum) hr_pos.le
    rw [← Real.rpow_mul hAN_pos.le, show γ * r = 1 by dsimp only [γ, r]; field_simp,
      Real.rpow_one, Real.div_rpow (Nat.cast_nonneg N) (by positivity)] at hfin
    exact ((div_div_eq_mul_div ((N : ℝ) ^ r)
      ((2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) (ε ^ p)).symm ▸
      div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hM_pos γ) hγ_pos) _) hden_le).trans
      hfin
end UFGMGrowth
/-- Universal Fast Gradient iteration-complexity expression
$2^{(3 + 5\nu)/(1 + 3\nu)} (L_\nu R^{1 + \nu} / \varepsilon)^{2/(1 + 3\nu)}$. -/
def ufgmComplexity (ν Lν R ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((3 + 5 * ν) / (1 + 3 * ν)) * (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν))
theorem ufgmComplexity_def (ν Lν R ε : ℝ) : ufgmComplexity ν Lν R ε =
    (2 : ℝ) ^ ((3 + 5 * ν) / (1 + 3 * ν)) * (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) := by rfl
@[simp, grind =] theorem ufgmComplexity_apply (ν Lν R ε : ℝ) : ufgmComplexity ν Lν R ε =
    (2 : ℝ) ^ ((3 + 5 * ν) / (1 + 3 * ν)) * (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) := by rfl
/-- Nonnegativity of `ufgmComplexity ν Lν R ε` for $L_\nu, R, \varepsilon \ge 0$. -/
theorem ufgmComplexity_nonneg {ν Lν R ε : ℝ} (hLν : 0 ≤ Lν) (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    0 ≤ ufgmComplexity ν Lν R ε := by rw [ufgmComplexity_apply]; positivity
/-- Non-smooth ($\nu = 0$) specialization `ufgmComplexity 0 L₀ R ε = 8 * (L₀ * R / ε) ^ 2`. -/
theorem ufgmComplexity_zero_nu (L₀ R ε : ℝ) : ufgmComplexity 0 L₀ R ε = 8 * (L₀ * R / ε) ^ 2 := by
  rw [ufgmComplexity_apply, show (3 + 5 * (0 : ℝ)) / (1 + 3 * 0) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, show (1 : ℝ) + 0 = 1 by norm_num, Real.rpow_one,
    show (2 : ℝ) / (1 + 3 * 0) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
section UFGMComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Set E}
  {ν Lν R ε L0 : ℝ} {f : E → ℝ} {g : E → E} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ}
  {xStar : E} {N : ℕ}
/-- Whenever $N \ge \mathrm{ufgmComplexity}\;\nu\;L_\nu\;R\;\varepsilon$ ($N \ge 1$),
$\frac{R^2}{A_N} \le \frac{\varepsilon}{2}$. -/
theorem ufgm_residual_le_half_eps (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g)
    (hR : 0 ≤ R) (hε : 0 < ε) (hL0 : L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4))
    (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) (hN : 1 ≤ N)
    (hComp : ufgmComplexity ν Lν R ε ≤ (N : ℝ)) : R ^ 2 / A N ≤ ε / 2 := by
  have hAN_pos : 0 < A N := (isUFGMTraj_iff.mp hUFGM).1.pos_invariants.2.2.1 N hN
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]; positivity
  · obtain ⟨hν, hLν, _⟩ := hasHolderSubgradOn_iff.mp hf
    have h1p : 0 < 1 + ν := (by linarith [hν.1]); have h13 : 0 < 1 + 3 * ν := by linarith [hν.1]
    have hlow := ufgm_A_N_lower_bound hQ hf hε hL0 hUFGM hN
    have hpow := Real.rpow_le_rpow (ufgmComplexity_nonneg hLν.le hR_pos.le hε.le) hComp
      (div_pos h13 h1p).le
    rw [ufgmComplexity_apply, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by positivity),
      show (3 + 5 * ν) / (1 + 3 * ν) * ((1 + 3 * ν) / (1 + ν)) = (3 + 5 * ν) / (1 + ν) by
        field_simp,
      show 2 / (1 + 3 * ν) * ((1 + 3 * ν) / (1 + ν)) = 2 / (1 + ν) by field_simp,
      Real.div_rpow (by positivity) hε.le, Real.mul_rpow hLν.le (by positivity),
      ← Real.rpow_mul hR_pos.le, show (1 + ν) * (2 / (1 + ν)) = (2 : ℕ) by push_cast; field_simp,
      Real.rpow_natCast] at hpow
    have h2_sp : (2 : ℝ) ^ ((3 + 5 * ν) / (1 + ν)) = 2 * (2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) := by
      nth_rw 2 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos]; congr 1; field_simp; ring
    have hε_sp : ε ^ (2 / (1 + ν)) = ε * ε ^ ((1 - ν) / (1 + ν)) := by
      nth_rw 2 [← Real.rpow_one ε]; rw [← Real.rpow_add hε]; congr 1; field_simp; ring
    rw [h2_sp, hε_sp] at hpow; have h2R_le : 2 * R ^ 2 / ε ≤
        (N : ℝ) ^ ((1 + 3 * ν) / (1 + ν)) * ε ^ ((1 - ν) / (1 + ν)) /
          ((2 : ℝ) ^ ((2 + 4 * ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) := by
      rw [div_le_div_iff₀ hε (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)] at *
      linarith
    have h2R_AN : 2 * R ^ 2 / ε ≤ A N := h2R_le.trans hlow
    rw [div_le_div_iff₀ hAN_pos two_pos]; rw [div_le_iff₀ hε] at h2R_AN; linarith
/-- Target $\varepsilon$-suboptimality of `IsUFGMTraj`: if $\frac{1}{2}\|x_0 - x_*\|^2 \le R^2$
and $N \ge \mathrm{ufgmComplexity}\;\nu\;L_\nu\;R\;\varepsilon$, then
$f(x_N) - f(x_*) \le \varepsilon$. -/
theorem ufgm_suboptimality_le_eps (hQ : Convex ℝ Q) (hf : HasHolderSubgradOn Q ν Lν f g)
    (hR : 0 ≤ R) (hε : 0 < ε) (hL0 : L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4))
    (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) (hxStar : xStar ∈ Q)
    (hR0 : 1 / 2 * ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N)
    (hComp : ufgmComplexity ν Lν R ε ≤ (N : ℝ)) : f (x N) - f xStar ≤ ε := by
  have hTraj := (isUFGMTraj_iff.mp hUFGM).1; have hpos := hTraj.pos_invariants
  have hν0 := (hasHolderSubgradOn_iff.mp hf).1.1
  have hMod : ∀ k, IsConvexInexactModelOn Q (α (k + 1) * ε / (4 * A (k + 1)))
      (repairedHolderLip Lν ν 0 (α (k + 1) * ε / (4 * A (k + 1)))) 0 f f
      (fun z w ↦ ⟪g w, z - w⟫_ℝ) := fun k ↦ by
    have hα1 := hpos.2.1 k; have hA1 := hpos.2.2.1 (k + 1) (Nat.le_add_left 1 k)
    exact isConvexInexactModelOn_of_hasHolderSubgradOn hQ hf (by positivity) ⟨le_rfl, by linarith⟩
  linarith [ufgm_zero_deg_accuracy_split hTraj hMod (fun _ _ ↦ rfl) hxStar hR0 hN,
    ufgm_residual_le_half_eps hQ hf hR hε hL0 hUFGM hN hComp]
/-- Universal iteration bound before stopping: whenever $\frac{R^2}{A_N} > \frac{\varepsilon}{2}$,
$N$ is at most the infimum of `ufgmComplexity ν Lν R ε` over admissible $(\nu, L_\nu)$. -/
theorem ufgm_iteration_bound (hQ : Convex ℝ Q) (hR : 0 ≤ R) (hε : 0 < ε)
    (hUFGM : IsUFGMTraj Q f g ε L0 x y u α A Ls is) (hN : 1 ≤ N) (hPreStop : ε / 2 < R ^ 2 / A N)
    (hAdm : ∃ ν ∈ Icc (0 : ℝ) 1, ∃ Lν > 0,
      HasHolderSubgradOn Q ν Lν f g ∧ L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4)) :
    (N : ℝ) ≤ sInf {c : ℝ | ∃ ν ∈ Icc (0 : ℝ) 1, ∃ Lν > 0,
      HasHolderSubgradOn Q ν Lν f g ∧ L0 ≤ 2 * repairedHolderLip Lν ν 0 (ε / 4) ∧
        c = ufgmComplexity ν Lν R ε} := by
  obtain ⟨ν₀, hν₀, Lν₀, hLν₀, hf₀, hL0₀⟩ := hAdm
  refine le_csInf ⟨ufgmComplexity ν₀ Lν₀ R ε, ν₀, hν₀, Lν₀, hLν₀, hf₀, hL0₀, rfl⟩ ?_
  rintro c ⟨ν, _, Lν, _, hf, hL0_le, rfl⟩; by_contra! hlt
  linarith [ufgm_residual_le_half_eps hQ hf hR hε hL0_le hUFGM hN hlt.le]
end UFGMComplexity
/-! ### 4. Non-smooth distance-objective instantiations -/
section NonSmoothDistance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E}
  {ε L0 : ℝ} {x y u : ℕ → E} {α A Ls : ℕ → ℝ} {is : ℕ → ℕ} {xStar : E} {N : ℕ}
private theorem ufgm_unitBall_nonSmooth_suboptimality
    (hf : HasHolderSubgradOn (Metric.closedBall (0 : E) 1) 0 2 f g) (hε : 0 < ε)
    (hL0 : L0 ≤ 16 / ε) (hUFGM : IsUFGMTraj (Metric.closedBall (0 : E) 1) f g ε L0 x y u α A Ls is)
    (hxStar : xStar ∈ Metric.closedBall (0 : E) 1) (hN : 1 ≤ N)
    (hSteps : 8 * (2 * Real.sqrt 2 / ε) ^ 2 ≤ (N : ℝ)) : f (x N) - f xStar ≤ ε := by
  have hx0_mem : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    (isAdapFGMTraj_iff.mp (isUFGMTraj_iff.mp hUFGM).1).2.1
  have hR0 : 1 / 2 * ‖x 0 - xStar‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx0_mem hxStar; have hsq : ‖x 0 - xStar‖ ^ 2 ≤
      4 := (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le (x 0) xStar] :
      ‖x 0 - xStar‖ ≤ 2) 2).trans_eq (by norm_num); rw [Real.sq_sqrt zero_le_two]; linarith
  have hL_rep : 2 * repairedHolderLip 2 0 0 (ε / 4) = 16 / ε := by
    rw [repairedHolderLip_def, paperHolderLip_def]; norm_num; ring
  exact ufgm_suboptimality_le_eps (convex_closedBall 0 1) hf (Real.sqrt_nonneg 2) hε
    (hL_rep.symm ▸ hL0) hUFGM hxStar hR0 hN
    ((ufgmComplexity_zero_nu 2 (Real.sqrt 2) ε).symm ▸ hSteps)
/-- UFGM $\varepsilon$-suboptimality on $\overline{B}(0, 1)$ for `bestApproxObj Apt`
with $\|A\| = 10$. -/
theorem ufgm_bestApproxObj_closedBall_suboptimality {Apt : E} (hApt : ‖Apt‖ = 10) (hε : 0 < ε)
    (hL0 : L0 ≤ 16 / ε) (hUFGM : IsUFGMTraj (Metric.closedBall (0 : E) 1) (bestApproxObj Apt)
      (normSubgrad Apt) ε L0 x y u α A Ls is) (hN : 1 ≤ N)
    (hSteps : 8 * (2 * Real.sqrt 2 / ε) ^ 2 ≤ (N : ℝ)) : bestApproxObj Apt (x N) - 9 ≤ ε := by
  obtain ⟨hxStar, _, hval⟩ := isMinOn_bestApproxObj_closedBall hApt; have hsub :=
    ufgm_unitBall_nonSmooth_suboptimality (hasHolderSubgradOn_bestApproxObj _ Apt) hε hL0 hUFGM
    hxStar hN hSteps; rwa [hval] at hsub
/-- Averaged subgradient selection $g(x) = \frac{1}{T}\sum_j \mathrm{normSubgrad}\;A_j\;x$. -/
def fermatTorricelliSubgrad {T : ℕ} (Pts : Fin T → E) (x : E) : E :=
  (1 / (T : ℝ)) • ∑ j : Fin T, normSubgrad (Pts j) x
theorem fermatTorricelliSubgrad_def {T : ℕ} (Pts : Fin T → E) :
    fermatTorricelliSubgrad Pts = fun x ↦ (1 / (T : ℝ)) • ∑ j : Fin T, normSubgrad (Pts j) x := by
  rfl
@[simp, grind =] theorem fermatTorricelliSubgrad_apply {T : ℕ} (Pts : Fin T → E) (x : E) :
    fermatTorricelliSubgrad Pts x = (1 / (T : ℝ)) • ∑ j : Fin T, normSubgrad (Pts j) x := by rfl
/-- For $T \ge 1$, `fermatTorricelliObj Pts` satisfies `HasHolderSubgradOn Q 0 2`. -/
theorem hasHolderSubgradOn_fermatTorricelliObj {T : ℕ} (hT : 0 < T) (Q : Set E)
    (Pts : Fin T → E) :
    HasHolderSubgradOn Q 0 2 (fermatTorricelliObj Pts) (fermatTorricelliSubgrad Pts) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; rw [hasHolderSubgradOn_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, zero_lt_two, fun x hx ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [Optimization.mem_subdiffOn_iff hx]; intro z _; have hsum := Finset.sum_le_sum fun j
      (_ : j ∈ Finset.univ) ↦ (Optimization.mem_hilbertSubdiff_iff.mp
      (normSubgrad_mem_hilbertSubdiff (Pts j) x)) z
    simp only [bestApproxObj_apply, Finset.sum_add_distrib, ← sum_inner] at hsum; have hmul :=
      mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / T); rwa [mul_add, ←
      real_inner_smul_left, ← fermatTorricelliObj_apply, ← fermatTorricelliSubgrad_apply, ←
      fermatTorricelliObj_apply] at hmul
  · rw [Real.rpow_zero, mul_one, fermatTorricelliSubgrad_apply, fermatTorricelliSubgrad_apply,
      ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum_norm :
        ‖∑ j : Fin T, (normSubgrad (Pts j) x - normSubgrad (Pts j) y)‖ ≤ (T : ℝ) * 2 :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
        (show ‖normSubgrad (Pts j) x - normSubgrad (Pts j) y‖ ≤ 2 from (norm_sub_le _ _).trans
          (by linarith [norm_normSubgrad_le_one (Pts j) x,
            norm_normSubgrad_le_one (Pts j) y]))).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans_eq
      (by field_simp [hT_pos.ne'])
/-- UFGM $\varepsilon$-suboptimality on $\overline{B}(0, 1)$ for `fermatTorricelliObj Pts`
($T \ge 1$). -/
theorem ufgm_fermatTorricelliObj_closedBall_suboptimality {T : ℕ} (hT : 0 < T) (Pts : Fin T → E)
    (hε : 0 < ε) (hL0 : L0 ≤ 16 / ε)
    (hUFGM : IsUFGMTraj (Metric.closedBall (0 : E) 1) (fermatTorricelliObj Pts)
      (fermatTorricelliSubgrad Pts) ε L0 x y u α A Ls is)
    (hxStar : xStar ∈ Metric.closedBall (0 : E) 1) (hN : 1 ≤ N)
    (hSteps : 8 * (2 * Real.sqrt 2 / ε) ^ 2 ≤ (N : ℝ)) :
    fermatTorricelliObj Pts (x N) - fermatTorricelliObj Pts xStar ≤ ε :=
  ufgm_unitBall_nonSmooth_suboptimality (hasHolderSubgradOn_fermatTorricelliObj hT _ Pts) hε hL0
    hUFGM hxStar hN hSteps
end NonSmoothDistance
/-- Concrete 2D non-smooth instantiation on $\overline{B}(0, 1) \subset \mathbb{R}^2$ with
$A = (10, 0)$ and $x_0 = (1/\sqrt{2}, 1/\sqrt{2})$ achieving $\|x_N - A\| - 9 \le \varepsilon$ in
$N \ge 8 (2 \sqrt{2} / \varepsilon)^2$ steps. -/
theorem exists_ufgm_bestApproxObj_dim2 {ε : ℝ} (hε : 0 < ε) :
    let E2 := EuclideanSpace ℝ (Fin 2); let Q : Set E2 := Metric.closedBall 0 1
    let Apt : E2 := WithLp.toLp 2 ![10, 0]
    let x0 : E2 := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    ‖Apt‖ = 10 ∧ x0 ∈ Q ∧ sInf (bestApproxObj Apt '' Q) = 9 ∧
      ∃ (x y u : ℕ → E2) (α A Ls : ℕ → ℝ) (is : ℕ → ℕ),
        x 0 = x0 ∧ IsUFGMTraj Q (bestApproxObj Apt) (normSubgrad Apt) ε (16 / ε) x y u α A Ls is ∧
          ∀ N : ℕ, 1 ≤ N → 8 * (2 * Real.sqrt 2 / ε) ^ 2 ≤ (N : ℝ) →
            bestApproxObj Apt (x N) - 9 ≤ ε := by
  intro E2 Q Apt x0; have hApt : ‖Apt‖ = 10 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Apt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rw [show (10 : ℝ) ^ 2 + 0 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx0_mem : x0 ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  obtain ⟨x, y, u, α, A, Ls, is, hx0_eq, hUFGM⟩ := exists_isUFGMTraj ⟨x0, hx0_mem⟩
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hx0_mem
    (hasHolderSubgradOn_bestApproxObj Q Apt) hε (by positivity : 0 < 16 / ε)
  exact ⟨hApt, hx0_mem, sInf_bestApproxObj_closedBall hApt, x, y, u, α, A, Ls, is, hx0_eq, hUFGM,
    fun N hN hSteps ↦ ufgm_bestApproxObj_closedBall_suboptimality hApt hε le_rfl hUFGM hN hSteps⟩
end Papers.arxiv_2405_16140
