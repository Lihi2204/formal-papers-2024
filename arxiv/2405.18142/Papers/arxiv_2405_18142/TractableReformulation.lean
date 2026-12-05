module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli, Anastasios Tsiamis, John
   Lygeros, "Data-Driven Distributionally Robust System Level Synthesis", arXiv:2405.18142 (v1),
   https://arxiv.org/abs/2405.18142. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18142.FiniteSample

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.ShellConcentration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Small-Gain Bound and Tractable Doubly Robust LP Reformulation (`arXiv:2405.18142v1`, Section IV)

This module formalizes Section IV and Appendices C–D of Micheli, Tsiamis, and Lygeros
(`arXiv:2405.18142v1`), plus the concrete Section VI 2-state LTI model-mismatch verification:

- **Lemma 4 (`small_gain_bound`)**: proves
  $\|\Delta\mathcal{M}\|_1 \le \max\{e_A, e_B\}$, $\|R_\Phi\|_1 \le (1 - \gamma)^{-1}$ under the
  small-gain condition $\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$ ($\gamma \in [0, 1)$), and
  $d_W(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}, \mathbb{P}_\pi^{\mathcal{M}}) \le
  \varepsilon(\gamma, \Phi, \kappa)$.
- **Piecewise-affine worst-case expectation duality (`appendix.tex`, lines 73–100)**:
  `piecewiseAffineEval`, `dualSlopeBound`, exact worst-case expectation reformulation
  `drWorstCaseCost_piecewiseAffine_eq` over $\mathcal{B}^\varepsilon(\bar{\mathbb{P}})$, and
  conservative $\mathrm{CVaR}_{1-\beta}$ slack reduction.
- **Theorem 3 (`tractable_worst_case_reformulation`)**:
  proves that the doubly robust linear program conservatively
  inner-approximates the DR problem and guarantees with probability at
  least $1 - \eta$ that (i) its objective (and optimal value $J^{RR}$) upper-bounds the true
  closed-loop cost of Problem (11) and (ii) the induced state-feedback controller satisfies the
  true closed-loop $\mathrm{CVaR}_{1-\beta}$ constraint of Problem (11).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18142

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 1. Small-gain resolvent norm bound and Lemma 4 -/

/-- Induced $\ell_1$ norm bound $\|\Delta\mathcal{M}\|_1 \le \max\{e_A, e_B\}$ under componentwise
matrix error bounds $\|\hat{A} - A\|_1 \le e_A$ and $\|\hat{B} - B\|_1 \le e_B$
(`eq:uncertainty_bounds_on_matrices`, `sections/SLS_fomulation.tex`, lines 94–104). -/
theorem modelMismatchMatrix_l1OpNorm_le {T n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A_hat : Matrix (Fin n) (Fin n) ℝ} {B_hat : Matrix (Fin n) (Fin m) ℝ}
    {e_A e_B : ℝ} (he_A_nn : 0 ≤ e_A)
    (hA : (A_hat - A).l1OpNorm ≤ e_A) (hB : (B_hat - B).l1OpNorm ≤ e_B) :
    (modelMismatchMatrix T A B A_hat B_hat).l1OpNorm ≤ max e_A e_B := by
  rw [l1OpNorm_le_iff (he_A_nn.trans (le_max_left e_A e_B))]
  intro col
  cases col with
  | inl p =>
    rcases p with ⟨τ, j⟩
    simp only [modelMismatchMatrix_def, batchModelMatrix_def, Matrix.fromCols_apply_inl,
      Fintype.sum_prod_type, Matrix.perfLiftMatrix_apply]
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte]
      exact (sum_abs_col_le_l1OpNorm (A_hat - A) j).trans (hA.trans (le_max_left e_A e_B))
    · intro t _ ht
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [ht]
    · intro hτ
      exact False.elim (hτ (Finset.mem_univ τ))
  | inr q =>
    rcases q with ⟨τ, j⟩
    simp only [modelMismatchMatrix_def, batchModelMatrix_def, Matrix.fromCols_apply_inr,
      Fintype.sum_prod_type, Matrix.perfLiftMatrix_apply]
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte]
      exact (sum_abs_col_le_l1OpNorm (B_hat - B) j).trans (hB.trans (le_max_right e_A e_B))
    · intro t _ ht
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [ht]
    · intro hτ
      exact False.elim (hτ (Finset.mem_univ τ))

/-- Under the small-gain condition $\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$ with
$\gamma \in [0, 1)$, the perturbation $\tilde{\Delta} = \Phi Z \Delta\mathcal{M}$ satisfies
$\|\tilde{\Delta}\|_1 \le \gamma$ and the resolvent satisfies $\|R_\Phi\|_1 \le (1 - \gamma)^{-1}$
(`sections/appendix.tex`, lines 41–50). -/
theorem slsResolvent_l1OpNorm_le {T n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A_hat : Matrix (Fin n) (Fin n) ℝ} {B_hat : Matrix (Fin n) (Fin m) ℝ}
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    {e_A e_B γ : ℝ} (he_A_nn : 0 ≤ e_A)
    (hA : (A_hat - A).l1OpNorm ≤ e_A) (hB : (B_hat - B).l1OpNorm ≤ e_B)
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hsg : max e_A e_B *
      (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ) :
    (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ *
      modelMismatchMatrix T A B A_hat B_hat).l1OpNorm ≤ γ ∧
    (slsResolvent T A B A_hat B_hat Φ_x Φ_u).l1OpNorm ≤ 1 / (1 - γ) := by
  set ΦZ := slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  set Δtilde := ΦZ * ΔM
  set RΦ := slsResolvent T A B A_hat B_hat Φ_x Φ_u
  have hΔM_le : ΔM.l1OpNorm ≤ max e_A e_B := modelMismatchMatrix_l1OpNorm_le he_A_nn hA hB
  have hΔtilde_le : Δtilde.l1OpNorm ≤ γ := by
    calc
      Δtilde.l1OpNorm ≤ ΦZ.l1OpNorm * ΔM.l1OpNorm := l1OpNorm_mul_le ΦZ ΔM
      _ ≤ ΦZ.l1OpNorm * max e_A e_B :=
          mul_le_mul_of_nonneg_left hΔM_le (Matrix.l1OpNorm_nonneg ΦZ)
      _ = max e_A e_B * ΦZ.l1OpNorm := mul_comm _ _
      _ ≤ γ := hsg.le
  refine ⟨hΔtilde_le, ?_⟩
  have h1sub_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [l1OpNorm_le_iff (by positivity)]
  intro col
  classical
  let e_col : TrajIdx T n m → ℝ := fun k ↦ if k = col then 1 else 0
  let u : TrajIdx T n m → ℝ := RΦ *ᵥ e_col
  have hu_col : ∀ r : TrajIdx T n m, u r = RΦ r col := by
    intro r
    simp [u, e_col, mulVec, dotProduct]
  have hsum_u : (∑ r : TrajIdx T n m, |RΦ r col|) = ‖toL1 u‖ := by
    rw [norm_toL1_eq_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hu_col r]
  have he_norm : ‖toL1 e_col‖ = 1 := by
    rw [norm_toL1_eq_sum, Finset.sum_eq_single col]
    · simp [e_col]
    · intro k _ hk
      simp [e_col, hk]
    · intro hc
      exact False.elim (hc (Finset.mem_univ col))
  have hright_inv := (slsResolvent_mul_one_add A B A_hat B_hat hΦx hΦu).2
  have hu_eq : u = e_col - Δtilde *ᵥ u := by
    have h1 : (1 + Δtilde) *ᵥ u = e_col := by
      dsimp only [u, Δtilde, ΦZ, ΔM, RΦ]
      rw [mulVec_mulVec, hright_inv, one_mulVec]
    rw [add_mulVec, one_mulVec] at h1
    ext r
    have hr := congrFun h1 r
    simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
    linarith
  have hnorm_ineq : ‖toL1 u‖ ≤ 1 + γ * ‖toL1 u‖ := by
    have htoL1_sub : toL1 u = toL1 e_col - toL1 (Δtilde *ᵥ u) := by
      ext r
      exact congrFun hu_eq r
    calc
      ‖toL1 u‖ = ‖toL1 e_col - toL1 (Δtilde *ᵥ u)‖ := by rw [htoL1_sub]
      _ ≤ ‖toL1 e_col‖ + ‖toL1 (Δtilde *ᵥ u)‖ := norm_sub_le _ _
      _ = 1 + ‖toL1 (Δtilde *ᵥ u)‖ := by rw [he_norm]
      _ ≤ 1 + Δtilde.l1OpNorm * ‖toL1 u‖ :=
          add_le_add_right (norm_toL1_mulVec_le Δtilde u) 1
      _ ≤ 1 + γ * ‖toL1 u‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hΔtilde_le (norm_nonneg _)) 1
  have hmul : ‖toL1 u‖ * (1 - γ) ≤ 1 := by linarith
  rw [hsum_u]
  exact (le_div_iff₀ h1sub_pos).mpr hmul

/-- Simplified convex small-gain ambiguity radius
$$\varepsilon(\gamma, \Phi, \kappa) :=
\frac{\gamma}{1 - \gamma} \frac{1}{N} \sum_{i=1}^N
\left\|\Phi \hat{\mathbf{w}}^i - \begin{bmatrix}\mathbf{x}^i \\ \mathbf{u}^i\end{bmatrix}\right\|_1
+ \frac{\kappa}{1 - \gamma} \|\Phi Z\|_1$$
from Lemma 4 (`sections/SLS_tractable_ref.tex`, line 22). -/
def smallGainRadius {N T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (γ : ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (κ : ℝ) : ℝ :=
  (γ / (1 - γ)) * ((1 / (N : ℝ)) * ∑ i : Fin N,
    ‖toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
      stackStateInput (x_sample i) (u_sample i))‖) +
  (κ / (1 - γ)) * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm

/-- Definitional unfolding of `smallGainRadius`. -/
theorem smallGainRadius_def {N T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (γ : ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (κ : ℝ) :
    smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ =
      (γ / (1 - γ)) * ((1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
          stackStateInput (x_sample i) (u_sample i))‖) +
      (κ / (1 - γ)) * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm := by
  rfl

/-- `smallGainRadius` upper-bounds the exact Theorem 2 distribution-shift expression under the
small-gain condition $\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$ (`sections/appendix.tex`,
lines 51–69). -/
theorem shiftRadius_le_smallGainRadius {N T n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A_hat : Matrix (Fin n) (Fin n) ℝ} {B_hat : Matrix (Fin n) (Fin m) ℝ}
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    {e_A e_B γ κ : ℝ} (he_A_nn : 0 ≤ e_A)
    (hA : (A_hat - A).l1OpNorm ≤ e_A) (hB : (B_hat - B).l1OpNorm ≤ e_B)
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (hsg : max e_A e_B *
      (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
        (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
          stackStateInput (x_sample i) (u_sample i)))‖ +
    (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
      Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm * κ ≤
    smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ := by
  obtain ⟨hΔ_le, hR_le⟩ := slsResolvent_l1OpNorm_le hΦx hΦu he_A_nn hA hB hγ hsg
  set RΦ := slsResolvent T A B A_hat B_hat Φ_x Φ_u
  set ΦZ := slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  have h1_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hprod1_le :
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ * ΔM).l1OpNorm ≤
        γ / (1 - γ) := by
    have hassoc :
        RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ * ΔM =
          RΦ * (ΦZ * ΔM) := by
      dsimp only [ΦZ]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    calc
      (RΦ * (ΦZ * ΔM)).l1OpNorm ≤ RΦ.l1OpNorm * (ΦZ * ΔM).l1OpNorm := l1OpNorm_mul_le _ _
      _ ≤ (1 / (1 - γ)) * γ :=
          mul_le_mul hR_le hΔ_le (Matrix.l1OpNorm_nonneg _) (by positivity)
      _ = γ / (1 - γ) := by ring
  have hprod2_le :
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm ≤
        (1 / (1 - γ)) * ΦZ.l1OpNorm := by
    have hassoc : RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ = RΦ * ΦZ := by
      dsimp only [ΦZ]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact (l1OpNorm_mul_le RΦ ΦZ).trans
      (mul_le_mul_of_nonneg_right hR_le (Matrix.l1OpNorm_nonneg ΦZ))
  rw [smallGainRadius_def]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, mul_comm (γ / (1 - γ)) (1 / (N : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (norm_toL1_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right hprod1_le (norm_nonneg _))
  · calc
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm * κ
          ≤ ((1 / (1 - γ)) * ΦZ.l1OpNorm) * κ :=
            mul_le_mul_of_nonneg_right hprod2_le hκ
      _ = (κ / (1 - γ)) * ΦZ.l1OpNorm := by ring

/-- **Lemma 4 (Small-gain bound,
`sections/SLS_tractable_ref.tex`, lines 15–23)**: if $d_W(\bar{\mathbb{P}}_{\mathbf{w}},
\mathbb{P}_{\mathbf{w}}) \le \kappa$ ($\kappa > 0$), $\gamma \in [0, 1)$, and
$\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$, then
$d_W(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}, \mathbb{P}_\pi^{\mathcal{M}}) \le
\varepsilon(\gamma, \Phi, \kappa)$. -/
theorem small_gain_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x₀ ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w))
    {e_A e_B γ κ : ℝ} (he_A_nn : 0 ≤ e_A)
    (hA : (A_hat - A).l1OpNorm ≤ e_A) (hB : (B_hat - B).l1OpNorm ≤ e_B)
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (hdw : wassersteinDist1
      (trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i)))
      (liftedDisturbanceLaw x₀ P_w) ≤ κ)
    (hsg : max e_A e_B *
      (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ) :
    wassersteinDist1
      (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ :=
  (distribution_shift_bound A B A_hat B_hat hΦx hΦu x₀ x_sample u_sample w_sample hdyn P_w hMom)
    |>.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hdw (Matrix.l1OpNorm_nonneg _))).trans
      (shiftRadius_le_smallGainRadius hΦx hΦu x_sample u_sample he_A_nn hA hB hγ hκ.le hsg))

/-! ### 2. Piecewise-affine functions, Mohajerin Esfahani–Kuhn duality, and Theorem 3 -/

/-- Pointwise evaluation of a finite maximum of affine pieces
$f(\mathbf{y}) = \max_{j \in \mathrm{Fin}\,K} (a_j \cdot \mathbf{y} + b_j)$
(`eq:cost_function` and `eq:constraint_function`, `sections/SLS_tractable_ref.tex`, lines 3–9). -/
def piecewiseAffineEval {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    (a : Fin K → ι → ℝ) (b : Fin K → ℝ) (y : L1Space ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin K ↦ a j ⬝ᵥ (WithLp.ofLp y : ι → ℝ) + b j)

/-- Definitional unfolding of `piecewiseAffineEval`. -/
theorem piecewiseAffineEval_def {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    (a : Fin K → ι → ℝ) (b : Fin K → ℝ) (y : L1Space ι) :
    piecewiseAffineEval a b y =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin K ↦ a j ⬝ᵥ (WithLp.ofLp y : ι → ℝ) + b j) := by
  rfl

/-- Dual $\ell_\infty$ slope constant $\max_{j \in \mathrm{Fin}\,K} \|a_j\|_\infty$
(`sections/SLS_tractable_ref.tex`, line 30). -/
def dualSlopeBound {ι : Type*} [Fintype ι] {K : ℕ}
    (a : Fin K → ι → ℝ) : ℝ :=
  (((Finset.univ.sup fun j : Fin K ↦ Finset.univ.sup fun p : ι ↦ ‖a j p‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `dualSlopeBound`. -/
theorem dualSlopeBound_def {ι : Type*} [Fintype ι] {K : ℕ}
    (a : Fin K → ι → ℝ) :
    dualSlopeBound a =
      (((Finset.univ.sup fun j : Fin K ↦ Finset.univ.sup fun p : ι ↦ ‖a j p‖₊) : ℝ≥0) : ℝ) := by
  rfl

/-- Nonnegativity of `dualSlopeBound`. -/
@[simp]
theorem dualSlopeBound_nonneg {ι : Type*} [Fintype ι] {K : ℕ}
    (a : Fin K → ι → ℝ) : 0 ≤ dualSlopeBound a :=
  NNReal.coe_nonneg _

/-- Entrywise bound `|a j p| ≤ dualSlopeBound a`. -/
theorem abs_le_dualSlopeBound {ι : Type*} [Fintype ι] {K : ℕ}
    (a : Fin K → ι → ℝ) (j : Fin K) (p : ι) :
    |a j p| ≤ dualSlopeBound a := by
  rw [dualSlopeBound_def]
  have h1 : ‖a j p‖₊ ≤ Finset.univ.sup fun q : ι ↦ ‖a j q‖₊ :=
    Finset.le_sup (f := fun q : ι ↦ ‖a j q‖₊) (Finset.mem_univ p)
  have h2 : (Finset.univ.sup fun q : ι ↦ ‖a j q‖₊) ≤
      Finset.univ.sup fun i : Fin K ↦ Finset.univ.sup fun q : ι ↦ ‖a i q‖₊ :=
    Finset.le_sup (f := fun i : Fin K ↦ Finset.univ.sup fun q : ι ↦ ‖a i q‖₊)
      (Finset.mem_univ j)
  exact (Real.norm_eq_abs (a j p)).symm.trans_le (NNReal.coe_le_coe.mpr (h1.trans h2))

/-- `piecewiseAffineEval a b` is `dualSlopeBound a`-Lipschitz with respect to the $\ell_1$ norm. -/
theorem lipschitzWith_piecewiseAffineEval {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    (a : Fin K → ι → ℝ) (b : Fin K → ℝ) :
    LipschitzWith ⟨dualSlopeBound a, dualSlopeBound_nonneg a⟩ (piecewiseAffineEval a b) := by
  refine LipschitzWith.of_le_add_mul _ fun y₁ y₂ ↦ ?_
  rw [piecewiseAffineEval_def, Finset.sup'_le_iff]
  intro j _
  have hle_y2 : a j ⬝ᵥ (WithLp.ofLp y₂ : ι → ℝ) + b j ≤ piecewiseAffineEval a b y₂ := by
    rw [piecewiseAffineEval_def]
    exact Finset.le_sup' (fun k : Fin K ↦ a k ⬝ᵥ (WithLp.ofLp y₂ : ι → ℝ) + b k)
      (Finset.mem_univ j)
  have hdiff :
      (a j ⬝ᵥ (WithLp.ofLp y₁ : ι → ℝ) + b j) -
        (a j ⬝ᵥ (WithLp.ofLp y₂ : ι → ℝ) + b j) ≤
      dualSlopeBound a * dist y₁ y₂ := by
    have hdot :
        (a j ⬝ᵥ (WithLp.ofLp y₁ : ι → ℝ) + b j) -
          (a j ⬝ᵥ (WithLp.ofLp y₂ : ι → ℝ) + b j) =
        ∑ p : ι, a j p * ((WithLp.ofLp y₁ : ι → ℝ) p - (WithLp.ofLp y₂ : ι → ℝ) p) := by
      simp only [dotProduct, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdot, dist_eq_norm, PiLp.norm_eq_of_L1]
    calc
      ∑ p : ι, a j p * ((WithLp.ofLp y₁ : ι → ℝ) p - (WithLp.ofLp y₂ : ι → ℝ) p)
          ≤ ∑ p : ι, |a j p * ((WithLp.ofLp y₁ : ι → ℝ) p - (WithLp.ofLp y₂ : ι → ℝ) p)| :=
            Finset.sum_le_sum fun p _ ↦ le_abs_self _
      _ = ∑ p : ι, |a j p| * |(WithLp.ofLp (y₁ - y₂) : ι → ℝ) p| :=
          Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
      _ ≤ ∑ p : ι, dualSlopeBound a * |(WithLp.ofLp (y₁ - y₂) : ι → ℝ) p| :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_right (abs_le_dualSlopeBound a j p) (abs_nonneg _)
      _ = dualSlopeBound a * ∑ p : ι, ‖(WithLp.ofLp (y₁ - y₂) : ι → ℝ) p‖ := by
          rw [← Finset.mul_sum]
          simp [Real.norm_eq_abs]
  change a j ⬝ᵥ (WithLp.ofLp y₁ : ι → ℝ) + b j ≤
    piecewiseAffineEval a b y₂ + dualSlopeBound a * dist y₁ y₂
  linarith

/-- Positive-part shifted piecewise-affine function `y ↦ max (piecewiseAffineEval c d y + t) 0` is
`dualSlopeBound c`-Lipschitz with respect to the $\ell_1$ norm. -/
theorem lipschitzWith_posPart_piecewiseAffineEval {ι : Type*} [Fintype ι] {K : ℕ} [NeZero K]
    (c : Fin K → ι → ℝ) (d : Fin K → ℝ) (t : ℝ) :
    LipschitzWith ⟨dualSlopeBound c, dualSlopeBound_nonneg c⟩
      (fun y : L1Space ι ↦ max (piecewiseAffineEval c d y + t) 0) := by
  have hbase := lipschitzWith_piecewiseAffineEval c d
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.dist_eq]
  have h1 := abs_max_sub_max_le_max
    (piecewiseAffineEval c d y₁ + t) 0 (piecewiseAffineEval c d y₂ + t) 0
  have h2 : |piecewiseAffineEval c d y₁ + t - (piecewiseAffineEval c d y₂ + t)| =
      dist (piecewiseAffineEval c d y₁) (piecewiseAffineEval c d y₂) := by
    rw [Real.dist_eq]
    ring_nf
  have hmax :
      |max (piecewiseAffineEval c d y₁ + t) 0 - max (piecewiseAffineEval c d y₂ + t) 0| ≤
        |piecewiseAffineEval c d y₁ + t - (piecewiseAffineEval c d y₂ + t)| := by
    simpa using h1
  rw [h2] at hmax
  exact hmax.trans (hbase.dist_le_mul y₁ y₂)

/-- Integral of any function over `predictiveEmpiricalLaw` equals the sample average
$\frac{1}{N} \sum_{i=1}^N f(\hat{\mathbf{y}}^i)$. -/
theorem integral_predictiveEmpiricalLaw_eq_avg {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (f : L1Space (TrajIdx T n m) → ℝ) :
    ∫ y, f y ∂(predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        f (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) := by
  let yHat : Fin N → L1Space (TrajIdx T n m) :=
    fun i ↦ toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))
  have hsum_int : ∀ s : Finset (Fin N),
      ∫ y, f y ∂(∑ i ∈ s, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (yHat i)) =
        ∑ i ∈ s, (1 / (N : ℝ)) * f (yHat i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j u hju ih =>
      have hint1 : Integrable f (((N : ℝ≥0∞)⁻¹) • Measure.dirac (yHat j)) :=
        (integrable_dirac (by simp)).smul_measure
          (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne N))
      have hint2 : Integrable f (∑ i ∈ u, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (yHat i)) := by
        clear hju ih
        induction u using Finset.induction_on with
        | empty => simp
        | insert k v hkv ihv =>
          rw [Finset.sum_insert hkv]
          exact ((integrable_dirac (by simp)).smul_measure
            (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne N))).add_measure ihv
      rw [Finset.sum_insert hju, integral_add_measure hint1 hint2, ih, Finset.sum_insert hju,
        integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
  rw [predictiveEmpiricalLaw_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  simp only [Fintype.card_fin]
  rw [hsum_int Finset.univ, ← Finset.mul_sum]

/-- **Exact Mohajerin Esfahani–Kuhn worst-case expectation identity** (`sections/appendix.tex`,
lines 75–80): for any nonempty trajectory space ($0 < n + m$), radius $\varepsilon \ge 0$, and
piecewise-affine cost $h(\mathbf{y}) = \max_j (a_j \cdot \mathbf{y} + b_j)$,
$$\sup_{\mathbb{Q} \in \mathcal{B}^\varepsilon(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}})}
\mathbb{E}^{\mathbb{Q}}[h(\mathbf{y})] =
\underline{\lambda} \, \varepsilon +
\frac{1}{N} \sum_{i=1}^N h(\hat{\mathbf{y}}^i).$$ -/
theorem drWorstCaseCost_piecewiseAffine_eq {N T n m N_J : ℕ} [NeZero N] [NeZero N_J]
    (hnm : 0 < n + m)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (a : Fin N_J → TrajIdx T n m → ℝ) (b : Fin N_J → ℝ) :
    drWorstCaseCost A_hat B_hat x_sample u_sample ε (piecewiseAffineEval a b) Φ_x Φ_u =
      dualSlopeBound a * ε +
        (1 / (N : ℝ)) * ∑ i : Fin N,
          piecewiseAffineEval a b
            (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) := by
  have hne_traj : Nonempty (TrajIdx T n m) := by
    by_cases hn : 0 < n
    · exact ⟨Sum.inl (0, ⟨0, hn⟩)⟩
    · have hm : 0 < m := by omega
      exact ⟨Sum.inr (0, ⟨0, hm⟩)⟩
  set P_emp := predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample with hP_emp_def
  set h := piecewiseAffineEval a b
  have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp := by
    rw [hP_emp_def, predictiveEmpiricalLaw_def]
    exact hasFiniteMoment_empirical _
  have hself_mem : P_emp ∈ wassersteinBall P_emp ε := by
    rw [mem_wassersteinBall_iff]
    refine ⟨inferInstance, (memLp_id_one_iff_hasFiniteMoment P_emp).mpr hMom_emp, ?_⟩
    rw [TauCeti.wassersteinEDist_self]
    exact zero_le
  have havg_eq := integral_predictiveEmpiricalLaw_eq_avg A_hat B_hat Φ_x Φ_u x_sample u_sample h
  have hbdd : BddAbove ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
      wassersteinBall P_emp ε) := by
    refine ⟨∫ y, h y ∂P_emp + dualSlopeBound a * ε, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε hQ
      (dualSlopeBound_nonneg a) (lipschitzWith_piecewiseAffineEval a b)).2
  rw [drWorstCaseCost_def, ← hP_emp_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨∫ y, h y ∂P_emp, ⟨P_emp, hself_mem, rfl⟩⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hle := (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε hQ
      (dualSlopeBound_nonneg a) (lipschitzWith_piecewiseAffineEval a b)).2
    linarith [havg_eq]
  · by_cases hε0 : ε = 0
    · subst hε0
      rw [mul_zero, zero_add, ← havg_eq]
      exact le_csSup hbdd ⟨P_emp, hself_mem, rfl⟩
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      obtain ⟨j_opt, _, hj_opt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin N_J ↦ Finset.univ.sup' Finset.univ_nonempty fun p : TrajIdx T n m ↦ |a j p|)
      obtain ⟨p_opt, _, hp_opt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun p : TrajIdx T n m ↦ |a j_opt p|)
      have hmax_eq : |a j_opt p_opt| = dualSlopeBound a := by
        rw [← hp_opt, ← hj_opt, dualSlopeBound_def,
          ← Finset.sup'_eq_sup Finset.univ_nonempty]
        have hcoe1 :
            (((Finset.univ.sup' Finset.univ_nonempty fun j : Fin N_J ↦
              Finset.univ.sup fun p : TrajIdx T n m ↦ ‖a j p‖₊) : ℝ≥0) : ℝ) =
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin N_J ↦
              (((Finset.univ.sup fun p : TrajIdx T n m ↦ ‖a j p‖₊) : ℝ≥0) : ℝ) := by
          simpa only [Function.comp_def] using
            Finset.apply_sup'_eq_sup'_comp
              (f := fun j : Fin N_J ↦ Finset.univ.sup fun p : TrajIdx T n m ↦ ‖a j p‖₊)
              (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
        rw [hcoe1]
        refine (Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_).symm
        rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
        have hcoe2 :
            (((Finset.univ.sup' Finset.univ_nonempty fun p : TrajIdx T n m ↦ ‖a j p‖₊) :
              ℝ≥0) : ℝ) =
            Finset.univ.sup' Finset.univ_nonempty fun p : TrajIdx T n m ↦
              ((‖a j p‖₊ : ℝ≥0) : ℝ) := by
          simpa only [Function.comp_def] using
            Finset.apply_sup'_eq_sup'_comp
              (f := fun p : TrajIdx T n m ↦ ‖a j p‖₊)
              (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
        rw [hcoe2]
        exact Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ Real.norm_eq_abs (a j p)
      classical
      let sgn : ℝ := if 0 ≤ a j_opt p_opt then 1 else -1
      have hsgn_abs : |sgn| = 1 := by
        dsimp only [sgn]
        split_ifs <;> norm_num
      have hsgn_mul : a j_opt p_opt * sgn = dualSlopeBound a := by
        rw [← hmax_eq]
        dsimp only [sgn]
        split_ifs with h0
        · rw [mul_one, abs_of_nonneg h0]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h0)]
      let dir : L1Space (TrajIdx T n m) := toL1 (fun p ↦ if p = p_opt then sgn else 0)
      have hdir_norm : ‖dir‖ = 1 := by
        dsimp only [dir]
        rw [norm_toL1_eq_sum, Finset.sum_eq_single p_opt]
        · simp [hsgn_abs]
        · intro p _ hp
          simp [hp]
        · intro hp
          exact False.elim (hp (Finset.mem_univ p_opt))
      have hint_P : Integrable h P_emp :=
        hMom_emp.integrable_of_lipschitzWith (lipschitzWith_piecewiseAffineEval a b)
      let affJ : L1Space (TrajIdx T n m) → ℝ :=
        fun y ↦ a j_opt ⬝ᵥ (WithLp.ofLp y : TrajIdx T n m → ℝ) + b j_opt
      have haff_eq : affJ = piecewiseAffineEval (K := 1) (fun _ ↦ a j_opt) (fun _ ↦ b j_opt) := by
        ext y
        simp [affJ, piecewiseAffineEval_def]
      have hint_aff : Integrable affJ P_emp := by
        rw [haff_eq]
        exact hMom_emp.integrable_of_lipschitzWith
          (lipschitzWith_piecewiseAffineEval (K := 1) (fun _ ↦ a j_opt) (fun _ ↦ b j_opt))
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let gapAll : ℝ := max (∫ y, (h y - affJ y) ∂P_emp) 0 + 1
      have hgap_pos : 0 < gapAll := by
        dsimp only [gapAll]
        positivity
      let α : ℝ := min (1 / 2) (δ / (2 * gapAll))
      have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
      have hα_lt_one : α < 1 := (min_le_left (1 / 2) (δ / (2 * gapAll))).trans_lt (by norm_num)
      have hα_gap_le : α * gapAll ≤ δ / 2 := by
        have hle := min_le_right (1 / 2) (δ / (2 * gapAll))
        have hmul := mul_le_mul_of_nonneg_right hle hgap_pos.le
        have hcancel : (δ / (2 * gapAll)) * gapAll = δ / 2 := by
          field_simp [hgap_pos.ne']
        exact hmul.trans_eq hcancel
      let shift : L1Space (TrajIdx T n m) → L1Space (TrajIdx T n m) :=
        fun y ↦ y + (ε / α) • dir
      have hshift_meas : Measurable shift := (continuous_id.add continuous_const).measurable
      let Q_mix : Measure (L1Space (TrajIdx T n m)) :=
        ENNReal.ofReal (1 - α) • P_emp + ENNReal.ofReal α • P_emp.map shift
      have hProb_Q : IsProbabilityMeasure Q_mix := by
        refine ⟨?_⟩
        simp only [Q_mix, FunLike.coe_add, Pi.add_apply, smul_apply,
          Measure.map_apply hshift_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
          smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (by linarith) hα_pos.le]
        ring_nf
        exact ENNReal.ofReal_one
      have hMom_map : TauCeti.HasFiniteMoment 1 (P_emp.map shift) := by
        have hLip_shift : LipschitzWith 1 shift :=
          LipschitzWith.of_dist_le_mul fun x y ↦ by simp [shift]
        exact hMom_emp.map (fun y ↦ measurable_const.edist measurable_id) hshift_meas hLip_shift
      have hMom_Q : TauCeti.HasFiniteMoment 1 Q_mix := by
        rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          one_ne_zero ENNReal.one_ne_top 0]
        simp only [Q_mix, ENNReal.toReal_one, ENNReal.rpow_one, lintegral_add_measure,
          lintegral_smul_measure]
        have h1 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          one_ne_zero ENNReal.one_ne_top 0 P_emp).mp hMom_emp
        have h2 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          one_ne_zero ENNReal.one_ne_top 0 (P_emp.map shift)).mp hMom_map
        simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1 h2
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2⟩
      have hW_Q : TauCeti.wassersteinEDist 1 P_emp Q_mix ≤ ENNReal.ofReal ε := by
        let diagMap : L1Space (TrajIdx T n m) →
          L1Space (TrajIdx T n m) × L1Space (TrajIdx T n m) := fun y ↦ (id y, id y)
        let shMap : L1Space (TrajIdx T n m) →
          L1Space (TrajIdx T n m) × L1Space (TrajIdx T n m) := fun y ↦ (id y, shift y)
        have hdiag_meas : Measurable diagMap := measurable_id.prodMk measurable_id
        have hsh_meas : Measurable shMap := measurable_id.prodMk hshift_meas
        let π_id := P_emp.map diagMap
        let π_sh := P_emp.map shMap
        let π_mix := ENNReal.ofReal (1 - α) • π_id + ENNReal.ofReal α • π_sh
        have hcoupl : TauCeti.IsCoupling π_mix P_emp Q_mix := by
          refine ⟨?_, ?_⟩
          · ext s hs
            rw [Measure.fst_apply hs]
            simp only [π_mix, π_id, π_sh, FunLike.coe_add, Pi.add_apply, smul_apply,
              Measure.map_apply hdiag_meas (measurable_fst hs),
              Measure.map_apply hsh_meas (measurable_fst hs), smul_eq_mul]
            have hp1 : diagMap ⁻¹' (Prod.fst ⁻¹' s) = s := rfl
            have hp2 : shMap ⁻¹' (Prod.fst ⁻¹' s) = s := rfl
            rw [hp1, hp2, ← add_mul, ← ENNReal.ofReal_add (by linarith) hα_pos.le]
            ring_nf
            rw [ENNReal.ofReal_one, one_mul]
          · ext s hs
            rw [Measure.snd_apply hs]
            simp only [π_mix, π_id, π_sh, Q_mix, FunLike.coe_add, Pi.add_apply, smul_apply,
              Measure.map_apply hdiag_meas (measurable_snd hs),
              Measure.map_apply hsh_meas (measurable_snd hs),
              Measure.map_apply hshift_meas hs]
            rfl
        refine (TauCeti.wassersteinEDist_le hcoupl 1).trans ?_
        rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
        simp only [π_mix, π_id, π_sh, lintegral_add_measure, lintegral_smul_measure,
          eNorm_eq_self]
        rw [lintegral_map measurable_edist hdiag_meas,
          lintegral_map measurable_edist hsh_meas]
        have hid0 : (∫⁻ y, edist (diagMap y).1 (diagMap y).2 ∂P_emp) = 0 := by simp [diagMap]
        have hsh_const :
            (∫⁻ y, edist (shMap y).1 (shMap y).2 ∂P_emp) = ENNReal.ofReal (ε / α) := by
          have hpt : ∀ y, edist (shMap y).1 (shMap y).2 = ENNReal.ofReal (ε / α) := fun y ↦ by
            dsimp only [shMap, id_eq]
            rw [edist_dist, dist_eq_norm]
            have hsub_y : y - shift y = -((ε / α) • dir) := by
              dsimp only [shift]
              abel
            rw [hsub_y, norm_neg, norm_smul, hdir_norm, mul_one,
              Real.norm_of_nonneg (div_nonneg hε hα_pos.le)]
          simp [hpt]
        rw [hid0, smul_zero, zero_add, hsh_const, smul_eq_mul, ← ENNReal.ofReal_mul hα_pos.le,
          mul_div_cancel₀ _ hα_pos.ne']
      have hQ_mem : Q_mix ∈ wassersteinBall P_emp ε := by
        rw [mem_wassersteinBall_iff]
        exact ⟨hProb_Q, (memLp_id_one_iff_hasFiniteMoment Q_mix).mpr hMom_Q, hW_Q⟩
      have hint_map : Integrable h (P_emp.map shift) :=
        hMom_map.integrable_of_lipschitzWith (lipschitzWith_piecewiseAffineEval a b)
      have hint_Q_eq :
          ∫ y, h y ∂Q_mix =
            (1 - α) * ∫ y, h y ∂P_emp + α * ∫ y, h (shift y) ∂P_emp := by
        dsimp only [Q_mix]
        rw [integral_add_measure (hint_P.smul_measure ENNReal.ofReal_ne_top)
            (hint_map.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hα_pos.le,
          integral_map hshift_meas.aemeasurable
            (lipschitzWith_piecewiseAffineEval a b).continuous.aestronglyMeasurable,
          smul_eq_mul, smul_eq_mul]
      have hshift_lb : ∀ y : L1Space (TrajIdx T n m),
          affJ y + (ε / α) * dualSlopeBound a ≤ h (shift y) := by
        intro y
        dsimp only [h, affJ]
        rw [piecewiseAffineEval_def]
        refine (le_of_eq ?_).trans
          (Finset.le_sup' (fun j : Fin N_J ↦ a j ⬝ᵥ (WithLp.ofLp (shift y) : _ → ℝ) + b j)
            (Finset.mem_univ j_opt))
        have hdot_dir : a j_opt ⬝ᵥ (WithLp.ofLp dir : TrajIdx T n m → ℝ) = dualSlopeBound a := by
          dsimp only [dir]
          rw [dotProduct, Finset.sum_eq_single p_opt]
          · simp [hsgn_mul]
          · intro p _ hp
            simp [hp]
          · intro hp
            exact False.elim (hp (Finset.mem_univ p_opt))
        have hlin : a j_opt ⬝ᵥ (WithLp.ofLp (shift y) : TrajIdx T n m → ℝ) =
            a j_opt ⬝ᵥ (WithLp.ofLp y : TrajIdx T n m → ℝ) + (ε / α) * dualSlopeBound a := by
          dsimp only [shift]
          rw [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
            smul_eq_mul, hdot_dir]
        linarith
      have hint_lb :
          ∫ y, affJ y ∂P_emp + (ε / α) * dualSlopeBound a ≤ ∫ y, h (shift y) ∂P_emp := by
        have hint_lhs : Integrable (fun y ↦ affJ y + (ε / α) * dualSlopeBound a) P_emp :=
          hint_aff.add (integrable_const _)
        have hint_rhs : Integrable (fun y ↦ h (shift y)) P_emp :=
          (integrable_map_measure
            (lipschitzWith_piecewiseAffineEval a b).continuous.aestronglyMeasurable
            hshift_meas.aemeasurable).mp hint_map
        calc
          ∫ y, affJ y ∂P_emp + (ε / α) * dualSlopeBound a
              = ∫ y, (affJ y + (ε / α) * dualSlopeBound a) ∂P_emp := by
                rw [integral_add hint_aff (integrable_const _)]
                simp [Measure.real]
          _ ≤ ∫ y, h (shift y) ∂P_emp := integral_mono hint_lhs hint_rhs hshift_lb
      have hgap_ge : ∫ y, h y ∂P_emp - ∫ y, affJ y ∂P_emp ≤ gapAll := by
        have hsub : ∫ y, (h y - affJ y) ∂P_emp = ∫ y, h y ∂P_emp - ∫ y, affJ y ∂P_emp :=
          integral_sub hint_P hint_aff
        dsimp only [gapAll]
        linarith [le_max_left (∫ y, (h y - affJ y) ∂P_emp) 0]
      have hα_mul : α * ((ε / α) * dualSlopeBound a) = dualSlopeBound a * ε := by
        field_simp [hα_pos.ne']
      have hQ_lb : dualSlopeBound a * ε + ∫ y, h y ∂P_emp - δ ≤ ∫ y, h y ∂Q_mix := by
        nlinarith [hint_Q_eq, hint_lb, hgap_ge, hα_gap_le, hα_mul, hα_pos, hδ]
      have hle_sup : ∫ y, h y ∂Q_mix ≤
          sSup ((fun Q : Measure (L1Space (TrajIdx T n m)) ↦ ∫ y, h y ∂Q) ''
            wassersteinBall P_emp ε) :=
        le_csSup hbdd ⟨Q_mix, hQ_mem, rfl⟩
      linarith [havg_eq, hQ_lb, hle_sup]

/-- **Exact Mohajerin Esfahani–Kuhn worst-case positive-part expectation identity**
(`sections/appendix.tex`, lines 94–99): for $0 < n + m$, $\varepsilon \ge 0$, and piecewise-affine
constraint $g(\mathbf{y}) = \max_l (c_l \cdot \mathbf{y} + d_l)$,
$$\sup_{\mathbb{Q} \in \mathcal{B}^\varepsilon(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}})}
\mathbb{E}^{\mathbb{Q}}\bigl[(g(\mathbf{y}) + t)_+\bigr] =
\underline{\theta} \, \varepsilon +
\frac{1}{N} \sum_{i=1}^N \bigl(g(\hat{\mathbf{y}}^i) + t\bigr)_+.$$ -/
theorem drWorstCaseCost_posPart_piecewiseAffine_eq {N T n m N_L : ℕ} [NeZero N] [NeZero N_L]
    (hnm : 0 < n + m)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (c : Fin N_L → TrajIdx T n m → ℝ) (d : Fin N_L → ℝ) (t : ℝ) :
    drWorstCaseCost A_hat B_hat x_sample u_sample ε
      (fun y ↦ max (piecewiseAffineEval c d y + t) 0) Φ_x Φ_u =
      dualSlopeBound c * ε +
        (1 / (N : ℝ)) * ∑ i : Fin N,
          max (piecewiseAffineEval c d
            (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) + t) 0 := by
  let c' : Fin (N_L + 1) → TrajIdx T n m → ℝ := Fin.cases 0 c
  let d' : Fin (N_L + 1) → ℝ := Fin.cases 0 (fun l ↦ d l + t)
  have hfn_eq : (fun y : L1Space (TrajIdx T n m) ↦ max (piecewiseAffineEval c d y + t) 0) =
      piecewiseAffineEval c' d' := by
    ext y
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · have hle_sub : piecewiseAffineEval c d y ≤ piecewiseAffineEval c' d' y - t := by
          rw [piecewiseAffineEval_def, Finset.sup'_le_iff]
          intro l _
          have hl : c' l.succ ⬝ᵥ (WithLp.ofLp y : TrajIdx T n m → ℝ) + d' l.succ ≤
              piecewiseAffineEval c' d' y := by
            rw [piecewiseAffineEval_def]
            exact Finset.le_sup' (fun j : Fin (N_L + 1) ↦ c' j ⬝ᵥ _ + d' j)
              (Finset.mem_univ l.succ)
          dsimp only [c', d', Fin.cases_succ] at hl
          linarith
        linarith
      · have h0 : c' 0 ⬝ᵥ (WithLp.ofLp y : TrajIdx T n m → ℝ) + d' 0 ≤
            piecewiseAffineEval c' d' y := by
          rw [piecewiseAffineEval_def]
          exact Finset.le_sup' (fun j : Fin (N_L + 1) ↦ c' j ⬝ᵥ _ + d' j) (Finset.mem_univ 0)
        simpa [c', d'] using h0
    · rw [piecewiseAffineEval_def, Finset.sup'_le_iff]
      intro j _
      refine Fin.cases ?_ (fun l ↦ ?_) j
      · simp [c', d']
      · dsimp only [c', d', Fin.cases_succ]
        have hl : c l ⬝ᵥ (WithLp.ofLp y : TrajIdx T n m → ℝ) + d l ≤
            piecewiseAffineEval c d y := by
          rw [piecewiseAffineEval_def]
          exact Finset.le_sup' (fun k : Fin N_L ↦ c k ⬝ᵥ _ + d k) (Finset.mem_univ l)
        exact (by linarith : c l ⬝ᵥ (WithLp.ofLp y : _ → ℝ) + (d l + t) ≤
          piecewiseAffineEval c d y + t).trans (le_max_left _ 0)
  have hslope_eq : dualSlopeBound c' = dualSlopeBound c := by
    rw [dualSlopeBound_def, dualSlopeBound_def]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j _ ↦ Fin.cases ?_ (fun l ↦ ?_) j
      · simp [c']
      · simpa [c'] using Finset.le_sup
          (f := fun k : Fin N_L ↦ Finset.univ.sup fun p : TrajIdx T n m ↦ ‖c k p‖₊)
          (Finset.mem_univ l)
    · refine Finset.sup_le fun l _ ↦ ?_
      simpa [c'] using Finset.le_sup
        (f := fun j : Fin (N_L + 1) ↦ Finset.univ.sup fun p : TrajIdx T n m ↦ ‖c' j p‖₊)
        (Finset.mem_univ l.succ)
  rw [hfn_eq,
    drWorstCaseCost_piecewiseAffine_eq hnm A_hat B_hat Φ_x Φ_u x_sample u_sample hε c' d',
    hslope_eq]
  simp only [← hfn_eq]

/-! ### 3. Doubly robust LP formulation and Theorem 3 -/

/-- Objective value $\underline{\lambda}\, \underline{\varepsilon} + \frac{1}{N} \sum_{i=1}^N s_i$
of the doubly robust program (`\label{eq:JRR_problem}`, `sections/SLS_tractable_ref.tex`,
line 36). -/
def doublyRobustObj {N T n m N_J : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (κ : ℝ) (a : Fin N_J → TrajIdx T n m → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (γ : ℝ) (s : Fin N → ℝ) : ℝ :=
  dualSlopeBound a * smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ +
    (1 / (N : ℝ)) * ∑ i : Fin N, s i

/-- Definitional unfolding of `doublyRobustObj`. -/
theorem doublyRobustObj_def {N T n m N_J : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (κ : ℝ) (a : Fin N_J → TrajIdx T n m → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (γ : ℝ) (s : Fin N → ℝ) :
    doublyRobustObj A_hat B_hat x_sample u_sample κ a Φ_x Φ_u γ s =
      dualSlopeBound a * smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ +
        (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
  rfl

/-- Feasibility of a decision $(\Phi_x, \Phi_u, \gamma, s, q, t)$ for the doubly robust program
(`eq:JRR_problem`, `sections/SLS_tractable_ref.tex`, lines 33–48):
- causality and nominal SLS achievability (`eq:causality`, `eq:SLS_dynamics_constraint_nominal`),
- small-gain bound $\gamma \in [0, 1)$ and $\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$
  (`eq:constraint_on_gamma`),
- piecewise-affine cost epigraph $a_j \cdot \hat{\mathbf{y}}^i + b_j \le s_i$,
- piecewise-affine CVaR epigraph $\underline{\theta}\, \underline{\varepsilon} +
  \frac{1}{N} \sum_{i=1}^N q_i \le t \beta$ and
  $(c_l \cdot \hat{\mathbf{y}}^i + d_l + t)_+ \le q_i$. -/
def IsDoublyRobustFeasible {N T n m N_J N_L : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (e_A e_B κ β : ℝ)
    (a : Fin N_J → TrajIdx T n m → ℝ) (b : Fin N_J → ℝ)
    (c : Fin N_L → TrajIdx T n m → ℝ) (d : Fin N_L → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (γ : ℝ) (s q : Fin N → ℝ) (t : ℝ) : Prop :=
  IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
  γ ∈ Set.Ico (0 : ℝ) 1 ∧
  max e_A e_B * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ ∧
  (∀ (i : Fin N) (j : Fin N_J),
    a j ⬝ᵥ predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) + b j ≤ s i) ∧
  dualSlopeBound c * smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ +
    (1 / (N : ℝ)) * ∑ i : Fin N, q i ≤ t * β ∧
  (∀ (i : Fin N) (l : Fin N_L),
    max (c l ⬝ᵥ predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) + d l + t) 0 ≤
      q i)

/-- Definitional characterization of `IsDoublyRobustFeasible`. -/
theorem isDoublyRobustFeasible_iff {N T n m N_J N_L : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (e_A e_B κ β : ℝ)
    (a : Fin N_J → TrajIdx T n m → ℝ) (b : Fin N_J → ℝ)
    (c : Fin N_L → TrajIdx T n m → ℝ) (d : Fin N_L → ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (γ : ℝ) (s q : Fin N → ℝ) (t : ℝ) :
    IsDoublyRobustFeasible A_hat B_hat x_sample u_sample e_A e_B κ β a b c d Φ_x Φ_u γ s q t ↔
      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
      γ ∈ Set.Ico (0 : ℝ) 1 ∧
      max e_A e_B * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ ∧
      (∀ (i : Fin N) (j : Fin N_J),
        a j ⬝ᵥ predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) + b j ≤ s i) ∧
      dualSlopeBound c * smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ +
        (1 / (N : ℝ)) * ∑ i : Fin N, q i ≤ t * β ∧
      (∀ (i : Fin N) (l : Fin N_L),
        max (c l ⬝ᵥ predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) + d l + t)
          0 ≤ q i) := by
  rfl

/-- Optimal value $J^{RR}$ of the doubly robust program (`eq:JRR_problem`,
`sections/SLS_tractable_ref.tex`, lines 35–36), defined as the infimum of `doublyRobustObj` over all
feasible decisions $(\Phi_x, \Phi_u, \gamma, s, q, t)$. -/
def doublyRobustOptimalValue {N T n m N_J N_L : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (e_A e_B κ β : ℝ)
    (a : Fin N_J → TrajIdx T n m → ℝ) (b : Fin N_J → ℝ)
    (c : Fin N_L → TrajIdx T n m → ℝ) (d : Fin N_L → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Φ_x Φ_u γ s q t,
    IsDoublyRobustFeasible A_hat B_hat x_sample u_sample e_A e_B κ β a b c d Φ_x Φ_u γ s q t ∧
    doublyRobustObj A_hat B_hat x_sample u_sample κ a Φ_x Φ_u γ s = v}

/-- Definitional unfolding of `doublyRobustOptimalValue`. -/
theorem doublyRobustOptimalValue_def {N T n m N_J N_L : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (e_A e_B κ β : ℝ)
    (a : Fin N_J → TrajIdx T n m → ℝ) (b : Fin N_J → ℝ)
    (c : Fin N_L → TrajIdx T n m → ℝ) (d : Fin N_L → ℝ) :
    doublyRobustOptimalValue A_hat B_hat x_sample u_sample e_A e_B κ β a b c d =
      sInf {v : ℝ | ∃ Φ_x Φ_u γ s q t,
        IsDoublyRobustFeasible A_hat B_hat x_sample u_sample e_A e_B κ β a b c d
          Φ_x Φ_u γ s q t ∧
        doublyRobustObj A_hat B_hat x_sample u_sample κ a Φ_x Φ_u γ s = v} := by
  rfl

/-- **Conservative DR inner-approximation (`sections/appendix.tex`, lines 73–115)**: every
decision $(\Phi_x, \Phi_u, \gamma, s, q, t)$ feasible for the doubly robust program
(`eq:JRR_problem`) is feasible for the distributionally robust problem (`eq:DR_problem`) at radius
$\underline{\varepsilon} = \varepsilon(\gamma, \Phi, \kappa)$ and satisfies
$\hat{J}^{DR}(\Phi) \le J^{RR}(\Phi, \gamma, s)$. -/
theorem isDRFeasible_and_cost_le_of_doublyRobustFeasible
    {N T n m N_J N_L : ℕ} [NeZero N] [NeZero N_J] [NeZero N_L]
    (hnm : 0 < n + m)
    {A_hat : Matrix (Fin n) (Fin n) ℝ} {B_hat : Matrix (Fin n) (Fin m) ℝ}
    {x_sample : Fin N → Fin (T + 1) → Fin n → ℝ}
    {u_sample : Fin N → Fin (T + 1) → Fin m → ℝ}
    {e_A e_B κ β : ℝ} (hκ : 0 ≤ κ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {a : Fin N_J → TrajIdx T n m → ℝ} {b : Fin N_J → ℝ}
    {c : Fin N_L → TrajIdx T n m → ℝ} {d : Fin N_L → ℝ}
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    {γ : ℝ} {s q : Fin N → ℝ} {t : ℝ}
    (hFeas : IsDoublyRobustFeasible A_hat B_hat x_sample u_sample e_A e_B κ β
      a b c d Φ_x Φ_u γ s q t) :
    IsDRFeasible A_hat B_hat x_sample u_sample
      (smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ) β
      (piecewiseAffineEval a b) (piecewiseAffineEval c d) Φ_x Φ_u ∧
    drWorstCaseCost A_hat B_hat x_sample u_sample
      (smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ)
      (piecewiseAffineEval a b) Φ_x Φ_u ≤
      doublyRobustObj A_hat B_hat x_sample u_sample κ a Φ_x Φ_u γ s := by
  rw [isDoublyRobustFeasible_iff] at hFeas
  rcases hFeas with ⟨hAch, hγ, _, hs, hq_sum, hq⟩
  set ε_bar := smallGainRadius A_hat B_hat x_sample u_sample γ Φ_x Φ_u κ with hε_def
  have h1_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hε_nn : 0 ≤ ε_bar := by
    rw [hε_def, smallGainRadius_def]
    have hγ_nn : 0 ≤ γ := hγ.1
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (div_nonneg hγ_nn h1_pos.le)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · exact mul_nonneg (div_nonneg hκ h1_pos.le) (Matrix.l1OpNorm_nonneg _)
  set P_emp := predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample with hP_emp_def
  have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp := by
    rw [hP_emp_def, predictiveEmpiricalLaw_def]
    exact hasFiniteMoment_empirical _
  refine ⟨?_, ?_⟩
  · rw [isDRFeasible_iff]
    refine ⟨hAch, ?_, fun Q hQ ↦ ?_⟩
    · refine ⟨∫ y, piecewiseAffineEval a b y ∂P_emp + dualSlopeBound a * ε_bar, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      exact (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε_nn hQ
        (dualSlopeBound_nonneg a) (lipschitzWith_piecewiseAffineEval a b)).2
    · have hQ' := hQ
      rw [mem_wassersteinBall_iff] at hQ'
      have : IsProbabilityMeasure Q := hQ'.1
      have hMomQ : TauCeti.HasFiniteMoment 1 Q :=
        (memLp_id_one_iff_hasFiniteMoment Q).mp hQ'.2.1
      have hintQ : Integrable (piecewiseAffineEval c d) Q :=
        hMomQ.integrable_of_lipschitzWith (lipschitzWith_piecewiseAffineEval c d)
      refine ⟨hintQ, ?_⟩
      refine (cvar1Sub_le_cvarShiftObj hintQ hβ t).trans ?_
      rw [ChanceConstrained.cvarShiftObj_def]
      have hbdd_pos : BddAbove ((fun R : Measure (L1Space (TrajIdx T n m)) ↦
          ∫ y, max (piecewiseAffineEval c d y + t) 0 ∂R) '' wassersteinBall P_emp ε_bar) := by
        refine ⟨∫ y, max (piecewiseAffineEval c d y + t) 0 ∂P_emp +
          dualSlopeBound c * ε_bar, ?_⟩
        rintro _ ⟨R, hR, rfl⟩
        exact (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε_nn hR
          (dualSlopeBound_nonneg c) (lipschitzWith_posPart_piecewiseAffineEval c d t)).2
      have hint_le_sup :
          ∫ y, max (piecewiseAffineEval c d y + t) 0 ∂Q ≤
            drWorstCaseCost A_hat B_hat x_sample u_sample ε_bar
              (fun y ↦ max (piecewiseAffineEval c d y + t) 0) Φ_x Φ_u := by
        rw [drWorstCaseCost_def, ← hP_emp_def]
        exact le_csSup hbdd_pos ⟨Q, hQ, rfl⟩
      have hsup_eq := drWorstCaseCost_posPart_piecewiseAffine_eq hnm A_hat B_hat Φ_x Φ_u
        x_sample u_sample hε_nn c d t
      have hpt_q : ∀ i : Fin N,
          max (piecewiseAffineEval c d
            (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) + t) 0 ≤
            q i := by
        intro i
        refine max_le ?_ ((le_max_right _ 0).trans (hq i 0))
        have hle_sub : piecewiseAffineEval c d
            (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) ≤
            q i - t := by
          rw [piecewiseAffineEval_def, Finset.sup'_le_iff]
          intro l _
          have hl := (le_max_left _ 0).trans (hq i l)
          change c l ⬝ᵥ predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) + d l ≤
            q i - t
          linarith
        linarith
      have hsum_q :
          (1 / (N : ℝ)) * ∑ i : Fin N,
            max (piecewiseAffineEval c d
              (toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i))) + t) 0 ≤
          (1 / (N : ℝ)) * ∑ i : Fin N, q i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_q i) (by positivity)
      have hint_le_tβ : ∫ y, max (piecewiseAffineEval c d y + t) 0 ∂Q ≤ t * β := by
        linarith [hint_le_sup, hsup_eq, hsum_q, hq_sum]
      have hβ_pos : 0 < β := hβ.1
      have hmul_inv := mul_le_mul_of_nonneg_left hint_le_tβ (inv_nonneg.mpr hβ_pos.le)
      rw [mul_comm t β, ← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul] at hmul_inv
      linarith
  · rw [drWorstCaseCost_piecewiseAffine_eq hnm A_hat B_hat Φ_x Φ_u x_sample u_sample hε_nn a b,
      doublyRobustObj_def, ← hε_def]
    refine add_le_add le_rfl ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [piecewiseAffineEval_def, Finset.sup'_le_iff]
    intro j _
    exact hs i j

/-- **Theorem 3 (Approximate Reformulation,
`sections/SLS_tractable_ref.tex`, lines 28–50)**: under Assumption 2 ($n T > 2$, $a > 1$, $b > 0$,
$\mathbb{E}[\exp(b \|\mathbf{w}\|_1^a)] \le \mathscr{E}_{a,b}$) and componentwise model bounds
$\|\hat{A} - A\|_1 \le e_A$, $\|\hat{B} - B\|_1 \le e_B$, there exist constants $c_1 > 1$ and
$c_2 > 0$ depending only on $(n, T, a, b, \mathscr{E}_{a,b})$ such that for every failure
probability $\eta > 0$, CVaR level $\beta \in (0, 1)$, sample size $N \ge 1$, and piecewise-affine
cost/constraint functions (`eq:cost_function`, `eq:constraint_function`), with probability at least
$1 - \eta$ over the $N$ i.i.d. disturbance realizations:
1. every decision $(\Phi_x, \Phi_u, \gamma, s, q, t)$ feasible for the doubly robust program
   (`eq:JRR_problem`) with $\kappa = \kappa(\eta, N)$ satisfies **(i)** $J(\pi) \le
   J^{RR}(\Phi, \gamma, s)$ and **(ii)** the induced feedback policy is nominally SLS-achievable and
   satisfies the true closed-loop $\mathrm{CVaR}_{1-\beta}$ constraint of Problem (11),
2. for any data-dependent solver $\omega \mapsto (\Phi_x(\omega), \Phi_u(\omega), \gamma(\omega),
   s(\omega), q(\omega), t(\omega))$, feasibility of its output implies (i) and (ii), and
3. if the doubly robust program is feasible and the original Problem (11) cost is bounded below
   (e.g., $h \ge 0$), the optimal value $J^\star$ of Problem (11) is upper-bounded by the optimal
   value $J^{RR}$ (`doublyRobustOptimalValue`) of Problem (19). -/
theorem tractable_worst_case_reformulation {T n m N_J N_L : ℕ}
    (hdim : 2 < n * T) [NeZero N_J] [NeZero N_L]
    {a_exp b_exp E_ab : ℝ} (ha : 1 < a_exp) (hb : 0 < b_exp) :
    ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 0 < c₂ ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
        {e_A e_B : ℝ}, 0 ≤ e_A →
        (A_hat - A).l1OpNorm ≤ e_A → (B_hat - B).l1OpNorm ≤ e_B →
        ∀ (x₀ : Fin n → ℝ)
          (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w],
          Integrable (fun w ↦ Real.exp (b_exp * ‖w‖ ^ a_exp)) (liftedDisturbanceLaw x₀ P_w) →
          lightTailMoment a_exp b_exp (liftedDisturbanceLaw x₀ P_w) ≤ E_ab →
          ∀ (N : ℕ) [NeZero N] {η β : ℝ}, 0 < η → β ∈ Set.Ioo (0 : ℝ) 1 →
            ∀ (a_cost : Fin N_J → TrajIdx T n m → ℝ) (b_cost : Fin N_J → ℝ)
              (c_con : Fin N_L → TrajIdx T n m → ℝ) (d_con : Fin N_L → ℝ)
              (x_sample : (Fin N → L1Space (NoiseIdx T n)) → Fin N → Fin (T + 1) → Fin n → ℝ)
              (u_sample : (Fin N → L1Space (NoiseIdx T n)) → Fin N → Fin (T + 1) → Fin m → ℝ),
              (∀ ω i, x_sample ω i 0 = x₀ ∧
                ∀ k : Fin T,
                  x_sample ω i k.succ =
                    A *ᵥ x_sample ω i k.castSucc + B *ᵥ u_sample ω i k.castSucc +
                      fun j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j)) →
              1 - η ≤
                (Measure.pi fun _ : Fin N ↦ P_w).real
                  {ω |
                    (∀ Φ_x Φ_u γ s q t,
                      IsDoublyRobustFeasible A_hat B_hat (x_sample ω) (u_sample ω)
                        e_A e_B (kappaConfidence c₁ c₂ n T a_exp η N) β
                        a_cost b_cost c_con d_con Φ_x Φ_u γ s q t →
                      trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w) (piecewiseAffineEval a_cost b_cost) ≤
                        doublyRobustObj A_hat B_hat (x_sample ω) (u_sample ω)
                          (kappaConfidence c₁ c₂ n T a_exp η N) a_cost Φ_x Φ_u γ s ∧
                      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
                      cvar1Sub β (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w)) (piecewiseAffineEval c_con d_con) ≤ 0) ∧
                    (BddBelow {v : ℝ | ∃ Φ_x Φ_u,
                      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
                      cvar1Sub β (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w)) (piecewiseAffineEval c_con d_con) ≤ 0 ∧
                      trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w) (piecewiseAffineEval a_cost b_cost) = v} →
                    (∃ Φ_x Φ_u γ s q t,
                      IsDoublyRobustFeasible A_hat B_hat (x_sample ω) (u_sample ω)
                        e_A e_B (kappaConfidence c₁ c₂ n T a_exp η N) β
                        a_cost b_cost c_con d_con Φ_x Φ_u γ s q t) →
                    sInf {v : ℝ | ∃ Φ_x Φ_u,
                      IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
                      cvar1Sub β (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w)) (piecewiseAffineEval c_con d_con) ≤ 0 ∧
                      trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u
                        (liftedDisturbanceLaw x₀ P_w) (piecewiseAffineEval a_cost b_cost) = v} ≤
                      doublyRobustOptimalValue A_hat B_hat (x_sample ω) (u_sample ω)
                        e_A e_B (kappaConfidence c₁ c₂ n T a_exp η N) β
                        a_cost b_cost c_con d_con)} := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hfg⟩ := fournier_guillin_disturbance_rate hdim ha hb
  have hn_pos : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    omega
  have hnm : 0 < n + m := by omega
  refine ⟨c₁, c₂, hc₁, hc₂,
    fun A B A_hat B_hat {e_A e_B} he_A_nn hA hB x₀ P_w _ hInt hMomB
      N _ {η β} hη hβ a_cost b_cost c_con d_con x_sample u_sample hdyn ↦ ?_⟩
  by_cases hηc : c₁ ≤ η
  · have hneg : 1 - η < 0 := by linarith
    exact hneg.le.trans ENNReal.toReal_nonneg
  · have hηc' : η < c₁ := lt_of_not_ge hηc
    set κ := kappaConfidence c₁ c₂ n T a_exp η N with hκ_def
    have hdim2 : 2 ≤ n * T := by omega
    have hκ_cal : κ = MeasureTheory.fournierGuillinCalibrationRadius c₁ c₂ (n * T) a_exp η N :=
      kappaConfidence_eq_calibrationRadius c₁ c₂ hdim2 a_exp η N
    have hκ_pos : 0 < κ := by
      rw [hκ_cal]
      exact MeasureTheory.fournierGuillinCalibrationRadius_pos hη hηc' hc₂ (NeZero.pos N)
    have hMom_bw : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w) :=
      hasFiniteMoment_one_of_lightTail ha hb hInt
    have hMom_Pw : TauCeti.HasFiniteMoment 1 P_w := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one]
      have hbw := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        one_ne_zero ENNReal.one_ne_top (prependInitL1 x₀ 0) (liftedDisturbanceLaw x₀ P_w)).mp
        hMom_bw
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hbw
      rw [liftedDisturbanceLaw_def,
        lintegral_map (f := fun y ↦ edist (prependInitL1 x₀ 0) y)
          (measurable_const.edist measurable_id)
          (isometry_prependInitL1 x₀).continuous.measurable] at hbw
      have heq_ed : (∫⁻ w : L1Space (NoiseIdx T n), edist 0 w ∂P_w) =
          ∫⁻ w : L1Space (NoiseIdx T n),
            edist (prependInitL1 x₀ 0) (prependInitL1 x₀ w) ∂P_w :=
        lintegral_congr fun w ↦ ((isometry_prependInitL1 x₀).edist_eq 0 w).symm
      rw [heq_ed]
      exact hbw
    let GoodW : Set (Fin N → L1Space (NoiseIdx T n)) :=
      {ω | wassersteinDist1
        (trueEmpiricalDisturbanceLaw (fun i ↦
          stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
        (liftedDisturbanceLaw x₀ P_w) ≤ κ}
    have hGoodW_eq :
        GoodW = {ω | TauCeti.wassersteinEDist 1 P_w
          (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (L1Space (NoiseIdx T n))) ≤ ENNReal.ofReal κ} := by
      ext ω
      simp only [GoodW, Set.mem_ofPred_eq, wassersteinDist1_def,
        wassersteinEDist_trueEmpirical_lifted_eq]
      rw [TauCeti.wassersteinEDist_comm measurable_edist 1 _ P_w]
      have hne_top :
          TauCeti.wassersteinEDist 1 P_w
            (TauCeti.Probability.empiricalMeasureOfFintype ω :
              Measure (L1Space (NoiseIdx T n))) ≠ ⊤ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hMom_Pw).mp (hasFiniteMoment_empirical ω)
      constructor
      · intro hle
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hle
      · exact ENNReal.toReal_le_of_le_ofReal hκ_pos.le
    have hGoodW_meas : MeasurableSet GoodW := by
      rw [hGoodW_eq]
      exact MeasureTheory.measurableSet_wassersteinEDist_empirical_le hMom_Pw hκ_pos.le
    have hGoodW_compl_le :
        (Measure.pi fun _ : Fin N ↦ P_w).real GoodWᶜ ≤ η := by
      have hsub_ge : GoodWᶜ ⊆
          {ω | κ ≤ wassersteinDist1
            (trueEmpiricalDisturbanceLaw (fun i ↦
              stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
            (liftedDisturbanceLaw x₀ P_w)} := by
        intro ω hω
        simp only [GoodW, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
        exact (lt_of_not_ge hω).le
      have htail := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ge)).trans
        (hfg x₀ P_w hInt hMomB N hκ_pos)
      have hcal_eq := MeasureTheory.fournierGuillinTailBound_calibrationRadius_eq
        (p := n * T) hη hηc'.le hc₂ (zero_lt_one.trans ha) (NeZero.pos N)
      rw [← hκ_cal] at hcal_eq
      split_ifs at htail with hκ1
      · rw [MeasureTheory.fournierGuillinTailBound_of_le_one hκ1,
          max_eq_left hdim2] at hcal_eq
        exact htail.trans_eq hcal_eq
      · rw [MeasureTheory.fournierGuillinTailBound_of_one_lt (lt_of_not_ge hκ1)] at hcal_eq
        exact htail.trans_eq hcal_eq
    have hGoodW_prob : 1 - η ≤ (Measure.pi fun _ : Fin N ↦ P_w).real GoodW := by
      have hsum :
          (Measure.pi fun _ : Fin N ↦ P_w).real GoodW +
            (Measure.pi fun _ : Fin N ↦ P_w).real GoodWᶜ = 1 := by
        simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ GoodW)
          (measure_ne_top _ GoodWᶜ)] using
          congrArg ENNReal.toReal (measure_add_measure_compl hGoodW_meas
            (μ := Measure.pi fun _ : Fin N ↦ P_w))
      linarith
    refine hGoodW_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro ω hω
    have hpt : ∀ Φ_x Φ_u γ s q t,
        IsDoublyRobustFeasible A_hat B_hat (x_sample ω) (u_sample ω)
          e_A e_B κ β a_cost b_cost c_con d_con Φ_x Φ_u γ s q t →
        trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u
          (liftedDisturbanceLaw x₀ P_w) (piecewiseAffineEval a_cost b_cost) ≤
          doublyRobustObj A_hat B_hat (x_sample ω) (u_sample ω) κ a_cost Φ_x Φ_u γ s ∧
        IsNominalSLSAchievable T A_hat B_hat Φ_x Φ_u ∧
        cvar1Sub β (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u
          (liftedDisturbanceLaw x₀ P_w)) (piecewiseAffineEval c_con d_con) ≤ 0 := by
      intro Φ_x Φ_u γ s q t hRR
      obtain ⟨hDR, hcost_le⟩ := isDRFeasible_and_cost_le_of_doublyRobustFeasible
        hnm hκ_pos.le hβ hRR
      rw [isDoublyRobustFeasible_iff] at hRR
      rcases hRR with ⟨hAch, hγ, hsg, _, _, _⟩
      have hε_le := shiftRadius_le_smallGainRadius hAch.1 hAch.2.1
        (x_sample ω) (u_sample ω) he_A_nn hA hB hγ hκ_pos.le hsg
      have hguar := (closedLoopLaw_mem_wassersteinBall_and_guarantees_of_le A B A_hat B_hat
        hAch.1 hAch.2.1 x₀ (x_sample ω) (u_sample ω)
        (fun i k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))
        (hdyn ω) P_w hMom_bw hω hε_le
        (piecewiseAffineEval a_cost b_cost) (piecewiseAffineEval c_con d_con)).2 hDR
      exact ⟨hguar.1.trans hcost_le, hAch, hguar.2⟩
    refine ⟨hpt, fun hbdd ⟨Φ_x0, Φ_u0, γ0, s0, q0, t0, hFeas0⟩ ↦ ?_⟩
    rw [doublyRobustOptimalValue_def]
    refine le_csInf ⟨doublyRobustObj A_hat B_hat (x_sample ω) (u_sample ω) κ a_cost
      Φ_x0 Φ_u0 γ0 s0, ⟨Φ_x0, Φ_u0, γ0, s0, q0, t0, hFeas0, rfl⟩⟩ ?_
    rintro v ⟨Φ_x, Φ_u, γ, s, q, t, hRR, rfl⟩
    obtain ⟨hcost, hAch, hcvar⟩ := hpt Φ_x Φ_u γ s q t hRR
    exact (csInf_le hbdd ⟨Φ_x, Φ_u, hAch, hcvar, rfl⟩).trans hcost

/-! ### 4. Concrete Section VI numerical system model-mismatch verification -/

/-- Exact verification of the induced $\ell_1$ model-mismatch norms
$\|\hat{A} - A\|_1 = 0.03$ and $\|\hat{B} - B\|_1 = 0.03$ for the 2-state, 1-input LTI example in
Section VI (`sections/simulations.tex`, lines 5–49). -/
theorem sectionVI_example_modelMismatch_norms :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![95 / 100, -2 / 100], ![0, 20 / 100]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := ![![50 / 100], ![-1 / 100]]
    let A_hat : Matrix (Fin 2) (Fin 2) ℝ := ![![95 / 100, 1 / 100], ![0, 20 / 100]]
    let B_hat : Matrix (Fin 2) (Fin 1) ℝ := ![![50 / 100], ![2 / 100]]
    (A_hat - A).l1OpNorm = 3 / 100 ∧ (B_hat - B).l1OpNorm = 3 / 100 := by
  dsimp only
  constructor
  · refine le_antisymm ?_ ?_
    · rw [l1OpNorm_le_iff (by norm_num)]
      intro j
      fin_cases j
      · rw [Fin.sum_univ_two]
        change |(95 : ℝ) / 100 - 95 / 100| + |0 - 0| ≤ 3 / 100
        norm_num
      · rw [Fin.sum_univ_two]
        change |(1 : ℝ) / 100 - (-2 / 100)| + |20 / 100 - 20 / 100| ≤ 3 / 100
        norm_num
    · refine le_trans ?_ (sum_abs_col_le_l1OpNorm _ 1)
      rw [Fin.sum_univ_two]
      change (3 : ℝ) / 100 ≤ |1 / 100 - (-2 / 100)| + |20 / 100 - 20 / 100|
      norm_num
  · refine le_antisymm ?_ ?_
    · rw [l1OpNorm_le_iff (by norm_num)]
      intro j
      fin_cases j
      rw [Fin.sum_univ_two]
      change |(50 : ℝ) / 100 - 50 / 100| + |2 / 100 - (-1 / 100)| ≤ 3 / 100
      norm_num
    · refine le_trans ?_ (sum_abs_col_le_l1OpNorm _ 0)
      rw [Fin.sum_univ_two]
      change (3 : ℝ) / 100 ≤ |50 / 100 - 50 / 100| + |2 / 100 - (-1 / 100)|
      norm_num

end Papers.arxiv_2405_18142
