module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15839.CouplingFlowGadget

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Clopen

/-!
# Universal Diffeomorphism Approximation for Invertible Coupling Flow Networks

This module proves Theorem 3.7 (`main.tex:980–989`) of *Fast-Slow Neural Networks for Learning
Singularly Perturbed Dynamical Systems* (`arXiv:2402.15839`, May 2025):

* `invertibleCouplingFlowNet_universal_approx`: for every ambient dimension $M \ge 2$, every
  $C^1$-diffeomorphism $\Phi : \mathbb{R}^M \to \mathbb{R}^M$ (with $C^1$ global inverse
  $\Phi_{\mathrm{inv}}$), every compact subset $K \subseteq \mathbb{R}^M$, and every tolerance
  $\varepsilon > 0$, there exist a depth $K_{\mathrm{layers}}$ and an explicit single-hidden-layer
  `Real.tanh`-MLP invertible coupling flow network `net : MLPInvertibleCouplingFlowNet M K_layers`
  such that `net.toNet.invEval` and `net.toNet.eval` are exact global mutual inverses on
  $\mathbb{R}^M$ and $\sup_{x \in K} \|\mathrm{net}(x) - \Phi(x)\| < \varepsilon$.
* `invertibleCouplingFlowNet_universal_approx_symm`: simultaneous uniform approximation of both
  $\Phi$ on compact $K \subseteq \mathbb{R}^M$ and $\Phi_{\mathrm{inv}}$ on compact
  $K_W \subseteq \mathbb{R}^M$ by `(net.toNet.eval, net.toNet.invEval)`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`), Section 3.1
  (`\label{sec:inn}`, Theorem 3.7, `main.tex:980–989`):
  `invertibleCouplingFlowNet_universal_approx`, `invertibleCouplingFlowNet_universal_approx_symm`.

## Formalization notes

* Definition 3.5 requires a nontrivial coordinate split $1 \le d < M$, so Theorem 3.7 requires
  ambient dimension $M \ge 2$ (see `erratum_def_coupling_dim_one` in
  `Papers.«arxiv-2402.15839».CouplingFlowNetwork`).
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

section UniversalApproximation

private lemma ofLp_single {n : ℕ} (i j : Fin n) (c : ℝ) :
    (EuclideanSpace.single i c).ofLp j = if j = i then c else 0 := by
  simp [EuclideanSpace.single]

private lemma ridge_sum_approx_continuousOn {M : ℕ} {R_X η : ℝ} (hη_pos : 0 < η)
    {V : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hV_cont : ContinuousOn V (Metric.closedBall 0 R_X)) :
    ∃ (P : ℕ) (dirs weights : Fin P → EuclideanSpace ℝ (Fin M)) (biases : Fin P → ℝ),
      ∀ x ∈ Metric.closedBall 0 R_X,
        ‖(∑ r : Fin P, (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) -
          V x‖ < η := by
  let B_X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R_X
  have hcoord_ex : ∀ i : Fin M,
      ∃ (N_i : ℕ) (_ : 0 < N_i) (P_i : ShallowNetwork.Params M N_i),
        ∀ x ∈ B_X, |ShallowNetwork.eval Real.tanh P_i x - (V x).ofLp i| < η / ((M : ℝ) + 1) := by
    intro i
    have hi_cont : ContinuousOn (fun x ↦ (V x).ofLp i) B_X :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hV_cont
    exact ShallowNetwork.exists_eval_sub_lt_of_continuous_not_polynomial
      ShallowNetwork.contDiff_tanh.continuous not_polynomial_tanh
      (ProperSpace.isCompact_closedBall 0 R_X) hi_cont (div_pos hη_pos (by positivity))
  choose N_i _ P_i hP_i using hcoord_ex
  let N_max : ℕ := Finset.univ.sup N_i
  let P_pad (i : Fin M) : ShallowNetwork.Params M N_max := (P_i i).pad N_max
  let P_tot : ℕ := M * N_max
  let eqv : Fin M × Fin N_max ≃ Fin P_tot := finProdFinEquiv
  let dirs (r : Fin P_tot) : EuclideanSpace ℝ (Fin M) :=
    (P_pad (eqv.symm r).1).dirs (eqv.symm r).2
  let biases (r : Fin P_tot) : ℝ :=
    (P_pad (eqv.symm r).1).biases (eqv.symm r).2
  let weights (r : Fin P_tot) : EuclideanSpace ℝ (Fin M) :=
    ((P_pad (eqv.symm r).1).weights (eqv.symm r).2) • EuclideanSpace.single (eqv.symm r).1 1
  refine ⟨P_tot, dirs, weights, biases, fun x hx ↦ ?_⟩
  have hcoord_sum : ∀ i : Fin M,
      ((∑ r : Fin P_tot,
        (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) :
          EuclideanSpace ℝ (Fin M)).ofLp i =
        ShallowNetwork.eval Real.tanh (P_i i) x := by
    intro i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dirs, weights, biases]
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ofLp_single]
    rw [Finset.sum_eq_single i]
    · have hpad := ShallowNetwork.eval_pad Real.tanh (P_i i)
        (Finset.le_sup (Finset.mem_univ i)) x
      rw [← hpad, ShallowNetwork.eval_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [↓reduceIte, mul_one, ShallowNetwork.ridgeAtom_def,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      dsimp only [P_pad, N_max]
      ring
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hi'.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  rw [EuclideanSpace.norm_eq]
  have hsq_le : ∑ i : Fin M,
      ‖((∑ r : Fin P_tot,
          (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) -
        V x).ofLp i‖ ^ 2 ≤ (M : ℝ) * (η / ((M : ℝ) + 1)) ^ 2 := by
    calc ∑ i : Fin M,
          ‖((∑ r : Fin P_tot,
              (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) -
            V x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin M, (η / ((M : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖((∑ r : Fin P_tot,
              (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) -
            V x).ofLp i‖ ≤ η / ((M : ℝ) + 1) := by
            change |((∑ r : Fin P_tot, _) : EuclideanSpace ℝ (Fin M)).ofLp i - (V x).ofLp i| ≤ _
            rw [hcoord_sum i]
            exact (hP_i i x hx).le
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (M : ℝ) * (η / ((M : ℝ) + 1)) ^ 2 := by simp
  have hlt_η : (M : ℝ) * (η / ((M : ℝ) + 1)) ^ 2 < η ^ 2 := by
    have hm_lt : (M : ℝ) < ((M : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
    calc (M : ℝ) * (η / ((M : ℝ) + 1)) ^ 2
        < ((M : ℝ) + 1) ^ 2 * (η / ((M : ℝ) + 1)) ^ 2 :=
          mul_lt_mul_of_pos_right hm_lt (sq_pos_of_pos (div_pos hη_pos (by positivity)))
      _ = (((M : ℝ) + 1) * (η / ((M : ℝ) + 1))) ^ 2 := by ring
      _ = η ^ 2 := by rw [mul_div_cancel₀ _ (by positivity)]
  exact (Real.sqrt_lt' hη_pos).mpr (hsq_le.trans_lt hlt_η)

private lemma isotopy_telescope_approx {M M_c N_f P_max : ℕ}
    (hMc_pos : 0 < M_c) (hNf_pos : 0 < N_f)
    {Ψ Ψ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hΨ_left : LeftInverse Ψ_inv Ψ) (hΨ_right : RightInverse Ψ_inv Ψ)
    {K : Set (EuclideanSpace ℝ (Fin M))}
    {δ τ_c Δt ε₀ η L_true R_Y0 R_X0 : ℝ}
    (hδ_pos : 0 < δ) (hε₀_pos : 0 < ε₀) (hL_true_pos : 0 < L_true) (hΔt_pos : 0 < Δt)
    (hτ_c_def : τ_c = (1 - δ) / M_c) (hΔt_def : Δt = τ_c / N_f)
    (hη_def : η = min ε₀ 1 / (16 * (L_true + 1))) (hΔt_four : Δt ≤ (4 * η)⁻¹)
    (hδ_init_err : ∀ x ∈ K, ‖Ψ (δ⁻¹ • Ψ_inv (δ • x)) - Ψ x‖ < ε₀ / 2)
    (hy0_sub : (fun x ↦ Ψ (δ⁻¹ • Ψ_inv (δ • x))) '' K ⊆ Metric.closedBall 0 R_Y0)
    (hback_sub : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.1⁻¹ • Ψ (p.1 • Ψ_inv p.2)) ''
      (Set.Icc δ 1 ×ˢ Metric.closedBall 0 (max R_Y0 0 + 1)) ⊆ Metric.closedBall 0 R_X0)
    (hΨ_flow_lip : ∀ {s : ℝ}, s ∈ Set.Icc δ 1 →
      ∀ u ∈ Metric.closedBall 0 (max R_X0 0 + 2),
      ∀ v ∈ Metric.closedBall 0 (max R_X0 0 + 2),
      ‖Ψ (s⁻¹ • Ψ_inv (s • u)) - Ψ (s⁻¹ • Ψ_inv (s • v))‖ ≤ L_true * ‖u - v‖)
    (stepNet : Fin M_c → MLPInvertibleCouplingFlowNet M (6 * P_max))
    (hsingle_err : ∀ (m : Fin M_c) (k : Fin N_f),
      let s := (δ + m.1 * τ_c) + k.1 * Δt
      s ∈ Set.Icc δ 1 ∧ (s + Δt) ∈ Set.Icc δ 1 ∧
        ∀ x ∈ Metric.closedBall 0 (max R_X0 0 + 1),
          ‖(stepNet m).toNet.eval x - (s + Δt)⁻¹ • Ψ ((s + Δt) • (s⁻¹ • Ψ_inv (s • x)))‖ ≤
            3 * η * Δt) :
    ∃ (K_iso : ℕ) (net_iso : MLPInvertibleCouplingFlowNet M K_iso),
      ∀ x₀ ∈ K, ‖net_iso.toNet.eval x₀ - Ψ x₀‖ < ε₀ := by
  let Ψt (t : ℝ) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) := t⁻¹ • Ψ (t • x)
  let Ψt_inv (t : ℝ) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
    t⁻¹ • Ψ_inv (t • y)
  have hΨt_left : ∀ {t : ℝ}, t ≠ 0 → LeftInverse (Ψt_inv t) (Ψt t) := fun {t} ht x ↦ by
    dsimp [Ψt, Ψt_inv]; rw [smul_smul, mul_inv_cancel₀ ht, one_smul, hΨ_left, inv_smul_smul₀ ht]
  have hΨt_right : ∀ {t : ℝ}, t ≠ 0 → RightInverse (Ψt_inv t) (Ψt t) := fun {t} ht y ↦ by
    dsimp [Ψt, Ψt_inv]; rw [smul_smul, mul_inv_cancel₀ ht, one_smul, hΨ_right, inv_smul_smul₀ ht]
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos (lt_min hε₀_pos zero_lt_one) (by positivity)
  let R_Y : ℝ := max R_Y0 0 + 1
  let B_Y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R_Y
  let R_X : ℝ := max R_X0 0 + 1
  let B_X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R_X
  let B_X1 := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (R_X + 1)
  let t_node (m : Fin M_c) : ℝ := δ + m.1 * τ_c
  let N_tot : ℕ := M_c * N_f
  let fineSeq (j : Fin N_tot) : MLPInvertibleCouplingFlowNet M (6 * P_max) :=
    stepNet ⟨j.1 / N_f, (Nat.div_lt_iff_lt_mul hNf_pos).mpr j.2⟩
  let s_grid (j : ℕ) : ℝ := δ + j * Δt
  have hs_grid_eq : ∀ j : Fin N_tot,
      s_grid j.1 = t_node ⟨j.1 / N_f, (Nat.div_lt_iff_lt_mul hNf_pos).mpr j.2⟩ +
        (j.1 % N_f : ℕ) * Δt := by
    intro j
    have hdiv := (Nat.div_add_mod j.1 N_f).symm
    dsimp [s_grid, t_node]
    rw [hΔt_def]
    have hcast : (j.1 : ℝ) = (N_f : ℝ) * (j.1 / N_f : ℕ) + (j.1 % N_f : ℕ) := by
      exact_mod_cast hdiv
    rw [hcast]
    field_simp [(Nat.cast_ne_zero.mpr hNf_pos.ne')]
    ring
  have hs_grid_N : s_grid N_tot = 1 := by
    dsimp [s_grid, N_tot]
    rw [hΔt_def, hτ_c_def]
    have h1 : ((M_c * N_f : ℕ) : ℝ) = (M_c : ℝ) * (N_f : ℝ) := by norm_cast
    rw [h1]
    field_simp [(Nat.cast_ne_zero.mpr hMc_pos.ne'), (Nat.cast_ne_zero.mpr hNf_pos.ne')]
    ring
  let prefixEval : ∀ n : ℕ, n ≤ N_tot → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun n hn x₀ ↦
      (MLPInvertibleCouplingFlowNet.concatSeq
        (fun j : Fin n ↦ fineSeq ⟨j.1, j.2.trans_le hn⟩)).toNet.eval x₀
  have htelescope : ∀ x₀ ∈ K, ∀ (n : ℕ) (hn : n ≤ N_tot),
      ‖Ψ (Ψt_inv (s_grid n) (prefixEval n hn x₀)) - Ψ (Ψt_inv δ x₀)‖ ≤
        (n : ℝ) * (3 * L_true * η * Δt) := by
    intro x₀ hx₀ n
    induction n with
    | zero =>
        intro hn
        have hs0 : s_grid 0 = δ := by simp [s_grid]
        have hp0 : prefixEval 0 hn x₀ = x₀ :=
          MLPInvertibleCouplingFlowNet.concatSeq_zero_eval _ x₀
        rw [hs0, hp0, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ n ih =>
        intro hn
        have hn_le : n ≤ N_tot := Nat.le_of_succ_le hn
        have hprev := ih hn_le
        let x_n := prefixEval n hn_le x₀
        let y_n := Ψ (Ψt_inv (s_grid n) x_n)
        have htot_small : (n : ℝ) * (3 * L_true * η * Δt) ≤ min ε₀ 1 / 2 := by
          have hn_tot : (n : ℝ) * Δt ≤ 1 := by
            have h1 : (n : ℝ) ≤ N_tot := by exact_mod_cast hn_le
            have h2 : (N_tot : ℝ) * Δt = 1 - δ := by linarith [hs_grid_N]
            nlinarith [hδ_pos]
          rw [hη_def]
          have h3 : 3 * L_true / (16 * (L_true + 1)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          calc (n : ℝ) * (3 * L_true * (min ε₀ 1 / (16 * (L_true + 1))) * Δt)
              = ((n : ℝ) * Δt) * (3 * L_true / (16 * (L_true + 1))) * min ε₀ 1 := by ring
            _ ≤ 1 * (1 / 2) * min ε₀ 1 :=
                mul_le_mul_of_nonneg_right (mul_le_mul hn_tot h3 (by positivity) zero_le_one)
                  (by positivity)
            _ = min ε₀ 1 / 2 := by ring
        have hy0_mem : Ψ (Ψt_inv δ x₀) ∈ Metric.closedBall 0 R_Y0 := hy0_sub ⟨x₀, hx₀, rfl⟩
        have hy_n_BY : y_n ∈ B_Y := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy0_mem ⊢
          have htri := norm_add_le (y_n - Ψ (Ψt_inv δ x₀)) (Ψ (Ψt_inv δ x₀))
          rw [sub_add_cancel] at htri
          dsimp [R_Y]
          linarith [le_max_left R_Y0 0, min_le_right ε₀ 1]
        let j_fin : Fin N_tot := ⟨n, hn⟩
        let m_j : Fin M_c := ⟨n / N_f, (Nat.div_lt_iff_lt_mul hNf_pos).mpr hn⟩
        let k_j : Fin N_f := ⟨n % N_f, Nat.mod_lt _ hNf_pos⟩
        obtain ⟨hs_mem, hs1_mem, hstep_err⟩ := hsingle_err m_j k_j
        have hs_eq : s_grid n = t_node m_j + k_j.1 * Δt := hs_grid_eq j_fin
        have hs1_eq : s_grid (n + 1) = s_grid n + Δt := by dsimp [s_grid]; push_cast; ring
        rw [← hs_eq] at hs_mem hs1_mem hstep_err
        have hx_n_rec : x_n = Ψt (s_grid n) (Ψ_inv y_n) := by
          dsimp [y_n]
          rw [hΨ_left]
          exact (hΨt_right (lt_of_lt_of_le hδ_pos hs_mem.1).ne' x_n).symm
        have hx_n_BX : x_n ∈ B_X := by
          have hmem0 : Ψt (s_grid n) (Ψ_inv y_n) ∈ Metric.closedBall 0 R_X0 :=
            hback_sub ⟨(s_grid n, y_n), ⟨hs_mem, hy_n_BY⟩, rfl⟩
          rw [hx_n_rec]
          rw [Metric.mem_closedBall, dist_zero_right] at hmem0 ⊢
          dsimp [R_X]
          linarith [le_max_left R_X0 0]
        have herr_step : ‖(stepNet m_j).toNet.eval x_n -
            Ψt (s_grid n + Δt) (Ψt_inv (s_grid n) x_n)‖ ≤ 3 * η * Δt := hstep_err x_n hx_n_BX
        have hpref_succ : prefixEval (n + 1) hn x₀ = (stepNet m_j).toNet.eval x_n := by
          dsimp [prefixEval]
          rw [MLPInvertibleCouplingFlowNet.concatSeq_succ_eval]
          rfl
        let u_next := (stepNet m_j).toNet.eval x_n
        let v_next := Ψt (s_grid n + Δt) (Ψt_inv (s_grid n) x_n)
        have hv_next_BX : v_next ∈ B_X := by
          have hv_rec : v_next = Ψt (s_grid n + Δt) (Ψ_inv y_n) := by
            dsimp [v_next, y_n]; rw [hΨ_left]
          have hmem0 : Ψt (s_grid n + Δt) (Ψ_inv y_n) ∈ Metric.closedBall 0 R_X0 :=
            hback_sub ⟨(s_grid n + Δt, y_n), ⟨hs1_mem, hy_n_BY⟩, rfl⟩
          rw [hv_rec]
          rw [Metric.mem_closedBall, dist_zero_right] at hmem0 ⊢
          dsimp [R_X]
          linarith [le_max_left R_X0 0]
        have hv_BX1 : v_next ∈ Metric.closedBall 0 (max R_X0 0 + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hv_next_BX ⊢
          dsimp [R_X] at hv_next_BX; linarith
        have hu_BX1 : u_next ∈ Metric.closedBall 0 (max R_X0 0 + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hv_next_BX ⊢
          dsimp [R_X] at hv_next_BX
          have htri := norm_add_le (u_next - v_next) v_next
          rw [sub_add_cancel] at htri
          have h3_le1 : 3 * η * Δt ≤ 1 := by
            have hpos_4η : 0 < 4 * η := by positivity
            have h4_mul : 4 * η * Δt ≤ 1 := by
              calc 4 * η * Δt ≤ 4 * η * (4 * η)⁻¹ :=
                    mul_le_mul_of_nonneg_left hΔt_four hpos_4η.le
                _ = 1 := mul_inv_cancel₀ hpos_4η.ne'
            linarith [mul_pos hη_pos hΔt_pos]
          linarith
        have hv_flow_eq : Ψ (Ψt_inv (s_grid n + Δt) v_next) = y_n := by
          dsimp [v_next, y_n]
          rw [hΨt_left (lt_of_lt_of_le hδ_pos hs1_mem.1).ne']
        have hstep_y : ‖Ψ (Ψt_inv (s_grid (n + 1)) (prefixEval (n + 1) hn x₀)) - y_n‖ ≤
            3 * L_true * η * Δt := by
          rw [hs1_eq, hpref_succ, ← hv_flow_eq]
          calc ‖Ψ (Ψt_inv (s_grid n + Δt) u_next) - Ψ (Ψt_inv (s_grid n + Δt) v_next)‖
              ≤ L_true * ‖u_next - v_next‖ := hΨ_flow_lip hs1_mem u_next hu_BX1 v_next hv_BX1
            _ ≤ L_true * (3 * η * Δt) := mul_le_mul_of_nonneg_left herr_step hL_true_pos.le
            _ = 3 * L_true * η * Δt := by ring
        calc ‖Ψ (Ψt_inv (s_grid (n + 1)) (prefixEval (n + 1) hn x₀)) - Ψ (Ψt_inv δ x₀)‖
            = ‖(Ψ (Ψt_inv (s_grid (n + 1)) (prefixEval (n + 1) hn x₀)) - y_n) +
                (y_n - Ψ (Ψt_inv δ x₀))‖ := by congr 1; abel
          _ ≤ ‖Ψ (Ψt_inv (s_grid (n + 1)) (prefixEval (n + 1) hn x₀)) - y_n‖ +
                ‖y_n - Ψ (Ψt_inv δ x₀)‖ := norm_add_le _ _
          _ ≤ 3 * L_true * η * Δt + (n : ℝ) * (3 * L_true * η * Δt) := add_le_add hstep_y hprev
          _ = ((n + 1 : ℕ) : ℝ) * (3 * L_true * η * Δt) := by push_cast; ring
  let net_iso : MLPInvertibleCouplingFlowNet M (N_tot * (6 * P_max)) :=
    MLPInvertibleCouplingFlowNet.concatSeq fineSeq
  refine ⟨N_tot * (6 * P_max), net_iso, fun x₀ hx₀ ↦ ?_⟩
  have htel_end := htelescope x₀ hx₀ N_tot (le_refl N_tot)
  have hpref_N : prefixEval N_tot (le_refl N_tot) x₀ = net_iso.toNet.eval x₀ := rfl
  have hs1_id : Ψ (Ψt_inv 1 (net_iso.toNet.eval x₀)) = net_iso.toNet.eval x₀ := by
    dsimp [Ψt_inv]; rw [inv_one, one_smul, one_smul, hΨ_right]
  rw [hs_grid_N, hpref_N, hs1_id] at htel_end
  have htel_lt : ‖net_iso.toNet.eval x₀ - Ψ (Ψt_inv δ x₀)‖ ≤ ε₀ / 2 := by
    have h1 : (N_tot : ℝ) * Δt ≤ 1 := by linarith [hs_grid_N, hδ_pos]
    rw [hη_def] at htel_end
    have h2 : 3 * L_true / (16 * (L_true + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc ‖net_iso.toNet.eval x₀ - Ψ (Ψt_inv δ x₀)‖
        ≤ ((N_tot : ℝ) * Δt) * (3 * L_true / (16 * (L_true + 1))) * min ε₀ 1 := by
            linarith [show (N_tot : ℝ) * (3 * L_true * (min ε₀ 1 / (16 * (L_true + 1))) * Δt) =
              ((N_tot : ℝ) * Δt) * (3 * L_true / (16 * (L_true + 1))) * min ε₀ 1 by ring]
      _ ≤ 1 * (1 / 2) * ε₀ :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) (min_le_left ε₀ 1)
              (by positivity) (by positivity)
      _ = ε₀ / 2 := by ring
  calc ‖net_iso.toNet.eval x₀ - Ψ x₀‖
      = ‖(net_iso.toNet.eval x₀ - Ψ (Ψt_inv δ x₀)) + (Ψ (Ψt_inv δ x₀) - Ψ x₀)‖ := by
          congr 1; abel
    _ ≤ ‖net_iso.toNet.eval x₀ - Ψ (Ψt_inv δ x₀)‖ + ‖Ψ (Ψt_inv δ x₀) - Ψ x₀‖ := norm_add_le _ _
    _ < ε₀ / 2 + ε₀ / 2 := add_lt_add_of_le_of_lt htel_lt (hδ_init_err x₀ hx₀)
    _ = ε₀ := add_halves ε₀

private lemma isotopy_partition_coupling_approx {M : ℕ} (hM : 2 ≤ M)
    {Ψ Ψ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hΨ_left : LeftInverse Ψ_inv Ψ) (hΨ_right : RightInverse Ψ_inv Ψ)
    {V_iso : ℝ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {K : Set (EuclideanSpace ℝ (Fin M))}
    {δ R_Y0 R_X0 R_X L_true ε₀ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2)
    (hR_X_def : R_X = max R_X0 0 + 1)
    (hL_true_pos : 0 < L_true) (hε₀_pos : 0 < ε₀)
    (hV_deriv : ∀ {t s : ℝ}, 0 < t → 0 < s → ∀ x,
      HasDerivAt (fun τ ↦ τ⁻¹ • Ψ (τ • (s⁻¹ • Ψ_inv (s • x)))) (V_iso t s x) t)
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
      V_iso p.1 p.2.1 p.2.2)
      (Set.Icc δ 1 ×ˢ (Set.Icc δ 1 ×ˢ Metric.closedBall 0 R_X)))
    (hV_slice_cont : ∀ tm : ℝ, Continuous (fun x ↦ V_iso tm tm x))
    (hδ_init_err : ∀ x ∈ K, ‖Ψ (δ⁻¹ • Ψ_inv (δ • x)) - Ψ x‖ < ε₀ / 2)
    (hy0_sub : (fun x ↦ Ψ (δ⁻¹ • Ψ_inv (δ • x))) '' K ⊆ Metric.closedBall 0 R_Y0)
    (hback_sub : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        p.1⁻¹ • Ψ (p.1 • Ψ_inv p.2)) ''
        (Set.Icc δ 1 ×ˢ Metric.closedBall 0 (max R_Y0 0 + 1)) ⊆
      Metric.closedBall 0 R_X0)
    (hΨ_flow_lip : ∀ {s : ℝ}, s ∈ Set.Icc δ 1 →
      ∀ u ∈ Metric.closedBall 0 (max R_X0 0 + 2), ∀ v ∈ Metric.closedBall 0 (max R_X0 0 + 2),
        ‖Ψ (s⁻¹ • Ψ_inv (s • u)) - Ψ (s⁻¹ • Ψ_inv (s • v))‖ ≤ L_true * ‖u - v‖) :
    ∃ (K_iso : ℕ) (net_iso : MLPInvertibleCouplingFlowNet M K_iso),
      ∀ x₀ ∈ K, ‖net_iso.toNet.eval x₀ - Ψ x₀‖ < ε₀ := by
  subst hR_X_def
  let Ψt (t : ℝ) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) := t⁻¹ • Ψ (t • x)
  let Ψt_inv (t : ℝ) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
    t⁻¹ • Ψ_inv (t • y)
  have hΨt_right : ∀ {t : ℝ}, t ≠ 0 → RightInverse (Ψt_inv t) (Ψt t) := fun {t} ht y ↦ by
    dsimp [Ψt, Ψt_inv]
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul, hΨ_right, inv_smul_smul₀ ht]
  let B_X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (max R_X0 0 + 1)
  let Dom3 := Set.Icc δ 1 ×ˢ (Set.Icc δ 1 ×ˢ B_X)
  have hDom3_comp : IsCompact Dom3 :=
    isCompact_Icc.prod (isCompact_Icc.prod (ProperSpace.isCompact_closedBall 0 (max R_X0 0 + 1)))
  have hR_X_pos : 0 < max R_X0 0 + 1 := by positivity
  let η : ℝ := min ε₀ 1 / (16 * (L_true + 1))
  have hη_pos : 0 < η := div_pos (lt_min hε₀_pos zero_lt_one) (by positivity)
  obtain ⟨δ_V, hδ_V_pos, hδ_V⟩ :=
    Metric.uniformContinuousOn_iff.mp (hDom3_comp.uniformContinuousOn_of_continuous hV_cont)
      η hη_pos
  obtain ⟨M_c_pred, hMc_lt⟩ := exists_nat_gt ((1 - δ) / δ_V)
  let M_c : ℕ := M_c_pred + 1
  have hMc_pos : 0 < M_c := Nat.succ_pos _
  let τ_c : ℝ := (1 - δ) / M_c
  have hτ_c_pos : 0 < τ_c := div_pos (by linarith) (Nat.cast_pos.mpr hMc_pos)
  have hτ_c_lt : τ_c < δ_V := by
    dsimp [τ_c]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMc_pos), mul_comm, ← div_lt_iff₀ hδ_V_pos]
    exact hMc_lt.trans (by dsimp [M_c]; norm_cast; omega)
  let t_node (m : Fin M_c) : ℝ := δ + m.1 * τ_c
  have ht_node_mem : ∀ m : Fin M_c, t_node m ∈ Set.Icc δ 1 ∧ t_node m + τ_c ≤ 1 := by
    intro m
    have hm_le : (m.1 : ℝ) + 1 ≤ M_c := by exact_mod_cast m.2
    have hmul_le : ((m.1 : ℝ) + 1) * τ_c ≤ 1 - δ := by
      calc ((m.1 : ℝ) + 1) * τ_c ≤ (M_c : ℝ) * ((1 - δ) / M_c) :=
            mul_le_mul_of_nonneg_right hm_le hτ_c_pos.le
        _ = 1 - δ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hMc_pos.ne')
    refine ⟨⟨by dsimp [t_node]; nlinarith [Nat.cast_nonneg (α := ℝ) m.1], ?_⟩, ?_⟩
    · dsimp [t_node]; linarith
    · dsimp [t_node]; linarith
  have hridge_ex : ∀ m : Fin M_c,
      ∃ (P_m : ℕ) (dirs weights : Fin P_m → EuclideanSpace ℝ (Fin M)) (biases : Fin P_m → ℝ),
        ∀ x ∈ B_X,
          ‖(∑ r : Fin P_m,
              (Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r) -
            V_iso (t_node m) (t_node m) x‖ < η :=
    fun m ↦ ridge_sum_approx_continuousOn hη_pos (hV_slice_cont (t_node m)).continuousOn
  choose P_fn dirs_fn weights_fn biases_fn hridge_spec using hridge_ex
  let P_max : ℕ := Finset.univ.sup P_fn
  let dirs_pad (m : Fin M_c) (r : Fin P_max) : EuclideanSpace ℝ (Fin M) :=
    if hr : r.1 < P_fn m then dirs_fn m ⟨r.1, hr⟩ else 0
  let weights_pad (m : Fin M_c) (r : Fin P_max) : EuclideanSpace ℝ (Fin M) :=
    if hr : r.1 < P_fn m then weights_fn m ⟨r.1, hr⟩ else 0
  let biases_pad (m : Fin M_c) (r : Fin P_max) : ℝ :=
    if hr : r.1 < P_fn m then biases_fn m ⟨r.1, hr⟩ else 0
  have hpad_sum_eq : ∀ (m : Fin M_c) (Δt : ℝ) (x : EuclideanSpace ℝ (Fin M)),
      ∑ r : Fin P_max,
        (Δt * Real.tanh (dotProduct (dirs_pad m r).ofLp x.ofLp + biases_pad m r)) •
          weights_pad m r =
      Δt • ∑ r : Fin (P_fn m),
        (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) • weights_fn m r := by
    intro m Δt x
    rw [Finset.smul_sum]
    let emb : Fin (P_fn m) ↪ Fin P_max :=
      ⟨Fin.castLE (Finset.le_sup (Finset.mem_univ m)), Fin.castLE_injective _⟩
    have hmap : (∑ r : Fin (P_fn m), Δt •
          (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) • weights_fn m r) =
        ∑ r ∈ Finset.univ.map emb,
          (Δt * Real.tanh (dotProduct (dirs_pad m r).ofLp x.ofLp + biases_pad m r)) •
            weights_pad m r := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (emb r).1 < P_fn m := r.2
      simp only [dirs_pad, weights_pad, biases_pad, hr, ↓reduceDIte, smul_smul]
      rfl
    rw [hmap]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    have hr_ge : ¬ r.1 < P_fn m := fun hlt ↦
      hr (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [weights_pad, hr_ge]
  have hstep_bounds : ∀ m : Fin M_c,
      ∃ (C_m Δt_m : ℝ), 0 < C_m ∧ 0 < Δt_m ∧
        ∀ {Δt : ℝ}, 0 < Δt → Δt ≤ Δt_m → ∀ x ∈ B_X,
          ‖(ridgeSumGadget hM (dirs_pad m) (weights_pad m) (biases_pad m) Δt).toNet.eval x -
            (x + ∑ r : Fin P_max,
              (Δt * Real.tanh (dotProduct (dirs_pad m r).ofLp x.ofLp + biases_pad m r)) •
                weights_pad m r)‖ ≤ C_m * (Real.sqrt Δt) ^ 3 := by
    intro m
    obtain ⟨C_m, Δt_m, hCm, hΔtm, hm⟩ :=
      ridgeSumGadget_error_bound hM P_max (dirs_pad m) (weights_pad m) (biases_pad m)
        (max R_X0 0 + 1) hR_X_pos.le
    exact ⟨C_m, Δt_m, hCm, hΔtm, fun h1 h2 x hx ↦
      hm h1 h2 x (by rwa [Metric.mem_closedBall, dist_zero_right] at hx)⟩
  choose C_fn Δt_fn hC_fn_pos hΔt_fn_pos hstep_fn using hstep_bounds
  let C_all : ℝ := Finset.univ.sup' ⟨⟨0, hMc_pos⟩, Finset.mem_univ _⟩ C_fn
  let Δt_min : ℝ := Finset.univ.inf' ⟨⟨0, hMc_pos⟩, Finset.mem_univ _⟩ Δt_fn
  have hC_all_pos : 0 < C_all :=
    (hC_fn_pos ⟨0, hMc_pos⟩).trans_le (Finset.le_sup' C_fn (Finset.mem_univ _))
  have hΔt_min_pos : 0 < Δt_min :=
    (Finset.lt_inf'_iff _).mpr fun m _ ↦ hΔt_fn_pos m
  let Δt_req : ℝ := min Δt_min (min ((η / C_all) ^ 2) ((4 * η)⁻¹))
  have hΔt_req_pos : 0 < Δt_req :=
    lt_min hΔt_min_pos (lt_min (sq_pos_of_pos (div_pos hη_pos hC_all_pos))
      (inv_pos.mpr (by positivity)))
  obtain ⟨N_pred, hN_lt⟩ := exists_nat_gt (τ_c / Δt_req)
  let N_f : ℕ := N_pred + 1
  have hNf_pos : 0 < N_f := Nat.succ_pos _
  let Δt : ℝ := τ_c / N_f
  have hΔt_pos : 0 < Δt := div_pos hτ_c_pos (Nat.cast_pos.mpr hNf_pos)
  have hΔt_le_req : Δt ≤ Δt_req := by
    dsimp [Δt]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNf_pos), mul_comm, ← div_le_iff₀ hΔt_req_pos]
    exact hN_lt.le.trans (by dsimp [N_f]; norm_cast; omega)
  let stepNet (m : Fin M_c) : MLPInvertibleCouplingFlowNet M (6 * P_max) :=
    ridgeSumGadget hM (dirs_pad m) (weights_pad m) (biases_pad m) Δt
  have hsingle_err : ∀ (m : Fin M_c) (k : Fin N_f),
      let s := t_node m + k.1 * Δt
      s ∈ Set.Icc δ 1 ∧ (s + Δt) ∈ Set.Icc δ 1 ∧
        ∀ x ∈ B_X,
          ‖(stepNet m).toNet.eval x - Ψt (s + Δt) (Ψt_inv s x)‖ ≤ 3 * η * Δt := by
    intro m k
    dsimp only
    let s := t_node m + k.1 * Δt
    have hk_le : (k.1 : ℝ) + 1 ≤ N_f := by exact_mod_cast k.2
    have hmul_le : ((k.1 : ℝ) + 1) * Δt ≤ τ_c := by
      calc ((k.1 : ℝ) + 1) * Δt ≤ (N_f : ℝ) * (τ_c / N_f) :=
            mul_le_mul_of_nonneg_right hk_le hΔt_pos.le
        _ = τ_c := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNf_pos.ne')
    have hs_mem : s ∈ Set.Icc δ 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [s]; nlinarith [(ht_node_mem m).1.1, Nat.cast_nonneg (α := ℝ) k.1]
      · dsimp [s]; nlinarith [(ht_node_mem m).2]
    have hs1_mem : s + Δt ∈ Set.Icc δ 1 := by
      refine ⟨by linarith [hs_mem.1], ?_⟩
      dsimp [s]; nlinarith [(ht_node_mem m).2]
    refine ⟨hs_mem, hs1_mem, fun x hx ↦ ?_⟩
    have hΔt_m : Δt ≤ Δt_fn m :=
      hΔt_le_req.trans ((min_le_left _ _).trans (Finset.inf'_le Δt_fn (Finset.mem_univ m)))
    have hg_err := hstep_fn m hΔt_pos hΔt_m x hx
    rw [hpad_sum_eq] at hg_err
    have hCm_le : C_fn m * (Real.sqrt Δt) ^ 3 ≤ η * Δt := by
      have hsq_le : Real.sqrt Δt ≤ η / C_all := by
        have h1 : Δt ≤ (η / C_all) ^ 2 :=
          hΔt_le_req.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
      have hcube : (Real.sqrt Δt) ^ 3 = Δt * Real.sqrt Δt := by
        calc (Real.sqrt Δt) ^ 3 = (Real.sqrt Δt) ^ 2 * Real.sqrt Δt := by ring
          _ = Δt * Real.sqrt Δt := by rw [Real.sq_sqrt hΔt_pos.le]
      rw [hcube]
      calc C_fn m * (Δt * Real.sqrt Δt)
          ≤ C_all * (Δt * (η / C_all)) :=
            mul_le_mul (Finset.le_sup' C_fn (Finset.mem_univ m))
              (mul_le_mul_of_nonneg_left hsq_le hΔt_pos.le) (by positivity) hC_all_pos.le
        _ = η * Δt := by field_simp [hC_all_pos.ne']
    have herr1 : ‖(stepNet m).toNet.eval x -
        (x + Δt • ∑ r : Fin (P_fn m),
          (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
            weights_fn m r)‖ ≤ η * Δt := hg_err.trans hCm_le
    have herr2 : ‖Δt • (∑ r : Fin (P_fn m),
          (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) • weights_fn m r) -
        Δt • V_iso (t_node m) (t_node m) x‖ ≤ η * Δt := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hΔt_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hridge_spec m x hx).le hΔt_pos.le
    let g_iso (τ : ℝ) : EuclideanSpace ℝ (Fin M) :=
      Ψt (s + τ) (Ψt_inv s x) - x - τ • V_iso (t_node m) (t_node m) x
    have hg0 : g_iso 0 = 0 := by
      dsimp [g_iso]
      rw [add_zero, hΨt_right (lt_of_lt_of_le hδ_pos hs_mem.1).ne', sub_self, zero_smul, sub_zero]
    have hg_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) Δt,
        HasDerivWithinAt g_iso (V_iso (s + τ) s x - V_iso (t_node m) (t_node m) x)
          (Set.Icc 0 Δt) τ := by
      intro τ hτ
      have hsτ_pos : 0 < s + τ := by linarith [hδ_pos, hs_mem.1, hτ.1]
      have hs_pos : 0 < s := lt_of_lt_of_le hδ_pos hs_mem.1
      have hd_add : HasDerivAt (fun r : ℝ ↦ s + r) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add s
      have hd_outer : HasDerivAt (fun u : ℝ ↦ Ψt u (Ψt_inv s x)) (V_iso (s + τ) s x) (s + τ) :=
        hV_deriv hsτ_pos hs_pos x
      have hd1' : HasDerivAt (fun r ↦ Ψt (s + r) (Ψt_inv s x)) (V_iso (s + τ) s x) τ :=
        (hd_outer.hasFDerivAt.comp_hasDerivAt τ hd_add).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun r : ℝ ↦ r • V_iso (t_node m) (t_node m) x)
          (V_iso (t_node m) (t_node m) x) τ := by
        simpa using (hasDerivAt_id τ).smul_const (V_iso (t_node m) (t_node m) x)
      exact ((hd1'.sub_const x).sub hd2).hasDerivWithinAt
    have hg_bound : ∀ τ ∈ Set.Icc (0 : ℝ) Δt,
        ‖V_iso (s + τ) s x - V_iso (t_node m) (t_node m) x‖ ≤ η := by
      intro τ hτ
      have hsτ_mem : s + τ ∈ Set.Icc δ 1 :=
        ⟨by linarith [hs_mem.1, hτ.1], by linarith [hs1_mem.2, hτ.2]⟩
      have hp1 : (s + τ, s, x) ∈ Dom3 := ⟨hsτ_mem, hs_mem, hx⟩
      have hp2 : (t_node m, t_node m, x) ∈ Dom3 := ⟨(ht_node_mem m).1, (ht_node_mem m).1, hx⟩
      have hd_lt : dist (s + τ, s, x) (t_node m, t_node m, x) < δ_V := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        have hd1 : dist (s + τ) (t_node m) ≤ τ_c := by
          have hnn1 : 0 ≤ s + τ - t_node m := by
            dsimp [s]; nlinarith [hτ.1, Nat.cast_nonneg (α := ℝ) k.1]
          rw [Real.dist_eq, abs_of_nonneg hnn1]
          dsimp [s]; nlinarith [hτ.2]
        have hd2 : dist s (t_node m) ≤ τ_c := by
          have hnn2 : 0 ≤ s - t_node m := by
            dsimp [s]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
          rw [Real.dist_eq, abs_of_nonneg hnn2]
          dsimp [s]; nlinarith
        exact max_lt (hd1.trans_lt hτ_c_lt) (max_lt (hd2.trans_lt hτ_c_lt) hδ_V_pos)
      have hdist_V := (hδ_V _ hp1 _ hp2 hd_lt).le
      rwa [dist_eq_norm] at hdist_V
    have herr3 : ‖x + Δt • V_iso (t_node m) (t_node m) x - Ψt (s + Δt) (Ψt_inv s x)‖ ≤ η * Δt := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
        (convex_Icc 0 Δt) ⟨le_rfl, hΔt_pos.le⟩ ⟨hΔt_pos.le, le_rfl⟩
      rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos hΔt_pos] at hmvt
      have hg_eq : x + Δt • V_iso (t_node m) (t_node m) x - Ψt (s + Δt) (Ψt_inv s x) =
          -g_iso Δt := by dsimp [g_iso]; abel
      rw [hg_eq, norm_neg]
      exact hmvt
    have hsplit : (stepNet m).toNet.eval x - Ψt (s + Δt) (Ψt_inv s x) =
        ((stepNet m).toNet.eval x -
          (x + Δt • ∑ r : Fin (P_fn m),
            (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) • weights_fn m r)) +
        (Δt • (∑ r : Fin (P_fn m),
            (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) • weights_fn m r) -
          Δt • V_iso (t_node m) (t_node m) x) +
        ((x + Δt • V_iso (t_node m) (t_node m) x) - Ψt (s + Δt) (Ψt_inv s x)) := by abel
    rw [hsplit]
    calc ‖((stepNet m).toNet.eval x -
              (x + Δt • ∑ r : Fin (P_fn m),
                (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                  weights_fn m r)) +
            (Δt • (∑ r : Fin (P_fn m),
                (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                  weights_fn m r) -
              Δt • V_iso (t_node m) (t_node m) x) +
            ((x + Δt • V_iso (t_node m) (t_node m) x) - Ψt (s + Δt) (Ψt_inv s x))‖
        ≤ η * Δt + η * Δt + η * Δt := by
          linarith [norm_add_le
            (((stepNet m).toNet.eval x -
              (x + Δt • ∑ r : Fin (P_fn m),
                (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                  weights_fn m r)) +
              (Δt • (∑ r : Fin (P_fn m),
                  (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                    weights_fn m r) -
                Δt • V_iso (t_node m) (t_node m) x))
            ((x + Δt • V_iso (t_node m) (t_node m) x) - Ψt (s + Δt) (Ψt_inv s x)),
            norm_add_le
              ((stepNet m).toNet.eval x -
                (x + Δt • ∑ r : Fin (P_fn m),
                  (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                    weights_fn m r))
              (Δt • (∑ r : Fin (P_fn m),
                  (Real.tanh (dotProduct (dirs_fn m r).ofLp x.ofLp + biases_fn m r)) •
                    weights_fn m r) -
                Δt • V_iso (t_node m) (t_node m) x)]
      _ = 3 * η * Δt := by ring
  exact isotopy_telescope_approx hMc_pos hNf_pos hΨ_left hΨ_right hδ_pos hε₀_pos hL_true_pos
    hΔt_pos rfl rfl rfl (hΔt_le_req.trans ((min_le_right _ _).trans (min_le_right _ _)))
    hδ_init_err hy0_sub hback_sub hΨ_flow_lip stepNet hsingle_err

private lemma normalizedDiffeo_couplingFlow_approx {M : ℕ} (hM : 2 ≤ M)
    {Ψ Ψ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hΨ_cd : ContDiff ℝ 1 Ψ) (hΨ_inv_cd : ContDiff ℝ 1 Ψ_inv)
    (hΨ_left : LeftInverse Ψ_inv Ψ) (hΨ_right : RightInverse Ψ_inv Ψ)
    (hΨ_inv_zero : Ψ_inv 0 = 0)
    (hΨ_inv_fderiv0 : HasFDerivAt Ψ_inv (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))) 0)
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : IsCompact K)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) :
    ∃ (K_iso : ℕ) (net_iso : MLPInvertibleCouplingFlowNet M K_iso),
      ∀ x₀ ∈ K, ‖net_iso.toNet.eval x₀ - Ψ x₀‖ < ε₀ := by
  let Ψt (t : ℝ) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) := t⁻¹ • Ψ (t • x)
  let Ψt_inv (t : ℝ) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
    t⁻¹ • Ψ_inv (t • y)
  obtain ⟨R_K0, hK_sub0⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin M))
  let R_K : ℝ := max R_K0 1
  have hR_K_pos : 0 < R_K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R_K := fun x hx ↦ by
    have h1 := hK_sub0 hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hunif_Ψ : UniformContinuousOn Ψ (Metric.closedBall 0 (R_K + 1)) :=
    (ProperSpace.isCompact_closedBall 0 (R_K + 1)).uniformContinuousOn_of_continuous
      hΨ_cd.continuous.continuousOn
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif_Ψ (ε₀ / 2) (half_pos hε₀_pos)
  let η_d : ℝ := min (min δ_u 1 / (2 * R_K)) (1 / 2)
  have hη_d_pos : 0 < η_d := lt_min (div_pos (lt_min hδ_u_pos zero_lt_one) (by positivity))
    (by norm_num)
  have hlit := Asymptotics.isLittleO_iff.mp hΨ_inv_fderiv0.isLittleO hη_d_pos
  obtain ⟨r_lit, hr_lit_pos, hr_lit⟩ := Metric.eventually_nhds_iff.mp hlit
  let δ : ℝ := min (1 / 2) (r_lit / (2 * R_K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_lit_pos (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_init_err : ∀ x ∈ K, ‖Ψ (Ψt_inv δ x) - Ψ x‖ < ε₀ / 2 := by
    intro x hx
    have hδx_lt : dist (δ • x) 0 < r_lit := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have h1 : δ ≤ r_lit / (2 * R_K) := min_le_right _ _
      calc δ * ‖x‖ ≤ (r_lit / (2 * R_K)) * R_K :=
            mul_le_mul h1 (hK_norm x hx) (norm_nonneg _) (by positivity)
        _ = r_lit / 2 := by field_simp [hR_K_pos.ne']
        _ < r_lit := half_lt_self hr_lit_pos
    have hsmall := hr_lit (y := δ • x) hδx_lt
    simp only [hΨ_inv_zero, sub_zero, ContinuousLinearMap.id_apply] at hsmall
    have hdiff_le : ‖Ψt_inv δ x - x‖ ≤ min δ_u 1 / 2 := by
      have heq : Ψt_inv δ x - x = δ⁻¹ • (Ψ_inv (δ • x) - δ • x) := by
        dsimp [Ψt_inv]; rw [smul_sub, inv_smul_smul₀ hδ_pos.ne']
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
      calc δ⁻¹ * ‖Ψ_inv (δ • x) - δ • x‖
          ≤ δ⁻¹ * (η_d * ‖δ • x‖) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = η_d * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
            field_simp [hδ_pos.ne']
        _ ≤ (min δ_u 1 / (2 * R_K)) * R_K :=
            mul_le_mul (min_le_left _ _) (hK_norm x hx) (norm_nonneg _) (by positivity)
        _ = min δ_u 1 / 2 := by field_simp [hR_K_pos.ne']
    have hx_ball : x ∈ Metric.closedBall 0 (R_K + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hK_norm x hx]
    have hy_ball : Ψt_inv δ x ∈ Metric.closedBall 0 (R_K + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le (Ψt_inv δ x - x) x
      rw [sub_add_cancel] at htri
      linarith [hK_norm x hx, min_le_right δ_u 1]
    have hdist_lt : dist (Ψt_inv δ x) x < δ_u := by
      rw [dist_eq_norm]
      exact hdiff_le.trans_lt
        ((half_lt_self (lt_min hδ_u_pos zero_lt_one)).trans_le (min_le_left _ _))
    simpa [dist_eq_norm] using hδ_u (Ψt_inv δ x) hy_ball x hx_ball hdist_lt
  let y0_img := (fun x ↦ Ψ (Ψt_inv δ x)) '' K
  have hy0_comp : IsCompact y0_img := hK.image (hΨ_cd.continuous.comp
    ((hΨ_inv_cd.continuous.comp (continuous_id.const_smul δ)).const_smul δ⁻¹))
  obtain ⟨R_Y0, hy0_sub⟩ := hy0_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin M))
  let R_Y : ℝ := max R_Y0 0 + 1
  let B_Y := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R_Y
  have hIcc_δ : IsCompact (Set.Icc δ 1) := isCompact_Icc
  have hback_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      Ψt p.1 (Ψ_inv p.2)) (Set.Icc δ 1 ×ˢ B_Y) := by
    have hinv_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.1⁻¹)
        (Set.Icc δ 1 ×ˢ B_Y) :=
      continuous_fst.continuousOn.inv₀ fun p hp ↦ (lt_of_lt_of_le hδ_pos hp.1.1).ne'
    exact hinv_c.smul ((hΨ_cd.continuous.comp
      (continuous_fst.smul (hΨ_inv_cd.continuous.comp continuous_snd))).continuousOn)
  obtain ⟨R_X0, hback_sub⟩ :=
    ((hIcc_δ.prod (ProperSpace.isCompact_closedBall 0 R_Y)).image_of_continuousOn
      hback_cont).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin M))
  let R_X : ℝ := max R_X0 0 + 1
  let B_X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R_X
  let B_X1 := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (R_X + 1)
  have hderiv_norm_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      ‖fderiv ℝ Ψ (Ψt_inv p.1 p.2)‖ * ‖fderiv ℝ Ψ_inv (p.1 • p.2)‖)
      (Set.Icc δ 1 ×ˢ B_X1) := by
    have hp1_inv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.1⁻¹)
        (Set.Icc δ 1 ×ˢ B_X1) :=
      continuous_fst.continuousOn.inv₀ fun p hp ↦ (lt_of_lt_of_le hδ_pos hp.1.1).ne'
    have hΨt_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ Ψt_inv p.1 p.2)
        (Set.Icc δ 1 ×ˢ B_X1) :=
      hp1_inv.smul (hΨ_inv_cd.continuous.comp (continuous_fst.smul continuous_snd)).continuousOn
    have hf1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        ‖fderiv ℝ Ψ (Ψt_inv p.1 p.2)‖) (Set.Icc δ 1 ×ˢ B_X1) :=
      continuous_norm.comp_continuousOn ((hΨ_cd.continuous_fderiv one_ne_zero).comp_continuousOn
        hΨt_c)
    have hf2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        ‖fderiv ℝ Ψ_inv (p.1 • p.2)‖) (Set.Icc δ 1 ×ˢ B_X1) :=
      continuous_norm.comp_continuousOn
        (((hΨ_inv_cd.continuous_fderiv one_ne_zero).comp
          (continuous_fst.smul continuous_snd)).continuousOn)
    exact hf1.mul hf2
  obtain ⟨L_raw, hL_raw⟩ :=
    (hIcc_δ.prod (ProperSpace.isCompact_closedBall 0 (R_X + 1))).exists_bound_of_continuousOn
      hderiv_norm_cont
  let L_true : ℝ := max L_raw 1
  have hL_true_pos : 0 < L_true := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΨ_flow_lip : ∀ {s : ℝ}, s ∈ Set.Icc δ 1 → ∀ u ∈ B_X1, ∀ v ∈ B_X1,
      ‖Ψ (Ψt_inv s u) - Ψ (Ψt_inv s v)‖ ≤ L_true * ‖u - v‖ := by
    intro s hs u hu v hv
    have hs_pos : 0 < s := lt_of_lt_of_le hδ_pos hs.1
    let g_s := Ψ ∘ Ψt_inv s
    have hg_diff : ∀ z ∈ B_X1, DifferentiableAt ℝ g_s z := by
      intro z _
      have hd1 : DifferentiableAt ℝ (fun w ↦ s • w) z := differentiableAt_id.const_smul s
      have hd2 : DifferentiableAt ℝ Ψ_inv (s • z) := hΨ_inv_cd.differentiable one_ne_zero _
      have hd3 : DifferentiableAt ℝ (Ψt_inv s) z := (hd2.comp z hd1).const_smul s⁻¹
      exact (hΨ_cd.differentiable one_ne_zero _).comp z hd3
    have hg_bound : ∀ z ∈ B_X1, ‖fderiv ℝ g_s z‖₊ ≤ (⟨L_true, hL_true_pos.le⟩ : ℝ≥0) := by
      intro z hz
      change ‖fderiv ℝ (Ψ ∘ Ψt_inv s) z‖ ≤ L_true
      have hd_s : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin M) ↦ s • w)
          (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))) z :=
        (hasFDerivAt_id z).const_smul s
      have hd_inv : HasFDerivAt Ψ_inv (fderiv ℝ Ψ_inv (s • z)) (s • z) :=
        (hΨ_inv_cd.differentiable one_ne_zero _).hasFDerivAt
      have hd_Ψt : HasFDerivAt (Ψt_inv s) (fderiv ℝ Ψ_inv (s • z)) z := by
        have hcomp := (hd_inv.comp z hd_s).const_smul s⁻¹
        have hsimp : s⁻¹ • (fderiv ℝ Ψ_inv (s • z)).comp
            (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))) =
            fderiv ℝ Ψ_inv (s • z) := by
          ext w
          simp [smul_smul, inv_mul_cancel₀ hs_pos.ne']
        rwa [hsimp] at hcomp
      have hd_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ (Ψt_inv s z)) (Ψt_inv s z) :=
        (hΨ_cd.differentiable one_ne_zero _).hasFDerivAt
      rw [(hd_Ψ.comp z hd_Ψt).fderiv]
      have hcomp_le := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ Ψ (Ψt_inv s z)) (fderiv ℝ Ψ_inv (s • z))
      have hb := hL_raw (s, z) ⟨hs, hz⟩
      have hprod_nn : 0 ≤ ‖fderiv ℝ Ψ (Ψt_inv s z)‖ * ‖fderiv ℝ Ψ_inv (s • z)‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hprod_nn] at hb
      exact hcomp_le.trans (hb.trans (le_max_left _ _))
    have hlip := Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) hg_diff hg_bound
      (convex_closedBall 0 (R_X + 1))
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hlip) u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist
  let V_iso (t s : ℝ) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
    (-(t ^ 2)⁻¹) • Ψ ((t * s⁻¹) • Ψ_inv (s • x)) +
      (t⁻¹ * s⁻¹) • (fderiv ℝ Ψ ((t * s⁻¹) • Ψ_inv (s • x))) (Ψ_inv (s • x))
  have hV_deriv : ∀ {t s : ℝ}, 0 < t → 0 < s → ∀ x,
      HasDerivAt (fun τ ↦ Ψt τ (Ψt_inv s x)) (V_iso t s x) t := by
    intro t s ht _ x
    let y_s := Ψt_inv s x
    have hy_eq : t • y_s = (t * s⁻¹) • Ψ_inv (s • x) := by
      dsimp [y_s, Ψt_inv]; rw [smul_smul]
    have hd_lin : HasDerivAt (fun τ : ℝ ↦ τ • y_s) y_s t := by
      simpa using (hasDerivAt_id t).smul_const y_s
    have hd_comp : HasDerivAt (fun τ : ℝ ↦ Ψ (τ • y_s)) ((fderiv ℝ Ψ (t • y_s)) y_s) t :=
      (hΨ_cd.differentiable one_ne_zero (t • y_s)).hasFDerivAt.comp_hasDerivAt t hd_lin
    have hd_inv : HasDerivAt (fun τ : ℝ ↦ τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    exact (hd_inv.smul hd_comp).congr_deriv (by
      dsimp [V_iso, y_s, Ψt_inv]
      rw [hy_eq, map_smul, smul_smul]
      abel)
  let Dom3 := Set.Icc δ 1 ×ˢ (Set.Icc δ 1 ×ˢ B_X)
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
      V_iso p.1 p.2.1 p.2.2) Dom3 := by
    have ht_inv : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦ p.1⁻¹) Dom3 :=
      continuous_fst.continuousOn.inv₀ fun p hp ↦ (lt_of_lt_of_le hδ_pos hp.1.1).ne'
    have hs_inv : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦ p.2.1⁻¹) Dom3 :=
      (continuous_fst.comp continuous_snd).continuousOn.inv₀
        fun p hp ↦ (lt_of_lt_of_le hδ_pos hp.2.1.1).ne'
    have harg : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
        (p.1 * p.2.1⁻¹) • Ψ_inv (p.2.1 • p.2.2)) Dom3 :=
      (continuous_fst.continuousOn.mul hs_inv).smul
        (hΨ_inv_cd.continuous.comp
          ((continuous_fst.comp continuous_snd).smul
            (continuous_snd.comp continuous_snd))).continuousOn
    have hterm1 : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
        (-(p.1 ^ 2)⁻¹) • Ψ ((p.1 * p.2.1⁻¹) • Ψ_inv (p.2.1 • p.2.2))) Dom3 := by
      have ht2 : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦ -(p.1 ^ 2)⁻¹) Dom3 :=
        (ht_inv.pow 2).neg |> ContinuousOn.congr <| fun p _ ↦ by simp [inv_pow]
      exact ht2.smul (hΨ_cd.continuous.comp_continuousOn harg)
    have hterm2 : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
        (p.1⁻¹ * p.2.1⁻¹) •
          (fderiv ℝ Ψ ((p.1 * p.2.1⁻¹) • Ψ_inv (p.2.1 • p.2.2))) (Ψ_inv (p.2.1 • p.2.2)))
        Dom3 := by
      have hfd := (hΨ_cd.continuous_fderiv one_ne_zero).comp_continuousOn harg
      have hv : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin M) ↦
          Ψ_inv (p.2.1 • p.2.2)) Dom3 :=
        (hΨ_inv_cd.continuous.comp
          ((continuous_fst.comp continuous_snd).smul
            (continuous_snd.comp continuous_snd))).continuousOn
      exact (ht_inv.mul hs_inv).smul (hfd.clm_apply hv)
    exact hterm1.add hterm2
  have hV_slice_cont : ∀ tm : ℝ, Continuous (fun x ↦ V_iso tm tm x) := fun tm ↦ by
    have hy : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦ Ψ_inv (tm • x)) :=
      hΨ_inv_cd.continuous.comp (continuous_id.const_smul tm)
    have hz : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦ (tm * tm⁻¹) • Ψ_inv (tm • x)) :=
      hy.const_smul (tm * tm⁻¹)
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦
        (-(tm ^ 2)⁻¹) • Ψ ((tm * tm⁻¹) • Ψ_inv (tm • x))) :=
      (hΨ_cd.continuous.comp hz).const_smul (-(tm ^ 2)⁻¹)
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦
        (tm⁻¹ * tm⁻¹) • (fderiv ℝ Ψ ((tm * tm⁻¹) • Ψ_inv (tm • x))) (Ψ_inv (tm • x))) :=
      (((hΨ_cd.continuous_fderiv one_ne_zero).comp hz).clm_apply hy).const_smul (tm⁻¹ * tm⁻¹)
    exact h1.add h2
  exact isotopy_partition_coupling_approx hM hΨ_left hΨ_right hδ_pos hδ_le_half rfl
    hL_true_pos hε₀_pos hV_deriv hV_cont hV_slice_cont hδ_init_err hy0_sub hback_sub
    (fun hs u hu v hv ↦ hΨ_flow_lip hs u
      (by rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢; dsimp [R_X]; linarith)
      v (by rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢; dsimp [R_X]; linarith))

/-- **Universal Approximation of $C^1$-Diffeomorphisms by Invertible Coupling Flow Networks
(Theorem 3.7)**: for every dimension $M \ge 2$, every $C^1$-diffeomorphism
$\Phi : \mathbb{R}^M \to \mathbb{R}^M$ (with $C^1$ global inverse $\Phi_{\mathrm{inv}}$), every
compact domain $K \subseteq \mathbb{R}^M$, and every tolerance $\varepsilon > 0$, there exist a
network depth $K_{\mathrm{layers}} : \mathbb{N}$ and a single-hidden-layer `Real.tanh`-MLP
invertible coupling flow network `net : MLPInvertibleCouplingFlowNet M K_layers` whose forward map
`net.toNet.eval` and closed-form inverse `net.toNet.invEval` are global mutual inverses on
$\mathbb{R}^M$ and satisfy $\sup_{x \in K} \|\mathrm{net}(x) - \Phi(x)\| < \varepsilon$. -/
theorem invertibleCouplingFlowNet_universal_approx {M : ℕ} (hM : 2 ≤ M)
    {Φ Φ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ_inv)
    (hleft : LeftInverse Φ_inv Φ) (hright : RightInverse Φ_inv Φ)
    {K : Set (EuclideanSpace ℝ (Fin M))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_layers : ℕ) (net : MLPInvertibleCouplingFlowNet M K_layers),
      LeftInverse net.toNet.invEval net.toNet.eval ∧
      RightInverse net.toNet.invEval net.toNet.eval ∧
      ∀ x ∈ K, ‖net.toNet.eval x - Φ x‖ < ε := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, ⟨Fin.elim0⟩, InvertibleCouplingFlowNet.invEval_eval _,
      InvertibleCouplingFlowNet.eval_invEval _,
      fun x hx ↦ by rw [hKne] at hx; exact False.elim hx⟩
  -- Normalize `Φ` at `0` via an exact square `BLATLayer` representing `DΦ(0) y + Φ(0)`
  let L0 : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fderiv ℝ Φ 0
  let Linv0 : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fderiv ℝ Φ_inv (Φ 0)
  have hcomp_id : Linv0.comp L0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) := by
    have hd1 := hΦ.differentiable one_ne_zero 0
    have hd2 := hΦ_inv.differentiable one_ne_zero (Φ 0)
    have hcomp := hd2.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin M)) hd1.hasFDerivAt
    have heq_id : Φ_inv ∘ Φ = id := funext hleft
    rw [heq_id] at hcomp
    exact hcomp.unique (hasFDerivAt_id 0)
  have hcomp_id' : L0.comp Linv0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)) := by
    have hd1 := hΦ_inv.differentiable one_ne_zero (Φ 0)
    have hd2 : DifferentiableAt ℝ Φ (Φ_inv (Φ 0)) := hΦ.differentiable one_ne_zero _
    have hcomp := hd2.hasFDerivAt.comp (Φ 0) hd1.hasFDerivAt
    have heq_id : Φ ∘ Φ_inv = id := funext hright
    rw [hleft 0] at hcomp
    rw [heq_id] at hcomp
    exact hcomp.unique (hasFDerivAt_id (Φ 0))
  let A0 : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j ↦ (L0 (EuclideanSpace.single j 1)).ofLp i
  let Ainv0 : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j ↦ (Linv0 (EuclideanSpace.single j 1)).ofLp i
  have hL0_vec : ∀ v : EuclideanSpace ℝ (Fin M), WithLp.toLp 2 (A0 *ᵥ v.ofLp) = L0 v := by
    intro v
    have hv : v = ∑ j : Fin M, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    simp [A0, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, mul_comm]
  have hLinv0_vec : ∀ v : EuclideanSpace ℝ (Fin M), WithLp.toLp 2 (Ainv0 *ᵥ v.ofLp) = Linv0 v := by
    intro v
    have hv : v = ∑ j : Fin M, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    simp [Ainv0, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, mul_comm]
  have hAinv_mul : Ainv0 * A0 = 1 := by
    ext i j
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
      (hLinv0_vec (L0 (EuclideanSpace.single j (1 : ℝ))))
    conv_lhs at hv => rw [← hL0_vec]
    dsimp only at hv
    rw [Matrix.mulVec_mulVec] at hv
    have hid := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) ↦
      (T (EuclideanSpace.single j 1)).ofLp i) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid] at hv
    simpa [Matrix.mulVec, dotProduct, ofLp_single, Matrix.one_apply] using hv
  have hA0_det : A0.det ≠ 0 := by
    have hd : Ainv0.det * A0.det = 1 := by rw [← Matrix.det_mul, hAinv_mul, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hd
  let affTop := BLATLayer.ofInvertibleMatrix A0 hA0_det (Φ 0)
  let L_aff : ℝ := (affTop.1 : ℝ)
  have hL_aff_pos : 0 < L_aff := lt_of_lt_of_le zero_lt_one affTop.2.1.hL
  have haff_lip : ∀ u v, ‖affTop.2.1.eval u - affTop.2.1.eval v‖ ≤ L_aff * ‖u - v‖ := by
    intro u v
    simpa [dist_eq_norm, L_aff] using
      (lipschitzWith_iff_dist_le_mul.mp affTop.2.1.lipschitzWith) u v
  let Ψ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := fun x ↦ Linv0 (Φ x - Φ 0)
  let Ψ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := fun y ↦ Φ_inv (L0 y + Φ 0)
  have hΦ_eq_aff : ∀ x, affTop.2.1.eval (Ψ x) = Φ x := by
    intro x
    rw [affTop.2.2, hL0_vec]
    dsimp [Ψ]
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) ↦
      T (Φ x - Φ 0)) hcomp_id'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h, sub_add_cancel]
  have hΨ_left : LeftInverse Ψ_inv Ψ := fun x ↦ by
    dsimp [Ψ, Ψ_inv]
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) ↦
      T (Φ x - Φ 0)) hcomp_id'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h, sub_add_cancel, hleft]
  have hΨ_right : RightInverse Ψ_inv Ψ := fun y ↦ by
    dsimp [Ψ, Ψ_inv]
    rw [hright, add_sub_cancel_right]
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) ↦
      T y) hcomp_id
    simpa using h
  have hΨ_cd : ContDiff ℝ 1 Ψ := Linv0.contDiff.comp (hΦ.sub contDiff_const)
  have hΨ_inv_cd : ContDiff ℝ 1 Ψ_inv := hΦ_inv.comp (L0.contDiff.add contDiff_const)
  have hΨ_inv_zero : Ψ_inv 0 = 0 := by dsimp [Ψ_inv]; rw [map_zero, zero_add, hleft 0]
  have hΨ_inv_fderiv0 : HasFDerivAt Ψ_inv (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M)))
      0 := by
    have hd1 : HasFDerivAt (fun y ↦ L0 y + Φ 0) L0 0 := (L0.hasFDerivAt).add_const (Φ 0)
    have hd2 : HasFDerivAt Φ_inv Linv0 (L0 0 + Φ 0) := by
      rw [map_zero, zero_add]
      exact (hΦ_inv.differentiable one_ne_zero (Φ 0)).hasFDerivAt
    exact (hd2.comp (0 : EuclideanSpace ℝ (Fin M)) hd1).congr_fderiv hcomp_id
  let ε₀ : ℝ := ε / (2 * L_aff)
  have hε₀_pos : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨K_iso, net_iso, hiso_err⟩ :=
    normalizedDiffeo_couplingFlow_approx hM hΨ_cd hΨ_inv_cd hΨ_left hΨ_right
      hΨ_inv_zero hΨ_inv_fderiv0 hK hε₀_pos
  let blk_top : MLPInvertibleCouplingFlowNet M 1 :=
    ⟨fun _ ↦ ⟨affTop.1, affTop.2.1, 1, idMLPCouplingParams hM⟩⟩
  let fullNet := net_iso.append blk_top
  refine ⟨K_iso + 1, fullNet,
    InvertibleCouplingFlowNet.invEval_eval _,
    InvertibleCouplingFlowNet.eval_invEval _,
    fun x₀ hx₀ ↦ ?_⟩
  have hfull_eval : fullNet.toNet.eval x₀ = affTop.2.1.eval (net_iso.toNet.eval x₀) := by
    dsimp [fullNet]
    rw [MLPInvertibleCouplingFlowNet.toNet_append_eval]
    simp [blk_top, idMLPCouplingParams_eval hM]
  rw [hfull_eval, ← hΦ_eq_aff x₀]
  calc ‖affTop.2.1.eval (net_iso.toNet.eval x₀) - affTop.2.1.eval (Ψ x₀)‖
      ≤ L_aff * ‖net_iso.toNet.eval x₀ - Ψ x₀‖ := haff_lip _ _
    _ < L_aff * ε₀ := mul_lt_mul_of_pos_left (hiso_err x₀ hx₀) hL_aff_pos
    _ = ε / 2 := by dsimp [ε₀]; field_simp [hL_aff_pos.ne']
    _ < ε := half_lt_self hε

private lemma cont_finset_sum_real {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mlp_realize_coord {d_in W d_out : ℕ}
    (θ : (ShallowNetwork.singleHiddenLayerSpec d_in W d_out Real.tanh).Parameters)
    (j : Fin d_out) :
    Continuous (fun u : Fin d_in → ℝ ↦
      (ShallowNetwork.singleHiddenLayerSpec d_in W d_out Real.tanh).realize θ u j) := by
  have heq : (fun u : Fin d_in → ℝ ↦
      (ShallowNetwork.singleHiddenLayerSpec d_in W d_out Real.tanh).realize θ u j) =
      fun u ↦ ∑ k : Fin W,
        (θ 1).1 j k * Real.tanh (∑ l : Fin d_in, (θ 0).1 k l * u l + (θ 0).2 k) + (θ 1).2 j :=
    funext fun u ↦ mlp_realize_apply θ u j
  rw [heq]
  refine (cont_finset_sum_real Finset.univ _ fun k _ ↦
    continuous_const.mul (ShallowNetwork.contDiff_tanh.continuous.comp ?_)).add continuous_const
  exact (cont_finset_sum_real Finset.univ _ fun l _ ↦
    continuous_const.mul (continuous_apply l)).add continuous_const

/-- Continuity of `(p : MLPCouplingParams M d).toLayer.eval`. -/
theorem MLPCouplingParams.continuous_toLayer_eval {M d : ℕ} (p : MLPCouplingParams M d) :
    Continuous p.toLayer.eval := by
  have hcs : Continuous (couplingScale p.L) :=
    Real.continuous_exp.comp (continuous_const.mul ShallowNetwork.contDiff_tanh.continuous)
  have hx₁ : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦ (splitHead p.hd_lt.le x).ofLp) :=
    continuous_pi fun i ↦ (EuclideanSpace.proj (⟨i.1, i.2.trans_le p.hd_lt.le⟩ : Fin M)).continuous
  have hx₂ : Continuous (fun x : EuclideanSpace ℝ (Fin M) ↦ (splitTail p.hd_lt.le x).ofLp) :=
    continuous_pi fun j ↦ (EuclideanSpace.proj (⟨d + j.1, by omega⟩ : Fin M)).continuous
  let y₁_vec (x : EuclideanSpace ℝ (Fin M)) : Fin d → ℝ := fun i ↦
    couplingScale p.L ((ShallowNetwork.singleHiddenLayerSpec (M - d) p.wF d Real.tanh).realize
      p.θF (splitTail p.hd_lt.le x).ofLp i) * (splitHead p.hd_lt.le x).ofLp i +
    (ShallowNetwork.singleHiddenLayerSpec (M - d) p.wB d Real.tanh).realize
      p.θB (splitTail p.hd_lt.le x).ofLp i
  have hy₁ : Continuous y₁_vec := continuous_pi fun i ↦
    ((hcs.comp ((continuous_mlp_realize_coord p.θF i).comp hx₂)).mul
      ((continuous_apply i).comp hx₁)).add ((continuous_mlp_realize_coord p.θB i).comp hx₂)
  let y₂_vec (x : EuclideanSpace ℝ (Fin M)) : Fin (M - d) → ℝ := fun j ↦
    couplingScale p.L ((ShallowNetwork.singleHiddenLayerSpec d p.wG (M - d) Real.tanh).realize
      p.θG (y₁_vec x) j) * (splitTail p.hd_lt.le x).ofLp j +
    (ShallowNetwork.singleHiddenLayerSpec d p.wC (M - d) Real.tanh).realize p.θC (y₁_vec x) j
  have hy₂ : Continuous y₂_vec := continuous_pi fun j ↦
    ((hcs.comp ((continuous_mlp_realize_coord p.θG j).comp hy₁)).mul
      ((continuous_apply j).comp hx₂)).add ((continuous_mlp_realize_coord p.θC j).comp hy₁)
  rw [← (EuclideanSpace.equiv (Fin M) ℝ).comp_continuous_iff]
  refine continuous_pi fun k ↦ ?_
  have hk_eq : ∀ x, ((EuclideanSpace.equiv (Fin M) ℝ) (p.toLayer.eval x)) k =
      if hk : k.1 < d then y₁_vec x ⟨k.1, hk⟩
      else if hk2 : k.1 - d < M - d then y₂_vec x ⟨k.1 - d, hk2⟩
      else 0 := fun x ↦ by rw [p.toLayer_eval, joinSplit_def]; rfl
  simp only [Function.comp_apply, hk_eq]
  by_cases hk : k.1 < d
  · simp only [hk, ↓reduceDIte]
    exact (continuous_apply ⟨k.1, hk⟩).comp hy₁
  · have hk2 : k.1 - d < M - d := by have := k.2; omega
    simp only [hk, hk2, ↓reduceDIte]
    exact (continuous_apply ⟨k.1 - d, hk2⟩).comp hy₂

/-- Continuity of `(net : MLPInvertibleCouplingFlowNet M K).toNet.eval`. -/
theorem MLPInvertibleCouplingFlowNet.continuous_eval {M : ℕ} :
    ∀ {K : ℕ} (net : MLPInvertibleCouplingFlowNet M K), Continuous net.toNet.eval
  | 0, _ => continuous_id
  | _ + 1, net => by
      let tail : MLPInvertibleCouplingFlowNet M _ := ⟨fun k ↦ net.blocks k.succ⟩
      have hb0 : Continuous (net.blocks 0).toBlock.eval :=
        (net.blocks 0).coupParams.continuous_toLayer_eval.comp
          (net.blocks 0).blat.lipschitzWith.continuous
      exact (continuous_eval tail).comp hb0

private lemma closedBall_subset_image_ball_of_sub_lt_half {M : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    (hg_err : ∀ x ∈ Metric.closedBall 0 (R + 1), ‖g x - x‖ < 1 / 2) :
    Metric.closedBall 0 R ⊆ g '' Metric.ball 0 (R + 1) := by
  let B_R := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R
  let U := Metric.ball (0 : EuclideanSpace ℝ (Fin M)) (R + 1)
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (R + 1)
  have hU_open : IsOpen (g '' U) := isOpenMap_of_continuous_injective hg_cont hg_inj U
    Metric.isOpen_ball
  have hK_closed : IsClosed (g '' K) :=
    ((ProperSpace.isCompact_closedBall 0 (R + 1)).image hg_cont).isClosed
  have heq_inter : B_R ∩ g '' U = B_R ∩ g '' K := by
    ext z
    constructor
    · rintro ⟨hzB, x, hxU, rfl⟩
      exact ⟨hzB, x, Metric.ball_subset_closedBall hxU, rfl⟩
    · rintro ⟨hzB, x, hxK, rfl⟩
      refine ⟨hzB, x, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hzB_n : ‖g x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hzB
      have hxK_n : ‖x‖ ≤ R + 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hxK
      by_contra hge
      have hge' : R + 1 ≤ ‖x‖ := not_lt.mp hge
      have hgx := hg_err x hxK
      have htri := norm_add_le (x - g x) (g x)
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith
  have hsub_union : B_R ⊆ g '' U ∪ (g '' K)ᶜ := fun z hzB ↦ by
    by_cases hzK : z ∈ g '' K
    · have hm : z ∈ B_R ∩ g '' K := ⟨hzB, hzK⟩
      rw [← heq_inter] at hm
      exact Or.inl hm.2
    · exact Or.inr hzK
  have hdisj : B_R ∩ (g '' U ∩ (g '' K)ᶜ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨x, hxU, rfl⟩ hnot
    exact hnot ⟨x, Metric.ball_subset_closedBall hxU, rfl⟩
  have hor := isPreconnected_iff_subset_of_disjoint.mp (convex_closedBall 0 R).isPreconnected
    (g '' U) (g '' K)ᶜ hU_open hK_closed.isOpen_compl hsub_union hdisj
  rcases hor with hok | hbad
  · exact hok
  · exfalso
    have h0K : (0 : EuclideanSpace ℝ (Fin M)) ∈ K :=
      Metric.mem_closedBall_self (by positivity)
    have hg0_B : g 0 ∈ B_R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hg0 := hg_err 0 h0K
      rw [sub_zero] at hg0
      linarith
    exact hbad hg0_B ⟨0, h0K, rfl⟩

/-- **Simultaneous Forward-and-Inverse Universal Diffeomorphism Approximation**: for $M \ge 2$, any
$C^1$-diffeomorphism $(\Phi, \Phi_{\mathrm{inv}})$ on $\mathbb{R}^M$, any compact sets
$K, K_W \subseteq \mathbb{R}^M$, and any $\varepsilon > 0$, there exists an
`MLPInvertibleCouplingFlowNet` uniformly approximating both $\Phi$ on $K$ (`eval`) and
$\Phi_{\mathrm{inv}}$ on $K_W$ (`invEval`) within $\varepsilon$. -/
theorem invertibleCouplingFlowNet_universal_approx_symm {M : ℕ} (hM : 2 ≤ M)
    {Φ Φ_inv : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ_inv)
    (hleft : LeftInverse Φ_inv Φ) (hright : RightInverse Φ_inv Φ)
    {K K_W : Set (EuclideanSpace ℝ (Fin M))} (hK : IsCompact K) (hKW : IsCompact K_W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_layers : ℕ) (net : MLPInvertibleCouplingFlowNet M K_layers),
      LeftInverse net.toNet.invEval net.toNet.eval ∧
      RightInverse net.toNet.invEval net.toNet.eval ∧
      (∀ x ∈ K, ‖net.toNet.eval x - Φ x‖ < ε) ∧
      (∀ y ∈ K_W, ‖net.toNet.invEval y - Φ_inv y‖ < ε) := by
  obtain ⟨R0, hKW_sub⟩ := (hKW.image hΦ_inv.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin M))
  let R : ℝ := max R0 1
  have hR_ge1 : 1 ≤ R := le_max_right R0 1
  let K_ball := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (R + 1)
  have hKb_comp : IsCompact K_ball := ProperSpace.isCompact_closedBall 0 (R + 1)
  obtain ⟨R_Φ0, hΦ_sub⟩ := (hKb_comp.image hΦ.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin M))
  let B_W := Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) (max R_Φ0 0 + 1)
  have hBW_comp : IsCompact B_W := ProperSpace.isCompact_closedBall 0 (max R_Φ0 0 + 1)
  have hΦ_inv_uc : UniformContinuousOn Φ_inv B_W :=
    hBW_comp.uniformContinuousOn_of_continuous hΦ_inv.continuous.continuousOn
  let η_inv : ℝ := min (1 / 2) ε
  have hη_inv_pos : 0 < η_inv := lt_min (by norm_num) hε
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hΦ_inv_uc η_inv hη_inv_pos
  let δ : ℝ := min ε (min 1 δ_uc)
  have hδ_pos : 0 < δ := lt_min hε (lt_min zero_lt_one hδ_uc_pos)
  obtain ⟨K_layers, net, hnet_l, hnet_r, hnet_err⟩ :=
    invertibleCouplingFlowNet_universal_approx hM hΦ hΦ_inv hleft hright (hK.union hKb_comp) hδ_pos
  refine ⟨K_layers, net, hnet_l, hnet_r,
    fun x hx ↦ (hnet_err x (Or.inl hx)).trans_le (min_le_left _ _), ?_⟩
  let g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := Φ_inv ∘ net.toNet.eval
  have hg_cont : Continuous g := hΦ_inv.continuous.comp net.continuous_eval
  have hg_inj : Function.Injective g := hright.injective.comp hnet_l.injective
  have hg_close : ∀ x ∈ K_ball, ‖g x - x‖ < η_inv := by
    intro x hx
    have herr := hnet_err x (Or.inr hx)
    have hΦx_BW : Φ x ∈ B_W := by
      have hm := hΦ_sub ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
      linarith [le_max_left R_Φ0 0]
    have hnx_BW : net.toNet.eval x ∈ B_W := by
      have hm := hΦ_sub ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
      have htri := norm_add_le (net.toNet.eval x - Φ x) (Φ x)
      rw [sub_add_cancel] at htri
      have hd1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [le_max_left R_Φ0 0, herr.le.trans hd1]
    have hd_lt : dist (net.toNet.eval x) (Φ x) < δ_uc := by
      rw [dist_eq_norm]
      exact herr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have huc := hδ_uc (net.toNet.eval x) hnx_BW (Φ x) hΦx_BW hd_lt
    simpa [g, dist_eq_norm, hleft x] using huc
  have hsurj := closedBall_subset_image_ball_of_sub_lt_half hR_ge1 hg_cont hg_inj
    (fun x hx ↦ (hg_close x hx).trans_le (min_le_left _ _))
  intro y hy
  have hy_R : Φ_inv y ∈ Metric.closedBall 0 R := by
    have hm := hKW_sub ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
    exact hm.trans (le_max_left R0 1)
  obtain ⟨x, hx_ball, hgx_eq⟩ := hsurj hy_R
  have hnet_x_eq : net.toNet.eval x = y := by
    have h1 := congrArg Φ hgx_eq
    dsimp [g] at h1
    rwa [hright, hright] at h1
  have hx_eq_inv : x = net.toNet.invEval y := by
    rw [← hnet_x_eq, hnet_l]
  have hclose_x := (hg_close x (Metric.ball_subset_closedBall hx_ball)).trans_le (min_le_right _ _)
  have hrew : x - Φ_inv y = -(g x - x) := by
    rw [hgx_eq]; abel
  rw [← hx_eq_inv, hrew, norm_neg]
  exact hclose_x

end UniversalApproximation

end Papers.arxiv_2402_15839
