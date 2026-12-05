module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2403_03331.Relaxations

/-!
# Finite-Horizon Optimal Control and OSQP-ADMM Performance Verification

Formalization of the optimal control benchmark (`\subsection{Optimal control}`, Algorithm 5
`\label{alg:osqp_admm}`,
Figure 9 `\label{fig:mpc}`, and Table 5 `\label{tab:mpc_results}`) of *Verification of First-Order
Methods for Parametric Quadratic Optimization* (Ranjan & Stellato, `arXiv:2403.03331`):

1. **2D point-mass vehicle dynamics and finite-horizon optimal control**:
   discretized matrices (`vehMatA`, `vehMatB`, `vehMatC`) with guarded Newton–Euler balance
   (`0 < mass`), general linear rollout (`mpcStateRollout` via `Matrix.controlTrajectory`),
   tracking/effort objective (`mpcControlObj`), $\ell_\infty$ input/slew-rate feasibility
   (`IsMpcInputFeasible`), and exact condensation (`mpcCondensedP`, `mpcCondensedQ`,
   `mpcCondensedConst`, `mpcConstraintA`, `mpcBoundL`, `mpcBoundU`) into a convex `PQP`.
2. **OSQP-ADMM without over-relaxation — literal counterexample and repaired KKT theory**:
   positive definiteness and nonsingularity of `osqpSysMat`, literal step `osqpStepLiteral` with a
   `Fin 2` counterexample (`alg5_osqp_literal_counterexample`) refuting fixed-point feasibility and
   optimality, the sharp Banjac–Goulart–Stellato–Boyd operator `osqpStep` with primitive-step and
   SDP-lift (`IsBoxProxRelaxed`, `affineRelaxSet`) decompositions, and exact primal-dual KKT
   (`IsBoxQPKKT`) ↔ fixed-point equivalence for any positive diagonal $\rho = \mathrm{diag}(r)$.
3. **Shift warm-starting and scalar vs diagonal $\rho$ verification comparison**:
   receding-horizon `mpcShiftWarmStart` preserving `IsMpcInputFeasible`, `osqpWarmStartInit`,
   equality-mode contraction comparison, and a `Fin 2` witness (`osqp_scalar_vs_diagonal_rho_fin2`)
   comparing $r_{\mathrm{scalar}} = (1, 1)$ against $r_{\mathrm{diag}} = (10, 1)$.

## Main declarations

In `namespace Papers.arxiv_2403_03331`:
- `vehMatA`, `vehMatB`, `vehMatC`, `vehMatC_mulVec`, `vehMat_euler_step`, `vehMat_newton_euler_law`,
  `mpcStateRollout`, `mpcStateRollout_eq_pow_add_sum`, `mpcControlObj`, `IsMpcInputFeasible`,
  `isMpcInputFeasible_neZero_iff`.
- `mpcFlattenInput`, `mpcUnflattenInput`, `mpcOutputMat`, `mpcUnforcedResid`, `mpcCondensedP`,
  `mpcCondensedQ`, `mpcCondensedConst`, `mpcConstraintA`, `mpcBoundL`, `mpcBoundU`,
  `isSymm_mpcCondensedP`, `posDef_mpcCondensedP`, `mpcControlObj_eq_qpObj_add_const`,
  `mpcCondensedQ_zero_zero`, `mpcCondensedConst_zero_zero`, `mpcControlObj_zero_zero_eq_half_quad`,
  `controlQP_nonzero_init_linear_term_witness`, `card_mpcConstraint_dim`,
  `isMpcInputFeasible_iff_mulVec_mem_boxSet`, `isMpcInputFeasible_iff_isPQPFeasible`,
  `isMinOn_mpcControlObj_iff_isPQPOptimal`.
- `osqpSysMat`, `isSymm_osqpSysMat`, `posDef_osqpSysMat`, `isUnit_det_osqpSysMat`,
  `osqpStepLiteral`, `alg5_osqp_literal_counterexample`, `osqpStep`, `osqpStepVec`,
  `IsOsqpStepRel`, `isOsqpStepRel_iff_eq_osqpStep`, `osqpStep_sdp_lift`, `IsBoxQPKKT`,
  `isPQPOptimal_of_isBoxQPKKT`, `eq_of_isBoxQPKKT_of_posDef`,
  `isPQPOptimal_coe_coe_iff_exists_isBoxQPKKT`, `isBoxQPKKT_of_isFixedPt_osqpStep`,
  `isFixedPt_osqpStep_of_isBoxQPKKT`, `exists_isFixedPt_osqpStep_iff_exists_isBoxQPKKT`,
  `exists_isFixedPt_osqpStep_iff_isPQPOptimal`.
- `mpcShiftWarmStart`, `isMpcInputFeasible_mpcShiftWarmStart`, `osqpWarmStartInit`,
  `osqpWarmStartVec`, `osqpEqModeFactor_strictAnti`, `osqp_scalar_vs_diagonal_rho_fin2`,
  `boxQPKKT_and_mpcFeasible_witnesses_fin2`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{prob:optcontrol}` (lines 1516–1557): `vehMatA`, `vehMatB`, `vehMatC`, `mpcStateRollout`,
  `mpcControlObj`, `IsMpcInputFeasible`.
- `\label{prob:controlqp}` (lines 1558–1566): `mpcCondensedP`, `mpcCondensedQ`, `mpcCondensedConst`,
  `mpcConstraintA`, `mpcBoundL`, `mpcBoundU`, `posDef_mpcCondensedP`,
  `mpcControlObj_eq_qpObj_add_const`, `isMinOn_mpcControlObj_iff_isPQPOptimal`.
- `\label{alg:osqp_admm}` (lines 1567–1593): `osqpSysMat`, `osqpStepLiteral`,
  `alg5_osqp_literal_counterexample`, `osqpStep`, `osqpStep_sdp_lift`, `IsBoxQPKKT`,
  `exists_isFixedPt_osqpStep_iff_isPQPOptimal`.
- `\label{fig:mpc}`, `\label{tab:mpc_results}` (lines 1595–1625, 2842–2866): `mpcShiftWarmStart`,
  `isMpcInputFeasible_mpcShiftWarmStart`, `osqpWarmStartInit`, `osqp_scalar_vs_diagonal_rho_fin2`.

## Formalization notes

1. **Algorithm 5 line 1579**: writes
   $v^{k+1} = \rho A x^{k+1} + (I + \rho I) v^k - (2\rho I + I) w^{k+1}$ while projecting unscaled
   $w^{k+1} = \Pi_{\mathcal{C}}(v^k)$ at line 1577. On `Fin 2` with $P = A = \rho = I$,
   $l = u = \mathbf{1}$, $\sigma = 1$, all original hypotheses hold and $x^\star = \mathbf{1}$ is
   the unique global QP minimizer, yet `osqpStepLiteral` has unique fixed point
   $(-\mathbf{1}, 4\mathbf{1}) \notin [l, u]$ (`alg5_osqp_literal_counterexample`). Repaired
   `osqpStep` ($v^{k+1} = v^k + A x^{k+1} - w^{k+1}$, Banjac et al. 2019 §4.1) matches `IsBoxQPKKT`.
2. **Condensed linear term in `\eqref{prob:controlqp}` (line 1561 / line 1578)**: nonzero initial
   state $\bar{s} \neq 0$ yields a nonzero linear term $q(\bar{s}, y^{\mathrm{ref}})^\top x$
   (`controlQP_nonzero_init_linear_term_witness`), vanishing at `0` (`mpcCondensedQ_zero_zero`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. 2D Point-Mass Vehicle Dynamics & Finite-Horizon Optimal Control -/

section VehicleDynamics
/-- Discretized 2D point-mass state matrix `A_dyn : Matrix (Fin 4) (Fin 4) ℝ`. -/
noncomputable def vehMatA (h η mass : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, h, 0], ![0, 1, 0, h],
    ![0, 0, 1 - h * η / mass, 0], ![0, 0, 0, 1 - h * η / mass]]
lemma vehMatA_def (h η mass : ℝ) : vehMatA h η mass = Matrix.of ![![1, 0, h, 0], ![0, 1, 0, h],
    ![0, 0, 1 - h * η / mass, 0], ![0, 0, 0, 1 - h * η / mass]] := rfl
@[simp, grind =] lemma vehMatA_apply (h η mass : ℝ) (i j : Fin 4) : vehMatA h η mass i j =
    (![![1, 0, h, 0], ![0, 1, 0, h], ![0, 0, 1 - h * η / mass, 0],
      ![0, 0, 0, 1 - h * η / mass]] : Fin 4 → Fin 4 → ℝ) i j := rfl
/-- Discretized 2D point-mass input matrix `B_dyn : Matrix (Fin 4) (Fin 2) ℝ`. -/
noncomputable def vehMatB (h mass : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, 0], ![h / mass, 0], ![0, h / mass]]
lemma vehMatB_def (h mass : ℝ) :
    vehMatB h mass = Matrix.of ![![0, 0], ![0, 0], ![h / mass, 0], ![0, h / mass]] := rfl
@[simp, grind =] lemma vehMatB_apply (h mass : ℝ) (i : Fin 4) (j : Fin 2) : vehMatB h mass i j =
    (![![0, 0], ![0, 0], ![h / mass, 0], ![0, h / mass]] : Fin 4 → Fin 2 → ℝ) i j := rfl
/-- Planar position readout matrix `C : Matrix (Fin 2) (Fin 4) ℝ` extracting `(p₀, p₁)`. -/
def vehMatC : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
lemma vehMatC_def : vehMatC = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]] := rfl
@[simp, grind =] lemma vehMatC_apply (i : Fin 2) (j : Fin 4) :
    vehMatC i j = (![![1, 0, 0, 0], ![0, 1, 0, 0]] : Fin 2 → Fin 4 → ℝ) i j := rfl
/-- Position readout identity `vehMatC *ᵥ ![p₀, p₁, v₀, v₁] = ![p₀, p₁]`. -/
@[simp, grind =] theorem vehMatC_mulVec (p₀ p₁ v₀ v₁ : ℝ) :
    vehMatC *ᵥ ![p₀, p₁, v₀, v₁] = ![p₀, p₁] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
/-- One-step discrete Euler position and velocity transition for the 2D point-mass vehicle. -/
theorem vehMat_euler_step (h η mass p₀ p₁ v₀ v₁ u₀ u₁ : ℝ) :
    vehMatA h η mass *ᵥ ![p₀, p₁, v₀, v₁] + vehMatB h mass *ᵥ ![u₀, u₁] =
      ![p₀ + h * v₀, p₁ + h * v₁, (1 - h * η / mass) * v₀ + h / mass * u₀,
        (1 - h * η / mass) * v₁ + h / mass * u₁] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
/-- For physical positive mass `0 < mass`, the velocity components of the one-step vehicle update
satisfy forward-Euler Newton momentum balance `mass * (v'_i - v_i) = h * (u_i - η * v_i)`. -/
theorem vehMat_newton_euler_law {h η mass : ℝ} (hmass : 0 < mass) (p₀ p₁ v₀ v₁ u₀ u₁ : ℝ) :
    let s' := vehMatA h η mass *ᵥ ![p₀, p₁, v₀, v₁] + vehMatB h mass *ᵥ ![u₀, u₁]
    s' 2 = v₀ + h / mass * (u₀ - η * v₀) ∧ s' 3 = v₁ + h / mass * (u₁ - η * v₁) ∧
      mass * (s' 2 - v₀) = h * (u₀ - η * v₀) ∧ mass * (s' 3 - v₁) = h * (u₁ - η * v₁) := by
  intro s'; have hs' := vehMat_euler_step h η mass p₀ p₁ v₀ v₁ u₀ u₁; have hm_ne := hmass.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [s']; rw [hs']; dsimp; field_simp [hm_ne]; ring)
end VehicleDynamics
section MpcRolloutAndFeasibility
variable {N : ℕ} {d_s d_u d_y : Type*}
/-- Finite-horizon discrete-time linear state rollout `Fin (N + 1) → d_s → ℝ` starting at
`s 0 = s_bar` under `s k.succ = A_dyn *ᵥ s k.castSucc + B_dyn *ᵥ u k`, defined via
`Matrix.controlTrajectory`. -/
def mpcStateRollout [Fintype d_s] [Fintype d_u] (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) :
    Fin (N + 1) → d_s → ℝ :=
  fun t ↦ Matrix.controlTrajectory A_dyn B_dyn s_bar
    (fun k ↦ if h : k < N then u ⟨k, h⟩ else 0) t.1
lemma mpcStateRollout_def [Fintype d_s] [Fintype d_u] (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) (t : Fin (N + 1)) :
    mpcStateRollout A_dyn B_dyn s_bar u t = Matrix.controlTrajectory A_dyn B_dyn s_bar
      (fun k ↦ if h : k < N then u ⟨k, h⟩ else 0) t.1 := rfl
@[simp, grind =] lemma mpcStateRollout_zero [Fintype d_s] [Fintype d_u]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (s_bar : d_s → ℝ)
    (u : Fin N → d_u → ℝ) : mpcStateRollout A_dyn B_dyn s_bar u 0 = s_bar := rfl
@[simp, grind =] lemma mpcStateRollout_succ [Fintype d_s] [Fintype d_u]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (s_bar : d_s → ℝ)
    (u : Fin N → d_u → ℝ) (k : Fin N) :
    mpcStateRollout A_dyn B_dyn s_bar u k.succ =
      A_dyn *ᵥ mpcStateRollout A_dyn B_dyn s_bar u k.castSucc + B_dyn *ᵥ u k := by
  simp [mpcStateRollout_def, k.isLt]
/-- Variation-of-constants closed form for `mpcStateRollout` over `Fin N`. -/
theorem mpcStateRollout_eq_pow_add_sum [Fintype d_s] [DecidableEq d_s] [Fintype d_u]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (s_bar : d_s → ℝ)
    (u : Fin N → d_u → ℝ) (t : Fin (N + 1)) :
    mpcStateRollout A_dyn B_dyn s_bar u t = (A_dyn ^ t.1) *ᵥ s_bar +
      ∑ k : Fin N, if k.1 < t.1 then (A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k else 0 := by
  rw [mpcStateRollout_def, Matrix.controlTrajectory_eq_pow_add_sum]
  congr 1
  have hle : t.1 ≤ N := Nat.le_of_lt_succ t.isLt
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk ↦ (⟨k, (Finset.mem_range.mp hk).trans_le hle⟩ : Fin N))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
    (fun a₁ _ a₂ _ h ↦ congrArg Fin.val h)
    (fun b hb ↦ ⟨b.1, Finset.mem_range.mpr (Finset.mem_filter.mp hb).2, Fin.ext rfl⟩)
    (fun k hk ↦ ?_)
  have hkN : k < N := (Finset.mem_range.mp hk).trans_le hle
  simp [hkN]
/-- Finite-horizon quadratic output-tracking and control-effort objective
`∑ t : Fin (N + 1), ‖C s_t - y_ref‖_2^2 + γ * ∑ t : Fin N, ‖u_t‖_2^2`. -/
noncomputable def mpcControlObj [Fintype d_s] [Fintype d_u] [Fintype d_y]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (y_ref : d_y → ℝ) (γ : ℝ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) : ℝ :=
  (∑ t : Fin (N + 1), ‖WithLp.toLp 2 (C *ᵥ mpcStateRollout A_dyn B_dyn s_bar u t - y_ref)‖ ^ 2) +
    γ * ∑ t : Fin N, ‖WithLp.toLp 2 (u t)‖ ^ 2
lemma mpcControlObj_def [Fintype d_s] [Fintype d_u] [Fintype d_y]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (y_ref : d_y → ℝ) (γ : ℝ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) :
    mpcControlObj A_dyn B_dyn C y_ref γ s_bar u =
      (∑ t : Fin (N + 1),
        ‖WithLp.toLp 2 (C *ᵥ mpcStateRollout A_dyn B_dyn s_bar u t - y_ref)‖ ^ 2) +
        γ * ∑ t : Fin N, ‖WithLp.toLp 2 (u t)‖ ^ 2 := rfl
/-- Nonnegativity of `mpcControlObj` whenever `0 ≤ γ`. -/
theorem mpcControlObj_nonneg [Fintype d_s] [Fintype d_u] [Fintype d_y]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (y_ref : d_y → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) :
    0 ≤ mpcControlObj A_dyn B_dyn C y_ref γ s_bar u :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- Input-magnitude and slew-rate feasibility `‖u_t‖_∞ ≤ u_max` and `‖u_t - u_{t-1}‖_∞ ≤ d_max`
across horizon `Fin N` with previous control input `u₀`. -/
def IsMpcInputFeasible [Fintype d_u] (u_max d_max : ℝ) (u₀ : d_u → ℝ)
    (u : Fin N → d_u → ℝ) : Prop :=
  (∀ t : Fin N, ‖WithLp.toLp ⊤ (u t)‖ ≤ u_max) ∧
    (∀ h0 : 0 < N, ‖WithLp.toLp ⊤ (u ⟨0, h0⟩ - u₀)‖ ≤ d_max) ∧
    ∀ (t : Fin N) (ht : t.1 + 1 < N), ‖WithLp.toLp ⊤ (u ⟨t.1 + 1, ht⟩ - u t)‖ ≤ d_max
lemma isMpcInputFeasible_def [Fintype d_u] (u_max d_max : ℝ) (u₀ : d_u → ℝ)
    (u : Fin N → d_u → ℝ) : IsMpcInputFeasible u_max d_max u₀ u =
      ((∀ t : Fin N, ‖WithLp.toLp ⊤ (u t)‖ ≤ u_max) ∧
        (∀ h0 : 0 < N, ‖WithLp.toLp ⊤ (u ⟨0, h0⟩ - u₀)‖ ≤ d_max) ∧
        ∀ (t : Fin N) (ht : t.1 + 1 < N),
          ‖WithLp.toLp ⊤ (u ⟨t.1 + 1, ht⟩ - u t)‖ ≤ d_max) := rfl
@[simp, grind =] lemma isMpcInputFeasible_iff [Fintype d_u] {u_max d_max : ℝ} {u₀ : d_u → ℝ}
    {u : Fin N → d_u → ℝ} : IsMpcInputFeasible u_max d_max u₀ u ↔
      (∀ t : Fin N, ‖WithLp.toLp ⊤ (u t)‖ ≤ u_max) ∧
        (∀ h0 : 0 < N, ‖WithLp.toLp ⊤ (u ⟨0, h0⟩ - u₀)‖ ≤ d_max) ∧
        ∀ (t : Fin N) (ht : t.1 + 1 < N),
          ‖WithLp.toLp ⊤ (u ⟨t.1 + 1, ht⟩ - u t)‖ ≤ d_max := Iff.rfl
/-- Nonempty-horizon (`[NeZero N]`) characterization of `IsMpcInputFeasible` using `u 0`. -/
theorem isMpcInputFeasible_neZero_iff [NeZero N] [Fintype d_u] (u_max d_max : ℝ)
    (u₀ : d_u → ℝ) (u : Fin N → d_u → ℝ) :
    IsMpcInputFeasible u_max d_max u₀ u ↔
      (∀ t : Fin N, ‖WithLp.toLp ⊤ (u t)‖ ≤ u_max) ∧ ‖WithLp.toLp ⊤ (u 0 - u₀)‖ ≤ d_max ∧
        ∀ (t : Fin N) (ht : t.1 + 1 < N), ‖WithLp.toLp ⊤ (u ⟨t.1 + 1, ht⟩ - u t)‖ ≤ d_max := by
  rw [isMpcInputFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h ↦ h (NeZero.pos N), fun h h0 ↦ ?_⟩
  rwa [show (⟨0, h0⟩ : Fin N) = 0 from Fin.ext rfl]
end MpcRolloutAndFeasibility
/-! ### Condensation of Finite-Horizon Optimal Control to Box-Constrained `PQP` -/

section MpcCondensation
section FlattenDefs
variable {N : ℕ} {d_u : Type*}
/-- Flattens a horizon-`N` control sequence `u : Fin N → d_u → ℝ` into `x : Fin N × d_u → ℝ`
via `x (t, j) = u t j`. -/
def mpcFlattenInput (u : Fin N → d_u → ℝ) : Fin N × d_u → ℝ := fun p ↦ u p.1 p.2
lemma mpcFlattenInput_def (u : Fin N → d_u → ℝ) : mpcFlattenInput u = fun p ↦ u p.1 p.2 := rfl
@[simp, grind =] lemma mpcFlattenInput_apply (u : Fin N → d_u → ℝ) (p : Fin N × d_u) :
    mpcFlattenInput u p = u p.1 p.2 := rfl
/-- Unflattens a stacked vector `x : Fin N × d_u → ℝ` into `Fin N → d_u → ℝ`. -/
def mpcUnflattenInput (x : Fin N × d_u → ℝ) : Fin N → d_u → ℝ := fun t j ↦ x (t, j)
lemma mpcUnflattenInput_def (x : Fin N × d_u → ℝ) :
    mpcUnflattenInput x = fun t j ↦ x (t, j) := rfl
@[simp, grind =] lemma mpcUnflattenInput_apply (x : Fin N × d_u → ℝ) (t : Fin N) (j : d_u) :
    mpcUnflattenInput x t j = x (t, j) := rfl
@[simp, grind =] lemma mpcUnflattenInput_mpcFlattenInput (u : Fin N → d_u → ℝ) :
    mpcUnflattenInput (mpcFlattenInput u) = u := rfl
@[simp, grind =] lemma mpcFlattenInput_mpcUnflattenInput (x : Fin N × d_u → ℝ) :
    mpcFlattenInput (mpcUnflattenInput x) = x := by ext ⟨_, _⟩; rfl
end FlattenDefs
section CondensedOutputDefs
variable {N : ℕ} {d_s d_u d_y : Type*} [Fintype d_s] [DecidableEq d_s]

/-- Stacked causal output-prediction matrix `G : Matrix (Fin (N + 1) × d_y) (Fin N × d_u) ℝ`
mapping flattened inputs `x` to the forced output trajectory. -/
def mpcOutputMat (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ) :
    Matrix (Fin (N + 1) × d_y) (Fin N × d_u) ℝ :=
  Matrix.of fun ti kj ↦
    if kj.1.1 < ti.1.1 then (C * A_dyn ^ (ti.1.1 - 1 - kj.1.1) * B_dyn) ti.2 kj.2 else 0
lemma mpcOutputMat_def (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) : mpcOutputMat (N := N) A_dyn B_dyn C = Matrix.of fun ti kj ↦
      if kj.1.1 < ti.1.1 then (C * A_dyn ^ (ti.1.1 - 1 - kj.1.1) * B_dyn) ti.2 kj.2 else 0 := rfl
@[simp, grind =] lemma mpcOutputMat_apply (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (ti : Fin (N + 1) × d_y) (kj : Fin N × d_u) :
    mpcOutputMat (N := N) A_dyn B_dyn C ti kj =
      if kj.1.1 < ti.1.1 then (C * A_dyn ^ (ti.1.1 - 1 - kj.1.1) * B_dyn) ti.2 kj.2 else 0 := rfl

/-- Unforced output tracking residual `c(s_bar, y_ref) (t, i) = (C (A_dyn^t s_bar) - y_ref) i`. -/
def mpcUnforcedResid (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ)
    (y_ref : d_y → ℝ) : Fin (N + 1) × d_y → ℝ :=
  fun ti ↦ (C *ᵥ ((A_dyn ^ ti.1.1) *ᵥ s_bar) - y_ref) ti.2
lemma mpcUnforcedResid_def (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ)
    (y_ref : d_y → ℝ) : mpcUnforcedResid (N := N) A_dyn C s_bar y_ref =
      fun ti ↦ (C *ᵥ ((A_dyn ^ ti.1.1) *ᵥ s_bar) - y_ref) ti.2 := rfl
@[simp, grind =] lemma mpcUnforcedResid_apply (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ)
    (s_bar : d_s → ℝ) (y_ref : d_y → ℝ) (ti : Fin (N + 1) × d_y) :
    mpcUnforcedResid (N := N) A_dyn C s_bar y_ref ti =
      (C *ᵥ ((A_dyn ^ ti.1.1) *ᵥ s_bar) - y_ref) ti.2 := rfl
@[simp, grind =] lemma mpcUnforcedResid_zero_zero (A_dyn : Matrix d_s d_s ℝ)
    (C : Matrix d_y d_s ℝ) : mpcUnforcedResid (N := N) A_dyn C 0 0 = 0 := by ext ⟨_, _⟩; simp

end CondensedOutputDefs

section CondensedObjDefs
variable {N : ℕ} {d_s d_u d_y : Type*} [Fintype d_s] [DecidableEq d_s] [Fintype d_y]

/-- Condensed Hessian `P = 2 • (Gᵀ * G) + (2 * γ) • 1` on `Fin N × d_u`. -/
def mpcCondensedP [DecidableEq d_u] (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (γ : ℝ) : Matrix (Fin N × d_u) (Fin N × d_u) ℝ :=
  (2 : ℝ) • ((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ * mpcOutputMat (N := N) A_dyn B_dyn C) +
    (2 * γ) • 1
lemma mpcCondensedP_def [DecidableEq d_u] (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (γ : ℝ) : mpcCondensedP (N := N) A_dyn B_dyn C γ =
      (2 : ℝ) • ((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ * mpcOutputMat (N := N) A_dyn B_dyn C) +
        (2 * γ) • 1 := rfl
@[simp, grind =] lemma mpcCondensedP_apply [DecidableEq d_u] (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ) (γ : ℝ) (p q : Fin N × d_u) :
    mpcCondensedP (N := N) A_dyn B_dyn C γ p q =
      ((2 : ℝ) • ((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ * mpcOutputMat (N := N) A_dyn B_dyn C) +
        (2 * γ) • (1 : Matrix (Fin N × d_u) (Fin N × d_u) ℝ)) p q := rfl

/-- Condensed linear objective vector `q(s_bar, y_ref) = 2 • (Gᵀ *ᵥ c(s_bar, y_ref))`. -/
def mpcCondensedQ (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (s_bar : d_s → ℝ) (y_ref : d_y → ℝ) : Fin N × d_u → ℝ :=
  (2 : ℝ) • ((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ *ᵥ
    mpcUnforcedResid (N := N) A_dyn C s_bar y_ref)
lemma mpcCondensedQ_def (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ) (y_ref : d_y → ℝ) :
    mpcCondensedQ (N := N) A_dyn B_dyn C s_bar y_ref =
      (2 : ℝ) • ((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ *ᵥ
        mpcUnforcedResid (N := N) A_dyn C s_bar y_ref) := rfl
@[simp, grind =] lemma mpcCondensedQ_apply (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ) (y_ref : d_y → ℝ) (p : Fin N × d_u) :
    mpcCondensedQ (N := N) A_dyn B_dyn C s_bar y_ref p =
      2 * (((mpcOutputMat (N := N) A_dyn B_dyn C)ᵀ *ᵥ
        mpcUnforcedResid (N := N) A_dyn C s_bar y_ref) p) := rfl

/-- Condensed constant objective offset `c(s_bar, y_ref) ⬝ᵥ c(s_bar, y_ref)`. -/
def mpcCondensedConst (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ)
    (y_ref : d_y → ℝ) : ℝ :=
  mpcUnforcedResid (N := N) A_dyn C s_bar y_ref ⬝ᵥ mpcUnforcedResid (N := N) A_dyn C s_bar y_ref
lemma mpcCondensedConst_def (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ)
    (y_ref : d_y → ℝ) : mpcCondensedConst (N := N) A_dyn C s_bar y_ref =
      mpcUnforcedResid (N := N) A_dyn C s_bar y_ref ⬝ᵥ
        mpcUnforcedResid (N := N) A_dyn C s_bar y_ref := rfl

/-- At `s_bar = 0` and `y_ref = 0`, the condensed linear term vanishes. -/
@[grind =] theorem mpcCondensedQ_zero_zero (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) : mpcCondensedQ (N := N) A_dyn B_dyn C 0 0 = 0 := by
  simp [mpcCondensedQ_def]

/-- At `s_bar = 0` and `y_ref = 0`, the condensed constant offset vanishes. -/
@[grind =] theorem mpcCondensedConst_zero_zero (A_dyn : Matrix d_s d_s ℝ) (C : Matrix d_y d_s ℝ) :
    mpcCondensedConst (N := N) A_dyn C 0 0 = 0 := by simp [mpcCondensedConst_def]

/-- Symmetry of the condensed MPC Hessian `mpcCondensedP`. -/
theorem isSymm_mpcCondensedP [DecidableEq d_u] (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ) (γ : ℝ) :
    (mpcCondensedP (N := N) A_dyn B_dyn C γ).IsSymm := by
  rw [mpcCondensedP_def, Matrix.IsSymm, transpose_add, transpose_smul, transpose_smul,
    transpose_mul, transpose_transpose, transpose_one]

/-- Strict positive definiteness `(mpcCondensedP A_dyn B_dyn C γ).PosDef` whenever `0 < γ`. -/
theorem posDef_mpcCondensedP [Finite d_u] [DecidableEq d_u] (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (mpcCondensedP (N := N) A_dyn B_dyn C γ).PosDef := by
  have := Fintype.ofFinite d_u
  rw [mpcCondensedP_def, add_comm]
  let G := mpcOutputMat (N := N) A_dyn B_dyn C
  have hG : (Gᵀ * G).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  exact (Matrix.PosDef.one.smul (by positivity : 0 < 2 * γ)).add_posSemidef (hG.smul (by norm_num))

end CondensedObjDefs

section CondensedMatrices
variable {N : ℕ} {d_u : Type*}

/-- Stacked input and consecutive-difference constraint matrix
`mpcConstraintA : Matrix ((Fin N × d_u) ⊕ (Fin N × d_u)) (Fin N × d_u) ℝ`. -/
def mpcConstraintA [DecidableEq d_u] :
    Matrix ((Fin N × d_u) ⊕ (Fin N × d_u)) (Fin N × d_u) ℝ :=
  Matrix.fromRows 1 (Matrix.of fun p q ↦
    if p = q then 1 else if p.2 = q.2 ∧ 0 < p.1.1 ∧ q.1.1 + 1 = p.1.1 then -1 else 0)
lemma mpcConstraintA_def [DecidableEq d_u] :
    mpcConstraintA (N := N) (d_u := d_u) = Matrix.fromRows 1 (Matrix.of fun p q ↦
      if p = q then 1 else if p.2 = q.2 ∧ 0 < p.1.1 ∧ q.1.1 + 1 = p.1.1 then -1 else 0) := rfl
@[simp, grind =] lemma mpcConstraintA_inl [DecidableEq d_u] (p q : Fin N × d_u) :
    mpcConstraintA (N := N) (d_u := d_u) (Sum.inl p) q =
      (1 : Matrix (Fin N × d_u) (Fin N × d_u) ℝ) p q := rfl
@[simp, grind =] lemma mpcConstraintA_inr [DecidableEq d_u] (p q : Fin N × d_u) :
    mpcConstraintA (N := N) (d_u := d_u) (Sum.inr p) q =
      if p = q then 1 else if p.2 = q.2 ∧ 0 < p.1.1 ∧ q.1.1 + 1 = p.1.1 then -1 else 0 := rfl

/-- Parametric lower bound `l(θ)` on `(Fin N × d_u) ⊕ (Fin N × d_u)` encoding `-u_max`,
`u₀ - d_max` at step `0`, and `-d_max` at steps `t > 0`. -/
def mpcBoundL (u_max d_max : ℝ) (u₀ : d_u → ℝ) : (Fin N × d_u) ⊕ (Fin N × d_u) → ℝ :=
  Sum.elim (fun _ ↦ -u_max) (fun p ↦ if p.1.1 = 0 then u₀ p.2 - d_max else -d_max)
lemma mpcBoundL_def (u_max d_max : ℝ) (u₀ : d_u → ℝ) : mpcBoundL (N := N) u_max d_max u₀ =
    Sum.elim (fun _ ↦ -u_max) (fun p ↦ if p.1.1 = 0 then u₀ p.2 - d_max else -d_max) := rfl
@[simp, grind =] lemma mpcBoundL_inl (u_max d_max : ℝ) (u₀ : d_u → ℝ) (p : Fin N × d_u) :
    mpcBoundL (N := N) u_max d_max u₀ (Sum.inl p) = -u_max := rfl
@[simp, grind =] lemma mpcBoundL_inr (u_max d_max : ℝ) (u₀ : d_u → ℝ) (p : Fin N × d_u) :
    mpcBoundL (N := N) u_max d_max u₀ (Sum.inr p) =
      if p.1.1 = 0 then u₀ p.2 - d_max else -d_max := rfl

/-- Parametric upper bound `u(θ)` on `(Fin N × d_u) ⊕ (Fin N × d_u)` encoding `u_max`,
`u₀ + d_max` at step `0`, and `d_max` at steps `t > 0`. -/
def mpcBoundU (u_max d_max : ℝ) (u₀ : d_u → ℝ) : (Fin N × d_u) ⊕ (Fin N × d_u) → ℝ :=
  Sum.elim (fun _ ↦ u_max) (fun p ↦ if p.1.1 = 0 then u₀ p.2 + d_max else d_max)
lemma mpcBoundU_def (u_max d_max : ℝ) (u₀ : d_u → ℝ) : mpcBoundU (N := N) u_max d_max u₀ =
    Sum.elim (fun _ ↦ u_max) (fun p ↦ if p.1.1 = 0 then u₀ p.2 + d_max else d_max) := rfl
@[simp, grind =] lemma mpcBoundU_inl (u_max d_max : ℝ) (u₀ : d_u → ℝ) (p : Fin N × d_u) :
    mpcBoundU (N := N) u_max d_max u₀ (Sum.inl p) = u_max := rfl
@[simp, grind =] lemma mpcBoundU_inr (u_max d_max : ℝ) (u₀ : d_u → ℝ) (p : Fin N × d_u) :
    mpcBoundU (N := N) u_max d_max u₀ (Sum.inr p) =
      if p.1.1 = 0 then u₀ p.2 + d_max else d_max := rfl

/-- Dimension formulas for `Fin N × d_u` and `(Fin N × d_u) ⊕ (Fin N × d_u)`, specializing at
`d_u = Fin 2` to `2 * N` and `4 * N`. -/
theorem card_mpcConstraint_dim [Fintype d_u] :
    Fintype.card (Fin N × d_u) = N * Fintype.card d_u ∧
      Fintype.card ((Fin N × d_u) ⊕ (Fin N × d_u)) = 2 * (N * Fintype.card d_u) ∧
      Fintype.card (Fin N × Fin 2) = 2 * N ∧
      Fintype.card ((Fin N × Fin 2) ⊕ (Fin N × Fin 2)) = 4 * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact ⟨trivial, by ring, by ring, by ring⟩

end CondensedMatrices

section CondensedObjProofs
variable {N : ℕ} {d_s d_u d_y : Type*} [Fintype d_s] [DecidableEq d_s] [Fintype d_u]

private lemma mpcOutputMat_mulVec_add_unforced (A_dyn : Matrix d_s d_s ℝ)
    (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ) (s_bar : d_s → ℝ) (y_ref : d_y → ℝ)
    (u : Fin N → d_u → ℝ) (t : Fin (N + 1)) (i : d_y) :
    ((mpcOutputMat (N := N) A_dyn B_dyn C *ᵥ mpcFlattenInput u) +
      mpcUnforcedResid (N := N) A_dyn C s_bar y_ref) (t, i) =
      (C *ᵥ mpcStateRollout A_dyn B_dyn s_bar u t - y_ref) i := by
  rw [mpcStateRollout_eq_pow_add_sum, mulVec_add, Pi.add_apply, mpcUnforcedResid_apply]
  have hsum : (C *ᵥ ∑ k : Fin N, if k.1 < t.1 then (A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k else 0)
        i = (mpcOutputMat (N := N) A_dyn B_dyn C *ᵥ mpcFlattenInput u) (t, i) := by
    rw [show C *ᵥ ∑ k : Fin N, (if k.1 < t.1 then (A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k else 0) =
        ∑ k : Fin N, C *ᵥ (if k.1 < t.1 then (A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k else 0) from
      map_sum C.mulVecLin _ _, Finset.sum_apply]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, mpcOutputMat_apply, mpcFlattenInput_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkt : k.1 < t.1
    · simp only [hkt, ↓reduceIte]
      have hmul : C *ᵥ ((A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k) =
          (C * A_dyn ^ (t.1 - 1 - k.1) * B_dyn) *ᵥ u k := by rw [mulVec_mulVec, Matrix.mul_assoc]
      exact congrFun hmul i
    · simp [hkt]
  simp only [Pi.sub_apply, Pi.add_apply, hsum]; ring

/-- **Exact MPC-to-QP objective condensation**: `mpcControlObj` equals `Optimization.qpObj`
evaluated at `mpcCondensedP`, `mpcCondensedQ`, and `mpcFlattenInput u`, plus `mpcCondensedConst`. -/
theorem mpcControlObj_eq_qpObj_add_const [DecidableEq d_u] [Fintype d_y]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (y_ref : d_y → ℝ) (γ : ℝ) (s_bar : d_s → ℝ) (u : Fin N → d_u → ℝ) :
    mpcControlObj A_dyn B_dyn C y_ref γ s_bar u =
      Optimization.qpObj (mpcCondensedP (N := N) A_dyn B_dyn C γ)
        (mpcCondensedQ (N := N) A_dyn B_dyn C s_bar y_ref) (mpcFlattenInput u) +
        mpcCondensedConst (N := N) A_dyn C s_bar y_ref := by
  let G := mpcOutputMat (N := N) A_dyn B_dyn C
  let c := mpcUnforcedResid (N := N) A_dyn C s_bar y_ref; let x := mpcFlattenInput u
  have hout : ∑ t : Fin (N + 1),
      ‖WithLp.toLp 2 (C *ᵥ mpcStateRollout A_dyn B_dyn s_bar u t - y_ref)‖ ^ 2 =
      (G *ᵥ x + c) ⬝ᵥ (G *ᵥ x + c) := by
    simp only [norm_toLp_two_sq_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hti := mpcOutputMat_mulVec_add_unforced A_dyn B_dyn C s_bar y_ref u t i
    dsimp only [G, c, x] at hti ⊢; rw [hti]
  have hin : ∑ t : Fin N, ‖WithLp.toLp 2 (u t)‖ ^ 2 = x ⬝ᵥ x := by
    simp only [norm_toLp_two_sq_eq_dotProduct, dotProduct, Fintype.sum_prod_type, x,
      mpcFlattenInput_apply]
  have hGquad : (G *ᵥ x) ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ ((Gᵀ * G) *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, ← mulVec_mulVec]
  have hGlin : c ⬝ᵥ (G *ᵥ x) = (Gᵀ *ᵥ c) ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [mpcControlObj_def, hout, hin, Optimization.qpObj_def, mpcCondensedP_def,
    mpcCondensedQ_def, mpcCondensedConst_def]; dsimp only [G, c, x]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (G *ᵥ x) c, hGquad, hGlin,
    add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_dotProduct]; simp only [smul_eq_mul]; ring

/-- At `s_bar = 0` and `y_ref = 0`, `mpcControlObj` reduces to the pure quadratic form
`(1 / 2) * (x ⬝ᵥ (mpcCondensedP A_dyn B_dyn C γ *ᵥ x))`. -/
theorem mpcControlObj_zero_zero_eq_half_quad [DecidableEq d_u] [Fintype d_y]
    (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ) (C : Matrix d_y d_s ℝ)
    (γ : ℝ) (u : Fin N → d_u → ℝ) : mpcControlObj A_dyn B_dyn C 0 γ 0 u =
      (1 / 2 : ℝ) * (mpcFlattenInput u ⬝ᵥ
        (mpcCondensedP (N := N) A_dyn B_dyn C γ *ᵥ mpcFlattenInput u)) := by
  rw [mpcControlObj_eq_qpObj_add_const, mpcCondensedQ_zero_zero, mpcCondensedConst_zero_zero,
    add_zero, Optimization.qpObj_zero_grad]
end CondensedObjProofs

section NonzeroInitWitness

/-- **Nonzero initial-state linear cost witness for condensed optimal control**: on `Fin 1` with
`N = 1`, `A_dyn = 1`, `B_dyn = 1`, `C = 1`, `y_ref = 0`, `γ = 1`, and nonzero initial state
`s_bar = fun _ ↦ 1`, the condensed linear term `mpcCondensedQ` is nonzero (`= 2`), and the true
minimizer `u⋆ = fun _ _ ↦ -1 / 2` of `mpcControlObj` on `[-2, 2]` strictly beats the pure-quadratic
(`q = 0`) minimizer `0`. -/
theorem controlQP_nonzero_init_linear_term_witness :
    let A_dyn : Matrix (Fin 1) (Fin 1) ℝ := 1; let B_dyn : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let s_bar : Fin 1 → ℝ := fun _ ↦ 1
    let uStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -(1 / 2 : ℝ)
    mpcCondensedQ (N := 1) A_dyn B_dyn C s_bar 0 (0, 0) = 2 ∧
      mpcCondensedQ (N := 1) A_dyn B_dyn C s_bar 0 ≠ 0 ∧
      IsMpcInputFeasible 2 2 0 uStar ∧
      mpcControlObj (N := 1) A_dyn B_dyn C 0 1 s_bar uStar <
        mpcControlObj (N := 1) A_dyn B_dyn C 0 1 s_bar 0 := by
  intro A_dyn B_dyn C s_bar uStar
  have hq : mpcCondensedQ (N := 1) A_dyn B_dyn C s_bar 0 (0, 0) = 2 := by
    rw [mpcCondensedQ_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp [A_dyn, B_dyn, C, s_bar]
  refine ⟨hq, fun h0 ↦ by rw [h0] at hq; norm_num at hq, ?_, ?_⟩
  · rw [isMpcInputFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ ?_, fun t ht ↦ by omega⟩
    · fin_cases t; rw [PiLp.norm_eq_ciSup, ciSup_unique]; norm_num [uStar]
    · rw [PiLp.norm_eq_ciSup, ciSup_unique]; norm_num [uStar]
  · simp only [mpcControlObj_def, norm_toLp_two_sq_eq_dotProduct]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, mpcStateRollout_zero, mpcStateRollout_zero,
      mpcStateRollout_succ, mpcStateRollout_succ]
    simp [dotProduct, A_dyn, B_dyn, C, s_bar, uStar]; norm_num

end NonzeroInitWitness

section ConstraintEquiv
variable {N : ℕ} {d_s d_u d_y : Type*} [Fintype d_u] [DecidableEq d_u]

private lemma mpcConstraintA_mulVec_inl (x : Fin N × d_u → ℝ) (p : Fin N × d_u) :
    (mpcConstraintA (N := N) (d_u := d_u) *ᵥ x) (Sum.inl p) = x p := by
  rw [mpcConstraintA_def, fromRows_mulVec, Sum.elim_inl, one_mulVec]

private lemma mpcConstraintA_mulVec_inr (x : Fin N × d_u → ℝ) (t : Fin N) (j : d_u) :
    (mpcConstraintA (N := N) (d_u := d_u) *ᵥ x) (Sum.inr (t, j)) =
      if t.1 = 0 then x (t, j)
      else x (t, j) - x (⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.isLt⟩, j) := by
  let M : Matrix (Fin N × d_u) (Fin N × d_u) ℝ := Matrix.of fun p q ↦
    if p = q then 1 else if p.2 = q.2 ∧ 0 < p.1.1 ∧ q.1.1 + 1 = p.1.1 then -1 else 0
  have hrow : (mpcConstraintA (N := N) (d_u := d_u) *ᵥ x) (Sum.inr (t, j)) = (M *ᵥ x) (t, j) := by
    rw [mpcConstraintA_def, fromRows_mulVec, Sum.elim_inr]
  rw [hrow]; dsimp only [M, mulVec, dotProduct, Matrix.of_apply]
  by_cases ht : t.1 = 0
  · simp only [ht, ↓reduceIte]
    rw [Finset.sum_eq_single (t, j)]
    · simp
    · intro q _ hq; have hpq : (t, j) ≠ q := hq.symm; simp [hpq]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [ht, ↓reduceIte]
    let p₁ : Fin N × d_u := (t, j)
    let p₀ : Fin N × d_u := (⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.isLt⟩, j)
    have hne : p₁ ≠ p₀ := fun h ↦ by
      have h1 : t.1 = t.1 - 1 := congrArg (fun p : Fin N × d_u ↦ p.1.1) h; omega
    change ∑ q : Fin N × d_u,
      (if p₁ = q then (1 : ℝ)
        else if p₁.2 = q.2 ∧ 0 < p₁.1.1 ∧ q.1.1 + 1 = p₁.1.1 then -1 else 0) * x q =
      x p₁ - x p₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₀⟩)]
    have hsum0 : ∑ q ∈ (Finset.univ.erase p₁).erase p₀,
        (if p₁ = q then (1 : ℝ)
          else if p₁.2 = q.2 ∧ 0 < p₁.1.1 ∧ q.1.1 + 1 = p₁.1.1 then -1 else 0) * x q = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqp₀ : q ≠ p₀ := (Finset.mem_erase.mp hq).1
      have hqp₁ : q ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      have hnot : ¬ (p₁.2 = q.2 ∧ 0 < p₁.1.1 ∧ q.1.1 + 1 = p₁.1.1) := by
        rintro ⟨hj, -, hpred⟩; apply hqp₀; ext
        · dsimp only [p₁, p₀] at hpred ⊢; omega
        · exact hj.symm
      simp [hqp₁.symm, hnot]
    rw [hsum0, add_zero]
    have hp₀_cond : p₁.2 = p₀.2 ∧ 0 < p₁.1.1 ∧ p₀.1.1 + 1 = p₁.1.1 :=
      ⟨rfl, Nat.pos_of_ne_zero ht, by dsimp [p₀, p₁]; omega⟩
    simp [hne, hp₀_cond]; ring

/-- **Exact condensed constraint equivalence (`[Nonempty d_u]`)**: `IsMpcInputFeasible` holds if
and only if `mpcConstraintA *ᵥ mpcFlattenInput u` lies in
`Set.boxSet (mpcBoundL u_max d_max u₀) (mpcBoundU u_max d_max u₀)`. -/
theorem isMpcInputFeasible_iff_mulVec_mem_boxSet [Nonempty d_u] (u_max d_max : ℝ)
    (u₀ : d_u → ℝ) (u : Fin N → d_u → ℝ) :
    IsMpcInputFeasible u_max d_max u₀ u ↔
      mpcConstraintA *ᵥ mpcFlattenInput u ∈
        Set.boxSet (mpcBoundL u_max d_max u₀) (mpcBoundU u_max d_max u₀) := by
  have hnorm_zero : ∀ (v : d_u → ℝ) (r : ℝ),
      ‖WithLp.toLp ⊤ v‖ ≤ r ↔ ∀ j : d_u, -r ≤ v j ∧ v j ≤ r := fun v r ↦ by
    simpa using linfBall_norm_le_iff_mem_boxSet (0 : d_u → ℝ) v r
  have hnorm_sub : ∀ (v c : d_u → ℝ) (r : ℝ),
      ‖WithLp.toLp ⊤ (v - c)‖ ≤ r ↔ ∀ j : d_u, c j - r ≤ v j ∧ v j ≤ c j + r := fun v c r ↦ by
    rw [linfBall_norm_le_iff_mem_boxSet, Set.mem_boxSet_iff]
  rw [isMpcInputFeasible_iff, Set.mem_boxSet_iff]
  constructor
  · rintro ⟨humax, hd0, hdstep⟩ (⟨t, j⟩ | ⟨t, j⟩)
    · rw [mpcConstraintA_mulVec_inl, mpcBoundL_inl, mpcBoundU_inl, mpcFlattenInput_apply]
      exact (hnorm_zero (u t) u_max).mp (humax t) j
    · rw [mpcConstraintA_mulVec_inr, mpcBoundL_inr, mpcBoundU_inr]
      by_cases ht : t.1 = 0
      · have h0 : 0 < N := by omega
        have ht_eq : t = ⟨0, h0⟩ := Fin.ext ht
        subst ht_eq
        simp only [↓reduceIte, mpcFlattenInput_apply]
        exact (hnorm_sub (u ⟨0, h0⟩) u₀ d_max).mp (hd0 h0) j
      · simp only [ht, ↓reduceIte, mpcFlattenInput_apply]
        let t_prev : Fin N := ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.isLt⟩
        have ht_succ : t_prev.1 + 1 < N := by dsimp [t_prev]; omega
        have ht_eq : (⟨t_prev.1 + 1, ht_succ⟩ : Fin N) = t := by ext; dsimp [t_prev]; omega
        simpa [ht_eq, t_prev] using
          (hnorm_zero (u ⟨t_prev.1 + 1, ht_succ⟩ - u t_prev) d_max).mp (hdstep t_prev ht_succ) j
  · intro hbox
    refine ⟨fun t ↦ (hnorm_zero (u t) u_max).mpr fun j ↦ ?_,
      fun h0 ↦ (hnorm_sub (u ⟨0, h0⟩) u₀ d_max).mpr fun j ↦ ?_,
      fun t ht ↦ (hnorm_zero (u ⟨t.1 + 1, ht⟩ - u t) d_max).mpr fun j ↦ ?_⟩
    · have h := hbox (Sum.inl (t, j))
      rwa [mpcConstraintA_mulVec_inl, mpcBoundL_inl, mpcBoundU_inl, mpcFlattenInput_apply] at h
    · simpa [mpcConstraintA_mulVec_inr, mpcFlattenInput_apply] using hbox (Sum.inr (⟨0, h0⟩, j))
    · have h := hbox (Sum.inr (⟨t.1 + 1, ht⟩, j))
      have hne0 : (⟨t.1 + 1, ht⟩ : Fin N).1 ≠ 0 := Nat.succ_ne_zero t.1
      rw [mpcConstraintA_mulVec_inr, mpcBoundL_inr, mpcBoundU_inr] at h
      simpa [hne0, mpcFlattenInput_apply] using h

/-- Bridge from `IsMpcInputFeasible` to `IsPQPFeasible` with coerced extended-real bounds. -/
theorem isMpcInputFeasible_iff_isPQPFeasible [Nonempty d_u] (u_max d_max : ℝ)
    (u₀ : d_u → ℝ) (u : Fin N → d_u → ℝ) :
    IsMpcInputFeasible u_max d_max u₀ u ↔
      IsPQPFeasible mpcConstraintA (fun i ↦ (mpcBoundL u_max d_max u₀ i : EReal))
        (fun i ↦ (mpcBoundU u_max d_max u₀ i : EReal)) (mpcFlattenInput u) := by
  rw [isMpcInputFeasible_iff_mulVec_mem_boxSet, isPQPFeasible_coe_coe_iff]

/-- Global optimality equivalence between the finite-horizon optimal control problem and
`IsPQPOptimal` of its condensed box-constrained QP. -/
theorem isMinOn_mpcControlObj_iff_isPQPOptimal [Fintype d_s] [DecidableEq d_s] [Fintype d_y]
    [Nonempty d_u] (A_dyn : Matrix d_s d_s ℝ) (B_dyn : Matrix d_s d_u ℝ)
    (C : Matrix d_y d_s ℝ) (y_ref : d_y → ℝ) (γ u_max d_max : ℝ) (s_bar : d_s → ℝ)
    (u₀ : d_u → ℝ) (u : Fin N → d_u → ℝ) :
    (IsMpcInputFeasible u_max d_max u₀ u ∧
      IsMinOn (mpcControlObj A_dyn B_dyn C y_ref γ s_bar)
        {v | IsMpcInputFeasible u_max d_max u₀ v} u) ↔
      IsPQPOptimal (mpcCondensedP (N := N) A_dyn B_dyn C γ)
        (mpcCondensedQ (N := N) A_dyn B_dyn C s_bar y_ref) mpcConstraintA
        (fun i ↦ (mpcBoundL u_max d_max u₀ i : EReal))
        (fun i ↦ (mpcBoundU u_max d_max u₀ i : EReal)) (mpcFlattenInput u) := by
  rw [isPQPOptimal_iff, ← isMpcInputFeasible_iff_isPQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun hmin y hy ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hv : IsMpcInputFeasible u_max d_max u₀ (mpcUnflattenInput y) := by
      rwa [isMpcInputFeasible_iff_isPQPFeasible, mpcFlattenInput_mpcUnflattenInput]
    have hle : mpcControlObj A_dyn B_dyn C y_ref γ s_bar u ≤
        mpcControlObj A_dyn B_dyn C y_ref γ s_bar (mpcUnflattenInput y) := hmin hv
    rw [mpcControlObj_eq_qpObj_add_const, mpcControlObj_eq_qpObj_add_const,
      mpcFlattenInput_mpcUnflattenInput] at hle
    linarith
  · have hle := hmin (mpcFlattenInput v) ((isMpcInputFeasible_iff_isPQPFeasible _ _ _ _).mp hv)
    change mpcControlObj A_dyn B_dyn C y_ref γ s_bar u ≤
      mpcControlObj A_dyn B_dyn C y_ref γ s_bar v
    rw [mpcControlObj_eq_qpObj_add_const, mpcControlObj_eq_qpObj_add_const]; linarith

end ConstraintEquiv
end MpcCondensation

/-! ### 2. OSQP-ADMM Without Over-Relaxation: Line 1579 Discrepancy & Sharp Repaired KKT Theory -/

section OsqpAdmm

private lemma inv_diagonal_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {r : m → ℝ}
    (hr : ∀ i, r i ≠ 0) : (Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun i ↦ (r i)⁻¹) := by
  have hdet : IsUnit (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)
  have hmul : Matrix.diagonal r * Matrix.diagonal (fun i ↦ (r i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ r i * (r i)⁻¹) = fun _ ↦ 1 := funext fun i ↦ mul_inv_cancel₀ (hr i)
    rw [h1, Matrix.diagonal_one]
  calc (Matrix.diagonal r)⁻¹
      = (Matrix.diagonal r)⁻¹ * (Matrix.diagonal r * Matrix.diagonal (fun i ↦ (r i)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
    _ = Matrix.diagonal (fun i ↦ (r i)⁻¹) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

section SysMatDefs
variable {n m : Type*} [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Regularized OSQP primal linear-system matrix `P + σ • 1 + Aᵀ * Matrix.diagonal r * A`. -/
def osqpSysMat (P : Matrix n n ℝ) (A : Matrix m n ℝ) (σ : ℝ) (r : m → ℝ) : Matrix n n ℝ :=
  P + σ • 1 + Aᵀ * Matrix.diagonal r * A
lemma osqpSysMat_def (P : Matrix n n ℝ) (A : Matrix m n ℝ) (σ : ℝ) (r : m → ℝ) :
    osqpSysMat P A σ r = P + σ • 1 + Aᵀ * Matrix.diagonal r * A := rfl
@[simp, grind =] lemma osqpSysMat_apply (P : Matrix n n ℝ) (A : Matrix m n ℝ) (σ : ℝ) (r : m → ℝ)
    (i j : n) : osqpSysMat P A σ r i j =
      (P + σ • (1 : Matrix n n ℝ) + Aᵀ * Matrix.diagonal r * A) i j := rfl

/-- Symmetry of `osqpSysMat P A σ r` whenever `P.IsSymm`. -/
theorem isSymm_osqpSysMat {P : Matrix n n ℝ} (hP : P.IsSymm) (A : Matrix m n ℝ)
    (σ : ℝ) (r : m → ℝ) : (osqpSysMat P A σ r).IsSymm := by
  rw [osqpSysMat_def, Matrix.IsSymm, transpose_add, transpose_add, hP.eq, transpose_smul,
    transpose_one, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

end SysMatDefs

section SysMatPosDef

private lemma posSemidef_transpose_mul_diagonal_mul {n m : Type*} [Finite n] [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) {r : m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (Aᵀ * Matrix.diagonal r * A).PosSemidef := by
  have := Fintype.ofFinite n
  have hsym : (Aᵀ * Matrix.diagonal r * A).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun x ↦ ?_
  rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, dotProduct]
  simp only [mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hr i, mul_self_nonneg ((A *ᵥ x) i)]

/-- Positive definiteness of `osqpSysMat P A σ r` whenever `P.PosSemidef`, `0 < σ`, and `0 ≤ r`. -/
theorem posDef_osqpSysMat {n m : Type*} [Finite n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (A : Matrix m n ℝ)
    {σ : ℝ} (hσ : 0 < σ) {r : m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (osqpSysMat P A σ r).PosDef := by
  have h_rearrange : osqpSysMat P A σ r =
      σ • (1 : Matrix n n ℝ) + (P + Aᵀ * Matrix.diagonal r * A) := by rw [osqpSysMat_def]; abel
  rw [h_rearrange]
  exact (Matrix.PosDef.one.smul hσ).add_posSemidef
    (hP.add (posSemidef_transpose_mul_diagonal_mul A hr))

/-- Nonsingularity (`IsUnit (...).det`) of `osqpSysMat P A σ r` under `P.PosSemidef`, `0 < σ`,
and `∀ i, 0 ≤ r i`. -/
theorem isUnit_det_osqpSysMat {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (A : Matrix m n ℝ)
    {σ : ℝ} (hσ : 0 < σ) {r : m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    IsUnit (osqpSysMat P A σ r).det :=
  ((osqpSysMat P A σ r).isUnit_iff_isUnit_det).mp (posDef_osqpSysMat hP A hσ hr).isUnit

end SysMatPosDef

section LiteralCounterexample
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Unrepaired OSQP-ADMM step (`q = 0`) mixing unscaled box projection `w = boxClip l u v` with the
mismatched auxiliary update
`v' = diag(r) *ᵥ (A *ᵥ x') + (1 + diag(r)) *ᵥ v - (2 • diag(r) + 1) *ᵥ w`. -/
noncomputable def osqpStepLiteral (P : Matrix n n ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) : (n → ℝ) × (m → ℝ) :=
  let w := boxClip l u xv.2
  let x' := (osqpSysMat P A σ r)⁻¹ *ᵥ
    (σ • xv.1 + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)))
  let ρ := Matrix.diagonal r
  (x', ρ *ᵥ (A *ᵥ x') + (1 + ρ) *ᵥ xv.2 - ((2 : ℝ) • ρ + 1) *ᵥ w)
lemma osqpStepLiteral_def (P : Matrix n n ℝ) (A : Matrix m n ℝ) (l u : m → ℝ) (σ : ℝ)
    (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) : osqpStepLiteral P A l u σ r xv =
      let w := boxClip l u xv.2
      let x' := (osqpSysMat P A σ r)⁻¹ *ᵥ
        (σ • xv.1 + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)))
      let ρ := Matrix.diagonal r
      (x', ρ *ᵥ (A *ᵥ x') + (1 + ρ) *ᵥ xv.2 - ((2 : ℝ) • ρ + 1) *ᵥ w) := rfl
@[simp, grind =] lemma osqpStepLiteral_fst (P : Matrix n n ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) :
    (osqpStepLiteral P A l u σ r xv).1 = (osqpSysMat P A σ r)⁻¹ *ᵥ
      (σ • xv.1 + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • boxClip l u xv.2 - xv.2))) := rfl
@[simp, grind =] lemma osqpStepLiteral_snd (P : Matrix n n ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) :
    (osqpStepLiteral P A l u σ r xv).2 =
      Matrix.diagonal r *ᵥ (A *ᵥ (osqpStepLiteral P A l u σ r xv).1) +
        (1 + Matrix.diagonal r) *ᵥ xv.2 - ((2 : ℝ) • Matrix.diagonal r + 1) *ᵥ boxClip l u xv.2 :=
  rfl
end LiteralCounterexample

section LiteralCounterexampleProof

/-- **Infeasible fixed-point counterexample for `osqpStepLiteral` on `Fin 2`**:
with `P = 1`, `A = 1`, `l = u = fun _ ↦ 1`, `σ = 1`, and `r = fun _ ↦ 1`, all convex QP and
OSQP positivity hypotheses hold (`P.PosDef`, `0 < σ`, `∀ i, 0 < r i`, `∀ i, l i ≤ u i`) and
`x⋆ = fun _ ↦ 1` is the unique global QP minimizer; yet `osqpStepLiteral` has unique fixed point
`(fun _ ↦ -1, fun _ ↦ 4)` with `A *ᵥ x ∉ Set.boxSet l u`, `x ≠ x⋆`, `¬ IsPQPOptimal`, and no
choice of `v` makes `(x⋆, v)` a fixed point. -/
theorem alg5_osqp_literal_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let l : Fin 2 → ℝ := fun _ ↦ 1; let u : Fin 2 → ℝ := fun _ ↦ 1
    let σ : ℝ := 1; let r : Fin 2 → ℝ := fun _ ↦ 1
    let xStar : Fin 2 → ℝ := fun _ ↦ 1
    let xBad : Fin 2 → ℝ := fun _ ↦ -1; let vBad : Fin 2 → ℝ := fun _ ↦ 4
    P.PosDef ∧ 0 < σ ∧ (∀ i, 0 < r i) ∧ (∀ i, l i ≤ u i) ∧
      (∀ x, IsPQPOptimal P 0 A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x ↔ x = xStar) ∧
      (∀ xv, Function.IsFixedPt (osqpStepLiteral P A l u σ r) xv ↔ xv = (xBad, vBad)) ∧
      A *ᵥ xBad ∉ Set.boxSet l u ∧ xBad ≠ xStar ∧
      ¬ IsPQPOptimal P 0 A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) xBad ∧
      ∀ v : Fin 2 → ℝ, ¬ Function.IsFixedPt (osqpStepLiteral P A l u σ r) (xStar, v) := by
  intro P A l u σ r xStar xBad vBad
  have hρ : Matrix.diagonal r = (1 : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.diagonal_one
  have hsys : osqpSysMat P A σ r = Matrix.diagonal (fun _ : Fin 2 ↦ (3 : ℝ)) := by
    rw [osqpSysMat_def, hρ, transpose_one, Matrix.one_mul, Matrix.one_mul, ← Matrix.ext_iff,
      Fin.forall_fin_two]
    simp [Fin.forall_fin_two, P, σ, Matrix.diagonal_apply]; norm_num
  have hinv : (osqpSysMat P A σ r)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (3 : ℝ)⁻¹) := by
    rw [hsys, inv_diagonal_of_ne_zero (fun _ ↦ by norm_num)]
  have hclip : ∀ v : Fin 2 → ℝ, boxClip l u v = xStar := fun v ↦ by
    ext i; simp [boxClip_apply, l, u, xStar]
  have hstep : ∀ x v : Fin 2 → ℝ, osqpStepLiteral P A l u σ r (x, v) =
      (fun i ↦ (x i + 2 - v i) / 3, fun i ↦ (x i + 2 - v i) / 3 + 2 * v i - 3) := fun x v ↦ by
    have h1 : (osqpStepLiteral P A l u σ r (x, v)).1 = fun i ↦ (x i + 2 - v i) / 3 := by
      ext i; rw [osqpStepLiteral_fst, hinv, hclip, hρ]
      simp only [A, transpose_one, one_mulVec, σ, one_smul, mulVec_diagonal, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, xStar]; ring
    refine Prod.ext h1 (funext fun i ↦ ?_)
    rw [osqpStepLiteral_snd, h1, hclip, hρ]
    simp only [A, one_mulVec, add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, xStar]; ring
  have hopt_iff : ∀ x,
      IsPQPOptimal P 0 A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x ↔ x = xStar := fun x ↦ by
    rw [isPQPOptimal_iff, isPQPFeasible_eq_iff]
    have hfeas : ∀ y, IsPQPFeasible A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) y ↔
        y = xStar := fun y ↦ by rw [isPQPFeasible_eq_iff]; simp [A, l, xStar]
    refine ⟨fun ⟨hx, _⟩ ↦ by simpa [A, l, xStar] using hx, fun hx ↦ ?_⟩
    rw [hx]; exact ⟨by simp [A, l, xStar], fun y hy ↦ by rw [(hfeas y).mp hy]⟩
  have hfp_iff : ∀ xv, Function.IsFixedPt (osqpStepLiteral P A l u σ r) xv ↔ xv = (xBad, vBad) := by
    rintro ⟨x, v⟩; rw [Function.IsFixedPt, hstep, Prod.mk.injEq, funext_iff, funext_iff]
    refine ⟨fun ⟨hx, hv⟩ ↦ Prod.ext (funext fun i ↦ by linarith [hx i, hv i])
      (funext fun i ↦ by linarith [hx i, hv i]), fun h ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨fun _ ↦ by norm_num [xBad, vBad], fun _ ↦ by norm_num [xBad, vBad]⟩
  have hne : xBad ≠ xStar := fun h ↦ by have h0 := congrFun h 0; norm_num [xBad, xStar] at h0
  refine ⟨Matrix.PosDef.one, one_pos, fun _ ↦ one_pos, fun _ ↦ le_rfl, hopt_iff, hfp_iff,
    fun hmem ↦ ?_, hne, fun hopt ↦ hne ((hopt_iff xBad).mp hopt),
    fun v hfp ↦ hne.symm (congrArg Prod.fst ((hfp_iff (xStar, v)).mp hfp))⟩
  have h0 := (Set.mem_boxSet_iff.mp hmem 0).1
  simp only [A, one_mulVec, l, xBad] at h0; norm_num at h0

end LiteralCounterexampleProof

section RepairedOsqpStep
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Sharp repaired OSQP-ADMM operator without over-relaxation (`\alpha = 1`) for a box-constrained
QP `(1 / 2) xᵀ P x + qᵀ x` subject to `A x ∈ [l, u]` with diagonal penalty `ρ = Matrix.diagonal r`
and regularization `σ`, using `v' = v + A *ᵥ x' - w`. -/
noncomputable def osqpStep (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) : (n → ℝ) × (m → ℝ) :=
  let w := boxClip l u xv.2
  let x' := (osqpSysMat P A σ r)⁻¹ *ᵥ
    (σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)))
  (x', xv.2 + A *ᵥ x' - w)
lemma osqpStep_def (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ) (σ : ℝ)
    (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) : osqpStep P q A l u σ r xv =
      let w := boxClip l u xv.2
      let x' := (osqpSysMat P A σ r)⁻¹ *ᵥ
        (σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)))
      (x', xv.2 + A *ᵥ x' - w) := rfl
@[simp, grind =] lemma osqpStep_fst (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) : (osqpStep P q A l u σ r xv).1 =
      (osqpSysMat P A σ r)⁻¹ *ᵥ
        (σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • boxClip l u xv.2 - xv.2))) := rfl
@[simp, grind =] lemma osqpStep_snd (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv : (n → ℝ) × (m → ℝ)) :
    (osqpStep P q A l u σ r xv).2 = xv.2 + A *ᵥ (osqpStep P q A l u σ r xv).1 - boxClip l u xv.2 :=
  rfl

/-- Stacked `(n ⊕ m) → ℝ` representation of `osqpStep`, compatible with `vpResidualSq`,
`IsFOMTrajectory`, `IsVerifiedWithin`, and `operatorChain`. -/
noncomputable def osqpStepVec (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (z : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  let xv' := osqpStep P q A l u σ r (z ∘ Sum.inl, z ∘ Sum.inr)
  Sum.elim xv'.1 xv'.2
lemma osqpStepVec_def (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (z : n ⊕ m → ℝ) : osqpStepVec P q A l u σ r z =
      let xv' := osqpStep P q A l u σ r (z ∘ Sum.inl, z ∘ Sum.inr)
      Sum.elim xv'.1 xv'.2 := rfl
@[simp, grind =] lemma osqpStepVec_sumElim (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ)
    (l u : m → ℝ) (σ : ℝ) (r : m → ℝ) (x : n → ℝ) (v : m → ℝ) :
    osqpStepVec P q A l u σ r (Sum.elim x v) =
      Sum.elim (osqpStep P q A l u σ r (x, v)).1 (osqpStep P q A l u σ r (x, v)).2 := rfl

/-- Iterates of `osqpStepVec` commute with `Sum.elim` of iterates of `osqpStep`. -/
@[simp, grind =] theorem iterate_osqpStepVec_sumElim (P : Matrix n n ℝ) (q : n → ℝ)
    (A : Matrix m n ℝ) (l u : m → ℝ) (σ : ℝ) (r : m → ℝ) (x : n → ℝ) (v : m → ℝ) (k : ℕ) :
    (osqpStepVec P q A l u σ r)^[k] (Sum.elim x v) =
      Sum.elim ((osqpStep P q A l u σ r)^[k] (x, v)).1
        ((osqpStep P q A l u σ r)^[k] (x, v)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, osqpStepVec_sumElim]

/-- Relational primitive-step decomposition of one `osqpStep` iteration into box clipping plus two
linear update equations. -/
def IsOsqpStepRel (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv xv' : (n → ℝ) × (m → ℝ)) : Prop :=
  ∃ w : m → ℝ, w = boxClip l u xv.2 ∧
    osqpSysMat P A σ r *ᵥ xv'.1 =
      σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)) ∧
    xv'.2 = xv.2 + A *ᵥ xv'.1 - w
lemma isOsqpStepRel_def (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (σ : ℝ) (r : m → ℝ) (xv xv' : (n → ℝ) × (m → ℝ)) :
    IsOsqpStepRel P q A l u σ r xv xv' = (∃ w : m → ℝ, w = boxClip l u xv.2 ∧
      osqpSysMat P A σ r *ᵥ xv'.1 =
        σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)) ∧
      xv'.2 = xv.2 + A *ᵥ xv'.1 - w) := rfl
@[simp, grind =] lemma isOsqpStepRel_iff {P : Matrix n n ℝ} {q : n → ℝ} {A : Matrix m n ℝ}
    {l u : m → ℝ} {σ : ℝ} {r : m → ℝ} {xv xv' : (n → ℝ) × (m → ℝ)} :
    IsOsqpStepRel P q A l u σ r xv xv' ↔ ∃ w : m → ℝ, w = boxClip l u xv.2 ∧
      osqpSysMat P A σ r *ᵥ xv'.1 =
        σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)) ∧
      xv'.2 = xv.2 + A *ᵥ xv'.1 - w := Iff.rfl

/-- When `IsUnit (osqpSysMat P A σ r).det`, `IsOsqpStepRel` holds iff `xv' = osqpStep ... xv`. -/
theorem isOsqpStepRel_iff_eq_osqpStep {P : Matrix n n ℝ} (q : n → ℝ) {A : Matrix m n ℝ}
    (l u : m → ℝ) {σ : ℝ} {r : m → ℝ} (hdet : IsUnit (osqpSysMat P A σ r).det)
    (xv xv' : (n → ℝ) × (m → ℝ)) :
    IsOsqpStepRel P q A l u σ r xv xv' ↔ xv' = osqpStep P q A l u σ r xv := by
  rw [isOsqpStepRel_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl, hx', hv'⟩
    have hmul := congrArg ((osqpSysMat P A σ r)⁻¹ *ᵥ ·) hx'
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hmul
    exact Prod.ext hmul (by rw [hv', hmul]; rfl)
  · rintro rfl; refine ⟨boxClip l u xv.2, rfl, ?_, rfl⟩
    rw [osqpStep_fst, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- **Primitive-step and SDP-relaxation lift compatibility of `osqpStep`**: under `∀ i, l i ≤ u i`
and `IsUnit (osqpSysMat P A σ r).det`, each `osqpStep` evaluation decomposes into a two-`vecMax`
box projection lifting to `IsBoxProxRelaxed` followed by two `IsAffineStep` equations lifting into
`affineRelaxSet`. -/
theorem osqpStep_sdp_lift {P : Matrix n n ℝ} (q : n → ℝ) {A : Matrix m n ℝ} {l u : m → ℝ}
    (hlu : ∀ i, l i ≤ u i) {σ : ℝ} {r : m → ℝ} (hdet : IsUnit (osqpSysMat P A σ r).det)
    (xv : (n → ℝ) × (m → ℝ)) :
    let w := boxClip l u xv.2; let xv' := osqpStep P q A l u σ r xv; let D := osqpSysMat P A σ r
    let M_x := Matrix.fromCols (σ • (1 : Matrix n n ℝ))
      (Matrix.fromCols ((2 : ℝ) • (Aᵀ * Matrix.diagonal r)) (-(Aᵀ * Matrix.diagonal r)))
    w = Optimization.vecMax (-Optimization.vecMax (-xv.2) (-u)) l ∧
      IsSetProxMin (Set.boxSet l u) xv.2 w ∧
      (∃ (y : m → ℝ) (M₁ M₂ : Matrix ((m ⊕ m) ⊕ m) ((m ⊕ m) ⊕ m) ℝ),
        IsBoxProxRelaxed l u xv.2 y w M₁ M₂) ∧
      IsAffineStep D M_x (-1 : Matrix n n ℝ) q (Sum.elim xv.1 (Sum.elim w xv.2)) xv'.1 ∧
      IsAffineStep (1 : Matrix m m ℝ) (Matrix.fromCols A 1) (-1 : Matrix m m ℝ) w
        (Sum.elim xv'.1 xv.2) xv'.2 ∧
      (∃ (N₁ : Matrix n n ℝ) (N₂ : Matrix ((n ⊕ (m ⊕ m)) ⊕ n) ((n ⊕ (m ⊕ m)) ⊕ n) ℝ),
        (xv'.1, Sum.elim xv.1 (Sum.elim w xv.2), q, N₁, N₂) ∈ affineRelaxSet D M_x (-1)) := by
  intro w xv' D M_x
  obtain ⟨hprox, hbox⟩ := exists_isBoxProxRelaxed_of_eq_boxClip hlu (rfl : w = boxClip l u xv.2)
  obtain ⟨w₀, hw₀, hx_eq, hv_eq⟩ := (isOsqpStepRel_iff_eq_osqpStep q l u hdet xv xv').mpr rfl
  rw [show w₀ = w from hw₀] at hx_eq hv_eq
  have hMx : M_x *ᵥ Sum.elim xv.1 (Sum.elim w xv.2) + (-1 : Matrix n n ℝ) *ᵥ q =
      σ • xv.1 - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • w - xv.2)) := by
    dsimp only [M_x]
    rw [fromCols_mulVec, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl,
      Sum.elim_comp_inr, smul_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, neg_mulVec, one_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, mulVec_sub,
      mulVec_smul, smul_eq_mul]; ring
  have haff_x : IsAffineStep D M_x (-1 : Matrix n n ℝ) q
      (Sum.elim xv.1 (Sum.elim w xv.2)) xv'.1 := by rw [isAffineStep_iff, hMx]; exact hx_eq
  have haff_v : IsAffineStep (1 : Matrix m m ℝ) (Matrix.fromCols A 1) (-1 : Matrix m m ℝ) w
      (Sum.elim xv'.1 xv.2) xv'.2 := by
    rw [isAffineStep_iff, one_mulVec, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, neg_mulVec, one_mulVec, hv_eq]; abel
  exact ⟨boxClip_def l u xv.2, hprox, hbox, haff_x, haff_v, Matrix.vecMulVec xv'.1 xv'.1,
    Matrix.vecMulVec (Sum.elim (Sum.elim xv.1 (Sum.elim w xv.2)) q)
      (Sum.elim (Sum.elim xv.1 (Sum.elim w xv.2)) q),
    affineExactSet_subset_affineRelaxSet D M_x (-1)
      (mem_affineExactSet_iff.mpr ⟨isAffineStep_iff.mp haff_x, rfl, rfl⟩)⟩

end RepairedOsqpStep

/-! ### Box-Constrained QP KKT Conditions and Fixed-Point Bijection -/

section BoxQPKKT

private lemma boxClip_mem_boxSet {m : Type*} {l u : m → ℝ} (hlu : ∀ i, l i ≤ u i) (v : m → ℝ) :
    boxClip l u v ∈ Set.boxSet l u :=
  Set.mem_boxSet_iff.mpr fun i ↦ by
    rw [boxClip_apply]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (hlu i)⟩

private lemma scalar_boxClip_vi {a b : ℝ} (hab : a ≤ b) (v : ℝ) {z : ℝ} (haz : a ≤ z)
    (hzb : z ≤ b) : (v - max (min v b) a) * (z - max (min v b) a) ≤ 0 := by
  rcases le_total v a with hva | hav
  · rw [min_eq_left (hva.trans hab), max_eq_right hva]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hva) (sub_nonneg.mpr haz)
  · rcases le_total v b with hvb | hbv
    · rw [min_eq_left hvb, max_eq_left hav, sub_self, zero_mul]
    · rw [min_eq_right hbv, max_eq_left hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbv) (sub_nonpos.mpr hzb)

section KKTTheory
variable {n m : Type*} [Fintype n] [Fintype m]

/-- First-order primal-dual KKT predicate for minimizing `(1 / 2) xᵀ P x + qᵀ x` subject to
`A x ∈ [l, u]`, with normal-cone variational condition `∀ z ∈ [l, u], y ⬝ᵥ (z - A x) ≤ 0`. -/
def IsBoxQPKKT (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) : Prop :=
  A *ᵥ x ∈ Set.boxSet l u ∧ P *ᵥ x + q + Aᵀ *ᵥ y = 0 ∧
    ∀ z ∈ Set.boxSet l u, y ⬝ᵥ (z - A *ᵥ x) ≤ 0
lemma isBoxQPKKT_def (P : Matrix n n ℝ) (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ)
    (x : n → ℝ) (y : m → ℝ) : IsBoxQPKKT P q A l u x y =
      (A *ᵥ x ∈ Set.boxSet l u ∧ P *ᵥ x + q + Aᵀ *ᵥ y = 0 ∧
        ∀ z ∈ Set.boxSet l u, y ⬝ᵥ (z - A *ᵥ x) ≤ 0) := rfl
@[simp, grind =] lemma isBoxQPKKT_iff {P : Matrix n n ℝ} {q : n → ℝ} {A : Matrix m n ℝ}
    {l u : m → ℝ} {x : n → ℝ} {y : m → ℝ} : IsBoxQPKKT P q A l u x y ↔
      A *ᵥ x ∈ Set.boxSet l u ∧ P *ᵥ x + q + Aᵀ *ᵥ y = 0 ∧
        ∀ z ∈ Set.boxSet l u, y ⬝ᵥ (z - A *ᵥ x) ≤ 0 := Iff.rfl

private lemma qpObj_sub_of_isBoxQPKKT {P : Matrix n n ℝ} (hPsym : P.IsSymm) {q : n → ℝ}
    {A : Matrix m n ℝ} {l u : m → ℝ} {x : n → ℝ} {y : m → ℝ} (hkkt : IsBoxQPKKT P q A l u x y)
    {x' : n → ℝ} (hfeas' : A *ᵥ x' ∈ Set.boxSet l u) :
    (1 / 2 : ℝ) * ((x' - x) ⬝ᵥ (P *ᵥ (x' - x))) ≤
      Optimization.qpObj P q x' - Optimization.qpObj P q x := by
  obtain ⟨_, hstat, hnc⟩ := isBoxQPKKT_iff.mp hkkt
  have hdiff := Optimization.qpObj_sub_eq hPsym q x x'
  have hgrad : q + P *ᵥ x = -(Aᵀ *ᵥ y) := by
    rw [add_comm q (P *ᵥ x)]; exact eq_neg_of_add_eq_zero_left hstat
  have hlin : (q + P *ᵥ x) ⬝ᵥ (x' - x) = -(y ⬝ᵥ (A *ᵥ x' - A *ᵥ x)) := by
    rw [hgrad, neg_dotProduct, ← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec,
      mulVec_sub]
  linarith [hnc (A *ᵥ x') hfeas']

/-- **KKT global optimality sufficiency**: when `P.PosSemidef`, any `(x, y)` satisfying
`IsBoxQPKKT P q A l u x y` is a global minimizer (`IsPQPOptimal`). -/
theorem isPQPOptimal_of_isBoxQPKKT {P : Matrix n n ℝ} (hP : P.PosSemidef) {q : n → ℝ}
    {A : Matrix m n ℝ} {l u : m → ℝ} {x : n → ℝ} {y : m → ℝ}
    (hkkt : IsBoxQPKKT P q A l u x y) :
    IsPQPOptimal P q A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x := by
  refine ⟨(isPQPFeasible_coe_coe_iff A l u x).mpr (isBoxQPKKT_iff.mp hkkt).1, fun x' hx' ↦ ?_⟩
  have hle := qpObj_sub_of_isBoxQPKKT (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) hkkt
    ((isPQPFeasible_coe_coe_iff A l u x').mp hx')
  have hquad : 0 ≤ (x' - x) ⬝ᵥ (P *ᵥ (x' - x)) := by
    simpa using hP.dotProduct_mulVec_nonneg (x' - x)
  linarith

/-- **Strict uniqueness of KKT primal solutions** when `P.PosDef`. -/
theorem eq_of_isBoxQPKKT_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) {q : n → ℝ}
    {A : Matrix m n ℝ} {l u : m → ℝ} {x x' : n → ℝ} {y : m → ℝ}
    (hkkt : IsBoxQPKKT P q A l u x y)
    (hopt' : IsPQPOptimal P q A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x') :
    x' = x := by
  by_contra hne
  have hle₁ : Optimization.qpObj P q x' ≤ Optimization.qpObj P q x :=
    hopt'.2 x (isPQPOptimal_of_isBoxQPKKT hP.posSemidef hkkt).1
  have hle₂ := qpObj_sub_of_isBoxQPKKT (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) hkkt
    ((isPQPFeasible_coe_coe_iff A l u x').mp hopt'.1)
  have hquad : 0 < (x' - x) ⬝ᵥ (P *ᵥ (x' - x)) := by
    simpa using hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- **KKT necessity and sufficiency** for convex box-constrained QPs (`P.PosSemidef`):
`IsPQPOptimal` holds if and only if there exists a dual vector `y` satisfying `IsBoxQPKKT`. -/
theorem isPQPOptimal_coe_coe_iff_exists_isBoxQPKKT {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (q : n → ℝ) (A : Matrix m n ℝ) (l u : m → ℝ) (x : n → ℝ) :
    IsPQPOptimal P q A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x ↔
      ∃ y : m → ℝ, IsBoxQPKKT P q A l u x y := by
  refine ⟨fun hopt ↦ ?_, fun ⟨y, hkkt⟩ ↦ isPQPOptimal_of_isBoxQPKKT hP hkkt⟩
  let A_stack : Matrix (m ⊕ m) n ℝ := Matrix.fromRows A (-A)
  let b_stack : m ⊕ m → ℝ := Sum.elim u (-l)
  have hfeas_iff : ∀ z : n → ℝ,
      IsPQPFeasible A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) z ↔
        Optimization.IsQPFeasible A_stack b_stack z := fun z ↦ by
    rw [isPQPFeasible_coe_coe_iff, Set.mem_boxSet_iff, Optimization.isQPFeasible_iff]
    refine ⟨?_, fun hz i ↦ ?_⟩
    · rintro hz (i | i)
      · simp [A_stack, b_stack, fromRows_mulVec, (hz i).2]
      · simp only [A_stack, b_stack, fromRows_mulVec, Sum.elim_inr, neg_mulVec, Pi.neg_apply]
        linarith [(hz i).1]
    · have h1 := hz (Sum.inl i); have h2 := hz (Sum.inr i)
      simp only [A_stack, b_stack, fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, neg_mulVec,
        Pi.neg_apply] at h1 h2
      exact ⟨by linarith, h1⟩
  have hqp_opt : Optimization.IsQPPrimalOpt P q A_stack b_stack x :=
    ⟨(hfeas_iff x).mp hopt.1, fun z hz ↦ hopt.2 z ((hfeas_iff z).mpr hz)⟩
  obtain ⟨lam, hlam_kkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt
    (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian) hqp_opt
  obtain ⟨hfeas_s, hnn, hcomp, hstat⟩ := Optimization.isQPKKT_iff.mp hlam_kkt
  let lam_u : m → ℝ := lam ∘ Sum.inl
  let lam_l : m → ℝ := lam ∘ Sum.inr
  refine ⟨lam_u - lam_l, (isPQPFeasible_coe_coe_iff A l u x).mp ((hfeas_iff x).mpr hfeas_s),
    ?_, fun z hz ↦ ?_⟩
  · have hAt : A_stackᵀ *ᵥ lam = Aᵀ *ᵥ (lam_u - lam_l) := by
      dsimp only [A_stack, lam_u, lam_l]
      rw [transpose_fromRows, fromCols_mulVec, transpose_neg, neg_mulVec, mulVec_sub,
        ← sub_eq_add_neg]
    rw [add_comm (P *ᵥ x) q, ← hAt]; exact hstat
  · rw [Set.mem_boxSet_iff] at hz
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hcu := hcomp (Sum.inl i); have hcl := hcomp (Sum.inr i)
    simp only [A_stack, b_stack, fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, neg_mulVec,
      Pi.neg_apply] at hcu hcl
    have hid : (lam_u i - lam_l i) * (z i - (A *ᵥ x) i) =
        lam_u i * (z i - u i) - lam_u i * ((A *ᵥ x) i - u i) -
          lam_l i * (z i - l i) - lam_l i * (-(A *ᵥ x) i - -l i) := by ring
    dsimp only [lam_u, lam_l, Function.comp_apply] at hid ⊢
    rw [hid, hcu, hcl]
    nlinarith [hnn (Sum.inl i), hnn (Sum.inr i), (hz i).1, (hz i).2]

end KKTTheory

section FixedPointEquivalence
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **OSQP fixed-point → KKT theorem**: for nonsingular `osqpSysMat P A σ r`, nonnegative weights
`∀ i, 0 ≤ r i`, and `∀ i, l i ≤ u i`, every fixed point `(x, v)` of `osqpStep P q A l u σ r`
satisfies `A *ᵥ x = boxClip l u v ∈ Set.boxSet l u` and
`IsBoxQPKKT P q A l u x (Matrix.diagonal r *ᵥ (v - boxClip l u v))`. -/
theorem isBoxQPKKT_of_isFixedPt_osqpStep {P : Matrix n n ℝ} {q : n → ℝ} {A : Matrix m n ℝ}
    {l u : m → ℝ} {σ : ℝ} {r : m → ℝ} (hdet : IsUnit (osqpSysMat P A σ r).det)
    (hr : ∀ i, 0 ≤ r i) (hlu : ∀ i, l i ≤ u i) {x : n → ℝ} {v : m → ℝ}
    (hfp : Function.IsFixedPt (osqpStep P q A l u σ r) (x, v)) :
    A *ᵥ x = boxClip l u v ∧ A *ᵥ x ∈ Set.boxSet l u ∧
      IsBoxQPKKT P q A l u x (Matrix.diagonal r *ᵥ (v - boxClip l u v)) := by
  obtain ⟨hx_fp, hv_fp⟩ := Prod.mk.inj hfp
  dsimp only [osqpStep_fst, osqpStep_snd] at hx_fp hv_fp
  rw [hx_fp] at hv_fp
  let w := boxClip l u v
  have hAx : A *ᵥ x = w := by
    ext i; have hi := congrFun hv_fp i
    change v i + (A *ᵥ x) i - w i = v i at hi; linarith
  have hmem : A *ᵥ x ∈ Set.boxSet l u := hAx ▸ boxClip_mem_boxSet hlu v
  have hmul := congrArg (osqpSysMat P A σ r *ᵥ ·) hx_fp
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, osqpSysMat_def, add_mulVec,
    add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hAx] at hmul
  have hstat : P *ᵥ x + q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ (v - w)) = 0 := by
    have hdiff : Matrix.diagonal r *ᵥ (v - w) =
        Matrix.diagonal r *ᵥ w - Matrix.diagonal r *ᵥ ((2 : ℝ) • w - v) := by
      rw [← mulVec_sub]; congr 1; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, mulVec_sub]
    ext i; have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
  refine ⟨hAx, hmem, isBoxQPKKT_iff.mpr ⟨hmem, hstat, fun z hz ↦ ?_⟩⟩
  rw [Set.mem_boxSet_iff] at hz; rw [hAx]
  simp only [mulVec_diagonal, dotProduct, Pi.sub_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hvi := scalar_boxClip_vi (hlu i) (v i) (hz i).1 (hz i).2
  dsimp only [w]
  rw [boxClip_apply, mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (hr i) hvi

/-- **KKT → OSQP fixed-point theorem**: for nonsingular `osqpSysMat P A σ r` and strictly positive
diagonal weights `∀ i, 0 < r i`, every KKT pair `(x, y)` maps via
`v := A *ᵥ x + (Matrix.diagonal r)⁻¹ *ᵥ y` (`v i = (A *ᵥ x) i + y i / r i`) to a fixed point of
`osqpStep P q A l u σ r` satisfying `boxClip l u v = A *ᵥ x` and
`Matrix.diagonal r *ᵥ (v - boxClip l u v) = y`. -/
theorem isFixedPt_osqpStep_of_isBoxQPKKT {P : Matrix n n ℝ} {q : n → ℝ} {A : Matrix m n ℝ}
    {l u : m → ℝ} {σ : ℝ} {r : m → ℝ} (hdet : IsUnit (osqpSysMat P A σ r).det)
    (hr : ∀ i, 0 < r i) {x : n → ℝ} {y : m → ℝ} (hkkt : IsBoxQPKKT P q A l u x y) :
    let v := A *ᵥ x + (Matrix.diagonal r)⁻¹ *ᵥ y
    (∀ i, v i = (A *ᵥ x) i + y i / r i) ∧ boxClip l u v = A *ᵥ x ∧
      Matrix.diagonal r *ᵥ (v - boxClip l u v) = y ∧
      Function.IsFixedPt (osqpStep P q A l u σ r) (x, v) := by
  intro v
  obtain ⟨hfeas, hstat, hnc⟩ := isBoxQPKKT_iff.mp hkkt
  rw [Set.mem_boxSet_iff] at hfeas
  have hv_coord : ∀ i, v i = (A *ᵥ x) i + y i / r i := fun i ↦ by
    dsimp only [v]
    rw [inv_diagonal_of_ne_zero (fun j ↦ (hr j).ne'), Pi.add_apply, mulVec_diagonal, div_eq_inv_mul]
  have hnc_coord : ∀ (i : m) (t : ℝ), l i ≤ t → t ≤ u i → y i * (t - (A *ᵥ x) i) ≤ 0 := by
    intro i t hlt htu
    let z : m → ℝ := Function.update (A *ᵥ x) i t
    have hz_mem : z ∈ Set.boxSet l u := Set.mem_boxSet_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [z, hlt, htu]
      · simp [z, hji, hfeas j]
    have hdot : y ⬝ᵥ (z - A *ᵥ x) = y i * (t - (A *ᵥ x) i) := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [z]
      · intro j _ hji; simp [z, hji]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    exact hdot ▸ hnc z hz_mem
  have hclip : boxClip l u v = A *ᵥ x := by
    ext i; rw [boxClip_apply, hv_coord i]
    have hli := (hfeas i).1; have hui := (hfeas i).2
    have hlu_i := hli.trans hui; have hri := hr i
    rcases le_total 0 (y i) with hy0 | hy0
    · have hdiv_nn : 0 ≤ y i / r i := div_nonneg hy0 hri.le
      rcases hui.lt_or_eq with hlt_u | heq_u
      · rw [show y i = 0 by nlinarith [hnc_coord i (u i) hlu_i le_rfl], zero_div, add_zero,
          min_eq_left hui, max_eq_left hli]
      · rw [heq_u, min_eq_right (by linarith), max_eq_left hlu_i]
    · have hdiv_np : y i / r i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy0 hri.le
      rcases hli.lt_or_eq with hlt_l | heq_l
      · rw [show y i = 0 by nlinarith [hnc_coord i (l i) le_rfl hlu_i], zero_div, add_zero,
          min_eq_left hui, max_eq_left hli]
      · rw [← heq_l, min_eq_left (by linarith), max_eq_right (by linarith)]
  have hry : Matrix.diagonal r *ᵥ (v - boxClip l u v) = y := by
    rw [hclip]; ext i
    rw [mulVec_diagonal, Pi.sub_apply, hv_coord i, add_sub_cancel_left,
      mul_div_cancel₀ _ (hr i).ne']
  refine ⟨hv_coord, hclip, hry, ?_⟩
  rw [Function.IsFixedPt]
  have hrhs : σ • x - q + Aᵀ *ᵥ (Matrix.diagonal r *ᵥ ((2 : ℝ) • boxClip l u v - v)) =
      osqpSysMat P A σ r *ᵥ x := by
    have h2w : Matrix.diagonal r *ᵥ ((2 : ℝ) • boxClip l u v - v) =
        Matrix.diagonal r *ᵥ (A *ᵥ x) - y := by
      rw [← hry, ← mulVec_sub, hclip]
      congr 1; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2w, mulVec_sub, osqpSysMat_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec]
    ext i; have hsi := congrFun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsi ⊢; linarith
  have hx' : (osqpStep P q A l u σ r (x, v)).1 = x := by
    rw [osqpStep_fst, hrhs, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  exact Prod.ext hx' (by rw [osqpStep_snd, hx', hclip, add_sub_cancel_right])

/-- Convex (`P.PosSemidef`) equivalence between existence of an OSQP fixed point `(x, v)` and
existence of a KKT multiplier `y` for every positive diagonal matrix `ρ = Matrix.diagonal r`. -/
theorem exists_isFixedPt_osqpStep_iff_exists_isBoxQPKKT {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (q : n → ℝ) (A : Matrix m n ℝ) {l u : m → ℝ} (hlu : ∀ i, l i ≤ u i)
    {σ : ℝ} (hσ : 0 < σ) {r : m → ℝ} (hr : ∀ i, 0 < r i) (x : n → ℝ) :
    (∃ v : m → ℝ, Function.IsFixedPt (osqpStep P q A l u σ r) (x, v)) ↔
      ∃ y : m → ℝ, IsBoxQPKKT P q A l u x y := by
  have hdet := isUnit_det_osqpSysMat hP A hσ (fun i ↦ (hr i).le)
  exact ⟨fun ⟨v, hfp⟩ ↦
      ⟨_, (isBoxQPKKT_of_isFixedPt_osqpStep hdet (fun i ↦ (hr i).le) hlu hfp).2.2⟩,
    fun ⟨y, hkkt⟩ ↦ ⟨_, (isFixedPt_osqpStep_of_isBoxQPKKT hdet hr hkkt).2.2.2⟩⟩

/-- **Master OSQP fixed-point ↔ global `PQP` optimality theorem**: under `P.PosSemidef`, `0 < σ`,
`∀ i, 0 < r i`, and `∀ i, l i ≤ u i`, `x` is a global minimizer (`IsPQPOptimal`) iff `(x, v)` is
a fixed point of `osqpStep P q A l u σ r` for some auxiliary vector `v`. -/
theorem exists_isFixedPt_osqpStep_iff_isPQPOptimal {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (q : n → ℝ) (A : Matrix m n ℝ) {l u : m → ℝ} (hlu : ∀ i, l i ≤ u i)
    {σ : ℝ} (hσ : 0 < σ) {r : m → ℝ} (hr : ∀ i, 0 < r i) (x : n → ℝ) :
    (∃ v : m → ℝ, Function.IsFixedPt (osqpStep P q A l u σ r) (x, v)) ↔
      IsPQPOptimal P q A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) x := by
  rw [exists_isFixedPt_osqpStep_iff_exists_isBoxQPKKT hP q A hlu hσ hr,
    isPQPOptimal_coe_coe_iff_exists_isBoxQPKKT hP]

end FixedPointEquivalence
end BoxQPKKT
end OsqpAdmm

/-! ### 3. Shift Warm-Starting & Scalar vs Diagonal `ρ` Comparison Witness -/

section WarmStartAndComparison

section ShiftWarmStart
variable {N : ℕ} {d_u : Type*}

/-- Receding-horizon MPC shift warm-start: shifts `u 1, ..., u (N - 1)` one step earlier and
repeats the terminal control `u (N - 1)` at the final horizon index. -/
def mpcShiftWarmStart (u : Fin N → d_u → ℝ) : Fin N → d_u → ℝ :=
  fun t ↦ if h : t.1 + 1 < N then u ⟨t.1 + 1, h⟩ else u t
lemma mpcShiftWarmStart_def (u : Fin N → d_u → ℝ) :
    mpcShiftWarmStart u = fun t ↦ if h : t.1 + 1 < N then u ⟨t.1 + 1, h⟩ else u t := rfl
@[simp, grind =] lemma mpcShiftWarmStart_apply (u : Fin N → d_u → ℝ) (t : Fin N) :
    mpcShiftWarmStart u t = if h : t.1 + 1 < N then u ⟨t.1 + 1, h⟩ else u t := rfl

/-- Recursive primal feasibility of `mpcShiftWarmStart`: if `u` satisfies
`IsMpcInputFeasible u_max d_max u₀ u` and `0 ≤ d_max`, then `mpcShiftWarmStart u` is feasible for
the subsequent MPC instance with updated previous input `u ⟨0, h0⟩`. -/
theorem isMpcInputFeasible_mpcShiftWarmStart [Fintype d_u] {u_max d_max : ℝ}
    (hd : 0 ≤ d_max) {u₀ : d_u → ℝ} {u : Fin N → d_u → ℝ} (h0 : 0 < N)
    (hfeas : IsMpcInputFeasible u_max d_max u₀ u) :
    IsMpcInputFeasible u_max d_max (u ⟨0, h0⟩) (mpcShiftWarmStart u) := by
  obtain ⟨humax, -, hdstep⟩ := isMpcInputFeasible_iff.mp hfeas
  rw [isMpcInputFeasible_iff]
  refine ⟨fun t ↦ ?_, fun _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mpcShiftWarmStart_apply]; split_ifs with h; exacts [humax ⟨t.1 + 1, h⟩, humax t]
  · rw [mpcShiftWarmStart_apply]; split_ifs with h
    · simpa using hdstep ⟨0, h0⟩ h
    · simp [hd]
  · rw [mpcShiftWarmStart_apply, mpcShiftWarmStart_apply]; simp only [ht, ↓reduceDIte]
    split_ifs with h2
    · exact hdstep ⟨t.1 + 1, ht⟩ h2
    · simp [hd]

end ShiftWarmStart

section OsqpWarmStartInit
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Initial primal-auxiliary iterate `(x₀, Matrix.diagonal r *ᵥ (A *ᵥ x₀))` for OSQP warm-starting.
-/
def osqpWarmStartInit (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) : (n → ℝ) × (m → ℝ) :=
  (x₀, Matrix.diagonal r *ᵥ (A *ᵥ x₀))
lemma osqpWarmStartInit_def (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) :
    osqpWarmStartInit A r x₀ = (x₀, Matrix.diagonal r *ᵥ (A *ᵥ x₀)) := rfl
@[simp, grind =] lemma osqpWarmStartInit_fst (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) :
    (osqpWarmStartInit A r x₀).1 = x₀ := rfl
@[simp, grind =] lemma osqpWarmStartInit_snd (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) :
    (osqpWarmStartInit A r x₀).2 = Matrix.diagonal r *ᵥ (A *ᵥ x₀) := rfl

/-- Stacked `n ⊕ m → ℝ` form of `osqpWarmStartInit`. -/
def osqpWarmStartVec (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) : n ⊕ m → ℝ :=
  Sum.elim x₀ (Matrix.diagonal r *ᵥ (A *ᵥ x₀))
lemma osqpWarmStartVec_def (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) :
    osqpWarmStartVec A r x₀ = Sum.elim x₀ (Matrix.diagonal r *ᵥ (A *ᵥ x₀)) := rfl
@[simp, grind =] lemma osqpWarmStartVec_inl (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) (i : n) :
    osqpWarmStartVec A r x₀ (Sum.inl i) = x₀ i := rfl
@[simp, grind =] lemma osqpWarmStartVec_inr (A : Matrix m n ℝ) (r : m → ℝ) (x₀ : n → ℝ) (i : m) :
    osqpWarmStartVec A r x₀ (Sum.inr i) = r i * (A *ᵥ x₀) i := by
  rw [osqpWarmStartVec_def, Sum.elim_inr, mulVec_diagonal]

end OsqpWarmStartInit

section ScalarVsDiagonalWitness

/-- Strict decrease of the equality-constrained penalty damping factor `(σ + 1) / (p₀ + σ + r)`
with respect to increasing penalty weight `0 < r₁ < r₂` when `0 ≤ p₀` and `0 < σ`. -/
theorem osqpEqModeFactor_strictAnti {p₀ σ r₁ r₂ : ℝ} (hp₀ : 0 ≤ p₀) (hσ : 0 < σ)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (σ + 1) / (p₀ + σ + r₂) < (σ + 1) / (p₀ + σ + r₁) :=
  div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- **Scalar `ρ = (1, 1)` vs Diagonal `ρ = (10, 1)` OSQP comparison witness on `Fin 2`**:
on the strictly convex box-constrained QP with `P = Matrix.diagonal ![4, 2]`, `q = 0`, `A = 1`,
equality constraint `l 0 = u 0 = 1` on coordinate `0`, inequality constraint `-1 = l 1 < u 1 = 1`
on coordinate `1`, `σ = 1`, and identical warm-start `z₀ = osqpWarmStartVec A r ![0, 1 / 2]`:
1. Both instances share the exact same QP curvature `[μ, L] = [2, 4]` and unique optimizer
   `![1, 0]`;
2. `r_diag = ![10, 1]` has strictly smaller equality-mode factor `2 / 15 < 1 / 3`;
3. At `K = 1`, `r_diag` exhibits a larger residual (`49 / 72 < 145 / 72`) due to the equality
   penalty `10`;
4. At both `K = 2` (`641 / 7200 < 89 / 288`) and `K = 3`, `r_diag` achieves a strictly smaller
   fixed-point residual than `r_scalar`. -/
theorem osqp_scalar_vs_diagonal_rho_fin2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let σ : ℝ := 1
    let l : Fin 2 → ℝ := ![1, -1]; let u : Fin 2 → ℝ := ![1, 1]
    let r_scalar : Fin 2 → ℝ := ![1, 1]; let r_diag : Fin 2 → ℝ := ![10, 1]
    let x₀ : Fin 2 → ℝ := ![0, 1 / 2]; let z₀ : Fin 2 ⊕ Fin 2 → ℝ := osqpWarmStartVec A r_scalar x₀
    let T_scalar : Unit → (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) :=
      fun _ ↦ osqpStepVec P 0 A l u σ r_scalar
    let T_diag : Unit → (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ) :=
      fun _ ↦ osqpStepVec P 0 A l u σ r_diag
    P.PosDef ∧ l 0 = u 0 ∧ l 1 < u 1 ∧ osqpWarmStartVec A r_diag x₀ = z₀ ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        2 * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ ∧ ⟪v, P.toEuclideanLin v⟫_ℝ ≤ 4 * ‖v‖ ^ 2) ∧
      IsBoxQPKKT P 0 A l u ![1, 0] ![-4, 0] ∧
      IsPQPOptimal P 0 A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) ![1, 0] ∧
      (σ + 1) / (4 + σ + r_diag 0) < (σ + 1) / (4 + σ + r_scalar 0) ∧
      vpResidualSq T_scalar 1 (z₀, ()) < vpResidualSq T_diag 1 (z₀, ()) ∧
      vpResidualSq T_diag 2 (z₀, ()) < vpResidualSq T_scalar 2 (z₀, ()) ∧
      vpResidualSq T_diag 3 (z₀, ()) < vpResidualSq T_scalar 3 (z₀, ()) := by
  intro P A σ l u r_scalar r_diag x₀ z₀ T_scalar T_diag
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun x hx ↦ ?_
    rw [star_trivial]; dsimp only [P]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (funext (Fin.forall_fin_two.mpr ⟨hall.1, hall.2⟩))
    rcases hne with h0 | h1
    · linarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · linarith [mul_self_nonneg (x 0), mul_self_pos.mpr h1]
  have hcurv : ∀ v : EuclideanSpace ℝ (Fin 2),
      2 * ‖v‖ ^ 2 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ ∧ ⟪v, P.toEuclideanLin v⟫_ℝ ≤ 4 * ‖v‖ ^ 2 := by
    intro v
    have hnorm : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hinner : ⟪v, P.toEuclideanLin v⟫_ℝ = 4 * (v.ofLp 0) ^ 2 + 2 * (v.ofLp 1) ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change (P *ᵥ v.ofLp) 0 * v.ofLp 0 + (P *ᵥ v.ofLp) 1 * v.ofLp 1 = _
      simp only [P, mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hnorm, hinner]
    exact ⟨by nlinarith [sq_nonneg (v.ofLp 0)], by nlinarith [sq_nonneg (v.ofLp 1)]⟩
  have hkkt : IsBoxQPKKT P 0 A l u ![1, 0] ![-4, 0] := by
    rw [isBoxQPKKT_iff]
    refine ⟨Set.mem_boxSet_iff.mpr (Fin.forall_fin_two.mpr (by norm_num [A, l, u])),
      funext (Fin.forall_fin_two.mpr (by simp [P, A, mulVec_diagonal])), fun z hz ↦ ?_⟩
    have hz0 := Set.mem_boxSet_iff.mp hz 0
    have hz0_eq : z 0 = 1 := le_antisymm hz0.2 hz0.1
    simp [A, dotProduct, Fin.sum_univ_two, hz0_eq]
  have hopt : IsPQPOptimal P 0 A (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal)) ![1, 0] :=
    isPQPOptimal_of_isBoxQPKKT hP.posSemidef hkkt
  have hz₀_eq : osqpWarmStartVec A r_diag x₀ = z₀ := by
    ext idx; rcases idx with i | i
    · rfl
    · revert i; rw [Fin.forall_fin_two]; simp [z₀, osqpWarmStartVec_inr, A, r_diag, r_scalar, x₀]
  have hz₀_sum : z₀ = Sum.elim x₀ x₀ := by
    ext idx; rcases idx with i | i
    · rfl
    · revert i; rw [Fin.forall_fin_two]; simp [z₀, osqpWarmStartVec_inr, A, r_scalar, x₀]
  have hstep_formula : ∀ (r : Fin 2 → ℝ) (d0 : ℝ), d0 = 5 + r 0 → d0 ≠ 0 → r 1 = 1 →
      ∀ x v : Fin 2 → ℝ, osqpStep P 0 A l u σ r (x, v) =
        (![(x 0 + r 0 * (2 - v 0)) / d0, (x 1 + (2 * max (min (v 1) 1) (-1) - v 1)) / 4],
         ![v 0 + (x 0 + r 0 * (2 - v 0)) / d0 - 1,
            v 1 + (x 1 + (2 * max (min (v 1) 1) (-1) - v 1)) / 4 -
              max (min (v 1) 1) (-1)]) := by
    intro r d0 hd0 hd0_ne hr1 x v
    have hsys : osqpSysMat P A σ r = Matrix.diagonal ![d0, 4] := by
      ext i j; rw [osqpSysMat_def]; dsimp only [A, P, σ]
      rw [transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]
      fin_cases i <;> fin_cases j <;> simp [hd0, hr1] <;> ring
    have hinv : (osqpSysMat P A σ r)⁻¹ = Matrix.diagonal ![d0⁻¹, (4 : ℝ)⁻¹] := by
      rw [hsys, inv_diagonal_of_ne_zero (Fin.forall_fin_two.mpr ⟨hd0_ne, by norm_num⟩)]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hfst : (osqpStep P 0 A l u σ r (x, v)).1 =
        ![(x 0 + r 0 * (2 - v 0)) / d0, (x 1 + (2 * max (min (v 1) 1) (-1) - v 1)) / 4] := by
      rw [osqpStep_fst, hinv, funext_iff, Fin.forall_fin_two]
      simp only [A, transpose_one, one_mulVec, σ, one_smul, sub_zero, mulVec_diagonal,
        boxClip_apply, l, u, hr1, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, max_eq_right (min_le_right _ _)]
      exact ⟨by ring, by ring⟩
    refine Prod.ext hfst ?_
    rw [osqpStep_snd, hfst, funext_iff, Fin.forall_fin_two]
    simp only [A, one_mulVec, boxClip_apply, l, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.sub_apply, max_eq_right (min_le_right _ _)]
    exact ⟨trivial, trivial⟩
  have heval : ∀ (r : Fin 2 → ℝ) (d0 : ℝ), d0 = 5 + r 0 → d0 ≠ 0 → r 1 = 1 →
      ∀ (x v x' v' : Fin 2 → ℝ), (x 0 + r 0 * (2 - v 0)) / d0 = x' 0 ∧
        (x 1 + (2 * max (min (v 1) 1) (-1) - v 1)) / 4 = x' 1 ∧
        v 0 + x' 0 - 1 = v' 0 ∧ v 1 + x' 1 - max (min (v 1) 1) (-1) = v' 1 →
        osqpStep P 0 A l u σ r (x, v) = (x', v') := by
    intro r d0 hd0 hd0_ne hr1 x v x' v' ⟨hx0, hx1, hv0, hv1⟩
    rw [hstep_formula r d0 hd0 hd0_ne hr1 x v, Prod.mk.injEq, funext_iff, funext_iff,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1, hv0, hv1, and_self]
  have hs1 : osqpStep P 0 A l u σ r_scalar (x₀, x₀) = (![1 / 3, 1 / 4], ![-2 / 3, 1 / 4]) :=
    heval r_scalar 6 (by norm_num [r_scalar]) (by norm_num) rfl _ _ _ _ (by norm_num [x₀, r_scalar])
  have hs2 : (osqpStep P 0 A l u σ r_scalar)^[2] (x₀, x₀) =
      (![1 / 2, 1 / 8], ![-7 / 6, 1 / 8]) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1]
    exact heval r_scalar 6 (by norm_num [r_scalar]) (by norm_num) rfl _ _ _ _
      (by norm_num [r_scalar])
  have hs3 : (osqpStep P 0 A l u σ r_scalar)^[3] (x₀, x₀) =
      (![11 / 18, 1 / 16], ![-14 / 9, 1 / 16]) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hs2]
    exact heval r_scalar 6 (by norm_num [r_scalar]) (by norm_num) rfl _ _ _ _
      (by norm_num [r_scalar])
  have hd1 : osqpStep P 0 A l u σ r_diag (x₀, x₀) = (![4 / 3, 1 / 4], ![1 / 3, 1 / 4]) :=
    heval r_diag 15 (by norm_num [r_diag]) (by norm_num) rfl _ _ _ _ (by norm_num [x₀, r_diag])
  have hd2 : (osqpStep P 0 A l u σ r_diag)^[2] (x₀, x₀) = (![6 / 5, 1 / 8], ![8 / 15, 1 / 8]) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1]
    exact heval r_diag 15 (by norm_num [r_diag]) (by norm_num) rfl _ _ _ _ (by norm_num [r_diag])
  have hd3 : (osqpStep P 0 A l u σ r_diag)^[3] (x₀, x₀) =
      (![238 / 225, 1 / 16], ![133 / 225, 1 / 16]) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hd2]
    exact heval r_diag 15 (by norm_num [r_diag]) (by norm_num) rfl _ _ _ _ (by norm_num [r_diag])
  have hvp : ∀ (r : Fin 2 → ℝ) (k : ℕ),
      vpResidualSq (fun _ : Unit ↦ osqpStepVec P 0 A l u σ r) (k + 1) (z₀, ()) =
        (((osqpStep P 0 A l u σ r)^[k + 1] (x₀, x₀)).1 0 -
          ((osqpStep P 0 A l u σ r)^[k] (x₀, x₀)).1 0) ^ 2 +
        (((osqpStep P 0 A l u σ r)^[k + 1] (x₀, x₀)).1 1 -
          ((osqpStep P 0 A l u σ r)^[k] (x₀, x₀)).1 1) ^ 2 +
        (((osqpStep P 0 A l u σ r)^[k + 1] (x₀, x₀)).2 0 -
          ((osqpStep P 0 A l u σ r)^[k] (x₀, x₀)).2 0) ^ 2 +
        (((osqpStep P 0 A l u σ r)^[k + 1] (x₀, x₀)).2 1 -
          ((osqpStep P 0 A l u σ r)^[k] (x₀, x₀)).2 1) ^ 2 := fun r k ↦ by
    rw [vpResidualSq_mk, Nat.add_sub_cancel, hz₀_sum, iterate_osqpStepVec_sumElim,
      iterate_osqpStepVec_sumElim, norm_toLp_two_sq_eq_dotProduct]
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.sub_apply, Sum.elim_inl,
      Sum.elim_inr]; ring
  refine ⟨hP, rfl, by norm_num [l, u], hz₀_eq, hcurv, hkkt, hopt,
    by norm_num [σ, r_diag, r_scalar], ?_, ?_, ?_⟩
  · rw [hvp r_scalar 0, hvp r_diag 0, Function.iterate_one, Function.iterate_one,
      Function.iterate_zero, id_eq, hs1, hd1]; norm_num [x₀]
  · rw [hvp r_diag 1, hvp r_scalar 1, Function.iterate_one, Function.iterate_one,
      hd2, hd1, hs2, hs1]; norm_num
  · rw [hvp r_diag 2, hvp r_scalar 2, hd3, hd2, hs3, hs2]; norm_num

/-- Active `[Nontrivial]` `Fin 2` positive and negative witnesses for `IsBoxQPKKT`,
`IsMpcInputFeasible`, and `IsOsqpStepRel`. -/
theorem boxQPKKT_and_mpcFeasible_witnesses_fin2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let l : Fin 2 → ℝ := ![0, -1]; let u : Fin 2 → ℝ := ![2, 1]
    IsBoxQPKKT P ![-3, 0] A l u ![2, 0] ![1, 0] ∧ ¬ IsBoxQPKKT P ![-3, 0] A l u ![1, 0] ![2, 0] ∧
      ¬ IsBoxQPKKT P ![-3, 0] A l u ![3, 0] ![0, 0] ∧
      IsMpcInputFeasible (N := 2) (d_u := Fin 2) 2 (1 / 2) ![0, 0]
        (fun t ↦ if t.1 = 0 then ![1 / 2, 0] else ![1, 0]) ∧
      ¬ IsMpcInputFeasible (N := 2) (d_u := Fin 2) 2 (1 / 2) ![0, 0]
        (fun t ↦ if t.1 = 0 then ![3, 0] else ![1, 0]) ∧
      IsOsqpStepRel P 0 A l u 1 ![1, 1] (![0, 0], ![0, 0]) (![0, 0], ![0, 0]) ∧
      ¬ IsOsqpStepRel P 0 A l u 1 ![1, 1] (![0, 0], ![0, 0]) (![1, 0], ![0, 0]) := by
  intro P A l u; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBoxQPKKT_iff]
    refine ⟨Set.mem_boxSet_iff.mpr (Fin.forall_fin_two.mpr (by norm_num [A, l, u])),
      funext (Fin.forall_fin_two.mpr (by norm_num [P, A])), fun z hz ↦ ?_⟩
    have hz0 := (Set.mem_boxSet_iff.mp hz 0).2
    simp only [A, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, u] at hz0 ⊢; linarith
  · rw [isBoxQPKKT_iff]; rintro ⟨-, -, hnc⟩
    have hle := hnc ![2, 0] (Set.mem_boxSet_iff.mpr (Fin.forall_fin_two.mpr (by norm_num [l, u])))
    simp only [A, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle; norm_num at hle
  · rw [isBoxQPKKT_iff]; rintro ⟨hfeas, -, -⟩
    have h0 := (Set.mem_boxSet_iff.mp hfeas 0).2
    simp only [A, one_mulVec, Matrix.cons_val_zero, u] at h0; norm_num at h0
  · rw [isMpcInputFeasible_iff_mulVec_mem_boxSet, Set.mem_boxSet_iff]
    rintro (⟨t, j⟩ | ⟨t, j⟩) <;> fin_cases t <;> fin_cases j <;>
      simp [mpcConstraintA_mulVec_inl, mpcConstraintA_mulVec_inr] <;> norm_num
  · rw [isMpcInputFeasible_iff_mulVec_mem_boxSet, Set.mem_boxSet_iff]; intro hbad
    have h0 := (hbad (Sum.inl (0, 0))).2; simp [mpcConstraintA_mulVec_inl] at h0; norm_num at h0
  · rw [isOsqpStepRel_iff]
    refine ⟨0, by rw [funext_iff, Fin.forall_fin_two]; norm_num [boxClip_apply, l, u],
      by rw [funext_iff, Fin.forall_fin_two]; simp [P, A, mulVec, dotProduct, Fin.sum_univ_two],
      by rw [funext_iff, Fin.forall_fin_two]; norm_num [A]⟩
  · rw [isOsqpStepRel_iff]; rintro ⟨w, hw, hx, -⟩
    rw [show w = 0 by rw [hw, funext_iff, Fin.forall_fin_two]; norm_num [boxClip_apply, l, u]] at hx
    have h0 := congrFun hx 0
    simp only [osqpSysMat_def, P, A, transpose_one, Matrix.one_mul, Matrix.mul_one, add_mulVec,
      one_smul, one_mulVec, mulVec_diagonal, sub_zero, smul_zero, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, Matrix.cons_val_zero] at h0; norm_num at h0
end ScalarVsDiagonalWitness
end WarmStartAndComparison
end Papers.arxiv_2403_03331
