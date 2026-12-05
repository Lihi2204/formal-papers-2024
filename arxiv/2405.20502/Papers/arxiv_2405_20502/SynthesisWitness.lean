module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.ReachAvoidSynthesis

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$\overline{\Psi}$ Lyapunov Bound Scaling and Non-Degenerate 3D Synthesis Witness

This module formalizes:
1. **Spectral comparison and small-$\overline{\Psi}$ scaling**: quadratic-form comparison tools
   for `minEigenvalue` and `posDefInvSqrt` operator norms, monotonicity of $\beta, \alpha_0,
   \alpha_1, \alpha_2$ with respect to $\overline{\Psi} \in (0, 2)$, and an explicit
   $\mathcal{O}(\sqrt{\overline{\Psi}})$ bound on `uniformLyapunovBound` over
   $\overline{\Psi} \in (0, 1]$ demonstrating that $\mathcal{L}_p, \mathcal{L}_v, \mathcal{L}_f$
   can be made arbitrarily small.
2. **Concrete non-degenerate 3D non-vacuity witness**: an end-to-end instantiation of
   `reachAvoid_synthesis_from_rrt_bezier` with anisotropic inertia
   $J = \mathrm{diag}(1, 2, 3)$, $m = 1$, $g = 10$, positive gains $(k_p, k_v, k_R, k_\omega) =
   (1, 2, 1, 2)$, two 3D obstacles, `rrtRun` waypoint extraction, and degree-$6$ $C^4$ piecewise
   Bézier control points, together with a nontrivial perturbed initial state $(p, v, R, \omega)$
   with $R \neq I_3$ in the certified safe initial neighborhood.

## Main declarations

- **Spectral and small-$\overline{\Psi}$ scaling**: `minEigenvalue_posDefInvSqrt_conj_ge`,
  `l2_opNorm_blockRow_mul_posDefInvSqrt_le`, `lyapBeta_antitone_Ioo`, `lyapAlpha0_antitone_Ioo`,
  `lyapAlpha1_monotone_Ioo`, `lyapAlpha2_monotone_Ioo`, `uniformLyapunovBound_le_of_le_one`.
- **Non-degenerate 3D synthesis witness**: `witnessInertia`, `posDef_witnessInertia`,
  `minEigenvalue_witnessInertia`, `reachAvoid_synthesis_nonvacuous`.

## Source correspondence

- Section VI-C (lines 865–951) and Section VIII (lines 1226–1312): small-$\overline{\Psi}$
  uniform bound scaling and joint satisfiability of the RRT + piecewise Bézier reach-avoid
  synthesis hypotheses on a non-degenerate 3D quadrotor model.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set
open scoped Matrix Matrix.Norms.L2Operator Pointwise Topology

public section

/-! ### 1. Spectral Comparison and Small-`Ψbar` Scaling -/

section SpectralComparison

/-- If $M, W \in \mathcal{S}_{++}^n$ satisfy $c (z^\intercal M z) \le z^\intercal W z$ for all
$z \in \mathbb{R}^n$, then $c \le \underline{\lambda}(M^{-1/2} W M^{-1/2})$. -/
theorem minEigenvalue_posDefInvSqrt_conj_ge {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {M W : Matrix n n ℝ} (hM : M.PosDef) (hW : W.PosDef) {c : ℝ}
    (hc : ∀ z : n → ℝ, c * (z ⬝ᵥ (M *ᵥ z)) ≤ z ⬝ᵥ (W *ᵥ z)) :
    c ≤ minEigenvalue (posDefInvSqrt M * W * posDefInvSqrt M) := by
  set A : Matrix n n ℝ := posDefInvSqrt M * W * posDefInvSqrt M
  have hA : A.PosDef := posDefInvSqrt_conj_posDef hM hW
  have hH : A.IsHermitian := hA.isHermitian
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  set e : n → ℝ := Pi.single i0 (1 : ℝ)
  set y : n → ℝ := U *ᵥ e
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUty : Uᵀ *ᵥ y = e := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  have hy_norm : euclideanNorm y = 1 := by
    have he_sq : euclideanNorm e ^ 2 = 1 := by
      rw [euclideanNorm_sq, dotProduct, Finset.sum_eq_single i0
        (fun x _ hx ↦ by simp [e, hx])
        (fun h ↦ absurd (Finset.mem_univ i0) h)]
      simp [e]
    have hsq : euclideanNorm y ^ 2 = 1 := by
      have horth := euclideanNorm_mulVec_of_mem_orthogonalGroup
        (Unitary.star_mem hH.eigenvectorUnitary.2) y
      rw [← horth]
      change euclideanNorm (Uᵀ *ᵥ y) ^ 2 = 1
      rw [hUty, he_sq]
    nlinarith [euclideanNorm_nonneg y]
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hH.spectral_theorem
  have hyAy : y ⬝ᵥ (A *ᵥ y) = hH.eigenvalues i0 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    change (Uᵀ *ᵥ y) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ y)) = hH.eigenvalues i0
    rw [hUty, dotProduct, Finset.sum_eq_single i0
      (fun x _ hx ↦ by simp [Matrix.mulVec_diagonal, e, hx])
      (fun h ↦ absurd (Finset.mem_univ i0) h)]
    simp [Matrix.mulVec_diagonal, e]
  set z : n → ℝ := posDefInvSqrt M *ᵥ y
  have hzMz : z ⬝ᵥ (M *ᵥ z) = 1 := by
    rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM z]
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mulVec, hy_norm, one_pow]
  have hzWz : z ⬝ᵥ (W *ᵥ z) = hH.eigenvalues i0 := by
    have hsym : (posDefInvSqrt M)ᵀ = posDefInvSqrt M := (posDefInvSqrt_isSymm hM).eq
    calc z ⬝ᵥ (W *ᵥ z)
        = (posDefInvSqrt M *ᵥ y) ⬝ᵥ (W *ᵥ (posDefInvSqrt M *ᵥ y)) := rfl
      _ = ((posDefInvSqrt M)ᵀ *ᵥ y) ⬝ᵥ (W *ᵥ (posDefInvSqrt M *ᵥ y)) := by rw [hsym]
      _ = (y ᵥ* posDefInvSqrt M) ⬝ᵥ (W *ᵥ (posDefInvSqrt M *ᵥ y)) := by
          rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (posDefInvSqrt M *ᵥ (W *ᵥ (posDefInvSqrt M *ᵥ y))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = y ⬝ᵥ (A *ᵥ y) := by
          dsimp only [A]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = hH.eigenvalues i0 := hyAy
  have hmineq : c * (z ⬝ᵥ (M *ᵥ z)) ≤ z ⬝ᵥ (W *ᵥ z) := hc z
  rw [hzMz, mul_one, hzWz] at hmineq
  rw [minEigenvalue_def]
  simp only [hH, ↓reduceDIte, hi0]
  exact hmineq

/-- If $M \in \mathcal{S}_{++}^6$ and $C \ge 0$ satisfy $\|A u + B w\|^2 \le C^2
\begin{pmatrix}u \\ w\end{pmatrix}^\intercal M \begin{pmatrix}u \\ w\end{pmatrix}$ for all
$u, w \in \mathbb{R}^3$, then $\|[A, B] M^{-1/2}\| \le C$. -/
theorem l2_opNorm_blockRow_mul_posDefInvSqrt_le {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ u w : Fin 3 → ℝ,
      euclideanNorm (A *ᵥ u + B *ᵥ w) ^ 2 ≤ C ^ 2 * (stackVec6 u w ⬝ᵥ (M *ᵥ stackVec6 u w))) :
    ‖blockRow3x6 A B * posDefInvSqrt M‖ ≤ C := by
  refine l2_opNorm_le_of_forall_euclideanNorm_le hC fun y ↦ ?_
  set z : Fin 6 → ℝ := posDefInvSqrt M *ᵥ y
  set u : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i))
  set w : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))
  have hz_eq : z = stackVec6 u w := any_vec6_eq_stackVec6 z
  have hmul : (blockRow3x6 A B * posDefInvSqrt M) *ᵥ y = A *ᵥ u + B *ᵥ w := by
    rw [← Matrix.mulVec_mulVec]
    change blockRow3x6 A B *ᵥ z = A *ᵥ u + B *ᵥ w
    rw [hz_eq, blockRow3x6_mulVec_stackVec6]
  have hzMz : z ⬝ᵥ (M *ᵥ z) = euclideanNorm y ^ 2 := by
    rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM z]
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mulVec]
  have hsq : euclideanNorm ((blockRow3x6 A B * posDefInvSqrt M) *ᵥ y) ^ 2 ≤
      (C * euclideanNorm y) ^ 2 := by
    rw [hmul, mul_pow, ← hzMz, hz_eq]
    exact hquad u w
  have hrhs_nn : 0 ≤ C * euclideanNorm y := mul_nonneg hC (euclideanNorm_nonneg y)
  rwa [← Real.sqrt_sq (euclideanNorm_nonneg _), ← Real.sqrt_sq hrhs_nn,
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- Antitonicity of $\beta(\overline{\Psi})$ on $(0, 2)$: smaller $\overline{\Psi}$ yields a
larger rotational exponential decay rate $\beta$. -/
theorem lyapBeta_antitone_Ioo {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {kR kω c2 Ψ1 Ψ2 : ℝ} (hkR : 0 < kR) (hkω : 0 < kω) (hc2 : validLyapC2 J kR kω c2)
    (hΨ1 : Ψ1 ∈ Set.Ioo 0 2) (hΨ2 : Ψ2 ∈ Set.Ioo 0 2) (hle : Ψ1 ≤ Ψ2) :
    lyapBeta J kR kω c2 Ψ2 ≤ lyapBeta J kR kω c2 Ψ1 := by
  set β2 := lyapBeta J kR kω c2 Ψ2
  have hM22_1 := posDef_lyapMatM22 hJ hkR hΨ1 hc2
  have hM22_2 := posDef_lyapMatM22 hJ hkR hΨ2 hc2
  have hW2 := posDef_lyapMatW2 hJ hkR hkω hc2
  have hle_mat : ∀ z : Fin 6 → ℝ,
      z ⬝ᵥ (lyapMatM22 J kR c2 Ψ1 *ᵥ z) ≤ z ⬝ᵥ (lyapMatM22 J kR c2 Ψ2 *ᵥ z) := fun z ↦ by
    set u : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i))
    set w : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))
    have hz : z = stackVec6 u w := any_vec6_eq_stackVec6 z
    rw [hz, lyapMatM22_def, lyapMatM22_def, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, dotProduct_blockMat6_stackVec6,
      dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hinv : 2 * kR / (2 - Ψ1) ≤ 2 * kR / (2 - Ψ2) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hΨ2.2) (by linarith)
    have hcoeff : (2 * kR / (2 - Ψ1)) * (u ⬝ᵥ u) ≤ (2 * kR / (2 - Ψ2)) * (u ⬝ᵥ u) := by
      rw [← euclideanNorm_sq]
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    linarith
  have hW2_ge : ∀ z : Fin 6 → ℝ,
      (2 * β2) * (z ⬝ᵥ (lyapMatM22 J kR c2 Ψ1 *ᵥ z)) ≤ z ⬝ᵥ (lyapMatW2 J kR kω c2 *ᵥ z) :=
    fun z ↦ by
      have h2β : 2 * β2 = minEigenvalue (posDefInvSqrt (lyapMatM22 J kR c2 Ψ2) *
          lyapMatW2 J kR kω c2 * posDefInvSqrt (lyapMatM22 J kR c2 Ψ2)) := by
        dsimp only [β2]; rw [lyapBeta_def]; ring
      have hmin := minEigenvalue_conj_mul_posDefSqrt_sq_le hM22_2 hW2 z
      rw [← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM22_2,
        ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hW2, ← h2β] at hmin
      have hβ2_nn : 0 ≤ 2 * β2 := by
        have := lyapBeta_pos hJ hkR hkω hΨ2 hc2; linarith
      exact (mul_le_mul_of_nonneg_left (hle_mat z) hβ2_nn).trans hmin
  have hmin1 := minEigenvalue_posDefInvSqrt_conj_ge hM22_1 hW2 hW2_ge
  rw [lyapBeta_def]
  linarith

/-- Antitonicity of $\alpha_0(\overline{\Psi})$ on $(0, 2)$. -/
theorem lyapAlpha0_antitone_Ioo {m kp kv : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kR kω c1 c2 Ψ1 Ψ2 : ℝ} (hJ : J.PosDef) (hkR : 0 < kR) (hkω : 0 < kω)
    (hc2 : validLyapC2 J kR kω c2) (hΨ1 : Ψ1 ∈ Set.Ioo 0 2) (hΨ2 : Ψ2 ∈ Set.Ioo 0 2)
    (hle : Ψ1 ≤ Ψ2) :
    lyapAlpha0 m kp kv c1 J kR kω c2 Ψ2 ≤ lyapAlpha0 m kp kv c1 J kR kω c2 Ψ1 := by
  rw [lyapAlpha0_def, lyapAlpha0_def]
  exact min_le_min le_rfl (by linarith [lyapBeta_antitone_Ioo hJ hkR hkω hc2 hΨ1 hΨ2 hle])

/-- Monotonicity of $\alpha_1(\overline{\Psi})$ on $(-\infty, 2)$. -/
theorem lyapAlpha1_monotone_Ioo (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {kR c2 Ψ1 Ψ2 : ℝ} (hΨ2 : Ψ2 < 2) (hle : Ψ1 ≤ Ψ2) :
    lyapAlpha1 m kp kv c1 J kR c2 Ψ1 ≤ lyapAlpha1 m kp kv c1 J kR c2 Ψ2 := by
  rw [lyapAlpha1_def, lyapAlpha1_def]
  have hsq : Real.sqrt (2 / (2 - Ψ1)) ≤ Real.sqrt (2 / (2 - Ψ2)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hΨ2) (by linarith))
  gcongr

/-- Monotonicity of $\alpha_2(\overline{\Psi})$ on $(-\infty, 2)$. -/
theorem lyapAlpha2_monotone_Ioo {m : ℝ} (hm : 0 ≤ m) (kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {kR c2 Ψ1 Ψ2 : ℝ} (aMax : Fin 3 → ℝ) (hΨ2 : Ψ2 < 2) (hle : Ψ1 ≤ Ψ2) :
    lyapAlpha2 m kp c1 J kR c2 Ψ1 aMax ≤ lyapAlpha2 m kp c1 J kR c2 Ψ2 aMax := by
  rw [lyapAlpha2_def, lyapAlpha2_def]
  have ha : 0 ≤ euclideanNorm aMax := euclideanNorm_nonneg aMax
  have hsq : Real.sqrt (2 / (2 - Ψ1)) ≤ Real.sqrt (2 / (2 - Ψ2)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hΨ2) (by linarith))
  gcongr

/-- Explicit $\mathcal{O}(\sqrt{\overline{\Psi}})$ bound on `uniformLyapunovBound` for all
$\overline{\Psi} \in (0, 1]$ with $\overline{\mathcal{V}}_1 = \overline{\Psi}$ and
$\overline{\mathcal{V}}_2 = \text{initV2Bound}\, J\, k_R\, c_2\, \alpha_\psi\, \overline{\Psi}$.
In particular, $\mathcal{L}_p, \mathcal{L}_v, \mathcal{L}_f \to 0$ as $\overline{\Psi} \to 0^+$. -/
theorem uniformLyapunovBound_le_of_le_one {m kp kv kR kω c1 c2 αψ Ψbar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hΨbar : Ψbar ∈ Set.Ioc 0 1) :
    let β1 := lyapBeta J kR kω c2 1
    let α0_1 := lyapAlpha0 m kp kv c1 J kR kω c2 1
    let α1_1 := lyapAlpha1 m kp kv c1 J kR c2 1
    let α2_1 := lyapAlpha2 m kp c1 J kR c2 1 aMax
    let r2 := kR + 2 * c2 * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ))
    let V2bar := initV2Bound J kR c2 αψ Ψbar
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
        (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
        (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
        (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) Ψbar V2bar ≤
      Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) *
        (Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar := by
  intro β1 α0_1 α1_1 α2_1 r2 V2bar
  have hΨ_Ioo : Ψbar ∈ Set.Ioo 0 2 := ⟨hΨbar.1, by linarith [hΨbar.2]⟩
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  set β := lyapBeta J kR kω c2 Ψbar
  set α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
  set α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
  set α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
  have hβ_pos : 0 < β := lyapBeta_pos hJ hkR hkω hΨ_Ioo hc2
  have hβ1_pos : 0 < β1 := lyapBeta_pos hJ hkR hkω h1_Ioo hc2
  have hα₀_pos : 0 < α₀ := lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨ_Ioo hc1 hc2
  have hα01_pos : 0 < α0_1 := lyapAlpha0_pos hm hkp hkv hkR hkω hJ h1_Ioo hc1 hc2
  have hα₀β : α₀ / 2 ≤ β := lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar
  have hα₁_nn : 0 ≤ α₁ := lyapAlpha1_nonneg m kp kv c1 J kR c2 Ψbar
  have hα₂_nn : 0 ≤ α₂ := lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax
  have hα11_nn : 0 ≤ α1_1 := lyapAlpha1_nonneg m kp kv c1 J kR c2 1
  have hα21_nn : 0 ≤ α2_1 := lyapAlpha2_nonneg hm.le kp c1 J kR c2 1 aMax
  have hβ_ge : β1 ≤ β := lyapBeta_antitone_Ioo hJ hkR hkω hc2 hΨ_Ioo h1_Ioo hΨbar.2
  have hα₀_ge : α0_1 ≤ α₀ := lyapAlpha0_antitone_Ioo hJ hkR hkω hc2 hΨ_Ioo h1_Ioo hΨbar.2
  have hα₁_le : α₁ ≤ α1_1 := lyapAlpha1_monotone_Ioo m kp kv c1 J (by norm_num) hΨbar.2
  have hα₂_le : α₂ ≤ α2_1 := lyapAlpha2_monotone_Ioo hm.le kp c1 J aMax (by norm_num) hΨbar.2
  have hc2_nn : 0 ≤ c2 := (validLyapC2_iff.mp hc2).1.le
  have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hV2_eq : V2bar = r2 * Ψbar := initV2Bound_def J kR c2 αψ Ψbar
  have hsqrt_V2 : Real.sqrt V2bar = Real.sqrt r2 * Real.sqrt Ψbar := by
    rw [hV2_eq, Real.sqrt_mul hr2_nn]
  have hsqrt_sum : Real.sqrt (Ψbar + V2bar) = Real.sqrt (1 + r2) * Real.sqrt Ψbar := by
    rw [hV2_eq, show Ψbar + r2 * Ψbar = (1 + r2) * Ψbar by ring, Real.sqrt_mul (by positivity)]
  have hexp_le : Real.exp (α₁ * Real.sqrt V2bar / (2 * β)) ≤
      Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) := by
    apply Real.exp_le_exp.mpr
    have hnum : α₁ * Real.sqrt V2bar ≤ α1_1 * Real.sqrt r2 * Real.sqrt Ψbar := by
      rw [hsqrt_V2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα₁_le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    exact div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
  have hcoeff_le : Real.sqrt (Ψbar + V2bar) + α₂ * Real.sqrt V2bar / (2 * (α₀ / 4)) ≤
      (Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar := by
    rw [hsqrt_sum, hsqrt_V2]
    have h2 : α₂ * (Real.sqrt r2 * Real.sqrt Ψbar) / (2 * (α₀ / 4)) ≤
        (2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar := by
      have hdiv : α₂ * Real.sqrt r2 / (2 * (α₀ / 4)) ≤ 2 * α2_1 * Real.sqrt r2 / α0_1 := by
        rw [show (2 : ℝ) * (α₀ / 4) = α₀ / 2 by ring, div_div_eq_mul_div]
        exact div_le_div₀ (by positivity) (by nlinarith [Real.sqrt_nonneg r2]) hα01_pos
          hα₀_ge
      calc α₂ * (Real.sqrt r2 * Real.sqrt Ψbar) / (2 * (α₀ / 4))
          = (α₂ * Real.sqrt r2 / (2 * (α₀ / 4))) * Real.sqrt Ψbar := by ring
        _ ≤ (2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar :=
            mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    linarith
  have hL_le : ∀ t ∈ Set.Ici (0 : ℝ), lyapBoundL β α₀ α₁ α₂ Ψbar V2bar t ≤
      Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) *
        (Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar := by
    intro t ht
    set ν := α₀ / 4
    have hν : 0 < ν := by positivity
    have hdec := lyapBoundL_le_exp_decay (α₁ := α₁) (x := Ψbar) (y := V2bar) hα₀β hα₂_nn hν ht
    have hexp_t : Real.exp (-(α₀ / 2 - ν) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ α₀ / 2 - ν := by dsimp only [ν]; linarith
      nlinarith [ht.out]
    have hprod1 : Real.exp (α₁ * Real.sqrt V2bar / (2 * β)) *
        (Real.sqrt (Ψbar + V2bar) + α₂ * Real.sqrt V2bar / (2 * ν)) ≤
        Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) *
          ((Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar) :=
      mul_le_mul hexp_le hcoeff_le (by positivity) (Real.exp_pos _).le
    calc lyapBoundL β α₀ α₁ α₂ Ψbar V2bar t
        ≤ Real.exp (α₁ * Real.sqrt V2bar / (2 * β)) *
            (Real.sqrt (Ψbar + V2bar) + α₂ * Real.sqrt V2bar / (2 * ν)) *
            Real.exp (-(α₀ / 2 - ν) * t) := hdec
      _ ≤ Real.exp (α₁ * Real.sqrt V2bar / (2 * β)) *
            (Real.sqrt (Ψbar + V2bar) + α₂ * Real.sqrt V2bar / (2 * ν)) * 1 :=
          mul_le_mul_of_nonneg_left hexp_t (by positivity)
      _ = Real.exp (α₁ * Real.sqrt V2bar / (2 * β)) *
            (Real.sqrt (Ψbar + V2bar) + α₂ * Real.sqrt V2bar / (2 * ν)) := mul_one _
      _ ≤ Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) *
            ((Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar) := hprod1
      _ = Real.exp (α1_1 * Real.sqrt r2 * Real.sqrt Ψbar / (2 * β1)) *
            (Real.sqrt (1 + r2) + 2 * α2_1 * Real.sqrt r2 / α0_1) * Real.sqrt Ψbar := by ring
  rw [uniformLyapunovBound_def]
  exact hL_le (maximizerTime β α₀ α₂ Ψbar V2bar) (maximizerTime_nonneg β α₀ α₂ Ψbar V2bar)

end SpectralComparison

/-! ### 2. Non-Degenerate 3D Quadrotor Reach-Avoid Non-Vacuity Witness -/

section ConcreteWitness

/-- Non-scalar anisotropic 3D inertia tensor $J_0 = \mathrm{diag}(1, 2, 3)$. -/
def witnessInertia : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]

theorem witnessInertia_def : witnessInertia = Matrix.diagonal ![1, 2, 3] := by rfl

theorem posDef_witnessInertia : witnessInertia.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by simp [witnessInertia_def]), fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ (witnessInertia *ᵥ x) = x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 := by
    simp [witnessInertia_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    ring
  rw [hval]
  by_contra! hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

theorem minEigenvalue_witnessInertia : minEigenvalue witnessInertia = 1 := by
  have hJ := posDef_witnessInertia
  have hSymm : witnessInertia.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.isHermitian
  have hle : minEigenvalue witnessInertia ≤ 1 := by
    have hray := minEigenvalue_mul_sq_le_dotProduct hSymm e1Vec
    have he : e1Vec ⬝ᵥ (witnessInertia *ᵥ e1Vec) = 1 := by
      simp [witnessInertia_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, e1Vec_def]
    simpa [euclideanNorm_e1Vec, he] using hray
  have hge : 1 ≤ minEigenvalue witnessInertia := by
    have hH : witnessInertia.IsHermitian := hJ.isHermitian
    rw [minEigenvalue_def]
    simp only [hH, ↓reduceDIte, Finset.le_inf'_iff]
    intro i _
    set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    set e : Fin 3 → ℝ := Pi.single i (1 : ℝ)
    set y : Fin 3 → ℝ := U *ᵥ e
    have hUtU : Uᵀ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hUty : Uᵀ *ᵥ y = e := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hy_sq : euclideanNorm y ^ 2 = 1 := by
      have horth := euclideanNorm_mulVec_of_mem_orthogonalGroup
        (Unitary.star_mem hH.eigenvectorUnitary.2) y
      rw [← horth]
      change euclideanNorm (Uᵀ *ᵥ y) ^ 2 = 1
      rw [hUty, euclideanNorm_sq, dotProduct, Finset.sum_eq_single i
        (fun x _ hx ↦ by simp [e, hx])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [e]
    have hspec : witnessInertia = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hH.spectral_theorem
    have hyJy : y ⬝ᵥ (witnessInertia *ᵥ y) = hH.eigenvalues i := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change (Uᵀ *ᵥ y) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ y)) = hH.eigenvalues i
      rw [hUty, dotProduct, Finset.sum_eq_single i
        (fun x _ hx ↦ by simp [Matrix.mulVec_diagonal, e, hx])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [Matrix.mulVec_diagonal, e]
    have hquad : euclideanNorm y ^ 2 ≤ y ⬝ᵥ (witnessInertia *ᵥ y) := by
      rw [euclideanNorm_sq, dotProduct, Fin.sum_univ_three]
      have h2 : y ⬝ᵥ (witnessInertia *ᵥ y) = y 0 ^ 2 + 2 * y 1 ^ 2 + 3 * y 2 ^ 2 := by
        simp [witnessInertia_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
      rw [h2]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    linarith
  exact le_antisymm hle hge

private lemma witness_opNorm_bounds :
    ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 2 ∧
    ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 2 ∧
    ‖blockRow3x6 ((1 / 2 : ℝ) • 1) 1 * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 2 ∧
    ‖blockRow3x6 ((1 : ℝ) • 1) ((2 : ℝ) • 1) * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 4 ∧
    ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 witnessInertia 1 (1 / 2))‖ ≤ 2 := by
  have hc1 : validLyapC1 1 1 2 (1 / 2) := by
    rw [validLyapC1_iff]; norm_num
  have hM1 := posDef_lyapMatM1 zero_lt_one hc1
  have hc2 : validLyapC2 witnessInertia 1 2 (1 / 2) := by
    rw [validLyapC2_iff, minEigenvalue_witnessInertia]; norm_num
  have hM21 := posDef_lyapMatM21 posDef_witnessInertia zero_lt_one hc2
  have hM1_expand : ∀ u w : Fin 3 → ℝ,
      stackVec6 u w ⬝ᵥ (lyapMatM1 1 1 (1 / 2) *ᵥ stackVec6 u w) =
        (1 / 2 : ℝ) * (u ⬝ᵥ u) + (1 / 2 : ℝ) * (u ⬝ᵥ w) + (1 / 2 : ℝ) * (w ⬝ᵥ w) := fun u w ↦ by
    rw [← transErrorVec_def, ← lyapV1_def, lyapV1_eq]; ring
  have hM21_expand : ∀ u w : Fin 3 → ℝ,
      stackVec6 u w ⬝ᵥ (lyapMatM21 witnessInertia 1 (1 / 2) *ᵥ stackVec6 u w) =
        (1 / 2 : ℝ) * (u ⬝ᵥ u) + (1 / 2 : ℝ) * (u ⬝ᵥ w) +
          (1 / 2 : ℝ) * (w ⬝ᵥ (witnessInertia *ᵥ w)) := fun u w ↦ by
    rw [lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul, dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, one_mul,
      dotProduct_comm w u]
    ring
  have hJ_ge : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ w ⬝ᵥ (witnessInertia *ᵥ w) := fun w ↦ by
    simp [witnessInertia_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine l2_opNorm_blockRow_mul_posDefInvSqrt_le hM1 1 0 (by norm_num) fun u w ↦ ?_
    rw [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, euclideanNorm_sq, hM1_expand]
    have hsq : 0 ≤ (u + w) ⬝ᵥ (u + w) := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnn : 0 ≤ w ⬝ᵥ w := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w u] at hsq
    linarith
  · refine l2_opNorm_blockRow_mul_posDefInvSqrt_le hM1 0 1 (by norm_num) fun u w ↦ ?_
    rw [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, euclideanNorm_sq, hM1_expand]
    have hsq : 0 ≤ (u + w) ⬝ᵥ (u + w) := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnn : 0 ≤ u ⬝ᵥ u := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w u] at hsq
    linarith
  · refine l2_opNorm_blockRow_mul_posDefInvSqrt_le hM1 ((1 / 2 : ℝ) • 1) 1 (by norm_num)
      fun u w ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, euclideanNorm_sq, hM1_expand]
    have hsq : 0 ≤ (u + w) ⬝ᵥ (u + w) := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnu : 0 ≤ u ⬝ᵥ u := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnw : 0 ≤ w ⬝ᵥ w := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w u] at hsq
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm w u]
    linarith
  · refine l2_opNorm_blockRow_mul_posDefInvSqrt_le hM1 ((1 : ℝ) • 1) ((2 : ℝ) • 1) (by norm_num)
      fun u w ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      euclideanNorm_sq, hM1_expand]
    have hsq : 0 ≤ (u + w) ⬝ᵥ (u + w) := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnu : 0 ≤ u ⬝ᵥ u := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnw : 0 ≤ w ⬝ᵥ w := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w u] at hsq
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w u]
    linarith
  · refine l2_opNorm_blockRow_mul_posDefInvSqrt_le hM21 1 0 (by norm_num) fun u w ↦ ?_
    rw [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, euclideanNorm_sq, hM21_expand]
    have hsq : 0 ≤ (u + w) ⬝ᵥ (u + w) := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    have hnn : 0 ≤ w ⬝ᵥ w := by rw [← euclideanNorm_sq]; exact sq_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm w u] at hsq
    linarith [hJ_ge w]

private lemma witness_rates_at_one :
    (1 / 20 : ℝ) ≤ lyapBeta witnessInertia 1 2 (1 / 2) 1 ∧
    (1 / 10 : ℝ) ≤ lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) 1 := by
  have hc1 : validLyapC1 1 1 2 (1 / 2) := by rw [validLyapC1_iff]; norm_num
  have hM1 := posDef_lyapMatM1 zero_lt_one hc1
  have hW1 := posDef_lyapMatW1 zero_lt_one zero_lt_one (by norm_num) hc1
  have hc2 : validLyapC2 witnessInertia 1 2 (1 / 2) := by
    rw [validLyapC2_iff, minEigenvalue_witnessInertia]; norm_num
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have hM22 := posDef_lyapMatM22 posDef_witnessInertia zero_lt_one h1_Ioo hc2
  have hW2 := posDef_lyapMatW2 posDef_witnessInertia zero_lt_one (by norm_num) hc2
  have hβ : (1 / 20 : ℝ) ≤ lyapBeta witnessInertia 1 2 (1 / 2) 1 := by
    have hc : ∀ z : Fin 6 → ℝ,
        (1 / 10 : ℝ) * (z ⬝ᵥ (lyapMatM22 witnessInertia 1 (1 / 2) 1 *ᵥ z)) ≤
          z ⬝ᵥ (lyapMatW2 witnessInertia 1 2 (1 / 2) *ᵥ z) := fun z ↦ by
      set u : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i))
      set w : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))
      have hz : z = stackVec6 u w := any_vec6_eq_stackVec6 z
      rw [hz, lyapMatM22_def, lyapMatW2_def, Matrix.smul_mulVec, dotProduct_smul,
        dotProduct_blockMat6_stackVec6, dotProduct_blockMat6_stackVec6]
      have hJinv : witnessInertia⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), (1 / 3 : ℝ)] :=
        Matrix.inv_eq_right_inv (by
          rw [witnessInertia_def, Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> simp)
      rw [hJinv]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec_diagonal, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        witnessInertia_def]
      norm_num
      nlinarith [sq_nonneg (u 0 + (19 / 16 : ℝ) * w 0), sq_nonneg (w 0),
        sq_nonneg (u 1 + (3 / 2 : ℝ) * w 1), sq_nonneg (w 1),
        sq_nonneg (u 2 + (17 / 8 : ℝ) * w 2), sq_nonneg (w 2)]
    have hmin := minEigenvalue_posDefInvSqrt_conj_ge hM22 hW2 hc
    rw [lyapBeta_def]
    linarith
  have hW1_min : (1 / 2 : ℝ) ≤ minEigenvalue
      (posDefInvSqrt (lyapMatM1 1 1 (1 / 2)) * lyapMatW1 1 1 2 (1 / 2) *
        posDefInvSqrt (lyapMatM1 1 1 (1 / 2))) := by
    refine minEigenvalue_posDefInvSqrt_conj_ge hM1 hW1 fun z ↦ ?_
    set u : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inl i))
    set w : Fin 3 → ℝ := fun i ↦ z (@finSumFinEquiv 3 3 (Sum.inr i))
    have hz : z = stackVec6 u w := any_vec6_eq_stackVec6 z
    rw [hz, lyapMatM1_def, lyapMatW1_def, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_blockMat6_stackVec6, dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0 + (3 / 2 : ℝ) * w 0), sq_nonneg (w 0),
      sq_nonneg (u 1 + (3 / 2 : ℝ) * w 1), sq_nonneg (w 1),
      sq_nonneg (u 2 + (3 / 2 : ℝ) * w 2), sq_nonneg (w 2)]
  refine ⟨hβ, ?_⟩
  rw [lyapAlpha0_def]
  exact le_min (by linarith) (by linarith)

private lemma witness_error_bounds :
    let Ψbar : ℝ := 1 / (10 : ℝ) ^ 10
    let V1bar : ℝ := 1 / (10 : ℝ) ^ 10
    let V2bar := initV2Bound witnessInertia 1 (1 / 2) (1 / 2) Ψbar
    let aMax : Fin 3 → ℝ := ![1, 1, 11]
    posErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar V2bar ≤ 1 / 4 ∧
    velErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar V2bar ≤ 1 / 4 ∧
    forceErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar V2bar ≤ 1 / 2 := by
  intro Ψbar V1bar V2bar aMax
  have hc1 : validLyapC1 1 1 2 (1 / 2) := by rw [validLyapC1_iff]; norm_num
  have hc2 : validLyapC2 witnessInertia 1 2 (1 / 2) := by
    rw [validLyapC2_iff, minEigenvalue_witnessInertia]; norm_num
  have hΨbar : Ψbar ∈ Set.Ioc 0 1 := by dsimp only [Ψbar]; norm_num
  have hub := uniformLyapunovBound_le_of_le_one (αψ := 1 / 2) (aMax := aMax) zero_lt_one
    zero_lt_one (by norm_num) zero_lt_one (by norm_num) posDef_witnessInertia hc1 hc2 hΨbar
  dsimp only at hub
  obtain ⟨hnp, hnv, hn1, hnf, _⟩ := witness_opNorm_bounds
  obtain ⟨hβ1, hα0_1⟩ := witness_rates_at_one
  have haMax_norm : euclideanNorm aMax ≤ 12 := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg _), euclideanNorm_sq]
    have hval : aMax ⬝ᵥ aMax = 123 := by
      simp [aMax, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hval]
    calc Real.sqrt 123 ≤ Real.sqrt (12 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 12 := Real.sqrt_sq (by norm_num)
  have hr2 : 1 + 2 * (1 / 2 : ℝ) *
      Real.sqrt (1 / minEigenvalue witnessInertia * (1 / 2) * (1 - 1 / 2)) = 3 / 2 := by
    rw [minEigenvalue_witnessInertia,
      show (1 / (1 : ℝ)) * (1 / 2) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt_Ψ : Real.sqrt Ψbar = 1 / (10 : ℝ) ^ 5 := by
    rw [show Ψbar = (1 / (10 : ℝ) ^ 5) ^ 2 by dsimp only [Ψbar]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hα1_le : lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 ≤ 32 := by
    rw [lyapAlpha1_def]
    have hsq2 : Real.sqrt (2 / (2 - 1)) ≤ 2 := by norm_num
    calc ‖blockRow3x6 ((1 / 2 / 1 : ℝ) • 1) 1 * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ *
          ‖blockRow3x6 ((1 : ℝ) • 1) ((2 : ℝ) • 1) * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ *
          ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 witnessInertia 1 (1 / 2))‖ *
          Real.sqrt (2 / (2 - 1))
        ≤ 2 * 4 * 2 * 2 := by
          have h1 : ‖blockRow3x6 ((1 / 2 / 1 : ℝ) • 1) 1 *
              posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 2 := by
            simpa only [div_one] using hn1
          gcongr
      _ = 32 := by norm_num
  have hα2_le : lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax ≤ 96 := by
    rw [lyapAlpha2_def]
    have hsq2 : Real.sqrt (2 / (2 - 1)) ≤ 2 := by norm_num
    have ha_nn : 0 ≤ euclideanNorm aMax := euclideanNorm_nonneg _
    have h1 : ‖blockRow3x6 ((1 / 2 / 1 : ℝ) • 1) 1 *
        posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ ≤ 2 := by
      simpa only [div_one] using hn1
    calc 1 * euclideanNorm aMax *
          ‖blockRow3x6 ((1 / 2 / 1 : ℝ) • 1) 1 * posDefInvSqrt (lyapMatM1 1 1 (1 / 2))‖ *
          ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 witnessInertia 1 (1 / 2))‖ *
          Real.sqrt (2 / (2 - 1))
        ≤ 1 * 12 * 2 * 2 * 2 := by gcongr
      _ = 96 := by norm_num
  have hsqrt_32 : Real.sqrt (3 / 2) ≤ 2 := by
    calc Real.sqrt (3 / 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hexp_le : Real.exp (lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 *
      Real.sqrt (3 / 2) * Real.sqrt Ψbar / (2 * lyapBeta witnessInertia 1 2 (1 / 2) 1)) ≤ 2 := by
    have hα1_nn : 0 ≤ lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 :=
      lyapAlpha1_nonneg _ _ _ _ _ _ _ _
    have hnum_le : lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 *
        Real.sqrt (3 / 2) * Real.sqrt Ψbar ≤ 32 * 2 * (1 / (10 : ℝ) ^ 5) := by
      rw [hsqrt_Ψ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hα1_le hsqrt_32 (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
    have harg_le : lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 *
        Real.sqrt (3 / 2) * Real.sqrt Ψbar / (2 * lyapBeta witnessInertia 1 2 (1 / 2) 1) ≤
        1 / 2 := by
      calc _ ≤ 32 * 2 * (1 / (10 : ℝ) ^ 5) / (2 * (1 / 20)) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) zero_lt_two).mpr
        (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])
    exact (Real.exp_le_exp.mpr harg_le).trans hexp_half
  have hfac_le : Real.sqrt (1 + 3 / 2) +
      2 * lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax * Real.sqrt (3 / 2) /
        lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) 1 ≤ 4000 := by
    have hsqrt_52 : Real.sqrt (1 + 3 / 2) ≤ 2 := by
      calc Real.sqrt (1 + 3 / 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hα2_nn : 0 ≤ lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax :=
      lyapAlpha2_nonneg zero_le_one _ _ _ _ _ _ _
    have hfrac_le :
        2 * lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax * Real.sqrt (3 / 2) /
          lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) 1 ≤ 3840 := by
      calc _ ≤ 2 * 96 * 2 / (1 / 10) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (by linarith) hsqrt_32 (Real.sqrt_nonneg _) (by norm_num))
              (by norm_num) hα0_1
        _ = 3840 := by norm_num
    linarith
  have hub_le : uniformLyapunovBound (lyapBeta witnessInertia 1 2 (1 / 2) Ψbar)
      (lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar)
      (lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) Ψbar)
      (lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) Ψbar aMax) Ψbar V2bar ≤ 8 / 100 := by
    have hfac_nn : 0 ≤ Real.sqrt (1 + 3 / 2) +
        2 * lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax * Real.sqrt (3 / 2) /
          lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) 1 := by
      have hα2_nn : 0 ≤ lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax :=
        lyapAlpha2_nonneg zero_le_one _ _ _ _ _ _ _
      positivity
    rw [hr2] at hub
    calc _ ≤ Real.exp (lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) 1 *
            Real.sqrt (3 / 2) * Real.sqrt Ψbar / (2 * lyapBeta witnessInertia 1 2 (1 / 2) 1)) *
          (Real.sqrt (1 + 3 / 2) +
            2 * lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) 1 aMax * Real.sqrt (3 / 2) /
              lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) 1) * Real.sqrt Ψbar := hub
      _ ≤ 2 * 4000 * Real.sqrt Ψbar :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le hfac_le hfac_nn (by norm_num)) (Real.sqrt_nonneg _)
      _ = 8 / 100 := by rw [hsqrt_Ψ]; norm_num
  have hub_nn : 0 ≤ uniformLyapunovBound (lyapBeta witnessInertia 1 2 (1 / 2) Ψbar)
      (lyapAlpha0 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar)
      (lyapAlpha1 1 1 2 (1 / 2) witnessInertia 1 (1 / 2) Ψbar)
      (lyapAlpha2 1 1 (1 / 2) witnessInertia 1 (1 / 2) Ψbar aMax) Ψbar V2bar :=
    uniformLyapunovBound_nonneg (lyapAlpha2_nonneg zero_le_one _ _ _ _ _ _ _) _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [posErrorBound_def]
    calc _ ≤ 2 * (8 / 100) := mul_le_mul hnp hub_le hub_nn (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  · rw [velErrorBound_def]
    calc _ ≤ 2 * (8 / 100) := mul_le_mul hnv hub_le hub_nn (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  · rw [forceErrorBound_def]
    calc _ ≤ 4 * (8 / 100) := mul_le_mul hnf hub_le hub_nn (by norm_num)
      _ ≤ 1 / 2 := by norm_num

private lemma witness_tunedC1_eq : tunedLyapC1 1 1 2 (1 / 2) = 1 / 2 := by
  rw [tunedLyapC1_def]; norm_num

private lemma witness_tunedC2_eq : tunedLyapC2 witnessInertia 1 2 (1 / 2) = 1 / 2 := by
  rw [tunedLyapC2_def, minEigenvalue_witnessInertia]; norm_num

private lemma argMaxCoord3_e2_smul {b : ℝ} (hb : b ≠ 0) :
    argMaxCoord3 ![0, b, 0] = 1 ∧ inftyNorm ![0, b, 0] = |b| := by
  have hpos : 0 < |b| := abs_pos.mpr hb
  have h1 : argMaxCoord3 ![0, b, 0] = 1 := by
    rw [argMaxCoord3_def]
    simp [abs_zero, not_le.mpr hpos]
  refine ⟨h1, ?_⟩
  simpa [h1] using (abs_argMaxCoord3_eq_inftyNorm ![0, b, 0]).symm

private noncomputable def witnessWp : ℕ → Fin 3 → ℝ
  | 0 => 0
  | 1 => ![1, 1 / 4, 1 / 4]
  | _ => ![2, 1 / 2, 1 / 2]

private noncomputable def witnessSamples (idx : ℕ) : Fin 3 → ℝ :=
  if idx = 0 then ![1, 1 / 4, 1 / 4] else ![2, 1 / 2, 1 / 2]

private noncomputable def witnessS0 : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1 / 5
  | 5 => 3 / 5
  | _ => 1

private noncomputable def witnessS1 : ℕ → ℝ
  | 0 => 1
  | 1 => 7 / 5
  | 2 => 9 / 5
  | 3 => 2
  | 4 => 8 / 5
  | 5 => 9 / 5
  | _ => 2

private noncomputable def witnessCtrl (i j : ℕ) : Fin 3 → ℝ :=
  (if i = 0 then witnessS0 j else witnessS1 j) • ![1, 1 / 4, 1 / 4]

private lemma witness_le_safeNeighborRadius_iff {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} {α u : ℝ} {k : Fin 3} :
    u ≤ safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α k ↔
      u ≤ safeInnerBoxRadius y xotildeL xotildeU k ∧
        ∀ i : Fin Nu, argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i)) = k →
          u ≤ α * inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i)) := by
  rw [safeNeighborRadius_def]
  simp only [Finset.le_inf'_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, id_eq]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun i hik ↦ h _ (Or.inr ⟨i, hik, rfl⟩)⟩,
    fun ⟨h0, hi⟩ _ h ↦ h.elim (fun hr ↦ hr ▸ h0) fun ⟨i, hik, hr⟩ ↦ hr ▸ hi i hik⟩

private lemma clamp_eq_self {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) : min (max x a) b = x := by
  rw [max_eq_left ha, min_eq_left hb]

private lemma clamp_eq_left {x a b : ℝ} (hx : x ≤ a) (hab : a ≤ b) : min (max x a) b = a := by
  rw [max_eq_right hx, min_eq_left hab]

private lemma clamp_eq_right {x a b : ℝ} (hx : b ≤ x) (hab : a ≤ b) : min (max x a) b = b := by
  rw [max_eq_left (hab.trans hx), min_eq_right hx]

private lemma witness_rrt_and_radii {Lp : ℝ} (hLp_nn : 0 ≤ Lp) (hLp_le : Lp ≤ 1 / 4) :
    let xoL : Fin 3 → ℝ := ![-3 / 2, -2, -2]
    let xoU : Fin 3 → ℝ := ![4, 3, 3]
    let xuL : Fin 2 → Fin 3 → ℝ := ![ ![0, 3 / 2, -1], ![0, -2, -1] ]
    let xuU : Fin 2 → Fin 3 → ℝ := ![ ![2, 5 / 2, 2], ![2, -1, 1] ]
    let xtL : Fin 3 → ℝ := ![7 / 4, 0, 0]
    let xtU : Fin 3 → ℝ := ![5 / 2, 1, 1]
    let xotildeL := xoL + Lp • onesVec (Fin 3)
    let xotildeU := xoU - Lp • onesVec (Fin 3)
    let xutildeL := fun i ↦ xuL i - Lp • onesVec (Fin 3)
    let xutildeU := fun i ↦ xuU i + Lp • onesVec (Fin 3)
    let xttildeL := xtL + Lp • onesVec (Fin 3)
    let xttildeU := xtU - Lp • onesVec (Fin 3)
    let rad := safeTubeRadii xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU (1 / 2) 2
      witnessWp
    (0 : Fin 3 → ℝ) ∈
        hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i) ∧
      (∀ i < 2,
        (witnessWp i, witnessWp (i + 1)) ∈
          (rrtRun xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU) (1 / 2)
            0 2 witnessSamples).2) ∧
      witnessWp 2 ∈ hyperRect xttildeL xttildeU ∧
      (5 / 4 : ℝ) ≤ rad 0 0 ∧ (3 / 8 : ℝ) ≤ rad 0 1 ∧ (7 / 4 : ℝ) ≤ rad 0 2 ∧
      (9 / 4 : ℝ) ≤ rad 1 0 ∧ (1 / 2 : ℝ) ≤ rad 1 1 ∧ (2 : ℝ) ≤ rad 1 2 ∧
      0 ≤ rad 2 := by
  intro xoL xoU xuL xuU xtL xtU xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU rad
  have hxu : ∀ i : Fin 2, xutildeL i ≤ xutildeU i := fun i k ↦ by
    fin_cases i <;> fin_cases k <;>
      simp only [xutildeL, xutildeU, xuL, xuU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  have hp0_mem : (0 : Fin 3 → ℝ) ∈ hyperRect xotildeL xotildeU := by
    rw [mem_hyperRect_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
      simp only [xotildeL, xotildeU, xoL, xoU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> linarith
  have hp0_avoid : (0 : Fin 3 → ℝ) ∉ ⋃ i, hyperRect (xutildeL i) (xutildeU i) := by
    rw [Set.mem_iUnion]
    rintro ⟨i, hi⟩
    rw [mem_hyperRect_iff] at hi
    have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi2 with rfl | rfl
    · have h1 := hi.1 1
      simp only [xutildeL, xuL, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, onesVec_apply,
        smul_eq_mul, mul_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith
    · have h1 := hi.2 1
      simp only [xutildeU, xuU, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, onesVec_apply,
        smul_eq_mul, mul_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
  have hwp1_notin : witnessWp 1 ∉ hyperRect xttildeL xttildeU := by
    intro h
    have h0 := (mem_hyperRect_iff.mp h).1 0
    simp only [witnessWp, xttildeL, xtL, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
      mul_one, Fin.isValue, Matrix.cons_val_zero] at h0; linarith
  have hwp2_in : witnessWp 2 ∈ hyperRect xttildeL xttildeU := by
    rw [mem_hyperRect_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
      simp only [witnessWp, xttildeL, xttildeU, xtL, xtU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> linarith
  have hc_0_obs0 : closestPoint (0 : Fin 3 → ℝ) (xutildeL 0) (xutildeU 0) =
      ![0, 3 / 2 - Lp, 0] := by
    ext k; rw [closestPoint_eq_clamp (hxu 0)]
    fin_cases k <;>
      simp only [xutildeL, xutildeU, xuL, xuU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_left (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hc_0_obs1 : closestPoint (0 : Fin 3 → ℝ) (xutildeL 1) (xutildeU 1) =
      ![0, -1 + Lp, 0] := by
    ext k; rw [closestPoint_eq_clamp (hxu 1)]
    fin_cases k <;>
      simp only [xutildeL, xutildeU, xuL, xuU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_right (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hd_0_obs0 : (0 : Fin 3 → ℝ) - closestPoint 0 (xutildeL 0) (xutildeU 0) =
      ![0, Lp - 3 / 2, 0] := by
    rw [hc_0_obs0]; ext k; fin_cases k <;> simp
  have hd_0_obs1 : (0 : Fin 3 → ℝ) - closestPoint 0 (xutildeL 1) (xutildeU 1) =
      ![0, 1 - Lp, 0] := by
    rw [hc_0_obs1]; ext k; fin_cases k <;> simp; ring
  have ham_0_0 := argMaxCoord3_e2_smul (b := Lp - 3 / 2) (by linarith)
  have ham_0_1 := argMaxCoord3_e2_smul (b := 1 - Lp) (by linarith)
  rw [← hd_0_obs0] at ham_0_0
  rw [← hd_0_obs1] at ham_0_1
  have hxL0 : xotildeL 0 = -3 / 2 + Lp := by
    simp only [xotildeL, xoL, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_zero]
  have hxU0 : xotildeU 0 = 4 - Lp := by
    simp only [xotildeU, xoU, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_zero]
  have hxL1 : xotildeL 1 = -2 + Lp := by
    simp only [xotildeL, xoL, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hxU1 : xotildeU 1 = 3 - Lp := by
    simp only [xotildeU, xoU, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hxL2 : xotildeL 2 = -2 + Lp := by
    simp only [xotildeL, xoL, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hxU2 : xotildeU 2 = 3 - Lp := by
    simp only [xotildeU, xoU, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hr0_0_ge : (5 / 4 : ℝ) ≤
      safeNeighborRadius 0 xotildeL xotildeU xutildeL xutildeU (1 / 2) 0 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i hik ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL0, hxU0,
        Pi.zero_apply, sub_zero,
        show (-3 / 2 + Lp + (4 - Lp)) / 2 = (5 / 4 : ℝ) by ring, abs_of_pos (by norm_num)]
      linarith
    · fin_cases i
      · exact absurd (ham_0_0.1.symm.trans hik) (by decide)
      · exact absurd (ham_0_1.1.symm.trans hik) (by decide)
  have hr0_0_le : safeNeighborRadius 0 xotildeL xotildeU xutildeL xutildeU (1 / 2) 0 ≤ 3 / 2 := by
    have h := (witness_le_safeNeighborRadius_iff.mp (le_rfl : safeNeighborRadius 0 xotildeL xotildeU
      xutildeL xutildeU (1 / 2) 0 ≤ _)).1
    rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL0, hxU0,
      Pi.zero_apply, sub_zero,
      show (-3 / 2 + Lp + (4 - Lp)) / 2 = (5 / 4 : ℝ) by ring, abs_of_pos (by norm_num)] at h
    linarith
  have hr0_1_ge : (3 / 8 : ℝ) ≤
      safeNeighborRadius 0 xotildeL xotildeU xutildeL xutildeU (1 / 2) 1 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL1, hxU1,
        Pi.zero_apply, sub_zero,
        show (-2 + Lp + (3 - Lp)) / 2 = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num)]
      linarith
    · have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi2 with rfl | rfl
      · rw [ham_0_0.2, abs_of_neg (by linarith)]; linarith
      · rw [ham_0_1.2, abs_of_pos (by linarith)]; linarith
  have hr0_2_ge : (7 / 4 : ℝ) ≤
      safeNeighborRadius 0 xotildeL xotildeU xutildeL xutildeU (1 / 2) 2 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i hik ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL2, hxU2,
        Pi.zero_apply, sub_zero,
        show (-2 + Lp + (3 - Lp)) / 2 = (1 / 2 : ℝ) by ring, abs_of_pos (by norm_num)]
      linarith
    · fin_cases i
      · exact absurd (ham_0_0.1.symm.trans hik) (by decide)
      · exact absurd (ham_0_1.1.symm.trans hik) (by decide)
  have hc_1_obs0 : closestPoint (witnessWp 1) (xutildeL 0) (xutildeU 0) =
      ![1, 3 / 2 - Lp, 1 / 4] := by
    ext k; rw [closestPoint_eq_clamp (hxu 0)]
    fin_cases k <;>
      simp only [witnessWp, xutildeL, xutildeU, xuL, xuU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_left (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hc_1_obs1 : closestPoint (witnessWp 1) (xutildeL 1) (xutildeU 1) =
      ![1, -1 + Lp, 1 / 4] := by
    ext k; rw [closestPoint_eq_clamp (hxu 1)]
    fin_cases k <;>
      simp only [witnessWp, xutildeL, xutildeU, xuL, xuU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        onesVec_apply, smul_eq_mul, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_right (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hd_1_obs0 : witnessWp 1 - closestPoint (witnessWp 1) (xutildeL 0) (xutildeU 0) =
      ![0, Lp - 5 / 4, 0] := by
    rw [hc_1_obs0]; ext k; fin_cases k <;> simp [witnessWp]; ring
  have hd_1_obs1 : witnessWp 1 - closestPoint (witnessWp 1) (xutildeL 1) (xutildeU 1) =
      ![0, 5 / 4 - Lp, 0] := by
    rw [hc_1_obs1]; ext k; fin_cases k <;> simp [witnessWp]; ring
  have ham_1_0 := argMaxCoord3_e2_smul (b := Lp - 5 / 4) (by linarith)
  have ham_1_1 := argMaxCoord3_e2_smul (b := 5 / 4 - Lp) (by linarith)
  rw [← hd_1_obs0] at ham_1_0
  rw [← hd_1_obs1] at ham_1_1
  have hwp1_0 : witnessWp 1 0 = 1 := by simp [witnessWp]
  have hwp1_1 : witnessWp 1 1 = 1 / 4 := by simp [witnessWp]
  have hwp1_2 : witnessWp 1 2 = 1 / 4 := by simp [witnessWp]
  have hr1_0_ge : (9 / 4 : ℝ) ≤
      safeNeighborRadius (witnessWp 1) xotildeL xotildeU xutildeL xutildeU (1 / 2) 0 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i hik ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL0, hxU0,
        hwp1_0, show (-3 / 2 + Lp + (4 - Lp)) / 2 - 1 = (1 / 4 : ℝ) by ring,
        abs_of_pos (by norm_num)]
      linarith
    · fin_cases i
      · exact absurd (ham_1_0.1.symm.trans hik) (by decide)
      · exact absurd (ham_1_1.1.symm.trans hik) (by decide)
  have hr1_1_ge : (1 / 2 : ℝ) ≤
      safeNeighborRadius (witnessWp 1) xotildeL xotildeU xutildeL xutildeU (1 / 2) 1 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL1, hxU1,
        hwp1_1, show (-2 + Lp + (3 - Lp)) / 2 - 1 / 4 = (1 / 4 : ℝ) by ring,
        abs_of_pos (by norm_num)]
      linarith
    · have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi2 with rfl | rfl
      · rw [ham_1_0.2, abs_of_neg (by linarith)]; linarith
      · rw [ham_1_1.2, abs_of_pos (by linarith)]; linarith
  have hr1_2_ge : (2 : ℝ) ≤
      safeNeighborRadius (witnessWp 1) xotildeL xotildeU xutildeL xutildeU (1 / 2) 2 := by
    rw [witness_le_safeNeighborRadius_iff]
    refine ⟨?_, fun i hik ↦ ?_⟩
    · rw [safeInnerBoxRadius_apply, hyperRectRadius_apply, hyperRectCenter_apply, hxL2, hxU2,
        hwp1_2, show (-2 + Lp + (3 - Lp)) / 2 - 1 / 4 = (1 / 4 : ℝ) by ring,
        abs_of_pos (by norm_num)]
      linarith
    · fin_cases i
      · exact absurd (ham_1_0.1.symm.trans hik) (by decide)
      · exact absurd (ham_1_1.1.symm.trans hik) (by decide)
  set r0 := safeNeighborRadius 0 xotildeL xotildeU xutildeL xutildeU (1 / 2)
  set r1 := safeNeighborRadius (witnessWp 1) xotildeL xotildeU xutildeL xutildeU (1 / 2)
  have hr0_0 : (5 / 4 : ℝ) ≤ r0 0 := hr0_0_ge
  have hr0_0' : r0 0 ≤ 3 / 2 := hr0_0_le
  have hr0_1 : (3 / 8 : ℝ) ≤ r0 1 := hr0_1_ge
  have hr0_2 : (7 / 4 : ℝ) ≤ r0 2 := hr0_2_ge
  have hr1_0 : (9 / 4 : ℝ) ≤ r1 0 := hr1_0_ge
  have hr1_1 : (1 / 2 : ℝ) ≤ r1 1 := hr1_1_ge
  have hr1_2 : (2 : ℝ) ≤ r1 2 := hr1_2_ge
  have hr0_nn : 0 ≤ r0 := safeNeighborRadius_nonneg hp0_mem xutildeL xutildeU (by norm_num)
  have hr1_nn : 0 ≤ r1 := fun j ↦ by
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    rcases hj3 with rfl | rfl | rfl <;> dsimp only [Pi.zero_apply] <;> linarith
  have hr0_le : 0 - r0 ≤ 0 + r0 := fun j ↦ by
    have := hr0_nn j; simp only [Pi.zero_apply] at this
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have hr1_le : witnessWp 1 - r1 ≤ witnessWp 1 + r1 := fun j ↦ by
    have := hr1_nn j; simp only [Pi.zero_apply] at this
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have hstep0_pt : closestPoint (witnessWp 1) (0 - r0) (0 + r0) = witnessWp 1 := by
    ext k; rw [closestPoint_eq_clamp hr0_le]
    fin_cases k <;>
      simp only [witnessWp, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hstep0 : rrtExtendVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0 [0]
      (witnessSamples 0) = (0, witnessWp 1) := by
    rw [rrtExtendVertex_def, rrtNearestVertex_def]
    simp only [List.foldl_nil, witnessSamples, ↓reduceIte]
    change (0, closestPoint (witnessWp 1) (0 - r0) (0 + r0)) = (0, witnessWp 1)
    rw [hstep0_pt]
  have hpt12 : closestPoint (witnessWp 2) (witnessWp 1 - r1) (witnessWp 1 + r1) =
      witnessWp 2 := by
    ext k; rw [closestPoint_eq_clamp hr1_le]
    fin_cases k <;>
      simp only [witnessWp, Pi.sub_apply, Pi.add_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
    · exact clamp_eq_self (by linarith) (by linarith)
  have hd_wp2_wp1 : rrtVertexDist xotildeL xotildeU xutildeL xutildeU (1 / 2)
      (witnessWp 2) (witnessWp 1) = 0 := by
    rw [rrtVertexDist_def]
    change inftyNorm (witnessWp 2 - closestPoint (witnessWp 2) (witnessWp 1 - r1)
      (witnessWp 1 + r1)) = 0
    rw [hpt12, sub_self, inftyNorm_zero]
  have hd_wp2_0 : (1 / 2 : ℝ) ≤ rrtVertexDist xotildeL xotildeU xutildeL xutildeU (1 / 2)
      (witnessWp 2) 0 := by
    rw [rrtVertexDist_def]
    have h0_le : closestPoint (witnessWp 2) (0 - r0) (0 + r0) 0 ≤ 3 / 2 := by
      rw [closestPoint_eq_clamp hr0_le]
      exact (min_le_right _ _).trans (by simp only [Pi.add_apply, Pi.zero_apply]; linarith)
    have hwp2_0 : witnessWp 2 0 = 2 := by rfl
    calc (1 / 2 : ℝ) ≤ |witnessWp 2 0 - closestPoint (witnessWp 2) (0 - r0) (0 + r0) 0| := by
          rw [hwp2_0, abs_of_nonneg (by linarith [h0_le])]
          linarith [h0_le]
      _ ≤ inftyNorm (witnessWp 2 - closestPoint (witnessWp 2) (0 - r0) (0 + r0)) := by
          simpa only [Pi.sub_apply] using
            abs_apply_le_inftyNorm (witnessWp 2 - closestPoint (witnessWp 2) (0 - r0) (0 + r0)) 0
  have hstep1 : rrtExtendVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0 [0, witnessWp 1]
      (witnessSamples 1) = (witnessWp 1, witnessWp 2) := by
    have hnear : rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
        [0, witnessWp 1] (witnessWp 2) = witnessWp 1 := by
      rw [rrtNearestVertex_def]
      simp only [List.foldl_cons, List.foldl_nil]
      split_ifs with hlt
      · rfl
      · linarith
    rw [rrtExtendVertex_def]
    simp only [witnessSamples, Nat.one_ne_zero, ↓reduceIte]
    change (rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
        [0, witnessWp 1] (witnessWp 2),
      closestPoint (witnessWp 2)
        (rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
          [0, witnessWp 1] (witnessWp 2) -
          safeNeighborRadius (rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
            [0, witnessWp 1] (witnessWp 2)) xotildeL xotildeU xutildeL xutildeU (1 / 2))
        (rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
          [0, witnessWp 1] (witnessWp 2) +
          safeNeighborRadius (rrtNearestVertex xotildeL xotildeU xutildeL xutildeU (1 / 2) 0
            [0, witnessWp 1] (witnessWp 2)) xotildeL xotildeU xutildeL xutildeU (1 / 2))) =
      (witnessWp 1, witnessWp 2)
    rw [hnear]
    change (witnessWp 1, closestPoint (witnessWp 2) (witnessWp 1 - r1) (witnessWp 1 + r1)) =
      (witnessWp 1, witnessWp 2)
    rw [hpt12]
  have hedges_eq : (rrtRun xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU)
      (1 / 2) 0 2 witnessSamples).2 = [(0, witnessWp 1), (witnessWp 1, witnessWp 2)] := by
    rw [rrtRun_def]
    change (rrtLoop xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU) (1 / 2) 0
      witnessSamples (1 + 1) 0 [0] []).2 = [(0, witnessWp 1), (witnessWp 1, witnessWp 2)]
    rw [rrtLoop_succ_of_notMem _ _ _ _ _ _ _ _ 1 _ _ _
      (by rw [hstep0]; exact hwp1_notin), hstep0]
    simp only [List.nil_append, List.cons_append, Nat.zero_add]
    change (rrtLoop xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU) (1 / 2) 0
      witnessSamples (0 + 1) 1 [0, witnessWp 1] [(0, witnessWp 1)]).2 =
      [(0, witnessWp 1), (witnessWp 1, witnessWp 2)]
    rw [rrtLoop_succ_of_mem _ _ _ _ _ _ _ _ 0 _ _ _ (by rw [hstep1]; exact hwp2_in), hstep1]
    rfl
  refine ⟨⟨hp0_mem, hp0_avoid⟩, fun i hi ↦ ?_, hwp2_in, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hedges_eq]
    interval_cases i
    · simp [witnessWp]
    · simp [witnessWp]
  · simpa only [rad, safeTubeRadii_def, show (0 : ℕ) < 2 by omega, ↓reduceIte,
      show witnessWp 0 = 0 by rfl] using hr0_0_ge
  · simpa only [rad, safeTubeRadii_def, show (0 : ℕ) < 2 by omega, ↓reduceIte,
      show witnessWp 0 = 0 by rfl] using hr0_1_ge
  · simpa only [rad, safeTubeRadii_def, show (0 : ℕ) < 2 by omega, ↓reduceIte,
      show witnessWp 0 = 0 by rfl] using hr0_2_ge
  · simpa only [rad, safeTubeRadii_def, show (1 : ℕ) < 2 by omega, ↓reduceIte] using hr1_0_ge
  · simpa only [rad, safeTubeRadii_def, show (1 : ℕ) < 2 by omega, ↓reduceIte] using hr1_1_ge
  · simpa only [rad, safeTubeRadii_def, show (1 : ℕ) < 2 by omega, ↓reduceIte] using hr1_2_ge
  · simp only [rad, safeTubeRadii_def, show ¬(2 < 2) by omega, ↓reduceIte]
    exact safeInnerBoxRadius_nonneg hwp2_in

private lemma witness_scaledDurations :
    scaledDurations 2 witnessWp 40 2 0 0 = 20 ∧
    scaledDurations 2 witnessWp 40 2 0 1 = 20 := by
  have hdiff : witnessWp 2 - witnessWp 1 = witnessWp 1 - witnessWp 0 := by
    ext k; fin_cases k <;> simp [witnessWp] <;> norm_num
  have hlen : waypointLengths witnessWp 1 = waypointLengths witnessWp 0 := by
    rw [waypointLengths_def, waypointLengths_def, hdiff]
  have hpos : 0 < waypointLengths witnessWp 0 := by
    rw [waypointLengths_def]
    refine euclideanNorm_pos_iff.mpr fun h ↦ ?_
    have h0 := congrFun h 0
    simp [witnessWp] at h0
  have htot : totalPathLength 2 witnessWp = 2 * waypointLengths witnessWp 0 := by
    rw [totalPathLength_def, Finset.sum_range_succ, Finset.sum_range_one, hlen, two_mul]
  constructor
  · rw [scaledDurations_def, chordWeights_def, htot]
    field_simp [hpos.ne']
    norm_num
  · rw [scaledDurations_def, chordWeights_def, htot, hlen]
    field_simp [hpos.ne']
    norm_num

private lemma witness_bezier_constraints {Lv Lf : ℝ} (hLv_le : Lv ≤ 1 / 4)
    (hLf_le : Lf ≤ 1 / 2) {rad : ℕ → Fin 3 → ℝ}
    (hr00 : (5 / 4 : ℝ) ≤ rad 0 0) (hr01 : (3 / 8 : ℝ) ≤ rad 0 1) (hr02 : (7 / 4 : ℝ) ≤ rad 0 2)
    (hr10 : (9 / 4 : ℝ) ≤ rad 1 0) (hr11 : (1 / 2 : ℝ) ≤ rad 1 1) (hr12 : (2 : ℝ) ≤ rad 1 2)
    (hr2 : 0 ≤ rad 2) :
    piecewiseBezierConstraints 2 6 (scaledDurations 2 witnessWp 40 2 0) witnessWp rad
      0 ![2, 2, 2] ![1, 1, 11] 1 10 Lv Lf 1 witnessCtrl := by
  obtain ⟨hδ0, hδ1⟩ := witness_scaledDurations
  have hδ : ∀ i < 2, scaledDurations 2 witnessWp 40 2 0 i = 20 := fun i hi ↦ by
    interval_cases i <;> assumption
  have hS0_bounds : ∀ j ≤ 6, 0 ≤ witnessS0 j ∧ witnessS0 j ≤ 1 := fun j hj ↦ by
    interval_cases j <;> simp [witnessS0] <;> norm_num
  have hS1_bounds : ∀ j ≤ 6, 1 ≤ witnessS1 j ∧ witnessS1 j ≤ 2 := fun j hj ↦ by
    interval_cases j <;> simp [witnessS1] <;> norm_num
  rw [piecewiseBezierConstraints_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; simp [witnessCtrl, witnessS0, witnessWp]
  · ext k; simp [witnessCtrl, witnessS0]
  · ext k; simp [witnessCtrl, witnessS0]
  · ext k; simp [witnessCtrl, witnessS0]
  · intro i hi j hj
    rw [singleton_add_symm_hyperRect_eq, mem_hyperRect_iff]
    interval_cases i
    · have hb := hS0_bounds j hj
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
        simp [witnessCtrl, witnessWp] <;> linarith [hr00, hr01, hr02]
    · have hb := hS1_bounds j hj
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
        simp [witnessCtrl, witnessWp] <;> linarith [hr10, hr11, hr12]
  · intro i hi
    have : i = 0 := by omega
    subst this
    ext k; fin_cases k <;> simp [witnessCtrl, witnessS0, witnessS1]
  · intro i hi j hj k
    rw [hδ i hi]
    simp only [vecAbs_apply, Pi.smul_apply, Pi.sub_apply, onesVec_apply, smul_eq_mul, mul_one]
    have hdiff_le : -(2 / 5 : ℝ) ≤ witnessS0 (j + 1) - witnessS0 j ∧
        witnessS0 (j + 1) - witnessS0 j ≤ 2 / 5 ∧
        -(2 / 5 : ℝ) ≤ witnessS1 (j + 1) - witnessS1 j ∧
        witnessS1 (j + 1) - witnessS1 j ≤ 2 / 5 := by
      interval_cases j <;> simp [witnessS0, witnessS1] <;> norm_num
    have ha0 : |witnessS0 (j + 1) - witnessS0 j| ≤ 2 / 5 := abs_le.mpr ⟨hdiff_le.1, hdiff_le.2.1⟩
    have ha1 : |witnessS1 (j + 1) - witnessS1 j| ≤ 2 / 5 :=
      abs_le.mpr ⟨hdiff_le.2.2.1, hdiff_le.2.2.2⟩
    have hb0 : |witnessS0 (j + 1) * 4⁻¹ - witnessS0 j * 4⁻¹| ≤ 1 / 10 := by
      rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 4⁻¹ by norm_num)]; linarith
    have hb1 : |witnessS1 (j + 1) * 4⁻¹ - witnessS1 j * 4⁻¹| ≤ 1 / 10 := by
      rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 4⁻¹ by norm_num)]; linarith
    interval_cases i <;> fin_cases k <;> simp [witnessCtrl] <;> norm_num <;> linarith
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [hδ0, hδ1]
    ext k; fin_cases k <;> simp [witnessCtrl, witnessS0, witnessS1] <;> norm_num
  · intro i hi j hj k
    rw [hδ i hi]
    have hj' : j ≤ 4 := by omega
    have hd2_le : -(3 / 5 : ℝ) ≤ witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2) ∧
        witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2) ≤ 3 / 5 ∧
        -(3 / 5 : ℝ) ≤ witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2) ∧
        witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2) ≤ 3 / 5 := by
      interval_cases j <;> simp [witnessS0, witnessS1] <;> norm_num
    have ha0 : |witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2)| ≤ 3 / 5 :=
      abs_le.mpr ⟨hd2_le.1, hd2_le.2.1⟩
    have ha1 : |witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2)| ≤ 3 / 5 :=
      abs_le.mpr ⟨hd2_le.2.2.1, hd2_le.2.2.2⟩
    have hb0 : |witnessS0 j * 4⁻¹ - 2 * (witnessS0 (j + 1) * 4⁻¹) +
        witnessS0 (j + 2) * 4⁻¹| ≤ 3 / 20 := by
      rw [show witnessS0 j * 4⁻¹ - 2 * (witnessS0 (j + 1) * 4⁻¹) + witnessS0 (j + 2) * 4⁻¹ =
        (witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2)) * 4⁻¹ by ring,
        abs_mul, abs_of_pos (show (0 : ℝ) < 4⁻¹ by norm_num)]
      linarith
    have hb1 : |witnessS1 j * 4⁻¹ - 2 * (witnessS1 (j + 1) * 4⁻¹) +
        witnessS1 (j + 2) * 4⁻¹| ≤ 3 / 20 := by
      rw [show witnessS1 j * 4⁻¹ - 2 * (witnessS1 (j + 1) * 4⁻¹) + witnessS1 (j + 2) * 4⁻¹ =
        (witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2)) * 4⁻¹ by ring,
        abs_mul, abs_of_pos (show (0 : ℝ) < 4⁻¹ by norm_num)]
      linarith
    have hcoeff : (6 : ℝ) * (6 - 1) / 20 ^ 2 = 3 / 40 := by norm_num
    have hb0' := abs_le.mp hb0
    have hb1' := abs_le.mp hb1
    have h00 : |(3 / 40 : ℝ)| * |witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2)| ≤ 1 := by
      rw [abs_of_pos (by norm_num)]; linarith
    have h01 : |(3 / 40 : ℝ)| * |witnessS0 j * 4⁻¹ - 2 * (witnessS0 (j + 1) * 4⁻¹) +
        witnessS0 (j + 2) * 4⁻¹| ≤ 1 := by
      rw [abs_of_pos (by norm_num)]; linarith
    have h02 : |(3 / 40 : ℝ) * (witnessS0 j * 4⁻¹ - 2 * (witnessS0 (j + 1) * 4⁻¹) +
        witnessS0 (j + 2) * 4⁻¹) + 10| ≤ 11 := by
      rw [abs_le]; constructor <;> linarith
    have h10 : |(3 / 40 : ℝ)| * |witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2)| ≤ 1 := by
      rw [abs_of_pos (by norm_num)]; linarith
    have h11 : |(3 / 40 : ℝ)| * |witnessS1 j * 4⁻¹ - 2 * (witnessS1 (j + 1) * 4⁻¹) +
        witnessS1 (j + 2) * 4⁻¹| ≤ 1 := by
      rw [abs_of_pos (by norm_num)]; linarith
    have h12 : |(3 / 40 : ℝ) * (witnessS1 j * 4⁻¹ - 2 * (witnessS1 (j + 1) * 4⁻¹) +
        witnessS1 (j + 2) * 4⁻¹) + 10| ≤ 11 := by
      rw [abs_le]; constructor <;> linarith
    interval_cases i <;> fin_cases k
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h00
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h01
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h02
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h10
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h11
    · simpa [vecAbs_apply, witnessCtrl, hcoeff] using h12
  · intro i hi j hj
    rw [hδ i hi]
    have hj' : j ≤ 4 := by omega
    have hd2_le : -3 / 5 ≤ witnessS0 j - 2 * witnessS0 (j + 1) + witnessS0 (j + 2) ∧
        -3 / 5 ≤ witnessS1 j - 2 * witnessS1 (j + 1) + witnessS1 (j + 2) := by
      interval_cases j <;> simp [witnessS0, witnessS1] <;> norm_num
    interval_cases i <;> simp [witnessCtrl] <;> linarith [hd2_le.1, hd2_le.2]
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [hδ0, hδ1]
    ext k; fin_cases k <;> simp [witnessCtrl, witnessS0, witnessS1] <;> norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [hδ0, hδ1]
    ext k; fin_cases k <;> simp [witnessCtrl, witnessS0, witnessS1] <;> norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [hδ0, hδ1]
    ext k; fin_cases k <;> simp [witnessCtrl, witnessS0, witnessS1] <;> norm_num
  · have hlast : witnessCtrl 1 6 = witnessWp 2 := by
      ext k; fin_cases k <;> simp [witnessCtrl, witnessS1, witnessWp] <;> norm_num
    rw [hlast]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> have := hr2 k <;> simp at this ⊢ <;> linarith

/-- **Joint non-vacuity witness** for `reachAvoid_synthesis_from_rrt_bezier`: exhibits an
explicit non-degenerate 3D quadrotor model ($J = \mathrm{diag}(1, 2, 3)$, $m = 1$, $g = 10$,
$(k_p, k_v, k_R, k_\omega) = (1, 2, 1, 2)$), two 3D hyper-rectangular obstacles, `rrtRun` waypoint
extraction, and $C^4$ piecewise Bézier trajectory on $[0, 40]$, yielding an open initial
neighborhood $U$ containing a genuine perturbed initial state $q \in U$ with $q.1 \neq 0$ and
$q.2.2.1 \in \mathrm{SO}(3) \setminus \{I_3\}$ whose closed-loop solution solves
`reachAvoidGoal`. -/
theorem reachAvoid_synthesis_nonvacuous :
    let xoL : Fin 3 → ℝ := ![-3 / 2, -2, -2]
    let xoU : Fin 3 → ℝ := ![4, 3, 3]
    let xuL : Fin 2 → Fin 3 → ℝ := ![ ![0, 3 / 2, -1], ![0, -2, -1] ]
    let xuU : Fin 2 → Fin 3 → ℝ := ![ ![2, 5 / 2, 2], ![2, -1, 1] ]
    let xtL : Fin 3 → ℝ := ![7 / 4, 0, 0]
    let xtU : Fin 3 → ℝ := ![5 / 2, 1, 1]
    ∃ (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ)
      (U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ))),
      IsOpen U ∧
      ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ), (0 : Fin 3 → ℝ)) ∈ U ∧
      (∀ q ∈ U, q.2.2.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
        ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
          p 0 = q.1 ∧ v 0 = q.2.1 ∧ R 0 = q.2.2.1 ∧ ω 0 = q.2.2.2 ∧
          closedLoopQuadrotor 1 10 witnessInertia 1 2 1 2 (Icc 0 40)
            pd pd1 pd2 pd3 pd4 p v R ω ∧
          (∀ t ∈ Icc 0 40,
            1 ≤ closedLoopForceAt 1 10 1 2 (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
            forceWellDefined
              (closedLoopForceAt 1 10 1 2 (pd t) (pd1 t) (pd2 t) (p t) (v t)) ∧
            |closedLoopThrustAt 1 10 1 2 (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)| ≤ 20) ∧
          reachAvoidGoal (hyperRect xoL xoU) (⋃ i, hyperRect (xuL i) (xuU i))
            (hyperRect xtL xtU) ![2, 2, 2] 20 40 p v
            (fun t ↦ closedLoopThrustAt 1 10 1 2 (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t))) ∧
      ∃ q ∈ U,
        q.2.2.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        q.2.2.1 ≠ 1 ∧ q.1 ≠ 0 := by
  intro xoL xoU xuL xuU xtL xtU
  let Ψbar : ℝ := 1 / (10 : ℝ) ^ 10
  let V1bar : ℝ := 1 / (10 : ℝ) ^ 10
  let aMax : Fin 3 → ℝ := ![1, 1, 11]
  have hxu : ∀ i : Fin 2, xuL i ≤ xuU i := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [xuL, xuU] <;> norm_num
  have hwp_ne : ∀ i < 2, witnessWp (i + 1) ≠ witnessWp i := fun i hi heq ↦ by
    have h0 := congrFun heq 0
    interval_cases i <;> simp [witnessWp] at h0
  obtain ⟨hLp_le, hLv_le, hLf_le⟩ := witness_error_bounds
  set c1 := tunedLyapC1 1 1 2 (1 / 2)
  set c2 := tunedLyapC2 witnessInertia 1 2 (1 / 2)
  have hc1_eq : c1 = 1 / 2 := witness_tunedC1_eq
  have hc2_eq : c2 = 1 / 2 := witness_tunedC2_eq
  set V2bar := initV2Bound witnessInertia 1 c2 (1 / 2) Ψbar
  have hV2bar_eq : V2bar = initV2Bound witnessInertia 1 (1 / 2) (1 / 2) Ψbar := by
    dsimp only [V2bar]; rw [hc2_eq]
  set Lp := posErrorBound 1 1 2 c1 witnessInertia 1 2 c2 Ψbar aMax V1bar V2bar
  set Lv := velErrorBound 1 1 2 c1 witnessInertia 1 2 c2 Ψbar aMax V1bar V2bar
  set Lf := forceErrorBound 1 1 2 c1 witnessInertia 1 2 c2 Ψbar aMax V1bar V2bar
  have hLp_eq : Lp = posErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar
      (initV2Bound witnessInertia 1 (1 / 2) (1 / 2) Ψbar) := by
    dsimp only [Lp]; rw [hc1_eq, hc2_eq, hV2bar_eq]
  have hLv_eq : Lv = velErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar
      (initV2Bound witnessInertia 1 (1 / 2) (1 / 2) Ψbar) := by
    dsimp only [Lv]; rw [hc1_eq, hc2_eq, hV2bar_eq]
  have hLf_eq : Lf = forceErrorBound 1 1 2 (1 / 2) witnessInertia 1 2 (1 / 2) Ψbar aMax V1bar
      (initV2Bound witnessInertia 1 (1 / 2) (1 / 2) Ψbar) := by
    dsimp only [Lf]; rw [hc1_eq, hc2_eq, hV2bar_eq]
  rw [← hLp_eq] at hLp_le
  rw [← hLv_eq] at hLv_le
  rw [← hLf_eq] at hLf_le
  have hLp_nn : 0 ≤ Lp := posErrorBound_nonneg zero_le_one _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hp0_safe, hedges, htarget, hr00, hr01, hr02, hr10, hr11, hr12, hr2⟩ :=
    witness_rrt_and_radii hLp_nn hLp_le
  have hc := witness_bezier_constraints hLv_le hLf_le hr00 hr01 hr02 hr10 hr11 hr12 hr2
  have haMax_norm : euclideanNorm aMax ≤ 12 := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg _), euclideanNorm_sq]
    have hval : aMax ⬝ᵥ aMax = 123 := by
      simp [aMax, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hval]
    calc Real.sqrt 123 ≤ Real.sqrt (12 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 12 := Real.sqrt_sq (by norm_num)
  have hThrust : theoreticalThrustBound 1 1 2 c1 witnessInertia 1 2 c2 Ψbar aMax V1bar V2bar ≤
      20 := by
    rw [theoreticalThrustBound_def]; linarith [haMax_norm, hLf_le]
  have hsynth := reachAvoid_synthesis_from_rrt_bezier (Nu := 2) (Ns := 2) (Np := 6)
    (by decide) (by decide) (m := 1) (g := 10) (kp := 1) (kv := 2) (kR := 1) (kω := 2)
    (γ1 := 1 / 2) (γ2 := 1 / 2) (αψ := 1 / 2) (Ψbar := Ψbar) (V1bar := V1bar) (ε := 1)
    (T0 := 40) (αT := 2) (fMax := 20) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
    zero_lt_one (by norm_num) posDef_witnessInertia ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by dsimp [V1bar]; positivity) zero_lt_one (by norm_num) (by norm_num) hxu (α := 1 / 2)
    ⟨by norm_num, by norm_num⟩ 2 witnessSamples witnessWp 0 witnessCtrl hp0_safe rfl hwp_ne
    hedges htarget hc hThrust
  obtain ⟨_, U, hU_open, hq0_U, hU_sol⟩ := hsynth
  have hT_eq : (2 : ℝ) ^ 0 * 40 = 40 := by norm_num
  rw [hT_eq] at hU_sol
  let δ := scaledDurations 2 witnessWp 40 2 0
  refine ⟨piecewiseBezier 2 6 δ witnessCtrl, piecewiseBezierDeriv1 2 6 δ witnessCtrl,
    piecewiseBezierDeriv2 2 6 δ witnessCtrl, piecewiseBezierDeriv3 2 6 δ witnessCtrl,
    piecewiseBezierDeriv4 2 6 δ witnessCtrl, U, hU_open, hq0_U, ?_, ?_⟩
  · intro q hq hRq
    obtain ⟨p, v, ω, R, hp0, hv0, hR0, hω0, hODE, hbounds, hgoal, _⟩ := hU_sol q hq hRq
    refine ⟨p, v, ω, R, hp0, hv0, hR0, hω0, hODE, fun t ht ↦ ?_, hgoal⟩
    obtain ⟨h1, h2, h3⟩ := hbounds t ht
    exact ⟨h1, h2, h3.trans hThrust⟩
  · let γ : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) :=
      fun θ ↦ (![θ, 0, 0], 0, Dynamics.rotMatX θ, 0)
    have hγ_cont : Continuous γ := by
      have hp : Continuous (fun θ : ℝ ↦ (![θ, 0, 0] : Fin 3 → ℝ)) := by
        rw [continuous_pi_iff]; intro i
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
      have hR : Continuous (fun θ : ℝ ↦ Dynamics.rotMatX θ) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Dynamics.rotMatX_apply] <;>
          fun_prop
      exact hp.prodMk (continuous_const.prodMk (hR.prodMk continuous_const))
    have hγ0 : γ 0 = ((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ),
        (0 : Fin 3 → ℝ)) := by
      have hv0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> simp
      simp [γ, hv0]
    have hnhd : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU_open.mem_nhds hq0_U)
    obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.mem_nhds_iff.mp hnhd
    let θ : ℝ := min (δ0 / 2) (Real.pi / 2)
    have hθ_pos : 0 < θ := lt_min (half_pos hδ0_pos) (half_pos Real.pi_pos)
    have hθ_lt_pi : θ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hθ_mem : θ ∈ γ ⁻¹' U := hδ0_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos))
    refine ⟨γ θ, hθ_mem, Dynamics.rotMatX_mem_specialOrthogonalGroup θ, ?_, ?_⟩
    · intro heq
      have h11 : Dynamics.rotMatX θ 1 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 :=
        congrFun (congrFun heq 1) 1
      simp only [Dynamics.rotMatX_apply, Matrix.one_apply_eq] at h11
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_pos_of_pos hsin_pos]
    · intro heq
      have h0 := congrFun heq 0
      simp [γ] at h0
      linarith

end ConcreteWitness

end

end Papers.arxiv_2405_20502
