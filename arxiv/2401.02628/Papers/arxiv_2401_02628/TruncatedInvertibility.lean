module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.NonlocalNonlinearity

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Invertibility of the Finite-Dimensional Galerkin-Truncated Linearized Operator

This module formalizes the finite-dimensional Galerkin-truncated linearized plate operator
$\mathcal{L}_N(\varepsilon,\omega,u) : H_N \to_L H_N$ and constructs its bounded inverse
$\mathcal{L}_N^{-1}(\varepsilon,\omega,u) : H_N \to_L H_N$ with uniform $O(\delta^{-1})$ norm
bound (`arXiv:2401.02628v3`, Section 4.1, `Corollary 4.3`, lines 849–864).

Using the uniform $O(\delta^{-1})$ anisotropic smoothing of $\mathcal{L}_{\varepsilon,\omega}^{-1}$
from `ConstantCoeffInverse` (`constBeamInvAniso`, `norm_constBeamInvAniso_le`), the truncated
operator factors as
$$\mathcal{L}_N(\varepsilon,\omega,u) = (\mathrm{Id} + T_N)\,
  \mathcal{L}_{\varepsilon,\omega}|_{H_N},
  \qquad T_N y := \varepsilon^{2p}\,\alpha\,\mathcal{P}_N\,
  \mathrm{D}F(u)[\mathcal{L}_{\varepsilon,\omega}^{-1} y],$$
with $\|T_N\| \le C_{\mathrm{trunc}}(\nu,d,s,\lambda,\mu,\alpha)\,\delta^{2p-1}\,\|u\|_{\rho',s+4}^2
\le 1/2$ for $C_{\mathrm{trunc}}\,\delta^{2p-1}\,\|u\|_{\rho',s+4}^2 \le 1/2$, avoiding any
small-divisor strip loss at finite truncation level $N$.

## Main declarations

- `galerkinProjSubspace`, `galerkinUpgradeSubspace`: continuous linear Galerkin projection onto
  `galerkinSubspace ν d ρ s N` and finite-mode regularity upgrade from `galerkinSubspace ν d ρ s N`.
- `constBeamOpSubspace`, `constBeamInvSubspace`: restrictions of $\mathcal{L}_{\varepsilon,\omega}$
  and $\mathcal{L}_{\varepsilon,\omega}^{-1}$ to `galerkinSubspace ν d ρ s N`, with exact
  two-sided inverse identities (`constBeamOpSubspace_constBeamInvSubspace`,
  `constBeamInvSubspace_constBeamOpSubspace`) and $O(\delta^{-1})$ norm bound
  (`norm_constBeamInvSubspace_le`).
- `neumannOneAddInv`, `norm_neumannOneAddInv_le`, `neumannOneAddInv_mul_self`,
  `self_mul_neumannOneAddInv`: Neumann-series inverse $(\mathrm{Id} + T)^{-1}$ on a complete
  real normed space when $\|T\| \le 1/2$.
- `truncLinearizedOp`, `truncLinearizedOp_apply`: the Galerkin-truncated linearized operator
  $\mathcal{L}_N(\varepsilon,\omega,u) h = \mathcal{L}_{\varepsilon,\omega} h +
  \varepsilon^{2p}\alpha \mathcal{P}_N(\mathrm{D}F(u)[h])$.
- `truncPerturbConst`, `truncPerturbOp`, `truncLinearizedOp_eq_comp`, `norm_truncPerturbOp_le`,
  `opNorm_truncPerturbOp_le`: the Neumann perturbation $T_N$ and its
  $O(\delta^{2p-1}\|u\|^2)$ bound independent of $N$.
- `invTruncLinearizedOp`, `norm_invTruncLinearizedOp_le`, `opNorm_invTruncLinearizedOp_le`,
  `truncLinearizedOp_invTruncLinearizedOp`, `invTruncLinearizedOp_truncLinearizedOp`: exact
  two-sided bounded inverse $\mathcal{L}_N^{-1}(\varepsilon,\omega,u) : H_N \to_L H_N$ with
  norm bound $\|\mathcal{L}_N^{-1}(\varepsilon,\omega,u) g\|_{\rho',s} \le
  2 K_0(\lambda,\mu)\,\delta^{-1}\,\|g\|_{\rho',s}$.

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 4.1, lines 849–864):
- Line 851 ($\mathcal{L}_{n+1}(\varepsilon,\omega,u_n) h_{n+1} := \mathcal{L}_{\varepsilon,\omega}
  h_{n+1} + \varepsilon^{2p}\alpha\,\mathcal{P}_{n+1}(\mathrm{D}F(u_n)[h_{n+1}])$):
  `truncLinearizedOp`, `truncLinearizedOp_apply`.
- Lines 854–864 (`Corollary 4.3`, $\|\mathcal{L}_{n+1}^{-1}(\varepsilon,
  \omega,u_n) h_{n+1}\|_{\rho_{n+1},s} \le K_1 \delta^{-1} \|h_{n+1}\|_{\rho_{n+1},s}$):
  `invTruncLinearizedOp`, `norm_invTruncLinearizedOp_le`, `opNorm_invTruncLinearizedOp_le`,
  `truncLinearizedOp_invTruncLinearizedOp`, `invTruncLinearizedOp_truncLinearizedOp`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — Galerkin subspace operators and constant-coefficient inverses -/

section GalerkinSubspaceOperators

/-- Continuous linear Galerkin projector $\mathcal{P}_N : \widetilde{H}^{\rho,s}_0 \to_L H_N$ onto
the closed finite-mode subspace `galerkinSubspace ν d ρ s N`. -/
noncomputable def galerkinProjSubspace (ν d : ℕ) (ρ s N : ℝ) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] galerkinSubspace ν d ρ s N :=
  (galerkinProj ν d ρ s N).codRestrict (galerkinSubspace ν d ρ s N)
    fun u ↦ isGalerkinSupported_galerkinProj u

lemma galerkinProjSubspace_def (ν d : ℕ) (ρ s N : ℝ) :
    galerkinProjSubspace ν d ρ s N =
      (galerkinProj ν d ρ s N).codRestrict (galerkinSubspace ν d ρ s N)
        fun u ↦ isGalerkinSupported_galerkinProj u := by rfl

lemma galerkinProjSubspace_apply (ν d : ℕ) (ρ s N : ℝ) (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinProjSubspace ν d ρ s N u =
      ⟨galerkinProj ν d ρ s N u, isGalerkinSupported_galerkinProj u⟩ := by rfl

/-- Coercion of `galerkinProjSubspace` to `BeamZeroMeanSpace` equals `galerkinProj`. -/
@[simp, grind =]
lemma coe_galerkinProjSubspace (ν d : ℕ) (ρ s N : ℝ) (u : BeamZeroMeanSpace ν d ρ s) :
    (galerkinProjSubspace ν d ρ s N u : BeamZeroMeanSpace ν d ρ s) =
      galerkinProj ν d ρ s N u := by rfl

/-- `galerkinProjSubspace` fixes elements already belonging to `galerkinSubspace ν d ρ s N`. -/
@[simp]
theorem galerkinProjSubspace_coe (ν d : ℕ) (ρ s N : ℝ) (h : galerkinSubspace ν d ρ s N) :
    galerkinProjSubspace ν d ρ s N h.1 = h :=
  Subtype.ext (galerkinProj_eq_self_of_isGalerkinSupported h.2)

/-- `galerkinProjSubspace` is norm-nonincreasing. -/
theorem norm_galerkinProjSubspace_le (ν d : ℕ) (ρ s N : ℝ) (u : BeamZeroMeanSpace ν d ρ s) :
    ‖galerkinProjSubspace ν d ρ s N u‖ ≤ ‖u‖ :=
  norm_galerkinProj_le u

/-- Operator norm bound $\|\mathcal{P}_N\|_{H^{\rho,s}_0 \to H_N} \le 1$. -/
theorem opNorm_galerkinProjSubspace_le (ν d : ℕ) (ρ s N : ℝ) :
    ‖galerkinProjSubspace ν d ρ s N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_galerkinProjSubspace_le ν d ρ s N u

/-- Continuous linear finite-mode regularity upgrade
$H_N \to_L \widetilde{H}^{\rho, s + s_{\mathrm{add}}}_0$ for $s_{\mathrm{add}} \ge 0$. -/
noncomputable def galerkinUpgradeSubspace (ν d : ℕ) (ρ s s_add N : ℝ) (hs_add : 0 ≤ s_add) :
    galerkinSubspace ν d ρ s N →L[ℝ] BeamZeroMeanSpace ν d ρ (s + s_add) :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦ galerkinUpgrade (ρ' := ρ) (s' := s + s_add) h.1 h.2
       map_add' := fun _ _ ↦ by ext p; rfl
       map_smul' := fun _ _ ↦ by ext p; rfl } :
      galerkinSubspace ν d ρ s N →ₗ[ℝ] BeamZeroMeanSpace ν d ρ (s + s_add))
    (max 1 N ^ s_add) fun h ↦ by
      have hvM : IsGalerkinSupported (max 1 N) h.1 := h.2.mono (le_max_right 1 N)
      have h0 := norm_galerkinUpgrade_le (ρ := ρ) (ρ_add := 0) le_rfl hs_add
        (le_max_left 1 N) h.1 hvM
      have heq : galerkinUpgrade (ρ' := ρ) (s' := s + s_add) h.1 h.2 =
          inclusionZeroMean (add_zero ρ).ge le_rfl
            (galerkinUpgrade (ρ' := ρ + 0) (s' := s + s_add) h.1 hvM) := by ext p; rfl
      change ‖galerkinUpgrade (ρ' := ρ) (s' := s + s_add) h.1 h.2‖ ≤ max 1 N ^ s_add * ‖h‖
      rw [heq]
      exact (norm_inclusionZeroMean_le _ _ _).trans (by simpa using h0)

/-- Evaluation of `galerkinUpgradeSubspace` equals `galerkinUpgrade`. -/
@[simp, grind =]
lemma galerkinUpgradeSubspace_apply (ν d : ℕ) (ρ s s_add N : ℝ) (hs_add : 0 ≤ s_add)
    (h : galerkinSubspace ν d ρ s N) :
    galerkinUpgradeSubspace ν d ρ s s_add N hs_add h =
      galerkinUpgrade (ρ' := ρ) (s' := s + s_add) h.1 h.2 := by rfl

/-- Restriction of $\mathcal{L}_{\varepsilon,\omega}$ to the Galerkin subspace
`galerkinSubspace ν d ρ s N`. -/
noncomputable def constBeamOpSubspace {ν d : ℕ} {ρ s : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (N : ℝ) :
    galerkinSubspace ν d ρ s N →L[ℝ] galerkinSubspace ν d ρ s N :=
  ((constBeamOp (ν := ν) (d := d) (ρ := ρ) (s := s) lam mu ε ω).comp
    (galerkinUpgradeSubspace ν d ρ s 4 N (by norm_num))).codRestrict
    (galerkinSubspace ν d ρ s N) fun h ↦ by
      rw [ContinuousLinearMap.comp_apply, galerkinUpgradeSubspace_apply]
      exact (mem_galerkinSubspace_iff.mp h.2).constBeamOp lam mu ε ω

/-- Coercion of `constBeamOpSubspace` to `BeamZeroMeanSpace`. -/
@[simp, grind =]
lemma coe_constBeamOpSubspace {ν d : ℕ} {ρ s : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (N : ℝ) (h : galerkinSubspace ν d ρ s N) :
    (constBeamOpSubspace lam mu ε ω N h : BeamZeroMeanSpace ν d ρ s) =
      constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) h.1 h.2) := by rfl

/-- Restriction of $\mathcal{L}_{\varepsilon,\omega}^{-1}$ to the Galerkin subspace
`galerkinSubspace ν d ρ s N`. -/
noncomputable def constBeamInvSubspace {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) :
    galerkinSubspace ν d ρ s N →L[ℝ] galerkinSubspace ν d ρ s N :=
  ((constBeamInv (ν := ν) (d := d) (ρ := ρ) (s := s)
      lam mu ε ω hlam hmu hδ hδ4 hε).comp
    (galerkinSubspace ν d ρ s N).subtypeL).codRestrict
    (galerkinSubspace ν d ρ s N)
    fun h ↦ (mem_galerkinSubspace_iff.mp h.2).constBeamInv lam mu ε ω hlam hmu hδ hδ4 hε

lemma constBeamInvSubspace_def {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) :
    constBeamInvSubspace (ν := ν) (d := d) (ρ := ρ) (s := s)
        lam mu ε ω hlam hmu hδ hδ4 hε N =
      ((constBeamInv (ν := ν) (d := d) (ρ := ρ) (s := s)
          lam mu ε ω hlam hmu hδ hδ4 hε).comp
        (galerkinSubspace ν d ρ s N).subtypeL).codRestrict
        (galerkinSubspace ν d ρ s N)
        fun h ↦ (mem_galerkinSubspace_iff.mp h.2).constBeamInv
          lam mu ε ω hlam hmu hδ hδ4 hε := by rfl

/-- Coercion of `constBeamInvSubspace` to `BeamZeroMeanSpace`. -/
@[simp, grind =]
lemma coe_constBeamInvSubspace {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) (g : galerkinSubspace ν d ρ s N) :
    (constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N g : BeamZeroMeanSpace ν d ρ s) =
      constBeamInv lam mu ε ω hlam hmu hδ hδ4 hε g.1 := by rfl

/-- Exact right-inverse identity
$\mathcal{L}_{\varepsilon,\omega}(\mathcal{L}_{\varepsilon,\omega}^{-1} g) = g$ on
`galerkinSubspace ν d ρ s N`. -/
@[simp]
theorem constBeamOpSubspace_constBeamInvSubspace {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) (g : galerkinSubspace ν d ρ s N) :
    constBeamOpSubspace lam mu ε ω N
        (constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N g) = g :=
  Subtype.ext
    (constBeamOp_galerkinUpgrade_constBeamInv lam mu ε ω hlam hmu hδ hδ4 hε g.1 g.2)

/-- Exact left-inverse identity
$\mathcal{L}_{\varepsilon,\omega}^{-1}(\mathcal{L}_{\varepsilon,\omega} h) = h$ on
`galerkinSubspace ν d ρ s N`. -/
@[simp]
theorem constBeamInvSubspace_constBeamOpSubspace {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) (h : galerkinSubspace ν d ρ s N) :
    constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N
        (constBeamOpSubspace lam mu ε ω N h) = h :=
  Subtype.ext
    (constBeamInv_constBeamOp_galerkinUpgrade lam mu ε ω hlam hmu hδ hδ4 hε h.1 h.2)

/-- Uniform $O(\delta^{-1})$ norm bound
$\|\mathcal{L}_{\varepsilon,\omega}^{-1} g\|_{\rho,s} \le K_0(\lambda,\mu)\,\delta^{-1}\,
\|g\|_{\rho,s}$ on `galerkinSubspace ν d ρ s N`. -/
theorem norm_constBeamInvSubspace_le {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (N : ℝ) (g : galerkinSubspace ν d ρ s N) :
    ‖constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N g‖ ≤
      beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ :=
  norm_constBeamInv_le lam mu ε ω hlam hmu hδ hδ4 hε g.1

end GalerkinSubspaceOperators

/-! ### Part 2 — Banach algebra Neumann-series inverse -/

section NeumannInverse

private noncomputable def clmCompLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    ({ toFun := fun X ↦ T.comp X
       map_add' := fun _ _ ↦ by ext x; simp
       map_smul' := fun _ _ ↦ by ext x; simp } :
      (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E))
    ‖T‖
    (fun X ↦ ContinuousLinearMap.opNorm_comp_le T X)

private noncomputable def clmCompRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    ({ toFun := fun X ↦ X.comp T
       map_add' := fun X Y ↦ ContinuousLinearMap.add_comp X Y T
       map_smul' := fun r X ↦ ContinuousLinearMap.smul_comp r X T } :
      (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E))
    ‖T‖
    (fun X ↦ (ContinuousLinearMap.opNorm_comp_le X T).trans_eq (mul_comm _ _))

/-- Neumann series inverse $(\mathrm{Id} + T)^{-1} = \sum_{n=0}^\infty (-1)^n T^n$ on a complete
real normed space when $\|T\| \le 1/2$. -/
noncomputable def neumannOneAddInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)

lemma neumannOneAddInv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) :
    neumannOneAddInv T = ∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n) := by rfl

private lemma norm_neg_one_pow_smul_op_pow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r) (hT : ‖T‖ ≤ r) (n : ℕ) :
    ‖((-1 : ℝ) ^ n) • (T ^ n)‖ ≤ r ^ n := by
  rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hT (norm_nonneg _) (pow_nonneg hr n))

/-- Operator norm bound $\|(\mathrm{Id} + T)^{-1}\| \le 2$ for `neumannOneAddInv T` when
$\|T\| \le 1/2$. -/
theorem norm_neumannOneAddInv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1 / 2) :
    ‖neumannOneAddInv T‖ ≤ 2 := by
  rw [neumannOneAddInv_def]
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((-1 : ℝ) ^ n) • (T ^ n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_neg_one_pow_smul_op_pow_le T (by positivity) hT) summable_geometric_two
  calc ‖∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)‖
      ≤ ∑' n : ℕ, ‖((-1 : ℝ) ^ n) • (T ^ n)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        Summable.tsum_le_tsum (norm_neg_one_pow_smul_op_pow_le T (by positivity) hT)
          hnorm_sum summable_geometric_two
    _ = 2 := tsum_geometric_two

/-- Left-inverse identity $(\mathrm{Id} + T)^{-1} \circ (\mathrm{Id} + T) = \mathrm{Id}$ for
`neumannOneAddInv T` on a complete real normed space when $\|T\| \le 1/2$. -/
theorem neumannOneAddInv_mul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1 / 2) :
    neumannOneAddInv T * (ContinuousLinearMap.id ℝ E + T) = ContinuousLinearMap.id ℝ E := by
  rw [neumannOneAddInv_def]
  have hsum : Summable fun n : ℕ ↦ ((-1 : ℝ) ^ n) • (T ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      summable_geometric_two (norm_neg_one_pow_smul_op_pow_le T (by positivity) hT)
  have hmulR : (clmCompRight T) (∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)) =
      (∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)) * T := rfl
  rw [mul_add, ← hmulR, (clmCompRight T).map_tsum hsum]
  change (∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)) * 1 +
      (∑' n : ℕ, (clmCompRight T) (((-1 : ℝ) ^ n) • (T ^ n))) =
    ContinuousLinearMap.id ℝ E
  rw [mul_one, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul]
  have hshift : Summable fun n : ℕ ↦ ((-1 : ℝ) ^ (n + 1)) • (T ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hshiftR : Summable fun n : ℕ ↦ (clmCompRight T) (((-1 : ℝ) ^ n) • (T ^ n)) :=
    (clmCompRight T).summable hsum
  rw [add_assoc, ← hshift.tsum_add hshiftR]
  have hzero : (∑' n : ℕ, (((-1 : ℝ) ^ (n + 1)) • (T ^ (n + 1)) +
      (clmCompRight T) (((-1 : ℝ) ^ n) • (T ^ n)))) = 0 := by
    convert tsum_zero with n
    change ((-1 : ℝ) ^ (n + 1)) • (T ^ (n + 1)) + (((-1 : ℝ) ^ n) • (T ^ n)) * T = 0
    rw [pow_succ' (-1 : ℝ) n, mul_smul, neg_one_smul, smul_mul_assoc, ← pow_succ T n,
      neg_add_cancel]
  rw [hzero, add_zero]
  ext x
  simp

/-- Right-inverse identity $(\mathrm{Id} + T) \circ (\mathrm{Id} + T)^{-1} = \mathrm{Id}$ for
`neumannOneAddInv T` on a complete real normed space when $\|T\| \le 1/2$. -/
theorem self_mul_neumannOneAddInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1 / 2) :
    (ContinuousLinearMap.id ℝ E + T) * neumannOneAddInv T = ContinuousLinearMap.id ℝ E := by
  have hsum : Summable fun n : ℕ ↦ ((-1 : ℝ) ^ n) • (T ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      summable_geometric_two (norm_neg_one_pow_smul_op_pow_le T (by positivity) hT)
  have hcomm : T * neumannOneAddInv T = neumannOneAddInv T * T := by
    rw [neumannOneAddInv_def]
    change (clmCompLeft T) (∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n)) =
      (clmCompRight T) (∑' n : ℕ, ((-1 : ℝ) ^ n) • (T ^ n))
    rw [(clmCompLeft T).map_tsum hsum, (clmCompRight T).map_tsum hsum]
    congr 1; ext n x
    simp only [clmCompLeft, clmCompRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.comp_apply, smul_apply]
    rw [T.map_smul]
    congr 1
    change (T * T ^ n) x = (T ^ n * T) x
    rw [← pow_succ', ← pow_succ]
  calc (ContinuousLinearMap.id ℝ E + T) * neumannOneAddInv T
      = neumannOneAddInv T + T * neumannOneAddInv T := by ext x; simp [add_mul]
    _ = neumannOneAddInv T + neumannOneAddInv T * T := by rw [hcomm]
    _ = neumannOneAddInv T * (ContinuousLinearMap.id ℝ E + T) := by ext x; simp [mul_add]
    _ = ContinuousLinearMap.id ℝ E := neumannOneAddInv_mul_self T hT

end NeumannInverse

/-! ### Part 3 — Truncated linearized operator $\mathcal{L}_N(\varepsilon,\omega,u)$ -/

section TruncatedLinearizedOperator

/-- Finite-dimensional Galerkin-truncated linearized plate operator
$\mathcal{L}_N(\varepsilon,\omega,u) : H_N \to_L H_N$ given by
$\mathcal{L}_N(\varepsilon,\omega,u) h = \mathcal{L}_{\varepsilon,\omega} h +
\varepsilon^{2p} \alpha \mathcal{P}_N(\mathrm{D}F(u)[h])$ (`main.tex` line 851). -/
noncomputable def truncLinearizedOp {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    galerkinSubspace ν d ρ' s N →L[ℝ] galerkinSubspace ν d ρ' s N :=
  constBeamOpSubspace lam mu ε ω N +
    (ε ^ (2 * p) * α) •
      ((galerkinProjSubspace ν d ρ' s N).comp
        ((beamNonlinDeriv hρ' hs lam ω u).comp
          (galerkinUpgradeSubspace ν d ρ' s 4 N (by norm_num))))

lemma truncLinearizedOp_def {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    truncLinearizedOp hρ' hs lam mu α p ε ω u N =
      constBeamOpSubspace lam mu ε ω N +
        (ε ^ (2 * p) * α) •
          ((galerkinProjSubspace ν d ρ' s N).comp
            ((beamNonlinDeriv hρ' hs lam ω u).comp
              (galerkinUpgradeSubspace ν d ρ' s 4 N (by norm_num)))) := by rfl

/-- Explicit expansion of `truncLinearizedOp` into the constant-coefficient diagonal operator
$\mathcal{L}_{\varepsilon,\omega} h$ and the projected Fréchet derivative
$\varepsilon^{2p} \alpha \mathcal{P}_N(\mathrm{D}F(u)[h])$ (`main.tex` line 851). -/
theorem truncLinearizedOp_apply {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ)
    (h : galerkinSubspace ν d ρ' s N) :
    (truncLinearizedOp hρ' hs lam mu α p ε ω u N h).1 =
      constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ') (s' := s + 4) h.1 h.2) +
        (ε ^ (2 * p) * α) •
          galerkinProj ν d ρ' s N
            (beamNonlinDeriv hρ' hs lam ω u
              (galerkinUpgrade (ρ' := ρ') (s' := s + 4) h.1 h.2)) := by
  rw [truncLinearizedOp_def]
  rfl

end TruncatedLinearizedOperator

/-! ### Part 4 — Neumann-series invertibility of $\mathcal{L}_N(\varepsilon,\omega,u)$ -/

section TruncatedInvertibility

/-- Explicit smallness constant
$C_{\mathrm{trunc}}(\nu,d,s,\lambda,\mu,\alpha) = \alpha\,C_{\mathrm{nl}}(\nu,d,s,\lambda)\,
K_{\mathrm{aniso}}(\lambda,\mu)$ governing the Neumann perturbation of
$\mathcal{L}_N(\varepsilon,\omega,u)$. -/
noncomputable def truncPerturbConst (ν d : ℕ) (s lam mu α : ℝ) : ℝ :=
  α * beamNonlinConst ν d s lam * beamAnisoInvConst lam mu

lemma truncPerturbConst_def (ν d : ℕ) (s lam mu α : ℝ) :
    truncPerturbConst ν d s lam mu α =
      α * beamNonlinConst ν d s lam * beamAnisoInvConst lam mu := by rfl

/-- Strict positivity of `truncPerturbConst` for $s > \nu/2$, $\lambda > 0$, $\mu \ge 0$, and
$\alpha > 0$. -/
theorem truncPerturbConst_pos {ν d : ℕ} {s lam mu α : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) :
    0 < truncPerturbConst ν d s lam mu α := by
  rw [truncPerturbConst_def]
  exact mul_pos (mul_pos hα (beamNonlinConst_pos d hs lam)) (beamAnisoInvConst_pos hlam hmu)

/-- Right-preconditioned Neumann perturbation operator
$T_N y = \varepsilon^{2p}\,\alpha\,\mathcal{P}_N\,\mathrm{D}F(u)
[\mathcal{L}_{\varepsilon,\omega}^{-1} y]$ on `galerkinSubspace ν d ρ' s N`. -/
noncomputable def truncPerturbOp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    galerkinSubspace ν d ρ' s N →L[ℝ] galerkinSubspace ν d ρ' s N :=
  (ε ^ (2 * p) * α) •
    ((galerkinProjSubspace ν d ρ' s N).comp
      ((beamNonlinDerivAniso hρ' hs lam ω u).comp
        ((constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε).comp
          (galerkinSubspace ν d ρ' s N).subtypeL)))

lemma truncPerturbOp_def {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N =
      (ε ^ (2 * p) * α) •
        ((galerkinProjSubspace ν d ρ' s N).comp
          ((beamNonlinDerivAniso hρ' hs lam ω u).comp
            ((constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε).comp
              (galerkinSubspace ν d ρ' s N).subtypeL))) := by rfl

lemma truncPerturbOp_apply {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ)
    (y : galerkinSubspace ν d ρ' s N) :
    truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N y =
      (ε ^ (2 * p) * α) •
        galerkinProjSubspace ν d ρ' s N
          (beamNonlinDerivAniso hρ' hs lam ω u
            (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε y.1)) := by rfl

@[simp, grind =]
lemma coe_truncPerturbOp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ)
    (y : galerkinSubspace ν d ρ' s N) :
    (truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N y :
        BeamZeroMeanSpace ν d ρ' s) =
      (ε ^ (2 * p) * α) •
        galerkinProj ν d ρ' s N
          (beamNonlinDerivAniso hρ' hs lam ω u
            (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε y.1)) := by rfl

private lemma beamNonlinDerivAniso_eq_of_anisoToZeroMean {ν d : ℕ} {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u h4 : BeamZeroMeanSpace ν d ρ (s + 4)) (a : BeamAnisoSpace ν d ω ρ s)
    (ha : anisoToZeroMean a = inclusionZeroMean le_rfl (by linarith) h4) :
    beamNonlinDerivAniso hρ hs lam ω u a = beamNonlinDeriv hρ hs lam ω u h4 := by
  have hcoeff : ∀ p, a.coeff p = h4.coeff p := fun p ↦ by
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff p) ha
    simpa using h1
  have hlap : anisoLap a = spatialLapZeroMean (inclusionZeroMean le_rfl (by linarith) h4) := by
    ext p; simp [hcoeff p]
  have hom : anisoOmegaDeriv a =
      omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h4) := by
    ext p; simp [hcoeff p]
  have h4_eq :
      inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h4 =
        inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h4) := by
    ext p; simp
  have hom_h4 :
      omegaDerivZeroMean (ρ := ρ) (s := s) ω
          (inclusionZeroMean le_rfl (by linarith)
            (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h4)) =
        omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h4) := by
    ext p; simp
  have henergy :
      energyInnerAngleAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) a =
        energyInnerAngleOne hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h4) := by
    rw [h4_eq, energyInnerAngleOne_eq_energyInnerAngle, energyInnerAngleAniso_apply,
      energyInnerAngle_def, hlap, hom]
    have hlap_u :
        spatialLapZeroMean (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u) =
          spatialLapZeroMean (inclusionZeroMean le_rfl (by linarith) u) := by
      ext p; simp
    have hom_u :
        omegaDerivZeroMean (ρ := ρ) (s := s) ω
            (inclusionZeroMean le_rfl (by linarith)
              (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u)) =
          omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u) := by
      ext p; simp
    rw [hlap_u, hom_u, hom_h4]
  rw [beamNonlinDerivAniso_apply, beamNonlinDeriv_apply, beamRemainderOpAniso_apply,
    beamRemainderOp_apply, henergy, hom]

/-- Factorization $\mathcal{L}_N(\varepsilon,\omega,u) = (\mathrm{Id} + T_N) \circ
\mathcal{L}_{\varepsilon,\omega}|_{H_N}$ on `galerkinSubspace ν d ρ' s N`. -/
theorem truncLinearizedOp_eq_comp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    truncLinearizedOp hρ' hs lam mu α p ε ω u N =
      (ContinuousLinearMap.id ℝ (galerkinSubspace ν d ρ' s N) +
        truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N).comp
        (constBeamOpSubspace lam mu ε ω N) := by
  ext h q
  rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    Submodule.coe_add, BeamZeroMeanSpace.coeff_add, truncLinearizedOp_apply,
    BeamZeroMeanSpace.coeff_add]
  congr 1
  simp only [coe_truncPerturbOp, coe_constBeamOpSubspace, BeamZeroMeanSpace.coeff_smul]
  have ha :
      anisoToZeroMean (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε
          (constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ') (s' := s + 4) h.1 h.2))) =
        inclusionZeroMean le_rfl (by linarith)
          (galerkinUpgrade (ρ' := ρ') (s' := s + 4) h.1 h.2) := by
    rw [anisoToZeroMean_constBeamInvAniso, constBeamInv_constBeamOp]
  rw [beamNonlinDerivAniso_eq_of_anisoToZeroMean hρ' hs lam ω u
    (galerkinUpgrade (ρ' := ρ') (s' := s + 4) h.1 h.2) _ ha]

/-- Uniform $N$-independent estimate $\|T_N y\|_{\rho',s} \le
C_{\mathrm{trunc}}(\nu,d,s,\lambda,\mu,\alpha)\,\delta^{2p-1}\,\|u\|_{\rho',s+4}^2\,
\|y\|_{\rho',s}$. -/
theorem norm_truncPerturbOp_le {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) (y : galerkinSubspace ν d ρ' s N) :
    ‖truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N y‖ ≤
      truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 * ‖y‖ := by
  let a := constBeamInvAniso lam mu ε ω hlam hmu hδ hδ4 hε y.1
  have ha_norm : ‖a‖ ≤ beamAnisoInvConst lam mu * δ⁻¹ * ‖y‖ :=
    norm_constBeamInvAniso_le lam mu ε ω hlam hmu hδ hδ4 hε y.1
  have hderiv : ‖beamNonlinDerivAniso hρ' hs lam ω u a‖ ≤
      beamNonlinConst ν d s lam * ‖u‖ ^ 2 * (beamAnisoInvConst lam mu * δ⁻¹ * ‖y‖) :=
    (norm_beamNonlinDerivAniso_le hρ' hs lam hω u a).trans
      (mul_le_mul_of_nonneg_left ha_norm
        (mul_nonneg (beamNonlinConst_pos d hs lam).le (sq_nonneg _)))
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hε_nonneg : 0 ≤ ε ^ (2 * p) * α := mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le
  have hp_pos : 0 ≤ 2 * p := by linarith
  have hε_rpow : ε ^ (2 * p) ≤ δ ^ (2 * p - 1) * δ := by
    calc ε ^ (2 * p)
        ≤ δ ^ (2 * p) :=
          Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) hp_pos
      _ = δ ^ ((2 * p - 1) + 1) := congrArg (δ ^ ·) (by ring)
      _ = δ ^ (2 * p - 1) * δ := by rw [Real.rpow_add hδ, Real.rpow_one]
  have hproj : ‖truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N y‖ ≤
      (ε ^ (2 * p) * α) * ‖beamNonlinDerivAniso hρ' hs lam ω u a‖ := by
    rw [truncPerturbOp_apply, norm_smul, Real.norm_of_nonneg hε_nonneg]
    exact mul_le_mul_of_nonneg_left
      (norm_galerkinProjSubspace_le ν d ρ' s N _) hε_nonneg
  calc ‖truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N y‖
      ≤ (ε ^ (2 * p) * α) * ‖beamNonlinDerivAniso hρ' hs lam ω u a‖ := hproj
    _ ≤ (δ ^ (2 * p - 1) * δ * α) *
          (beamNonlinConst ν d s lam * ‖u‖ ^ 2 * (beamAnisoInvConst lam mu * δ⁻¹ * ‖y‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hε_rpow hα.le) hderiv (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hδ.le) hα.le)
    _ = truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 * ‖y‖ * (δ * δ⁻¹) := by
        rw [truncPerturbConst_def]; ring
    _ = truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 * ‖y‖ := by
        rw [mul_inv_cancel₀ hδ.ne', mul_one]

/-- Operator norm bound $\|T_N\| \le
C_{\mathrm{trunc}}(\nu,d,s,\lambda,\mu,\alpha)\,\delta^{2p-1}\,\|u\|_{\rho',s+4}^2$ on
`galerkinSubspace ν d ρ' s N`. -/
theorem opNorm_truncPerturbOp_le {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    ‖truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N‖ ≤
      truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (truncPerturbConst_pos hs hlam hmu hα).le
      (Real.rpow_nonneg hδ.le _)) (sq_nonneg _))
    fun y ↦ norm_truncPerturbOp_le hρ' hs lam mu α p ε hlam hmu hα hp hδ hδ4 hε hω u N y

/-- Helper deriving the operator smallness condition
$C_{\mathrm{trunc}}\,\delta^{2p-1}\,\|u\|^2 \le 1/2$ from $\|u\| \le 1$ and
$C_{\mathrm{trunc}}\,\delta^{2p-1} \le 1/2$. -/
lemma truncPerturb_small_of_norm_le_one {ν d : ℕ} {ρ' s δ : ℝ}
    (hs : (ν : ℝ) / 2 < s) {lam mu α p : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hα : 0 < α) (hδ : 0 < δ) {u : BeamZeroMeanSpace ν d ρ' (s + 4)} (hu : ‖u‖ ≤ 1)
    (hsmall : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) ≤ 1 / 2) :
    truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 ≤ 1 / 2 := by
  have hc : 0 ≤ truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) :=
    mul_nonneg (truncPerturbConst_pos hs hlam hmu hα).le (Real.rpow_nonneg hδ.le _)
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  exact (mul_le_of_le_one_right hc hu2).trans hsmall

/-- Bounded inverse $\mathcal{L}_N^{-1}(\varepsilon,\omega,u) =
\mathcal{L}_{\varepsilon,\omega}|_{H_N}^{-1} \circ (\mathrm{Id} + T_N)^{-1} : H_N \to_L H_N$
(`Corollary 4.3`, lines 854–864). -/
noncomputable def invTruncLinearizedOp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    galerkinSubspace ν d ρ' s N →L[ℝ] galerkinSubspace ν d ρ' s N :=
  (constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N).comp
    (neumannOneAddInv (truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N))

lemma invTruncLinearizedOp_def {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ) :
    invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N =
      (constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N).comp
        (neumannOneAddInv (truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N)) := by
  rfl

lemma invTruncLinearizedOp_apply {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ' (s + 4)) (N : ℝ)
    (g : galerkinSubspace ν d ρ' s N) :
    invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N g =
      constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N
        (neumannOneAddInv
          (truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N) g) := by rfl

/-- Uniform $O(\delta^{-1})$ norm bound
$\|\mathcal{L}_N^{-1}(\varepsilon,\omega,u) g\|_{\rho',s} \le
2 K_0(\lambda,\mu) \delta^{-1} \|g\|_{\rho',s}$ (`Corollary 4.3`,
line 857). -/
theorem norm_invTruncLinearizedOp_le {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4))
    (hsmall : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 ≤ 1 / 2)
    (N : ℝ) (g : galerkinSubspace ν d ρ' s N) :
    ‖invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N g‖ ≤
      2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ := by
  let T := truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N
  have hT : ‖T‖ ≤ 1 / 2 :=
    (opNorm_truncPerturbOp_le hρ' hs lam mu α p ε hlam hmu hα hp hδ hδ4 hε hω u N).trans hsmall
  have hneu : ‖neumannOneAddInv T g‖ ≤ 2 * ‖g‖ :=
    (neumannOneAddInv T).le_of_opNorm_le (norm_neumannOneAddInv_le T hT) g
  have hinv := norm_constBeamInvSubspace_le lam mu ε ω hlam hmu hδ hδ4 hε N (neumannOneAddInv T g)
  rw [invTruncLinearizedOp_apply]
  calc ‖constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N (neumannOneAddInv T g)‖
      ≤ beamDiagInvConst lam mu * δ⁻¹ * ‖neumannOneAddInv T g‖ := hinv
    _ ≤ beamDiagInvConst lam mu * δ⁻¹ * (2 * ‖g‖) :=
        mul_le_mul_of_nonneg_left hneu
          (mul_nonneg (beamDiagInvConst_pos hlam hmu).le (inv_nonneg.mpr hδ.le))
    _ = 2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ := by ring

/-- Operator norm bound $\|\mathcal{L}_N^{-1}(\varepsilon,\omega,u)\| \le
2 K_0(\lambda,\mu)\,\delta^{-1}$ on `galerkinSubspace ν d ρ' s N`. -/
theorem opNorm_invTruncLinearizedOp_le {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4))
    (hsmall : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 ≤ 1 / 2)
    (N : ℝ) :
    ‖invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N‖ ≤
      2 * beamDiagInvConst lam mu * δ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg zero_le_two (beamDiagInvConst_pos hlam hmu).le)
      (inv_nonneg.mpr hδ.le))
    fun g ↦ norm_invTruncLinearizedOp_le
      hρ' hs lam mu α p ε hlam hmu hα hp hδ hδ4 hε hω u hsmall N g

/-- Exact right-inverse identity $\mathcal{L}_N(\varepsilon,\omega,u)
(\mathcal{L}_N^{-1}(\varepsilon,\omega,u) g) = g$ on `galerkinSubspace ν d ρ' s N`
(`Corollary 4.3`, line 855). -/
theorem truncLinearizedOp_invTruncLinearizedOp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4))
    (hsmall : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 ≤ 1 / 2)
    (N : ℝ) (g : galerkinSubspace ν d ρ' s N) :
    truncLinearizedOp hρ' hs lam mu α p ε ω u N
      (invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N g) = g := by
  let T := truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N
  have hT : ‖T‖ ≤ 1 / 2 :=
    (opNorm_truncPerturbOp_le hρ' hs lam mu α p ε hlam hmu hα hp hδ hδ4 hε hω u N).trans hsmall
  rw [truncLinearizedOp_eq_comp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N,
    invTruncLinearizedOp_apply, ContinuousLinearMap.comp_apply,
    constBeamOpSubspace_constBeamInvSubspace]
  exact congr_arg (fun L ↦ L g) (self_mul_neumannOneAddInv T hT)

/-- Exact left-inverse identity $\mathcal{L}_N^{-1}(\varepsilon,\omega,u)
(\mathcal{L}_N(\varepsilon,\omega,u) h) = h$ on `galerkinSubspace ν d ρ' s N`
(`Corollary 4.3`, line 855). -/
theorem invTruncLinearizedOp_truncLinearizedOp {ν d : ℕ} {ρ' s δ : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ' (s + 4))
    (hsmall : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) * ‖u‖ ^ 2 ≤ 1 / 2)
    (N : ℝ) (h : galerkinSubspace ν d ρ' s N) :
    invTruncLinearizedOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N
      (truncLinearizedOp hρ' hs lam mu α p ε ω u N h) = h := by
  let T := truncPerturbOp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N
  have hT : ‖T‖ ≤ 1 / 2 :=
    (opNorm_truncPerturbOp_le hρ' hs lam mu α p ε hlam hmu hα hp hδ hδ4 hε hω u N).trans hsmall
  rw [truncLinearizedOp_eq_comp hρ' hs lam mu α p ε ω hlam hmu hδ hδ4 hε u N,
    invTruncLinearizedOp_apply, ContinuousLinearMap.comp_apply]
  change constBeamInvSubspace lam mu ε ω hlam hmu hδ hδ4 hε N
    ((neumannOneAddInv T * (ContinuousLinearMap.id ℝ (galerkinSubspace ν d ρ' s N) + T))
      (constBeamOpSubspace lam mu ε ω N h)) = h
  rw [neumannOneAddInv_mul_self T hT, ContinuousLinearMap.id_apply,
    constBeamInvSubspace_constBeamOpSubspace]

end TruncatedInvertibility

end Papers.arxiv_2401_02628
