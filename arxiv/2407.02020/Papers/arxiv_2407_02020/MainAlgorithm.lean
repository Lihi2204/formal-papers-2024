module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02020.Reformulation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Decentralized Algorithm and Complexity Analysis

Formalizes Section 5.1 and Appendix B.3 of Yarmoshik, Rogozin, Kiselev, Dorin, Gasnikov, and
Kovalev, *Decentralized Optimization with Coupled Constraints* (`arXiv:2407.02020`): the Chebyshev
gossip multiplication subroutine (`multChebyshevGossip`), the augmented objective gradient
subroutine (`gradAugmentedChebyshev`), the preconditioned normal-residual Chebyshev subroutine
(`kChebSubroutine`), the main primal-dual algorithm (`mainAlgIter`), its equivalence with APAPC on
the Chebyshev-preconditioned lifted reformulation, linear convergence, and explicit gradient,
matrix-multiplication, and communication complexity bounds.

## Main declarations

* `multChebyshevGossip`, `multChebyshevGossipCommRounds`, `multChebyshevGossipCommRounds_le`,
  `multChebyshevGossip_iter_one`, `multChebyshevGossip_iter_succ_succ`,
  `multChebyshevGossip_eq_chebyshevGossipOp`, `multChebyshevGossip_mem_zeroSumSubspace`.
* `gradAugmentedChebyshev`, `gradAugmentedChebyshev_fst`, `gradAugmentedChebyshev_snd_coe`,
  `gradAugmentedChebyshev_eq_gradient`.
* `kChebSubroutine`, `kChebInnerIters`, `kChebInnerIters_le`, `kChebSubroutine_iter_one`,
  `kChebSubroutine_iter_succ_succ`, `kChebSubroutine_eq_adjoint_apply_sub`.
* `MainAlgState`, `mainAlgStep`, `mainAlgIter`, `mainAlgIter_zero`, `mainAlgIter_succ`,
  `mainAlgStep_eq_apapcStep`, `mainAlgIter_eq_apapcIter`.
* `mainAlgTau`, `mainAlgEta`, `mainAlgTheta`, `mainAlgAlpha`, `mainAlgRate`,
  `mainAlgGradCalls`, `mainAlgMatMulCalls`, `mainAlgCommRounds`, `mainAlgIter_convergence`,
  `mainAlgIter_complexity`, `exists_mainAlg_two_node_witness`.

## Source correspondence

* `\label{alg:mult_pW}`: `multChebyshevGossip`, `multChebyshevGossipCommRounds`,
  `multChebyshevGossip_iter_one`, `multChebyshevGossip_iter_succ_succ`,
  `multChebyshevGossip_eq_chebyshevGossipOp`, `multChebyshevGossip_mem_zeroSumSubspace`.
* `\label{alg:gradG}`: `gradAugmentedChebyshev`, `gradAugmentedChebyshev_fst`,
  `gradAugmentedChebyshev_snd_coe`, `gradAugmentedChebyshev_eq_gradient`.
* `\label{alg:Kcheb}`: `kChebSubroutine`, `kChebInnerIters`, `kChebSubroutine_iter_one`,
  `kChebSubroutine_iter_succ_succ`, `kChebSubroutine_eq_adjoint_apply_sub`.
* `\label{alg:main}`: `MainAlgState`, `mainAlgStep`, `mainAlgIter`, `mainAlgStep_eq_apapcStep`,
  `mainAlgIter_eq_apapcIter`.
* `\label{thm:main}`, `\label{app:thm:main}`: `mainAlgTau`, `mainAlgEta`, `mainAlgTheta`,
  `mainAlgAlpha`, `mainAlgRate`, `mainAlgGradCalls`, `mainAlgMatMulCalls`, `mainAlgCommRounds`,
  `mainAlgIter_convergence`, `mainAlgIter_complexity`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

/-! ### 1. Chebyshev Gossip Multiplication Subroutine (Algorithm 3) -/

section MultChebyshevGossip

/-- Two-term Chebyshev gossip multiplication subroutine $\mathrm{Mult}_{\widetilde{\mathbf{W}}}(y)$
computing $y - y^n$ via $n = \lceil \sqrt{\kappa_{\mathbf{W}}} \rceil$ gossip rounds. -/
noncomputable def multChebyshevGossip {n : ℕ} (m : ℕ) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) : DualNodeSpace n m :=
  y - chebyshevIterOp y (liftedGossipOp m W) 0
    (Real.sqrt μ_W) (Real.sqrt L_W) ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊

private lemma multChebyshevGossip_def_aux {n : ℕ} (m : ℕ) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) :
    multChebyshevGossip m μ_W L_W W y =
      y - chebyshevIterOp y (liftedGossipOp m W) 0
        (Real.sqrt μ_W) (Real.sqrt L_W) ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ := rfl

/-- Definitional unfolding of `multChebyshevGossip`. -/
theorem multChebyshevGossip_def {n : ℕ} (m : ℕ) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) :
    multChebyshevGossip m μ_W L_W W y =
      y - chebyshevIterOp y (liftedGossipOp m W) 0
        (Real.sqrt μ_W) (Real.sqrt L_W) ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ :=
  multChebyshevGossip_def_aux m μ_W L_W W y

/-- Number of gossip communication rounds $\lceil \sqrt{\kappa_{\mathbf{W}}} \rceil$ per call to
`multChebyshevGossip`. -/
noncomputable def multChebyshevGossipCommRounds (μ_W L_W : ℝ) : ℕ :=
  ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊

private lemma multChebyshevGossipCommRounds_def_aux (μ_W L_W : ℝ) :
    multChebyshevGossipCommRounds μ_W L_W = ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ := rfl

/-- Definitional unfolding of `multChebyshevGossipCommRounds`. -/
theorem multChebyshevGossipCommRounds_def (μ_W L_W : ℝ) :
    multChebyshevGossipCommRounds μ_W L_W = ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ :=
  multChebyshevGossipCommRounds_def_aux μ_W L_W

/-- Upper bound `multChebyshevGossipCommRounds μ_W L_W ≤ √(√(L_W / μ_W)) + 1`. -/
theorem multChebyshevGossipCommRounds_le (μ_W L_W : ℝ) :
    (multChebyshevGossipCommRounds μ_W L_W : ℝ) ≤ Real.sqrt (Real.sqrt (L_W / μ_W)) + 1 := by
  rw [multChebyshevGossipCommRounds_def]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le

/-- First-step update $y^1 = y + p^0$ with $p^0 = -\mathbf{W} y / \nu$ for the inner gossip
Chebyshev recurrence. -/
theorem multChebyshevGossip_iter_one {n : ℕ} (m : ℕ) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) :
    chebyshevIterOp y (liftedGossipOp m W) 0 (Real.sqrt μ_W) (Real.sqrt L_W) 1 =
      y + -(((Real.sqrt L_W + Real.sqrt μ_W) / 2)⁻¹ • liftedGossipOp m W y) := by
  rw [chebyshevIterOp_one, sub_zero]

/-- General two-term update $y^{k+2} = y^{k+1} + p^{k+1}$ with
$p^{k+1} = (\mathbf{W} y^{k+1} + \beta^k p^k) / \delta^{k+1}$ for the inner gossip Chebyshev
recurrence. -/
theorem multChebyshevGossip_iter_succ_succ {n : ℕ} (m : ℕ) (μ_W L_W : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) (k : ℕ) :
    let yk := chebyshevIterOp y (liftedGossipOp m W) 0 (Real.sqrt μ_W) (Real.sqrt L_W) k
    let yk1 := chebyshevIterOp y (liftedGossipOp m W) 0 (Real.sqrt μ_W) (Real.sqrt L_W) (k + 1)
    chebyshevIterOp y (liftedGossipOp m W) 0 (Real.sqrt μ_W) (Real.sqrt L_W) (k + 2) =
      yk1 + (chebyshevDelta (Real.sqrt μ_W) (Real.sqrt L_W) (k + 1))⁻¹ •
        (liftedGossipOp m W yk1 +
          chebyshevBeta (Real.sqrt μ_W) (Real.sqrt L_W) k • (yk1 - yk)) := by
  dsimp only
  rw [chebyshevIterOp_succ_succ, sub_zero]

/-- Equivalence between `multChebyshevGossip` and the polynomial operator `chebyshevGossipOp`
whenever $0 < \mu_W \le L_W$. -/
theorem multChebyshevGossip_eq_chebyshevGossipOp {n m : ℕ} {μ_W L_W : ℝ}
    (hμ : 0 < μ_W) (hL : μ_W ≤ L_W) (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) :
    multChebyshevGossip m μ_W L_W W y = chebyshevGossipOp m μ_W L_W W y := by
  rw [multChebyshevGossip_def]
  exact (chebyshevGossipOp_apply_eq_sub_chebyshevIterOp hμ hL W y).symm

/-- For `[NeZero m]` and any gossip matrix `W` satisfying `IsGossipMatrix G μ_W L_W W`, the output
of `multChebyshevGossip` lies in the zero-sum subspace `zeroSumSubspace n m`. -/
theorem multChebyshevGossip_mem_zeroSumSubspace {n m : ℕ} [NeZero m]
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsGossipMatrix G μ_W L_W W) (y : DualNodeSpace n m) :
    multChebyshevGossip m μ_W L_W W y ∈ zeroSumSubspace n m := by
  obtain ⟨_, _, _, hμ, hL, _⟩ := isGossipMatrix_iff.mp hW
  rw [multChebyshevGossip_eq_chebyshevGossipOp hμ hL W y]
  have hrange := (isZeroSumGossipPrecond_iff.mp
    (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW)).2.2.1
  rw [← hrange]
  exact LinearMap.mem_range_self _ y

end MultChebyshevGossip

/-! ### 2. Augmented Objective Gradient Subroutine (Algorithm 4) -/

section GradAugmentedChebyshev

/-- Augmented objective gradient subroutine $\mathrm{Grad}_G(u)$ computing $\nabla G(x, y)$
using two calls to `multChebyshevGossip`. -/
noncomputable def gradAugmentedChebyshev {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_W L_W r γ : ℝ) (u : LiftedSubspace n m d) :
    LiftedSubspace n m d :=
  let z := r • (coupledBlockOp A u.ofLp.1 +
    γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b)
  let wDual := γ • multChebyshevGossip m μ_W L_W W z
  WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ gradient (f i) (u.ofLp.1 i) + ((A i)ᵀ).toEuclideanLin (z i)),
      ⟨(zeroSumSubspace n m).starProjection wDual,
        Submodule.starProjection_apply_mem _ wDual⟩)

private lemma gradAugmentedChebyshev_def_aux {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_W L_W r γ : ℝ) (u : LiftedSubspace n m d) :
    gradAugmentedChebyshev f A b W μ_W L_W r γ u =
      let z := r • (coupledBlockOp A u.ofLp.1 +
        γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b)
      let wDual := γ • multChebyshevGossip m μ_W L_W W z
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ gradient (f i) (u.ofLp.1 i) + ((A i)ᵀ).toEuclideanLin (z i)),
          ⟨(zeroSumSubspace n m).starProjection wDual,
            Submodule.starProjection_apply_mem _ wDual⟩) := rfl

/-- Definitional unfolding of `gradAugmentedChebyshev`. -/
theorem gradAugmentedChebyshev_def {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_W L_W r γ : ℝ) (u : LiftedSubspace n m d) :
    gradAugmentedChebyshev f A b W μ_W L_W r γ u =
      let z := r • (coupledBlockOp A u.ofLp.1 +
        γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b)
      let wDual := γ • multChebyshevGossip m μ_W L_W W z
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ gradient (f i) (u.ofLp.1 i) + ((A i)ᵀ).toEuclideanLin (z i)),
          ⟨(zeroSumSubspace n m).starProjection wDual,
            Submodule.starProjection_apply_mem _ wDual⟩) :=
  gradAugmentedChebyshev_def_aux f A b W μ_W L_W r γ u

/-- Primal component of `gradAugmentedChebyshev`. -/
theorem gradAugmentedChebyshev_fst {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_W L_W r γ : ℝ) (u : LiftedSubspace n m d) :
    (gradAugmentedChebyshev f A b W μ_W L_W r γ u).ofLp.1 =
      let z := r • (coupledBlockOp A u.ofLp.1 +
        γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b)
      WithLp.toLp 2 (fun i ↦ gradient (f i) (u.ofLp.1 i) + ((A i)ᵀ).toEuclideanLin (z i)) := by
  rw [gradAugmentedChebyshev_def]

/-- Ambient dual component of `gradAugmentedChebyshev` when `[NeZero m]` and
`IsGossipMatrix G μ_W L_W W`. -/
theorem gradAugmentedChebyshev_snd_coe {n m : ℕ} [NeZero m] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (r γ : ℝ) (u : LiftedSubspace n m d) :
    let z := r • (coupledBlockOp A u.ofLp.1 +
      γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b)
    ((gradAugmentedChebyshev f A b W μ_W L_W r γ u).ofLp.2 : DualNodeSpace n m) =
      γ • multChebyshevGossip m μ_W L_W W z := by
  intro z
  rw [gradAugmentedChebyshev_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.smul_mem _ γ (multChebyshevGossip_mem_zeroSumSubspace hW z))

/-- Exact equality `gradAugmentedChebyshev ... u = gradient (liftedObj ...) u` under `[NeZero m]`,
$C^1$ node objectives, and `IsGossipMatrix G μ_W L_W W`. -/
theorem gradAugmentedChebyshev_eq_gradient {n m : ℕ} [NeZero m] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i))
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (r γ : ℝ) (u : LiftedSubspace n m d) :
    gradAugmentedChebyshev f A b W μ_W L_W r γ u =
      gradient (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) r γ) u := by
  obtain ⟨_, _, _, hμ, hL, _⟩ := isGossipMatrix_iff.mp hW
  obtain ⟨hSymm, _, hRange, _⟩ :=
    isZeroSumGossipPrecond_iff.mp (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW)
  have hgrad := (liftedSubspaceIncl_gradient_liftedObj hf A b hSymm hRange.le r γ u).2
  apply liftedSubspaceIncl.injective
  rw [hgrad]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change (gradAugmentedChebyshev f A b W μ_W L_W r γ u).ofLp.1 = _
    rw [gradAugmentedChebyshev_fst]
    simp only [multChebyshevGossip_eq_chebyshevGossipOp hμ hL W, liftedConstraintOp_apply]
  · change ((gradAugmentedChebyshev f A b W μ_W L_W r γ u).ofLp.2 : DualNodeSpace n m) = _
    rw [gradAugmentedChebyshev_snd_coe f A b hW r γ u]
    simp only [multChebyshevGossip_eq_chebyshevGossipOp hμ hL W, liftedConstraintOp_apply]

end GradAugmentedChebyshev

/-! ### 3. Chebyshev Normal-Residual Subroutine (Algorithm 5) -/

section KChebSubroutine

/-- Two-term Chebyshev subroutine $\mathrm{KCheb}(u)$ computing $\mathbf{K}^\top (\mathbf{K} u -
\mathbf{b}')$ on `LiftedSubspace n m d`. -/
noncomputable def kChebSubroutine {n m : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_A L_A μ_W L_W : ℝ) (u : LiftedSubspace n m d) :
    LiftedSubspace n m d :=
  let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
  u - chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b) (chebyshevMuB μ_A) (chebyshevLB μ_A L_A)
    ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊

private lemma kChebSubroutine_def_aux {n m : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_A L_A μ_W L_W : ℝ) (u : LiftedSubspace n m d) :
    kChebSubroutine A b W μ_A L_A μ_W L_W u =
      let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
      u - chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
        (chebyshevMuB μ_A) (chebyshevLB μ_A L_A)
        ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊ := rfl

/-- Definitional unfolding of `kChebSubroutine`. -/
theorem kChebSubroutine_def {n m : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_A L_A μ_W L_W : ℝ) (u : LiftedSubspace n m d) :
    kChebSubroutine A b W μ_A L_A μ_W L_W u =
      let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
      u - chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
        (chebyshevMuB μ_A) (chebyshevLB μ_A L_A)
        ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊ :=
  kChebSubroutine_def_aux A b W μ_A L_A μ_W L_W u

/-- Inner Chebyshev iteration count $\lceil \sqrt{\kappa_{\mathbf{B}}} \rceil$ per call to
`kChebSubroutine`. -/
noncomputable def kChebInnerIters (μ_A L_A : ℝ) : ℕ :=
  ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊

private lemma kChebInnerIters_def_aux (μ_A L_A : ℝ) :
    kChebInnerIters μ_A L_A = ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊ := rfl

/-- Definitional unfolding of `kChebInnerIters`. -/
theorem kChebInnerIters_def (μ_A L_A : ℝ) :
    kChebInnerIters μ_A L_A = ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊ :=
  kChebInnerIters_def_aux μ_A L_A

/-- Upper bound `kChebInnerIters μ_A L_A ≤ √(8 (L_A / μ_A) + 6) + 1` for $0 < \mu_A \le L_A$. -/
theorem kChebInnerIters_le {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : μ_A ≤ L_A) :
    (kChebInnerIters μ_A L_A : ℝ) ≤ Real.sqrt (8 * (L_A / μ_A) + 6) + 1 := by
  rw [kChebInnerIters_def]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans
    (by linarith [Real.sqrt_le_sqrt (chebyshevLB_div_chebyshevMuB_le hμA hLA)])

private lemma chebyshev_gram_residual_block_eq {n m : ℕ} [NeZero m] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (μ_A L_A : ℝ) (v : LiftedSubspace n m d) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    let γ := chebyshevCoupledScale μ_A L_A
    let q := coupledBlockOp A v.ofLp.1 +
      γ • multChebyshevGossip m μ_W L_W W (v.ofLp.2 : DualNodeSpace n m) - b
    (B.adjoint.comp B) v - B.adjoint b = WithLp.toLp 2 ((coupledBlockOp A).adjoint q,
      ⟨γ • multChebyshevGossip m μ_W L_W W q,
        Submodule.smul_mem _ γ (multChebyshevGossip_mem_zeroSumSubspace hW q)⟩) := by
  intro B γ q
  obtain ⟨_, _, _, hμ, hL, _⟩ := isGossipMatrix_iff.mp hW
  obtain ⟨hSymm, _, hRange, _⟩ :=
    isZeroSumGossipPrecond_iff.mp (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW)
  have hBv : B v - b = q := by
    simp only [B, q, liftedConstraintOp_apply, γ,
      multChebyshevGossip_eq_chebyshevGossipOp hμ hL W]
  rw [ContinuousLinearMap.comp_apply, ← map_sub, hBv,
    liftedConstraintOp_adjoint_apply A hSymm hRange.le γ q]
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl (Subtype.ext ?_)
  change γ • chebyshevGossipOp m μ_W L_W W q = γ • multChebyshevGossip m μ_W L_W W q
  rw [multChebyshevGossip_eq_chebyshevGossipOp hμ hL W q]

/-- Block-decomposed first step $u^1 = u + p^0$ of the preconditioned Chebyshev normal-residual
subroutine with $q^0 = \mathbf{A} x + \gamma \mathrm{Mult}_{\widetilde{\mathbf{W}}}(y) - \mathbf{b}$
and $p^0 = -\frac{1}{\nu}(\mathbf{A}^\top q^0, \gamma \mathrm{Mult}_{\widetilde{\mathbf{W}}}(q^0))$.
-/
theorem kChebSubroutine_iter_one {n m : ℕ} [NeZero m] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (μ_A L_A : ℝ) (u : LiftedSubspace n m d) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    let γ := chebyshevCoupledScale μ_A L_A
    let ν := (chebyshevLB μ_A L_A + chebyshevMuB μ_A) / 2
    let q₀ := coupledBlockOp A u.ofLp.1 +
      γ • multChebyshevGossip m μ_W L_W W (u.ofLp.2 : DualNodeSpace n m) - b
    let g₀ : LiftedSubspace n m d := WithLp.toLp 2 ((coupledBlockOp A).adjoint q₀,
      ⟨γ • multChebyshevGossip m μ_W L_W W q₀,
        Submodule.smul_mem _ γ (multChebyshevGossip_mem_zeroSumSubspace hW q₀)⟩)
    chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
      (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) 1 = u + -(ν⁻¹ • g₀) := by
  dsimp only
  rw [chebyshevIterOp_one, chebyshev_gram_residual_block_eq A b hW μ_A L_A u]

/-- Block-decomposed two-term update $u^{k+2} = u^{k+1} + p^{k+1}$ of the preconditioned
Chebyshev normal-residual subroutine using `multChebyshevGossip`. -/
theorem kChebSubroutine_iter_succ_succ {n m : ℕ} [NeZero m] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_W L_W : ℝ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (μ_A L_A : ℝ) (u : LiftedSubspace n m d) (k : ℕ) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    let γ := chebyshevCoupledScale μ_A L_A
    let uk := chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
      (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) k
    let uk1 := chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
      (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) (k + 1)
    let q := coupledBlockOp A uk1.ofLp.1 +
      γ • multChebyshevGossip m μ_W L_W W (uk1.ofLp.2 : DualNodeSpace n m) - b
    let g : LiftedSubspace n m d := WithLp.toLp 2 ((coupledBlockOp A).adjoint q,
      ⟨γ • multChebyshevGossip m μ_W L_W W q,
        Submodule.smul_mem _ γ (multChebyshevGossip_mem_zeroSumSubspace hW q)⟩)
    chebyshevIterOp u (B.adjoint.comp B) (B.adjoint b)
        (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) (k + 2) =
      uk1 + ((chebyshevDelta (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) (k + 1))⁻¹ • g +
        (chebyshevBeta (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) k /
          chebyshevDelta (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) (k + 1)) • (uk1 - uk)) := by
  intro B γ uk uk1 q g
  rw [chebyshevIterOp_succ_succ]
  have hres := chebyshev_gram_residual_block_eq A b hW μ_A L_A uk1
  dsimp only at hres
  rw [hres, smul_add, smul_smul, inv_mul_eq_div]

/-- Exact equality `kChebSubroutine ... u = K.adjoint (K u - K u₀)` for any feasible `u₀`
satisfying `B u₀ = b`. -/
theorem kChebSubroutine_eq_adjoint_apply_sub {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b)
    (u : LiftedSubspace n m d) :
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    kChebSubroutine A b W μ_A L_A μ_W L_W u = K.adjoint (K u - K u₀) := by
  rw [kChebSubroutine_def]
  exact ((chebyshevPrecondOp_adjoint_apply_sub hA hW hu₀ u).2).symm

end KChebSubroutine

/-! ### 4. Main Primal-Dual Decentralized Algorithm (Algorithm 2) -/

section MainAlgorithm

/-- State $(u^k, u_f^k, z^k)$ of the main decentralized primal-dual algorithm on
`LiftedSubspace n m d`. -/
abbrev MainAlgState (n m : ℕ) (d : Fin n → ℕ) : Type := APAPCState (LiftedSubspace n m d)

/-- One outer iteration of the main decentralized primal-dual algorithm. -/
noncomputable def mainAlgStep {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) : MainAlgState n m d :=
  let uG := τ • s.u + (1 - τ) • s.uF
  let g := gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
    (chebyshevCoupledScale μ_A L_A) uG - α • uG
  let zNext := s.z + θ • kChebSubroutine A b W μ_A L_A μ_W L_W
    ((1 + η * α)⁻¹ • (s.u - η • (g + s.z)))
  let uNext := (1 + η * α)⁻¹ • (s.u - η • (g + zNext))
  { u := uNext, uF := uG + (2 * τ / (2 - τ)) • (uNext - s.u), z := zNext }

private lemma mainAlgStep_z_aux {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).z =
      s.z + θ • kChebSubroutine A b W μ_A L_A μ_W L_W
        ((1 + η * α)⁻¹ • (s.u - η • (gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
          (chebyshevCoupledScale μ_A L_A) (τ • s.u + (1 - τ) • s.uF) -
          α • (τ • s.u + (1 - τ) • s.uF) + s.z))) := rfl

private lemma mainAlgStep_u_aux {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).u =
      (1 + η * α)⁻¹ • (s.u - η • (gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
        (chebyshevCoupledScale μ_A L_A) (τ • s.u + (1 - τ) • s.uF) -
        α • (τ • s.u + (1 - τ) • s.uF) +
        (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).z)) := rfl

private lemma mainAlgStep_uF_aux {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).uF =
      (τ • s.u + (1 - τ) • s.uF) + (2 * τ / (2 - τ)) •
        ((mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).u - s.u) := rfl

/-- Dual component update of `mainAlgStep`. -/
@[simp, grind =] theorem mainAlgStep_z {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).z =
      s.z + θ • kChebSubroutine A b W μ_A L_A μ_W L_W
        ((1 + η * α)⁻¹ • (s.u - η • (gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
          (chebyshevCoupledScale μ_A L_A) (τ • s.u + (1 - τ) • s.uF) -
          α • (τ • s.u + (1 - τ) • s.uF) + s.z))) :=
  mainAlgStep_z_aux f A b W μ_f μ_A L_A μ_W L_W η θ α τ s

/-- Primal component update of `mainAlgStep`. -/
@[simp, grind =] theorem mainAlgStep_u {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).u =
      (1 + η * α)⁻¹ • (s.u - η • (gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
        (chebyshevCoupledScale μ_A L_A) (τ • s.u + (1 - τ) • s.uF) -
        α • (τ • s.u + (1 - τ) • s.uF) +
        (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).z)) :=
  mainAlgStep_u_aux f A b W μ_f μ_A L_A μ_W L_W η θ α τ s

/-- Extrapolated primal component update of `mainAlgStep`. -/
@[simp, grind =] theorem mainAlgStep_uF {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    (mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).uF =
      (τ • s.u + (1 - τ) • s.uF) + (2 * τ / (2 - τ)) •
        ((mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s).u - s.u) :=
  mainAlgStep_uF_aux f A b W μ_f μ_A L_A μ_W L_W η θ α τ s

/-- Definitional unfolding of `mainAlgStep`. -/
theorem mainAlgStep_def {n m : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (s : MainAlgState n m d) :
    mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s =
      let uG := τ • s.u + (1 - τ) • s.uF
      let g := gradAugmentedChebyshev f A b W μ_W L_W (μ_f / (2 * L_A))
        (chebyshevCoupledScale μ_A L_A) uG - α • uG
      let zNext := s.z + θ • kChebSubroutine A b W μ_A L_A μ_W L_W
        ((1 + η * α)⁻¹ • (s.u - η • (g + s.z)))
      let uNext := (1 + η * α)⁻¹ • (s.u - η • (g + zNext))
      { u := uNext, uF := uG + (2 * τ / (2 - τ)) • (uNext - s.u), z := zNext } := by
  apply APAPCState.ext
  · dsimp only
    rw [mainAlgStep_u, mainAlgStep_z]
  · dsimp only
    rw [mainAlgStep_uF, mainAlgStep_u, mainAlgStep_z]
  · exact mainAlgStep_z f A b W μ_f μ_A L_A μ_W L_W η θ α τ s

/-- Sequence of iterates of the main decentralized primal-dual algorithm initialized at
$u^0 = (x^0, 0)$, $u_f^0 = u^0$, and $z^0 = 0$. -/
noncomputable def mainAlgIter {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) : ℕ → MainAlgState n m d
  | 0 =>
    let u₀ : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
    { u := u₀, uF := u₀, z := 0 }
  | k + 1 =>
    mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ
      (mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k)

private lemma mainAlgIter_zero_aux {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) :
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ 0 =
      let u₀ : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
      { u := u₀, uF := u₀, z := 0 } := rfl

private lemma mainAlgIter_succ_aux {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) (k : ℕ) :
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ (k + 1) =
      mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ
        (mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k) := rfl

/-- Initial state of `mainAlgIter` at `k = 0`. -/
@[simp, grind =] theorem mainAlgIter_zero {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) :
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ 0 =
      let u₀ : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
      { u := u₀, uF := u₀, z := 0 } :=
  mainAlgIter_zero_aux m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀

/-- Step recurrence for `mainAlgIter`. -/
@[simp, grind =] theorem mainAlgIter_succ {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) (k : ℕ) :
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ (k + 1) =
      mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ
        (mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k) :=
  mainAlgIter_succ_aux m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k

/-- Definitional unfolding of `mainAlgIter`. -/
theorem mainAlgIter_def {n : ℕ} (m : ℕ) {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ_f μ_A L_A μ_W L_W η θ α τ : ℝ)
    (x₀ : PrimalSpace n d) (k : ℕ) :
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k = match k with
      | 0 =>
        let u₀ : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
        { u := u₀, uF := u₀, z := 0 }
      | j + 1 =>
        mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ
          (mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ j) := by
  cases k with
  | zero => exact mainAlgIter_zero m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀
  | succ j => exact mainAlgIter_succ m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ j

/-- One-step equivalence between `mainAlgStep` and `apapcStep` on the Chebyshev-preconditioned
lifted reformulation. -/
theorem mainAlgStep_eq_apapcStep {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b)
    (μ_f η θ α τ : ℝ) (s : MainAlgState n m d) :
    let G_obj := liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
      (chebyshevCoupledScale μ_A L_A)
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    mainAlgStep f A b W μ_f μ_A L_A μ_W L_W η θ α τ s =
      apapcStep G_obj K (K u₀) η θ α τ s := by
  have : NeZero m := ⟨hA.m_pos.ne'⟩
  dsimp only
  rw [mainAlgStep_def, apapcStep_def]
  dsimp only
  rw [gradAugmentedChebyshev_eq_gradient hf A b hW,
    kChebSubroutine_eq_adjoint_apply_sub hA hW hu₀]

/-- All-iterates equivalence between `mainAlgIter` and `apapcIter` on the
Chebyshev-preconditioned lifted reformulation. -/
theorem mainAlgIter_eq_apapcIter {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b)
    (μ_f η θ α τ : ℝ) (x₀ : PrimalSpace n d) (k : ℕ) :
    let G_obj := liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
      (chebyshevCoupledScale μ_A L_A)
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    let uInit : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
    mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ α τ x₀ k =
      apapcIter G_obj K (K u₀) η θ α τ uInit k := by
  dsimp only
  induction k with
  | zero => rw [mainAlgIter_zero, apapcIter_zero]
  | succ k ih =>
    rw [mainAlgIter_succ, apapcIter_succ, ih,
      mainAlgStep_eq_apapcStep hf hA hW hu₀]

end MainAlgorithm

/-! ### 5. Explicit Parameters, Convergence, and Complexity Bounds (Theorem 1) -/

section MainTheorem

/-- Extrapolation parameter
$\tau = \min\{1, \frac{1}{2}\sqrt{\frac{19}{44 \max\{1 + \kappa_f, 6\}}}\}$
for the main decentralized primal-dual algorithm. -/
noncomputable def mainAlgTau (μ_f L_f : ℝ) : ℝ :=
  min 1 (1 / 2 * Real.sqrt (19 / (44 * max (1 + L_f / μ_f) 6)))

private lemma mainAlgTau_def_aux (μ_f L_f : ℝ) :
    mainAlgTau μ_f L_f = min 1 (1 / 2 * Real.sqrt (19 / (44 * max (1 + L_f / μ_f) 6))) := rfl

/-- Definitional unfolding of `mainAlgTau`. -/
theorem mainAlgTau_def (μ_f L_f : ℝ) :
    mainAlgTau μ_f L_f = min 1 (1 / 2 * Real.sqrt (19 / (44 * max (1 + L_f / μ_f) 6))) :=
  mainAlgTau_def_aux μ_f L_f

/-- Primal step size $\eta = \frac{1}{4 \tau \max\{L_f + \mu_f, 6 \mu_f\}}$
for the main decentralized primal-dual algorithm. -/
noncomputable def mainAlgEta (μ_f L_f : ℝ) : ℝ :=
  1 / (4 * mainAlgTau μ_f L_f * max (L_f + μ_f) (6 * μ_f))

private lemma mainAlgEta_def_aux (μ_f L_f : ℝ) :
    mainAlgEta μ_f L_f = 1 / (4 * mainAlgTau μ_f L_f * max (L_f + μ_f) (6 * μ_f)) := rfl

/-- Definitional unfolding of `mainAlgEta`. -/
theorem mainAlgEta_def (μ_f L_f : ℝ) :
    mainAlgEta μ_f L_f = 1 / (4 * mainAlgTau μ_f L_f * max (L_f + μ_f) (6 * μ_f)) :=
  mainAlgEta_def_aux μ_f L_f

/-- Dual step size $\theta = \frac{15}{19 \eta}$ for the main decentralized primal-dual
algorithm. -/
noncomputable def mainAlgTheta (μ_f L_f : ℝ) : ℝ :=
  15 / (19 * mainAlgEta μ_f L_f)

private lemma mainAlgTheta_def_aux (μ_f L_f : ℝ) :
    mainAlgTheta μ_f L_f = 15 / (19 * mainAlgEta μ_f L_f) := rfl

/-- Definitional unfolding of `mainAlgTheta`. -/
theorem mainAlgTheta_def (μ_f L_f : ℝ) :
    mainAlgTheta μ_f L_f = 15 / (19 * mainAlgEta μ_f L_f) :=
  mainAlgTheta_def_aux μ_f L_f

/-- Strong convexity shift $\alpha = \mu_f / 4$ for the main decentralized primal-dual
algorithm. -/
noncomputable def mainAlgAlpha (μ_f : ℝ) : ℝ := μ_f / 4

private lemma mainAlgAlpha_def_aux (μ_f : ℝ) : mainAlgAlpha μ_f = μ_f / 4 := rfl

/-- Definitional unfolding of `mainAlgAlpha`. -/
theorem mainAlgAlpha_def (μ_f : ℝ) : mainAlgAlpha μ_f = μ_f / 4 :=
  mainAlgAlpha_def_aux μ_f

/-- Contraction rate $\delta = \frac{1}{4 \sqrt{(76 / 11) \max\{1 + L_f / \mu_f, 6\}}}$ of
`mainAlgIter` under the tuned step sizes. -/
noncomputable def mainAlgRate (μ_f L_f : ℝ) : ℝ :=
  1 / (4 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6))

private lemma mainAlgRate_def_aux (μ_f L_f : ℝ) :
    mainAlgRate μ_f L_f = 1 / (4 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6)) := rfl

/-- Definitional unfolding of `mainAlgRate`. -/
theorem mainAlgRate_def (μ_f L_f : ℝ) :
    mainAlgRate μ_f L_f = 1 / (4 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6)) :=
  mainAlgRate_def_aux μ_f L_f

/-- Number of objective gradient evaluations after `K` outer iterations of `mainAlgIter`. -/
def mainAlgGradCalls (K : ℕ) : ℕ := K

private lemma mainAlgGradCalls_def_aux (K : ℕ) : mainAlgGradCalls K = K := rfl

/-- Definitional unfolding of `mainAlgGradCalls`. -/
theorem mainAlgGradCalls_def (K : ℕ) : mainAlgGradCalls K = K :=
  mainAlgGradCalls_def_aux K

/-- Number of local matrix-multiplication rounds ($\mathbf{A}, \mathbf{A}^\top$) after `K` outer
iterations of `mainAlgIter`. -/
noncomputable def mainAlgMatMulCalls (μ_A L_A : ℝ) (K : ℕ) : ℕ :=
  K * (1 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊)

private lemma mainAlgMatMulCalls_def_aux (μ_A L_A : ℝ) (K : ℕ) :
    mainAlgMatMulCalls μ_A L_A K =
      K * (1 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊) := rfl

/-- Definitional unfolding of `mainAlgMatMulCalls`. -/
theorem mainAlgMatMulCalls_def (μ_A L_A : ℝ) (K : ℕ) :
    mainAlgMatMulCalls μ_A L_A K =
      K * (1 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊) :=
  mainAlgMatMulCalls_def_aux μ_A L_A K

/-- Number of gossip communication rounds (multiplications by $\mathbf{W}$) after `K` outer
iterations of `mainAlgIter`. -/
noncomputable def mainAlgCommRounds (μ_A L_A μ_W L_W : ℝ) (K : ℕ) : ℕ :=
  K * (2 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊) *
    ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊

private lemma mainAlgCommRounds_def_aux (μ_A L_A μ_W L_W : ℝ) (K : ℕ) :
    mainAlgCommRounds μ_A L_A μ_W L_W K =
      K * (2 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊) *
        ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ := rfl

/-- Definitional unfolding of `mainAlgCommRounds`. -/
theorem mainAlgCommRounds_def (μ_A L_A μ_W L_W : ℝ) (K : ℕ) :
    mainAlgCommRounds μ_A L_A μ_W L_W K =
      K * (2 + ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊) *
        ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ :=
  mainAlgCommRounds_def_aux μ_A L_A μ_W L_W K

private lemma mainAlgTau_pos (μ_f L_f : ℝ) : 0 < mainAlgTau μ_f L_f := by
  rw [mainAlgTau_def]
  have hmax : (0 : ℝ) < max (1 + L_f / μ_f) 6 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact lt_min zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))

private lemma mainAlgTau_le_one (μ_f L_f : ℝ) : mainAlgTau μ_f L_f ≤ 1 := by
  rw [mainAlgTau_def]
  exact min_le_left _ _

private lemma mainAlgEta_pos {μ_f L_f : ℝ} (hμf : 0 < μ_f) : 0 < mainAlgEta μ_f L_f := by
  rw [mainAlgEta_def]
  have hτ : 0 < mainAlgTau μ_f L_f := mainAlgTau_pos μ_f L_f
  have hmax : (0 : ℝ) < max (L_f + μ_f) (6 * μ_f) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  positivity

private lemma mainAlgTheta_pos {μ_f L_f : ℝ} (hμf : 0 < μ_f) : 0 < mainAlgTheta μ_f L_f := by
  rw [mainAlgTheta_def]
  have hη : 0 < mainAlgEta μ_f L_f := mainAlgEta_pos hμf
  positivity

private lemma mainAlgRate_pos (μ_f L_f : ℝ) : 0 < mainAlgRate μ_f L_f := by
  rw [mainAlgRate_def]
  have hmax : (0 : ℝ) < max (1 + L_f / μ_f) 6 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  positivity

private lemma mainAlgRate_le_one (μ_f L_f : ℝ) : mainAlgRate μ_f L_f ≤ 1 := by
  rw [mainAlgRate_def]
  have hge : (36 : ℝ) ≤ (76 / 11 : ℝ) * max (1 + L_f / μ_f) 6 := by
    have h6 : (6 : ℝ) ≤ max (1 + L_f / μ_f) 6 := le_max_right _ _
    linarith
  have hsqrt : (6 : ℝ) ≤ Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) := by
    simpa [show (36 : ℝ) = 6 ^ 2 by norm_num] using Real.sqrt_le_sqrt hge
  have hden : (1 : ℝ) ≤ 4 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) := by linarith
  exact (div_le_one (by linarith)).mpr hden

private lemma mainAlg_param_identities {μ_f L_f : ℝ} (hμf : 0 < μ_f) :
    let κ_K : ℝ := (19 / 15) / (11 / 15)
    let κ_G : ℝ := max (L_f + μ_f) (6 * μ_f) / (μ_f / 4)
    min 1 (1 / 2 * Real.sqrt (κ_K / κ_G)) = mainAlgTau μ_f L_f ∧
      1 / (4 * mainAlgTau μ_f L_f * max (L_f + μ_f) (6 * μ_f)) = mainAlgEta μ_f L_f ∧
      1 / (mainAlgEta μ_f L_f * (19 / 15)) = mainAlgTheta μ_f L_f ∧
      1 / 4 * min (1 / Real.sqrt (κ_G * κ_K)) (1 / κ_K) = mainAlgRate μ_f L_f := by
  dsimp only
  have hκG : max (L_f + μ_f) (6 * μ_f) / (μ_f / 4) = 4 * max (1 + L_f / μ_f) 6 :=
    chebyshev_LG_div_muG_eq hμf
  have hκK : ((19 / 15 : ℝ) / (11 / 15)) = 19 / 11 := by norm_num
  have hdiv : ((19 / 15 : ℝ) / (11 / 15)) / (max (L_f + μ_f) (6 * μ_f) / (μ_f / 4)) =
      19 / (44 * max (1 + L_f / μ_f) 6) := by
    rw [hκG, hκK]; ring
  have hprod : (max (L_f + μ_f) (6 * μ_f) / (μ_f / 4)) * ((19 / 15 : ℝ) / (11 / 15)) =
      (76 / 11 : ℝ) * max (1 + L_f / μ_f) 6 := by
    rw [hκG, hκK]; ring
  have h6 : (6 : ℝ) ≤ max (1 + L_f / μ_f) 6 := le_max_right _ _
  have hmin_rate : min (1 / Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6))
      (1 / (19 / 11 : ℝ)) = 1 / Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) := by
    apply min_eq_left
    have hsq : (19 / 11 : ℝ) ^ 2 ≤ (76 / 11 : ℝ) * max (1 + L_f / μ_f) 6 := by linarith
    have hle : (19 / 11 : ℝ) ≤ Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 11)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact one_div_le_one_div_of_le (by norm_num) hle
  refine ⟨?_, (mainAlgEta_def μ_f L_f).symm, ?_, ?_⟩
  · rw [mainAlgTau_def, hdiv]
  · rw [mainAlgTheta_def]; field_simp [(mainAlgEta_pos hμf).ne']
  · rw [hprod, hκK, hmin_rate, mainAlgRate_def]; ring

private lemma primal_bound_of_lyapunov {η R x y S₂ S₃ T₁ T₂ T₃ : ℝ}
    (hη : 0 < η) (hxy : x ≤ y) (hS₂ : 0 ≤ S₂) (hS₃ : 0 ≤ S₃)
    (hconv : 1 / η * y + S₂ + S₃ ≤ R * (T₁ + T₂ + T₃)) :
    x ≤ η * R * (T₁ + T₂ + T₃) := by
  have h1 : 1 / η * x ≤ R * (T₁ + T₂ + T₃) :=
    ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans
      ((le_add_of_nonneg_right hS₂).trans (le_add_of_nonneg_right hS₃))).trans hconv
  have h2 := mul_le_mul_of_nonneg_left h1 hη.le
  rw [← mul_assoc, mul_one_div_cancel hη.ne', one_mul] at h2
  exact h2.trans_eq (by ring)

/-- Lyapunov primal error decay of `mainAlgIter`: after `k` outer iterations with the tuned step
sizes, the squared primal distance to `coupledPrimalSol f A b` contracts geometrically at rate
`(1 + mainAlgRate μ_f L_f) ^ (-k)`. -/
theorem mainAlgIter_convergence {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_f L_f μ_A L_A μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b)
    (x₀ : PrimalSpace n d) (k : ℕ) :
    ‖(mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W
      (mainAlgEta μ_f L_f) (mainAlgTheta μ_f L_f)
      (mainAlgAlpha μ_f) (mainAlgTau μ_f L_f) x₀ k).u.ofLp.1 -
      coupledPrimalSol f A b‖ ^ 2 ≤
    mainAlgEta μ_f L_f * (1 + mainAlgRate μ_f L_f) ^ (-(k : ℤ)) *
      (1 / mainAlgEta μ_f L_f *
        ‖(WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m)) : LiftedSubspace n m d) -
          apapcPrimalSol
            (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
              (chebyshevCoupledScale μ_A L_A))
            (chebyshevPrecondOp A W μ_A L_A μ_W L_W)
            (chebyshevPrecondOp A W μ_A L_A μ_W L_W u₀)‖ ^ 2 +
        1 / mainAlgTheta μ_f L_f *
          ‖(0 : LiftedSubspace n m d) -
            apapcDualSol
              (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
                (chebyshevCoupledScale μ_A L_A))
              (chebyshevPrecondOp A W μ_A L_A μ_W L_W)
              (chebyshevPrecondOp A W μ_A L_A μ_W L_W u₀)‖ ^ 2 +
        2 * (1 - mainAlgTau μ_f L_f) / mainAlgTau μ_f L_f *
          bregmanDivergence
            (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
              (chebyshevCoupledScale μ_A L_A))
            (WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m)))
            (apapcPrimalSol
              (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
                (chebyshevCoupledScale μ_A L_A))
              (chebyshevPrecondOp A W μ_A L_A μ_W L_W)
              (chebyshevPrecondOp A W μ_A L_A μ_W L_W u₀))) := by
  have hμf : 0 < μ_f := (isSmoothStronglyConvex_iff.mp (hf 0)).1
  have hη : 0 < mainAlgEta μ_f L_f := mainAlgEta_pos hμf
  have hθ : 0 < mainAlgTheta μ_f L_f := mainAlgTheta_pos hμf
  have hα : 0 < mainAlgAlpha μ_f := by rw [mainAlgAlpha_def]; positivity
  have hτ_pos : 0 < mainAlgTau μ_f L_f := mainAlgTau_pos μ_f L_f
  have hτ_le : mainAlgTau μ_f L_f ≤ 1 := mainAlgTau_le_one μ_f L_f
  obtain ⟨_, _, _, hK_min, hK_max, _⟩ := chebyshevPrecondOp_spectral_bounds hA hW
  rw [sigmaMinPosSq_def] at hK_min
  rw [sigmaMaxSq_def] at hK_max
  obtain ⟨hb'_mem, _⟩ := chebyshevPrecondOp_apply_eq_iff hA hW hu₀ u₀
  obtain ⟨hμG, hLG, hG_cd, hG_breg⟩ :=
    isSmoothStronglyConvex_iff.mp (isSmoothStronglyConvex_liftedObj_chebyshev hf hA hW)
  have hconv := apapcIter_convergence_endomorphism (μ_K := 11 / 15) (L_K := 19 / 15)
    (by norm_num) hK_min hK_max hb'_mem hμG hLG (hG_cd.differentiable one_ne_zero)
    (fun u₁ u₂ ↦ (hG_breg u₁ u₂).1) (fun u₁ u₂ ↦ (hG_breg u₁ u₂).2)
    (WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))) k
  obtain ⟨hτ_id, hη_id, hθ_id, hrate_id⟩ := mainAlg_param_identities (L_f := L_f) hμf
  dsimp only at hconv
  rw [hτ_id, hη_id, hθ_id, hrate_id, ← mainAlgAlpha_def] at hconv
  have hiter_eq := mainAlgIter_eq_apapcIter (fun i ↦ (isSmoothStronglyConvex_iff.mp (hf i)).2.2.1)
    hA hW hu₀ μ_f (mainAlgEta μ_f L_f) (mainAlgTheta μ_f L_f) (mainAlgAlpha μ_f)
    (mainAlgTau μ_f L_f) x₀ k
  dsimp only at hiter_eq
  rw [← hiter_eq, apapcIter_zero] at hconv
  refine primal_bound_of_lyapunov hη ?_ (by positivity) ?_ hconv
  · rw [← apapcPrimalSol_chebyshevPrecondOp_fst_eq_coupledPrimalSol hf hA hW hu₀,
      WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hτ_le)) hτ_pos.le)
      (le_trans (by positivity) (hG_breg _ _).1)

private lemma pow_ge_of_ceil_two_div_rate_mul_log {δ M ε : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hM : 1 ≤ M) (hε : 0 < ε) :
    M / ε ≤ (1 + δ) ^ ⌈(2 / δ) * Real.log (M / ε)⌉₊ := by
  set K := ⌈(2 / δ) * Real.log (M / ε)⌉₊
  have h1δ_gt : 1 < 1 + δ := by linarith
  have h1δ_pos : 0 < 1 + δ := zero_lt_one.trans h1δ_gt
  rcases le_total (M / ε) 1 with hsmall | hlarge
  · exact hsmall.trans (one_le_pow₀ h1δ_gt.le)
  · have hMε_pos : 0 < M / ε := div_pos (zero_lt_one.trans_le hM) hε
    have hlog_nn : 0 ≤ Real.log (M / ε) := Real.log_nonneg hlarge
    have hlog_1δ_ge : δ / 2 ≤ Real.log (1 + δ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1δ_pos
      have h2 : δ / 2 ≤ 1 - (1 + δ)⁻¹ := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ h1δ_pos (by linarith)]
        have : 1 - δ / 2 = (2 - δ) / 2 := by ring
        rw [this, inv_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 - δ)]
        nlinarith
      exact h2.trans h1
    have hK_ge : (2 / δ) * Real.log (M / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : Real.log (M / ε) ≤ (K : ℝ) * Real.log (1 + δ) := by
      have hstep1 : Real.log (M / ε) = ((2 / δ) * Real.log (M / ε)) * (δ / 2) := by
        field_simp [hδ_pos.ne']
      rw [hstep1]
      exact mul_le_mul hK_ge hlog_1δ_ge (by positivity) (by positivity)
    rw [← Real.log_pow] at hmul
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log hMε_pos, Real.exp_log (pow_pos h1δ_pos K)] at hexp

/-- Main iteration and oracle complexity theorem: for every target accuracy `ε > 0`, there
exists an explicit outer iteration count `K` achieving `‖x^K - x^*‖^2 ≤ ε` with explicit
$O(\sqrt{\kappa_f} \log(1 / \varepsilon))$ gradient calls,
$O(\sqrt{\kappa_f} \sqrt{\kappa_{\mathbf{A}}} \log(1 / \varepsilon))$ matrix-vector
multiplications, and $O(\sqrt{\kappa_f} \sqrt{\kappa_{\mathbf{A}}} \sqrt{\kappa_{\mathbf{W}}}
\log(1 / \varepsilon))$ gossip communication rounds. -/
theorem mainAlgIter_complexity {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {μ_f L_f μ_A L_A μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W)
    (x₀ : PrimalSpace n d) :
    ∃ C ≥ (1 : ℝ), ∀ ε > 0, ∃ K : ℕ,
      ‖(mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W
        (mainAlgEta μ_f L_f) (mainAlgTheta μ_f L_f)
        (mainAlgAlpha μ_f) (mainAlgTau μ_f L_f) x₀ K).u.ofLp.1 -
        coupledPrimalSol f A b‖ ^ 2 ≤ ε ∧
      (mainAlgGradCalls K : ℝ) ≤
        8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) *
          max (Real.log C + Real.log (1 / ε)) 0 + 1 ∧
      (mainAlgMatMulCalls μ_A L_A K : ℝ) ≤
        (8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) *
          max (Real.log C + Real.log (1 / ε)) 0 + 1) *
          (2 + Real.sqrt (8 * (L_A / μ_A) + 6)) ∧
      (mainAlgCommRounds μ_A L_A μ_W L_W K : ℝ) ≤
        (8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) *
          max (Real.log C + Real.log (1 / ε)) 0 + 1) *
          (3 + Real.sqrt (8 * (L_A / μ_A) + 6)) *
          (Real.sqrt (Real.sqrt (L_W / μ_W)) + 1) := by
  have : NeZero m := ⟨hA.m_pos.ne'⟩
  obtain ⟨_, hμA, hLA, _⟩ := isCoupledConstraintRegular_iff.mp hA
  have hLA_pos : 0 < L_A := hμA.trans_le hLA
  have hγ_ne : chebyshevCoupledScale μ_A L_A ≠ 0 := by
    rw [chebyshevCoupledScale_def]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨u₀, hu₀⟩ := hA.exists_liftedConstraintOp_eq
    (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW)
    (γ := chebyshevCoupledScale μ_A L_A) hγ_ne
  set G_obj := liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
    (chebyshevCoupledScale μ_A L_A)
  set K_op := chebyshevPrecondOp A W μ_A L_A μ_W L_W
  set uInit : LiftedSubspace n m d := WithLp.toLp 2 (x₀, (0 : zeroSumSubspace n m))
  set uStar := apapcPrimalSol G_obj K_op (K_op u₀)
  set zStar := apapcDualSol G_obj K_op (K_op u₀)
  set η := mainAlgEta μ_f L_f
  set θ := mainAlgTheta μ_f L_f
  set τ := mainAlgTau μ_f L_f
  set C₀ := η * (1 / η * ‖uInit - uStar‖ ^ 2 +
    1 / θ * ‖(0 : LiftedSubspace n m d) - zStar‖ ^ 2 +
    2 * (1 - τ) / τ * bregmanDivergence G_obj uInit uStar)
  set C := max C₀ 1
  have hC_ge_one : 1 ≤ C := le_max_right C₀ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
  refine ⟨C, hC_ge_one, fun ε hε ↦ ?_⟩
  set δ := mainAlgRate μ_f L_f
  have hδ_pos : 0 < δ := mainAlgRate_pos μ_f L_f
  have hδ_le : δ ≤ 1 := mainAlgRate_le_one μ_f L_f
  set K := ⌈(2 / δ) * Real.log (C / ε)⌉₊
  have hlog_eq : Real.log (C / ε) = Real.log C + Real.log (1 / ε) := by
    rw [show C / ε = C * (1 / ε) by ring, Real.log_mul hC_pos.ne' (one_div_ne_zero hε.ne')]
  have h2δ : 2 / δ = 8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) := by
    dsimp only [δ]; rw [mainAlgRate_def]; ring_nf; rw [inv_inv]
  have hK_ub : (K : ℝ) ≤
      8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) *
        max (Real.log C + Real.log (1 / ε)) 0 + 1 := by
    have hceil : (K : ℝ) ≤ max ((2 / δ) * Real.log (C / ε)) 0 + 1 := by
      rcases le_total ((2 / δ) * Real.log (C / ε)) 0 with hle | hge
      · have hK0 : K = 0 := Nat.ceil_eq_zero.mpr hle
        rw [hK0, Nat.cast_zero, max_eq_right hle]; norm_num
      · exact (Nat.ceil_lt_add_one hge).le.trans
          (by linarith [le_max_left ((2 / δ) * Real.log (C / ε)) 0])
    have hmax_eq : max ((2 / δ) * Real.log (C / ε)) 0 =
        (2 / δ) * max (Real.log C + Real.log (1 / ε)) 0 := by
      rw [hlog_eq, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    rw [hmax_eq, h2δ] at hceil
    exact hceil
  have hinner_A : (1 + (kChebInnerIters μ_A L_A : ℝ)) ≤ 2 + Real.sqrt (8 * (L_A / μ_A) + 6) := by
    linarith [kChebInnerIters_le hμA hLA]
  have hinner_A2 : (2 + (kChebInnerIters μ_A L_A : ℝ)) ≤ 3 + Real.sqrt (8 * (L_A / μ_A) + 6) := by
    linarith [kChebInnerIters_le hμA hLA]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · have hconv := mainAlgIter_convergence hf hA hW hu₀ x₀ K
    have hpow := pow_ge_of_ceil_two_div_rate_mul_log hδ_pos hδ_le hC_ge_one hε
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hzpow : (1 + δ) ^ (-(K : ℤ)) ≤ ε / C := by
      rw [_root_.zpow_neg, zpow_natCast,
        inv_le_comm₀ (pow_pos h1δ_pos K) (div_pos hε hC_pos), inv_div]
      exact hpow
    calc ‖(mainAlgIter m f A b W μ_f μ_A L_A μ_W L_W η θ
          (mainAlgAlpha μ_f) τ x₀ K).u.ofLp.1 - coupledPrimalSol f A b‖ ^ 2
      _ ≤ C₀ * (1 + δ) ^ (-(K : ℤ)) :=
          hconv.trans_eq (by dsimp only [C₀]; ring)
      _ ≤ C * (1 + δ) ^ (-(K : ℤ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (zpow_nonneg h1δ_pos.le _)
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hzpow hC_pos.le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · rwa [mainAlgGradCalls_def]
  · rw [mainAlgMatMulCalls_def, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← kChebInnerIters_def]
    exact mul_le_mul hK_ub hinner_A (by positivity) (by positivity)
  · rw [mainAlgCommRounds_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, ← kChebInnerIters_def,
      ← multChebyshevGossipCommRounds_def]
    have hfirst : (K : ℝ) * (2 + (kChebInnerIters μ_A L_A : ℝ)) ≤
        (8 * Real.sqrt ((76 / 11 : ℝ) * max (1 + L_f / μ_f) 6) *
          max (Real.log C + Real.log (1 / ε)) 0 + 1) *
          (3 + Real.sqrt (8 * (L_A / μ_A) + 6)) :=
      mul_le_mul hK_ub hinner_A2 (by positivity) (by positivity)
    exact mul_le_mul hfirst (multChebyshevGossipCommRounds_le μ_W L_W)
      (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (by linarith [Real.sqrt_nonneg (8 * (L_A / μ_A) + 6)]))

/-- Concrete two-node (`n = 2`, `m = 1`, `d_i = 1`) non-vacuity witness instantiating
`mainAlgIter_complexity` on a feasible coupled-constraint problem with `b ≠ 0`. -/
theorem exists_mainAlg_two_node_witness :
    ∃ (f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ) (b : DualNodeSpace 2 1)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ),
      b ≠ 0 ∧ (∀ i : Fin 2, IsSmoothStronglyConvex 1 2 (f i)) ∧
      IsCoupledConstraintRegular 1 1 A b ∧
      IsGossipMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 W ∧
      ‖(mainAlgIter 1 f A b W 1 1 1 1 1
        (mainAlgEta 1 2) (mainAlgTheta 1 2) (mainAlgAlpha 1) (mainAlgTau 1 2) 0 K).u.ofLp.1 -
        coupledPrimalSol f A b‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨f, A, b, W, hb_ne, hf_sc, hA_reg, hW_gossip, _, _⟩ :=
    exists_reformulation_two_node_witness
  obtain ⟨C, _, hcomp⟩ := mainAlgIter_complexity hf_sc hA_reg hW_gossip 0
  obtain ⟨K, hacc, _⟩ := hcomp (1 / 2 : ℝ) (by norm_num)
  exact ⟨f, A, b, W, K, hb_ne, hf_sc, hA_reg, hW_gossip, hacc⟩

end MainTheorem

end Papers.arxiv_2407_02020
