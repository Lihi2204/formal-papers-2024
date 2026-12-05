module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_18648.Communication
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization-norm bound and inner-product communication lower bounds

This module proves the general factorization-norm (`γ₂`) spectral correlation bound
`twoWay_testMatrix_bound` for interactive entanglement-assisted classical communication protocols
and derives the inner-product lower bounds of Section 5.2 of `arXiv:2402.18648` (Cleve–van
Dam–Nielsen–Tapp 1998, Nayak–Salzman 2002, and Corollary `cor:smpbound`), unconditionally under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.ipFunc`: inner product mod 2 on `BitString n`.

## Main results

* `Papers.arxiv_2402_18648.twoWay_testMatrix_bound`: general spectral correlation bound for
  arbitrary interactive entanglement-assisted classical protocols.
* `Papers.arxiv_2402_18648.twoWay_ip_lower_bound`: `n + 2 log₂(1 - 2 ε) ≤ C*_ε(IP_n)`.
* `Papers.arxiv_2402_18648.cleve_ip_lower_bound`: Cleve–van Dam–Nielsen–Tapp (1998) bound.
* `Papers.arxiv_2402_18648.nayak_salzman_ip_lower_bound`: Nayak–Salzman (2002) bound.
* `Papers.arxiv_2402_18648.smpStar_ip_lower_bound`: Corollary `cor:smpbound`.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### General factorization-norm (`γ₂`) correlation bound for two-way protocols -/

/-- **General correlation / spectral-norm lower bound for interactive entanglement-assisted
classical protocols**: for any test matrix `Ψ : Matrix X Y ℝ` with spectral bound
`∑ x, ‖∑ y, Ψ x y * v y‖² ≤ B² ∑ y, ‖v y‖²`, any two-way protocol `P` satisfies
`|∑ x, ∑ y, Ψ x y · E_P(encX x, encY y)| ≤ √(treeFactor P.tree) · B · √(|X| · |Y|)`. -/
theorem twoWay_testMatrix_bound {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (P : EntangledTwoWayProtocol n) (encX : X → BitString n) (encY : Y → BitString n)
    (Ψ : Matrix X Y ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hSpec : ∀ v : Y → ℂ, ∑ x : X, ‖∑ y : Y, (Ψ x y : ℂ) * v y‖ ^ 2 ≤
      B ^ 2 * ∑ y : Y, ‖v y‖ ^ 2) :
    |∑ x : X, ∑ y : Y, Ψ x y * P.tree.evalBias P.state (encX x) (encY y)| ≤
      Real.sqrt P.tree.treeFactor * B * Real.sqrt (Fintype.card X * Fintype.card Y) := by
  let hH := P.isDensity.posSemidef.isHermitian
  let lam : Fin P.dA × Fin P.dB → ℝ := hH.eigenvalues
  have hlam_nn (k : Fin P.dA × Fin P.dB) : 0 ≤ lam k := P.isDensity.posSemidef.eigenvalues_nonneg k
  have hlam_sum : ∑ k, lam k = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [P.isDensity.trace_eq_one] at ht
    have hc : ((∑ k, lam k : ℝ) : ℂ) = 1 := by push_cast; exact ht.symm
    exact Complex.ofReal_eq_one.mp hc
  let U : Matrix (Fin P.dA × Fin P.dB) (Fin P.dA × Fin P.dB) ℂ := hH.eigenvectorUnitary
  let φ (k : Fin P.dA × Fin P.dB) : Fin P.dA × Fin P.dB → ℂ := fun p => U p k
  have hstate_decomp : P.state = ∑ k, ((lam k : ℝ) : ℂ) •
      Matrix.of (fun p q => φ k p * star (φ k q)) := by
    have hspec : P.state = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := hH.spectral_theorem
    rw [hspec]
    ext p q
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [φ, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have htrace_pure (A : Matrix (Fin P.dA) (Fin P.dA) ℂ) (Bmat : Matrix (Fin P.dB) (Fin P.dB) ℂ)
      (hA : A.IsHermitian) (k : Fin P.dA × Fin P.dB) :
      ((A ⊗ₖ Bmat) * Matrix.of (fun p q => φ k p * star (φ k q))).trace =
        star ((A ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ φ k) ⬝ᵥ
          (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ Bmat) *ᵥ φ k) := by
    have h1 : A ⊗ₖ Bmat = (A ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *
        ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ Bmat) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hAh : (A ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ))ᴴ =
        A ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, hA.eq]
    rw [star_mulVec, dotProduct_mulVec, hAh, vecMul_vecMul, ← h1, ← dotProduct_mulVec]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  -- Index set `Idx = (Fin dA × Fin dB) × Leaf × (Fin dA × Fin dB)`.
  let Idx := (Fin P.dA × Fin P.dB) × TwoWayTree.Leaf P.tree × (Fin P.dA × Fin P.dB)
  let cA (ℓ : TwoWayTree.Leaf P.tree) : ℝ :=
    Real.sqrt (TwoWayTree.weightA P.tree ℓ : ℝ)
  let cB (ℓ : TwoWayTree.Leaf P.tree) : ℝ :=
    (Real.sqrt (TwoWayTree.weightA P.tree ℓ : ℝ))⁻¹
  let u (x : X) (idx : Idx) : ℂ :=
    ((Real.sqrt (lam idx.1) * cA idx.2.1 : ℝ) : ℂ) *
      ((TwoWayTree.aliceOp P.tree (encX x) idx.2.1 ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ
        φ idx.1) idx.2.2
  let v (y : Y) (idx : Idx) : ℂ :=
    ((Real.sqrt (lam idx.1) * cB idx.2.1 : ℝ) : ℂ) *
      (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ TwoWayTree.bobBiasOp P.tree (encY y) idx.2.1) *ᵥ
        φ idx.1) idx.2.2
  -- Show the correlation equals `Re (∑ idx, ∑ x, ∑ y, Ψ x y * star (u x idx) * v y idx)`.
  have hcorr_eq :
      ∑ x : X, ∑ y : Y, Ψ x y * P.tree.evalBias P.state (encX x) (encY y) =
        (∑ idx : Idx, ∑ x : X, ∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx).re := by
    have hxy (x : X) (y : Y) :
        (P.tree.evalBias P.state (encX x) (encY y) : ℝ) =
          (∑ idx : Idx, star (u x idx) * v y idx).re := by
      rw [P.tree.evalBias_eq_sum_leaves P.state (encX x) (encY y), ← Complex.re_sum]
      congr 1
      rw [Fintype.sum_prod_type (f := fun idx : (Fin P.dA × Fin P.dB) ×
        (TwoWayTree.Leaf P.tree × (Fin P.dA × Fin P.dB)) => star (u x idx) * v y idx)]
      simp_rw [Fintype.sum_prod_type (f := fun q : TwoWayTree.Leaf P.tree ×
        (Fin P.dA × Fin P.dB) => _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hstate_decomp, Matrix.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, trace_smul,
        htrace_pure _ _ (TwoWayTree.aliceOp_posSemidef P.tree (encX x) ℓ).isHermitian k]
      simp only [dotProduct, Pi.star_apply, u, v, star_mul', Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hlam_sq : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) =
          ((lam k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn k)]
      have hcAB : ((cA ℓ : ℝ) : ℂ) * ((cB ℓ : ℝ) : ℂ) = 1 := by
        have hw_pos : (0 : ℝ) < Real.sqrt (TwoWayTree.weightA P.tree ℓ : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (TwoWayTree.weightA_pos P.tree ℓ))
        rw [← Complex.ofReal_mul]
        simp only [cA, cB, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one]
      have hprod : ((Real.sqrt (lam k) * cA ℓ : ℝ) : ℂ) *
          ((Real.sqrt (lam k) * cB ℓ : ℝ) : ℂ) = ((lam k : ℝ) : ℂ) := by
        push_cast
        calc
          (Real.sqrt (lam k) : ℂ) * (cA ℓ : ℂ) * ((Real.sqrt (lam k) : ℂ) * (cB ℓ : ℂ))
              = ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) *
                  ((cA ℓ : ℂ) * (cB ℓ : ℂ)) := by ring
          _ = ((lam k : ℝ) : ℂ) := by rw [hlam_sq, hcAB, mul_one]
      calc
        ((lam k : ℝ) : ℂ) *
            ((starRingEnd ℂ)
                (((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ 1) *ᵥ φ k) p) *
              (((1 ⊗ₖ TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k) p))
            = (((Real.sqrt (lam k) * cA ℓ : ℝ) : ℂ) *
                ((Real.sqrt (lam k) * cB ℓ : ℝ) : ℂ)) *
              ((starRingEnd ℂ)
                  (((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ 1) *ᵥ φ k) p) *
                (((1 ⊗ₖ TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k) p)) := by rw [hprod]
        _ = _ := by ring
    simp_rw [hxy]
    rw [Complex.re_sum]
    have hswap : ∀ x : X, ∑ y : Y, Ψ x y * (∑ idx : Idx, star (u x idx) * v y idx).re =
        ∑ idx : Idx, (∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx).re := fun x => by
      simp_rw [Complex.re_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Complex.re_sum]
  -- Bound norm of the sum by Cauchy–Schwarz + `hSpec`.
  have hnorm_bound :
      ‖∑ idx : Idx, ∑ x : X, ∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx‖ ≤
        B * Real.sqrt (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
          Real.sqrt (∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2) := by
    have hrew : ∑ idx : Idx, ∑ x : X, ∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx =
        ∑ idx : Idx, ∑ x : X, star (u x idx) * (∑ y : Y, (Ψ x y : ℂ) * v y idx) := by
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    have htri : ‖∑ idx : Idx, ∑ x : X, star (u x idx) * (∑ y : Y, (Ψ x y : ℂ) * v y idx)‖ ≤
        ∑ idx : Idx, ∑ x : X, ‖u x idx‖ * ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Idx × X))
      (fun q => ‖u q.2 q.1‖) (fun q => ‖∑ y : Y, (Ψ q.2 y : ℂ) * v y q.1‖)
    simp only [Fintype.sum_prod_type] at hcs
    have hspec_sum : ∑ idx : Idx, ∑ x : X, ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖ ^ 2 ≤
        B ^ 2 * ∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun idx _ => hSpec (fun y => v y idx)
    have hnn1 : 0 ≤ ∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_sum : 0 ≤ ∑ idx : Idx, ∑ x : X, ‖u x idx‖ * ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (∑ idx : Idx, ∑ x : X, ‖u x idx‖ * ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖) ^ 2 ≤
        (B * Real.sqrt (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
          Real.sqrt (∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2)) ^ 2 := by
      calc
        (∑ idx : Idx, ∑ x : X, ‖u x idx‖ * ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖) ^ 2
            ≤ (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
                (∑ idx : Idx, ∑ x : X, ‖∑ y : Y, (Ψ x y : ℂ) * v y idx‖ ^ 2) := hcs
        _ ≤ (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
              (B ^ 2 * ∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hspec_sum hnn1
        _ = (B * Real.sqrt (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
              Real.sqrt (∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]; ring
    have hrhs_nn : 0 ≤ B * Real.sqrt (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
        Real.sqrt (∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2) := by positivity
    exact htri.trans (by nlinarith)
  -- Bound `∑ idx, ‖u x idx‖² ≤ treeFactor` for every `x`.
  have hu_bound (x : X) : ∑ idx : Idx, ‖u x idx‖ ^ 2 ≤ P.tree.treeFactor := by
    rw [Fintype.sum_prod_type (f := fun idx : (Fin P.dA × Fin P.dB) ×
      (TwoWayTree.Leaf P.tree × (Fin P.dA × Fin P.dB)) => ‖u x idx‖ ^ 2)]
    simp_rw [Fintype.sum_prod_type (f := fun q : TwoWayTree.Leaf P.tree ×
      (Fin P.dA × Fin P.dB) => _)]
    have hstep : ∑ k : Fin P.dA × Fin P.dB, ∑ ℓ : TwoWayTree.Leaf P.tree,
        ∑ p : Fin P.dA × Fin P.dB, ‖u x (k, ℓ, p)‖ ^ 2 =
        ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ) *
          (((TwoWayTree.aliceOp P.tree (encX x) ℓ * TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
            (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hstate_decomp, Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA_h := (TwoWayTree.aliceOp_posSemidef P.tree (encX x) ℓ).isHermitian
      have hmul_eq : ((TwoWayTree.aliceOp P.tree (encX x) ℓ *
          TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) =
          (TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ))ᴴ *
          (TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) := by
        rw [conjTranspose_kronecker, conjTranspose_one, hA_h.eq, ← mul_kronecker_mul,
          Matrix.one_mul]
      have hdot : ∑ p : Fin P.dA × Fin P.dB, ‖u x (k, ℓ, p)‖ ^ 2 =
          lam k * (TwoWayTree.weightA P.tree ℓ : ℝ) *
            (star ((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ φ k) ⬝ᵥ
              ((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ φ k)).re := by
        simp only [u, norm_mul, Complex.norm_real, mul_pow, ← Finset.mul_sum, cA]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hlam_nn k), Real.sq_sqrt (Nat.cast_nonneg (TwoWayTree.weightA P.tree ℓ))]
        congr 1
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hdot, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have htr : (((TwoWayTree.aliceOp P.tree (encX x) ℓ *
          TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *
          Matrix.of (fun p q => φ k p * star (φ k q))).trace =
          star ((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ
              (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ φ k) ⬝ᵥ
            ((TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ
              (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) *ᵥ φ k) := by
        rw [hmul_eq, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
          mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [htr]
      ring
    rw [hstep]
    calc
      ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ) *
          (((TwoWayTree.aliceOp P.tree (encX x) ℓ * TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
            (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re
          ≤ ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ) *
              (((TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re := by
            refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hdiff : ((TwoWayTree.aliceOp P.tree (encX x) ℓ -
                TwoWayTree.aliceOp P.tree (encX x) ℓ * TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)).PosSemidef :=
              (Matrix.le_iff.mp (TwoWayTree.aliceOp_sq_le P.tree (encX x) ℓ)).kronecker
                Matrix.PosSemidef.one
            have hge := (Complex.nonneg_iff.mp
              (posSemidef_mul_trace_nonneg hdiff P.isDensity.posSemidef)).1
            have hsub : (TwoWayTree.aliceOp P.tree (encX x) ℓ -
                TwoWayTree.aliceOp P.tree (encX x) ℓ * TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ) =
                (TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) -
                ((TwoWayTree.aliceOp P.tree (encX x) ℓ * TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                  (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) := by
              ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]
            rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hge
            linarith
      _ ≤ ∑ ℓ : TwoWayTree.Leaf P.tree, (P.tree.treeFactor : ℝ) *
            ((TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ *
              (((TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            have hnn : 0 ≤ (((TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re :=
              (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg
                ((TwoWayTree.aliceOp_posSemidef P.tree (encX x) ℓ).kronecker Matrix.PosSemidef.one)
                P.isDensity.posSemidef)).1
            have hwB_pos : (0 : ℝ) < TwoWayTree.weightB P.tree ℓ :=
              Nat.cast_pos.mpr (TwoWayTree.weightB_pos P.tree ℓ)
            have hle_wt : (TwoWayTree.weightA P.tree ℓ : ℝ) ≤
                (P.tree.treeFactor : ℝ) * (TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ := by
              rw [le_mul_inv_iff₀ hwB_pos]
              exact_mod_cast TwoWayTree.weightA_mul_weightB_le P.tree ℓ
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hle_wt hnn
      _ = (P.tree.treeFactor : ℝ) *
            ((∑ ℓ : TwoWayTree.Leaf P.tree,
              (((TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ : ℂ) •
                TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) * P.state).trace.re := by
            rw [← Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
            congr 1
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hsm : (((TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ : ℂ) •
                TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ) =
                ((TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ : ℂ) •
                  (TwoWayTree.aliceOp P.tree (encX x) ℓ ⊗ₖ
                    (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)) := by
              ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_assoc]
            rw [hsm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
              Complex.re_ofReal_mul]
      _ = P.tree.treeFactor := by
            have hsum1 : ∑ ℓ : TwoWayTree.Leaf P.tree,
                (((TwoWayTree.weightB P.tree ℓ : ℝ)⁻¹ : ℂ) •
                  TwoWayTree.aliceOp P.tree (encX x) ℓ) ⊗ₖ
                  (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ) = 1 := by
              ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
              rw [Matrix.sum_apply]
              simp only [kroneckerMap_apply, ← Finset.sum_mul, ← Matrix.sum_apply,
                TwoWayTree.sum_aliceOp_weighted P.tree (encX x), Matrix.one_apply, Prod.mk.injEq]
              by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
            rw [hsum1, Matrix.one_mul, P.isDensity.trace_eq_one, Complex.one_re, mul_one]
  -- Bound `∑ idx, ‖v y idx‖² ≤ 1` for every `y`.
  have hv_bound (y : Y) : ∑ idx : Idx, ‖v y idx‖ ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type (f := fun idx : (Fin P.dA × Fin P.dB) ×
      (TwoWayTree.Leaf P.tree × (Fin P.dA × Fin P.dB)) => ‖v y idx‖ ^ 2)]
    simp_rw [Fintype.sum_prod_type (f := fun q : TwoWayTree.Leaf P.tree ×
      (Fin P.dA × Fin P.dB) => _)]
    have hstep : ∑ k : Fin P.dA × Fin P.dB, ∑ ℓ : TwoWayTree.Leaf P.tree,
        ∑ p : Fin P.dA × Fin P.dB, ‖v y (k, ℓ, p)‖ ^ 2 =
        ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ *
          (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
            (TwoWayTree.bobBiasOp P.tree (encY y) ℓ * TwoWayTree.bobBiasOp P.tree (encY y) ℓ)) *
              P.state).trace.re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hstate_decomp, Matrix.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hB_h := TwoWayTree.bobBiasOp_isHermitian P.tree (encY y) ℓ
      have hmul_eq : ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
          (TwoWayTree.bobBiasOp P.tree (encY y) ℓ * TwoWayTree.bobBiasOp P.tree (encY y) ℓ)) =
          ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ TwoWayTree.bobBiasOp P.tree (encY y) ℓ)ᴴ *
          ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ TwoWayTree.bobBiasOp P.tree (encY y) ℓ) := by
        rw [conjTranspose_kronecker, conjTranspose_one, hB_h.eq, ← mul_kronecker_mul,
          Matrix.one_mul]
      have hdot : ∑ p : Fin P.dA × Fin P.dB, ‖v y (k, ℓ, p)‖ ^ 2 =
          lam k * (TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ *
            (star (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k) ⬝ᵥ
              (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k)).re := by
        simp only [v, norm_mul, Complex.norm_real, mul_pow, ← Finset.mul_sum, cB]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          Real.sq_sqrt (hlam_nn k), inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg (TwoWayTree.weightA P.tree ℓ))]
        congr 1
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hdot, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have htr : (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
          (TwoWayTree.bobBiasOp P.tree (encY y) ℓ * TwoWayTree.bobBiasOp P.tree (encY y) ℓ)) *
          Matrix.of (fun p q => φ k p * star (φ k q))).trace =
          star (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
              TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k) ⬝ᵥ
            (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
              TwoWayTree.bobBiasOp P.tree (encY y) ℓ) *ᵥ φ k) := by
        rw [hmul_eq, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
          mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [htr]
      ring
    rw [hstep]
    calc
      ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ *
          (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
            (TwoWayTree.bobBiasOp P.tree (encY y) ℓ * TwoWayTree.bobBiasOp P.tree (encY y) ℓ)) *
              P.state).trace.re
          ≤ ∑ ℓ : TwoWayTree.Leaf P.tree, (TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ *
              (((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                TwoWayTree.bobTotalOp P.tree (encY y) ℓ) * P.state).trace.re := by
            refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_
              (inv_nonneg.mpr (Nat.cast_nonneg _))
            have hdiff : ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                (TwoWayTree.bobTotalOp P.tree (encY y) ℓ -
                  TwoWayTree.bobBiasOp P.tree (encY y) ℓ *
                    TwoWayTree.bobBiasOp P.tree (encY y) ℓ)).PosSemidef :=
              Matrix.PosSemidef.one.kronecker
                (Matrix.le_iff.mp (TwoWayTree.bobBiasOp_sq_le_bobTotalOp P.tree (encY y) ℓ))
            have hge := (Complex.nonneg_iff.mp
              (posSemidef_mul_trace_nonneg hdiff P.isDensity.posSemidef)).1
            have hsub : (1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                (TwoWayTree.bobTotalOp P.tree (encY y) ℓ -
                  TwoWayTree.bobBiasOp P.tree (encY y) ℓ *
                    TwoWayTree.bobBiasOp P.tree (encY y) ℓ) =
                ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                  TwoWayTree.bobTotalOp P.tree (encY y) ℓ) -
                ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                  (TwoWayTree.bobBiasOp P.tree (encY y) ℓ *
                    TwoWayTree.bobBiasOp P.tree (encY y) ℓ)) := by
              ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub]
            rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hge
            linarith
      _ = ((∑ ℓ : TwoWayTree.Leaf P.tree,
            (1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
              (((TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ : ℂ) •
                TwoWayTree.bobTotalOp P.tree (encY y) ℓ)) * P.state).trace.re := by
            rw [Finset.sum_mul, trace_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hsm : (1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                (((TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ : ℂ) •
                  TwoWayTree.bobTotalOp P.tree (encY y) ℓ) =
                ((TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ : ℂ) •
                  ((1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                    TwoWayTree.bobTotalOp P.tree (encY y) ℓ) := by
              ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_left_comm]
            rw [hsm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
              Complex.re_ofReal_mul]
      _ = 1 := by
            have hsum1 : ∑ ℓ : TwoWayTree.Leaf P.tree,
                (1 : Matrix (Fin P.dA) (Fin P.dA) ℂ) ⊗ₖ
                  (((TwoWayTree.weightA P.tree ℓ : ℝ)⁻¹ : ℂ) •
                    TwoWayTree.bobTotalOp P.tree (encY y) ℓ) = 1 := by
              ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
              rw [Matrix.sum_apply]
              simp only [kroneckerMap_apply, ← Finset.mul_sum, ← Matrix.sum_apply,
                TwoWayTree.sum_bobTotalOp_weighted P.tree (encY y), Matrix.one_apply, Prod.mk.injEq]
              by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
            rw [hsum1, Matrix.one_mul, P.isDensity.trace_eq_one, Complex.one_re]
  -- Combine `hcorr_eq`, `hnorm_bound`, `hu_bound`, `hv_bound`.
  have hsumU : ∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2 ≤ Fintype.card X * P.tree.treeFactor := by
    rw [Finset.sum_comm]
    calc
      ∑ x : X, ∑ idx : Idx, ‖u x idx‖ ^ 2 ≤ ∑ _x : X, (P.tree.treeFactor : ℝ) :=
        Finset.sum_le_sum fun x _ => hu_bound x
      _ = Fintype.card X * P.tree.treeFactor := by simp
  have hsumV : ∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2 ≤ Fintype.card Y := by
    rw [Finset.sum_comm]
    calc
      ∑ y : Y, ∑ idx : Idx, ‖v y idx‖ ^ 2 ≤ ∑ _y : Y, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => hv_bound y
      _ = Fintype.card Y := by simp
  rw [hcorr_eq]
  calc
    |(∑ idx : Idx, ∑ x : X, ∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx).re|
        ≤ ‖∑ idx : Idx, ∑ x : X, ∑ y : Y, (Ψ x y : ℂ) * star (u x idx) * v y idx‖ :=
          Complex.abs_re_le_norm _
    _ ≤ B * Real.sqrt (∑ idx : Idx, ∑ x : X, ‖u x idx‖ ^ 2) *
          Real.sqrt (∑ idx : Idx, ∑ y : Y, ‖v y idx‖ ^ 2) := hnorm_bound
    _ ≤ B * Real.sqrt (Fintype.card X * P.tree.treeFactor) * Real.sqrt (Fintype.card Y) := by
          gcongr
    _ = Real.sqrt P.tree.treeFactor * B * Real.sqrt (Fintype.card X * Fintype.card Y) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
          ring

/-! ### Inner product mod 2 lower bounds (Cleve 1998, Nayak–Salzman 2002, `cor:smpbound`) -/

/-- Mod-2 inner product function `IP(x, y) = ∑_i x_i y_i mod 2` (Section 2.2, L545). -/
@[expose] def ipFunc {n : ℕ} (x y : BitString n) : Bool :=
  x ⬝ᵥ y

/-- Inner product equals the `BitString` dot product `x ⬝ᵥ y`. -/
theorem ipFunc_eq_dotProduct {n : ℕ} (x y : BitString n) : ipFunc x y = x ⬝ᵥ y := rfl

/-- On length-0 strings, `ipFunc x y = false`. -/
@[simp] theorem ipFunc_zero_dim (x y : BitString 0) : ipFunc x y = false := rfl

/-- Sharp lower bound `n + 2 log₂(1 - 2 ε) ≤ C*_ε(IP_n)` for all `ε < 1/2`. -/
theorem twoWay_ip_lower_bound (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) + 2 * Real.logb 2 (1 - 2 * ε) ≤ twoWayStarComplexity (ipFunc (n := n)) ε := by
  have h12ε : 0 < 1 - 2 * ε := by linarith
  refine le_twoWayStarComplexity_of_forall ?_ ?_
  · exact ⟨(trivialSMPProtocol (ipFunc (n := n))).toOneWay.toTwoWay,
      by
        have h1 := (trivialSMPProtocol (ipFunc (n := n))).toOneWay.toTwoWay_isAvgCorrect
          (f := ipFunc) (ε := ε) (δ := 0) (by linarith)
          (by
            have htriv := (EntangledSMPProtocol.isCorrect_iff ..).mp
              (trivialSMPProtocol_isCorrect (ipFunc (n := n)) hε0 le_rfl)
            obtain ⟨S, hSc, hSp⟩ := htriv
            exact ⟨S, hSc, fun p hp => by
              rw [EntangledSMPProtocol.toOneWay_outputProb]; exact hSp p hp⟩)
        simpa using h1⟩
  · intro P hP
    -- Apply `twoWay_testMatrix_bound` to the Hadamard matrix `Ψ x y = signVal (x ⬝ᵥ y)`.
    let Ψ : Matrix (BitString n) (BitString n) ℝ := fun x y => signVal (ipFunc x y)
    have hSpec (v : BitString n → ℂ) :
        ∑ x : BitString n, ‖∑ y : BitString n, (Ψ x y : ℂ) * v y‖ ^ 2 ≤
          Real.sqrt ((2 : ℝ) ^ n) ^ 2 * ∑ y : BitString n, ‖v y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have heq : ∑ x : BitString n, ‖∑ y : BitString n, (Ψ x y : ℂ) * v y‖ ^ 2 =
          (2 : ℝ) ^ n * ∑ y : BitString n, ‖v y‖ ^ 2 := by
        have hre : ∑ x : BitString n, (∑ y : BitString n, Ψ x y * (v y).re) ^ 2 =
            (2 : ℝ) ^ n * ∑ y : BitString n, (v y).re ^ 2 := by
          have h := sum_sq_sum_mul_signVal_dotProduct (ι := Fin n) (fun y => (v y).re)
          simpa [Ψ, ipFunc, mul_comm, dotProduct_comm, Fintype.card_fin] using h
        have him : ∑ x : BitString n, (∑ y : BitString n, Ψ x y * (v y).im) ^ 2 =
            (2 : ℝ) ^ n * ∑ y : BitString n, (v y).im ^ 2 := by
          have h := sum_sq_sum_mul_signVal_dotProduct (ι := Fin n) (fun y => (v y).im)
          simpa [Ψ, ipFunc, mul_comm, dotProduct_comm, Fintype.card_fin] using h
        have hnorm_sum (x : BitString n) :
            ‖∑ y : BitString n, (Ψ x y : ℂ) * v y‖ ^ 2 =
              (∑ y : BitString n, Ψ x y * (v y).re) ^ 2 +
              (∑ y : BitString n, Ψ x y * (v y).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, sq]
        have hnorm_v (y : BitString n) : ‖v y‖ ^ 2 = (v y).re ^ 2 + (v y).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        simp_rw [hnorm_sum, hnorm_v, Finset.sum_add_distrib, hre, him, mul_add]
      exact heq.le
    have hbound := twoWay_testMatrix_bound P id id Ψ (Real.sqrt_nonneg _) hSpec
    have hlower : (1 - 2 * ε) * (2 : ℝ) ^ (2 * n) ≤
        ∑ x : BitString n, ∑ y : BitString n, Ψ x y * P.tree.evalBias P.state x y := by
      have hterm (x y : BitString n) :
          Ψ x y * P.tree.evalBias P.state x y = 2 * P.outputProb x y (ipFunc x y) - 1 :=
        P.tree.signVal_mul_evalBias P.isDensity x y (ipFunc x y)
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hones : ∑ _x : BitString n, ∑ _y : BitString n, (1 : ℝ) = (2 : ℝ) ^ (2 * n) := by
        simp [two_mul, pow_add]
      rw [hones]
      rw [EntangledTwoWayProtocol.isAvgCorrect_iff] at hP
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
      rw [le_div_iff₀ hpow] at hP
      linarith
    have hcards : Real.sqrt ((Fintype.card (BitString n) : ℝ) * Fintype.card (BitString n)) =
        (2 : ℝ) ^ n := by
      simp [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    rw [hcards] at hbound
    have hcomb : (1 - 2 * ε) * (2 : ℝ) ^ (2 * n) ≤
        Real.sqrt P.tree.treeFactor * Real.sqrt ((2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
      hlower.trans ((le_abs_self _).trans hbound)
    have hsq_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [two_mul, pow_add]
    have hstep1 : (1 - 2 * ε) * (2 : ℝ) ^ n ≤
        Real.sqrt P.tree.treeFactor * Real.sqrt ((2 : ℝ) ^ n) := by
      rw [h2n] at hcomb
      nlinarith
    have hstep2 : (1 - 2 * ε) ^ 2 * (2 : ℝ) ^ n ≤ P.tree.treeFactor := by
      have hsq := mul_self_le_mul_self (by positivity) hstep1
      have hlhs : ((1 - 2 * ε) * (2 : ℝ) ^ n) * ((1 - 2 * ε) * (2 : ℝ) ^ n) =
          (1 - 2 * ε) ^ 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by ring
      have hrhs : (Real.sqrt P.tree.treeFactor * Real.sqrt ((2 : ℝ) ^ n)) *
          (Real.sqrt P.tree.treeFactor * Real.sqrt ((2 : ℝ) ^ n)) =
          (P.tree.treeFactor : ℝ) * (2 : ℝ) ^ n := by
        calc
          _ = (Real.sqrt P.tree.treeFactor * Real.sqrt P.tree.treeFactor) *
              (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) := by ring
          _ = (P.tree.treeFactor : ℝ) * (2 : ℝ) ^ n := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (by positivity)]
      rw [hlhs, hrhs] at hsq
      nlinarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hstep2
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    rw [EntangledTwoWayProtocol.cost_eq]
    linarith

/-- Auxiliary real inequality: `n + 2 log₂ β ≥ β⁴ n - 1/2` whenever `β ∈ (0, 1]` and
`0 < β⁴ n - 1/2` (and similarly for `(1/2) β² n - 1/2`). -/
private theorem beta_pow_four_le_of_log_bound {n : ℕ} {β c : ℝ}
    (hc0 : 0 ≤ c) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlog : (n : ℝ) + 2 * Real.logb 2 β ≤ c) :
    β ^ 4 * n - 1 / 2 ≤ c := by
  by_cases hneg : β ^ 4 * n - 1 / 2 ≤ 0
  · exact hneg.trans hc0
  · push Not at hneg
    have hn_pos : (1 : ℝ) ≤ n := by
      by_contra h
      have hn0 : n = 0 := by
        have : (n : ℝ) < 1 := lt_of_not_ge h
        have : n < 1 := by exact_mod_cast this
        omega
      subst hn0; simp at hneg; linarith
    -- Show `β⁴ n - 1/2 ≤ n + 2 log₂ β`, i.e., `2 log₂(1/β) ≤ (1 - β⁴) n + 1/2`.
    -- Using `ln x ≤ x - 1` on `x = (1 / β) ^ 4`? Even sharper:
    -- `log₂(1/β) = (1/4) log₂(1/β⁴) ≤ (1/(4 ln 2)) (1/β⁴ - 1)` is too weak when `β` is small;
    -- instead use `t = 2 n β⁴ > 1`! Since `2 log₂ β = (1/2) log₂(t / (2n))`:
    -- we want `(1 - t / (2n)) n + (1/2) log₂ t - (1/2) log₂(2n) + 1/2 ≥ 0`,
    -- i.e. `n + (1/2) log₂ t + 1/2 ≥ t/2 + (1/2) log₂(2n)`.
    -- Wait: `t = 2 n β⁴ ≤ 2 n` and `t > 1`!
    -- Compare `(1 - β⁴) n` vs `(1/2) log₂(1/β⁴)` using `log₂ u ≤ u - 1`?
    -- Check `u = β⁻⁴ ≥ 1`: if `β⁴ ≤ 1/2`, `2 n β⁴ ≤ n`, while `log₂(2n) ≤ 2n`? Let's do directly!
    -- Let `x = β⁴ ∈ (1/(2n), 1]`. Then `f(x) = n(1 - x) + (1/2) log₂ x + 1/2` is concave
    -- on `(0, 1]`, so its minimum on `[1/(2n), 1]` is attained at an endpoint:
    -- `f(1) = 1/2 > 0` and `f(1/(2n)) = n - (1/2) log₂(2n) ≥ 1 - 1/2 = 1/2 > 0`.
    let x : ℝ := β ^ 4
    have hx_pos : 0 < x := pow_pos hβ0 4
    have hx_le : x ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have hx_ge : (2 * (n : ℝ))⁻¹ ≤ x := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    -- Concavity of `Real.log` on `(0, ∞)` gives `log x ≥ (1 - t) log a + t log 1` where
    -- `a = (2n)⁻¹`, `x = (1 - t) a + t · 1`!
    let a : ℝ := (2 * (n : ℝ))⁻¹
    have ha_pos : 0 < a := by positivity
    have ha_lt1 : a < 1 := by
      have : (1 : ℝ) < 2 * n := by linarith
      exact inv_lt_one_of_one_lt₀ this
    have h1a_pos : 0 < 1 - a := by linarith
    let θ : ℝ := (x - a) / (1 - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx_ge) h1a_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one h1a_pos).mpr (by linarith)
    have hx_comb : (1 - θ) * a + θ * 1 = x := by
      dsimp only [θ]; field_simp [h1a_pos.ne']; ring
    have hlog_conc : (1 - θ) * Real.log a + θ * Real.log 1 ≤ Real.log x := by
      have hc := strictConcaveOn_log_Ioi.concaveOn
      have hmem1 : a ∈ Set.Ioi (0 : ℝ) := ha_pos
      have hmem2 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
      have h := hc.2 hmem1 hmem2 (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simpa only [smul_eq_mul, hx_comb] using h
    rw [Real.log_one, mul_zero, add_zero] at hlog_conc
    -- Also `log (2n) ≤ 2 n * log 2` (in fact `2n ≤ 2^(2n)` so `log(2n) ≤ 2n log 2`)!
    have h2n_le : (2 * n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have hnat : 2 * n ≤ 2 ^ (2 * n) := (Nat.lt_two_pow_self).le
      exact_mod_cast hnat
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * (n : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by positivity) h2n_le
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hloga : Real.log a = -Real.log (2 * (n : ℝ)) := by dsimp only [a]; rw [Real.log_inv]
    rw [hloga] at hlog_conc
    have hlogx_bound : -(1 - θ) * (2 * (n : ℝ)) ≤ Real.logb 2 x := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      have h1 : -(1 - θ) * (2 * (n : ℝ) * Real.log 2) ≤ (1 - θ) * (-Real.log (2 * (n : ℝ))) := by
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
        nlinarith
      linarith
    have hlogx_eq : Real.logb 2 x = 4 * Real.logb 2 β := by
      dsimp only [x]; rw [Real.logb_pow]; norm_num
    have h1θ_val : 1 - θ = (1 - x) / (1 - a) := by
      dsimp only [θ]; field_simp [h1a_pos.ne']; ring
    have h1θ_mul : (1 - θ) * (n : ℝ) ≤ (1 - x) * (n : ℝ) + 1 / 2 := by
      rw [h1θ_val]
      have h1a : 1 - a = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
        dsimp only [a]; field_simp [(by positivity : (2 * (n : ℝ)) ≠ 0)]
      have h2n1 : 0 < 2 * (n : ℝ) - 1 := by linarith
      rw [h1a]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h2n1]
      have hx_diff : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
      nlinarith
    have hfinal : β ^ 4 * (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 2 * Real.logb 2 β := by
      have : -(1 - θ) * (n : ℝ) ≤ 2 * Real.logb 2 β := by linarith
      have hx' : β ^ 4 = x := rfl
      rw [hx']
      linarith
    exact hfinal.trans hlog

/-- Auxiliary real inequality: `n + 2 log₂ β ≥ (1/2) β² n - 1/2` whenever `β ∈ (0, 1]`. -/
private theorem half_beta_sq_le_of_log_bound {n : ℕ} {β c : ℝ}
    (hc0 : 0 ≤ c) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlog : (n : ℝ) + 2 * Real.logb 2 β ≤ c) :
    (1 / 2) * β ^ 2 * n - 1 / 2 ≤ c := by
  by_cases hneg : (1 / 2) * β ^ 2 * n - 1 / 2 ≤ 0
  · exact hneg.trans hc0
  · push Not at hneg
    have hn_pos : (1 : ℝ) ≤ n := by
      by_contra h
      have hn0 : n = 0 := by
        have : (n : ℝ) < 1 := lt_of_not_ge h
        have : n < 1 := by exact_mod_cast this
        omega
      subst hn0; simp at hneg; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let x : ℝ := β ^ 2
    have hx_pos : 0 < x := pow_pos hβ0 2
    have hx_le : x ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have hx_ge : (n : ℝ)⁻¹ ≤ x := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    by_cases hn1 : n = 1
    · subst hn1
      have hβ2 : 1 ≤ x := by simpa using hx_ge
      have hx1 : x = 1 := le_antisymm hx_le hβ2
      have hβ_eq1 : β = 1 := by nlinarith
      rw [hβ_eq1] at hlog ⊢
      simp at hlog ⊢
      linarith
    · have hn2 : (2 : ℝ) ≤ n := by
        have : 2 ≤ n := by
          have : 1 ≤ n := by exact_mod_cast hn_pos
          omega
        exact_mod_cast this
      let a : ℝ := (n : ℝ)⁻¹
      have ha_pos : 0 < a := by positivity
      have ha_lt1 : a < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have h1a_pos : 0 < 1 - a := by linarith
      let θ : ℝ := (x - a) / (1 - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx_ge) h1a_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one h1a_pos).mpr (by linarith)
      have hx_comb : (1 - θ) * a + θ * 1 = x := by
        dsimp only [θ]; field_simp [h1a_pos.ne']; ring
      have hlog_conc : (1 - θ) * Real.log a + θ * Real.log 1 ≤ Real.log x := by
        have hc := strictConcaveOn_log_Ioi.concaveOn
        have h := hc.2 ha_pos (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
          (sub_nonneg.mpr hθ1) hθ0 (by ring)
        simpa only [smul_eq_mul, hx_comb] using h
      rw [Real.log_one, mul_zero, add_zero, show Real.log a = -Real.log n by simp [a, Real.log_inv]]
        at hlog_conc
      have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have hlogn : Real.log n ≤ (n : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) hn_le_pow
        rwa [Real.log_pow] at h
      have hlogx_bound : -(1 - θ) * (n : ℝ) ≤ Real.logb 2 x := by
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
        nlinarith
      have hlogx_eq : Real.logb 2 x = 2 * Real.logb 2 β := by
        dsimp only [x]; rw [Real.logb_pow]; norm_num
      have h1θ_val : 1 - θ = (1 - x) / (1 - a) := by
        dsimp only [θ]; field_simp [h1a_pos.ne']; ring
      -- Need `(1 - θ) n ≤ n - (1/2) x n + 1/2`, i.e., `(1 - x) n / (1 - 1/n) ≤ (1 - x/2) n + 1/2`.
      have hstep : (1 - θ) * (n : ℝ) ≤ (n : ℝ) - (1 / 2) * x * (n : ℝ) + 1 / 2 := by
        rw [h1θ_val]
        have h1a : 1 - a = ((n : ℝ) - 1) / (n : ℝ) := by
          dsimp only [a]; field_simp [(by linarith : (n : ℝ) ≠ 0)]
        have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
        rw [h1a, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn1_pos]
        -- Need `(1 - x) n² ≤ (n - x n / 2 + 1/2)(n - 1)`, whose difference is
        -- `(1/2) x n² + (1/2) x n - (1/2) n - 1/2 ≥ 0` since `x n ≥ 1`.
        have hxn : 1 ≤ x * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hx_ge (by linarith : (0 : ℝ) ≤ n)
          rwa [inv_mul_cancel₀ (by linarith)] at this
        nlinarith
      have hfinal : (1 / 2) * β ^ 2 * (n : ℝ) - 1 / 2 ≤ (n : ℝ) + 2 * Real.logb 2 β := by
        have hx' : β ^ 2 = x := rfl
        rw [hx']
        linarith
      exact hfinal.trans hlog

/-- **Lemma (Cleve–van Dam–Nielsen–Tapp 1998, Section 5.2, L1126-1131)**:
`C*_ε(IP_n) ≥ max{(1/2)(1 - 2ε)², (1 - 2ε)⁴} · n - 1/2` for all `ε ∈ [0, 1/2]`. -/
theorem cleve_ip_lower_bound (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    max ((1 / 2) * (1 - 2 * ε) ^ 2) ((1 - 2 * ε) ^ 4) * n - 1 / 2 ≤
      twoWayStarComplexity (ipFunc (n := n)) ε := by
  have hc0 : 0 ≤ twoWayStarComplexity (ipFunc (n := n)) ε :=
    twoWayStarComplexity_nonneg _ _
  rcases eq_or_lt_of_le hε with rfl | hlt
  · norm_num; linarith
  · have hlog := twoWay_ip_lower_bound n hε0 hlt
    have hβ0 : 0 < 1 - 2 * ε := by linarith
    have hβ1 : 1 - 2 * ε ≤ 1 := by linarith
    have h1 := half_beta_sq_le_of_log_bound hc0 hβ0 hβ1 hlog
    have h2 := beta_pow_four_le_of_log_bound hc0 hβ0 hβ1 hlog
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg n), ← max_sub_sub_right]
    exact max_le (by linarith) (by linarith)

/-- **Lemma (Nayak–Salzman 2002, Corollary 4.3; Section 5.2, L1133-1138)**:
`C*_ε(IP_n) ≥ max{(1/2) n + 2 log₂(1 - 2ε), (1 - 2ε)⁴ n - 1/2}` for all `ε ∈ [0, 1/2)`. -/
theorem nayak_salzman_ip_lower_bound (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * ε)) ((1 - 2 * ε) ^ 4 * n - 1 / 2) ≤
      twoWayStarComplexity (ipFunc (n := n)) ε := by
  have hc0 : 0 ≤ twoWayStarComplexity (ipFunc (n := n)) ε :=
    twoWayStarComplexity_nonneg _ _
  have hlog := twoWay_ip_lower_bound n hε0 hε
  refine max_le ?_ (beta_pow_four_le_of_log_bound hc0 (by linarith) (by linarith) hlog)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Corollary (`cor:smpbound`, Section 5.2, L1140-1145)**:
`SMP*_{(ε, δ)}(IP_n) ≥ max{(1/2) n + 2 log₂(1 - 2 ε'), (1 - 2 ε')⁴ n - 1/2}` where
`ε' = δ + (1 - δ) ε < 1/2`. In particular, for `ε = 0` (`SMP*_{(0, δ)}(IP_n)`), `ε' = δ`. -/
theorem smpStar_ip_lower_bound (n : ℕ) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcomb : δ + (1 - δ) * ε < 1 / 2) :
    let ε' := δ + (1 - δ) * ε
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * ε')) ((1 - 2 * ε') ^ 4 * n - 1 / 2) ≤
      smpStarComplexity (ipFunc (n := n)) ε δ := by
  have hε'0 : 0 ≤ δ + (1 - δ) * ε := by nlinarith
  calc
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * (δ + (1 - δ) * ε)))
        ((1 - 2 * (δ + (1 - δ) * ε)) ^ 4 * n - 1 / 2)
        ≤ twoWayStarComplexity (ipFunc (n := n)) (δ + (1 - δ) * ε) :=
          nayak_salzman_ip_lower_bound n hε'0 hcomb
    _ ≤ oneWayStarComplexity (ipFunc (n := n)) ε δ :=
          twoWayStarComplexity_le_oneWayStarComplexity ipFunc hε0 hε1 hδ0
    _ ≤ smpStarComplexity (ipFunc (n := n)) ε δ :=
          oneWayStarComplexity_le_smpStarComplexity ipFunc hε0 hδ0

/-- Specialization of `cor:smpbound` matching the exact single-parameter display
`SMP*_{(0, δ)}(IP_n) ≥ max{(1/2) n + 2 log₂(1 - 2δ), (1 - 2δ)⁴ n - 1/2}`. -/
theorem smpStar_ip_lower_bound_zero_err (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    max ((1 / 2) * n + 2 * Real.logb 2 (1 - 2 * δ)) ((1 - 2 * δ) ^ 4 * n - 1 / 2) ≤
      smpStarComplexity (ipFunc (n := n)) 0 δ := by
  simpa using smpStar_ip_lower_bound n le_rfl (by norm_num) hδ0 (by linarith) (by simpa using hδ)

end Papers.arxiv_2402_18648
