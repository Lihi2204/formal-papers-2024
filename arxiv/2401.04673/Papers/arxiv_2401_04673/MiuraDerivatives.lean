module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.MiuraMaps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Jacobian of the Inverse Miura Map and Separation Curve Derivatives

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module computes the
action of the Jacobian matrix $D \mathfrak{M}_s^{-1}(\bar{\xi})$ on tangent vectors and derives
the partial derivative identities obtained by differentiating the unshifted and $s$-shifted block
separation curves with respect to $(\lambda_p, \mu_p)$ and $(\bar{\lambda}_p, \bar{\mu}_p)$.

## Main declarations

- **Coordinate calculus helpers**: `partialDeriv_pow_coord`, `shift_coeff_mul_inv_pow`.
- **Jacobian matrix action**: `coordJacobianMatrix_miuraInv_mulVec_extLam`,
  `coordJacobianMatrix_miuraInv_mulVec_extMu`,
  `coordJacobianMatrix_miuraInv_mulVec_extCasimir_lt`,
  `coordJacobianMatrix_miuraInv_mulVec_extCasimir_ge`.
- **Separation relation derivatives**: `partialDeriv_muBar_shifted_separation_eq`,
  `partialDeriv_mu_separation_eq`, `partialDeriv_lamBar_shifted_separation_eq`,
  `partialDeriv_lam_separation_eq`.

## Source correspondence

From `main.tex` (Appendix, lines 1832–2107):
- `\label{Ap1}`: `coordJacobianMatrix_miuraInv_mulVec_extLam`,
  `coordJacobianMatrix_miuraInv_mulVec_extMu`,
  `coordJacobianMatrix_miuraInv_mulVec_extCasimir_lt`,
  `coordJacobianMatrix_miuraInv_mulVec_extCasimir_ge`.
- `\label{Idbar}`, `\label{dwa}`: `partialDeriv_muBar_shifted_separation_eq`.
- `\label{Id}`, `\label{jedenprim}`: `partialDeriv_mu_separation_eq`.
- `\label{ip bar}`, `\label{inpbar}`: `partialDeriv_lamBar_shifted_separation_eq`.
- `\label{ip}`, `\label{inp}`: `partialDeriv_lam_separation_eq`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

section MiuraDerivatives

private lemma differentiableAt_twoVar {d : ℕ} {F : ℝ → ℝ → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1)) ![u x, v x])
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ F (u y) (v y)) x := by
  have huv : DifferentiableAt ℝ (fun y ↦ (![u y, v y] : Fin 2 → ℝ)) x :=
    differentiableAt_pi.mpr fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _
      · exact hu
      · exact hv
      · omega
  exact hF.comp x huv

private lemma partialDeriv_twoVar {d : ℕ} {F : ℝ → ℝ → ℝ} {u v : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1)) ![u x, v x])
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (q : Fin d) :
    partialDeriv q (fun y ↦ F (u y) (v y)) x =
      partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1)) ![u x, v x] * partialDeriv q u x +
      partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1)) ![u x, v x] *
        partialDeriv q v x := by
  have huv : DifferentiableAt ℝ (fun y ↦ (![u y, v y] : Fin 2 → ℝ)) x :=
    differentiableAt_pi.mpr fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | _
      · exact hu
      · exact hv
      · omega
  rw [show (fun y ↦ F (u y) (v y)) =
      (fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1)) ∘ (fun y ↦ (![u y, v y] : Fin 2 → ℝ)) from rfl,
    partialDeriv_comp_vec (g := fun uv : Fin 2 → ℝ ↦ F (uv 0) (uv 1))
      (φ := fun y ↦ (![u y, v y] : Fin 2 → ℝ)) hF huv q, Fin.sum_univ_two]
  rfl

/-- Coordinate partial derivative of a power function $y \mapsto f(y)^s$. -/
theorem partialDeriv_pow_coord {d : ℕ} (s : ℕ) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (q : Fin d) :
    partialDeriv q (fun y ↦ f y ^ s) x = (s : ℝ) * f x ^ (s - 1) * partialDeriv q f x := by
  have hp := hasDerivAt_pow s (f x)
  rw [show (fun y ↦ f y ^ s) = (fun t : ℝ ↦ t ^ s) ∘ f from rfl,
    partialDeriv_comp_real q hp.differentiableAt hf, hp.deriv]

/-- Algebraic simplification of the $s$-shift coefficient
$s \lambda^{s-1} (\lambda^{-s} \mu) \lambda^{-s} = s \lambda^{-(s+1)} \mu$. -/
theorem shift_coeff_mul_inv_pow (s : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) :
    (s : ℝ) * lam ^ (s - 1) * ((lam ^ s)⁻¹ * mu) * (lam ^ s)⁻¹ =
      (s : ℝ) * (lam ^ (s + 1))⁻¹ * mu := by
  cases s with
  | zero => simp
  | succ s' =>
    have h1 : lam ^ s' ≠ 0 := pow_ne_zero s' hlam
    have hpow : lam ^ (s' + 1 + 1) = lam ^ s' * (lam * lam) := by ring
    rw [Nat.succ_sub_one, pow_succ, mul_inv, hpow, mul_inv, mul_inv]
    have hc : lam ^ s' * (lam ^ s')⁻¹ = 1 := mul_inv_cancel₀ h1
    calc ((s' + 1 : ℕ) : ℝ) * lam ^ s' * (((lam ^ s')⁻¹ * lam⁻¹) * mu) *
          ((lam ^ s')⁻¹ * lam⁻¹)
        = ((s' + 1 : ℕ) : ℝ) * (lam ^ s' * (lam ^ s')⁻¹) *
            ((lam ^ s')⁻¹ * (lam⁻¹ * lam⁻¹)) * mu := by ring
      _ = ((s' + 1 : ℕ) : ℝ) * ((lam ^ s')⁻¹ * (lam⁻¹ * lam⁻¹)) * mu := by rw [hc, mul_one]

variable {n m α : ℕ}

/-- Action of the Jacobian $D\mathfrak{M}_s^{-1}(\bar{\xi})$ on the $\lambda_p$-row. -/
theorem coordJacobianMatrix_miuraInv_mulVec_extLam
    (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar v : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    ((coordJacobianMatrix (miuraInv blockLen hα s hs hbar) ξBar).mulVec v) (extLamIdx p) =
      v (extLamIdx p) := by
  have hrow : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extLamIdx p)) = extLamCoord p :=
    funext fun yBar ↦ by
      rw [← extLamCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
        extLamCoord_miuraInv]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (extLamIdx p)]
  · rw [coordJacobianMatrix_apply, hrow, partialDeriv_extLam_extLam]; simp
  · intro idx _ hne; rw [coordJacobianMatrix_apply, hrow]
    rcases extIdx_cases idx with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
    · have hpq : q ≠ p := fun h ↦ hne (congrArg extLamIdx h)
      rw [partialDeriv_extLam_extLam, ite_eq_right_iff.mpr fun h ↦ (hpq h).elim, zero_mul]
    · rw [partialDeriv_extMu_extLam, zero_mul]
    · rw [partialDeriv_extCasimir_extLam, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Action of the Jacobian $D\mathfrak{M}_s^{-1}(\bar{\xi})$ on the $\mu_p$-row. -/
theorem coordJacobianMatrix_miuraInv_mulVec_extMu
    (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar v : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    ((coordJacobianMatrix (miuraInv blockLen hα s hs hbar) ξBar).mulVec v) (extMuIdx p) =
      (s : ℝ) * extLamCoord p ξBar ^ (s - 1) * extMuCoord p ξBar * v (extLamIdx p) +
        extLamCoord p ξBar ^ s * v (extMuIdx p) := by
  rw [Matrix.mulVec, dotProduct]
  have hrow : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extMuIdx p)) =
      fun yBar ↦ extLamCoord p yBar ^ s * extMuCoord p yBar :=
    funext fun yBar ↦ by
      rw [← extMuCoord_apply (m := m) (α := α) p (miuraInv blockLen hα s hs hbar yBar),
        extMuCoord_miuraInv]
  have hsum : ∀ idx : Fin ((n + n) + m * α),
      coordJacobianMatrix (miuraInv blockLen hα s hs hbar) ξBar (extMuIdx p) idx * v idx =
        (if idx = extLamIdx p then
          (s : ℝ) * extLamCoord p ξBar ^ (s - 1) * extMuCoord p ξBar * v (extLamIdx p) else 0) +
        (if idx = extMuIdx p then extLamCoord p ξBar ^ s * v (extMuIdx p) else 0) := by
    intro idx
    rw [coordJacobianMatrix_apply, hrow,
      partialDeriv_mul idx (f := fun yBar ↦ extLamCoord p yBar ^ s) (g := extMuCoord p)
        ((differentiableAt_extLamCoord p ξBar).pow s) (differentiableAt_extMuCoord p ξBar),
      partialDeriv_pow_coord s (differentiableAt_extLamCoord p ξBar) idx]
    rcases extIdx_cases idx with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
    · rw [partialDeriv_extLam_extLam, partialDeriv_extLam_extMu]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    · rw [partialDeriv_extMu_extLam, partialDeriv_extMu_extMu]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    · rw [partialDeriv_extCasimir_extLam, partialDeriv_extCasimir_extMu]
      simp
  simp_rw [hsum, Finset.sum_add_distrib]; simp

/-- Action of the Jacobian $D\mathfrak{M}_s^{-1}(\bar{\xi})$ on the $c_{i+1}^{(l)}$-row when
$i < s$. -/
theorem coordJacobianMatrix_miuraInv_mulVec_extCasimir_lt
    (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar v : Fin ((n + n) + m * α) → ℝ) (l : Fin m) {i : Fin α} (hi : i.val < s) :
    ((coordJacobianMatrix (miuraInv blockLen hα s hs hbar) ξBar).mulVec v) (extCasimirIdx l i) =
      dotProduct (grad (hbar l ⟨s - 1 - i.val, by have := hα l; omega⟩) ξBar) v := by
  rw [Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [coordJacobianMatrix_apply, grad_apply,
    show (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx l i)) =
      hbar l ⟨s - 1 - i.val, by have := hα l; omega⟩ from funext fun yBar ↦ by
        rw [← extCasimirCoord_apply (n := n) l i (miuraInv blockLen hα s hs hbar yBar),
          extCasimirCoord_miuraInv]
        simp only [hi, ↓reduceIte]]

/-- Action of the Jacobian $D\mathfrak{M}_s^{-1}(\bar{\xi})$ on the $c_{i+1}^{(l)}$-row when
$s \le i$. -/
theorem coordJacobianMatrix_miuraInv_mulVec_extCasimir_ge
    (blockLen : Fin m → ℕ) (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs : s ≤ α)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξBar v : Fin ((n + n) + m * α) → ℝ) (l : Fin m) {i : Fin α} (hi : ¬ i.val < s) :
    ((coordJacobianMatrix (miuraInv blockLen hα s hs hbar) ξBar).mulVec v) (extCasimirIdx l i) =
      v (extCasimirIdx l i) := by
  have hrow : (fun yBar ↦ miuraInv blockLen hα s hs hbar yBar (extCasimirIdx l i)) =
      extCasimirCoord l i := funext fun yBar ↦ by
    rw [← extCasimirCoord_apply (n := n) l i (miuraInv blockLen hα s hs hbar yBar),
      extCasimirCoord_miuraInv]
    simp only [hi, ↓reduceIte]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (extCasimirIdx l i)]
  · rw [coordJacobianMatrix_apply, hrow, extCasimirCoord_def, partialDeriv_coord_self, one_mul]
  · intro idx _ hne
    rw [coordJacobianMatrix_apply, hrow, extCasimirCoord_def, partialDeriv_coord_of_ne hne,
      zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def shiftedBlockPolyMulPow (n_k s : ℕ) {α : ℕ} (lam : ℝ)
    (a : Fin n_k → ℝ) (c : Fin α → ℝ) : ℝ :=
  (∑ j : Fin α, if s ≤ j.val then c j * lam ^ (n_k + j.val) else c j * lam ^ j.val) +
    ∑ r : Fin n_k, a r * lam ^ (n_k + s - 1 - r.val)

private lemma shiftedBlockPoly_mul_pow_eq_shiftedBlockPolyMulPow (n_k s : ℕ) {α : ℕ}
    {lam : ℝ} (hlam : lam ≠ 0) (a : Fin n_k → ℝ) (c : Fin α → ℝ) :
    shiftedBlockPoly n_k s lam a c * lam ^ s = shiftedBlockPolyMulPow n_k s lam a c := by
  rw [shiftedBlockPoly_apply, shiftedBlockPolyMulPow, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : s ≤ j.val
    · simp only [hj, ↓reduceIte, mul_assoc, ← pow_add]; congr 2; omega
    · simp only [hj, ↓reduceIte]
      have hpow : lam ^ s = lam ^ (s - j.val) * lam ^ j.val := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, ← mul_assoc _ (lam ^ (s - j.val)),
        inv_mul_cancel₀ (pow_ne_zero _ hlam), one_mul]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have := r.isLt; rw [mul_assoc, ← pow_add]; congr 2; omega

private lemma differentiableAt_shiftedBlockPolyMulPow (blockLen : Fin m → ℕ) (s : ℕ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (i : Fin n) (k : Fin m) :
    DifferentiableAt ℝ
      (fun yBar ↦ shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
        (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar := by
  simp only [shiftedBlockPolyMulPow]
  refine DifferentiableAt.fun_add (DifferentiableAt.fun_sum fun j _ ↦ ?_)
    (DifferentiableAt.fun_sum fun r _ ↦
      (hhbar k r).fun_mul ((differentiableAt_extLamCoord i ξBar).pow _))
  by_cases hj : s ≤ j.val <;> simp only [hj, ↓reduceIte] <;>
    exact (differentiableAt_extCasimirCoord k j ξBar).fun_mul
      ((differentiableAt_extLamCoord i ξBar).pow _)

private lemma partialDeriv_shiftedBlockPolyMulPow (blockLen : Fin m → ℕ) (s : ℕ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (q : Fin ((n + n) + m * α)) (i : Fin n) (k : Fin m) :
    partialDeriv q
      (fun yBar ↦ shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
        (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar =
    (∑ j : Fin α, if s ≤ j.val then
      partialDeriv q (extCasimirCoord k j) ξBar * extLamCoord i ξBar ^ (blockLen k + j.val) +
        extCasimirCoord k j ξBar * ((blockLen k + j.val : ℕ) *
          extLamCoord i ξBar ^ (blockLen k + j.val - 1) * partialDeriv q (extLamCoord i) ξBar)
    else
      partialDeriv q (extCasimirCoord k j) ξBar * extLamCoord i ξBar ^ j.val +
        extCasimirCoord k j ξBar * ((j.val : ℕ) * extLamCoord i ξBar ^ (j.val - 1) *
          partialDeriv q (extLamCoord i) ξBar)) +
    ∑ r : Fin (blockLen k),
      (partialDeriv q (hbar k r) ξBar * extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val) +
       hbar k r ξBar * ((blockLen k + s - 1 - r.val : ℕ) *
         extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val - 1) *
         partialDeriv q (extLamCoord i) ξBar)) := by
  have hd_c : ∀ j : Fin α, DifferentiableAt ℝ
      (fun yBar ↦ if s ≤ j.val then
        extCasimirCoord k j yBar * extLamCoord i yBar ^ (blockLen k + j.val)
        else extCasimirCoord k j yBar * extLamCoord i yBar ^ j.val) ξBar := fun j ↦ by
    by_cases hj : s ≤ j.val <;> simp only [hj, ↓reduceIte] <;>
      exact (differentiableAt_extCasimirCoord k j ξBar).fun_mul
        ((differentiableAt_extLamCoord i ξBar).pow _)
  have hd_h : ∀ r : Fin (blockLen k), DifferentiableAt ℝ
      (fun yBar ↦ hbar k r yBar * extLamCoord i yBar ^ (blockLen k + s - 1 - r.val)) ξBar :=
    fun r ↦ (hhbar k r).fun_mul ((differentiableAt_extLamCoord i ξBar).pow _)
  simp only [shiftedBlockPolyMulPow]
  rw [partialDeriv_add q (DifferentiableAt.fun_sum fun j _ ↦ hd_c j)
      (DifferentiableAt.fun_sum fun r _ ↦ hd_h r),
    partialDeriv_finset_sum Finset.univ q fun j _ ↦ hd_c j,
    partialDeriv_finset_sum Finset.univ q fun r _ ↦ hd_h r]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj <;>
      rw [partialDeriv_mul q (f := extCasimirCoord k j)
          (g := fun yBar ↦ extLamCoord i yBar ^ _)
          (differentiableAt_extCasimirCoord k j ξBar)
          ((differentiableAt_extLamCoord i ξBar).pow _),
        partialDeriv_pow_coord _ (differentiableAt_extLamCoord i ξBar) q]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [partialDeriv_mul q (f := hbar k r) (g := fun yBar ↦ extLamCoord i yBar ^ _)
        (hhbar k r) ((differentiableAt_extLamCoord i ξBar).pow _),
      partialDeriv_pow_coord _ (differentiableAt_extLamCoord i ξBar) q]

private lemma partialDeriv_muBar_shiftedBlockPolyMulPow (blockLen : Fin m → ℕ) (s : ℕ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (i p : Fin n) (k : Fin m) :
    partialDeriv (extMuIdx p)
      (fun yBar ↦ shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
        (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar =
      extLamCoord i ξBar ^ s *
        ∑ r : Fin (blockLen k), partialDeriv (extMuIdx p) (hbar k r) ξBar *
          extLamCoord i ξBar ^ (blockLen k - 1 - r.val) := by
  rw [partialDeriv_shiftedBlockPolyMulPow blockLen s hbar hhbar (extMuIdx p) i k,
    Finset.sum_eq_zero (fun j _ ↦ by
      split_ifs <;>
        simp only [partialDeriv_extMu_extCasimir, partialDeriv_extMu_extLam, zero_mul, mul_zero,
          add_zero]),
    zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; have := r.isLt
  have hpow : extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val) =
      extLamCoord i ξBar ^ s * extLamCoord i ξBar ^ (blockLen k - 1 - r.val) := by
    rw [← pow_add]; congr 1; omega
  rw [partialDeriv_extMu_extLam, hpow]; ring

private lemma partialDeriv_lamBar_shiftedBlockPolyMulPow (blockLen : Fin m → ℕ) (s : ℕ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ}
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (i p : Fin n) (k : Fin m) :
    partialDeriv (extLamIdx p)
      (fun yBar ↦ shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
        (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar =
      (if p = i then
        deriv (fun t ↦ shiftedBlockPolyMulPow (blockLen k) s t
          (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)) (extLamCoord i ξBar)
      else 0) +
      extLamCoord i ξBar ^ s *
        ∑ r : Fin (blockLen k), partialDeriv (extLamIdx p) (hbar k r) ξBar *
          extLamCoord i ξBar ^ (blockLen k - 1 - r.val) := by
  have hderiv_val : deriv (fun t ↦ shiftedBlockPolyMulPow (blockLen k) s t
      (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)) (extLamCoord i ξBar) =
    (∑ j : Fin α, if s ≤ j.val then
      extCasimirCoord k j ξBar * ((blockLen k + j.val : ℕ) *
        extLamCoord i ξBar ^ (blockLen k + j.val - 1))
    else extCasimirCoord k j ξBar * ((j.val : ℕ) * extLamCoord i ξBar ^ (j.val - 1))) +
    ∑ r : Fin (blockLen k),
      hbar k r ξBar * ((blockLen k + s - 1 - r.val : ℕ) *
        extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val - 1)) := by
    have hd1 : ∀ j : Fin α, HasDerivAt
        (fun t : ℝ ↦ if s ≤ j.val then extCasimirCoord k j ξBar * t ^ (blockLen k + j.val)
          else extCasimirCoord k j ξBar * t ^ j.val)
        (if s ≤ j.val then extCasimirCoord k j ξBar * ((blockLen k + j.val : ℕ) *
            extLamCoord i ξBar ^ (blockLen k + j.val - 1))
          else extCasimirCoord k j ξBar * ((j.val : ℕ) * extLamCoord i ξBar ^ (j.val - 1)))
        (extLamCoord i ξBar) := fun j ↦ by
      by_cases hj : s ≤ j.val <;> simp only [hj, ↓reduceIte] <;>
        exact HasDerivAt.const_mul _ (hasDerivAt_pow _ (extLamCoord i ξBar))
    have hd2 : ∀ r : Fin (blockLen k), HasDerivAt
        (fun t : ℝ ↦ hbar k r ξBar * t ^ (blockLen k + s - 1 - r.val))
        (hbar k r ξBar * ((blockLen k + s - 1 - r.val : ℕ) *
          extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val - 1)))
        (extLamCoord i ξBar) := fun r ↦
      HasDerivAt.const_mul _ (hasDerivAt_pow _ (extLamCoord i ξBar))
    have hsum1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hd1 j
    have hsum2 := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hd2 r
    simpa only [shiftedBlockPolyMulPow] using (HasDerivAt.fun_add hsum1 hsum2).deriv
  rw [partialDeriv_shiftedBlockPolyMulPow blockLen s hbar hhbar (extLamIdx p) i k,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [partialDeriv_extLam_extCasimir, zero_mul, zero_add, partialDeriv_extLam_extLam]
  have hdiff_sum : (∑ r : Fin (blockLen k),
      partialDeriv (extLamIdx p) (hbar k r) ξBar *
        extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val)) =
      ∑ r : Fin (blockLen k), extLamCoord i ξBar ^ s *
        (partialDeriv (extLamIdx p) (hbar k r) ξBar *
          extLamCoord i ξBar ^ (blockLen k - 1 - r.val)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      have := r.isLt
      have hpow : extLamCoord i ξBar ^ (blockLen k + s - 1 - r.val) =
          extLamCoord i ξBar ^ s * extLamCoord i ξBar ^ (blockLen k - 1 - r.val) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
  rw [hdiff_sum]
  by_cases hpi : p = i
  · simp only [hpi, ↓reduceIte, mul_one, hderiv_val]; ring
  · simp only [hpi, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add]

private lemma partialDeriv_shiftedSepLhs_eq_zero (blockLen : Fin m → ℕ) (s : ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ} {i : Fin n} (hlamBar : extLamCoord i ξBar ≠ 0)
    (hφ₀ : DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hφ : ∀ k : Fin m, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (hbar_curve : ∀ᶠ yBar in 𝓝 ξBar, ∀ j : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord j yBar) (extMuCoord j yBar) (fun k r ↦ hbar k r yBar)
      (fun k j' ↦ extCasimirCoord k j' yBar) = 0)
    (q : Fin ((n + n) + m * α)) :
    let uv := ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar]
    let dmu := partialDeriv q (fun yBar ↦ extLamCoord i yBar ^ s * extMuCoord i yBar) ξBar
    (partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1)) uv *
      partialDeriv q (extLamCoord i) ξBar +
     partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1)) uv * dmu) +
    ∑ k : Fin m,
      ((partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) uv *
          partialDeriv q (extLamCoord i) ξBar +
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) uv * dmu) *
         shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i ξBar)
           (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar) +
       φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
         partialDeriv q (fun yBar ↦ shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
           (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar) = 0 := by
  have hev_mul : (fun yBar ↦ φ₀ (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) +
      ∑ k : Fin m, φ k (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) *
        shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
          (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) =ᶠ[𝓝 ξBar] 0 := by
    have hopen : ∀ᶠ yBar in 𝓝 ξBar, extLamCoord i yBar ≠ 0 :=
      (differentiableAt_extLamCoord i ξBar).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hlamBar)
    filter_upwards [hbar_curve, hopen] with yBar hyBar hne
    have h0 := hyBar i; rw [shiftedBlockSeparationCurve_apply] at h0
    have hmul := congrArg (· * extLamCoord i yBar ^ s) h0
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero s hne), mul_one] at hmul
    have hsum : (∑ k : Fin m,
          φ k (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) *
          shiftedBlockPoly (blockLen k) s (extLamCoord i yBar)
            (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar) * extLamCoord i yBar ^ s) =
        ∑ k : Fin m, φ k (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) *
          shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
            (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, shiftedBlockPoly_mul_pow_eq_shiftedBlockPolyMulPow (blockLen k) s hne]
    rwa [hsum] at hmul
  have hzero : partialDeriv q
      (fun yBar ↦ φ₀ (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) +
        ∑ k : Fin m, φ k (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) *
          shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
            (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar = 0 := by
    rw [partialDeriv_congr_eventuallyEq q hev_mul]; exact partialDeriv_const q (0 : ℝ) ξBar
  have hdiff_mu :
      DifferentiableAt ℝ (fun yBar ↦ extLamCoord i yBar ^ s * extMuCoord i yBar) ξBar :=
    ((differentiableAt_extLamCoord i ξBar).pow s).fun_mul (differentiableAt_extMuCoord i ξBar)
  have hdiff_k : ∀ k : Fin m, DifferentiableAt ℝ
      (fun yBar ↦ φ k (extLamCoord i yBar) (extLamCoord i yBar ^ s * extMuCoord i yBar) *
        shiftedBlockPolyMulPow (blockLen k) s (extLamCoord i yBar)
          (fun r ↦ hbar k r yBar) (fun j ↦ extCasimirCoord k j yBar)) ξBar := fun k ↦
    (differentiableAt_twoVar (hφ k) (differentiableAt_extLamCoord i ξBar) hdiff_mu).fun_mul
      (differentiableAt_shiftedBlockPolyMulPow blockLen s hbar hhbar i k)
  rw [partialDeriv_add q
      (differentiableAt_twoVar hφ₀ (differentiableAt_extLamCoord i ξBar) hdiff_mu)
      (DifferentiableAt.fun_sum fun k _ ↦ hdiff_k k),
    partialDeriv_twoVar hφ₀ (differentiableAt_extLamCoord i ξBar) hdiff_mu,
    partialDeriv_finset_sum Finset.univ q fun k _ ↦ hdiff_k k] at hzero
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)) hzero
  rw [partialDeriv_mul q
    (differentiableAt_twoVar (hφ k) (differentiableAt_extLamCoord i ξBar) hdiff_mu)
    (differentiableAt_shiftedBlockPolyMulPow blockLen s hbar hhbar i k),
    partialDeriv_twoVar (hφ k) (differentiableAt_extLamCoord i ξBar) hdiff_mu]

/-- Differentiating the $s$-shifted separation relations with respect to $\bar{\mu}_p$. -/
theorem partialDeriv_muBar_shifted_separation_eq (blockLen : Fin m → ℕ) (s : ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ} (hlamBar : ∀ p : Fin n, extLamCoord p ξBar ≠ 0)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (hbar_curve : ∀ᶠ yBar in 𝓝 ξBar, ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
      (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (i p : Fin n) :
    (if p = i then
      partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
        ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] +
      ∑ k : Fin m,
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
          ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
          (extLamCoord i ξBar ^ s *
            shiftedBlockPoly (blockLen k) s (extLamCoord i ξBar) (fun r ↦ hbar k r ξBar)
              (fun j ↦ extCasimirCoord k j ξBar))
    else 0) +
    ∑ k : Fin m, φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
      ∑ r : Fin (blockLen k), partialDeriv (extMuIdx p) (hbar k r) ξBar *
        extLamCoord i ξBar ^ (blockLen k - 1 - r.val) = 0 := by
  have h0 := partialDeriv_shiftedSepLhs_eq_zero blockLen s φ₀ φ hbar (hlamBar i)
    (hφ₀ i) (fun k ↦ hφ k i) hhbar hbar_curve (extMuIdx p)
  have hpd_mu : partialDeriv (extMuIdx p)
      (fun yBar ↦ extLamCoord i yBar ^ s * extMuCoord i yBar) ξBar =
      if p = i then extLamCoord i ξBar ^ s else 0 := by
    rw [partialDeriv_mul (extMuIdx p) (f := fun yBar ↦ extLamCoord i yBar ^ s)
      (g := extMuCoord i) ((differentiableAt_extLamCoord i ξBar).pow s)
      (differentiableAt_extMuCoord i ξBar),
      partialDeriv_pow_coord s (differentiableAt_extLamCoord i ξBar),
      partialDeriv_extMu_extLam, partialDeriv_extMu_extMu]
    by_cases hpi : p = i <;> simp [hpi]
  dsimp only at h0
  simp_rw [partialDeriv_extMu_extLam, hpd_mu,
    partialDeriv_muBar_shiftedBlockPolyMulPow blockLen s hbar hhbar i p,
    ← shiftedBlockPoly_mul_pow_eq_shiftedBlockPolyMulPow _ s (hlamBar i)] at h0
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero s (hlamBar i))
  by_cases hpi : p = i
  · simp only [hpi, ↓reduceIte, mul_zero, zero_add] at h0 ⊢
    have hsum_eq : (∑ k : Fin m,
        (partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
            ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
            extLamCoord i ξBar ^ s *
            (shiftedBlockPoly (blockLen k) s (extLamCoord i ξBar) (fun r ↦ hbar k r ξBar)
              (fun j ↦ extCasimirCoord k j ξBar) * extLamCoord i ξBar ^ s) +
          φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
            (extLamCoord i ξBar ^ s * ∑ r : Fin (blockLen k),
              partialDeriv (extMuIdx i) (hbar k r) ξBar *
                extLamCoord i ξBar ^ (blockLen k - 1 - r.val)))) =
        extLamCoord i ξBar ^ s * (∑ k : Fin m,
          partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
            ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
            (extLamCoord i ξBar ^ s *
              shiftedBlockPoly (blockLen k) s (extLamCoord i ξBar) (fun r ↦ hbar k r ξBar)
                (fun j ↦ extCasimirCoord k j ξBar))) +
        extLamCoord i ξBar ^ s * (∑ k : Fin m,
          φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
            ∑ r : Fin (blockLen k), partialDeriv (extMuIdx i) (hbar k r) ξBar *
              extLamCoord i ξBar ^ (blockLen k - 1 - r.val)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq] at h0
    calc extLamCoord i ξBar ^ s *
          ((partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
              ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] +
            ∑ k : Fin m,
              partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
                ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
                (extLamCoord i ξBar ^ s *
                  shiftedBlockPoly (blockLen k) s (extLamCoord i ξBar) (fun r ↦ hbar k r ξBar)
                    (fun j ↦ extCasimirCoord k j ξBar))) +
          ∑ k : Fin m, φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
            ∑ r : Fin (blockLen k), partialDeriv (extMuIdx i) (hbar k r) ξBar *
              extLamCoord i ξBar ^ (blockLen k - 1 - r.val))
        = _ := by ring
      _ = 0 := h0
  · simp only [hpi, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] at h0 ⊢
    rw [← h0, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Differentiating the unshifted separation relations with respect to $\mu_p$. -/
theorem partialDeriv_mu_separation_eq (blockLen : Fin m → ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (i p : Fin n) :
    (if p = i then
      partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ] +
      ∑ k : Fin m,
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
          ![extLamCoord i ξ, extMuCoord i ξ] *
          blockPoly (blockLen k) (extLamCoord i ξ) (fun r ↦ h k r ξ)
            (fun j ↦ extCasimirCoord k j ξ)
    else 0) +
    ∑ k : Fin m, φ k (extLamCoord i ξ) (extMuCoord i ξ) *
      ∑ r : Fin (blockLen k), partialDeriv (extMuIdx p) (h k r) ξ *
        extLamCoord i ξ ^ (blockLen k - 1 - r.val) = 0 := by
  simpa using partialDeriv_muBar_shifted_separation_eq blockLen 0 φ₀ φ h hlam
    (fun j ↦ by simpa using hφ₀ j) (fun k j ↦ by simpa using hφ k j) hh
    (hcurve.mono fun y hy j ↦ by
      simpa [shiftedBlockSeparationCurve_apply, blockSeparationCurve_apply] using hy j) i p

/-- Differentiating the $s$-shifted separation relations with respect to $\bar{\lambda}_p$. -/
theorem partialDeriv_lamBar_shifted_separation_eq (blockLen : Fin m → ℕ) (s : ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (hbar : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξBar : Fin ((n + n) + m * α) → ℝ} (hlamBar : ∀ p : Fin n, extLamCoord p ξBar ≠ 0)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar])
    (hhbar : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (hbar k r) ξBar)
    (hbar_curve : ∀ᶠ yBar in 𝓝 ξBar, ∀ i : Fin n, shiftedBlockSeparationCurve blockLen s φ₀ φ
      (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar k r yBar)
      (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (i p : Fin n) :
    (if p = i then
      (partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
          ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] +
        partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
          ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
          ((s : ℝ) * extLamCoord i ξBar ^ (s - 1) * extMuCoord i ξBar)) +
      ∑ k : Fin m,
        ((partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
            ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] +
          partialDeriv 1 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
            ![extLamCoord i ξBar, extLamCoord i ξBar ^ s * extMuCoord i ξBar] *
            ((s : ℝ) * extLamCoord i ξBar ^ (s - 1) * extMuCoord i ξBar)) *
           (extLamCoord i ξBar ^ s *
             shiftedBlockPoly (blockLen k) s (extLamCoord i ξBar) (fun r ↦ hbar k r ξBar)
               (fun j ↦ extCasimirCoord k j ξBar)) +
         φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
           deriv (fun t ↦ shiftedBlockPoly (blockLen k) s t
             (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar) * t ^ s)
             (extLamCoord i ξBar))
    else 0) +
    ∑ k : Fin m, φ k (extLamCoord i ξBar) (extLamCoord i ξBar ^ s * extMuCoord i ξBar) *
      (extLamCoord i ξBar ^ s *
        ∑ r : Fin (blockLen k), partialDeriv (extLamIdx p) (hbar k r) ξBar *
          extLamCoord i ξBar ^ (blockLen k - 1 - r.val)) = 0 := by
  have h0 := partialDeriv_shiftedSepLhs_eq_zero blockLen s φ₀ φ hbar (hlamBar i)
    (hφ₀ i) (fun k ↦ hφ k i) hhbar hbar_curve (extLamIdx p)
  have hpd_mu : partialDeriv (extLamIdx p)
      (fun yBar ↦ extLamCoord i yBar ^ s * extMuCoord i yBar) ξBar =
      if p = i then (s : ℝ) * extLamCoord i ξBar ^ (s - 1) * extMuCoord i ξBar else 0 := by
    rw [partialDeriv_mul (extLamIdx p) (f := fun yBar ↦ extLamCoord i yBar ^ s)
      (g := extMuCoord i) ((differentiableAt_extLamCoord i ξBar).pow s)
      (differentiableAt_extMuCoord i ξBar),
      partialDeriv_pow_coord s (differentiableAt_extLamCoord i ξBar),
      partialDeriv_extLam_extLam, partialDeriv_extLam_extMu]
    by_cases hpi : p = i <;> simp [hpi]
  have hderiv_mul_pow : ∀ k : Fin m,
      deriv (fun t ↦ shiftedBlockPolyMulPow (blockLen k) s t
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar)) (extLamCoord i ξBar) =
      deriv (fun t ↦ shiftedBlockPoly (blockLen k) s t
        (fun r ↦ hbar k r ξBar) (fun j ↦ extCasimirCoord k j ξBar) * t ^ s)
        (extLamCoord i ξBar) := fun k ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ne.mem_nhds (hlamBar i)] with t ht
    exact (shiftedBlockPoly_mul_pow_eq_shiftedBlockPolyMulPow (blockLen k) s ht _ _).symm
  dsimp only at h0
  simp_rw [partialDeriv_extLam_extLam, hpd_mu,
    partialDeriv_lamBar_shiftedBlockPolyMulPow blockLen s hbar hhbar i p,
    ← shiftedBlockPoly_mul_pow_eq_shiftedBlockPolyMulPow _ s (hlamBar i),
    hderiv_mul_pow] at h0
  by_cases hpi : p = i
  · simp only [hpi, ↓reduceIte, mul_one, mul_add, Finset.sum_add_distrib] at h0 ⊢
    ring_nf at h0 ⊢; exact h0
  · simp only [hpi, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add] at h0 ⊢; exact h0

/-- Differentiating the unshifted separation relations with respect to $\lambda_p$. -/
theorem partialDeriv_lam_separation_eq (blockLen : Fin m → ℕ)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ} (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (i p : Fin n) :
    (if p = i then
      partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ] +
      ∑ k : Fin m,
        (partialDeriv 0 (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1))
            ![extLamCoord i ξ, extMuCoord i ξ] *
           blockPoly (blockLen k) (extLamCoord i ξ) (fun r ↦ h k r ξ)
             (fun j ↦ extCasimirCoord k j ξ) +
         φ k (extLamCoord i ξ) (extMuCoord i ξ) *
           deriv (fun t ↦ blockPoly (blockLen k) t (fun r ↦ h k r ξ)
             (fun j ↦ extCasimirCoord k j ξ)) (extLamCoord i ξ))
    else 0) +
    ∑ k : Fin m, φ k (extLamCoord i ξ) (extMuCoord i ξ) *
      ∑ r : Fin (blockLen k), partialDeriv (extLamIdx p) (h k r) ξ *
        extLamCoord i ξ ^ (blockLen k - 1 - r.val) = 0 := by
  have h0 := partialDeriv_lamBar_shifted_separation_eq blockLen 0 φ₀ φ h hlam
    (fun j ↦ by simpa using hφ₀ j) (fun k j ↦ by simpa using hφ k j) hh
    (hcurve.mono fun y hy j ↦ by
      simpa [shiftedBlockSeparationCurve_apply, blockSeparationCurve_apply] using hy j) i p
  have hderiv0 : ∀ k : Fin m,
      deriv (fun t ↦ shiftedBlockPoly (blockLen k) 0 t (fun r ↦ h k r ξ)
        (fun j ↦ extCasimirCoord k j ξ) * t ^ 0) (extLamCoord i ξ) =
      deriv (fun t ↦ blockPoly (blockLen k) t (fun r ↦ h k r ξ)
        (fun j ↦ extCasimirCoord k j ξ)) (extLamCoord i ξ) := fun k ↦ by
    congr 1; funext t; simp [shiftedBlockPoly_zero]
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, one_mul, mul_one,
    shiftedBlockPoly_zero, hderiv0] using h0

end MiuraDerivatives

end Papers.arxiv_2401_04673
