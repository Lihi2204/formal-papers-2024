module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.Defs
public import Papers.arxiv_2406_12855.MovingFrameCalculus
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Spin Field Product Closure and Footnote 4 Counterexample

This module formalizes:
1. The Section 2.2 Footnote 4 counterexample
   $T = \frac{1}{\sqrt{2}}(\hat{e}_1\hat{e}_2 + \hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6)
   \in Cl_{1,9}^+$ satisfying $\tilde{T}T = 1$ while
   $\tilde{T}\hat{e}_1 T = \hat{e}_2\hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6 \notin Cl_{1,9}^1$.
2. The general spin field product theorem (Section 3.1.2): if $\psi_1, \psi_2$ are spin fields
   solving the Killing spin field equation with generators
   $\Omega^{(1)}_\alpha, \Omega^{(2)}_\alpha$, then $\psi_1\psi_2$ is a spin field solving
   $\partial_\alpha(\psi_1\psi_2) =
   (\Omega^{(1)}_\alpha + \psi_1\Omega^{(2)}_\alpha\tilde{\psi}_1)(\psi_1\psi_2)$.

## Main declarations

- `nonVectorPreservingSpinor`, `nonVectorPreservingSpinor_mem_even`,
  `reverse_nonVectorPreservingSpinor_mul_self`, `nonVectorPreservingSpinor_conj_eHat1`,
  `nonVectorPreservingSpinor_not_isSpinField`: Footnote 4 counterexample showing vector
  preservation $\tilde{\psi}\hat{e}_I\psi \in Cl_{1,9}^1$ is independent of evenness and
  $\tilde{\psi}\psi = 1$.
- `spinField_mul_isSpinField`, `spinField_mul_killing_pde`: closure of spin fields and Killing
  spin field solutions under Clifford multiplication.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 2.2 Footnote 4 (lines 305–309) and Section 3.1.2 (lines 548–558), `arXiv:2406.12855v1`.

## Formalization notes

None in Footnote 4 or the general product identity of Section 3.1.2.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### Section 2.2 Footnote 4 Counterexample -/

/-- Even-grade normalized multivector
$T = \frac{1}{\sqrt{2}}(\hat{e}_1\hat{e}_2 + \hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6) \in Cl_{1,9}^+$
from Section 2.2 Footnote 4, illustrating that $\tilde{T}T = 1$ alone does not ensure
$\tilde{T}\hat{e}_I T \in Cl_{1,9}^1$. -/
noncomputable def nonVectorPreservingSpinor : Cl19 :=
  (1 / Real.sqrt 2 : ℝ) • (eHat 1 * eHat 2 + eHat 3 * eHat 4 * eHat 5 * eHat 6)

theorem nonVectorPreservingSpinor_def :
    nonVectorPreservingSpinor =
      (1 / Real.sqrt 2 : ℝ) • (eHat 1 * eHat 2 + eHat 3 * eHat 4 * eHat 5 * eHat 6) := by
  unfold nonVectorPreservingSpinor
  rfl

private theorem eHat_mem_odd (I : Fin 10) : eHat I ∈ evenOdd minkowskiForm 1 := by
  rw [eHat_def]
  exact ι_mem_evenOdd_one minkowskiForm (Pi.single I 1)

private theorem eHat_mul_eHat_mem_even (I J : Fin 10) :
    eHat I * eHat J ∈ evenOdd minkowskiForm 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← h1]
  exact evenOdd_mul_le minkowskiForm 1 1
    (Submodule.mul_mem_mul (eHat_mem_odd I) (eHat_mem_odd J))

/-- $T = \frac{1}{\sqrt{2}}(\hat{e}_1\hat{e}_2 + \hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6)$ lies
in the even subalgebra $Cl_{1,9}^+$. -/
theorem nonVectorPreservingSpinor_mem_even :
    nonVectorPreservingSpinor ∈ evenOdd minkowskiForm 0 := by
  rw [nonVectorPreservingSpinor_def]
  have h12 : eHat 1 * eHat 2 ∈ evenOdd minkowskiForm 0 := eHat_mul_eHat_mem_even 1 2
  have h3456 : eHat 3 * eHat 4 * eHat 5 * eHat 6 ∈ evenOdd minkowskiForm 0 := by
    have h0 : (0 : ZMod 2) + 0 = 0 := by decide
    have hmul : (eHat 3 * eHat 4) * (eHat 5 * eHat 6) ∈ evenOdd minkowskiForm 0 := by
      rw [← h0]
      exact evenOdd_mul_le minkowskiForm 0 0
        (Submodule.mul_mem_mul (eHat_mul_eHat_mem_even 3 4) (eHat_mul_eHat_mem_even 5 6))
    simpa only [mul_assoc] using hmul
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h12 h3456)

private theorem eHat_3456_sq :
    (eHat 3 * eHat 4 * eHat 5 * eHat 6) * (eHat 3 * eHat 4 * eHat 5 * eHat 6) = 1 := by
  have hswap := fun {a b : Fin 10} (h : a ≠ b) ↦ eHat_mul_eHat_of_ne h
  have h3 : eHat 3 * eHat 3 = 1 := by simp
  have h4 : eHat 4 * eHat 4 = 1 := by simp
  have h5 : eHat 5 * eHat 5 = 1 := by simp
  have h6 : eHat 6 * eHat 6 = 1 := by simp
  have h63 := hswap (show (6 : Fin 10) ≠ 3 by decide)
  have h53 := hswap (show (5 : Fin 10) ≠ 3 by decide)
  have h43 := hswap (show (4 : Fin 10) ≠ 3 by decide)
  have h64 := hswap (show (6 : Fin 10) ≠ 4 by decide)
  have h54 := hswap (show (5 : Fin 10) ≠ 4 by decide)
  have h65 := hswap (show (6 : Fin 10) ≠ 5 by decide)
  calc (eHat 3 * eHat 4 * eHat 5 * eHat 6) * (eHat 3 * eHat 4 * eHat 5 * eHat 6)
      = eHat 3 * eHat 4 * eHat 5 * (eHat 6 * eHat 3) * eHat 4 * eHat 5 * eHat 6 := by noncomm_ring
    _ = -eHat 3 * eHat 4 * (eHat 5 * eHat 3) * eHat 6 * eHat 4 * eHat 5 * eHat 6 := by
          rw [h63]; noncomm_ring
    _ = eHat 3 * (eHat 4 * eHat 3) * eHat 5 * eHat 6 * eHat 4 * eHat 5 * eHat 6 := by
          rw [h53]; noncomm_ring
    _ = -(eHat 3 * eHat 3) * eHat 4 * eHat 5 * (eHat 6 * eHat 4) * eHat 5 * eHat 6 := by
          rw [h43]; noncomm_ring
    _ = eHat 4 * (eHat 5 * eHat 4) * (eHat 6 * eHat 5) * eHat 6 := by
          rw [h3, h64]; noncomm_ring
    _ = (eHat 4 * eHat 4) * (eHat 5 * eHat 5) * (eHat 6 * eHat 6) := by
          rw [h54, h65]; noncomm_ring
    _ = 1 := by rw [h4, h5, h6, one_mul, one_mul]

private theorem reverse_eHat_3456 :
    reverse (eHat 3 * eHat 4 * eHat 5 * eHat 6) = eHat 3 * eHat 4 * eHat 5 * eHat 6 := by
  simp only [reverse.map_mul, reverse_eHat]
  have h65 := eHat_mul_eHat_of_ne (show (6 : Fin 10) ≠ 5 by decide)
  have h64 := eHat_mul_eHat_of_ne (show (6 : Fin 10) ≠ 4 by decide)
  have h63 := eHat_mul_eHat_of_ne (show (6 : Fin 10) ≠ 3 by decide)
  have h54 := eHat_mul_eHat_of_ne (show (5 : Fin 10) ≠ 4 by decide)
  have h53 := eHat_mul_eHat_of_ne (show (5 : Fin 10) ≠ 3 by decide)
  have h43 := eHat_mul_eHat_of_ne (show (4 : Fin 10) ≠ 3 by decide)
  calc eHat 6 * (eHat 5 * (eHat 4 * eHat 3))
      = (eHat 6 * eHat 5) * eHat 4 * eHat 3 := by noncomm_ring
    _ = -eHat 5 * (eHat 6 * eHat 4) * eHat 3 := by rw [h65]; noncomm_ring
    _ = eHat 5 * eHat 4 * (eHat 6 * eHat 3) := by rw [h64]; noncomm_ring
    _ = -(eHat 5 * eHat 4) * eHat 3 * eHat 6 := by rw [h63]; noncomm_ring
    _ = eHat 4 * (eHat 5 * eHat 3) * eHat 6 := by rw [h54]; noncomm_ring
    _ = -(eHat 4 * eHat 3) * eHat 5 * eHat 6 := by rw [h53]; noncomm_ring
    _ = eHat 3 * eHat 4 * eHat 5 * eHat 6 := by rw [h43]; noncomm_ring

private theorem eHat_comm_3456 {K : Fin 10}
    (hK3 : K ≠ 3) (hK4 : K ≠ 4) (hK5 : K ≠ 5) (hK6 : K ≠ 6) :
    eHat K * (eHat 3 * eHat 4 * eHat 5 * eHat 6) =
      (eHat 3 * eHat 4 * eHat 5 * eHat 6) * eHat K := by
  calc eHat K * (eHat 3 * eHat 4 * eHat 5 * eHat 6)
      = (eHat K * eHat 3) * eHat 4 * eHat 5 * eHat 6 := by noncomm_ring
    _ = -eHat 3 * (eHat K * eHat 4) * eHat 5 * eHat 6 := by
          rw [eHat_mul_eHat_of_ne hK3]; noncomm_ring
    _ = eHat 3 * eHat 4 * (eHat K * eHat 5) * eHat 6 := by
          rw [eHat_mul_eHat_of_ne hK4]; noncomm_ring
    _ = -eHat 3 * eHat 4 * eHat 5 * (eHat K * eHat 6) := by
          rw [eHat_mul_eHat_of_ne hK5]; noncomm_ring
    _ = (eHat 3 * eHat 4 * eHat 5 * eHat 6) * eHat K := by
          rw [eHat_mul_eHat_of_ne hK6]; noncomm_ring

private theorem eHat_12_comm_3456 :
    (eHat 1 * eHat 2) * (eHat 3 * eHat 4 * eHat 5 * eHat 6) =
      (eHat 3 * eHat 4 * eHat 5 * eHat 6) * (eHat 1 * eHat 2) := by
  have h1 := eHat_comm_3456 (K := 1) (by decide) (by decide) (by decide) (by decide)
  have h2 := eHat_comm_3456 (K := 2) (by decide) (by decide) (by decide) (by decide)
  rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

private theorem inv_sqrt_two_mul_sq :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) * 2 = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) * 2
      = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 1 := by rw [hsq]; norm_num

/-- $T$ satisfies the normalization condition $\tilde{T}T = 1$. -/
theorem reverse_nonVectorPreservingSpinor_mul_self :
    reverse nonVectorPreservingSpinor * nonVectorPreservingSpinor = 1 := by
  rw [nonVectorPreservingSpinor_def, map_smul, map_add,
    reverse_eHat_mul_eHat_of_ne (by decide), reverse_eHat_3456, smul_mul_smul_comm]
  have h12sq : (eHat 1 * eHat 2) * (eHat 1 * eHat 2) = -1 := by simp
  have halg : (-(eHat 1 * eHat 2) + eHat 3 * eHat 4 * eHat 5 * eHat 6) *
      (eHat 1 * eHat 2 + eHat 3 * eHat 4 * eHat 5 * eHat 6) = (2 : ℝ) • (1 : Cl19) := by
    calc (-(eHat 1 * eHat 2) + eHat 3 * eHat 4 * eHat 5 * eHat 6) *
          (eHat 1 * eHat 2 + eHat 3 * eHat 4 * eHat 5 * eHat 6)
        = -((eHat 1 * eHat 2) * (eHat 1 * eHat 2)) -
            (eHat 1 * eHat 2) * (eHat 3 * eHat 4 * eHat 5 * eHat 6) +
            (eHat 3 * eHat 4 * eHat 5 * eHat 6) * (eHat 1 * eHat 2) +
            (eHat 3 * eHat 4 * eHat 5 * eHat 6) *
              (eHat 3 * eHat 4 * eHat 5 * eHat 6) := by noncomm_ring
      _ = (2 : ℝ) • (1 : Cl19) := by
            rw [h12sq, eHat_12_comm_3456, eHat_3456_sq, two_smul]; abel
  rw [halg, smul_smul, inv_sqrt_two_mul_sq, one_smul]

/-- Conjugating $\hat{e}_1$ by $T$ produces the 5-vector
$\tilde{T}\hat{e}_1 T = \hat{e}_2\hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6$. -/
theorem nonVectorPreservingSpinor_conj_eHat1 :
    reverse nonVectorPreservingSpinor * eHat 1 * nonVectorPreservingSpinor =
      eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6 := by
  rw [nonVectorPreservingSpinor_def, map_smul, map_add,
    reverse_eHat_mul_eHat_of_ne (by decide), reverse_eHat_3456, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  have h1c := eHat_comm_3456 (K := 1) (by decide) (by decide) (by decide) (by decide)
  have h2c := eHat_comm_3456 (K := 2) (by decide) (by decide) (by decide) (by decide)
  have h1s : eHat 1 * eHat 1 = 1 := by simp
  have h2s : eHat 2 * eHat 2 = 1 := by simp
  have h21 := eHat_mul_eHat_of_ne (show (2 : Fin 10) ≠ 1 by decide)
  have halg : (-(eHat 1 * eHat 2) + eHat 3 * eHat 4 * eHat 5 * eHat 6) * eHat 1 *
      (eHat 1 * eHat 2 + eHat 3 * eHat 4 * eHat 5 * eHat 6) =
      (2 : ℝ) • (eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6) := by
    set P := eHat 3 * eHat 4 * eHat 5 * eHat 6
    have ht1 : -(eHat 1 * eHat 2) * eHat 1 * (eHat 1 * eHat 2) = -eHat 1 := by
      calc -(eHat 1 * eHat 2) * eHat 1 * (eHat 1 * eHat 2)
          = -(eHat 1 * (eHat 2 * (eHat 1 * eHat 1) * eHat 2)) := by noncomm_ring
        _ = -eHat 1 := by rw [h1s, mul_one, h2s, mul_one]
    have ht2 : -(eHat 1 * eHat 2) * eHat 1 * P + P * eHat 1 * (eHat 1 * eHat 2) =
        (2 : ℝ) • (eHat 2 * P) := by
      calc -(eHat 1 * eHat 2) * eHat 1 * P + P * eHat 1 * (eHat 1 * eHat 2)
          = -(eHat 1 * (eHat 2 * eHat 1) * P) + P * ((eHat 1 * eHat 1) * eHat 2) := by
              noncomm_ring
        _ = eHat 2 * P + eHat 2 * P := by
              rw [h21, h1s, one_mul, mul_neg, neg_mul, neg_neg, ← mul_assoc (eHat 1), h1s,
                one_mul, h2c]
        _ = (2 : ℝ) • (eHat 2 * P) := (two_smul ℝ _).symm
    have ht3 : P * eHat 1 * P = eHat 1 := by
      rw [← h1c, mul_assoc, eHat_3456_sq, mul_one]
    calc (-(eHat 1 * eHat 2) + P) * eHat 1 * (eHat 1 * eHat 2 + P)
        = (-(eHat 1 * eHat 2) * eHat 1 * (eHat 1 * eHat 2)) +
            (-(eHat 1 * eHat 2) * eHat 1 * P + P * eHat 1 * (eHat 1 * eHat 2)) +
            P * eHat 1 * P := by noncomm_ring
      _ = (2 : ℝ) • (eHat 2 * P) := by rw [ht1, ht2, ht3]; abel
      _ = (2 : ℝ) • (eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6) := by simp [P, mul_assoc]
  rw [halg, smul_smul, inv_sqrt_two_mul_sq, one_smul]

private theorem basis_piBasisFun_singleton (I : Fin 10) :
    let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    CliffordAlgebra.basis minkowskiForm (Pi.basisFun ℝ (Fin 10)) {I} = eHat I := by
  let h2 : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  change CliffordAlgebra.basis minkowskiForm (Pi.basisFun ℝ (Fin 10)) {I} = eHat I
  rw [CliffordAlgebra.basis_singleton]
  simp [eHat_def]

private theorem basis_piBasisFun_23456 :
    let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    CliffordAlgebra.basis minkowskiForm (Pi.basisFun ℝ (Fin 10)) {2, 3, 4, 5, 6} =
      eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6 := by
  let h2 : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  change CliffordAlgebra.basis minkowskiForm (Pi.basisFun ℝ (Fin 10)) {2, 3, 4, 5, 6} =
    eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6
  have hb : (QuadraticMap.associated minkowskiForm).IsOrthoᵢ (Pi.basisFun ℝ (Fin 10)) := by
    intro i j hij
    change (QuadraticMap.associated minkowskiForm) (Pi.basisFun ℝ (Fin 10) i)
      (Pi.basisFun ℝ (Fin 10) j) = 0
    rw [Pi.basisFun_apply, Pi.basisFun_apply, QuadraticMap.associated_isOrtho]
    exact minkowskiForm_isOrtho_single hij
  have hsort : ({2, 3, 4, 5, 6} : Finset (Fin 10)).sort (· ≤ ·) = [2, 3, 4, 5, 6] := by
    have hperm : List.Perm
        (({2, 3, 4, 5, 6} : Finset (Fin 10)).sort (· ≤ ·)) [2, 3, 4, 5, 6] := by
      apply Multiset.coe_eq_coe.mp
      rw [Finset.sort_eq]
      decide
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide)
  rw [CliffordAlgebra.basis_eq_prod_map_sort hb, hsort]
  simp [eHat_def, mul_assoc]

/-- The grade-5 multivector $\hat{e}_2\hat{e}_3\hat{e}_4\hat{e}_5\hat{e}_6$ does not lie in the
1-vector subspace $Cl_{1,9}^1$, so the constant field $x \mapsto T$ is not a spin field. -/
theorem nonVectorPreservingSpinor_not_isSpinField :
    ¬ IsSpinField Set.univ (fun _ ↦ nonVectorPreservingSpinor) := by
  intro hspin
  obtain ⟨v, hv⟩ := ((isSpinField_iff _ _).mp hspin).2.2 0 (Set.mem_univ 0) 1
  rw [nonVectorPreservingSpinor_conj_eHat1] at hv
  let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let S₅ : Finset (Fin 10) := {2, 3, 4, 5, 6}
  let bE := Module.Basis.ExteriorAlgebra (Pi.basisFun ℝ (Fin 10))
  have hcoord5 : multivectorCoords (eHat 2 * eHat 3 * eHat 4 * eHat 5 * eHat 6) S₅ = 1 := by
    rw [← basis_piBasisFun_23456, multivectorCoords_def]
    simp only [LinearEquiv.trans_apply]
    rw [CliffordAlgebra.equivExterior_basis]
    exact (bE.equivFun_self S₅ S₅).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hcoord_iota : multivectorCoords (ι minkowskiForm v) S₅ = 0 := by
    have hv_sum : v = ∑ I : Fin 10, v I • Pi.single I 1 := by
      ext J; simp [Pi.single_apply]
    have hiota_sum : ι minkowskiForm v = ∑ I : Fin 10, v I • eHat I := by
      conv_lhs => rw [hv_sum]
      simp [map_sum, map_smul, eHat_def]
    rw [hiota_sum, map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero; intro I _
    rw [map_smul, Pi.smul_apply, ← basis_piBasisFun_singleton, multivectorCoords_def]
    simp only [LinearEquiv.trans_apply, smul_eq_mul]
    rw [CliffordAlgebra.equivExterior_basis]
    have hne : ({I} : Finset (Fin 10)) ≠ S₅ := fun heq ↦ by
      have hcard := congrArg Finset.card heq; simp [S₅] at hcard
    rw [show bE.equivFun (bE {I}) S₅ = if ({I} : Finset (Fin 10)) = S₅ then (1 : ℝ) else 0 from
      bE.equivFun_self {I} S₅, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have h10 : (1 : ℝ) = 0 := by rw [← hcoord5, ← hv, hcoord_iota]
  norm_num at h10

/-! ### Section 3.1.2 General Spin Field Product Theorem -/

/-- The Clifford product $\psi_1\psi_2$ of two spin fields on $U$ is again a spin field on $U$. -/
theorem spinField_mul_isSpinField
    {U : Set (Fin 4 → ℝ)} {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19}
    (h₁ : IsSpinField U ψ₁) (h₂ : IsSpinField U ψ₂) :
    IsSpinField U (fun x ↦ ψ₁ x * ψ₂ x) := by
  have hs₁ := (isSpinField_iff U ψ₁).mp h₁
  have hs₂ := (isSpinField_iff U ψ₂).mp h₂
  rw [isSpinField_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h0 : (0 : ZMod 2) + 0 = 0 := by decide
    rw [← h0]
    exact evenOdd_mul_le minkowskiForm 0 0 (Submodule.mul_mem_mul (hs₁.1 x hx) (hs₂.1 x hx))
  · intro x hx
    calc reverse (ψ₁ x * ψ₂ x) * (ψ₁ x * ψ₂ x)
        = reverse (ψ₂ x) * (reverse (ψ₁ x) * ψ₁ x) * ψ₂ x := by
            rw [reverse.map_mul]; noncomm_ring
      _ = reverse (ψ₂ x) * 1 * ψ₂ x := by rw [hs₁.2.1 x hx]
      _ = 1 := by rw [mul_one, hs₂.2.1 x hx]
  · intro x hx I
    obtain ⟨v, hv⟩ := hs₁.2.2 x hx I
    have hv_sum : v = ∑ J : Fin 10, v J • Pi.single J 1 := by
      ext K; simp [Pi.single_apply]
    have hconj₁ : reverse (ψ₁ x) * eHat I * ψ₁ x = ∑ J : Fin 10, v J • eHat J := by
      rw [← hv]; conv_lhs => rw [hv_sum]
      simp only [map_sum, map_smul, eHat_def]
    have hconj₁₂ : reverse (ψ₁ x * ψ₂ x) * eHat I * (ψ₁ x * ψ₂ x) =
        ∑ J : Fin 10, v J • (reverse (ψ₂ x) * eHat J * ψ₂ x) := by
      calc reverse (ψ₁ x * ψ₂ x) * eHat I * (ψ₁ x * ψ₂ x)
          = reverse (ψ₂ x) * (reverse (ψ₁ x) * eHat I * ψ₁ x) * ψ₂ x := by
              rw [reverse.map_mul]; noncomm_ring
        _ = reverse (ψ₂ x) * (∑ J : Fin 10, v J • eHat J) * ψ₂ x := by rw [hconj₁]
        _ = ∑ J : Fin 10, v J • (reverse (ψ₂ x) * eHat J * ψ₂ x) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun J _ ↦ by rw [mul_smul_comm, smul_mul_assoc]
    rw [hconj₁₂]
    exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (hs₂.2.2 x hx J)

/-- If $\psi_1$ and $\psi_2$ solve the Killing spin field equation with generators
$\Omega^{(1)}_\alpha$ and $\Omega^{(2)}_\alpha$ respectively and $\tilde{\psi}_1\psi_1 = 1$,
then $\psi_1\psi_2$ is differentiable and satisfies
$\partial_\alpha(\psi_1\psi_2) = (\Omega^{(1)}_\alpha + \psi_1\Omega^{(2)}_\alpha\tilde{\psi}_1)
(\psi_1\psi_2)$. -/
theorem spinField_mul_killing_pde
    {U : Set (Fin 4 → ℝ)} {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19}
    {omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hks₁ : SatisfiesKillingSpinEq U ψ₁ omega₁ H₁ A₁)
    (hks₂ : SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂)
    (hnorm₁ : ∀ x ∈ U, reverse (ψ₁ x) * ψ₁ x = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    DifferentiableClAt (fun y ↦ ψ₁ y * ψ₂ y) x ∧
      ∀ alpha : Fin 4,
        partialCl alpha (fun y ↦ ψ₁ y * ψ₂ y) x =
          (killingBivector omega₁ H₁ A₁ x alpha +
            ψ₁ x * killingBivector omega₂ H₂ A₂ x alpha * reverse (ψ₁ x)) *
            (ψ₁ x * ψ₂ x) := by
  have hk₁ := (satisfiesKillingSpinEq_iff U ψ₁ omega₁ H₁ A₁).mp hks₁
  have hk₂ := (satisfiesKillingSpinEq_iff U ψ₂ omega₂ H₂ A₂).mp hks₂
  refine ⟨differentiableClAt_mul (hk₁.1 x hx) (hk₂.1 x hx), fun alpha ↦ ?_⟩
  rw [partialCl_mul alpha (hk₁.1 x hx) (hk₂.1 x hx), hk₁.2 x hx alpha, hk₂.2 x hx alpha]
  calc (killingBivector omega₁ H₁ A₁ x alpha * ψ₁ x) * ψ₂ x +
        ψ₁ x * (killingBivector omega₂ H₂ A₂ x alpha * ψ₂ x)
      = killingBivector omega₁ H₁ A₁ x alpha * (ψ₁ x * ψ₂ x) +
          ψ₁ x * killingBivector omega₂ H₂ A₂ x alpha * 1 * ψ₂ x := by noncomm_ring
    _ = killingBivector omega₁ H₁ A₁ x alpha * (ψ₁ x * ψ₂ x) +
          ψ₁ x * killingBivector omega₂ H₂ A₂ x alpha * (reverse (ψ₁ x) * ψ₁ x) * ψ₂ x := by
            rw [hnorm₁ x hx]
    _ = (killingBivector omega₁ H₁ A₁ x alpha +
          ψ₁ x * killingBivector omega₂ H₂ A₂ x alpha * reverse (ψ₁ x)) *
          (ψ₁ x * ψ₂ x) := by noncomm_ring

end

end Papers.arxiv_2406_12855
