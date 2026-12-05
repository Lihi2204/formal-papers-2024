module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2405_05056.MassiveProductTriple

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exact Spectra, Traces, Complex Berezin Determinant, and Coupling Shift

This module formalizes the exact spectra of the commutator Dirac operator `fuzzyDiracOp` and the
massive product Dirac operator `massiveDiracOp`, the vanishing of odd power traces by chiral
symmetry, the exact quadratic and quartic trace formulas with the quadratic coupling shift
`g2 ↦ g2 + 2 m^2 g4`, the complex Berezin determinant evaluation, and the KO-dimension `0`
symmetry identity for the ungraded real pairing from Sections 2.3 and 4.2 of Khalkhali,
Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`). All results are proved under standard Lean axioms.

## Source correspondence

* Section 2.3 (`subsec:fermionic_model`, lines 330–355): exact spectra
  `eq:spectrum_of_fuzzy_D_from_H` and `eq:spectrum_of_D_with_mass_from_H`, Berezin determinant,
  and KO-dimension `0` symmetry witness on the ungraded real pairing.
* Section 4.2 (`subsec:estimators_non_zero_mass`, lines 1107–1115): quartic massive trace
  expansion and quadratic coupling shift `g2 ↦ g2 + 2 m^2 g4`.
-/

public section
noncomputable section

open Complex
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

section MassiveDiracSpectra

/-- The `2 × 2` Pauli mass block `δ σ₁ + m σ₂ = TauCeti.pauli ![δ, m, 0]`. -/
def pauliMassBlock (δ m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![δ, m, 0]
/-- Definitional formula for `pauliMassBlock`. -/
theorem pauliMassBlock_def (δ m : ℝ) : pauliMassBlock δ m = TauCeti.pauli ![δ, m, 0] := by rfl

/-- Trace, determinant, square, and quartic trace identities for `pauliMassBlock δ m`. -/
theorem pauliMassBlock_identities (δ m : ℝ) :
    (pauliMassBlock δ m).trace = 0 ∧
    (pauliMassBlock δ m).det = -((m ^ 2 + δ ^ 2 : ℝ) : ℂ) ∧
    pauliMassBlock δ m * pauliMassBlock δ m =
      ((m ^ 2 + δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (pauliMassBlock δ m ^ 2).trace = 2 * ((m ^ 2 + δ ^ 2 : ℝ) : ℂ) ∧
    (pauliMassBlock δ m ^ 4).trace = 2 * (((m ^ 2 + δ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hdot : (![δ, m, 0] ⬝ᵥ ![δ, m, 0]) = m ^ 2 + δ ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  have hmul : pauliMassBlock δ m * pauliMassBlock δ m =
      ((m ^ 2 + δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliMassBlock_def, TauCeti.pauli_mul_self, hdot]
  have hsq : pauliMassBlock δ m ^ 2 =
      ((m ^ 2 + δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [sq, hmul]
  have hpow4 : pauliMassBlock δ m ^ 4 =
      (((m ^ 2 + δ ^ 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, sq, smul_mul_smul, one_mul, ← sq,
      Complex.ofReal_pow]
  refine ⟨TauCeti.trace_pauli ![δ, m, 0], ?_, hmul, ?_, ?_⟩
  · rw [pauliMassBlock_def, TauCeti.det_pauli, hdot]
  · rw [hsq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp [mul_comm]
  · rw [hpow4, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp [mul_comm]

private def pauliMassEigenval (δ m : ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then Real.sqrt (m ^ 2 + δ ^ 2) else -Real.sqrt (m ^ 2 + δ ^ 2)
@[simp] private theorem pauliMassEigenval_zero (δ m : ℝ) :
    pauliMassEigenval δ m 0 = Real.sqrt (m ^ 2 + δ ^ 2) := rfl
@[simp] private theorem pauliMassEigenval_one (δ m : ℝ) :
    pauliMassEigenval δ m 1 = -Real.sqrt (m ^ 2 + δ ^ 2) := rfl

private theorem toE2CLM_pauliMassBlock (δ m : ℝ) :
    toE2CLM (pauliMassBlock δ m) = (δ : ℂ) • pauliSigma1CLM + (m : ℂ) • pauliSigma2CLM := by
  rw [pauliSigma1CLM_def, pauliSigma2CLM_def]
  change toE2CLM (pauliMassBlock δ m) =
    (δ : ℂ) • toE2CLM pauliSigma1 + (m : ℂ) • toE2CLM pauliSigma2
  rw [← map_smul, ← map_smul, ← map_add]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMassBlock_def, pauliSigma1_eq, pauliSigma2_eq, TauCeti.pauli_apply, sub_eq_add_neg]

/-- Explicit `ℂ`-basis of `EuclideanSpace ℂ (Fin 2)` diagonalizing `δ σ₁ + m σ₂` with eigenvalues
`+√(m^2 + δ^2)` and `-√(m^2 + δ^2)`. -/
def pauliMassBlockBasis (δ m : ℝ) : Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  if h0 : m ^ 2 + δ ^ 2 = 0 then (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  else
    let r : ℝ := Real.sqrt (m ^ 2 + δ ^ 2)
    let z : ℂ := (δ : ℂ) - (m : ℂ) * I
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![z, -z; (r : ℂ), (r : ℂ)]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(2 * z)⁻¹, (2 * (r : ℂ))⁻¹; -(2 * z)⁻¹, (2 * (r : ℂ))⁻¹]
    have hpos : 0 < m ^ 2 + δ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg m) (sq_nonneg δ)) (Ne.symm h0)
    have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hz : z ≠ 0 := fun hzeq ↦ h0 (by
      rw [show m = 0 by simpa [z] using congrArg Complex.im hzeq,
        show δ = 0 by simpa [z] using congrArg Complex.re hzeq]; norm_num)
    have hPP : P * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply]
      · simp; field_simp [hz]; ring
      · simp
      · simp
      · simp; field_simp [hr]; ring
    have hinvP : Pinv * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply]
      · simp; field_simp [hz, hr]; ring
      · simp; field_simp [hz, hr]; ring
      · simp; field_simp [hz, hr]; ring
      · simp; field_simp [hz, hr]; ring
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
      (LinearEquiv.ofLinearMap (toE2CLM P).toLinearMap (toE2CLM Pinv).toLinearMap
        (LinearMap.ext fun v ↦ by
          change (toE2CLM P * toE2CLM Pinv) v = v; rw [← map_mul, hPP, map_one]; rfl)
        (LinearMap.ext fun v ↦ by
          change (toE2CLM Pinv * toE2CLM P) v = v; rw [← map_mul, hinvP, map_one]; rfl))

private theorem pauliMassBlock_basis_eigen (δ m : ℝ) (s : Fin 2) :
    ((δ : ℂ) • pauliSigma1CLM + (m : ℂ) • pauliSigma2CLM) (pauliMassBlockBasis δ m s) =
      (pauliMassEigenval δ m s : ℂ) • pauliMassBlockBasis δ m s := by
  rw [← toE2CLM_pauliMassBlock]; unfold pauliMassBlockBasis
  split_ifs with h0
  · have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg δ]
    have hδ : δ = 0 := by nlinarith [sq_nonneg m, sq_nonneg δ]
    subst hm; subst hδ
    have hp0 : pauliMassBlock 0 0 = 0 := by
      rw [pauliMassBlock_def,
        show ![(0 : ℝ), 0, 0] = (0 : Fin 3 → ℝ) from by ext i; fin_cases i <;> rfl]
      exact map_zero _
    fin_cases s <;> simp [hp0]
  · have hpos : 0 < m ^ 2 + δ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg m) (sq_nonneg δ)) (Ne.symm h0)
    let r : ℝ := Real.sqrt (m ^ 2 + δ ^ 2)
    let z : ℂ := (δ : ℂ) - (m : ℂ) * I
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![z, -z; (r : ℂ), (r : ℂ)]
    let Dmat : Matrix (Fin 2) (Fin 2) ℂ := !![(r : ℂ), 0; 0, -(r : ℂ)]
    have hrsq : (r : ℂ) ^ 2 = (m : ℂ) ^ 2 + (δ : ℂ) ^ 2 := by
      have h1 : r ^ 2 = m ^ 2 + δ ^ 2 := Real.sq_sqrt hpos.le
      exact_mod_cast h1
    have hMP : pauliMassBlock δ m * P = P * Dmat := by
      have h00 : (pauliMassBlock δ m * P) 0 0 = (P * Dmat) 0 0 := by
        simp only [pauliMassBlock_def, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, P, Dmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one]
        norm_num [z]
      have h01 : (pauliMassBlock δ m * P) 0 1 = (P * Dmat) 0 1 := by
        simp only [pauliMassBlock_def, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, P, Dmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one]
        norm_num [z]; ring
      have h10 : (pauliMassBlock δ m * P) 1 0 = (P * Dmat) 1 0 := by
        simp only [pauliMassBlock_def, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, P, Dmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one]
        norm_num [z]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -hrsq - (m : ℂ) ^ 2 * hI
      have h11 : (pauliMassBlock δ m * P) 1 1 = (P * Dmat) 1 1 := by
        simp only [pauliMassBlock_def, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, P, Dmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one]
        norm_num [z]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination hrsq + (m : ℂ) ^ 2 * hI
      ext i j; fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    change (toE2CLM (pauliMassBlock δ m) * toE2CLM P)
        ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis s) =
      (pauliMassEigenval δ m s : ℂ) • toE2CLM P ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis s)
    rw [← map_mul, hMP, map_mul, mul_apply_eq_comp, ← map_smul]; congr 1
    ext i; rw [toE2CLM_apply_coord]
    fin_cases s <;> fin_cases i <;>
      simp [Dmat, r, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- Fibered `ℂ`-basis of `M_N(ℂ) ⊗ ℂ²` induced by a family `f` of spinor bases on `ℂ²`. -/
def diagSpinorBasis {N : ℕ}
    (f : Fin N × Fin N → Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    Module.Basis ((Fin N × Fin N) × Fin 2) ℂ
      (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinearMap
      { toFun := fun X ↦
          Finsupp.onFinset Finset.univ (fun q ↦ (f q.1).repr (X q.1.1 q.1.2) q.2)
            (fun _ _ ↦ Finset.mem_univ _)
        map_add' := fun X Y ↦ by ext q; simp
        map_smul' := fun c X ↦ by ext q; simp }
      { toFun := fun c ↦ Matrix.of fun i j ↦ ∑ s : Fin 2, c ((i, j), s) • f (i, j) s
        map_add' := fun c d ↦ by ext i j; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by ext i j; simp [smul_smul] }
      (LinearMap.ext fun c ↦ by
        ext ⟨p, s⟩
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          Finsupp.onFinset_apply, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, LinearMap.id_apply]
        fin_cases s <;> simp [Fin.sum_univ_two])
      (LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          Finsupp.onFinset_apply, Fin.sum_univ_two, LinearMap.id_apply]
        rw [← Fin.sum_univ_two fun s ↦ ((f (i, j)).repr (X i j) s) • f (i, j) s,
          Module.Basis.sum_repr]))

/-- Evaluation of `diagSpinorBasis f` as an elementary tensor `E_{q.1} ⊗ f q.1 q.2`. -/
theorem diagSpinorBasis_apply {N : ℕ}
    (f : Fin N × Fin N → Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    (q : (Fin N × Fin N) × Fin 2) :
    diagSpinorBasis f q =
      matTensor (Matrix.stdBasis ℂ (Fin N) (Fin N) q.1) (f q.1 q.2) := by
  change (diagSpinorBasis f).repr.symm (Finsupp.single q 1) = _
  refine Matrix.ext fun i j ↦ ?_
  change (∑ s : Fin 2, (Finsupp.single q (1 : ℂ)) ((i, j), s) • f (i, j) s) = _
  rw [matTensor_apply, Matrix.stdBasis_eq_single, Matrix.single_apply]
  by_cases hp : q.1 = (i, j)
  · rcases q with ⟨⟨i', j'⟩, s₀⟩
    injection hp with hi hj; subst hi; subst hj
    rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by simp [hs.symm]) (by simp)]; simp
  · have hne : ¬(q.1.1 = i ∧ q.1.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hqs : q ≠ ((i, j), s) := fun h ↦ hp (congrArg Prod.fst h)
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqs, zero_smul]

/-- Eigenvalues `±√(m^2 + (λ_i - λ_j)^2)` of `massiveDiracOp N H m` indexed by
`(Fin N × Fin N) × Fin 2`. -/
def massiveEigenval {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (m : ℝ)
    (q : (Fin N × Fin N) × Fin 2) : ℝ :=
  pauliMassEigenval (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2
/-- Definitional formula for `massiveEigenval`. -/
theorem massiveEigenval_def {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) (q : (Fin N × Fin N) × Fin 2) :
    massiveEigenval hH m q =
      if q.2 = 0 then Real.sqrt (m ^ 2 + (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) ^ 2)
      else -Real.sqrt (m ^ 2 + (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) ^ 2) := by rfl

/-- Explicit `ℂ`-basis of `M_N(ℂ) ⊗ ℂ²` diagonalizing `massiveDiracOp N H m`. -/
def massiveEigenbasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (m : ℝ) :
    Module.Basis ((Fin N × Fin N) × Fin 2) ℂ
      (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :=
  (diagSpinorBasis fun p ↦ pauliMassBlockBasis (hH.eigenvalues p.1 - hH.eigenvalues p.2) m).map
    (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary)

/-- Eigenvector equation `massiveDiracOp N H m (b q) = massiveEigenval hH m q • b q`. -/
theorem massiveDiracOp_massiveEigenbasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (q : (Fin N × Fin N) × Fin 2) :
    massiveDiracOp N H m (massiveEigenbasis hH m q) =
      (massiveEigenval hH m q : ℂ) • massiveEigenbasis hH m q := by
  have hb : massiveEigenbasis hH m q = matTensor (fuzzyEigenbasis hH q.1)
      (pauliMassBlockBasis (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2) := by
    dsimp [massiveEigenbasis]
    rw [diagSpinorBasis_apply, matUnitaryConjLinearEquiv_matTensor,
      ← matUnitaryConjLinearEquiv_complex_apply, ← fuzzyEigenbasis_apply]
  rw [hb, massiveDiracOp_matTensor, fuzzyDiracOp_fuzzyEigenbasis hH q.1, matTensor_smul_left,
    ← matTensor_smul_right, ← matTensor_smul_right, ← matTensor_add_right]
  have heig : ((hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2 : ℝ) : ℂ) •
        pauliSigma1CLM (pauliMassBlockBasis (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2) +
      (m : ℂ) •
        pauliSigma2CLM (pauliMassBlockBasis (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2) =
      (massiveEigenval hH m q : ℂ) •
        pauliMassBlockBasis (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2 :=
    pauliMassBlock_basis_eigen (hH.eigenvalues q.1.1 - hH.eigenvalues q.1.2) m q.2
  rw [heig, matTensor_smul_right]

private theorem massiveDiracOp_diagSpinorBasis (N : ℕ) (lam : Fin N → ℝ) (m : ℝ)
    (q : (Fin N × Fin N) × Fin 2) :
    massiveDiracOp N (ProbabilityTheory.diagReal lam) m
      (diagSpinorBasis (fun p ↦ pauliMassBlockBasis (lam p.1 - lam p.2) m) q) =
      (pauliMassEigenval (lam q.1.1 - lam q.1.2) m q.2 : ℂ) •
        diagSpinorBasis (fun p ↦ pauliMassBlockBasis (lam p.1 - lam p.2) m) q := by
  rw [diagSpinorBasis_apply, massiveDiracOp_matTensor, fuzzyDiracOp_diagReal_stdBasis,
    matTensor_smul_left, ← matTensor_smul_right, ← matTensor_smul_right, ← matTensor_add_right]
  have heig : ((lam q.1.1 - lam q.1.2 : ℝ) : ℂ) •
        pauliSigma1CLM (pauliMassBlockBasis (lam q.1.1 - lam q.1.2) m q.2) +
      (m : ℂ) • pauliSigma2CLM (pauliMassBlockBasis (lam q.1.1 - lam q.1.2) m q.2) =
      (pauliMassEigenval (lam q.1.1 - lam q.1.2) m q.2 : ℂ) •
        pauliMassBlockBasis (lam q.1.1 - lam q.1.2) m q.2 :=
    pauliMassBlock_basis_eigen (lam q.1.1 - lam q.1.2) m q.2
  rw [heig, matTensor_smul_right]

/-- Operator square identity `(massiveDiracOp N H m)^2 = D_fuzzy^2 ⊗ 1 + m^2 • 1`. -/
theorem massiveDiracOp_sq (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    massiveDiracOp N H m * massiveDiracOp N H m =
      (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
          matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) ^ 2 +
        ((m ^ 2 : ℝ) : ℂ) • 1 := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [matrix_eq_sum_matTensor_single X]
  simp only [map_sum, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
        matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) (matTensor A v) =
      matTensor (fuzzyDiracOp H A) v := fun A v ↦ by simp [sub_apply, ← matTensor_sub_left]
  have hs1 : ∀ v, pauliSigma1CLM (pauliSigma1CLM v) = v :=
    fun v ↦ congrArg (· v) pauliSigma1CLM_mul_self
  have hs2 : ∀ v, pauliSigma2CLM (pauliSigma2CLM v) = v :=
    fun v ↦ congrArg (· v) pauliSigma2CLM_mul_self
  have hanti : ∀ v, pauliSigma1CLM (pauliSigma2CLM v) = -pauliSigma2CLM (pauliSigma1CLM v) :=
    fun v ↦ congrArg (· v) pauliSigma1CLM_anticomm_sigma2
  have hneg : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin 2)),
      matTensor A (-w) = -matTensor A w := fun A w ↦ by ext r c; simp
  simp only [massiveDiracOp_matTensor, map_add, map_smul, hs1, hs2, hanti, h1, hneg,
    ← matTensor_smul_right, smul_neg, Complex.ofReal_pow, smul_smul, ← sq]
  abel

private theorem spectrum_clm_eq_range_of_diagonal_basis {ι M : Type*} [Finite ι]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] (b : Module.Basis ι ℂ M)
    (T : M →L[ℂ] M) (μ : ι → ℂ) (hμ : ∀ i, T (b i) = μ i • b i) :
    spectrum ℂ T = Set.range μ := by
  have : FiniteDimensional ℂ M := Module.Finite.of_basis b
  ext z
  rw [spectrum.mem_iff, not_iff_comm, Set.mem_range, not_exists]
  refine ⟨fun hz ↦ ?_, fun hunit i hμi ↦ ?_⟩
  · let S : M →L[ℂ] M := (b.constr ℂ fun i ↦ (z - μ i)⁻¹ • b i).toContinuousLinearMap
    have hTS : (algebraMap ℂ (M →L[ℂ] M) z - T) * S = 1 := by
      refine ContinuousLinearMap.coe_inj.mp (b.ext fun i ↦ ?_)
      change (algebraMap ℂ (M →L[ℂ] M) z - T) ((b.constr ℂ fun j ↦ (z - μ j)⁻¹ • b j) (b i)) = b i
      rw [Module.Basis.constr_basis, map_smul, sub_apply, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self, hμ i, ← sub_smul, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (hz i))), one_smul]
    have hST : S * (algebraMap ℂ (M →L[ℂ] M) z - T) = 1 := by
      refine ContinuousLinearMap.coe_inj.mp (b.ext fun i ↦ ?_)
      change (b.constr ℂ fun j ↦ (z - μ j)⁻¹ • b j)
        ((algebraMap ℂ (M →L[ℂ] M) z - T) (b i)) = b i
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hμ i,
        ← sub_smul, map_smul, Module.Basis.constr_basis, smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm (hz i))), one_smul]
    exact ⟨⟨algebraMap ℂ (M →L[ℂ] M) z - T, S, hTS, hST⟩, rfl⟩
  · subst hμi; rcases hunit with ⟨u, hu⟩
    have hzero : (u : M →L[ℂ] M) (b i) = 0 := by
      rw [hu, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hμ i,
        sub_self]
    exact b.ne_zero i (by
      calc b i = ((u⁻¹ * u : Units (M →L[ℂ] M)) : M →L[ℂ] M) (b i) := by simp
        _ = (↑u⁻¹ : M →L[ℂ] M) ((u : M →L[ℂ] M) (b i)) := rfl
        _ = 0 := by rw [hzero, map_zero])

/-- Exact spectrum of `fuzzyDiracOp H`: `{λ_i - λ_j | λ_i, λ_j ∈ spectrum ℝ H}`. -/
theorem spectrum_fuzzyDiracOp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    spectrum ℂ (fuzzyDiracOp H) =
      {z : ℂ | ∃ a ∈ spectrum ℝ H, ∃ b ∈ spectrum ℝ H, z = ((a - b : ℝ) : ℂ)} := by
  rw [spectrum_clm_eq_range_of_diagonal_basis (fuzzyEigenbasis hH) (fuzzyDiracOp H)
    (fun p : Fin N × Fin N ↦ ((hH.eigenvalues p.1 - hH.eigenvalues p.2 : ℝ) : ℂ))
    (fuzzyDiracOp_fuzzyEigenbasis hH), hH.spectrum_real_eq_range_eigenvalues]
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h.symm⟩,
    fun ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ ↦ ⟨i, j, h.symm⟩⟩

/-- Exact spectrum of `massiveDiracOp N H m`:
`{±√(m^2 + (λ_i - λ_j)^2) | λ_i, λ_j ∈ spectrum ℝ H}`. -/
theorem spectrum_massiveDiracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) :
    spectrum ℂ (massiveDiracOp N H m) =
      {z : ℂ | ∃ a ∈ spectrum ℝ H, ∃ b ∈ spectrum ℝ H,
        z = (Real.sqrt (m ^ 2 + (a - b) ^ 2) : ℂ) ∨
          z = (-(Real.sqrt (m ^ 2 + (a - b) ^ 2)) : ℂ)} := by
  rw [spectrum_clm_eq_range_of_diagonal_basis (massiveEigenbasis hH m) (massiveDiracOp N H m)
    (fun q ↦ (massiveEigenval hH m q : ℂ)) (massiveDiracOp_massiveEigenbasis hH m),
    hH.spectrum_real_eq_range_eigenvalues]
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨i, j, s, rfl⟩; refine ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, ?_⟩
    fin_cases s <;> simp [massiveEigenval]
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl | rfl⟩
    · exact ⟨i, j, 0, by simp [massiveEigenval]⟩
    · exact ⟨i, j, 1, by simp [massiveEigenval]⟩

/-- Every odd power of `massiveDiracOp N H m` has trace zero by chiral symmetry. -/
theorem trace_massiveDiracOp_odd_pow_eq_zero (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (k : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((massiveDiracOp N H m).toLinearMap ^ (2 * k + 1)) = 0 := by
  rw [trace_of_diagonal_basis (massiveEigenbasis hH m) _
    (fun q ↦ (massiveEigenval hH m q : ℂ) ^ (2 * k + 1))
    (fun q ↦ linearMap_pow_apply_of_eigen (massiveDiracOp N H m).toLinearMap
      (massiveDiracOp_massiveEigenbasis hH m q) (2 * k + 1)), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [massiveEigenval, pauliMassEigenval_zero, pauliMassEigenval_one]
  rw [Complex.ofReal_neg, Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel]

/-- Even power-trace formula `Tr(D_{diag(lam)}^(2k)) = 2 ∑_{i, j} (m^2 + (lam i - lam j)^2)^k`.
-/
theorem trace_massiveDiracOp_diagReal_even_pow (N : ℕ) (lam : Fin N → ℝ) (m : ℝ)
    (k : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap ^ (2 * k)) =
      2 * ∑ i : Fin N, ∑ j : Fin N, (((m ^ 2 + (lam i - lam j) ^ 2) ^ k : ℝ) : ℂ) := by
  rw [trace_of_diagonal_basis
    (diagSpinorBasis fun p ↦ pauliMassBlockBasis (lam p.1 - lam p.2) m) _
    (fun q ↦ (pauliMassEigenval (lam q.1.1 - lam q.1.2) m q.2 : ℂ) ^ (2 * k))
    (fun q ↦ linearMap_pow_apply_of_eigen _ (massiveDiracOp_diagSpinorBasis N lam m q) (2 * k)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, pauliMassEigenval_zero, pauliMassEigenval_one, Complex.ofReal_neg,
    pow_mul, pow_mul, neg_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + (lam i - lam j) ^ 2), ← Complex.ofReal_pow]
  ring

/-- Intertwining of `massiveDiracOp` under unitary conjugation `H ↦ U H Uᴴ`. -/
theorem massiveDiracOp_conj_unitary (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    (massiveDiracOp N ((U : Matrix (Fin N) (Fin N) ℂ) * H *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) m).toLinearMap =
      (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U).conj
        (massiveDiracOp N H m).toLinearMap := by
  refine LinearMap.ext fun X ↦ ?_
  rw [matrix_eq_sum_matTensor_single X]
  simp only [map_sum, LinearEquiv.conj_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, matUnitaryConjLinearEquiv_symm_matTensor, massiveDiracOp_matTensor,
    map_add, map_smul, matUnitaryConjLinearEquiv_matTensor]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hc : fuzzyDiracOp ((U : Matrix (Fin N) (Fin N) ℂ) * H *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (Matrix.single i j (1 : ℂ)) =
      (U : Matrix (Fin N) (Fin N) ℂ) *
        fuzzyDiracOp H ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Matrix.single i j (1 : ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    have hcon := congrArg (fun L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ ↦
      L (Matrix.single i j (1 : ℂ))) (fuzzyDiracOp_conj_unitary U H)
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe, matUnitaryConjLinearEquiv_complex_apply,
      matUnitaryConjLinearEquiv_complex_symm_apply] using hcon
  have hid : (U : Matrix (Fin N) (Fin N) ℂ) * ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      Matrix.single i j (1 : ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)) *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = Matrix.single i j (1 : ℂ) := by
    calc _ = ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
          Matrix.single i j (1 : ℂ) *
          ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hc]; congr 2; rw [hid]

/-- Exact quadratic trace `Tr(D^2) = 2 ∑_{i, j} (m^2 + (λ_i - λ_j)^2) = 2 Tr(D_fuzzy^2) +
2 N^2 m^2`. -/
theorem trace_massiveDiracOp_sq (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp N H m).toLinearMap ^ 2) =
      2 * ∑ i : Fin N, ∑ j : Fin N,
        ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) ∧
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp N H m).toLinearMap ^ 2) =
      2 * LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ 2) +
        2 * (N : ℂ) ^ 2 * (m : ℂ) ^ 2 := by
  have hconj : ((massiveDiracOp N H m).toLinearMap ^ 2) =
      (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary).conj
        ((massiveDiracOp N (ProbabilityTheory.diagReal hH.eigenvalues) m).toLinearMap ^ 2) := by
    conv_lhs => rw [spectral_eq_conj_diagReal hH]
    rw [massiveDiracOp_conj_unitary, sq, sq]; ext X; simp [LinearEquiv.conj_apply]
  have h1 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((massiveDiracOp N H m).toLinearMap ^ 2) =
      2 * ∑ i : Fin N, ∑ j : Fin N,
        ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
    simpa [pow_one] using (congrArg (LinearMap.trace ℂ _) hconj).trans
      ((LinearMap.trace_conj' _ _).trans (trace_massiveDiracOp_diagReal_even_pow N _ m 1))
  refine ⟨h1, ?_⟩
  rw [h1, trace_fuzzyDiracOp_pow hH 2]
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact quartic trace `Tr(D^4) = 2 ∑_{i, j} (m^2 + (λ_i - λ_j)^2)^2 =
2 Tr(D_fuzzy^4) + 4 m^2 Tr(D_fuzzy^2) + 2 N^2 m^4`. -/
theorem trace_massiveDiracOp_pow_four (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp N H m).toLinearMap ^ 4) =
      2 * ∑ i : Fin N, ∑ j : Fin N,
        (((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2) ^ 2 : ℝ) : ℂ) ∧
    LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp N H m).toLinearMap ^ 4) =
      2 * LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ 4) +
        4 * (m : ℂ) ^ 2 *
          LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ 2) +
        2 * (N : ℂ) ^ 2 * (m : ℂ) ^ 4 := by
  have hconj : ((massiveDiracOp N H m).toLinearMap ^ 4) =
      (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary).conj
        ((massiveDiracOp N (ProbabilityTheory.diagReal hH.eigenvalues) m).toLinearMap ^ 4) := by
    conv_lhs => rw [spectral_eq_conj_diagReal hH]
    rw [massiveDiracOp_conj_unitary]; ext X; simp [pow_succ, mul_apply_eq_comp,
      LinearEquiv.conj_apply]
  have h1 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((massiveDiracOp N H m).toLinearMap ^ 4) =
      2 * ∑ i : Fin N, ∑ j : Fin N,
        (((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2) ^ 2 : ℝ) : ℂ) := by
    simpa using (congrArg (LinearMap.trace ℂ _) hconj).trans
      ((LinearMap.trace_conj' _ _).trans (trace_massiveDiracOp_diagReal_even_pow N _ m 2))
  refine ⟨h1, ?_⟩
  rw [h1, trace_fuzzyDiracOp_pow hH 4, trace_fuzzyDiracOp_pow hH 2]
  have hexp : ∀ i j : Fin N,
      (((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2) ^ 2 : ℝ) : ℂ) =
        (((hH.eigenvalues i - hH.eigenvalues j) ^ 4 : ℝ) : ℂ) +
          2 * (m : ℂ) ^ 2 * (((hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) +
          (m : ℂ) ^ 4 := fun i j ↦ by push_cast; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Quadratic coupling shift `g2 ↦ g2 + 2 m^2 g4` under the massive product Dirac operator. -/
theorem massive_quartic_action_coupling_shift (g4 g2 m : ℝ) (N : ℕ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((g4 : ℂ) • (massiveDiracOp N H m).toLinearMap ^ 4 +
        (g2 : ℂ) • (massiveDiracOp N H m).toLinearMap ^ 2)).re =
      2 * (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ)
        ((g4 : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 4 +
          ((g2 + 2 * m ^ 2 * g4 : ℝ) : ℂ) • (fuzzyDiracOp H).toLinearMap ^ 2)).re +
        (2 * (N : ℝ) ^ 2 * m ^ 4 * g4 + 2 * (N : ℝ) ^ 2 * m ^ 2 * g2) := by
  let r4 : ℝ := ∑ i : Fin N, ∑ j : Fin N, (hH.eigenvalues i - hH.eigenvalues j) ^ 4
  let r2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, (hH.eigenvalues i - hH.eigenvalues j) ^ 2
  have ht4 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ 4) =
      (r4 : ℂ) := by rw [trace_fuzzyDiracOp_pow hH 4]; simp [r4]
  have ht2 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) ((fuzzyDiracOp H).toLinearMap ^ 2) =
      (r2 : ℂ) := by rw [trace_fuzzyDiracOp_pow hH 2]; simp [r2]
  rw [map_add, map_smul, map_smul, (trace_massiveDiracOp_pow_four N hH m).2,
    (trace_massiveDiracOp_sq N hH m).2, map_add, map_smul, map_smul, ht4, ht2]
  have hcast1 : (g4 : ℂ) • (2 * (r4 : ℂ) + 4 * (m : ℂ) ^ 2 * (r2 : ℂ) + 2 * (N : ℂ) ^ 2 *
      (m : ℂ) ^ 4) + (g2 : ℂ) • (2 * (r2 : ℂ) + 2 * (N : ℂ) ^ 2 * (m : ℂ) ^ 2) =
      ((g4 * (2 * r4 + 4 * m ^ 2 * r2 + 2 * (N : ℝ) ^ 2 * m ^ 4) +
        g2 * (2 * r2 + 2 * (N : ℝ) ^ 2 * m ^ 2) : ℝ) : ℂ) := by
    simp only [smul_eq_mul]; push_cast; ring
  have hcast2 : (g4 : ℂ) • (r4 : ℂ) + ((g2 + 2 * m ^ 2 * g4 : ℝ) : ℂ) • (r2 : ℂ) =
      ((g4 * r4 + (g2 + 2 * m ^ 2 * g4) * r2 : ℝ) : ℂ) := by
    simp only [smul_eq_mul]; push_cast; ring
  rw [hcast1, hcast2, Complex.ofReal_re, Complex.ofReal_re]; ring

/-- Concrete `N = 2` check at `H = diag(1, -1)` and `m = 1`: `Tr(D^4) = 104`, whereas
`2 Tr(D_fuzzy^4) + 2 m^2 Tr(D_fuzzy^2) + 2 m^4 = 82 ≠ 104`. -/
theorem erratum_trace_pow_four_display :
    LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 2)))
        ((massiveDiracOp 2 (ProbabilityTheory.diagReal ![1, -1]) 1).toLinearMap ^ 4) = 104 ∧
      2 * LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) ℂ)
            ((fuzzyDiracOp (ProbabilityTheory.diagReal ![1, -1])).toLinearMap ^ 4) +
          2 * (1 : ℂ) ^ 2 * LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) ℂ)
            ((fuzzyDiracOp (ProbabilityTheory.diagReal ![1, -1])).toLinearMap ^ 2) +
          2 * (1 : ℂ) ^ 4 = 82 ∧
      LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 2)))
          ((massiveDiracOp 2 (ProbabilityTheory.diagReal ![1, -1]) 1).toLinearMap ^ 4) ≠
        2 * LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) ℂ)
              ((fuzzyDiracOp (ProbabilityTheory.diagReal ![1, -1])).toLinearMap ^ 4) +
            2 * (1 : ℂ) ^ 2 * LinearMap.trace ℂ (Matrix (Fin 2) (Fin 2) ℂ)
              ((fuzzyDiracOp (ProbabilityTheory.diagReal ![1, -1])).toLinearMap ^ 2) +
            2 * (1 : ℂ) ^ 4 := by
  have h1 := trace_massiveDiracOp_diagReal_even_pow 2 ![1, -1] 1 2
  have hf4 := trace_fuzzyDiracOp_diagReal_pow ![1, -1] 4
  have hf2 := trace_fuzzyDiracOp_diagReal_pow ![1, -1] 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 hf4 hf2
  norm_num at h1 hf4 hf2
  exact ⟨h1, by rw [hf4, hf2]; norm_num, by rw [h1, hf4, hf2]; norm_num⟩

private theorem det_massiveDiracOp_diagReal (N : ℕ) (lam : Fin N → ℝ) (m : ℝ) :
    LinearMap.det (massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap =
      (-1 : ℂ) ^ (N ^ 2) *
        ∏ i : Fin N, ∏ j : Fin N, ((m ^ 2 + (lam i - lam j) ^ 2 : ℝ) : ℂ) := by
  classical
  rw [det_of_diagonal_basis
    (diagSpinorBasis fun p ↦ pauliMassBlockBasis (lam p.1 - lam p.2) m) _
    (fun q ↦ (pauliMassEigenval (lam q.1.1 - lam q.1.2) m q.2 : ℂ))
    (massiveDiracOp_diagSpinorBasis N lam m), Fintype.prod_prod_type]
  have hpair : ∀ p : Fin N × Fin N,
      (∏ s : Fin 2, (pauliMassEigenval (lam p.1 - lam p.2) m s : ℂ)) =
        (-1 : ℂ) * ((m ^ 2 + (lam p.1 - lam p.2) ^ 2 : ℝ) : ℂ) := fun p ↦ by
    rw [Fin.prod_univ_two, pauliMassEigenval_zero, pauliMassEigenval_one]
    have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ m ^ 2 + (lam p.1 - lam p.2) ^ 2)
    exact_mod_cast (by linear_combination -hsq :
      Real.sqrt (m ^ 2 + (lam p.1 - lam p.2) ^ 2) *
        (-Real.sqrt (m ^ 2 + (lam p.1 - lam p.2) ^ 2)) = (-1) * (m ^ 2 + (lam p.1 - lam p.2) ^ 2))
  simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [Fintype.prod_prod_type]

/-- Exact determinant of `massiveDiracOp N H m`:
`det D = (-1)^(N^2) * ∏_{i, j} (m^2 + (λ_i - λ_j)^2)`. -/
theorem det_massiveDiracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) :
    LinearMap.det (massiveDiracOp N H m).toLinearMap =
      (-1 : ℂ) ^ (N ^ 2) *
        ∏ i : Fin N, ∏ j : Fin N,
          ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [spectral_eq_conj_diagReal hH]
  rw [massiveDiracOp_conj_unitary]
  let e := matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary
  exact (LinearMap.det_conj
    (massiveDiracOp N (ProbabilityTheory.diagReal hH.eigenvalues) m).toLinearMap e).trans
    (det_massiveDiracOp_diagReal N hH.eigenvalues m)

/-- Nonvanishing `det(massiveDiracOp N H m) ≠ 0` whenever `m ≠ 0` and `H` is Hermitian. -/
theorem det_massiveDiracOp_ne_zero (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {m : ℝ} (hm : m ≠ 0) :
    LinearMap.det (massiveDiracOp N H m).toLinearMap ≠ 0 := by
  rw [det_massiveDiracOp N hH m]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr ?_)
  have := sq_pos_of_ne_zero hm
  linarith [sq_nonneg (hH.eigenvalues i - hH.eigenvalues j)]

/-- Standard ordered `Fin (2 * N ^ 2)`-indexed `ℂ`-basis of
`Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))`. -/
def stdSpinorBasisFin (N : ℕ) :
    Module.Basis (Fin (2 * N ^ 2)) ℂ
      (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :=
  (diagSpinorBasis fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis).reindex
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans
      (finProdFinEquiv.trans (finCongr (by ring : N * N * 2 = 2 * N ^ 2))))

/-- Complex Berezin Gaussian evaluation for `massiveDiracOp N H m` on any ordered basis `b` of
`M_N(ℂ) ⊗ ℂ²` (`2 N^2` complex dimensions): both sign conventions yield
`(-1)^(N^2) * ∏_{i, j} (m^2 + (λ_i - λ_j)^2)`, which is nonzero whenever `m ≠ 0`. -/
theorem berezin_massiveDiracOp_eq_prod (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ)
    (b : Module.Basis (Fin (2 * N ^ 2)) ℂ
      (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))) :
    complexBerezinIntegral b (massiveDiracOp N H m).toLinearMap =
      (-1 : ℂ) ^ (N ^ 2) *
        ∏ i : Fin N, ∏ j : Fin N,
          ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) ∧
    complexBerezinIntegralPos b (massiveDiracOp N H m).toLinearMap =
      (-1 : ℂ) ^ (N ^ 2) *
        ∏ i : Fin N, ∏ j : Fin N,
          ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
  rw [complexBerezinIntegral_eq_sign_det, complexBerezinIntegralPos_eq_det,
    det_massiveDiracOp N hH m]
  have h1 : (-1 : ℂ) ^ (2 * N ^ 2) = 1 := Even.neg_one_pow ⟨N ^ 2, by ring⟩
  rw [h1, one_mul]; exact ⟨rfl, rfl⟩

/-- In KO-dimension `0` (`J² = 1`, `J D = D J`, `D† = D`), the ungraded pairing
`(ψ₁, ψ₂) ↦ ⟪J ψ₁, D ψ₂⟫_ℂ` is symmetric (`⟪J ψ₁, D ψ₂⟫_ℂ = ⟪J ψ₂, D ψ₁⟫_ℂ`), not alternating. -/
theorem erratum_ko0_real_pairing_symmetric (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ)
    (ψ₁ ψ₂ : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    ⟪matTensorConj N pauliRealConj ψ₁, massiveDiracOp N H m ψ₂⟫_ℂ =
      ⟪matTensorConj N pauliRealConj ψ₂, massiveDiracOp N H m ψ₁⟫_ℂ := by
  have hJ2 : ∀ X, matTensorConj N pauliRealConj (matTensorConj N pauliRealConj X) = X :=
    fun X ↦ by ext i j; simp
  calc ⟪matTensorConj N pauliRealConj ψ₁, massiveDiracOp N H m ψ₂⟫_ℂ
      = ⟪matTensorConj N pauliRealConj ψ₁,
          matTensorConj N pauliRealConj
            (matTensorConj N pauliRealConj (massiveDiracOp N H m ψ₂))⟫_ℂ := by rw [hJ2]
    _ = ⟪matTensorConj N pauliRealConj (massiveDiracOp N H m ψ₂), ψ₁⟫_ℂ :=
        inner_matTensorConj_pauliRealConj _ _
    _ = ⟪massiveDiracOp N H m (matTensorConj N pauliRealConj ψ₂), ψ₁⟫_ℂ := by
        rw [conj_massiveDiracOp N hH m ψ₂]
    _ = ⟪matTensorConj N pauliRealConj ψ₂, massiveDiracOp N H m ψ₁⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right,
          (isSelfAdjoint_massiveDiracOp N hH m).adjoint_eq]

/-- Antisymmetric exterior-algebra vanishing of `pairBilinElement b S` when `S` is symmetric. -/
theorem pairBilinElement_eq_zero_of_isSymm {R M : Type*} [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M)
    {S : Matrix (Fin n) (Fin n) R} (hS : S.IsSymm) :
    ExteriorAlgebra.pairBilinElement b S = 0 := by
  have hneg : ExteriorAlgebra.pairBilinElement b S = -ExteriorAlgebra.pairBilinElement b S := by
    rw [ExteriorAlgebra.pairBilinElement_def, ← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap : ExteriorAlgebra.ι R (b j) * ExteriorAlgebra.ι R (b i) =
        -(ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (b j) (b i))
    have hij : S j i = S i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i j) hS.eq
    rw [hij, hswap, smul_neg]
  have h2 : (2 : R) • ExteriorAlgebra.pairBilinElement b S = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  simpa using congrArg ((2 : R)⁻¹ • ·) h2

end MassiveDiracSpectra

end Papers.arxiv_2405_05056
end
