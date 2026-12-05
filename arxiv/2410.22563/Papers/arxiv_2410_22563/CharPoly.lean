module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomial, Eigenvalue Bounds, and Hyperplane Geometry

This module establishes the characteristic polynomial identity for the companion matrices of the
`n`-dimensional border-collision normal form (BCNF), the determinant factorization and bounds for
`Δ = det(I - A)`, the sign characterizations of the first coordinates of the fixed points `Y` and
`X`, invariance and membership properties of the stable hyperplane `E` and vertices `P^{(s)}` and
`C`, and the elementary symmetric sum expansions, series identities, and coefficient bounds under
the one-direction-of-expansion hypothesis. All results are proved under standard Lean axioms.

## Main declarations

* `charpoly_bcnfMatrix`, `charpoly_bcnfMatrix_complex`, `bcnfCharPoly_eval_one`,
  `det_one_sub_bcnfMatrix`: characteristic polynomial and determinant formulas for BCNF companion
  matrices.
* `bcnfDelta_eq_prod_eigs`, `prod_one_sub_eigs_real_pos`, `bcnfDelta_bounds_left`,
  `bcnfDelta_neg_of_left`, `bcnfDelta_bounds_right`, `bcnfDelta_pos_of_right`,
  `firstCoord_fixedPointY_neg_iff`, `firstCoord_fixedPointX_pos_iff`: eigenvalue product formula,
  positivity and bounds for `Δ`, and fixed-point sign equivalences.
* `bcnfCharPoly_eval_eq_zero_of_isSingleUnstable`, `sum_leftEigenvectorU_mul_bcnfMatrix`,
  `sum_leftEigenvectorU_bcnfLeft_sub_fixedPointY`, `bcnfLeft_mem_stableHyperplaneE`,
  `vertexP_mem_stableHyperplaneE`, `vertexP_abs_coord`, `vertexP_mem_slabH`,
  `vertexP_mem_leftBoundaryK`, `bcnfRight_vertexC_mem_stableHyperplaneE`: left eigenvector `u`,
  hyperplane `E`, and vertex geometry.
* `scaledEigs`, `elemSymSum`, `norm_elemSymSum_le`, `bcnfCoeff_eq_elemSymSum`,
  `charPolyCoeffs_aL_first`, `charPolyCoeffs_aL_mid`, `charPolyCoeffs_aL_last`,
  `charPolyCoeffs_aR_first`, `charPolyCoeffs_aR_mid`, `charPolyCoeffs_aR_last`,
  `sum_aL_tail`, `sum_aR_tail`, `sum_aR_weighted`, `aL_first_bound`, `aL_mid_bound`,
  `aL_last_bound`, `aR_first_bound`, `aR_mid_bound`, `aR_last_bound`: elementary symmetric sum
  expansions, series identities, and parameter bounds.

## Source correspondence

* `\label{eq:charPolys}`, `\label{eq:Delta}`: `charpoly_bcnfMatrix`,
  `charpoly_bcnfMatrix_complex`, `bcnfCharPoly_eval_one`, `det_one_sub_bcnfMatrix`.
* `\label{eq:Delta2}`, `\label{eq:DeltaBound}`: `bcnfDelta_eq_prod_eigs`,
  `prod_one_sub_eigs_real_pos`, `bcnfDelta_bounds_left`, `bcnfDelta_neg_of_left`,
  `bcnfDelta_bounds_right`, `bcnfDelta_pos_of_right`, `firstCoord_fixedPointY_neg_iff`,
  `firstCoord_fixedPointX_pos_iff`.
* `\label{eq:u}`, `\label{eq:E}`, `\label{eq:C1}`, `\label{eq:absValuePsi}`, `\label{eq:P1}`:
  `sum_leftEigenvectorU_mul_bcnfMatrix`, `sum_leftEigenvectorU_bcnfLeft_sub_fixedPointY`,
  `bcnfLeft_mem_stableHyperplaneE`, `vertexP_mem_stableHyperplaneE`, `vertexP_abs_coord`,
  `vertexP_mem_slabH`, `vertexP_mem_leftBoundaryK`, `bcnfRight_vertexC_mem_stableHyperplaneE`.
* `\label{eq:etaLi}`, `\label{eq:xiZi}`, `\label{pr:charPolyCoeffs}`, `\label{eq:aL}`,
  `\label{eq:aR}`, `\label{eq:aLjsum}`, `\label{eq:aRisum}`, `\label{co:aZiBounds}`,
  `\label{eq:aL15}`–`\label{eq:aRn5}`, `\label{eq:xiZiBound}`: `scaledEigs`, `elemSymSum`,
  `norm_elemSymSum_le`, `bcnfCoeff_eq_elemSymSum`, `charPolyCoeffs_aL_*`, `charPolyCoeffs_aR_*`,
  `sum_aL_tail`, `sum_aR_tail`, `sum_aR_weighted`, `aL_*_bound`, `aR_*_bound`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2410_22563

private lemma eval_finset_sum {ι : Type*} {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_finset_sum {ι : Type*} {R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

/-! ### Companion Matrix Characteristic Polynomial -/

/-- The characteristic polynomial of the `n × n` BCNF companion matrix `bcnfMatrix a` equals
`λ^n + ∑_i a_i λ^{n - 1 - i}` (`\label{eq:charPolys}`). -/
theorem charpoly_bcnfMatrix : ∀ {n : ℕ} (a : Fin n → ℝ),
    (bcnfMatrix a).charpoly = bcnfCharPoly a
  | 0, a => by
    rw [bcnfCharPoly_def]
    simp
  | 1, a => by
    rw [Matrix.charpoly, bcnfCharPoly_def, Matrix.det_fin_one]
    simp [bcnfMatrix_apply]
  | m + 2, a => by
    rw [Matrix.charpoly, Matrix.det_succ_row _ (Fin.last (m + 1))]
    let M : Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial ℝ) :=
      Matrix.charmatrix (bcnfMatrix a)
    have hM_last : ∀ j : Fin (m + 2),
        M (Fin.last (m + 1)) j =
          if j = 0 then C (a (Fin.last (m + 1)))
          else if j = Fin.last (m + 1) then X
          else 0 := by
      intro j
      change Matrix.charmatrix (bcnfMatrix a) (Fin.last (m + 1)) j = _
      by_cases hj0 : j = 0
      · subst hj0
        have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
          intro h
          have : m + 1 = 0 := congrArg Fin.val h
          omega
        simp [hne, bcnfMatrix_apply]
      · by_cases hjl : j = Fin.last (m + 1)
        · subst hjl
          simp [bcnfMatrix_apply]
        · have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ j := Ne.symm hjl
          have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hstep : ¬ m + 1 + 1 = j.val := by
            have := j.isLt
            omega
          simp [hne, hj0, hjl, bcnfMatrix_apply, hj0', hstep]
    have hsum :
        ∑ j : Fin (m + 2),
          (-1 : Polynomial ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) *
            M (Fin.last (m + 1)) j *
            (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det =
          (-1 : Polynomial ℝ) ^ (m + 1) * C (a (Fin.last (m + 1))) *
            (M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det +
          (-1 : Polynomial ℝ) ^ ((m + 1) + (m + 1)) * X *
            (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det := by
      have h0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h
        have : (0 : ℕ) = m + 1 := congrArg Fin.val h
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
      have hl_mem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 :=
        Finset.mem_erase.mpr ⟨h0l.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hl_mem]
      have hrest :
          ∑ j ∈ ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase (Fin.last (m + 1)),
            (-1 : Polynomial ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) *
              M (Fin.last (m + 1)) j *
              (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjl : j ≠ Fin.last (m + 1) := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hM_last j]
        simp [hj0, hjl]
      rw [hrest, add_zero, hM_last 0, hM_last (Fin.last (m + 1))]
      simp [h0l.symm]
    have hsub0 :
        (M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det =
          (-1 : Polynomial ℝ) ^ (m + 1) := by
      let S₀ := M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove
      have htri : S₀.IsLowerTriangular := by
        intro p q hpq
        have hpq' : p.val < q.val := hpq
        have hne : p.castSucc ≠ q.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          omega
        have hpq_ne : p.val ≠ q.val := Nat.ne_of_lt hpq'
        simp only [S₀, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        change Matrix.charmatrix (bcnfMatrix a) p.castSucc q.succ = 0
        simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hne, bcnfMatrix_apply, hpq_ne]
      have hdet := Matrix.det_of_isLowerTriangular S₀ htri
      have hdiag : ∀ p : Fin (m + 1), S₀ p p = -1 := by
        intro p
        have hne : p.castSucc ≠ p.succ := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          omega
        simp only [S₀, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        change Matrix.charmatrix (bcnfMatrix a) p.castSucc p.succ = -1
        simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hne, bcnfMatrix_apply]
      change S₀.det = (-1 : Polynomial ℝ) ^ (m + 1)
      simpa [hdiag] using hdet
    have hsub1 :
        M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
          Matrix.charmatrix (bcnfMatrix (Fin.init a)) := by
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      change Matrix.charmatrix (bcnfMatrix a) p.castSucc q.castSucc =
        Matrix.charmatrix (bcnfMatrix (Fin.init a)) p q
      by_cases hpq : p = q
      · subst hpq
        simp [bcnfMatrix_apply, Fin.init]
      · have hne : p.castSucc ≠ q.castSucc := fun h ↦ hpq (Fin.castSucc_injective _ h)
        simp [hpq, hne, bcnfMatrix_apply, Fin.init]
    have hdet1 :
        (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det =
          bcnfCharPoly (Fin.init a) := by
      rw [hsub1]
      exact charpoly_bcnfMatrix (Fin.init a)
    change ∑ j : Fin (m + 2),
      (-1 : Polynomial ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) *
        M (Fin.last (m + 1)) j *
        (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = bcnfCharPoly a
    rw [hsum, hsub0, hdet1]
    have hsign0 : (-1 : Polynomial ℝ) ^ (m + 1) * (-1 : Polynomial ℝ) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hsign1 : (-1 : Polynomial ℝ) ^ ((m + 1) + (m + 1)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [mul_right_comm, hsign0, one_mul, hsign1, one_mul]
    rw [bcnfCharPoly_def, bcnfCharPoly_def]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hsubm : m + 2 - 1 = m + 1 := by omega
    simp only [Fin.init, Fin.val_castSucc, Fin.val_last, hsubm, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, mul_one, mul_add, Finset.mul_sum]
    have hpow : X * (X : Polynomial ℝ) ^ (m + 1) = X ^ (m + 2) := by ring
    have hterms :
        ∑ p : Fin (m + 1), X * (C (a p.castSucc) * X ^ (m - p.val)) =
          ∑ p : Fin (m + 1), C (a p.castSucc) * X ^ (m + 1 - p.val) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hexp : m + 1 - p.val = (m - p.val) + 1 := by
        have := p.isLt
        omega
      rw [hexp, pow_succ]
      ring
    rw [hpow, hterms]
    ring

/-- The complexified characteristic polynomial of `bcnfMatrix a` equals the complexification of
`bcnfCharPoly a` (`\label{eq:charPolys}`). -/
lemma charpoly_bcnfMatrix_complex {n : ℕ} (a : Fin n → ℝ) :
    ((bcnfMatrix a).map (algebraMap ℝ ℂ)).charpoly =
      (bcnfCharPoly a).map (algebraMap ℝ ℂ) := by
  rw [Matrix.charpoly_map, charpoly_bcnfMatrix]

/-- Evaluating `bcnfCharPoly a` at `1` yields `bcnfDelta a` (`\label{eq:Delta}`). -/
lemma bcnfCharPoly_eval_one {n : ℕ} (a : Fin n → ℝ) :
    (bcnfCharPoly a).eval 1 = bcnfDelta a := by
  rw [bcnfCharPoly_def, bcnfDelta_def]
  simp [eval_finset_sum]

/-- The determinant `det(I - A)` of a BCNF companion matrix `A` equals `bcnfDelta a`
(`\label{eq:Delta}`). -/
lemma det_one_sub_bcnfMatrix {n : ℕ} (a : Fin n → ℝ) :
    (1 - bcnfMatrix a).det = bcnfDelta a := by
  have h := Matrix.eval_charpoly (bcnfMatrix a) 1
  rw [map_one, charpoly_bcnfMatrix, bcnfCharPoly_eval_one] at h
  exact h.symm

/-! ### Determinant Product Formula, Bounds, and Fixed-Point Sign Criteria -/

/-- Eigenvalue product factorization of `Δ = det(I - A)` (`\label{eq:Delta2}`). -/
lemma bcnfDelta_eq_prod_eigs {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) :
    (bcnfDelta a : ℂ) = (1 - (μ : ℂ)) * ∏ j : Fin (n - 1), (1 - lam j) := by
  have hchar := ((isSingleUnstableEigenvalue_def _ _ _ _).mp h).1
  have h1 : (bcnfDelta a : ℂ) = ((bcnfCharPoly a).map (algebraMap ℝ ℂ)).eval 1 := by
    rw [← bcnfCharPoly_eval_one a]
    simpa using (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := bcnfCharPoly a) 1).symm
  rw [h1, ← charpoly_bcnfMatrix_complex a, hchar]
  simp [Polynomial.eval_prod]

/-- Under a single real eigenvalue `μ` and `n - 1` remaining eigenvalues of modulus at most
`r < 1`, the product `∏_j (1 - λ_j)` is a strictly positive real number bounded between
`(1 - r)^{n - 1}` and `(1 + r)^{n - 1}`. -/
lemma prod_one_sub_eigs_real_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : r < 1)
    (h : IsSingleUnstableEigenvalue A μ r lam) :
    ∃ p : ℝ,
      0 < p ∧
      (p : ℂ) = ∏ j : Fin (n - 1), (1 - lam j) ∧
      (1 - r) ^ (n - 1) ≤ p ∧
      p ≤ (1 + r) ^ (n - 1) := by
  rcases (isSingleUnstableEigenvalue_def _ _ _ _).mp h with ⟨hchar, hlam⟩
  have hPmap :
      A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (μ : ℂ)) * ∏ j : Fin (n - 1), (X - C (lam j)) := by
    rw [← Matrix.charpoly_map, hchar]
  have hroot : A.charpoly.eval μ = 0 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (A.charpoly.eval μ) = 0
    rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := A.charpoly) μ, hPmap]
    simp
  have hdvd : X - C μ ∣ A.charpoly := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨Q, hQ⟩
  have hQmap : Q.map (algebraMap ℝ ℂ) = ∏ j : Fin (n - 1), (X - C (lam j)) := by
    have hmul :
        (X - C (μ : ℂ)) * Q.map (algebraMap ℝ ℂ) =
          (X - C (μ : ℂ)) * ∏ j : Fin (n - 1), (X - C (lam j)) := by
      rw [← hPmap, hQ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (μ : ℂ)) hmul
  have hQ_monic : Q.Monic := by
    have hPm : A.charpoly.Monic := Matrix.charpoly_monic A
    rw [hQ] at hPm
    exact (Polynomial.monic_X_sub_C μ).of_mul_monic_left hPm
  have hQ_natDeg : Q.natDegree = n - 1 := by
    have hmap_deg : (Q.map (algebraMap ℝ ℂ)).natDegree = n - 1 := by
      rw [hQmap, Polynomial.natDegree_prod_of_monic _ _
        (fun j _ ↦ Polynomial.monic_X_sub_C (lam j))]
      simp
    rw [hQ_monic.natDegree_map (algebraMap ℝ ℂ)] at hmap_deg
    exact hmap_deg
  have hQ_deg_pos : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
    exact_mod_cast (by omega : 0 < n - 1)
  have hQ_ne : ∀ x : ℝ, 1 ≤ x → Q.eval x ≠ 0 := by
    intro x hx hzx
    have hzc : algebraMap ℝ ℂ (Q.eval x) = 0 := by rw [hzx, map_zero]
    have hev : algebraMap ℝ ℂ (Q.eval x) = ∏ j : Fin (n - 1), ((x : ℂ) - lam j) := by
      rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := Q) x, hQmap]
      simp [Polynomial.eval_prod]
    rw [hev] at hzc
    rcases Finset.prod_eq_zero_iff.mp hzc with ⟨j, _, hj⟩
    have hnorm : ‖(x : ℂ) - lam j‖ = 0 := by simp [hj]
    have hlb : 1 - r ≤ ‖(x : ℂ) - lam j‖ := by
      have hx0 : 0 ≤ x := by linarith
      have h1 : ‖(x : ℂ)‖ - ‖lam j‖ ≤ ‖(x : ℂ) - lam j‖ := norm_sub_norm_le _ _
      have hxnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
      linarith [hlam j]
    linarith
  have htend : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hQ_deg_pos
      (by rw [hQ_monic.leadingCoeff]; norm_num)
  have hev_pos : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Q.eval x :=
    htend.eventually (Filter.eventually_ge_atTop 1)
  rcases Filter.eventually_atTop.mp hev_pos with ⟨M, hM⟩
  let M' : ℝ := max 1 M
  have h1M' : 1 ≤ M' := le_max_left 1 M
  have hQM' : 1 ≤ Q.eval M' := hM M' (le_max_right 1 M)
  have hp_pos : 0 < Q.eval 1 := by
    by_contra hle
    push Not at hle
    have hlt : Q.eval 1 < 0 := lt_of_le_of_ne hle (hQ_ne 1 le_rfl)
    have hmem : (0 : ℝ) ∈ Set.Icc (Q.eval 1) (Q.eval M') := ⟨hlt.le, by linarith⟩
    rcases intermediate_value_Icc h1M' Q.continuous.continuousOn hmem with ⟨c, hc, hQc⟩
    exact hQ_ne c hc.1 hQc
  have hp_cast : ((Q.eval 1 : ℝ) : ℂ) = ∏ j : Fin (n - 1), (1 - lam j) := by
    change algebraMap ℝ ℂ (Q.eval 1) = _
    rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := Q) 1, hQmap]
    simp [Polynomial.eval_prod]
  have hp_norm : Q.eval 1 = ∏ j : Fin (n - 1), ‖1 - lam j‖ := by
    calc
      Q.eval 1 = ‖((Q.eval 1 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
      _ = ‖∏ j : Fin (n - 1), (1 - lam j)‖ := by rw [hp_cast]
      _ = ∏ j : Fin (n - 1), ‖1 - lam j‖ := norm_prod _ _
  have h1r_nonneg : 0 ≤ 1 - r := by linarith
  have hlow : (1 - r) ^ (n - 1) ≤ Q.eval 1 := by
    rw [hp_norm]
    calc
      (1 - r) ^ (n - 1) = ∏ _j : Fin (n - 1), (1 - r) := by simp
      _ ≤ ∏ j : Fin (n - 1), ‖1 - lam j‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ h1r_nonneg) fun j _ ↦ ?_
        have h1 : ‖(1 : ℂ)‖ - ‖lam j‖ ≤ ‖(1 : ℂ) - lam j‖ := norm_sub_norm_le _ _
        simp only [norm_one] at h1
        linarith [hlam j]
  have hhigh : Q.eval 1 ≤ (1 + r) ^ (n - 1) := by
    rw [hp_norm]
    calc
      ∏ j : Fin (n - 1), ‖1 - lam j‖ ≤ ∏ _j : Fin (n - 1), (1 + r) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
        calc
          ‖(1 : ℂ) - lam j‖ ≤ ‖(1 : ℂ)‖ + ‖lam j‖ := norm_sub_le _ _
          _ = 1 + ‖lam j‖ := by simp
          _ ≤ 1 + r := by linarith [hlam j]
      _ = (1 + r) ^ (n - 1) := by simp
  exact ⟨Q.eval 1, hp_pos, hp_cast, hlow, hhigh⟩

/-- Two-sided polynomial bounds on `Δ_L = det(I - A_L)` under the one-direction-of-expansion
condition (`\label{eq:DeltaBound}`). -/
lemma bcnfDelta_bounds_left {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    -(α - 1) * (1 + r) ^ (n - 1) ≤ bcnfDelta aL ∧
      bcnfDelta aL ≤ -(α - 1) * (1 - r) ^ (n - 1) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, _, hr1, hL, _⟩
  rcases prod_one_sub_eigs_real_pos hn hr1 hL with ⟨p, _, hp_eq, hp_low, hp_high⟩
  have hΔc : (bcnfDelta aL : ℂ) = (((1 - α) * p : ℝ) : ℂ) := by
    rw [bcnfDelta_eq_prod_eigs hL, ← hp_eq]
    push_cast
    rfl
  have hΔ : bcnfDelta aL = -(α - 1) * p := by
    have h1 := Complex.ofReal_injective hΔc
    linarith
  rw [hΔ]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  constructor <;> nlinarith

/-- Under the one-direction-of-expansion condition, `Δ_L = det(I - A_L) < 0`
(`\label{eq:Delta2}`). -/
lemma bcnfDelta_neg_of_left {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    bcnfDelta aL < 0 := by
  have hup := (bcnfDelta_bounds_left h).2
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, _, _, hr1, _, _⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1r : 0 < (1 - r) ^ (n - 1) := pow_pos (sub_pos.mpr hr1) (n - 1)
  nlinarith

/-- Two-sided polynomial bounds on `Δ_R = det(I - A_R)` under the one-direction-of-expansion
condition. -/
lemma bcnfDelta_bounds_right {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    (1 + β) * (1 - r) ^ (n - 1) ≤ bcnfDelta aR ∧
      bcnfDelta aR ≤ (1 + β) * (1 + r) ^ (n - 1) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, hβ, _, hr1, _, hR⟩
  rcases prod_one_sub_eigs_real_pos hn hr1 hR with ⟨p, _, hp_eq, hp_low, hp_high⟩
  have hΔc : (bcnfDelta aR : ℂ) = (((1 + β) * p : ℝ) : ℂ) := by
    rw [bcnfDelta_eq_prod_eigs hR, ← hp_eq]
    push_cast
    ring
  have hΔ : bcnfDelta aR = (1 + β) * p := Complex.ofReal_injective hΔc
  rw [hΔ]
  have hβ1 : 0 < 1 + β := by linarith
  constructor <;> nlinarith

/-- Under the one-direction-of-expansion condition, `Δ_R = det(I - A_R) > 0`. -/
lemma bcnfDelta_pos_of_right {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    0 < bcnfDelta aR := by
  have hlow := (bcnfDelta_bounds_right h).1
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, hβ, _, hr1, _, _⟩
  have hβ1 : 0 < 1 + β := by linarith
  have h1r : 0 < (1 - r) ^ (n - 1) := pow_pos (sub_pos.mpr hr1) (n - 1)
  nlinarith

/-- For a BCNF matrix with a single unstable eigenvalue `μ` (`|μ| > 1`) and remaining eigenvalues
bounded in modulus by `r < 1`, the first coordinate of `Y` is negative if and only if `μ > 1`. -/
lemma firstCoord_fixedPointY_neg_iff {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : r < 1) (hμ : 1 < |μ|)
    (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) :
    firstCoord (fixedPointY a) < 0 ↔ 1 < μ := by
  have hn0 : 0 < n := by omega
  rcases prod_one_sub_eigs_real_pos hn hr h with ⟨p, hp_pos, hp_eq, _, _⟩
  have hΔc : (bcnfDelta a : ℂ) = (((1 - μ) * p : ℝ) : ℂ) := by
    rw [bcnfDelta_eq_prod_eigs h, ← hp_eq]
    push_cast
    rfl
  have hΔ : bcnfDelta a = (1 - μ) * p := Complex.ofReal_injective hΔc
  rw [firstCoord_eq_apply (fixedPointY a) hn0, fixedPointY_apply]
  simp only [↓reduceIte, hΔ, one_div, inv_lt_zero]
  rcases lt_abs.mp hμ with hgt | hlt
  · constructor
    · intro _; exact hgt
    · intro _; nlinarith
  · constructor
    · intro hneg; linarith [mul_pos (by linarith : 0 < 1 - μ) hp_pos]
    · intro hgt; linarith

/-- For a BCNF matrix with a single unstable eigenvalue `μ` (`|μ| > 1`) and remaining eigenvalues
bounded in modulus by `r < 1`, the first coordinate of `X` is positive if and only if `μ < -1`. -/
lemma firstCoord_fixedPointX_pos_iff {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : r < 1) (hμ : 1 < |μ|)
    (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) :
    0 < firstCoord (fixedPointX a) ↔ μ < -1 := by
  have hn0 : 0 < n := by omega
  rcases prod_one_sub_eigs_real_pos hn hr h with ⟨p, hp_pos, hp_eq, _, _⟩
  have hΔc : (bcnfDelta a : ℂ) = (((1 - μ) * p : ℝ) : ℂ) := by
    rw [bcnfDelta_eq_prod_eigs h, ← hp_eq]
    push_cast
    rfl
  have hΔ : bcnfDelta a = (1 - μ) * p := Complex.ofReal_injective hΔc
  rw [firstCoord_eq_apply (fixedPointX a) hn0, fixedPointX_apply]
  simp only [↓reduceIte, hΔ, one_div, inv_pos]
  rcases lt_abs.mp hμ with hgt | hlt
  · constructor
    · intro hpos; linarith [mul_neg_of_neg_of_pos (by linarith : 1 - μ < 0) hp_pos]
    · intro hlt'; linarith
  · constructor
    · intro _; linarith
    · intro _; nlinarith

/-! ### Left Eigenvector `u`, Stable Hyperplane `E`, and Vertices `P^{(s)}, C` -/

/-- If `bcnfMatrix a` satisfies `IsSingleUnstableEigenvalue` with eigenvalue `μ`, then `μ` is a
root of `bcnfCharPoly a`. -/
lemma bcnfCharPoly_eval_eq_zero_of_isSingleUnstable {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) :
    (bcnfCharPoly a).eval μ = 0 := by
  apply Complex.ofReal_injective
  change algebraMap ℝ ℂ ((bcnfCharPoly a).eval μ) = 0
  rw [← Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := bcnfCharPoly a) μ,
    ← charpoly_bcnfMatrix_complex a, ((isSingleUnstableEigenvalue_def ..).mp h).1]
  simp

/-- The vector `u = (α^{n-1}, α^{n-2}, …, 1)ᵀ` is a left eigenvector of `bcnfMatrix aL` for
eigenvalue `α` whenever `α` is a root of `bcnfCharPoly aL` (`\label{eq:u}`). -/
lemma sum_leftEigenvectorU_mul_bcnfMatrix {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    (hn : 0 < n) (hα : (bcnfCharPoly aL).eval α = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, leftEigenvectorU n α i * matVec (bcnfMatrix aL) x i =
      α * ∑ i : Fin n, leftEigenvectorU n α i * x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpoly : α ^ (m + 1) + ∑ i : Fin (m + 1), aL i * α ^ (m - i.val) = 0 := by
    rw [bcnfCharPoly_def] at hα
    simpa [eval_finset_sum] using hα
  have hsum_a : ∑ i : Fin (m + 1), α ^ (m - i.val) * (-aL i * x 0) = α ^ (m + 1) * x 0 := by
    have h1 :
        ∑ i : Fin (m + 1), α ^ (m - i.val) * (-aL i * x 0) =
          -(∑ i : Fin (m + 1), aL i * α ^ (m - i.val)) * x 0 := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    have : -(∑ i : Fin (m + 1), aL i * α ^ (m - i.val)) = α ^ (m + 1) := by linarith
    rw [this]
  have hshift :
      ∑ i : Fin (m + 1),
          α ^ (m - i.val) * (if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else 0) =
        α * ∑ i : Fin m, α ^ (m - i.succ.val) * x i.succ := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    have hlast : ¬ ((Fin.last m : Fin (m + 1)).val + 1 < m + 1) := by simp
    simp only [hlast, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.val + 1 < m + 1 := by
      have := i.isLt
      simp only [Fin.val_castSucc]
      omega
    simp only [hi, ↓reduceDIte]
    have hidx : (⟨i.castSucc.val + 1, hi⟩ : Fin (m + 1)) = i.succ := Fin.ext rfl
    rw [hidx]
    have hexp : m - i.castSucc.val = (m - i.succ.val) + 1 := by
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hexp, pow_succ]
    ring
  calc
    ∑ i : Fin (m + 1), leftEigenvectorU (m + 1) α i * matVec (bcnfMatrix aL) x i
      = ∑ i : Fin (m + 1),
          α ^ (m - i.val) *
            (-aL i * x 0 + if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [leftEigenvectorU_apply, matVec_bcnfMatrix_apply aL x hn i]
        simp
    _ = (∑ i : Fin (m + 1), α ^ (m - i.val) * (-aL i * x 0)) +
          ∑ i : Fin (m + 1),
            α ^ (m - i.val) * (if h : i.val + 1 < m + 1 then x ⟨i.val + 1, h⟩ else 0) := by
        simp_rw [mul_add]
        exact Finset.sum_add_distrib
    _ = α ^ (m + 1) * x 0 + α * ∑ i : Fin m, α ^ (m - i.succ.val) * x i.succ := by
        rw [hsum_a, hshift]
    _ = α * (α ^ m * x 0 + ∑ i : Fin m, α ^ (m - i.succ.val) * x i.succ) := by
        ring
    _ = α * ∑ i : Fin (m + 1), leftEigenvectorU (m + 1) α i * x i := by
        rw [Fin.sum_univ_succ]
        simp [leftEigenvectorU_apply]

/-- Action of the left affine map `f_L` on the linear functional `uᵀ (x - Y)` (`\label{eq:u}`,
`\label{eq:E}`). -/
lemma sum_leftEigenvectorU_bcnfLeft_sub_fixedPointY {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    (hn : 0 < n) (hΔ : bcnfDelta aL ≠ 0) (hα : (bcnfCharPoly aL).eval α = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, leftEigenvectorU n α i * (bcnfLeft aL x i - fixedPointY aL i) =
      α * ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) := by
  have hfix := bcnfLeft_fixedPointY hn hΔ
  have hdiff : ∀ i : Fin n,
      bcnfLeft aL x i - fixedPointY aL i =
        matVec (bcnfMatrix aL) (x - fixedPointY aL) i := by
    intro i
    have hfi : fixedPointY aL i = bcnfLeft aL (fixedPointY aL) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hfix.symm
    rw [hfi, bcnfLeft_apply, bcnfLeft_apply, matVec_sub]
    simp only [PiLp.sub_apply]
    ring
  calc
    ∑ i : Fin n, leftEigenvectorU n α i * (bcnfLeft aL x i - fixedPointY aL i)
      = ∑ i : Fin n,
          leftEigenvectorU n α i * matVec (bcnfMatrix aL) (x - fixedPointY aL) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiff i]
    _ = α * ∑ i : Fin n, leftEigenvectorU n α i * (x - fixedPointY aL) i :=
        sum_leftEigenvectorU_mul_bcnfMatrix hn hα (x - fixedPointY aL)
    _ = α * ∑ i : Fin n, leftEigenvectorU n α i * (x i - fixedPointY aL i) := rfl

/-- The stable hyperplane `E` is forward invariant under the left affine map `f_L`
(`\label{eq:E}`). -/
lemma bcnfLeft_mem_stableHyperplaneE {n : ℕ} {aL : Fin n → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hn : 0 < n) (hΔ : bcnfDelta aL ≠ 0)
    (hα : (bcnfCharPoly aL).eval α = 0) (hx : x ∈ stableHyperplaneE aL α) :
    bcnfLeft aL x ∈ stableHyperplaneE aL α := by
  rw [mem_stableHyperplaneE_iff] at hx ⊢
  rw [sum_leftEigenvectorU_bcnfLeft_sub_fixedPointY hn hΔ hα x, hx, mul_zero]

private lemma sum_fin_eq_zero_add_filter_one_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, hn⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val), f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
    ne_eq, Fin.ext_iff]
  omega

private lemma pow_sub_eq_mul_inv {α : ℝ} (hα : α ≠ 0) {m k : ℕ} (hk : k ≤ m) :
    α ^ (m - k) = α ^ m * (α ^ k)⁻¹ := by
  have h1 : α ^ (m - k) * α ^ k = α ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hk_ne : α ^ k ≠ 0 := pow_ne_zero k hα
  rw [← h1, mul_inv_cancel_right₀ hk_ne]

/-- Every vertex `P^{(s)}` lies on the stable hyperplane `E` (`\label{eq:E}`, `\label{eq:P1}`). -/
lemma vertexP_mem_stableHyperplaneE {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ}
    (s : Fin n → Bool) (hn : 0 < n) (hα : α ≠ 0) :
    vertexP aL α r s ∈ stableHyperplaneE aL α := by
  rw [mem_stableHyperplaneE_iff, sum_fin_eq_zero_add_filter_one_le hn]
  have h0 :
      leftEigenvectorU n α ⟨0, hn⟩ * (vertexP aL α r s ⟨0, hn⟩ - fixedPointY aL ⟨0, hn⟩) =
        -∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
          leftEigenvectorU n α k * (vertexP aL α r s k - fixedPointY aL k) := by
    simp only [leftEigenvectorU_apply, vertexP_apply, fixedPointY_apply, Nat.sub_zero, ↓reduceIte,
      sub_sub_cancel_left, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hk0 : k.val ≠ 0 := by omega
    have hkle : k.val ≤ n - 1 := by
      have := k.isLt
      omega
    simp only [hk0, ↓reduceIte]
    rw [← mul_assoc, ← pow_sub_eq_mul_inv hα hkle, ← Finset.mul_sum, Finset.sum_neg_distrib]
    ring
  rw [h0, neg_add_cancel]

/-- The non-first coordinates of `P^{(s)}` satisfy `|P^{(s)}_i| = M_i r^{i - 1}`
(`\label{eq:absValuePsi}`). -/
lemma vertexP_abs_coord {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ} (s : Fin n → Bool)
    (hα : 1 < α) (hr : 0 ≤ r) {i : Fin n} (hi : 1 ≤ i.val) :
    |vertexP aL α r s i| = boundM n α i.val * r ^ i.val := by
  have hi0 : i.val ≠ 0 := by omega
  rw [vertexP_apply]
  simp only [hi0, ↓reduceIte]
  have hM : 0 ≤ boundM n α i.val := by
    rw [boundM_def]
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hα0 : 0 < α := by linarith
    positivity
  have hrpow : 0 ≤ r ^ i.val := pow_nonneg hr i.val
  have hsgn : |(if s i then (1 : ℝ) else -1)| = 1 := by
    cases s i <;> norm_num
  rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hM, abs_of_nonneg hrpow]

/-- Every vertex `P^{(s)}` belongs to the coordinate slab `H` (`\label{eq:H}`). -/
lemma vertexP_mem_slabH {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ} (s : Fin n → Bool)
    (hα : 1 < α) (hr : 0 ≤ r) :
    vertexP aL α r s ∈ slabH n α r := by
  rw [mem_slabH_iff]
  intro i hi
  rw [vertexP_abs_coord s hα hr hi]

/-- Every vertex `P^{(s)}` belongs to the left boundary facet `K = E ∩ H` (`\label{eq:K}`). -/
lemma vertexP_mem_leftBoundaryK {n : ℕ} {aL : Fin n → ℝ} {α r : ℝ} (s : Fin n → Bool)
    (hn : 0 < n) (hα : 1 < α) (hr : 0 ≤ r) :
    vertexP aL α r s ∈ leftBoundaryK aL α r := by
  rw [mem_leftBoundaryK_iff]
  exact ⟨vertexP_mem_stableHyperplaneE s hn (by linarith), vertexP_mem_slabH s hα hr⟩

/-- The image `f_R(C)` of the apex vertex `C` lies on the stable hyperplane `E`
(`\label{eq:C1}`). -/
lemma bcnfRight_vertexC_mem_stableHyperplaneE {n : ℕ} {aL aR : Fin n → ℝ} {α : ℝ}
    (hn : 0 < n) (hα : α ≠ 0) (hden : ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i ≠ 0) :
    bcnfRight aR (vertexC aL aR α) ∈ stableHyperplaneE aL α := by
  rw [mem_stableHyperplaneE_iff]
  have hmat : ∀ i : Fin n,
      matVec (bcnfMatrix aR) (vertexC aL aR α) i = -aR i * vertexC1 aL aR α := by
    intro i
    rw [matVec_bcnfMatrix_apply aR (vertexC aL aR α) hn i]
    have h0 : vertexC aL aR α ⟨0, hn⟩ = vertexC1 aL aR α := by simp
    have htail :
        (if h : i.val + 1 < n then vertexC aL aR α ⟨i.val + 1, h⟩ else 0) = 0 := by
      split_ifs with h
      · simp
      · rfl
    rw [h0, htail, add_zero]
  have hsplit :
      ∑ i : Fin n,
          leftEigenvectorU n α i * (bcnfRight aR (vertexC aL aR α) i - fixedPointY aL i) =
        ∑ i : Fin n,
          α ^ (n - 1 - i.val) * (-aR i * vertexC1 aL aR α) +
        ∑ i : Fin n,
          α ^ (n - 1 - i.val) * (bcnfVec n i - fixedPointY aL i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [leftEigenvectorU_apply, bcnfRight_apply, hmat i]
    ring
  rw [hsplit]
  have hterm1 :
      ∑ i : Fin n, α ^ (n - 1 - i.val) * (-aR i * vertexC1 aL aR α) =
        -(α ^ (n - 1)) * ((∑ i : Fin n, (α ^ i.val)⁻¹ * aR i) * vertexC1 aL aR α) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : i.val ≤ n - 1 := by
      have := i.isLt
      omega
    rw [pow_sub_eq_mul_inv hα hle]
    ring
  have hterm2 :
      ∑ i : Fin n, α ^ (n - 1 - i.val) * (bcnfVec n i - fixedPointY aL i) =
        α ^ (n - 1) *
          (1 - 1 / bcnfDelta aL +
            (1 / bcnfDelta aL) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
                (α ^ i.val)⁻¹ *
                  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j)) := by
    rw [sum_fin_eq_zero_add_filter_one_le hn]
    have hhead :
        α ^ (n - 1 - (⟨0, hn⟩ : Fin n).val) *
            (bcnfVec n ⟨0, hn⟩ - fixedPointY aL ⟨0, hn⟩) =
          α ^ (n - 1) * (1 - 1 / bcnfDelta aL) := by
      simp
    have hrest :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            α ^ (n - 1 - i.val) * (bcnfVec n i - fixedPointY aL i) =
          α ^ (n - 1) *
            ((1 / bcnfDelta aL) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
                (α ^ i.val)⁻¹ *
                  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j)) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      have hi0 : i.val ≠ 0 := by omega
      have hle : i.val ≤ n - 1 := by
        have := i.isLt
        omega
      simp only [bcnfVec_apply, fixedPointY_apply, hi0, ↓reduceIte]
      rw [pow_sub_eq_mul_inv hα hle]
      ring
    rw [hhead, hrest, ← mul_add]
  rw [hterm1, hterm2, vertexC1_def, mul_div_cancel₀ _ hden]
  ring

/-! ### Elementary Symmetric Sums, Series Identities, and Coefficient Bounds -/

/-- Rescaled stable eigenvalues `η_j = λ_j / r` (`\label{eq:etaLi}`). -/
noncomputable def scaledEigs {m : ℕ} (r : ℝ) (lam : Fin m → ℂ) : Fin m → ℂ :=
  fun j ↦ lam j / (r : ℂ)

lemma scaledEigs_def {m : ℕ} (r : ℝ) (lam : Fin m → ℂ) :
    scaledEigs r lam = fun j ↦ lam j / (r : ℂ) := by
  rfl

@[simp]
lemma scaledEigs_apply {m : ℕ} (r : ℝ) (lam : Fin m → ℂ) (j : Fin m) :
    scaledEigs r lam j = lam j / (r : ℂ) := by
  rfl

/-- Every rescaled stable eigenvalue satisfies `‖η_j‖ ≤ 1` when `0 < r` and `‖λ_j‖ ≤ r`
(`\label{eq:etaLi}`). -/
lemma norm_scaledEigs_le_one {m : ℕ} {r : ℝ} {lam : Fin m → ℂ}
    (hr : 0 < r) (hlam : ∀ j : Fin m, ‖lam j‖ ≤ r) (j : Fin m) :
    ‖scaledEigs r lam j‖ ≤ 1 := by
  rw [scaledEigs_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (div_le_one hr).mpr (hlam j)

/-- The `k`-th elementary symmetric sum `ξ_k` of `η : Fin m → ℂ` (`\label{eq:xiZi}`). -/
noncomputable def elemSymSum {m : ℕ} (η : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ∏ j ∈ s, η j

lemma elemSymSum_def {m : ℕ} (η : Fin m → ℂ) (k : ℕ) :
    elemSymSum η k =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ∏ j ∈ s, η j := by
  rfl

@[simp]
lemma elemSymSum_zero {m : ℕ} (η : Fin m → ℂ) :
    elemSymSum η 0 = 1 := by
  rw [elemSymSum_def, Finset.powersetCard_zero]
  simp

lemma elemSymSum_of_gt {m : ℕ} (η : Fin m → ℂ) {k : ℕ} (hk : m < k) :
    elemSymSum η k = 0 := by
  rw [elemSymSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk)]
  simp

/-- Triangle-inequality bound `‖ξ_k‖ ≤ C(m, k)` for elementary symmetric sums of vectors bounded
in modulus by `1` (`\label{eq:xiZiBound}`). -/
lemma norm_elemSymSum_le {m : ℕ} {η : Fin m → ℂ} (hη : ∀ j : Fin m, ‖η j‖ ≤ 1) (k : ℕ) :
    ‖elemSymSum η k‖ ≤ (m.choose k : ℝ) := by
  rw [elemSymSum_def]
  calc
    ‖∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ∏ j ∈ s, η j‖
      ≤ ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ‖∏ j ∈ s, η j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hη j)
    _ = (m.choose k : ℝ) := by
        simp [Finset.card_powersetCard]

private lemma prod_X_sub_C_eq_sum_powersetCard {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) :
    ∏ j ∈ s, (X - C (f j)) =
      ∑ k ∈ Finset.range (s.card + 1),
        C ((-1 : ℂ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j) * X ^ (s.card - k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
    have hmul :
        (X - C (f a)) *
            ∑ k ∈ Finset.range (s.card + 1),
              C ((-1 : ℂ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j) * X ^ (s.card - k) =
          (∑ k ∈ Finset.range (s.card + 1),
              C ((-1 : ℂ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j) *
                X ^ (s.card + 1 - k)) +
          ∑ k ∈ Finset.range (s.card + 1),
            C ((-1 : ℂ) ^ (k + 1) * (f a * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j)) *
              X ^ (s.card - k) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : s.card + 1 - k = (s.card - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [pow_succ, map_mul, map_neg, map_one]
        ring
    rw [hmul]
    have hsum1 :
        ∑ k ∈ Finset.range (s.card + 1),
            C ((-1 : ℂ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j) * X ^ (s.card + 1 - k) =
          ∑ k ∈ Finset.range (s.card + 2),
            C ((-1 : ℂ) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j) * X ^ (s.card + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hempty : s.powersetCard (s.card + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)
      rw [hempty]
      simp
    rw [hsum1, Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    have hzero :
        C ((-1 : ℂ) ^ 0 * ∑ t ∈ s.powersetCard 0, ∏ j ∈ t, f j) * X ^ (s.card + 1 - 0) =
          C ((-1 : ℂ) ^ 0 * ∑ t ∈ (insert a s).powersetCard 0, ∏ j ∈ t, f j) *
            X ^ (s.card + 1 - 0) := by
      simp
    rw [add_right_comm, ← Finset.sum_add_distrib, hzero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcard :
        ∑ t ∈ (insert a s).powersetCard (k + 1), ∏ j ∈ t, f j =
          (∑ t ∈ s.powersetCard (k + 1), ∏ j ∈ t, f j) +
            f a * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, f j := by
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hat : a ∉ t := fun h ↦ ha ((Finset.mem_powersetCard.mp ht).1 h)
          rw [Finset.prod_insert hat]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h)
          have ha₂ : a ∉ t₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h)
          have := congrArg (fun u ↦ u.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
    simp only [Nat.succ_sub_succ_eq_sub, hcard, mul_add, map_add, add_mul]

/-- Unified formula expressing each BCNF coefficient `a_i` in terms of the unstable eigenvalue `μ`
and the elementary symmetric sums of the rescaled stable eigenvalues
(`\label{pr:charPolyCoeffs}`). -/
lemma bcnfCoeff_eq_elemSymSum {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : 0 < r)
    (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) (i : Fin n) :
    (a i : ℂ) =
      (-1 : ℂ) ^ (i.val + 1) *
        ((μ : ℂ) * elemSymSum (scaledEigs r lam) i.val +
          elemSymSum (scaledEigs r lam) (i.val + 1) * (r : ℂ)) *
        (r : ℂ) ^ i.val := by
  let η : Fin (n - 1) → ℂ := scaledEigs r lam
  let c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * elemSymSum η k * (r : ℂ) ^ k
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hQ :
      ∏ j : Fin (n - 1), (X - C (lam j)) =
        ∑ k ∈ Finset.range n, C (c k) * X ^ (n - 1 - k) := by
    have hraw := prod_X_sub_C_eq_sum_powersetCard (Finset.univ : Finset (Fin (n - 1))) lam
    have hcard : (Finset.univ : Finset (Fin (n - 1))).card = n - 1 := by simp
    have hrange : (Finset.univ : Finset (Fin (n - 1))).card + 1 = n := by omega
    rw [hraw, hrange, hcard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hprod_scale :
        ∑ t ∈ (Finset.univ : Finset (Fin (n - 1))).powersetCard k, ∏ j ∈ t, lam j =
          elemSymSum η k * (r : ℂ) ^ k := by
      rw [elemSymSum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
      calc
        ∏ j ∈ t, lam j = ∏ j ∈ t, (η j * (r : ℂ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [η, scaledEigs_apply, div_mul_cancel₀ _ hr_ne]
        _ = (∏ j ∈ t, η j) * ∏ _j ∈ t, (r : ℂ) := Finset.prod_mul_distrib
        _ = (∏ j ∈ t, η j) * (r : ℂ) ^ k := by simp [htcard]
    rw [hprod_scale]
    simp only [c, mul_assoc]
  have hQ_coeff : ∀ d : ℕ, d ≤ n - 1 →
      (∏ j : Fin (n - 1), (X - C (lam j))).coeff d = c (n - 1 - d) := by
    intro d hd
    rw [hQ, coeff_finset_sum]
    have hmem : n - 1 - d ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n - 1 - d)]
    · have hexp : n - 1 - (n - 1 - d) = d := by omega
      rw [hexp, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro k hk hne
      have hklt : k < n := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : d ≠ n - 1 - k := by omega
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  have hchar :
      (bcnfCharPoly a).map (algebraMap ℝ ℂ) =
        (X - C (μ : ℂ)) * ∏ j : Fin (n - 1), (X - C (lam j)) := by
    rw [← charpoly_bcnfMatrix_complex a]
    exact ((isSingleUnstableEigenvalue_def ..).mp h).1
  have hcoeff_eq := congrArg (fun P : Polynomial ℂ ↦ P.coeff (n - 1 - i.val)) hchar
  have hlhs : ((bcnfCharPoly a).map (algebraMap ℝ ℂ)).coeff (n - 1 - i.val) = (a i : ℂ) := by
    rw [bcnfCharPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hlt : n - 1 - i.val ≠ n := by omega
    simp only [hlt, ↓reduceIte, zero_add, coeff_finset_sum]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul_X_pow]
      simp
    · intro j _ hji
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul_X_pow]
      have hne_val : j.val ≠ i.val := fun hv ↦ hji (Fin.ext hv)
      have hjlt := j.isLt
      have hilt := i.isLt
      have hne_exp : n - 1 - i.val ≠ n - 1 - j.val := by omega
      simp [hne_exp]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not
  have hrhs :
      ((X - C (μ : ℂ)) * ∏ j : Fin (n - 1), (X - C (lam j))).coeff (n - 1 - i.val) =
        c (i.val + 1) - (μ : ℂ) * c i.val := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hi_le : n - 1 - i.val ≤ n - 1 := Nat.sub_le _ _
    have hterm2 :
        (∏ j : Fin (n - 1), (X - C (lam j))).coeff (n - 1 - i.val) = c i.val := by
      rw [hQ_coeff (n - 1 - i.val) hi_le]
      have : n - 1 - (n - 1 - i.val) = i.val := by
        have := i.isLt
        omega
      rw [this]
    have hterm1 :
        (X * ∏ j : Fin (n - 1), (X - C (lam j))).coeff (n - 1 - i.val) = c (i.val + 1) := by
      by_cases hlast : i.val = n - 1
      · have h0 : n - 1 - i.val = 0 := by omega
        rw [h0, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
        have hgt : n - 1 < i.val + 1 := by omega
        simp [c, elemSymSum_of_gt η hgt]
      · have hd : n - 1 - i.val = (n - 2 - i.val) + 1 := by
          have := i.isLt
          omega
        rw [hd, Polynomial.coeff_X_mul, hQ_coeff (n - 2 - i.val) (by omega)]
        have : n - 1 - (n - 2 - i.val) = i.val + 1 := by
          have := i.isLt
          omega
        rw [this]
    rw [hterm1, hterm2]
  rw [hlhs, hrhs] at hcoeff_eq
  rw [hcoeff_eq]
  simp only [c, pow_succ]
  ring

/-- Expression for the first left BCNF coefficient `a^L_1` (`\label{eq:aL}`). -/
lemma charPolyCoeffs_aL_first {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = 0) :
    (aL i : ℂ) = -(α : ℂ) - elemSymSum (scaledEigs r lamL) 1 * (r : ℂ) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, hL, _⟩
  have heq := bcnfCoeff_eq_elemSymSum hn hr0 hL i
  rw [hi] at heq
  simp only [Nat.zero_add, pow_one, elemSymSum_zero, mul_one, pow_zero] at heq
  rw [heq]
  ring

/-- Expression for an interior left BCNF coefficient `a^L_i` (`\label{eq:aL}`). -/
lemma charPolyCoeffs_aL_mid {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    (aL i : ℂ) =
      (-1 : ℂ) ^ (i.val + 1) *
        ((α : ℂ) * elemSymSum (scaledEigs r lamL) i.val +
          elemSymSum (scaledEigs r lamL) (i.val + 1) * (r : ℂ)) *
        (r : ℂ) ^ i.val := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, hL, _⟩
  exact bcnfCoeff_eq_elemSymSum hn hr0 hL i

/-- Expression for the last left BCNF coefficient `a^L_n` (`\label{eq:aL}`). -/
lemma charPolyCoeffs_aL_last {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = n - 1) :
    (aL i : ℂ) =
      (-1 : ℂ) ^ n * (α : ℂ) * elemSymSum (scaledEigs r lamL) (n - 1) * (r : ℂ) ^ (n - 1) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, hL, _⟩
  have heq := bcnfCoeff_eq_elemSymSum hn hr0 hL i
  have h1 : i.val + 1 = n := by omega
  have hzero : elemSymSum (scaledEigs r lamL) n = 0 := elemSymSum_of_gt _ (by omega)
  rw [h1, hi, hzero] at heq
  simpa [mul_assoc] using heq

/-- Expression for the first right BCNF coefficient `a^R_1` (`\label{eq:aR}`). -/
lemma charPolyCoeffs_aR_first {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = 0) :
    (aR i : ℂ) = (β : ℂ) - elemSymSum (scaledEigs r lamR) 1 * (r : ℂ) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, _, hR⟩
  have heq := bcnfCoeff_eq_elemSymSum hn hr0 hR i
  rw [hi] at heq
  simp only [Nat.zero_add, pow_one, elemSymSum_zero, mul_one, pow_zero, Complex.ofReal_neg] at heq
  rw [heq]
  ring

/-- Expression for an interior right BCNF coefficient `a^R_i` (`\label{eq:aR}`). -/
lemma charPolyCoeffs_aR_mid {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    (aR i : ℂ) =
      (-1 : ℂ) ^ (i.val + 1) *
        (-(β : ℂ) * elemSymSum (scaledEigs r lamR) i.val +
          elemSymSum (scaledEigs r lamR) (i.val + 1) * (r : ℂ)) *
        (r : ℂ) ^ i.val := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, _, hR⟩
  simpa [Complex.ofReal_neg] using bcnfCoeff_eq_elemSymSum hn hr0 hR i

/-- Expression for the last right BCNF coefficient `a^R_n` (`\label{eq:aR}`). -/
lemma charPolyCoeffs_aR_last {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = n - 1) :
    (aR i : ℂ) =
      (-1 : ℂ) ^ (n - 1) * (β : ℂ) * elemSymSum (scaledEigs r lamR) (n - 1) *
        (r : ℂ) ^ (n - 1) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, _, hR⟩
  have heq := bcnfCoeff_eq_elemSymSum hn hr0 hR i
  have h1 : i.val + 1 = n := by omega
  have hzero : elemSymSum (scaledEigs r lamR) n = 0 := elemSymSum_of_gt _ (by omega)
  rw [h1, hi, hzero] at heq
  have hsign : (-1 : ℂ) ^ n * (-(β : ℂ)) = (-1 : ℂ) ^ (n - 1) * (β : ℂ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ]
    ring
  simp only [Complex.ofReal_neg, zero_mul, add_zero] at heq
  rw [heq]
  calc
    (-1 : ℂ) ^ n * (-(β : ℂ) * elemSymSum (scaledEigs r lamR) (n - 1)) * (r : ℂ) ^ (n - 1)
      = ((-1 : ℂ) ^ n * (-(β : ℂ))) * elemSymSum (scaledEigs r lamR) (n - 1) *
          (r : ℂ) ^ (n - 1) := by ring
    _ = (-1 : ℂ) ^ (n - 1) * (β : ℂ) * elemSymSum (scaledEigs r lamR) (n - 1) *
          (r : ℂ) ^ (n - 1) := by rw [hsign]

private lemma sum_bcnfCoeff_tail {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : 0 < r)
    (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) (i : Fin n) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), a j : ℝ) : ℂ) =
      -(μ : ℂ) * ((-1 : ℂ) ^ i.val * elemSymSum (scaledEigs r lam) i.val * (r : ℂ) ^ i.val) +
        (1 - (μ : ℂ)) *
          ∑ k ∈ Finset.Ico (i.val + 1) n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lam) k * (r : ℂ) ^ k := by
  let t : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lam) k * (r : ℂ) ^ k
  have ha_t : ∀ j : Fin n, (a j : ℂ) = t (j.val + 1) - (μ : ℂ) * t j.val := by
    intro j
    rw [bcnfCoeff_eq_elemSymSum hn hr h j]
    simp only [t, pow_succ]
    ring
  have htn : t n = 0 := by
    simp [t, elemSymSum_of_gt _ (by omega : n - 1 < n)]
  have hsum_cast :
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), a j : ℝ) : ℂ) =
        ∑ m ∈ Finset.Ico i.val n, (t (m + 1) - (μ : ℂ) * t m) := by
    push_cast
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hij : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ⟨hij, j.isLt⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨him, hmn⟩
      exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩
    · intro j _
      exact ha_t j
  have hshift :
      ∑ m ∈ Finset.Ico i.val n, t (m + 1) = ∑ k ∈ Finset.Ico (i.val + 1) n, t k := by
    have h1 :
        ∑ m ∈ Finset.Ico i.val n, t (m + 1) = ∑ k ∈ Finset.Ico (i.val + 1) (n + 1), t k := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ _ m₂ _ h
        omega
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _
        rfl
    rw [h1, Finset.sum_Ico_succ_top (by have := i.isLt; omega), htn, add_zero]
  have hsplit :
      ∑ m ∈ Finset.Ico i.val n, t m = t i.val + ∑ k ∈ Finset.Ico (i.val + 1) n, t k :=
    Finset.sum_eq_sum_Ico_succ_bot i.isLt t
  rw [hsum_cast, Finset.sum_sub_distrib, ← Finset.mul_sum, hshift, hsplit]
  ring

/-- Tail series identity for the left BCNF coefficients (`\label{eq:aLjsum}`). -/
lemma sum_aL_tail {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j : ℝ) : ℂ) =
      (-1 : ℂ) ^ (i.val + 1) * (α : ℂ) * elemSymSum (scaledEigs r lamL) i.val * (r : ℂ) ^ i.val -
        ((α : ℂ) - 1) *
          ∑ k ∈ Finset.Ico (i.val + 1) n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamL) k * (r : ℂ) ^ k := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, hL, _⟩
  rw [sum_bcnfCoeff_tail hn hr0 hL i, pow_succ]
  ring

/-- Tail series identity for the right BCNF coefficients (analogous to `\label{eq:aLjsum}`). -/
lemma sum_aR_tail {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aR j : ℝ) : ℂ) =
      (-1 : ℂ) ^ i.val * (β : ℂ) * elemSymSum (scaledEigs r lamR) i.val * (r : ℂ) ^ i.val +
        (1 + (β : ℂ)) *
          ∑ k ∈ Finset.Ico (i.val + 1) n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * (r : ℂ) ^ k := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, _, hr0, _, _, hR⟩
  rw [sum_bcnfCoeff_tail hn hr0 hR i]
  simp only [Complex.ofReal_neg]
  ring

/-- Weighted series identity for the right BCNF coefficients appearing in the denominator of `C₁`
(`\label{eq:aRisum}`). -/
lemma sum_aR_weighted {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    ((∑ i : Fin n, (α ^ i.val)⁻¹ * aR i : ℝ) : ℂ) =
      (β : ℂ) +
        ((α : ℂ) + (β : ℂ)) *
          ∑ k ∈ Finset.Ico 1 n,
            (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, _, hR⟩
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let t : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * (r : ℂ) ^ k
  have ha_t : ∀ i : Fin n, (aR i : ℂ) = t (i.val + 1) + (β : ℂ) * t i.val := by
    intro i
    rw [bcnfCoeff_eq_elemSymSum hn hr0 hR i]
    simp only [t, Complex.ofReal_neg, pow_succ]
    ring
  have ht0 : t 0 = 1 := by simp [t]
  have htn : t n = 0 := by simp [t, elemSymSum_of_gt _ (by omega : n - 1 < n)]
  have hsum_cast :
      ((∑ i : Fin n, (α ^ i.val)⁻¹ * aR i : ℝ) : ℂ) =
        ∑ m ∈ Finset.range n,
          (((α : ℂ) ^ m)⁻¹ * t (m + 1) + (β : ℂ) * (((α : ℂ) ^ m)⁻¹ * t m)) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_t i]
    ring
  have hshift :
      ∑ m ∈ Finset.range n, ((α : ℂ) ^ m)⁻¹ * t (m + 1) =
        (α : ℂ) * ∑ k ∈ Finset.Ico 1 n, ((α : ℂ) ^ k)⁻¹ * t k := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ m ∈ Finset.range n, ((α : ℂ) ^ m)⁻¹ * t (m + 1) =
          ∑ k ∈ Finset.Ico 1 (n + 1), (α : ℂ) * (((α : ℂ) ^ k)⁻¹ * t k) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_Ico.mpr ⟨Nat.succ_pos m, Nat.succ_lt_succ (Finset.mem_range.mp hm)⟩
      · intro m₁ _ m₂ _ h
        omega
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        rw [pow_succ, mul_inv]
        have : (α : ℂ) * ((α : ℂ) ^ m)⁻¹ * (α : ℂ)⁻¹ = ((α : ℂ) ^ m)⁻¹ := by
          rw [mul_right_comm, mul_inv_cancel₀ hα_ne, one_mul]
        calc
          ((α : ℂ) ^ m)⁻¹ * t (m + 1) = ((α : ℂ) * ((α : ℂ) ^ m)⁻¹ * (α : ℂ)⁻¹) * t (m + 1) := by
            rw [this]
          _ = (α : ℂ) * ((((α : ℂ) ^ m)⁻¹ * (α : ℂ)⁻¹) * t (m + 1)) := by ring
    rw [h1, Finset.sum_Ico_succ_top (by omega), htn, mul_zero, mul_zero, add_zero]
  have hsplit :
      ∑ m ∈ Finset.range n, ((α : ℂ) ^ m)⁻¹ * t m =
        1 + ∑ k ∈ Finset.Ico 1 n, ((α : ℂ) ^ k)⁻¹ * t k := by
    have hrange : Finset.range n = Finset.Ico 0 n := (Nat.Ico_zero_eq_range n).symm
    rw [hrange, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), pow_zero, inv_one, one_mul, ht0]
  have hcomb :
      ∑ k ∈ Finset.Ico 1 n, ((α : ℂ) ^ k)⁻¹ * t k =
        ∑ k ∈ Finset.Ico 1 n,
          (-1 : ℂ) ^ k * elemSymSum (scaledEigs r lamR) k * ((r / α : ℝ) : ℂ) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [t]
    push_cast
    rw [div_pow, div_eq_mul_inv]
    ring
  rw [hsum_cast, Finset.sum_add_distrib, ← Finset.mul_sum, hshift, hsplit, hcomb]
  ring

private lemma abs_bcnfCoeff_mid_bound {n : ℕ} {a : Fin n → ℝ} {μ r : ℝ}
    {lam : Fin (n - 1) → ℂ} (hn : 2 ≤ n) (hr : 0 < r)
    (h : IsSingleUnstableEigenvalue (bcnfMatrix a) μ r lam) (i : Fin n) :
    |a i| ≤
      ((n - 1).choose i.val : ℝ) *
        (|μ| + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := by
  have hlam := ((isSingleUnstableEigenvalue_def ..).mp h).2
  have hη : ∀ j : Fin (n - 1), ‖scaledEigs r lam j‖ ≤ 1 := norm_scaledEigs_le_one hr hlam
  have hξ1 := norm_elemSymSum_le hη i.val
  have hξ2 := norm_elemSymSum_le hη (i.val + 1)
  have hchoose :
      ((n - 1).choose (i.val + 1) : ℝ) =
        ((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq (n - 1) i.val
    have hcast :
        ((n - 1).choose (i.val + 1) : ℝ) * ((i.val + 1 : ℕ) : ℝ) =
          ((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    exact (eq_div_iff hpos.ne').mpr hcast
  have hrpow : 0 ≤ r ^ i.val := pow_nonneg hr.le i.val
  calc
    |a i| = ‖(a i : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(-1 : ℂ) ^ (i.val + 1) *
          ((μ : ℂ) * elemSymSum (scaledEigs r lam) i.val +
            elemSymSum (scaledEigs r lam) (i.val + 1) * (r : ℂ)) *
          (r : ℂ) ^ i.val‖ := by rw [bcnfCoeff_eq_elemSymSum hn hr h i]
    _ = ‖(μ : ℂ) * elemSymSum (scaledEigs r lam) i.val +
          elemSymSum (scaledEigs r lam) (i.val + 1) * (r : ℂ)‖ * r ^ i.val := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr.le]
    _ ≤ (|μ| * ‖elemSymSum (scaledEigs r lam) i.val‖ +
          ‖elemSymSum (scaledEigs r lam) (i.val + 1)‖ * r) * r ^ i.val := by
        refine mul_le_mul_of_nonneg_right ?_ hrpow
        calc
          ‖(μ : ℂ) * elemSymSum (scaledEigs r lam) i.val +
              elemSymSum (scaledEigs r lam) (i.val + 1) * (r : ℂ)‖
            ≤ ‖(μ : ℂ) * elemSymSum (scaledEigs r lam) i.val‖ +
                ‖elemSymSum (scaledEigs r lam) (i.val + 1) * (r : ℂ)‖ := norm_add_le _ _
          _ = |μ| * ‖elemSymSum (scaledEigs r lam) i.val‖ +
                ‖elemSymSum (scaledEigs r lam) (i.val + 1)‖ * r := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
                Real.norm_of_nonneg hr.le]
    _ ≤ (|μ| * ((n - 1).choose i.val : ℝ) +
          ((n - 1).choose (i.val + 1) : ℝ) * r) * r ^ i.val := by
        refine mul_le_mul_of_nonneg_right ?_ hrpow
        have h1 : |μ| * ‖elemSymSum (scaledEigs r lam) i.val‖ ≤
            |μ| * ((n - 1).choose i.val : ℝ) :=
          mul_le_mul_of_nonneg_left hξ1 (abs_nonneg μ)
        have h2 : ‖elemSymSum (scaledEigs r lam) (i.val + 1)‖ * r ≤
            ((n - 1).choose (i.val + 1) : ℝ) * r :=
          mul_le_mul_of_nonneg_right hξ2 hr.le
        linarith
    _ = ((n - 1).choose i.val : ℝ) *
          (|μ| + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := by
        rw [hchoose]
        ring

/-- Upper bound `|a^L_1 + α| ≤ r (n - 1)` (`\label{eq:aL15}`). -/
lemma aL_first_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = 0) :
    |aL i + α| ≤ r * ((n - 1 : ℕ) : ℝ) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, _, hr0, _, hL, _⟩
  have hlam := ((isSingleUnstableEigenvalue_def ..).mp hL).2
  have heq : ((aL i + α : ℝ) : ℂ) = -(elemSymSum (scaledEigs r lamL) 1 * (r : ℂ)) := by
    push_cast
    rw [charPolyCoeffs_aL_first h i hi]
    ring
  calc
    |aL i + α| = ‖((aL i + α : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖elemSymSum (scaledEigs r lamL) 1‖ * r := by
        rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    _ ≤ ((n - 1).choose 1 : ℝ) * r :=
        mul_le_mul_of_nonneg_right (norm_elemSymSum_le (norm_scaledEigs_le_one hr0 hlam) 1) hr0.le
    _ = r * ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.choose_one_right, mul_comm]

/-- Upper bound on interior left BCNF coefficients `a^L_i` (`\label{eq:aLi5}`). -/
lemma aL_mid_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    |aL i| ≤
      ((n - 1).choose i.val : ℝ) *
        (α + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, hL, _⟩
  have hb := abs_bcnfCoeff_mid_bound hn hr0 hL i
  rwa [abs_of_pos (by linarith : 0 < α)] at hb

/-- Upper bound `|a^L_n| ≤ α r^{n - 1}` (`\label{eq:aLn5}`). -/
lemma aL_last_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = n - 1) :
    |aL i| ≤ α * r ^ (n - 1) := by
  have hb := aL_mid_bound h i
  rw [hi, Nat.choose_self, Nat.sub_self] at hb
  simpa using hb

/-- Upper bound `|a^R_1 - β| ≤ r (n - 1)` (`\label{eq:aR15}`). -/
lemma aR_first_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = 0) :
    |aR i - β| ≤ r * ((n - 1 : ℕ) : ℝ) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, _, _, hr0, _, _, hR⟩
  have hlam := ((isSingleUnstableEigenvalue_def ..).mp hR).2
  have heq : ((aR i - β : ℝ) : ℂ) = -(elemSymSum (scaledEigs r lamR) 1 * (r : ℂ)) := by
    push_cast
    rw [charPolyCoeffs_aR_first h i hi]
    ring
  calc
    |aR i - β| = ‖((aR i - β : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖elemSymSum (scaledEigs r lamR) 1‖ * r := by
        rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    _ ≤ ((n - 1).choose 1 : ℝ) * r :=
        mul_le_mul_of_nonneg_right (norm_elemSymSum_le (norm_scaledEigs_le_one hr0 hlam) 1) hr0.le
    _ = r * ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.choose_one_right, mul_comm]

/-- Upper bound on interior right BCNF coefficients `a^R_i` (`\label{eq:aRi5}`). -/
lemma aR_mid_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR) (i : Fin n) :
    |aR i| ≤
      ((n - 1).choose i.val : ℝ) *
        (β + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) * r ^ i.val := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, _, hβ, hr0, _, _, hR⟩
  have hb := abs_bcnfCoeff_mid_bound hn hr0 hR i
  rwa [abs_neg, abs_of_pos (by linarith : 0 < β)] at hb

/-- Upper bound `|a^R_n| ≤ β r^{n - 1}` (`\label{eq:aRn5}`). -/
lemma aR_last_bound {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (i : Fin n) (hi : i.val = n - 1) :
    |aR i| ≤ β * r ^ (n - 1) := by
  have hb := aR_mid_bound h i
  rw [hi, Nat.choose_self, Nat.sub_self] at hb
  simpa using hb

end Papers.arxiv_2410_22563
