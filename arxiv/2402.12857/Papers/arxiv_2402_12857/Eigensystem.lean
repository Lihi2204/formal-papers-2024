module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Papers.arxiv_2402_12857.FluxJacobian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multi-Dimensional General-EOS Eigensystem and Similarity Diagonalization

This module formalizes the multi-dimensional right and left eigensystems of the normal flux
Jacobian, biorthogonality (`L_{n̄} R_{n̄} = I`, `R_{n̄} L_{n̄} = I`), and similarity
diagonalization (`L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}`, `R_{n̄} Λ_{n̄} L_{n̄} = A_{n̄}`) for a general
equation of state in Appendix B of Kunik, Kolb, Müller, and Thein (`arXiv:2402.12857v1`), under
standard Lean axioms. See `UREEigensystem` for the ultra-relativistic primitive-variable
specialization and subluminal strict hyperbolicity, and `AppendixBDiscrepancies` for
genuine-carrier counterexamples to statement discrepancies in Appendix B.

## Main declarations

* `extFrameVec`, `energyBasisVec`, `alphaShear`, `alphaAcousticPlus`, `alphaAcousticMinus`,
  `rightEigVecZero`, `rightEigVecMinus`, `rightEigVecPlus`: embedded adapted-frame vectors and
  general-EOS right shear and acoustic eigenvectors of `fluxJacobianMatrix`.
* `eigSumS`, `eigBeta`, `eigDetD`, `eigDetD_eq_sub_add_mul`, `leftEigVecZero`,
  `leftEigVecMinus`, `leftEigVecPlus`, `rightEigMatrix`, `leftEigMatrix`, `eigDiagMatrix`:
  repaired general-EOS left eigenvectors, normalization determinant, and eigensystem matrices.
* `fluxJacobianMatrix_mulVec_rightEigVecZero`, `fluxJacobianMatrix_mulVec_rightEigVecMinus`,
  `fluxJacobianMatrix_mulVec_rightEigVecPlus`, `leftEigMatrix_mul_rightEigMatrix`,
  `rightEigMatrix_mul_leftEigMatrix`, `isUnit_rightEigMatrix`,
  `fluxJacobianMatrix_mul_rightEigMatrix`,
  `leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix`,
  `rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix`, `leftEigMatrix_mul_fluxJacobianMatrix`,
  `vecMul_leftEigVecZero_fluxJacobianMatrix`, `vecMul_leftEigVecMinus_fluxJacobianMatrix`,
  `vecMul_leftEigVecPlus_fluxJacobianMatrix`: right and left eigenvector equations,
  biorthogonality, and similarity diagonalization.

## Source correspondence

* `appendix.tex` `\eqref{eq:right-eigenvector-0}`, `\eqref{eq:right-eigenvector-pm}` (lines
  473–503): `alphaShear`, `alphaAcousticPlus`, `alphaAcousticMinus`, `rightEigVecZero`,
  `rightEigVecMinus`, `rightEigVecPlus`, `fluxJacobianMatrix_mulVec_rightEigVecZero`,
  `fluxJacobianMatrix_mulVec_rightEigVecMinus`, `fluxJacobianMatrix_mulVec_rightEigVecPlus`.
* `appendix.tex` `\eqref{eq:left-eigenvector-0}`, `\eqref{eq:left-eigenvector-pm}` (lines
  653–878): `eigSumS`, `eigBeta`, `eigDetD`, `leftEigVecZero`, `leftEigVecMinus`,
  `leftEigVecPlus`, `rightEigMatrix`, `leftEigMatrix`, `eigDiagMatrix`,
  `leftEigMatrix_mul_rightEigMatrix`, `rightEigMatrix_mul_leftEigMatrix`,
  `leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix`,
  `rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix`.

## Formalization notes

Two statement-level typographical discrepancies appear in the general-EOS eigensystem section of
Appendix B of `arXiv:2402.12857v1` (refuted by genuine-carrier counterexamples in
`AppendixBDiscrepancies`):

1. **`appendix.tex` line 674 (similarity factor order)**: Writes `R_{n̄} A_{n̄} L_{n̄} = Λ_{n̄}`
   instead of `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}`; formalized in repaired form in
   `leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix`.
2. **`appendix.tex` lines 863 and 875 (`u_{t_i}` vs. `w̄_{t_i}` in `l_0^i` and `S`)**: Prints
   `u_{t_i}` instead of conserved momentum `w̄_{t_i}` (compare line 1024); formalized in
   repaired form in `eigSumS` and `leftEigVecZero`.
-/

public section

namespace Papers.arxiv_2402_12857

open scoped Matrix

private lemma inner_euclidean_eq_sum {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x y = ∑ i : Fin m, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-! ### 1. Embedded adapted-frame vectors and general-EOS right eigenvectors -/

/-- Frame vector `t_j = (t̄_j, 0) ∈ ℝ^{d+1}` embedding column `j` of `T` into `Fin (d + 1) → ℝ`. -/
noncomputable def extFrameVec {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Fin (d + 1) → ℝ := Fin.snoc (fun i : Fin d ↦ frameVec T j i) 0
lemma extFrameVec_def {d : ℕ} :
    extFrameVec (d := d) = fun T j ↦ Fin.snoc (fun i : Fin d ↦ frameVec T j i) 0 := by rfl
@[simp] lemma extFrameVec_apply {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j : Fin d)
    (α : Fin (d + 1)) : extFrameVec T j α = Fin.lastCases 0 (fun i ↦ T i j) α := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> simp [extFrameVec]

/-- Energy basis vector `e_{d+1} = (0, ..., 0, 1) ∈ ℝ^{d+1}`. -/
def energyBasisVec (d : ℕ) : Fin (d + 1) → ℝ := Fin.snoc 0 1
lemma energyBasisVec_def (d : ℕ) : energyBasisVec d = Fin.snoc 0 1 := by rfl
@[simp] lemma energyBasisVec_apply (d : ℕ) (α : Fin (d + 1)) :
    energyBasisVec d α = Fin.lastCases 1 (fun _ ↦ 0) α := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> simp [energyBasisVec]

private noncomputable def embedSpatial {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ := Fin.snoc (fun i : Fin d ↦ v i) 0
@[simp] private lemma embedSpatial_castSucc {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    embedSpatial v i.castSucc = v i := Fin.snoc_castSucc _ _ i
@[simp] private lemma embedSpatial_last {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    embedSpatial v (Fin.last d) = 0 := Fin.snoc_last _ _
private lemma extFrameVec_eq_embedSpatial {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    extFrameVec T j = embedSpatial (frameVec T j) := by
  ext α; refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> simp

private lemma sum_erase_zero_extFrameVec {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)}
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : IsAdaptedOrthonormalFrame n T)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∑ k ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T k) v • extFrameVec T k) =
      embedSpatial v - inner ℝ n v • embedSpatial n := by
  have hfull : (∑ k : Fin d, inner ℝ (frameVec T k) v • extFrameVec T k) = embedSpatial v := by
    ext α; rw [Finset.sum_apply]; refine Fin.lastCases (by simp) (fun i ↦ ?_) α
    simp only [Pi.smul_apply, extFrameVec_apply, Fin.lastCases_castSucc, smul_eq_mul,
      embedSpatial_castSucc, inner_euclidean_eq_sum, frameVec_apply]
    calc (∑ k : Fin d, (∑ m : Fin d, T m k * v m) * T i k)
        = ∑ m : Fin d, v m * (T * T.transpose) i m := by
            simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = v i := by
            rw [hT.mul_transpose_self, Finset.sum_eq_single i]; · simp
            · intro m _ hmi; simp [Ne.symm hmi]
            · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), extFrameVec_eq_embedSpatial,
    hT.frameVec_zero] at hfull
  ext α; have hα := congrFun hfull α; simp only [Pi.add_apply, Pi.sub_apply] at hα ⊢; linarith

private lemma fluxJacobianMatrix_mulVec_embedSpatial {d : ℕ} (n g : EuclideanSpace ℝ (Fin d))
    (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fluxJacobianMatrix n g dp w p *ᵥ embedSpatial v =
      inner ℝ g v • embedSpatial n + eigenvalueZero n w p • embedSpatial v +
        (inner ℝ n v / (conservedEnergy w + p) -
          inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) ^ 2 * inner ℝ g v) •
          embedSpatial (conservedMomentum w) + inner ℝ n v • energyBasisVec d := by
  ext α; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases (by simp [inner_euclidean_eq_sum]) (fun i ↦ ?_) α
  simp only [fluxJacobianMatrix_castSucc_castSucc, fluxJacobianMatrix_castSucc_last,
    embedSpatial_castSucc, embedSpatial_last, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, conservedMomentum_apply, energyBasisVec_apply, Fin.lastCases_castSucc,
    eigenvalueZero_apply, inner_euclidean_eq_sum g v, inner_euclidean_eq_sum n v]
  set wn := inner ℝ n (conservedMomentum w); set h := conservedEnergy w + p
  have hite : (∑ x : Fin d, (if i = x then wn / h else 0) * v x) = wn / h * v i := by
    rw [Finset.sum_eq_single i]; · simp
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hite,
    (show (∑ x : Fin d, n i * g x * v x) = n i * ∑ x : Fin d, g x * v x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring),
    (show (∑ x : Fin d, w i.castSucc * n x / h * v x) =
      (∑ x : Fin d, n x * v x) / h * w i.castSucc by
      rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring),
    (show (∑ x : Fin d, wn / h ^ 2 * w i.castSucc * g x * v x) =
      wn / h ^ 2 * (∑ x : Fin d, g x * v x) * w i.castSucc by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)]; ring

private lemma fluxJacobianMatrix_mulVec_energyBasisVec {d : ℕ} (n g : EuclideanSpace ℝ (Fin d))
    (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) :
    fluxJacobianMatrix n g dp w p *ᵥ energyBasisVec d =
      dp • embedSpatial n - ((1 + dp) / (conservedEnergy w + p) ^ 2 *
        inner ℝ n (conservedMomentum w)) • embedSpatial (conservedMomentum w) := by
  ext α; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> simp

section GeneralScalarDefs
variable {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) (T : Matrix (Fin d) (Fin d) ℝ)
  (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)

/-- Shear eigenvector coefficient `α_i = ∂_{t̄_i} p / (∂_{w_{d+1}} p + λ_0 ∂_{t̄_1} p)`. -/
noncomputable def alphaShear (i : Fin d) : ℝ :=
  inner ℝ (frameVec T i) g / (dp + eigenvalueZero n w p * inner ℝ n g)
lemma alphaShear_def : alphaShear (d := d) = fun n' T' g' dp' w' p' i ↦
    inner ℝ (frameVec T' i) g' / (dp' + eigenvalueZero n' w' p' * inner ℝ n' g') := by rfl
@[simp] lemma alphaShear_apply (i : Fin d) : alphaShear n T g dp w p i =
    inner ℝ (frameVec T i) g / (dp + eigenvalueZero n w p * inner ℝ n g) := by rfl

/-- Fast acoustic eigenvector coefficient `α_+`. -/
noncomputable def alphaAcousticPlus : ℝ :=
  let h := conservedEnergy w + p; let wn := inner ℝ n (conservedMomentum w)
  h / (h ^ 2 - wn ^ 2) * (1 - wn / h * eigenvaluePlus n g dp w p)
lemma alphaAcousticPlus_def : alphaAcousticPlus (d := d) = fun n' g' dp' w' p' ↦
    let h := conservedEnergy w' + p'; let wn := inner ℝ n' (conservedMomentum w')
    h / (h ^ 2 - wn ^ 2) * (1 - wn / h * eigenvaluePlus n' g' dp' w' p') := by rfl
@[simp] lemma alphaAcousticPlus_apply : alphaAcousticPlus n g dp w p =
    (conservedEnergy w + p) / ((conservedEnergy w + p) ^ 2 - inner ℝ n (conservedMomentum w) ^ 2) *
      (1 - inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) *
        eigenvaluePlus n g dp w p) := by rfl

/-- Slow acoustic eigenvector coefficient `α_-`. -/
noncomputable def alphaAcousticMinus : ℝ :=
  let h := conservedEnergy w + p; let wn := inner ℝ n (conservedMomentum w)
  h / (h ^ 2 - wn ^ 2) * (1 - wn / h * eigenvalueMinus n g dp w p)
lemma alphaAcousticMinus_def : alphaAcousticMinus (d := d) = fun n' g' dp' w' p' ↦
    let h := conservedEnergy w' + p'; let wn := inner ℝ n' (conservedMomentum w')
    h / (h ^ 2 - wn ^ 2) * (1 - wn / h * eigenvalueMinus n' g' dp' w' p') := by rfl
@[simp] lemma alphaAcousticMinus_apply : alphaAcousticMinus n g dp w p =
    (conservedEnergy w + p) / ((conservedEnergy w + p) ^ 2 - inner ℝ n (conservedMomentum w) ^ 2) *
      (1 - inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) *
        eigenvalueMinus n g dp w p) := by rfl

/-- Auxiliary left-eigenvector scalar `β = α_+ (λ_- - λ_0) + α_- (λ_0 - λ_+)`. -/
noncomputable def eigBeta : ℝ :=
  alphaAcousticPlus n g dp w p * (eigenvalueMinus n g dp w p - eigenvalueZero n w p) +
    alphaAcousticMinus n g dp w p * (eigenvalueZero n w p - eigenvaluePlus n g dp w p)
lemma eigBeta_def : eigBeta (d := d) = fun n' g' dp' w' p' ↦
    alphaAcousticPlus n' g' dp' w' p' * (eigenvalueMinus n' g' dp' w' p' -
        eigenvalueZero n' w' p') +
      alphaAcousticMinus n' g' dp' w' p' *
        (eigenvalueZero n' w' p' - eigenvaluePlus n' g' dp' w' p') := by rfl
@[simp] lemma eigBeta_apply : eigBeta n g dp w p =
    alphaAcousticPlus n g dp w p * (eigenvalueMinus n g dp w p - eigenvalueZero n w p) +
      alphaAcousticMinus n g dp w p * (eigenvalueZero n w p - eigenvaluePlus n g dp w p) := by rfl

end GeneralScalarDefs

section GeneralVecMatrixDefs
variable {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d)) (T : Matrix (Fin d) (Fin d) ℝ)
  (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)

/-- Right shear/contact eigenvector `r_0^i = t_i - α_i (e_{d+1} + λ_0 t_1)` (`i ≠ 0`). -/
noncomputable def rightEigVecZero (i : Fin d) : Fin (d + 1) → ℝ := extFrameVec T i -
  alphaShear n T g dp w p i • (energyBasisVec d + eigenvalueZero n w p • extFrameVec T 0)
lemma rightEigVecZero_def : rightEigVecZero (d := d) = fun n' T' g' dp' w' p' i ↦
    extFrameVec T' i - alphaShear n' T' g' dp' w' p' i •
      (energyBasisVec d + eigenvalueZero n' w' p' • extFrameVec T' 0) := by rfl
@[simp] lemma rightEigVecZero_apply (i : Fin d) (α : Fin (d + 1)) :
    rightEigVecZero n T g dp w p i α = extFrameVec T i α - alphaShear n T g dp w p i *
      (energyBasisVec d α + eigenvalueZero n w p * extFrameVec T 0 α) := by
  simp only [rightEigVecZero, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- Right slow acoustic eigenvector `r_- = λ_- t_1 + α_- ∑_{i ≠ 0} w̄_{t_i} t_i + e_{d+1}`. -/
noncomputable def rightEigVecMinus : Fin (d + 1) → ℝ :=
  eigenvalueMinus n g dp w p • extFrameVec T 0 + alphaAcousticMinus n g dp w p •
    (∑ i ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T i) (conservedMomentum w) •
      extFrameVec T i) + energyBasisVec d
lemma rightEigVecMinus_def : rightEigVecMinus (d := d) = fun n' T' g' dp' w' p' ↦
    eigenvalueMinus n' g' dp' w' p' • extFrameVec T' 0 + alphaAcousticMinus n' g' dp' w' p' •
      (∑ i ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T' i) (conservedMomentum w') •
        extFrameVec T' i) + energyBasisVec d := by rfl
@[simp] lemma rightEigVecMinus_apply (α : Fin (d + 1)) :
    rightEigVecMinus n T g dp w p α = eigenvalueMinus n g dp w p * extFrameVec T 0 α +
      alphaAcousticMinus n g dp w p * (∑ i ∈ Finset.univ.erase (0 : Fin d),
        inner ℝ (frameVec T i) (conservedMomentum w) * extFrameVec T i α) + energyBasisVec d α := by
  simp only [rightEigVecMinus, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Right fast acoustic eigenvector `r_+ = λ_+ t_1 + α_+ ∑_{i ≠ 0} w̄_{t_i} t_i + e_{d+1}`. -/
noncomputable def rightEigVecPlus : Fin (d + 1) → ℝ :=
  eigenvaluePlus n g dp w p • extFrameVec T 0 + alphaAcousticPlus n g dp w p •
    (∑ i ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T i) (conservedMomentum w) •
      extFrameVec T i) + energyBasisVec d
lemma rightEigVecPlus_def : rightEigVecPlus (d := d) = fun n' T' g' dp' w' p' ↦
    eigenvaluePlus n' g' dp' w' p' • extFrameVec T' 0 + alphaAcousticPlus n' g' dp' w' p' •
      (∑ i ∈ Finset.univ.erase (0 : Fin d), inner ℝ (frameVec T' i) (conservedMomentum w') •
        extFrameVec T' i) + energyBasisVec d := by rfl
@[simp] lemma rightEigVecPlus_apply (α : Fin (d + 1)) :
    rightEigVecPlus n T g dp w p α = eigenvaluePlus n g dp w p * extFrameVec T 0 α +
      alphaAcousticPlus n g dp w p * (∑ i ∈ Finset.univ.erase (0 : Fin d),
        inner ℝ (frameVec T i) (conservedMomentum w) * extFrameVec T i α) + energyBasisVec d α := by
  simp only [rightEigVecPlus, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-! ### 2. Left eigenvectors, biorthogonality, and similarity diagonalization -/

/-- Repaired tangential momentum sum `S = ∑_{i ≠ 0} α_i w̄_{t_i}`. -/
noncomputable def eigSumS : ℝ := ∑ i ∈ Finset.univ.erase (0 : Fin d),
  alphaShear n T g dp w p i * inner ℝ (frameVec T i) (conservedMomentum w)
lemma eigSumS_def : eigSumS (d := d) = fun n' T' g' dp' w' p' ↦
    ∑ i ∈ Finset.univ.erase (0 : Fin d),
      alphaShear n' T' g' dp' w' p' i * inner ℝ (frameVec T' i) (conservedMomentum w') := by rfl
@[simp] lemma eigSumS_apply : eigSumS n T g dp w p = ∑ i ∈ Finset.univ.erase (0 : Fin d),
    alphaShear n T g dp w p i * inner ℝ (frameVec T i) (conservedMomentum w) := by rfl

/-- Normalization determinant `D = (λ_- + α_- λ_0 S)(1 + α_+ S) - (λ_+ + α_+ λ_0 S)(1 + α_- S)`. -/
noncomputable def eigDetD : ℝ :=
  let S := eigSumS n T g dp w p; let l0 := eigenvalueZero n w p
  let αp := alphaAcousticPlus n g dp w p; let αm := alphaAcousticMinus n g dp w p
  (eigenvalueMinus n g dp w p + αm * l0 * S) * (1 + αp * S) -
    (eigenvaluePlus n g dp w p + αp * l0 * S) * (1 + αm * S)
lemma eigDetD_def : eigDetD (d := d) = fun n' T' g' dp' w' p' ↦
    let S := eigSumS n' T' g' dp' w' p'; let l0 := eigenvalueZero n' w' p'
    let αp := alphaAcousticPlus n' g' dp' w' p'; let αm := alphaAcousticMinus n' g' dp' w' p'
    (eigenvalueMinus n' g' dp' w' p' + αm * l0 * S) * (1 + αp * S) -
      (eigenvaluePlus n' g' dp' w' p' + αp * l0 * S) * (1 + αm * S) := by rfl
@[simp] lemma eigDetD_apply : eigDetD n T g dp w p =
    (eigenvalueMinus n g dp w p + alphaAcousticMinus n g dp w p * eigenvalueZero n w p *
        eigSumS n T g dp w p) * (1 + alphaAcousticPlus n g dp w p * eigSumS n T g dp w p) -
      (eigenvaluePlus n g dp w p + alphaAcousticPlus n g dp w p * eigenvalueZero n w p *
        eigSumS n T g dp w p) * (1 + alphaAcousticMinus n g dp w p *
        eigSumS n T g dp w p) := by rfl

/-- Linear-in-`S` identity `D = (λ_- - λ_+) + β S`. -/
theorem eigDetD_eq_sub_add_mul : eigDetD n T g dp w p =
    eigenvalueMinus n g dp w p - eigenvaluePlus n g dp w p +
      eigBeta n g dp w p * eigSumS n T g dp w p := by rw [eigDetD_apply, eigBeta_apply]; ring

/-- Repaired left shear eigenvector `l_0^i` (with tangential momentum `w̄_{t_i}`). -/
noncomputable def leftEigVecZero (i : Fin d) : Fin (d + 1) → ℝ :=
  let D := eigDetD n T g dp w p; let wt := inner ℝ (frameVec T i) (conservedMomentum w)
  let αp := alphaAcousticPlus n g dp w p; let αm := alphaAcousticMinus n g dp w p
  (1 / D) • ((wt * (αp - αm)) • extFrameVec T 0 + (∑ j ∈ Finset.univ.erase (0 : Fin d),
    (D * (if i = j then 1 else 0) - alphaShear n T g dp w p j * wt * eigBeta n g dp w p) •
      extFrameVec T j) - (wt * (αp * eigenvalueMinus n g dp w p -
        αm * eigenvaluePlus n g dp w p)) • energyBasisVec d)
lemma leftEigVecZero_def : leftEigVecZero (d := d) = fun n' T' g' dp' w' p' i ↦
    let D := eigDetD n' T' g' dp' w' p'; let wt := inner ℝ (frameVec T' i) (conservedMomentum w')
    let αp := alphaAcousticPlus n' g' dp' w' p'; let αm := alphaAcousticMinus n' g' dp' w' p'
    (1 / D) • ((wt * (αp - αm)) • extFrameVec T' 0 + (∑ j ∈ Finset.univ.erase (0 : Fin d),
      (D * (if i = j then 1 else 0) - alphaShear n' T' g' dp' w' p' j * wt *
        eigBeta n' g' dp' w' p') • extFrameVec T' j) - (wt * (αp * eigenvalueMinus n' g' dp' w' p' -
          αm * eigenvaluePlus n' g' dp' w' p')) • energyBasisVec d) := by rfl
@[simp] lemma leftEigVecZero_apply (i : Fin d) (α : Fin (d + 1)) :
    leftEigVecZero n T g dp w p i α = 1 / eigDetD n T g dp w p *
      (inner ℝ (frameVec T i) (conservedMomentum w) *
          (alphaAcousticPlus n g dp w p - alphaAcousticMinus n g dp w p) * extFrameVec T 0 α +
        (∑ j ∈ Finset.univ.erase (0 : Fin d), (eigDetD n T g dp w p * (if i = j then 1 else 0) -
          alphaShear n T g dp w p j * inner ℝ (frameVec T i) (conservedMomentum w) *
            eigBeta n g dp w p) * extFrameVec T j α) -
        inner ℝ (frameVec T i) (conservedMomentum w) *
          (alphaAcousticPlus n g dp w p * eigenvalueMinus n g dp w p -
            alphaAcousticMinus n g dp w p * eigenvaluePlus n g dp w p) * energyBasisVec d α) := by
  simp only [leftEigVecZero, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Left slow acoustic eigenvector `l_-`. -/
noncomputable def leftEigVecMinus : Fin (d + 1) → ℝ :=
  let S := eigSumS n T g dp w p; let αp := alphaAcousticPlus n g dp w p
  let l0 := eigenvalueZero n w p; let lp := eigenvaluePlus n g dp w p
  (1 / eigDetD n T g dp w p) • ((1 + αp * S) • extFrameVec T 0 +
    (∑ i ∈ Finset.univ.erase (0 : Fin d), (alphaShear n T g dp w p i * (l0 - lp)) •
      extFrameVec T i) - (αp * l0 * S + lp) • energyBasisVec d)
lemma leftEigVecMinus_def : leftEigVecMinus (d := d) = fun n' T' g' dp' w' p' ↦
    let S := eigSumS n' T' g' dp' w' p'; let αp := alphaAcousticPlus n' g' dp' w' p'
    let l0 := eigenvalueZero n' w' p'; let lp := eigenvaluePlus n' g' dp' w' p'
    (1 / eigDetD n' T' g' dp' w' p') • ((1 + αp * S) • extFrameVec T' 0 +
      (∑ i ∈ Finset.univ.erase (0 : Fin d), (alphaShear n' T' g' dp' w' p' i * (l0 - lp)) •
        extFrameVec T' i) - (αp * l0 * S + lp) • energyBasisVec d) := by rfl
@[simp] lemma leftEigVecMinus_apply (α : Fin (d + 1)) :
    leftEigVecMinus n T g dp w p α = 1 / eigDetD n T g dp w p *
      ((1 + alphaAcousticPlus n g dp w p * eigSumS n T g dp w p) * extFrameVec T 0 α +
        (∑ i ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p i *
          (eigenvalueZero n w p - eigenvaluePlus n g dp w p) * extFrameVec T i α) -
        (alphaAcousticPlus n g dp w p * eigenvalueZero n w p * eigSumS n T g dp w p +
          eigenvaluePlus n g dp w p) * energyBasisVec d α) := by
  simp only [leftEigVecMinus, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Left fast acoustic eigenvector `l_+`. -/
noncomputable def leftEigVecPlus : Fin (d + 1) → ℝ :=
  let S := eigSumS n T g dp w p; let αm := alphaAcousticMinus n g dp w p
  let l0 := eigenvalueZero n w p; let lm := eigenvalueMinus n g dp w p
  (-1 / eigDetD n T g dp w p) • ((1 + αm * S) • extFrameVec T 0 +
    (∑ i ∈ Finset.univ.erase (0 : Fin d), (alphaShear n T g dp w p i * (l0 - lm)) •
      extFrameVec T i) - (αm * l0 * S + lm) • energyBasisVec d)
lemma leftEigVecPlus_def : leftEigVecPlus (d := d) = fun n' T' g' dp' w' p' ↦
    let S := eigSumS n' T' g' dp' w' p'; let αm := alphaAcousticMinus n' g' dp' w' p'
    let l0 := eigenvalueZero n' w' p'; let lm := eigenvalueMinus n' g' dp' w' p'
    (-1 / eigDetD n' T' g' dp' w' p') • ((1 + αm * S) • extFrameVec T' 0 +
      (∑ i ∈ Finset.univ.erase (0 : Fin d), (alphaShear n' T' g' dp' w' p' i * (l0 - lm)) •
        extFrameVec T' i) - (αm * l0 * S + lm) • energyBasisVec d) := by rfl
@[simp] lemma leftEigVecPlus_apply (α : Fin (d + 1)) :
    leftEigVecPlus n T g dp w p α = -1 / eigDetD n T g dp w p *
      ((1 + alphaAcousticMinus n g dp w p * eigSumS n T g dp w p) * extFrameVec T 0 α +
        (∑ i ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p i *
          (eigenvalueZero n w p - eigenvalueMinus n g dp w p) * extFrameVec T i α) -
        (alphaAcousticMinus n g dp w p * eigenvalueZero n w p * eigSumS n T g dp w p +
          eigenvalueMinus n g dp w p) * energyBasisVec d α) := by
  simp only [leftEigVecPlus, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Matrix `R_{n̄}` with columns `(r_-, r_0^2, ..., r_0^d, r_+)`. -/
noncomputable def rightEigMatrix : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun α β ↦
  Fin.lastCases (rightEigVecPlus n T g dp w p α)
    (fun j ↦ if j = 0 then rightEigVecMinus n T g dp w p α else rightEigVecZero n T g dp w p j α) β
lemma rightEigMatrix_def : rightEigMatrix (d := d) = fun n' T' g' dp' w' p' ↦
    Matrix.of fun α β ↦ Fin.lastCases (rightEigVecPlus n' T' g' dp' w' p' α) (fun j ↦
      if j = 0 then rightEigVecMinus n' T' g' dp' w' p' α
      else rightEigVecZero n' T' g' dp' w' p' j α) β := by rfl
@[simp] lemma rightEigMatrix_apply (α β : Fin (d + 1)) :
    rightEigMatrix n T g dp w p α β = Fin.lastCases (rightEigVecPlus n T g dp w p α)
      (fun j ↦ if j = 0 then rightEigVecMinus n T g dp w p α
        else rightEigVecZero n T g dp w p j α) β := by rfl

/-- Matrix `L_{n̄}` with rows `(l_-, l_0^2, ..., l_0^d, l_+)`. -/
noncomputable def leftEigMatrix : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun α β ↦
  Fin.lastCases (leftEigVecPlus n T g dp w p β)
    (fun i ↦ if i = 0 then leftEigVecMinus n T g dp w p β else leftEigVecZero n T g dp w p i β) α
lemma leftEigMatrix_def : leftEigMatrix (d := d) = fun n' T' g' dp' w' p' ↦
    Matrix.of fun α β ↦ Fin.lastCases (leftEigVecPlus n' T' g' dp' w' p' β) (fun i ↦
      if i = 0 then leftEigVecMinus n' T' g' dp' w' p' β
      else leftEigVecZero n' T' g' dp' w' p' i β) α := by rfl
@[simp] lemma leftEigMatrix_apply (α β : Fin (d + 1)) :
    leftEigMatrix n T g dp w p α β = Fin.lastCases (leftEigVecPlus n T g dp w p β)
      (fun i ↦ if i = 0 then leftEigVecMinus n T g dp w p β
        else leftEigVecZero n T g dp w p i β) α := by rfl

/-- Diagonal eigenvalue matrix `Λ_{n̄} = diag(λ_-, λ_0, ..., λ_0, λ_+)`. -/
noncomputable def eigDiagMatrix : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal fun α ↦ Fin.lastCases (eigenvaluePlus n g dp w p)
    (fun i ↦ if i = 0 then eigenvalueMinus n g dp w p else eigenvalueZero n w p) α
lemma eigDiagMatrix_def : eigDiagMatrix (d := d) = fun n' g' dp' w' p' ↦
    Matrix.diagonal fun α ↦ Fin.lastCases (eigenvaluePlus n' g' dp' w' p') (fun i ↦
      if i = 0 then eigenvalueMinus n' g' dp' w' p' else eigenvalueZero n' w' p') α := by rfl
@[simp] lemma eigDiagMatrix_apply (α β : Fin (d + 1)) :
    eigDiagMatrix n g dp w p α β = if α = β then Fin.lastCases (eigenvaluePlus n g dp w p)
      (fun i ↦ if i = 0 then eigenvalueMinus n g dp w p else eigenvalueZero n w p) α else 0 := by
  simp [eigDiagMatrix, Matrix.diagonal_apply]

end GeneralVecMatrixDefs

section GeneralTheorems
variable {d : ℕ} [NeZero d] {n : EuclideanSpace ℝ (Fin d)} {T : Matrix (Fin d) (Fin d) ℝ}

/-- General-EOS right shear eigenvector equation `A_{n̄} r_0^i = λ_0 r_0^i` for `i ≠ 0`. -/
theorem fluxJacobianMatrix_mulVec_rightEigVecZero (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    {i : Fin d} (hi : i ≠ 0) (hden : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0) :
    fluxJacobianMatrix n g dp w p *ᵥ rightEigVecZero n T g dp w p i =
      eigenvalueZero n w p • rightEigVecZero n T g dp w p i := by
  have horth : inner ℝ n (frameVec T i) = 0 := by
    have h0 := hT.inner_frameVec 0 i; simpa only [hT.frameVec_zero, hi.symm, ↓reduceIte] using h0
  have hnn : inner ℝ n n = 1 := by
    have h0 := hT.inner_frameVec 0 0; simpa only [hT.frameVec_zero, ↓reduceIte] using h0
  rw [rightEigVecZero_def]; dsimp only
  rw [extFrameVec_eq_embedSpatial T i, extFrameVec_eq_embedSpatial T 0, hT.frameVec_zero,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    fluxJacobianMatrix_mulVec_embedSpatial, fluxJacobianMatrix_mulVec_embedSpatial,
    fluxJacobianMatrix_mulVec_energyBasisVec, horth, hnn]
  ext α; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, alphaShear_apply,
    real_inner_comm (frameVec T i) g, real_inner_comm n g]
  by_cases hh : conservedEnergy w + p = 0
  · rw [eigenvalueZero_apply, hh, div_zero, zero_mul, add_zero] at hden ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    field_simp [hden]; ring
  · rw [eigenvalueZero_apply] at hden ⊢; set h := conservedEnergy w + p
    have hden' : h * dp + inner ℝ n (conservedMomentum w) * inner ℝ n g ≠ 0 := fun h0 ↦
      hden (by field_simp [hh]; linarith)
    field_simp [hh, hden, hden']; ring

private lemma fluxJacobianMatrix_mulVec_acoustic (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p lam : ℝ)
    (hden : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hquad : charQuadratic n g dp w p lam = 0) :
    let αc := (conservedEnergy w + p) / ((conservedEnergy w + p) ^ 2 -
      inner ℝ n (conservedMomentum w) ^ 2) *
        (1 - inner ℝ n (conservedMomentum w) / (conservedEnergy w + p) * lam)
    let r := lam • extFrameVec T 0 + αc • (∑ i ∈ Finset.univ.erase (0 : Fin d),
      inner ℝ (frameVec T i) (conservedMomentum w) • extFrameVec T i) + energyBasisVec d
    fluxJacobianMatrix n g dp w p *ᵥ r = lam • r := by
  intro αc r
  have hnn : inner ℝ n n = 1 := by
    have h0 := hT.inner_frameVec 0 0; simpa only [hT.frameVec_zero, ↓reduceIte] using h0
  have hr : r = (lam - αc * inner ℝ n (conservedMomentum w)) • embedSpatial n +
      αc • embedSpatial (conservedMomentum w) + energyBasisVec d := by
    dsimp only [r]; rw [extFrameVec_eq_embedSpatial T 0, hT.frameVec_zero,
      sum_erase_zero_extFrameVec hT (conservedMomentum w)]
    ext β; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hr, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    fluxJacobianMatrix_mulVec_embedSpatial, fluxJacobianMatrix_mulVec_embedSpatial,
    fluxJacobianMatrix_mulVec_energyBasisVec, hnn]
  rw [charQuadratic_apply, charPolyCoeffP_apply, charPolyCoeffQ_apply] at hquad
  ext β; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eigenvalueZero_apply,
    real_inner_comm n g, real_inner_comm (conservedMomentum w) g]; dsimp only [αc]
  set h := conservedEnergy w + p; set wn := inner ℝ n (conservedMomentum w)
  set gn := inner ℝ n g; set wg := inner ℝ (conservedMomentum w) g
  by_cases hh : h = 0
  · rw [hh] at hquad ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, div_zero]
      at hquad ⊢
    linear_combination -(embedSpatial n β) * hquad
  · have hQ : h ^ 2 * lam ^ 2 + (wn * wg - h ^ 2 * gn - 2 * h * wn) * lam +
        ((1 + dp) * wn ^ 2 - h ^ 2 * dp - h * (wg - wn * gn)) = 0 := by
      field_simp [hh] at hquad; linarith
    rw [show h / (h ^ 2 - wn ^ 2) * (1 - wn / h * lam) = (h - wn * lam) / (h ^ 2 - wn ^ 2) by
      field_simp [hh]]
    field_simp [hh, sub_ne_zero.mpr hden]
    linear_combination (-h ^ 2 * embedSpatial n β + wn * embedSpatial (conservedMomentum w) β) * hQ

/-- General-EOS right slow acoustic eigenvector equation `A_{n̄} r_- = λ_- r_-`. -/
theorem fluxJacobianMatrix_mulVec_rightEigVecMinus (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hden : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p) :
    fluxJacobianMatrix n g dp w p *ᵥ rightEigVecMinus n T g dp w p =
      eigenvalueMinus n g dp w p • rightEigVecMinus n T g dp w p := by
  rw [rightEigVecMinus_def]; dsimp only; rw [alphaAcousticMinus_apply]
  exact fluxJacobianMatrix_mulVec_acoustic hT g dp w p _ hden
    (by rw [charQuadratic_eq_mul_roots n g dp w p _ hdisc, sub_self, zero_mul])

/-- General-EOS right fast acoustic eigenvector equation `A_{n̄} r_+ = λ_+ r_+`. -/
theorem fluxJacobianMatrix_mulVec_rightEigVecPlus (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hden : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p) :
    fluxJacobianMatrix n g dp w p *ᵥ rightEigVecPlus n T g dp w p =
      eigenvaluePlus n g dp w p • rightEigVecPlus n T g dp w p := by
  rw [rightEigVecPlus_def]; dsimp only; rw [alphaAcousticPlus_apply]
  exact fluxJacobianMatrix_mulVec_acoustic hT g dp w p _ hden
    (by rw [charQuadratic_eq_mul_roots n g dp w p _ hdisc, sub_self, mul_zero])

private noncomputable def frameCombo (T : Matrix (Fin d) (Fin d) ℝ) (c0 : ℝ) (ct : Fin d → ℝ)
    (ce : ℝ) : Fin (d + 1) → ℝ := c0 • extFrameVec T 0 +
  (∑ k ∈ Finset.univ.erase (0 : Fin d), ct k • extFrameVec T k) + ce • energyBasisVec d

private lemma dotProduct_extFrameVec (hT : IsAdaptedOrthonormalFrame n T) (i j : Fin d) :
    extFrameVec T i ⬝ᵥ extFrameVec T j = if i = j then 1 else 0 := by
  rw [dotProduct, Fin.sum_univ_castSucc]; simp only [extFrameVec_apply, Fin.lastCases_castSucc,
    Fin.lastCases_last, mul_zero, add_zero]
  simpa only [inner_euclidean_eq_sum, frameVec_apply] using hT.inner_frameVec i j

private lemma dotProduct_frameCombo (hT : IsAdaptedOrthonormalFrame n T)
    (a0 : ℝ) (atf : Fin d → ℝ) (ae : ℝ) (b0 : ℝ) (btf : Fin d → ℝ) (be : ℝ) :
    frameCombo T a0 atf ae ⬝ᵥ frameCombo T b0 btf be =
      a0 * b0 + (∑ k ∈ Finset.univ.erase (0 : Fin d), atf k * btf k) + ae * be := by
  have he1 : ∀ i : Fin d, extFrameVec T i ⬝ᵥ energyBasisVec d = 0 := fun i ↦ by
    rw [dotProduct, Fin.sum_univ_castSucc]; simp
  have he2 : ∀ j : Fin d, energyBasisVec d ⬝ᵥ extFrameVec T j = 0 := fun j ↦ by
    rw [dotProduct, Fin.sum_univ_castSucc]; simp
  have he3 : energyBasisVec d ⬝ᵥ energyBasisVec d = 1 := by
    rw [dotProduct, Fin.sum_univ_castSucc]; simp
  dsimp only [frameCombo]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sum_dotProduct,
    dotProduct_sum, smul_eq_mul, dotProduct_extFrameVec hT, he1, he2, he3, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  rw [Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx],
    show (∑ x ∈ Finset.univ.erase (0 : Fin d), btf x * ((a0 * if 0 = x then 1 else 0) +
        ∑ y ∈ Finset.univ.erase (0 : Fin d), atf y * if y = x then 1 else 0)) =
      ∑ k ∈ Finset.univ.erase (0 : Fin d), atf k * btf k from Finset.sum_congr rfl fun x hx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hx), mul_zero,
        zero_add, Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hyx; simp [hyx]
      · intro hx'; exact absurd hx hx']; ring

/-- Biorthogonality `L_{n̄} R_{n̄} = I` for general EOS whenever `D ≠ 0`. -/
theorem leftEigMatrix_mul_rightEigMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hD : eigDetD n T g dp w p ≠ 0) :
    leftEigMatrix n T g dp w p * rightEigMatrix n T g dp w p = 1 := by
  set αs := alphaShear n T g dp w p; set αp := alphaAcousticPlus n g dp w p
  set αm := alphaAcousticMinus n g dp w p; set l0 := eigenvalueZero n w p
  set lp := eigenvaluePlus n g dp w p; set lm := eigenvalueMinus n g dp w p
  set wt : Fin d → ℝ := fun k ↦ inner ℝ (frameVec T k) (conservedMomentum w)
  set S := eigSumS n T g dp w p; set βc := eigBeta n g dp w p; set D := eigDetD n T g dp w p
  have hD_def : D = (lm + αm * l0 * S) * (1 + αp * S) - (lp + αp * l0 * S) * (1 + αm * S) := by
    dsimp only [D]; rw [eigDetD_apply]
  have hD_lin : D = lm - lp + βc * S := eigDetD_eq_sub_add_mul n T g dp w p
  have hβ_def : βc = αp * (lm - l0) + αm * (l0 - lp) := by dsimp only [βc]; rw [eigBeta_apply]
  have hite : ∀ (j : Fin d), j ≠ 0 → ∀ f : Fin d → ℝ,
      (∑ k ∈ Finset.univ.erase (0 : Fin d), f k * if k = j then 1 else 0) = f j := fun j hj f ↦ by
    rw [Finset.sum_eq_single j]; · simp only [↓reduceIte, mul_one]
    · intro k _ hkj; simp only [hkj, ↓reduceIte, mul_zero]
    · intro hj'; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hj'
  have hrp : rightEigVecPlus n T g dp w p = frameCombo T lp (fun k ↦ αp * wt k) 1 := by
    ext γ; rw [rightEigVecPlus_apply]; dsimp only [frameCombo, lp, αp, wt]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul,
      Finset.mul_sum, mul_assoc]
  have hrm : rightEigVecMinus n T g dp w p = frameCombo T lm (fun k ↦ αm * wt k) 1 := by
    ext γ; rw [rightEigVecMinus_apply]; dsimp only [frameCombo, lm, αm, wt]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul,
      Finset.mul_sum, mul_assoc]
  have hr0 : ∀ j : Fin d, j ≠ 0 → rightEigVecZero n T g dp w p j =
      frameCombo T (-αs j * l0) (fun k ↦ if k = j then 1 else 0) (-αs j) := fun j hj ↦ by
    ext γ; rw [rightEigVecZero_apply]; dsimp only [frameCombo, αs, l0]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have h := hite j hj (fun k ↦ extFrameVec T k γ)
    simp only [mul_comm (extFrameVec T _ γ)] at h; rw [h]; ring
  have hlp : leftEigVecPlus n T g dp w p =
      (-1 / D) • frameCombo T (1 + αm * S) (fun k ↦ αs k * (l0 - lm)) (-(αm * l0 * S + lm)) := by
    ext γ; rw [leftEigVecPlus_apply]; dsimp only [frameCombo, D, αm, S, αs, l0, lm]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
  have hlm : leftEigVecMinus n T g dp w p =
      (1 / D) • frameCombo T (1 + αp * S) (fun k ↦ αs k * (l0 - lp)) (-(αp * l0 * S + lp)) := by
    ext γ; rw [leftEigVecMinus_apply]; dsimp only [frameCombo, D, αp, S, αs, l0, lp]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
  have hl0 : ∀ i : Fin d, leftEigVecZero n T g dp w p i = (1 / D) • frameCombo T (wt i * (αp - αm))
      (fun k ↦ D * (if i = k then 1 else 0) - αs k * wt i * βc)
      (-(wt i * (αp * lm - αm * lp))) := fun i ↦ by
    ext γ; rw [leftEigVecZero_apply]; dsimp only [frameCombo, D, wt, αp, αm, αs, βc, lm, lp]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
  have hsum_ac : ∀ c a : ℝ, (∑ k ∈ Finset.univ.erase (0 : Fin d), αs k * c * (a * wt k)) =
      c * a * S := fun c a ↦ by
    dsimp only [S]; rw [eigSumS_apply, Finset.mul_sum]; dsimp only [αs, wt]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_sh : ∀ (i : Fin d), i ≠ 0 → ∀ a : ℝ, (∑ k ∈ Finset.univ.erase (0 : Fin d),
      (D * (if i = k then 1 else 0) - αs k * wt i * βc) * (a * wt k)) =
      D * a * wt i - wt i * βc * a * S := fun i hi a ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_eq_single i]; · simp only [↓reduceIte, mul_one]; ring
      · intro k _ hki; simp only [Ne.symm hki, ↓reduceIte, mul_zero, zero_mul]
      · intro hi'; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hi'
    · dsimp only [S]; rw [eigSumS_apply, Finset.mul_sum]; dsimp only [αs, wt]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  ext α β; rw [Matrix.mul_apply, Matrix.one_apply]
  change (fun γ ↦ leftEigMatrix n T g dp w p α γ) ⬝ᵥ (fun γ ↦ rightEigMatrix n T g dp w p γ β) = _
  refine Fin.lastCases ?_ (fun i ↦ ?_) α <;> refine Fin.lastCases ?_ (fun j ↦ ?_) β
  · simp only [leftEigMatrix_apply, rightEigMatrix_apply, Fin.lastCases_last, ↓reduceIte, hlp, hrp,
      smul_dotProduct, dotProduct_frameCombo hT, smul_eq_mul, hsum_ac]
    field_simp [hD]; rw [hD_def]; ring
  · simp only [leftEigMatrix_apply, rightEigMatrix_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, hlp, hrm, smul_dotProduct, dotProduct_frameCombo hT, smul_eq_mul,
        hsum_ac]; ring
    · simp only [hj, ↓reduceIte, hlp, hr0 j hj, smul_dotProduct, dotProduct_frameCombo hT,
        smul_eq_mul, hite j hj]; ring
  · simp only [leftEigMatrix_apply, rightEigMatrix_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Fin.castSucc_ne_last i, ↓reduceIte]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, hlm, hrp, smul_dotProduct, dotProduct_frameCombo hT, smul_eq_mul,
        hsum_ac]; ring
    · simp only [hi, ↓reduceIte, hl0 i, hrp, smul_dotProduct, dotProduct_frameCombo hT,
        smul_eq_mul, hsum_sh i hi]; rw [hD_lin]; ring
  · simp only [leftEigMatrix_apply, rightEigMatrix_apply, Fin.lastCases_castSucc, Fin.castSucc_inj]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp only [hi, hj, ↓reduceIte, hlm, hrm, smul_dotProduct, dotProduct_frameCombo hT,
        smul_eq_mul, hsum_ac]; field_simp [hD]; rw [hD_def]; ring
    · simp only [hi, hj, Ne.symm hj, ↓reduceIte, hlm, hr0 j hj, smul_dotProduct,
        dotProduct_frameCombo hT, smul_eq_mul, hite j hj]; ring
    · simp only [hi, hj, ↓reduceIte, hl0 i, hrm, smul_dotProduct, dotProduct_frameCombo hT,
        smul_eq_mul, hsum_sh i hi]; rw [hD_lin]; ring
    · simp only [hi, hj, ↓reduceIte, hl0 i, hr0 j hj, smul_dotProduct, dotProduct_frameCombo hT,
        smul_eq_mul, hite j hj, hβ_def]; split_ifs <;> (field_simp [hD]; ring)

/-- Reverse biorthogonality `R_{n̄} L_{n̄} = I` for general EOS whenever `D ≠ 0`. -/
theorem rightEigMatrix_mul_leftEigMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hD : eigDetD n T g dp w p ≠ 0) :
    rightEigMatrix n T g dp w p * leftEigMatrix n T g dp w p = 1 :=
  mul_eq_one_comm.mp (leftEigMatrix_mul_rightEigMatrix hT g dp w p hD)

/-- Regularity (`IsUnit`) of `R_{n̄}` whenever `D ≠ 0`. -/
theorem isUnit_rightEigMatrix (hT : IsAdaptedOrthonormalFrame n T) (g : EuclideanSpace ℝ (Fin d))
    (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) (hD : eigDetD n T g dp w p ≠ 0) :
    IsUnit (rightEigMatrix n T g dp w p) :=
  ⟨⟨rightEigMatrix n T g dp w p, leftEigMatrix n T g dp w p,
    rightEigMatrix_mul_leftEigMatrix hT g dp w p hD,
    leftEigMatrix_mul_rightEigMatrix hT g dp w p hD⟩, rfl⟩

/-- Matrix right-eigenvector relation `A_{n̄} R_{n̄} = R_{n̄} Λ_{n̄}` for general EOS. -/
theorem fluxJacobianMatrix_mul_rightEigMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p) :
    fluxJacobianMatrix n g dp w p * rightEigMatrix n T g dp w p =
      rightEigMatrix n T g dp w p * eigDiagMatrix n g dp w p := by
  ext α β; rw [eigDiagMatrix_def]; dsimp only; rw [Matrix.mul_diagonal]
  change (fluxJacobianMatrix n g dp w p *ᵥ fun γ ↦ rightEigMatrix n T g dp w p γ β) α = _
  refine Fin.lastCases ?_ (fun j ↦ ?_) β
  · simp only [rightEigMatrix_apply, Fin.lastCases_last]
    rw [congrFun (fluxJacobianMatrix_mulVec_rightEigVecPlus hT g dp w p hac hdisc) α,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  · by_cases hj : j = 0
    · subst hj; simp only [rightEigMatrix_apply, Fin.lastCases_castSucc, ↓reduceIte]
      rw [congrFun (fluxJacobianMatrix_mulVec_rightEigVecMinus hT g dp w p hac hdisc) α,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp only [rightEigMatrix_apply, Fin.lastCases_castSucc, hj, ↓reduceIte]
      rw [congrFun (fluxJacobianMatrix_mulVec_rightEigVecZero hT g dp w p hj hshear) α,
        Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Repaired general-EOS similarity diagonalization `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}`. -/
theorem leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) : leftEigMatrix n T g dp w p * fluxJacobianMatrix n g dp w p *
      rightEigMatrix n T g dp w p = eigDiagMatrix n g dp w p := by
  rw [Matrix.mul_assoc, fluxJacobianMatrix_mul_rightEigMatrix hT g dp w p hshear hac hdisc,
    ← Matrix.mul_assoc, leftEigMatrix_mul_rightEigMatrix hT g dp w p hD, Matrix.one_mul]

/-- Spectral reconstruction `R_{n̄} Λ_{n̄} L_{n̄} = A_{n̄}` for general EOS. -/
theorem rightEigMatrix_mul_eigDiagMatrix_mul_leftEigMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) : rightEigMatrix n T g dp w p * eigDiagMatrix n g dp w p *
      leftEigMatrix n T g dp w p = fluxJacobianMatrix n g dp w p := by
  rw [← fluxJacobianMatrix_mul_rightEigMatrix hT g dp w p hshear hac hdisc,
    Matrix.mul_assoc, rightEigMatrix_mul_leftEigMatrix hT g dp w p hD, Matrix.mul_one]

/-- Matrix left-eigenvector relation `L_{n̄} A_{n̄} = Λ_{n̄} L_{n̄}` for general EOS. -/
theorem leftEigMatrix_mul_fluxJacobianMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) :
    leftEigMatrix n T g dp w p * fluxJacobianMatrix n g dp w p =
      eigDiagMatrix n g dp w p * leftEigMatrix n T g dp w p := by
  calc leftEigMatrix n T g dp w p * fluxJacobianMatrix n g dp w p
      = leftEigMatrix n T g dp w p * fluxJacobianMatrix n g dp w p *
          (rightEigMatrix n T g dp w p * leftEigMatrix n T g dp w p) := by
          rw [rightEigMatrix_mul_leftEigMatrix hT g dp w p hD, Matrix.mul_one]
    _ = (leftEigMatrix n T g dp w p * fluxJacobianMatrix n g dp w p * rightEigMatrix n T g dp w p) *
          leftEigMatrix n T g dp w p := by simp only [Matrix.mul_assoc]
    _ = eigDiagMatrix n g dp w p * leftEigMatrix n T g dp w p := by
          rw [leftEigMatrix_mul_fluxJacobianMatrix_mul_rightEigMatrix
            hT g dp w p hshear hac hdisc hD]

/-- General-EOS left shear eigenvector equation `(l_0^i)ᵀ A_{n̄} = λ_0 (l_0^i)ᵀ` for `i ≠ 0`. -/
theorem vecMul_leftEigVecZero_fluxJacobianMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ) {i : Fin d} (hi : i ≠ 0)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) :
    Matrix.vecMul (leftEigVecZero n T g dp w p i) (fluxJacobianMatrix n g dp w p) =
      eigenvalueZero n w p • leftEigVecZero n T g dp w p i := by
  ext β; have h := congrFun (congrFun
    (leftEigMatrix_mul_fluxJacobianMatrix hT g dp w p hshear hac hdisc hD) i.castSucc) β
  rw [eigDiagMatrix_def] at h; dsimp only at h; rw [Matrix.diagonal_mul, Matrix.mul_apply] at h
  simp only [leftEigMatrix_apply, Fin.lastCases_castSucc, hi, ↓reduceIte] at h
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using h

/-- General-EOS left slow acoustic eigenvector equation `l_-ᵀ A_{n̄} = λ_- l_-ᵀ`. -/
theorem vecMul_leftEigVecMinus_fluxJacobianMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) :
    Matrix.vecMul (leftEigVecMinus n T g dp w p) (fluxJacobianMatrix n g dp w p) =
      eigenvalueMinus n g dp w p • leftEigVecMinus n T g dp w p := by
  ext β; have h := congrFun (congrFun
    (leftEigMatrix_mul_fluxJacobianMatrix hT g dp w p hshear hac hdisc hD) (0 : Fin d).castSucc) β
  rw [eigDiagMatrix_def] at h; dsimp only at h; rw [Matrix.diagonal_mul, Matrix.mul_apply] at h
  simp only [leftEigMatrix_apply, Fin.lastCases_castSucc, ↓reduceIte] at h
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using h

/-- General-EOS left fast acoustic eigenvector equation `l_+ᵀ A_{n̄} = λ_+ l_+ᵀ`. -/
theorem vecMul_leftEigVecPlus_fluxJacobianMatrix (hT : IsAdaptedOrthonormalFrame n T)
    (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)
    (hshear : dp + eigenvalueZero n w p * inner ℝ n g ≠ 0)
    (hac : (conservedEnergy w + p) ^ 2 ≠ inner ℝ n (conservedMomentum w) ^ 2)
    (hdisc : 0 ≤ (charPolyCoeffP n g w p / 2) ^ 2 - charPolyCoeffQ n g dp w p)
    (hD : eigDetD n T g dp w p ≠ 0) :
    Matrix.vecMul (leftEigVecPlus n T g dp w p) (fluxJacobianMatrix n g dp w p) =
      eigenvaluePlus n g dp w p • leftEigVecPlus n T g dp w p := by
  ext β; have h := congrFun (congrFun
    (leftEigMatrix_mul_fluxJacobianMatrix hT g dp w p hshear hac hdisc hD) (Fin.last d)) β
  rw [eigDiagMatrix_def] at h; dsimp only at h; rw [Matrix.diagonal_mul, Matrix.mul_apply] at h
  simp only [leftEigMatrix_apply, Fin.lastCases_last] at h
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using h

end GeneralTheorems

end Papers.arxiv_2402_12857
