module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.KippenhahnGeneratingPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Normal

/-!
# General Primal Kippenhahn Curve `C(A)`

Development of the smooth dual locus `kippenhahnSmoothDual` and primal Kippenhahn curve
$C(A) = \overline{C_{\mathrm{sm}}(A)}$ for general complex square matrices $A \in M_n(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_2410_03744.kippenhahnSmoothDual`, `Papers.arxiv_2410_03744.kippenhahnCurve`:
  smooth dual points of $F_A = 0$ and their closure $C(A)$.
- `Papers.arxiv_2410_03744.kippenhahnSmoothDual_conj_unitary`,
  `Papers.arxiv_2410_03744.kippenhahnCurve_conj_unitary`:
  unitary invariance of $C_{\mathrm{sm}}(A)$ and $C(A)$.
- `Papers.arxiv_2410_03744.kippenhahn_pderiv_of_diagonal_pencil`,
  `Papers.arxiv_2410_03744.kippenhahnSmoothDual_subset_numericalRange`,
  `Papers.arxiv_2410_03744.kippenhahnCurve_subset_numericalRange`,
  `Papers.arxiv_2410_03744.isCompact_kippenhahnCurve`:
  diagonal-pencil derivative formulas, inclusion $C(A) \subseteq W(A)$, and compactness.
- `Papers.arxiv_2410_03744.kippenhahnSmoothDual_diagonal_of_injective`,
  `Papers.arxiv_2410_03744.kippenhahnCurve_diagonal_of_injective`,
  `Papers.arxiv_2410_03744.kippenhahnCurve_eq_range_of_isStarNormal`:
  exact spectrum characterization for diagonal and normal matrices with simple eigenvalues.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Filter
open scoped InnerProductSpace Topology

section PrimalKippenhahnGeneral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Smooth dual points of the Kippenhahn curve $F_A(u, v, w) = 0$: points $z \in \mathbb{C}$
dual to smooth tangent lines $(u, v, w)$ with $\partial_w F_A(u, v, w) \ne 0$. -/
def kippenhahnSmoothDual (A : Matrix n n ℂ) : Set ℂ :=
  {z : ℂ | ∃ u v w : ℝ, homogeneousKippenhahnPolyEval A u v w = 0 ∧
    MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) ≠ 0 ∧
    z.re * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) ∧
    z.im * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A))}

/-- Definitional expansion of `kippenhahnSmoothDual`. -/
theorem kippenhahnSmoothDual_def (A : Matrix n n ℂ) :
    kippenhahnSmoothDual A =
      {z : ℂ | ∃ u v w : ℝ, homogeneousKippenhahnPolyEval A u v w = 0 ∧
        MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) ≠ 0 ∧
        z.re * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
          MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) ∧
        z.im * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
          MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A))} :=
  by rfl

@[simp]
theorem mem_kippenhahnSmoothDual_iff {A : Matrix n n ℂ} {z : ℂ} :
    z ∈ kippenhahnSmoothDual A ↔
      ∃ u v w : ℝ, homogeneousKippenhahnPolyEval A u v w = 0 ∧
        MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) ≠ 0 ∧
        z.re * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
          MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) ∧
        z.im * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
          MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) :=
  by rfl

/-- Primal Kippenhahn curve $C(A) = \overline{C_{\mathrm{sm}}(A)}$ of a complex square matrix.
Note that `closure (kippenhahnSmoothDual A)` agrees with the classical reduced Kippenhahn curve
$C(A)$ whenever the generating polynomial $F_A$ is squarefree (for instance, when $A$ has simple
spectrum), whereas repeated factors of $F_A$ have identically vanishing gradient and are therefore
omitted from `kippenhahnSmoothDual A`. -/
def kippenhahnCurve (A : Matrix n n ℂ) : Set ℂ := closure (kippenhahnSmoothDual A)

/-- Definitional expansion of `kippenhahnCurve`. -/
theorem kippenhahnCurve_def (A : Matrix n n ℂ) :
    kippenhahnCurve A = closure (kippenhahnSmoothDual A) := by rfl

/-- Unitary similarity preserves `kippenhahnSmoothDual`. -/
theorem kippenhahnSmoothDual_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    kippenhahnSmoothDual (Uᴴ * A * U) = kippenhahnSmoothDual A := by
  ext z
  simp only [mem_kippenhahnSmoothDual_iff, homogeneousKippenhahnPoly_conj_unitary hU A,
    homogeneousKippenhahnPolyEval_conj_unitary hU A]

/-- Unitary similarity preserves `kippenhahnCurve`. -/
theorem kippenhahnCurve_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    kippenhahnCurve (Uᴴ * A * U) = kippenhahnCurve A := by
  rw [kippenhahnCurve_def, kippenhahnCurve_def, kippenhahnSmoothDual_conj_unitary hU]

omit [Fintype n] [DecidableEq n] in
private lemma realPartMatrix_diag_entry (A : Matrix n n ℂ) (i : n) :
    realPartMatrix A i i = ((A i i).re : ℂ) := by
  rw [realPartMatrix_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul,
    RCLike.star_def, Complex.add_conj]
  push_cast; ring

omit [Fintype n] [DecidableEq n] in
private lemma imagPartMatrix_diag_entry (A : Matrix n n ℂ) (i : n) :
    imagPartMatrix A i i = ((A i i).im : ℂ) := by
  rw [imagPartMatrix_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
    RCLike.star_def, Complex.sub_conj]
  push_cast; field_simp [Complex.I_ne_zero]

private lemma hasDerivAt_finset_prod_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [Finset.prod_insert ha])).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [ha])]; ring

private lemma hasDerivAt_det_diagonal_add_smul (d : n → ℝ) (H : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ ↦ (Matrix.diagonal (fun i ↦ (d i : ℂ)) + (t : ℂ) • H).det)
      (∑ i : n, H i i * ∏ j ∈ Finset.univ.erase i, (d j : ℂ)) 0 := by
  have hofReal0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp)
  have hterm (σ : Equiv.Perm n) :
      HasDerivAt (fun t : ℝ ↦ (Equiv.Perm.sign σ : ℂ) *
          ∏ i : n, (Matrix.diagonal (fun i ↦ (d i : ℂ)) + (t : ℂ) • H) (σ i) i)
        (if σ = 1 then ∑ i : n, H i i * ∏ j ∈ Finset.univ.erase i, (d j : ℂ) else 0) 0 := by
    have hfac (i : n) : HasDerivAt
        (fun t : ℝ ↦ (Matrix.diagonal (fun j ↦ (d j : ℂ)) + (t : ℂ) • H) (σ i) i)
        (H (σ i) i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Matrix.diagonal (fun j ↦ (d j : ℂ)) (σ i) i +
          (t : ℂ) * H (σ i) i) (H (σ i) i) 0 := by
        simpa using (hofReal0.mul_const (H (σ i) i)).const_add
          (Matrix.diagonal (fun j ↦ (d j : ℂ)) (σ i) i)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    have hprod := (hasDerivAt_finset_prod_complex Finset.univ fun i _ ↦ hfac i).const_mul
      (Equiv.Perm.sign σ : ℂ)
    refine hprod.congr_deriv ?_
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq, ↓reduceIte, Matrix.add_apply, Complex.ofReal_zero, zero_smul, Matrix.zero_apply,
        add_zero, Matrix.diagonal_apply_eq]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      have hne : ∃ i₁ : n, σ i₁ ≠ i₁ := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i₁, hi₁⟩ := hne
      let i₂ : n := σ i₁
      have hi12 : i₁ ≠ i₂ := hi₁.symm
      have hi₂ : σ i₂ ≠ i₂ := fun h ↦ hi₁ (σ.injective h)
      have hsum0 : ∑ i : n, (∏ j ∈ Finset.univ.erase i,
          Matrix.diagonal (fun k ↦ (d k : ℂ)) (σ j) j) * H (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hzero : ∏ j ∈ Finset.univ.erase i,
            Matrix.diagonal (fun k ↦ (d k : ℂ)) (σ j) j = 0 := by
          by_cases h1 : i₁ = i
          · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h1 ▸ hi12.symm, Finset.mem_univ _⟩) ?_
            exact Matrix.diagonal_apply_ne _ hi₂
          · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) ?_
            exact Matrix.diagonal_apply_ne _ hi₁
        rw [hzero, zero_mul]
      simp only [Complex.ofReal_zero, zero_smul, add_zero, hsum0, mul_zero]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Equiv.Perm n))) fun σ _ ↦ hterm σ
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [Matrix.det_apply']
  · simp

/-- Partial derivatives of `homogeneousKippenhahnPoly B` at a point `(u, v, w)` where the
Kippenhahn pencil is diagonal with real diagonal entries `d`. -/
theorem kippenhahn_pderiv_of_diagonal_pencil (B : Matrix n n ℂ) (u v w : ℝ) (d : n → ℝ)
    (hdiag : (u : ℂ) • realPartMatrix B + (v : ℂ) • imagPartMatrix B +
      (w : ℂ) • (1 : Matrix n n ℂ) = Matrix.diagonal (fun i ↦ (d i : ℂ))) :
    MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly B)) =
      ∑ i : n, (B i i).re * ∏ j ∈ Finset.univ.erase i, d j ∧
    MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly B)) =
      ∑ i : n, (B i i).im * ∏ j ∈ Finset.univ.erase i, d j ∧
    MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly B)) =
      ∑ i : n, ∏ j ∈ Finset.univ.erase i, d j := by
  have hofReal {f : ℝ → ℝ} {a : ℝ} {c : ℂ} (hf : HasDerivAt f a 0)
      (hc : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) c 0) : (a : ℂ) = c :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hf).congr_deriv (by simp)).unique hc
  refine ⟨?_, ?_, ?_⟩
  · have hadd : HasDerivAt (fun t : ℝ ↦ u + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add u
    have h1 : HasDerivAt (fun t : ℝ ↦ homogeneousKippenhahnPolyEval B (u + t) v w)
        (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly B))) 0 := by
      have hc := (show HasDerivAt (fun u' ↦ homogeneousKippenhahnPolyEval B u' v w)
          (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly B)))
          (u + 0) by
            simpa [add_zero] using hasDerivAt_homogeneousKippenhahnPolyEval_u B u v w).comp 0 hadd
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((homogeneousKippenhahnPolyEval B (u + t) v w : ℝ) : ℂ))
        (∑ i : n, realPartMatrix B i i * ∏ j ∈ Finset.univ.erase i, (d j : ℂ)) 0 := by
      refine (hasDerivAt_det_diagonal_add_smul d (realPartMatrix B)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [ofReal_homogeneousKippenhahnPolyEval, ← hdiag]; congr 1
      push_cast; rw [add_smul]; abel
    apply Complex.ofReal_injective; rw [hofReal h1 h2]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [realPartMatrix_diag_entry]
  · have hadd : HasDerivAt (fun t : ℝ ↦ v + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add v
    have h1 : HasDerivAt (fun t : ℝ ↦ homogeneousKippenhahnPolyEval B u (v + t) w)
        (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly B))) 0 := by
      have hc := (show HasDerivAt (fun v' ↦ homogeneousKippenhahnPolyEval B u v' w)
          (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly B)))
          (v + 0) by
            simpa [add_zero] using hasDerivAt_homogeneousKippenhahnPolyEval_v B u v w).comp 0 hadd
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((homogeneousKippenhahnPolyEval B u (v + t) w : ℝ) : ℂ))
        (∑ i : n, imagPartMatrix B i i * ∏ j ∈ Finset.univ.erase i, (d j : ℂ)) 0 := by
      refine (hasDerivAt_det_diagonal_add_smul d (imagPartMatrix B)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [ofReal_homogeneousKippenhahnPolyEval, ← hdiag]; congr 1
      push_cast; rw [add_smul]; abel
    apply Complex.ofReal_injective; rw [hofReal h1 h2]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [imagPartMatrix_diag_entry]
  · have hadd : HasDerivAt (fun t : ℝ ↦ w + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add w
    have h1 : HasDerivAt (fun t : ℝ ↦ homogeneousKippenhahnPolyEval B u v (w + t))
        (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly B))) 0 := by
      have hc := (show HasDerivAt (fun w' ↦ homogeneousKippenhahnPolyEval B u v w')
          (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly B)))
          (w + 0) by
            simpa [add_zero] using hasDerivAt_homogeneousKippenhahnPolyEval_w B u v w).comp 0 hadd
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((homogeneousKippenhahnPolyEval B u v (w + t) : ℝ) : ℂ))
        (∑ i : n, (1 : Matrix n n ℂ) i i * ∏ j ∈ Finset.univ.erase i, (d j : ℂ)) 0 := by
      refine (hasDerivAt_det_diagonal_add_smul d (1 : Matrix n n ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [ofReal_homogeneousKippenhahnPolyEval, ← hdiag]; congr 1
      push_cast; rw [add_smul]; abel
    apply Complex.ofReal_injective; rw [hofReal h1 h2]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Every smooth dual point of $F_A = 0$ lies in the numerical range $W(A)$. -/
theorem kippenhahnSmoothDual_subset_numericalRange (A : Matrix n n ℂ) :
    kippenhahnSmoothDual A ⊆ A.numericalRange := by
  rintro z ⟨u, v, w, h0, hdw, hre, him⟩
  let M : Matrix n n ℂ :=
    (u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A + (w : ℂ) • 1
  have hM : M.IsHermitian := isHermitian_kippenhahnPencil A u v w
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := SetLike.coe_mem _
  let B : Matrix n n ℂ := Uᴴ * A * U
  have hdiag : (u : ℂ) • realPartMatrix B + (v : ℂ) • imagPartMatrix B +
      (w : ℂ) • (1 : Matrix n n ℂ) = Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
    have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hconj : Uᴴ * M * U = Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) := by
      simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        hM.conjStarAlgAut_star_eigenvectorUnitary
    have hr : realPartMatrix B = Uᴴ * realPartMatrix A * U := by
      simpa [B, star_eq_conjTranspose] using realPartMatrix_conj_mul_mul U A
    have hi : imagPartMatrix B = Uᴴ * imagPartMatrix A * U := by
      simpa [B, star_eq_conjTranspose] using imagPartMatrix_conj_mul_mul U A
    rw [← hconj, hr, hi]
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  have hdet0 : ∏ i : n, hM.eigenvalues i = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.ofReal_zero, ← Matrix.det_diagonal, ← hdiag,
      ← ofReal_homogeneousKippenhahnPolyEval,
      homogeneousKippenhahnPolyEval_conj_unitary hU, h0, Complex.ofReal_zero]
  obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hdet0
  obtain ⟨hdu, hdv, hdw'⟩ := kippenhahn_pderiv_of_diagonal_pencil B u v w hM.eigenvalues hdiag
  rw [homogeneousKippenhahnPoly_conj_unitary hU] at hdu hdv hdw'
  have herase (i : n) (hi : i ≠ k) : ∏ j ∈ Finset.univ.erase i, hM.eigenvalues j = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ k⟩) hk0
  have hdw_eq : MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      ∏ j ∈ Finset.univ.erase k, hM.eigenvalues j := by
    rw [hdw', Finset.sum_eq_single k (fun i _ hi ↦ herase i hi) (by simp)]
  have hdu_eq : MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) =
      (B k k).re *
        MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) := by
    rw [hdu, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp), hdw_eq]
  have hdv_eq : MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) =
      (B k k).im *
        MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) := by
    rw [hdv, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp), hdw_eq]
  have hz_eq : z = B k k := Complex.ext
    (mul_right_cancel₀ hdw (hre.trans hdu_eq)) (mul_right_cancel₀ hdw (him.trans hdv_eq))
  rw [hz_eq, ← Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A]
  exact Matrix.diag_mem_numericalRange B k

/-- The primal Kippenhahn curve $C(A)$ is contained in the numerical range $W(A)$. -/
theorem kippenhahnCurve_subset_numericalRange (A : Matrix n n ℂ) :
    kippenhahnCurve A ⊆ A.numericalRange :=
  closure_minimal (kippenhahnSmoothDual_subset_numericalRange A)
    A.isCompact_numericalRange.isClosed

/-- The primal Kippenhahn curve $C(A)$ is compact. -/
theorem isCompact_kippenhahnCurve (A : Matrix n n ℂ) : IsCompact (kippenhahnCurve A) :=
  A.isCompact_numericalRange.of_isClosed_subset isClosed_closure
    (kippenhahnCurve_subset_numericalRange A)

omit [Fintype n] in
private lemma pencil_diagonal (d : n → ℂ) (u v w : ℝ) :
    (u : ℂ) • realPartMatrix (Matrix.diagonal d) + (v : ℂ) • imagPartMatrix (Matrix.diagonal d) +
      (w : ℂ) • (1 : Matrix n n ℂ) =
      Matrix.diagonal (fun i ↦ ((u * (d i).re + v * (d i).im + w : ℝ) : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      smul_eq_mul, realPartMatrix_diag_entry, imagPartMatrix_diag_entry]
    push_cast; ring
  · simp [realPartMatrix_def, imagPartMatrix_def, hij]

/-- For a diagonal matrix with distinct entries, `kippenhahnSmoothDual (diagonal d) = range d`. -/
theorem kippenhahnSmoothDual_diagonal_of_injective {d : n → ℂ} (hd : Function.Injective d) :
    kippenhahnSmoothDual (Matrix.diagonal d) = Set.range d := by
  ext z; constructor
  · rintro ⟨u, v, w, h0, hdw, hre, him⟩
    let μ : n → ℝ := fun i ↦ u * (d i).re + v * (d i).im + w
    have hdiag := pencil_diagonal d u v w
    have hdet0 : ∏ i : n, μ i = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_prod, Complex.ofReal_zero, ← Matrix.det_diagonal, ← hdiag,
        ← ofReal_homogeneousKippenhahnPolyEval, h0, Complex.ofReal_zero]
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hdet0
    obtain ⟨hdu, hdv, hdw'⟩ :=
      kippenhahn_pderiv_of_diagonal_pencil (Matrix.diagonal d) u v w μ hdiag
    have herase (i : n) (hi : i ≠ k) : ∏ j ∈ Finset.univ.erase i, μ j = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ k⟩) hk0
    have hdw_eq : MvPolynomial.eval ![u, v, w]
        (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly (Matrix.diagonal d))) =
        ∏ j ∈ Finset.univ.erase k, μ j := by
      rw [hdw', Finset.sum_eq_single k (fun i _ hi ↦ herase i hi) (by simp)]
    have hdu_eq : MvPolynomial.eval ![u, v, w]
        (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly (Matrix.diagonal d))) =
        (d k).re * MvPolynomial.eval ![u, v, w]
          (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly (Matrix.diagonal d))) := by
      rw [hdu, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp),
        Matrix.diagonal_apply_eq, hdw_eq]
    have hdv_eq : MvPolynomial.eval ![u, v, w]
        (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly (Matrix.diagonal d))) =
        (d k).im * MvPolynomial.eval ![u, v, w]
          (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly (Matrix.diagonal d))) := by
      rw [hdv, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp),
        Matrix.diagonal_apply_eq, hdw_eq]
    exact ⟨k, Complex.ext (mul_right_cancel₀ hdw (hre.trans hdu_eq)).symm
      (mul_right_cancel₀ hdw (him.trans hdv_eq)).symm⟩
  · rintro ⟨k, rfl⟩
    let bad : Finset ℝ := Finset.univ.image
      fun j : n ↦ -((d j).re - (d k).re) / ((d j).im - (d k).im)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    let u : ℝ := 1
    let v : ℝ := t
    let w : ℝ := -((d k).re + t * (d k).im)
    let μ : n → ℝ := fun i ↦ u * (d i).re + v * (d i).im + w
    have hμk : μ k = 0 := by simp only [μ, u, v, w]; ring
    have hμ_ne (j : n) (hjk : j ≠ k) : μ j ≠ 0 := by
      intro hj0
      have heq : ((d j).re - (d k).re) + t * ((d j).im - (d k).im) = 0 := by
        simp only [μ, u, v, w] at hj0; linarith
      by_cases him : (d j).im - (d k).im = 0
      · have hre : (d j).re - (d k).re = 0 := by rw [him, mul_zero, add_zero] at heq; exact heq
        exact hjk (hd (Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him)))
      · apply ht
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        field_simp [him]; linarith
    have hdiag := pencil_diagonal d u v w
    obtain ⟨hdu, hdv, hdw'⟩ :=
      kippenhahn_pderiv_of_diagonal_pencil (Matrix.diagonal d) u v w μ hdiag
    have herase (i : n) (hi : i ≠ k) : ∏ j ∈ Finset.univ.erase i, μ j = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ k⟩) hμk
    have hdw_eq : MvPolynomial.eval ![u, v, w]
        (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly (Matrix.diagonal d))) =
        ∏ j ∈ Finset.univ.erase k, μ j := by
      rw [hdw', Finset.sum_eq_single k (fun i _ hi ↦ herase i hi) (by simp)]
    refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
    · apply Complex.ofReal_injective
      rw [ofReal_homogeneousKippenhahnPolyEval, hdiag, Matrix.det_diagonal, ← Complex.ofReal_prod,
        Complex.ofReal_zero]
      exact congrArg Complex.ofReal (Finset.prod_eq_zero (Finset.mem_univ k) hμk)
    · rw [hdw_eq]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hμ_ne j (Finset.mem_erase.mp hj).1
    · rw [hdu, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp),
        Matrix.diagonal_apply_eq, hdw_eq]
    · rw [hdv, Finset.sum_eq_single k (fun i _ hi ↦ by rw [herase i hi, mul_zero]) (by simp),
        Matrix.diagonal_apply_eq, hdw_eq]

/-- For a diagonal matrix with distinct entries, `kippenhahnCurve (diagonal d) = range d`. -/
theorem kippenhahnCurve_diagonal_of_injective {d : n → ℂ} (hd : Function.Injective d) :
    kippenhahnCurve (Matrix.diagonal d) = Set.range d := by
  rw [kippenhahnCurve_def, kippenhahnSmoothDual_diagonal_of_injective hd,
    (Set.finite_range d).isClosed.closure_eq]

/-- For a normal matrix with simple eigenvalues `d`, `kippenhahnCurve A = range d`. -/
theorem kippenhahnCurve_eq_range_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A]
    {d : n → ℂ} (hd : Function.Injective d)
    (hroots : A.charpoly.roots = Finset.univ.val.map d) :
    kippenhahnCurve A = Set.range d := by
  obtain ⟨U, hU, e, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hdiag' : Uᴴ * A * U = Matrix.diagonal e := by simpa [star_eq_conjTranspose] using hdiag
  have hcp : (Matrix.diagonal e).charpoly = A.charpoly := by
    rw [← hdiag', Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      show U * Uᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
      Matrix.one_mul]
  have hdiag_roots : (Matrix.diagonal e).charpoly.roots = Finset.univ.val.map e := by
    rw [Matrix.charpoly_diagonal,
      show (∏ i : n, (Polynomial.X - Polynomial.C (e i))) =
        ((Finset.univ.val.map e).map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hmap : Finset.univ.val.map e = Finset.univ.val.map d := by
    rw [← hdiag_roots, hcp, hroots]
  have he_nodup : (Finset.univ.val.map e).Nodup := by
    rw [hmap]; exact Finset.univ.nodup.map hd
  have he_inj : Function.Injective e := fun i j hij ↦ by
    by_contra hne
    have hcount := (Multiset.nodup_iff_count_le_one.mp he_nodup) (e i)
    have hle_univ : ({i, j} : Multiset n) ≤ Finset.univ.val :=
      Multiset.le_iff_count.mpr fun x ↦ by
        by_cases hxi : x = i
        · subst hxi; simp [hne]
        · by_cases hxj : x = j
          · subst hxj; simp [Ne.symm hne]
          · simp [hxi, hxj]
    have hsubm : ({e i, e i} : Multiset ℂ) ≤ Finset.univ.val.map e := by
      simpa [hij] using Multiset.map_le_map (f := e) hle_univ
    have h2 : 2 ≤ (Finset.univ.val.map e).count (e i) := by
      simpa using Multiset.count_le_of_le (e i) hsubm
    omega
  rw [← kippenhahnCurve_conj_unitary hU A, hdiag', kippenhahnCurve_diagonal_of_injective he_inj]
  ext z
  have hmem : z ∈ Finset.univ.val.map e ↔ z ∈ Finset.univ.val.map d := by rw [hmap]
  simpa using hmem

end PrimalKippenhahnGeneral

end Papers.arxiv_2410_03744
