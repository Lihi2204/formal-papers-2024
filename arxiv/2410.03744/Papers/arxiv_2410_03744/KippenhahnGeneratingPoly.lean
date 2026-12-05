module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2410_03744.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Homogeneous Kippenhahn Generating Polynomial

Self-contained development of the homogeneous Kippenhahn generating polynomial
$F_A(u, v, w) = \det(u\,\mathrm{Re}(A) + v\,\mathrm{Im}(A) + w I) \in \mathbb{R}[u, v, w]$ for
general complex square matrices $A \in M_n(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_2410_03744.homogeneousKippenhahnPoly`,
  `Papers.arxiv_2410_03744.homogeneousKippenhahnPolyEval`:
  the degree-$n$ homogeneous generating polynomial $F_A(u, v, w) \in \mathbb{R}[u, v, w]$ and its
  real evaluation.
- `Papers.arxiv_2410_03744.eval_homogeneousKippenhahnPoly`,
  `Papers.arxiv_2410_03744.aeval_homogeneousKippenhahnPoly_complex`,
  `Papers.arxiv_2410_03744.isHomogeneous_homogeneousKippenhahnPoly`:
  real/complex evaluations and homogeneity of degree $|n|$.
- `Papers.arxiv_2410_03744.homogeneousKippenhahnPoly_conj_unitary`,
  `Papers.arxiv_2410_03744.hasDerivAt_homogeneousKippenhahnPolyEval_u`,
  `Papers.arxiv_2410_03744.hasDerivAt_homogeneousKippenhahnPolyEval_v`,
  `Papers.arxiv_2410_03744.hasDerivAt_homogeneousKippenhahnPolyEval_w`,
  `Papers.arxiv_2410_03744.euler_homogeneousKippenhahnPoly`,
  `Papers.arxiv_2410_03744.homogeneousKippenhahnPolyEval_neg_cos_neg_sin_eq_prod_eigenvalues`,
  `Papers.arxiv_2410_03744.re_mul_cos_add_im_mul_sin_le_iSup_eigenvalues`:
  unitary invariance, partial derivatives, Euler identity, and rotated eigenvalue factorization.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Filter
open scoped InnerProductSpace Topology

section HomogeneousKippenhahnPoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Homogeneous Kippenhahn generating polynomial
$F_A(u, v, w) = \det(u\,\mathrm{Re}(A) + v\,\mathrm{Im}(A) + w I) \in \mathbb{R}[u, v, w]$. -/
def homogeneousKippenhahnPoly (A : Matrix n n ℂ) : MvPolynomial (Fin 3) ℝ :=
  let Q := ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (realPartMatrix A).map MvPolynomial.C +
    (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (imagPartMatrix A).map MvPolynomial.C +
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))).det
  ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re

/-- Definitional expansion of `homogeneousKippenhahnPoly`. -/
theorem homogeneousKippenhahnPoly_def (A : Matrix n n ℂ) :
    homogeneousKippenhahnPoly A =
      let Q := ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (realPartMatrix A).map MvPolynomial.C +
        (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (imagPartMatrix A).map MvPolynomial.C +
        (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))).det
      ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re := by rfl

/-- Real evaluation $\det(u\,\mathrm{Re}(A) + v\,\mathrm{Im}(A) + w I).\mathrm{re}$. -/
def homogeneousKippenhahnPolyEval (A : Matrix n n ℂ) (u v w : ℝ) : ℝ :=
  (((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
    (w : ℂ) • (1 : Matrix n n ℂ)).det).re

/-- Definitional expansion of `homogeneousKippenhahnPolyEval`. -/
theorem homogeneousKippenhahnPolyEval_def (A : Matrix n n ℂ) (u v w : ℝ) :
    homogeneousKippenhahnPolyEval A u v w =
      (((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
        (w : ℂ) • (1 : Matrix n n ℂ)).det).re := by rfl

omit [Fintype n] in
/-- The real Kippenhahn pencil $u\,\mathrm{Re}(A) + v\,\mathrm{Im}(A) + w I$ is Hermitian. -/
theorem isHermitian_kippenhahnPencil (A : Matrix n n ℂ) (u v w : ℝ) :
    ((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
      (w : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, (isHermitian_realPartMatrix A).eq,
    (isHermitian_imagPartMatrix A).eq, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- The Kippenhahn pencil determinant is real for all real `(u, v, w)`. -/
theorem det_kippenhahnPencil_im_zero (A : Matrix n n ℂ) (u v w : ℝ) :
    (((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
      (w : ℂ) • (1 : Matrix n n ℂ)).det).im = 0 := by
  set P := (u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A + (w : ℂ) • (1 : Matrix n n ℂ)
  have him := congrArg Complex.im
    (by rw [← Matrix.det_conjTranspose, (isHermitian_kippenhahnPencil A u v w).eq] :
      star P.det = P.det)
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Embedding `homogeneousKippenhahnPolyEval A u v w` into `ℂ` recovers the full determinant. -/
theorem ofReal_homogeneousKippenhahnPolyEval (A : Matrix n n ℂ) (u v w : ℝ) :
    ((homogeneousKippenhahnPolyEval A u v w : ℝ) : ℂ) =
      ((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
        (w : ℂ) • (1 : Matrix n n ℂ)).det :=
  Complex.ext (by simp [homogeneousKippenhahnPolyEval_def])
    (det_kippenhahnPencil_im_zero A u v w).symm

/-- Complexified evaluation of `homogeneousKippenhahnPoly A` at any `(u, v, w) ∈ ℂ³`. -/
theorem aeval_homogeneousKippenhahnPoly_complex (A : Matrix n n ℂ) (u v w : ℂ) :
    MvPolynomial.aeval ![u, v, w] (homogeneousKippenhahnPoly A) =
      (u • realPartMatrix A + v • imagPartMatrix A + w • (1 : Matrix n n ℂ)).det := by
  let Q : MvPolynomial (Fin 3) ℂ :=
    ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (realPartMatrix A).map MvPolynomial.C +
      (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (imagPartMatrix A).map MvPolynomial.C +
      (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))).det
  have hQeval (a b c : ℂ) : MvPolynomial.eval ![a, b, c] Q =
      (a • realPartMatrix A + b • imagPartMatrix A + c • (1 : Matrix n n ℂ)).det := by
    let φ : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval ![a, b, c]).toRingHom
    change φ Q = _; dsimp only [Q]; rw [RingHom.map_det]; congr 1; ext i j
    by_cases hij : i = j <;> simp [φ, hij]
  let Qim : MvPolynomial (Fin 3) ℝ := ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).im
  have hQim0 : Qim = 0 := by
    apply MvPolynomial.funext; intro x
    have hterm : ∀ m ∈ Q.support, MvPolynomial.eval x (MvPolynomial.monomial m (Q.coeff m).im) =
        (Q.coeff m * ∏ k : Fin 3, ((x k : ℝ) : ℂ) ^ m k).im := fun m _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        show (∏ k : Fin 3, ((x k : ℝ) : ℂ) ^ m k) = ((∏ k : Fin 3, x k ^ m k : ℝ) : ℂ) by
          push_cast; rfl, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hx : ![((x 0 : ℝ) : ℂ), ((x 1 : ℝ) : ℂ), ((x 2 : ℝ) : ℂ)] = fun k ↦ (x k : ℂ) := by
      ext k; fin_cases k <;> rfl
    rw [map_zero, map_sum, Finset.sum_congr rfl hterm, ← Complex.im_sum, ← MvPolynomial.eval_eq',
      ← hx, hQeval, det_kippenhahnPencil_im_zero]
  have hmap : MvPolynomial.map (algebraMap ℝ ℂ) (homogeneousKippenhahnPoly A) = Q := by
    rw [homogeneousKippenhahnPoly_def]; dsimp only
    change MvPolynomial.map (algebraMap ℝ ℂ)
      (∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re) = Q
    rw [map_sum]; conv_rhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.map_monomial]; congr 1
    have him0 : (Q.coeff m).im = 0 := by
      have := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff m) hQim0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at this
      simpa [MvPolynomial.coeff_monomial, hm] using this
    exact Complex.ext (by simp) (by simp [him0])
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, hmap, hQeval]

/-- Evaluating `homogeneousKippenhahnPoly A` at `![u, v, w]` equals
`homogeneousKippenhahnPolyEval A u v w`. -/
@[simp]
theorem eval_homogeneousKippenhahnPoly (A : Matrix n n ℂ) (u v w : ℝ) :
    MvPolynomial.eval ![u, v, w] (homogeneousKippenhahnPoly A) =
      homogeneousKippenhahnPolyEval A u v w := by
  apply Complex.ofReal_injective
  have hcast : ((MvPolynomial.eval ![u, v, w] (homogeneousKippenhahnPoly A) : ℝ) : ℂ) =
      MvPolynomial.aeval ![(u : ℂ), (v : ℂ), (w : ℂ)] (homogeneousKippenhahnPoly A) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.coe_algebraMap]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    fin_cases k <;> simp
  rw [hcast, aeval_homogeneousKippenhahnPoly_complex, ofReal_homogeneousKippenhahnPolyEval]

/-- `homogeneousKippenhahnPoly A` is homogeneous of degree `Fintype.card n`. -/
theorem isHomogeneous_homogeneousKippenhahnPoly (A : Matrix n n ℂ) :
    (homogeneousKippenhahnPoly A).IsHomogeneous (Fintype.card n) := by
  let P : Matrix n n (MvPolynomial (Fin 3) ℂ) :=
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (realPartMatrix A).map MvPolynomial.C +
      (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (imagPartMatrix A).map MvPolynomial.C +
      (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
        (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))
  have hentry (i j : n) : (P i j).IsHomogeneous 1 := by
    have h0 : ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) *
        MvPolynomial.C (realPartMatrix A i j)).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_C (Fin 3) (realPartMatrix A i j))
    have h1 : ((MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) *
        MvPolynomial.C (imagPartMatrix A i j)).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_C (Fin 3) (imagPartMatrix A i j))
    have h2 : ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) *
        (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) i j).IsHomogeneous 1 := by
      by_cases hij : i = j
      · rw [hij, Matrix.one_apply_eq, mul_one]; exact MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)
      · rw [Matrix.one_apply_ne hij, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    simpa [P, smul_eq_mul] using (h0.add h1).add h2
  have hQ : P.det.IsHomogeneous (Fintype.card n) := by
    rw [Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    have hprod : ∀ s : Finset n, (∏ i ∈ s, P (σ i) i).IsHomogeneous s.card := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℂ
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
        exact (hentry (σ a) a).mul ih
    have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := by
      rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
      exact MvPolynomial.isHomogeneous_C (Fin 3) _
    simpa [Finset.card_univ] using hsign.mul (hprod Finset.univ)
  intro m hm
  apply hQ
  intro h0
  apply hm
  rw [homogeneousKippenhahnPoly_def]; dsimp only
  change (∑ b ∈ P.det.support, MvPolynomial.monomial b (P.det.coeff b).re).coeff m = 0
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hbm
    · subst hbm; simp [h0]
    · rfl

/-- Unitary similarity preserves `homogeneousKippenhahnPolyEval`. -/
theorem homogeneousKippenhahnPolyEval_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) (u v w : ℝ) :
    homogeneousKippenhahnPolyEval (Uᴴ * A * U) u v w = homogeneousKippenhahnPolyEval A u v w := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hr : realPartMatrix (Uᴴ * A * U) = Uᴴ * realPartMatrix A * U := by
    simpa [star_eq_conjTranspose] using realPartMatrix_conj_mul_mul U A
  have hi : imagPartMatrix (Uᴴ * A * U) = Uᴴ * imagPartMatrix A * U := by
    simpa [star_eq_conjTranspose] using imagPartMatrix_conj_mul_mul U A
  have hconj : (u : ℂ) • realPartMatrix (Uᴴ * A * U) + (v : ℂ) • imagPartMatrix (Uᴴ * A * U) +
      (w : ℂ) • (1 : Matrix n n ℂ) =
      Uᴴ * ((u : ℂ) • realPartMatrix A + (v : ℂ) • imagPartMatrix A +
        (w : ℂ) • (1 : Matrix n n ℂ)) * U := by
    rw [hr, hi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU]
  rw [homogeneousKippenhahnPolyEval_def, homogeneousKippenhahnPolyEval_def, hconj, Matrix.det_mul,
    Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU, Matrix.det_one, one_mul]

/-- Unitary similarity preserves `homogeneousKippenhahnPoly`. -/
theorem homogeneousKippenhahnPoly_conj_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (A : Matrix n n ℂ) :
    homogeneousKippenhahnPoly (Uᴴ * A * U) = homogeneousKippenhahnPoly A := by
  apply MvPolynomial.funext; intro x
  have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
  rw [← hx, eval_homogeneousKippenhahnPoly, eval_homogeneousKippenhahnPoly,
    homogeneousKippenhahnPolyEval_conj_unitary hU]

/-- Chain rule for evaluating a 3-variable real polynomial along differentiable paths. -/
theorem hasDerivAt_eval_comp_fin_three (P : MvPolynomial (Fin 3) ℝ)
    (f : Fin 3 → ℝ → ℝ) (f' : Fin 3 → ℝ) (t : ℝ) (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (fun i ↦ f i s) P)
      (∑ i : Fin 3, MvPolynomial.eval (fun j ↦ f j t) (MvPolynomial.pderiv i P) * f' i) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    refine ((hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp)).congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]
  | mul_X p k hp =>
    have hmul := hp.mul (hf k)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Partial derivative of `homogeneousKippenhahnPolyEval` with respect to `u`. -/
theorem hasDerivAt_homogeneousKippenhahnPolyEval_u (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun u' ↦ homogeneousKippenhahnPolyEval A u' v w)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A))) u := by
  have h := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
    ![id, fun _ ↦ v, fun _ ↦ w] ![1, 0, 0] u (fun i ↦ by
      fin_cases i
      · exact hasDerivAt_id u
      · exact hasDerivAt_const u v
      · exact hasDerivAt_const u w)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [← eval_homogeneousKippenhahnPoly]
    exact congrArg (fun g ↦ MvPolynomial.eval g _) (by ext i; fin_cases i <;> rfl)
  · rw [Fin.sum_univ_three]
    have hvec : (fun j : Fin 3 ↦ ![id, fun _ ↦ v, fun _ ↦ w] j u) = ![u, v, w] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]; simp

/-- Partial derivative of `homogeneousKippenhahnPolyEval` with respect to `v`. -/
theorem hasDerivAt_homogeneousKippenhahnPolyEval_v (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun v' ↦ homogeneousKippenhahnPolyEval A u v' w)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A))) v := by
  have h := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
    ![fun _ ↦ u, id, fun _ ↦ w] ![0, 1, 0] v (fun i ↦ by
      fin_cases i
      · exact hasDerivAt_const v u
      · exact hasDerivAt_id v
      · exact hasDerivAt_const v w)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [← eval_homogeneousKippenhahnPoly]
    exact congrArg (fun g ↦ MvPolynomial.eval g _) (by ext i; fin_cases i <;> rfl)
  · rw [Fin.sum_univ_three]
    have hvec : (fun j : Fin 3 ↦ ![fun _ ↦ u, id, fun _ ↦ w] j v) = ![u, v, w] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]; simp

/-- Partial derivative of `homogeneousKippenhahnPolyEval` with respect to `w`. -/
theorem hasDerivAt_homogeneousKippenhahnPolyEval_w (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun w' ↦ homogeneousKippenhahnPolyEval A u v w')
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A))) w := by
  have h := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
    ![fun _ ↦ u, fun _ ↦ v, id] ![0, 0, 1] w (fun i ↦ by
      fin_cases i
      · exact hasDerivAt_const w u
      · exact hasDerivAt_const w v
      · exact hasDerivAt_id w)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [← eval_homogeneousKippenhahnPoly]
    exact congrArg (fun g ↦ MvPolynomial.eval g _) (by ext i; fin_cases i <;> rfl)
  · rw [Fin.sum_univ_three]
    have hvec : (fun j : Fin 3 ↦ ![fun _ ↦ u, fun _ ↦ v, id] j w) = ![u, v, w] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]; simp

/-- Euler's homogeneous function identity for `homogeneousKippenhahnPoly`. -/
theorem euler_homogeneousKippenhahnPoly (A : Matrix n n ℂ) (u v w : ℝ) :
    u * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (homogeneousKippenhahnPoly A)) +
      v * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (homogeneousKippenhahnPoly A)) +
      w * MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (homogeneousKippenhahnPoly A)) =
      (Fintype.card n : ℝ) * homogeneousKippenhahnPolyEval A u v w := by
  have h1 := hasDerivAt_eval_comp_fin_three (homogeneousKippenhahnPoly A)
    ![fun t ↦ t * u, fun t ↦ t * v, fun t ↦ t * w] ![u, v, w] 1 (fun i ↦ by
      fin_cases i
      · simpa using (hasDerivAt_id (1 : ℝ)).mul_const u
      · simpa using (hasDerivAt_id (1 : ℝ)).mul_const v
      · simpa using (hasDerivAt_id (1 : ℝ)).mul_const w)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ Fintype.card n * homogeneousKippenhahnPolyEval A u v w)
      ((Fintype.card n : ℝ) * homogeneousKippenhahnPolyEval A u v w) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).pow (Fintype.card n)).mul_const
      (homogeneousKippenhahnPolyEval A u v w)
  have heq : (fun t : ℝ ↦ MvPolynomial.eval (fun i ↦ ![fun s ↦ s * u, fun s ↦ s * v,
      fun s ↦ s * w] i t) (homogeneousKippenhahnPoly A)) =
      fun t : ℝ ↦ t ^ Fintype.card n * homogeneousKippenhahnPolyEval A u v w := by
    ext t
    have hsmul : (fun i : Fin 3 ↦ ![fun s ↦ s * u, fun s ↦ s * v, fun s ↦ s * w] i t) =
        t • ![u, v, w] := by ext i; fin_cases i <;> simp
    rw [hsmul, (isHomogeneous_homogeneousKippenhahnPoly A).eval_smul,
      eval_homogeneousKippenhahnPoly]
  rw [heq] at h1
  have hu := h1.unique h2
  rw [Fin.sum_univ_three] at hu
  have hvec : (fun j : Fin 3 ↦ ![fun s ↦ s * u, fun s ↦ s * v, fun s ↦ s * w] j 1) =
      ![u, v, w] := by ext i; fin_cases i <;> simp
  rw [hvec] at hu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hu
  linarith

omit [Fintype n] [DecidableEq n] in
private lemma realPartMatrix_exp_neg_I (A : Matrix n n ℂ) (φ : ℝ) :
    realPartMatrix (Complex.exp (-(Complex.I * (φ : ℂ))) • A) =
      (Real.cos φ : ℂ) • realPartMatrix A + (Real.sin φ : ℂ) • imagPartMatrix A := by
  have hexp1 : Complex.exp (-(Complex.I * (φ : ℂ))) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp2 : star (Complex.exp (-(Complex.I * (φ : ℂ)))) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    simp only [hexp1, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [realPartMatrix_def, realPartMatrix_def, imagPartMatrix_def, conjTranspose_smul, hexp2, hexp1]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]
  linear_combination (-(A i j * (Real.sin φ : ℂ)) + Aᴴ i j * (Real.sin φ : ℂ)) * Complex.I_sq

/-- Eigenvalue factorization of `homogeneousKippenhahnPolyEval A (-cos φ) (-sin φ) w`. -/
theorem homogeneousKippenhahnPolyEval_neg_cos_neg_sin_eq_prod_eigenvalues
    (A : Matrix n n ℂ) (φ w : ℝ) :
    homogeneousKippenhahnPolyEval A (-Real.cos φ) (-Real.sin φ) w =
      ∏ i : n, (w - (isHermitian_realPartMatrix
        (Complex.exp (-(Complex.I * (φ : ℂ))) • A)).eigenvalues i) := by
  let H := realPartMatrix (Complex.exp (-(Complex.I * (φ : ℂ))) • A)
  have hH : H.IsHermitian := isHermitian_realPartMatrix _
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := SetLike.coe_mem _
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hdiag : Uᴴ * H * U = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hpencil : ((-Real.cos φ : ℝ) : ℂ) • realPartMatrix A +
      ((-Real.sin φ : ℝ) : ℂ) • imagPartMatrix A + (w : ℂ) • (1 : Matrix n n ℂ) =
      (w : ℂ) • (1 : Matrix n n ℂ) - H := by
    rw [show H = (Real.cos φ : ℂ) • realPartMatrix A + (Real.sin φ : ℂ) • imagPartMatrix A from
      realPartMatrix_exp_neg_I A φ, Complex.ofReal_neg, Complex.ofReal_neg, neg_smul, neg_smul]
    abel
  apply Complex.ofReal_injective
  rw [ofReal_homogeneousKippenhahnPolyEval, hpencil, Complex.ofReal_prod]
  have hdet : ((w : ℂ) • (1 : Matrix n n ℂ) - H).det =
      (Uᴴ * ((w : ℂ) • (1 : Matrix n n ℂ) - H) * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU, Matrix.det_one,
      one_mul]
  rw [hdet, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU,
    hdiag]
  have hsub : (w : ℂ) • (1 : Matrix n n ℂ) - Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((w - hH.eigenvalues i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.det_diagonal]

/-- Support bound on `W(A)` in direction `φ`: every `y ∈ W(A)` satisfies
`y.re * cos φ + y.im * sin φ ≤ ⨆ i, eigenvalues(Re(e^{-iφ} A)) i`. -/
theorem re_mul_cos_add_im_mul_sin_le_iSup_eigenvalues
    (A : Matrix n n ℂ) (φ : ℝ) {y : ℂ} (hy : y ∈ A.numericalRange) :
    y.re * Real.cos φ + y.im * Real.sin φ ≤
      ⨆ i : n, (isHermitian_realPartMatrix
        (Complex.exp (-(Complex.I * (φ : ℂ))) • A)).eigenvalues i := by
  let B := Complex.exp (-(Complex.I * (φ : ℂ))) • A
  let H := realPartMatrix B
  have hH : H.IsHermitian := isHermitian_realPartMatrix B
  have hrot : Complex.exp (-(Complex.I * (φ : ℂ))) * y ∈ B.numericalRange := by
    rw [Matrix.numericalRange_smul]; exact ⟨y, hy, rfl⟩
  have hre_eq : y.re * Real.cos φ + y.im * Real.sin φ =
      (Complex.exp (-(Complex.I * (φ : ℂ))) * y).re := by
    have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) =
        (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
      rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
      add_zero]
    ring
  have hmem_re : (Complex.exp (-(Complex.I * (φ : ℂ))) * y).re ∈
      Complex.re '' H.numericalRange := by
    have himg : Complex.re '' H.numericalRange = Complex.re '' B.numericalRange := by
      simpa only [H, realPartMatrix_def, RCLike.re_to_complex] using
        (Matrix.image_re_numericalRange_eq_hermitianPart B).symm
    rw [himg]; exact ⟨_, hrot, rfl⟩
  rw [hre_eq]
  obtain ⟨z, hzH, hzre⟩ := hmem_re
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := SetLike.coe_mem _
  have hdiag : Uᴴ * H * U = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [← Matrix.numericalRange_conjTranspose_mul_mul_unitary hU H, hdiag,
    Matrix.mem_numericalRange_iff] at hzH
  obtain ⟨x, hx, rfl⟩ := hzH
  rw [← hzre]
  have hquad : ⟪x, (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).toEuclideanLin x⟫_ℂ =
      ((∑ i : n, ‖x i‖ ^ 2 * hH.eigenvalues i : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLpLin_apply, mulVec_diagonal, RCLike.inner_apply]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      mul_comm (hH.eigenvalues i)]
  rw [hquad, Complex.ofReal_re]
  have hx_sq : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hx] using (EuclideanSpace.norm_sq_eq x).symm
  have hle : ∑ i : n, ‖x i‖ ^ 2 * hH.eigenvalues i ≤
      ∑ i : n, ‖x i‖ ^ 2 * ⨆ j : n, hH.eigenvalues j :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range _) i) (sq_nonneg _)
  rwa [← Finset.sum_mul, hx_sq, one_mul] at hle

end HomogeneousKippenhahnPoly

end Papers.arxiv_2410_03744
