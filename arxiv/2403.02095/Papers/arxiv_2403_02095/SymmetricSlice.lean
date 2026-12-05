module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.RealZeroPolynomial
public import Papers.arxiv_2403_02095.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Compactness.Compact
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Euclidean Real-Zero Wrappers, Determinantal Spectrahedra, and Elementary Symmetric Slices

This module formalizes, under standard Lean axioms, the Euclidean-space real-zero polynomial
wrappers, the determinantal linear matrix inequality representation of spectrahedra together with
the eigenvalue `λ = 1` boundary counterexample, and the elementary symmetric affine slice family
and its boundedness.

## Main declarations

* `rzPolyFun`, `rzSet`, `contDiff_rzPolyFun`, `isClosed_rzSet`, `convex_rzSet`,
  `zero_mem_interior_rzSet`, `rzSet_mul`, `isSmoothDescription_rzSet`, `isBounded_rzSet_iff`,
  `isCompact_rzSet`: Euclidean-space wrappers for real-zero polynomials and rigidly convex sets.
* `detLmiPoly_rootMultiplicity_eq_charpoly`, `detLmiPoly_rootMultiplicity_eq_card_eigenvalues`,
  `isRealZero_detLmiPoly_symm`, `rzSet_detLmiPoly`, `example8_eigenvalue_one_counterexample`:
  determinantal spectrahedral representation and the eigenvalue `λ = 1` boundary counterexample.
* `esymmSlicePoly`, `eval_esymmSlicePoly`, `eval_zero_esymmSlicePoly`, `isRealZero_esymmSlicePoly`,
  `mem_rzSet_esymmSlicePoly_iff`, `rzSet_esymmSlicePoly_subset`, `eval_esymmSlicePoly_two`,
  `sum_filter_le_mul_eq`, `sum_filter_le_mul_pos`, `isBounded_rzSet_esymmSlicePoly`,
  `isCompact_rzSet_esymmSlicePoly`: elementary symmetric affine slice family and boundedness.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
* `\label{def:real_zero}`, `\label{lem:RZ-properties}` (first part): `rzPolyFun`, `rzSet`,
  `isClosed_rzSet`, `convex_rzSet`, `zero_mem_interior_rzSet`, `isSmoothDescription_rzSet`.
* `\label{ex:SDP_as_RZpoly}`: `detLmiPoly_rootMultiplicity_eq_charpoly`,
  `detLmiPoly_rootMultiplicity_eq_card_eigenvalues`, `isRealZero_detLmiPoly_symm`,
  `rzSet_detLmiPoly`, `example8_eigenvalue_one_counterexample`.
* `\label{ssec:hyperbolicProgramming}`, `\label{eq:affinceSlice}`, `\label{app:boundedness_sk}`:
  `esymmSlicePoly`, `isRealZero_esymmSlicePoly`, `mem_rzSet_esymmSlicePoly_iff`,
  `isBounded_rzSet_esymmSlicePoly`, `isCompact_rzSet_esymmSlicePoly`.

## Formalization notes

Statement discrepancy noted in `main.tex` (`arXiv:2403.02095`):
* In `\label{ex:SDP_as_RZpoly}`, the multiplicity equivalence between eigenvalues `λ` of
  `A(x) = I_s + ∑ x_i A_i` and roots `1 / (1 - λ)` of `p_x` states `λ ≠ 0` as the excluded
  eigenvalue, whereas the inverse map is singular at `λ = 1`
  (`example8_eigenvalue_one_counterexample`). `detLmiPoly_rootMultiplicity_eq_charpoly` and
  `detLmiPoly_rootMultiplicity_eq_card_eigenvalues` state the repaired equivalence under `λ ≠ 1`.
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Polynomial Real

/-! ### 1. Shared Real-Zero Euclidean Wrappers and Lemma 7(i) -/

/-- Evaluation of a multivariate polynomial `p : MvPolynomial (Fin n) ℝ` as a function on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rzPolyFun {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval x.ofLp p

/-- Definitional equation for `rzPolyFun`. -/
theorem rzPolyFun_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    rzPolyFun p = fun x ↦ MvPolynomial.eval x.ofLp p := by rfl

/-- Pointwise evaluation formula for `rzPolyFun`. -/
@[simp, grind =]
theorem rzPolyFun_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rzPolyFun p x = MvPolynomial.eval x.ofLp p := by rfl

/-- Every polynomial function `rzPolyFun p` is $C^m$ (in particular $C^\infty$) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_rzPolyFun {n : ℕ} {m : WithTop ℕ∞} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ m (rzPolyFun p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : rzPolyFun (MvPolynomial.C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by
      ext x; simp [rzPolyFun_apply]
    rw [heq]; exact contDiff_const
  | add p q hp hq =>
    have heq : rzPolyFun (p + q) = rzPolyFun p + rzPolyFun q := by
      ext x; simp [rzPolyFun_apply]
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : rzPolyFun (p * MvPolynomial.X i) =
        fun x ↦ rzPolyFun p x * EuclideanSpace.proj (𝕜 := ℝ) i x := by
      ext x; simp [rzPolyFun_apply]
    rw [heq]; exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Rigidly convex set `R(p) ⊆ EuclideanSpace ℝ (Fin n)` pulled back along `WithLp.ofLp`. -/
def rzSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' MvPolynomial.rigidlyConvexSet p

/-- Definitional equation for `rzSet`. -/
theorem rzSet_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    rzSet p = WithLp.ofLp ⁻¹' MvPolynomial.rigidlyConvexSet p := by rfl

/-- Membership characterization for `rzSet`. -/
@[simp, grind =]
theorem mem_rzSet_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rzSet p ↔ x.ofLp ∈ MvPolynomial.rigidlyConvexSet p := by rfl

/-- Interior identification `interior (rzSet p) = WithLp.ofLp ⁻¹' openRigidlyConvexSet p` for
real-zero polynomials. -/
theorem interior_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsRealZero) :
    interior (rzSet p) = WithLp.ofLp ⁻¹' MvPolynomial.openRigidlyConvexSet p := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hpre : rzSet p = e.toHomeomorph ⁻¹' MvPolynomial.rigidlyConvexSet p := rfl
  rw [hpre, ← e.toHomeomorph.preimage_interior, MvPolynomial.interior_rigidlyConvexSet hp]
  rfl

/-- Frontier identification
`frontier (rzSet p) = WithLp.ofLp ⁻¹' frontier (rigidlyConvexSet p)`. -/
theorem frontier_rzSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    frontier (rzSet p) = WithLp.ofLp ⁻¹' frontier (MvPolynomial.rigidlyConvexSet p) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hpre : rzSet p = e.toHomeomorph ⁻¹' MvPolynomial.rigidlyConvexSet p := rfl
  rw [hpre, ← e.toHomeomorph.preimage_frontier]
  rfl

/-- Closedness of the rigidly convex set `rzSet p` for any real-zero polynomial `p`. -/
theorem isClosed_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsRealZero) :
    IsClosed (rzSet p) :=
  (MvPolynomial.isClosed_rigidlyConvexSet hp).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous

/-- Convexity of the rigidly convex set `rzSet p` for any real-zero polynomial `p`. -/
theorem convex_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsRealZero) :
    Convex ℝ (rzSet p) :=
  (MvPolynomial.convex_rigidlyConvexSet hp).linear_preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toLinearMap

/-- Interiority of the origin in `rzSet p` for any real-zero polynomial `p`. -/
theorem zero_mem_interior_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsRealZero) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (rzSet p) := by
  rw [interior_rzSet hp]
  exact MvPolynomial.zero_mem_openRigidlyConvexSet hp

/-- The rigidly convex set of a product is the intersection:
`rzSet (p * q) = rzSet p ∩ rzSet q`. -/
theorem rzSet_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    rzSet (p * q) = rzSet p ∩ rzSet q := by
  rw [rzSet_def, MvPolynomial.rigidlyConvexSet_mul]; rfl

/-- Boundedness equivalence between `rzSet p` in `EuclideanSpace ℝ (Fin n)` and
`MvPolynomial.rigidlyConvexSet p` in `Fin n → ℝ`. -/
theorem isBounded_rzSet_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    Bornology.IsBounded (rzSet p) ↔ Bornology.IsBounded (MvPolynomial.rigidlyConvexSet p) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have himg : ⇑e.toContinuousLinearMap '' rzSet p = MvPolynomial.rigidlyConvexSet p :=
      e.surjective.image_preimage (MvPolynomial.rigidlyConvexSet p)
    rw [← himg]; exact e.toContinuousLinearMap.lipschitzWith.isBounded_image h
  · have himg : ⇑e.symm.toContinuousLinearMap '' MvPolynomial.rigidlyConvexSet p = rzSet p := by
      ext x
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
    rw [← himg]; exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image h

/-- Compactness of `rzSet p` whenever `p.IsRealZero` and `rzSet p` is bounded. -/
theorem isCompact_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsRealZero)
    (hbdd : Bornology.IsBounded (rzSet p)) : IsCompact (rzSet p) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_rzSet hp) hbdd

/-- Every smooth real-zero polynomial `p` is a smooth description of `rzSet p`. -/
theorem isSmoothDescription_rzSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsSmoothRealZero) :
    IsSmoothDescription (rzSet p) (rzPolyFun p) := by
  rw [isSmoothDescription_iff]
  refine ⟨contDiff_rzPolyFun p, fun x hx ↦ ?_⟩
  rw [frontier_rzSet] at hx
  have hx0 : MvPolynomial.eval x.ofLp p = 0 :=
    MvPolynomial.eval_eq_zero_of_mem_frontier_rigidlyConvexSet hp.isRealZero hx
  exact ⟨hx0, hp.gradient_ne_zero_of_eval_eq_zero hx0⟩

/-! ### 2. Determinantal Spectrahedra and the `λ = 1` Counterexample -/

/-- Characteristic polynomial multiplicity correspondence (under `lam ≠ 1`): for symmetric
`A : Fin n → Matrix (Fin s) (Fin s) ℝ` and `lam ≠ 1`, the root multiplicity of `(1 - lam)⁻¹` in
`rayPoly (detLmiPoly A) x` equals the root multiplicity of `lam` in `(lmiEval 1 A x).charpoly`. -/
theorem detLmiPoly_rootMultiplicity_eq_charpoly {n s : ℕ}
    {A : Fin n → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ i, (A i).IsSymm)
    (x : Fin n → ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    (MvPolynomial.rayPoly (Matrix.detLmiPoly A) x).rootMultiplicity (1 - lam)⁻¹ =
      (Matrix.lmiEval 1 A x).charpoly.rootMultiplicity lam :=
  Matrix.rootMultiplicity_rayPoly_detLmiPoly_eq_charpoly hA x hlam

/-- Spectral eigenvalue count correspondence (under `lam ≠ 1`): for symmetric `A` and `lam ≠ 1`,
the root multiplicity of `(1 - lam)⁻¹` in `rayPoly (detLmiPoly A) x` equals the number of
spectral eigenvalues of `lmiEval 1 A x` equal to `lam`. -/
theorem detLmiPoly_rootMultiplicity_eq_card_eigenvalues {n s : ℕ}
    {A : Fin n → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ i, (A i).IsSymm)
    {x : Fin n → ℝ} (hAx : (Matrix.lmiEval 1 A x).IsHermitian)
    {lam : ℝ} (hlam : lam ≠ 1) :
    (MvPolynomial.rayPoly (Matrix.detLmiPoly A) x).rootMultiplicity (1 - lam)⁻¹ =
      Fintype.card {j : Fin s // hAx.eigenvalues j = lam} :=
  Matrix.rootMultiplicity_rayPoly_detLmiPoly_eq_card_eigenvalues hA hAx hlam

/-- For symmetric `A : Fin n → Matrix (Fin s) (Fin s) ℝ`, `Matrix.detLmiPoly A` is a real-zero
polynomial. -/
theorem isRealZero_detLmiPoly_symm {n s : ℕ}
    {A : Fin n → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ i, (A i).IsSymm) :
    (Matrix.detLmiPoly A).IsRealZero :=
  Matrix.isRealZero_detLmiPoly hA

/-- Spectrahedral identification: for symmetric `A`, `rzSet (Matrix.detLmiPoly A)` coincides with
`WithLp.ofLp ⁻¹' Matrix.spectrahedron 1 A`. -/
theorem rzSet_detLmiPoly {n s : ℕ}
    {A : Fin n → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ i, (A i).IsSymm) :
    rzSet (Matrix.detLmiPoly A) = WithLp.ofLp ⁻¹' Matrix.spectrahedron 1 A := by
  rw [rzSet_def, Matrix.rigidlyConvexSet_detLmiPoly hA]

/-- Counterexample showing that `λ ≠ 0` is insufficient in the determinantal multiplicity
correspondence: with `s = 2`, `n = 1`, `A 0 = diag(-1, 0)`, and `x = ![1]`, `A 0` is symmetric and
`lmiEval 1 A x = diag(0, 1)` has nonzero eigenvalue `lam = 1` of multiplicity `1` (alongside `0` of
multiplicity `1`, matching root `(1 - 0)⁻¹ = 1` of `rayPoly (detLmiPoly A) x = 1 - X`), whereas
`(1 - 1)⁻¹ = 0` has multiplicity `0` in `rayPoly (detLmiPoly A) x` and
`natDegree (rayPoly (detLmiPoly A) x) = 1`. -/
theorem example8_eigenvalue_one_counterexample :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, 0]
    let x : Fin 1 → ℝ := ![1]
    (∀ i, (A i).IsSymm) ∧
    ((1 : ℝ) ≠ 0) ∧
    (Matrix.lmiEval 1 A x).charpoly.rootMultiplicity 1 = 1 ∧
    (Matrix.lmiEval 1 A x).charpoly.rootMultiplicity 0 = 1 ∧
    MvPolynomial.rayPoly (Matrix.detLmiPoly A) x = 1 - Polynomial.X ∧
    (MvPolynomial.rayPoly (Matrix.detLmiPoly A) x).natDegree = 1 ∧
    (MvPolynomial.rayPoly (Matrix.detLmiPoly A) x).rootMultiplicity (1 - (0 : ℝ))⁻¹ = 1 ∧
    (MvPolynomial.rayPoly (Matrix.detLmiPoly A) x).rootMultiplicity (1 - (1 : ℝ))⁻¹ = 0 := by
  intro A x
  have hsymm : ∀ i, (A i).IsSymm := fun _ ↦ Matrix.isSymm_diagonal _
  have hlmi : Matrix.lmiEval 1 A x = Matrix.diagonal ![0, 1] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [A, x, Matrix.lmiEval_apply]
  have hchar : (Matrix.lmiEval 1 A x).charpoly =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) := by
    rw [hlmi, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hne0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 0
  have hne1 : (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hmult1 : (Matrix.lmiEval 1 A x).charpoly.rootMultiplicity 1 = 1 := by
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hne1),
      Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (p := Polynomial.X - Polynomial.C 0) (by simp)]
  have hmult0 : (Matrix.lmiEval 1 A x).charpoly.rootMultiplicity 0 = 1 := by
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hne1),
      Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (p := Polynomial.X - Polynomial.C 1) (by simp)]
  have hray : MvPolynomial.rayPoly (Matrix.detLmiPoly A) x = 1 - Polynomial.X :=
    Polynomial.funext fun s ↦ by
      rw [MvPolynomial.eval_rayPoly, Matrix.eval_detLmiPoly]
      have hs : Matrix.lmiEval 1 A (s • x) = Matrix.diagonal ![1 - s, 1] := by
        ext j k
        fin_cases j <;> fin_cases k <;>
          simp [A, x, Matrix.lmiEval_apply, sub_eq_add_neg]
      rw [hs, Matrix.det_diagonal, Fin.prod_univ_two]
      simp
  have hdeg : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    have h1 : (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) := by
      simp [sub_eq_add_neg, add_comm]
    rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hrm_one : (1 - Polynomial.X : Polynomial ℝ).rootMultiplicity (1 - (0 : ℝ))⁻¹ = 1 := by
    norm_num
    have h1 : (1 - Polynomial.X : Polynomial ℝ) =
        Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) :=
      Polynomial.funext fun t ↦ by simp
    rw [h1, Polynomial.rootMultiplicity_mul (mul_ne_zero (by simp) hne1),
      Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_X_sub_C_self, zero_add]
  have hrm_zero : (1 - Polynomial.X : Polynomial ℝ).rootMultiplicity (1 - (1 : ℝ))⁻¹ = 0 := by
    norm_num
  refine ⟨hsymm, one_ne_zero, hmult1, hmult0, hray, ?_, ?_, ?_⟩
  · rw [hray]; exact hdeg
  · rw [hray]; exact hrm_one
  · rw [hray]; exact hrm_zero

/-! ### 3. Section 4.1 Elementary Symmetric Slice and Appendix C Boundedness -/

/-- Dehomogenized elementary symmetric slice polynomial `p_k(x₁, …, xₙ)` obtained by evaluating
`MvPolynomial.esymm (Option (Fin n)) ℝ k` at `(1 - ∑ i, X i, 1 + X₁, …, 1 + Xₙ)`. -/
noncomputable def esymmSlicePoly (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval
    (fun o : Option (Fin n) ↦
      Option.elim o (1 - ∑ i : Fin n, MvPolynomial.X i) (fun i ↦ 1 + MvPolynomial.X i))
    (MvPolynomial.esymm (Option (Fin n)) ℝ k)

/-- Definitional equation for `esymmSlicePoly`. -/
theorem esymmSlicePoly_def (n k : ℕ) :
    esymmSlicePoly n k = MvPolynomial.aeval
      (fun o : Option (Fin n) ↦
        Option.elim o (1 - ∑ i : Fin n, MvPolynomial.X i) (fun i ↦ 1 + MvPolynomial.X i))
      (MvPolynomial.esymm (Option (Fin n)) ℝ k) := by rfl

private lemma eval_aeval_mv {σ τ : Type*} (x : τ → ℝ) (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun o ↦ MvPolynomial.eval x (g o)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private lemma eval_smul_esymm {ι : Type*} [Fintype ι] (k : ℕ) (c : ℝ) (v : ι → ℝ) :
    MvPolynomial.eval (c • v) (MvPolynomial.esymm ι ℝ k) =
      c ^ k * MvPolynomial.eval v (MvPolynomial.esymm ι ℝ k) := by
  have hh : (MvPolynomial.esymm ι ℝ k).IsHomogeneous k := MvPolynomial.isHomogeneous_esymm k
  conv_lhs => rw [(MvPolynomial.esymm ι ℝ k).as_sum, map_sum]
  conv_rhs => rw [(MvPolynomial.esymm ι ℝ k).as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, (hh.degree_eq_sum_deg_support hs).symm]
  ring

/-- Pointwise evaluation formula for `esymmSlicePoly n k`. -/
@[simp, grind =]
theorem eval_esymmSlicePoly (n k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (esymmSlicePoly n k) =
      MvPolynomial.eval
        (fun o : Option (Fin n) ↦ Option.elim o (1 - ∑ i : Fin n, x i) (fun i ↦ 1 + x i))
        (MvPolynomial.esymm (Option (Fin n)) ℝ k) := by
  have hfun : (fun o : Option (Fin n) ↦ MvPolynomial.eval x
      (Option.elim o (1 - ∑ i : Fin n, MvPolynomial.X i) (fun i ↦ 1 + MvPolynomial.X i))) =
      fun o ↦ Option.elim o (1 - ∑ i : Fin n, x i) (fun i ↦ 1 + x i) := by
    ext o; cases o <;> simp
  rw [esymmSlicePoly_def, eval_aeval_mv, hfun]

/-- Evaluating `esymmSlicePoly n k` at `0` gives `((n + 1).choose k : ℝ)`. -/
@[grind =]
theorem eval_zero_esymmSlicePoly (n k : ℕ) :
    MvPolynomial.eval 0 (esymmSlicePoly n k) = ((n + 1).choose k : ℝ) := by
  have h1 : (fun o : Option (Fin n) ↦
      Option.elim o (1 - ∑ i : Fin n, (0 : Fin n → ℝ) i)
        (fun i ↦ 1 + (0 : Fin n → ℝ) i)) = fun _ ↦ 1 := by
    ext o; cases o <;> simp
  rw [eval_esymmSlicePoly, h1, MvPolynomial.eval_one_esymm]
  simp

/-- Constant coefficient of `esymmSlicePoly n k`, equal to `((n + 1).choose k : ℝ)`. -/
@[simp, grind =]
theorem constantCoeff_esymmSlicePoly (n k : ℕ) :
    MvPolynomial.constantCoeff (esymmSlicePoly n k) = ((n + 1).choose k : ℝ) := by
  rw [← MvPolynomial.eval_zero, eval_zero_esymmSlicePoly]

private lemma prod_multiset_one_sub_mul (M : Multiset ℝ) (s : ℝ) (hs : s ≠ 0) :
    s ^ M.card * (M.map fun r ↦ s⁻¹ - r).prod = (M.map fun r ↦ 1 - r * s).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ← ih]
    have hsr : s * (s⁻¹ - r) = 1 - r * s := by field_simp [hs]
    calc s * s ^ t.card * ((s⁻¹ - r) * (t.map fun r ↦ s⁻¹ - r).prod)
        = (s * (s⁻¹ - r)) * (s ^ t.card * (t.map fun r ↦ s⁻¹ - r).prod) := by ring
      _ = (1 - r * s) * (s ^ t.card * (t.map fun r ↦ s⁻¹ - r).prod) := by rw [hsr]

/-- For `k ≤ n + 1` (in particular for `1 ≤ k` and `k ≤ n + 1`), `esymmSlicePoly n k` is a
real-zero polynomial. -/
theorem isRealZero_esymmSlicePoly {n k : ℕ} (hk : k ≤ n + 1) :
    (esymmSlicePoly n k).IsRealZero := by
  have hk_card : k ≤ Fintype.card (Option (Fin n)) := by simpa [add_comm] using hk
  obtain ⟨hh_hom, hh_ev, hh_sp⟩ := MvPolynomial.isHyperbolic_iff.mp
    (MvPolynomial.isHyperbolic_esymm (ι := Option (Fin n)) hk_card)
  have hp0 : 0 < MvPolynomial.eval 0 (esymmSlicePoly n k) := by
    rw [eval_zero_esymmSlicePoly]
    exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [MvPolynomial.isRealZero_iff]
  refine ⟨hp0, fun x ↦ ?_⟩
  let e : Option (Fin n) → ℝ := fun _ ↦ 1
  let y : Option (Fin n) → ℝ := fun o ↦ Option.elim o (∑ i : Fin n, x i) (fun i ↦ -x i)
  let q : Polynomial ℝ := MvPolynomial.linePoly (MvPolynomial.esymm (Option (Fin n)) ℝ k) e y
  have hq_sp : q.Splits := hh_sp y
  have hq_deg : q.natDegree = k := MvPolynomial.natDegree_linePoly hh_hom hh_ev y
  have hq_lc : q.leadingCoeff = ((n + 1).choose k : ℝ) := by
    rw [MvPolynomial.leadingCoeff_linePoly hh_hom hh_ev y, MvPolynomial.eval_one_esymm]
    simp
  have hcard_roots : q.roots.card = k := by
    rw [← hq_deg, hq_sp.natDegree_eq_card_roots]
  let P : Polynomial ℝ :=
    Polynomial.C q.leadingCoeff * (q.roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod
  have hray_eq : MvPolynomial.rayPoly (esymmSlicePoly n k) x = P :=
    Polynomial.funext fun s ↦ by
      rw [MvPolynomial.eval_rayPoly]
      rcases eq_or_ne s 0 with rfl | hs
      · rw [zero_smul, eval_zero_esymmSlicePoly]
        simp [P, hq_lc, Polynomial.eval_multiset_prod]
      · rw [eval_esymmSlicePoly]
        have hvec : (fun o : Option (Fin n) ↦
            Option.elim o (1 - ∑ i : Fin n, (s • x) i) (fun i ↦ 1 + (s • x) i)) =
            s • (s⁻¹ • e - y) := by
          ext o; cases o with
          | none =>
            simp only [Option.elim_none, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e, y,
              ← Finset.mul_sum]
            field_simp [hs]
          | some i =>
            simp only [Option.elim_some, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e, y]
            field_simp [hs]; ring
        rw [hvec, eval_smul_esymm, ← MvPolynomial.eval_linePoly]
        change s ^ k * Polynomial.eval s⁻¹ q = Polynomial.eval s P
        have heval_q : Polynomial.eval s⁻¹ q =
            q.leadingCoeff * (q.roots.map fun r ↦ s⁻¹ - r).prod := by
          conv_lhs => rw [hq_sp.eq_prod_roots]
          simp [Polynomial.eval_multiset_prod]
        rw [heval_q, ← mul_assoc, mul_comm (s ^ k) q.leadingCoeff, mul_assoc, ← hcard_roots,
          prod_multiset_one_sub_mul q.roots s hs]
        simp [P, Polynomial.eval_multiset_prod]
  rw [hray_eq]
  refine (Polynomial.Splits.C q.leadingCoeff).mul ?_
  induction q.roots using Multiset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | cons r t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hdeg1 : (1 - Polynomial.C r * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Polynomial.Splits.of_natDegree_le_one hdeg1).mul ih

/-- Affine-slice hyperbolicity cone identification: for `k ≤ n + 1`, `x` belongs to
`rzSet (esymmSlicePoly n k)` if and only if `(1 - ∑ x_i, 1 + x₁, …, 1 + xₙ)` belongs to the
hyperbolicity cone `hyperbolicityCone (esymm (Option (Fin n)) ℝ k) 1`. -/
theorem mem_rzSet_esymmSlicePoly_iff {n k : ℕ} (hk : k ≤ n + 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ rzSet (esymmSlicePoly n k) ↔
      (fun o : Option (Fin n) ↦
        Option.elim o (1 - ∑ i : Fin n, x.ofLp i) (fun i ↦ 1 + x.ofLp i)) ∈
        MvPolynomial.hyperbolicityCone
          (MvPolynomial.esymm (Option (Fin n)) ℝ k) (fun _ ↦ 1) := by
  have hk_card : k ≤ Fintype.card (Option (Fin n)) := by simpa [add_comm] using hk
  have hh := MvPolynomial.isHyperbolic_esymm (ι := Option (Fin n)) hk_card
  rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff,
    MvPolynomial.mem_hyperbolicityCone_iff_eval_ne_zero hh]
  have hshift : ∀ {τ : ℝ}, 0 < 1 + τ →
      ((fun o : Option (Fin n) ↦
          Option.elim o (1 - ∑ i : Fin n, x.ofLp i) (fun i ↦ 1 + x.ofLp i)) +
        τ • (fun _ : Option (Fin n) ↦ (1 : ℝ))) =
      (1 + τ) • (fun o : Option (Fin n) ↦
        Option.elim o (1 - ∑ i : Fin n, ((1 + τ)⁻¹ • x.ofLp) i)
          (fun i ↦ 1 + ((1 + τ)⁻¹ • x.ofLp) i)) := fun {τ} h1τ ↦ by
    ext o; cases o with
    | none =>
      simp only [Pi.add_apply, Pi.smul_apply, Option.elim_none, smul_eq_mul, ← Finset.mul_sum]
      field_simp [h1τ.ne']; ring
    | some i =>
      simp only [Pi.add_apply, Pi.smul_apply, Option.elim_some, smul_eq_mul]
      field_simp [h1τ.ne']; ring
  refine ⟨fun hx τ hτ ↦ ?_, fun hcone s hs ↦ ?_⟩
  · have h1τ : 0 < 1 + τ := by linarith
    rw [hshift h1τ, eval_smul_esymm, ← eval_esymmSlicePoly, ← MvPolynomial.eval_rayPoly]
    refine mul_ne_zero (pow_ne_zero k h1τ.ne') ?_
    exact hx (1 + τ)⁻¹ ⟨inv_nonneg.mpr h1τ.le, inv_lt_one_of_one_lt₀ (by linarith)⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [MvPolynomial.eval_rayPoly, zero_smul, eval_zero_esymmSlicePoly]
      exact (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
    · have hτ_pos : 0 < s⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hs_pos).mpr hs.2)
      have h1 := hcone (s⁻¹ - 1) hτ_pos
      have h1τ : 0 < 1 + (s⁻¹ - 1) := by linarith
      have heq_inv : (1 + (s⁻¹ - 1))⁻¹ = s := by
        rw [show 1 + (s⁻¹ - 1) = s⁻¹ by ring, inv_inv]
      rw [hshift h1τ, eval_smul_esymm, ← eval_esymmSlicePoly, heq_inv,
        ← MvPolynomial.eval_rayPoly] at h1
      exact right_ne_zero_of_mul h1

/-- **Nested slice inclusions (`\mathcal{R}(p_{k+1}) ⊆ \mathcal{R}(p_k)`)**: For
`k + 1 ≤ n + 1`, `rzSet (esymmSlicePoly n (k + 1)) ⊆ rzSet (esymmSlicePoly n k)`. -/
theorem rzSet_esymmSlicePoly_subset {n k : ℕ} (hk : k + 1 ≤ n + 1) :
    rzSet (esymmSlicePoly n (k + 1)) ⊆ rzSet (esymmSlicePoly n k) := by
  intro x hx
  rw [mem_rzSet_esymmSlicePoly_iff hk] at hx
  rw [mem_rzSet_esymmSlicePoly_iff (Nat.le_of_succ_le hk)]
  exact MvPolynomial.hyperbolicityCone_esymm_subset (by simpa [add_comm] using hk) hx

private lemma two_mul_eval_esymm_two {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    2 * MvPolynomial.eval y (MvPolynomial.esymm ι ℝ 2) =
      (∑ o : ι, y o) ^ 2 - ∑ o : ι, y o ^ 2 := by
  classical
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val, Finset.mul_sum]
  have hterm : ∀ t ∈ (Finset.univ : Finset ι).powersetCard 2,
      2 * (∏ o ∈ t, y o) =
        ∑ p : ι × ι, if p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 ≠ p.2 then y p.1 * y p.2 else 0 := by
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    have hsub : (∑ p : ι × ι,
        if p.1 ∈ ({a, b} : Finset ι) ∧ p.2 ∈ ({a, b} : Finset ι) ∧ p.1 ≠ p.2
        then y p.1 * y p.2 else 0) =
        ∑ p ∈ ({a, b} : Finset ι) ×ˢ ({a, b} : Finset ι),
          if p.1 ≠ p.2 then y p.1 * y p.2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_product] at hp
        simp [hp.1, hp.2]
      · intro p _ hp
        rw [Finset.mem_product] at hp
        split_ifs with h
        · exact (hp ⟨h.1, h.2.1⟩).elim
        · rfl
    rw [hsub, Finset.prod_pair hab, Finset.sum_product, Finset.sum_pair hab,
      Finset.sum_pair hab, Finset.sum_pair hab]
    simp [hab, hab.symm]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hoff : (∑ x : ι × ι, ∑ t ∈ (Finset.univ : Finset ι).powersetCard 2,
      if x.1 ∈ t ∧ x.2 ∈ t ∧ x.1 ≠ x.2 then y x.1 * y x.2 else 0) =
      ∑ x : ι × ι, if x.1 ≠ x.2 then y x.1 * y x.2 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · simp [hp]
    · rw [Finset.sum_eq_single ({p.1, p.2} : Finset ι)]
      · simp [hp]
      · intro t ht hne
        split_ifs with h
        · exfalso; apply hne
          refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> [exact h.1; exact h.2.1]
          · rw [(Finset.mem_powersetCard.mp ht).2, Finset.card_pair hp]
        · rfl
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp⟩
  rw [hoff]
  have hsq : (∑ o : ι, y o) ^ 2 = ∑ p : ι × ι, y p.1 * y p.2 := by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  have hdiag : (∑ o : ι, y o ^ 2) = ∑ p : ι × ι, if p.1 = p.2 then y p.1 * y p.2 else 0 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [pow_two]
  rw [hsq, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 = p.2 <;> simp [hp]

/-- Upper-triangular quadratic form identity:
`∑_{i ≤ j} a_i a_j = ((∑_i a_i²) + (∑_i a_i)²) / 2`. -/
theorem sum_filter_le_mul_eq {n : ℕ} (a : Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
      a p.1 * a p.2) = ((∑ i : Fin n, a i ^ 2) + (∑ i : Fin n, a i) ^ 2) / 2 := by
  have hsq : (∑ i : Fin n, a i) ^ 2 = ∑ p : Fin n × Fin n, a p.1 * a p.2 := by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  have hsplit1 : (∑ p : Fin n × Fin n, a p.1 * a p.2) =
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2), a p.1 * a p.2) +
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ ¬ p.1 ≤ p.2),
        a p.1 * a p.2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
      (fun p ↦ a p.1 * a p.2)).symm
  have hswap : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ ¬ p.1 ≤ p.2),
      a p.1 * a p.2) =
      ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 < q.2),
        a q.1 * a q.2 := by
    refine Finset.sum_bij' (fun p _ ↦ (p.2, p.1)) (fun q _ ↦ (q.2, q.1))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun p _ ↦ mul_comm (a p.1) (a p.2))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢; exact hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq ⊢; exact hq
  have hsplit2 : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
      a p.1 * a p.2) =
      (∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).filter
        (fun p ↦ p.1 = p.2), a p.1 * a p.2) +
      (∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).filter
        (fun p ↦ ¬ p.1 = p.2), a p.1 * a p.2) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n ↦ p.1 = p.2) _).symm
  have hdiag : (∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).filter
      (fun p ↦ p.1 = p.2), a p.1 * a p.2) = ∑ i : Fin n, a i ^ 2 := by
    rw [Finset.filter_filter]
    have hfeq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2 ∧ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨i, rfl, h.2⟩,
        fun ⟨k, hk1, hk2⟩ ↦ by subst hk1 hk2; exact ⟨le_rfl, rfl⟩⟩
    rw [hfeq, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    exact Finset.sum_congr rfl fun i _ ↦ (pow_two (a i)).symm
  have hlt_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).filter
      (fun p ↦ ¬ p.1 = p.2) =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 < q.2) := by
    ext p; simp [lt_iff_le_and_ne]
  rw [hdiag, hlt_eq] at hsplit2
  linarith [hsq, hsplit1, hswap, hsplit2]

/-- Strict positivity of the quadratic form `∑_{i ≤ j} a_i a_j > 0` for every nonzero `a ≠ 0`. -/
theorem sum_filter_le_mul_pos {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    0 < ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
      a p.1 * a p.2 := by
  have hex : ∃ i : Fin n, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hsq_pos : 0 < ∑ j : Fin n, a j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun j ↦ a j ^ 2)
        (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i))
  rw [sum_filter_le_mul_eq]
  linarith [sq_nonneg (∑ j : Fin n, a j)]

/-- **Explicit quadratic formula (`p₂(x) = n(n+1)/2 - ∑_{i ≤ j} x_i x_j`)**: Pointwise evaluation
of `esymmSlicePoly n 2` for every `x : Fin n → ℝ`. -/
theorem eval_esymmSlicePoly_two (n : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (esymmSlicePoly n 2) =
      (n * (n + 1) : ℝ) / 2 -
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
          x p.1 * x p.2 := by
  let y : Option (Fin n) → ℝ :=
    fun o ↦ Option.elim o (1 - ∑ i : Fin n, x i) (fun i ↦ 1 + x i)
  have h2 := two_mul_eval_esymm_two y
  have hsum_y : (∑ o : Option (Fin n), y o) = (n : ℝ) + 1 := by
    rw [Fintype.sum_option]; dsimp [y]; rw [Finset.sum_add_distrib]; simp; ring
  have hsq_y : (∑ o : Option (Fin n), y o ^ 2) =
      ((n : ℝ) + 1) + (∑ i : Fin n, x i) ^ 2 + ∑ i : Fin n, x i ^ 2 := by
    rw [Fintype.sum_option]
    have hsome : (∑ i : Fin n, (1 + x i) ^ 2) =
        (n : ℝ) + 2 * (∑ i : Fin n, x i) + ∑ i : Fin n, x i ^ 2 := by
      have hexp : ∀ i : Fin n, (1 + x i) ^ 2 = 1 + 2 * x i + x i ^ 2 := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [y]
    rw [hsome]
    ring
  rw [eval_esymmSlicePoly, sum_filter_le_mul_eq]
  change MvPolynomial.eval y (MvPolynomial.esymm (Option (Fin n)) ℝ 2) = _
  rw [hsum_y, hsq_y] at h2
  linarith

/-- **Appendix C Proposition (boundedness)**: For `2 ≤ k` and `k ≤ n + 1`, the rigidly convex set
`rzSet (esymmSlicePoly n k)` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_rzSet_esymmSlicePoly {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    Bornology.IsBounded (rzSet (esymmSlicePoly n k)) := by
  have h2n : 2 ≤ n + 1 := hk2.trans hkn
  have hn_pos : 1 ≤ n := by omega
  have hbdd2 : Bornology.IsBounded (rzSet (esymmSlicePoly n 2)) := by
    rw [isBounded_rzSet_iff,
      MvPolynomial.isBounded_rigidlyConvexSet_iff (isRealZero_esymmSlicePoly h2n)]
    intro a ha
    set b : ℝ := ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
      a p.1 * a p.2
    have hb_pos : 0 < b := sum_filter_le_mul_pos ha
    have hc_pos : 0 < (n * (n + 1) : ℝ) / 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      positivity
    let s : ℝ := Real.sqrt (((n * (n + 1) : ℝ) / 2) / b)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hc_pos hb_pos)
    refine ⟨s, hs_pos, ?_⟩
    rw [Polynomial.IsRoot, MvPolynomial.eval_rayPoly, eval_esymmSlicePoly_two]
    have hmul : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2),
        (s • a) p.1 * (s • a) p.2) = s ^ 2 * b := by
      dsimp only [b, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hmul, Real.sq_sqrt (div_pos hc_pos hb_pos).le, div_mul_cancel₀ _ hb_pos.ne', sub_self]
  have hsub : ∀ m : ℕ, m + 2 ≤ n + 1 →
      rzSet (esymmSlicePoly n (m + 2)) ⊆ rzSet (esymmSlicePoly n 2) := by
    intro m; induction m with
    | zero => intro _; exact Subset.rfl
    | succ m ih =>
      intro hm
      have hsucc : (m + 2) + 1 ≤ n + 1 := by omega
      exact (rzSet_esymmSlicePoly_subset hsucc).trans (ih (Nat.le_of_succ_le hsucc))
  have hk_eq : k = (k - 2) + 2 := by omega
  rw [hk_eq]
  exact hbdd2.subset (hsub (k - 2) (by omega))

/-- **Appendix C Proposition (compactness)**: For `2 ≤ k` and `k ≤ n + 1`,
`rzSet (esymmSlicePoly n k)` is compact. -/
theorem isCompact_rzSet_esymmSlicePoly {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    IsCompact (rzSet (esymmSlicePoly n k)) :=
  isCompact_rzSet (isRealZero_esymmSlicePoly hkn) (isBounded_rzSet_esymmSlicePoly hk2 hkn)

end Papers.arxiv_2403_02095
