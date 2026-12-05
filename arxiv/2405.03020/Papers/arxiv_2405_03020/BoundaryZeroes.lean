module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Vavitsas, Konstantinos Zarvalis,
   "Non‐cyclicity and polynomials in Dirichlet‐type spaces of the unit ball", arXiv:2405.03020v1,
   https://arxiv.org/abs/2405.03020v1, DOI: https://doi.org/10.1112/blms.13176. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.BoundaryZeroSet
public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.ComplexTangential
public import PaperLib.Geometry.RealAlgebraic.CellDecomposition

/-!
# Boundary Zeroes of Zero-Free Polynomials on the Unit Ball

This module formalizes Section 1.3 (Theorem 1) and Sections 2.2–2.3 of Dimitrios Vavitsas and
Konstantinos Zarvalis, *"Non-cyclicity and polynomials in Dirichlet-type spaces of the unit
ball"* (`arXiv:2405.03020v1`).

For a multivariate complex polynomial $p \in \mathbb{C}[z_1, \dots, z_n]$ that has no zeroes in
the open unit ball $\mathbb{B}_n \subset \mathbb{C}^n$, its boundary zero set
$\mathcal{Z}(p) \cap \mathbb{S}_n$ is cut out in real coordinates $\mathbb{R}^{2n}$ by three
real polynomial equations ($\mathrm{Re}\, p = 0$, $\mathrm{Im}\, p = 0$, and
$\sum_{i=1}^{2n} y_i^2 - 1 = 0$), hence is a real algebraic (and semialgebraic) set. Applying
semialgebraic Nash cell decomposition together with complex-tangentiality of real-analytic maps
into the boundary zero locus of a ball-zero-free polynomial and Rudin's dimension bound yields a
finite pairwise-disjoint decomposition of $\mathcal{Z}(p) \cap \mathbb{S}_n$ into Nash
submanifolds $M_i \subseteq \mathbb{R}^{2n}$ of real dimension $m_i \le n - 1$, each Nash
diffeomorphic to $(-1, 1)^{m_i}$ via a real-analytic, complex-tangential parameterization.

## Main declarations

- `Papers.arxiv_2405_03020.zeroSet`, `Papers.arxiv_2405_03020.boundaryZeroSet`: the zero set
  $\mathcal{Z}(p)$ and boundary zero set $\mathcal{Z}(p) \cap \mathbb{S}_n$ of
  $p \in \mathbb{C}[z_1, \dots, z_n]$ in `EuclideanSpace ℂ (Fin n)`.
- `Papers.arxiv_2405_03020.IsZeroFreeOnBall`: non-vanishing of $p$ on the open unit ball
  `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`.
- `Papers.arxiv_2405_03020.rePoly`, `Papers.arxiv_2405_03020.imPoly`,
  `Papers.arxiv_2405_03020.spherePoly`: real polynomials in `MvPolynomial (Fin (2 * n)) ℝ`
  defining $\mathrm{Re}\, p = 0$, $\mathrm{Im}\, p = 0$, and $\|z\|^2 - 1 = 0$.
- `Papers.arxiv_2405_03020.isSemialgebraic_boundaryZeroSet`: semialgebraicity of the real
  coordinate image of `boundaryZeroSet p` in `Fin (2 * n) → ℝ`.
- `Papers.arxiv_2405_03020.boundaryZeroSet_nash_cell_properties`: real-analyticity,
  complex-tangentiality, non-singularity, and the real dimension bound $d \le n - 1$ on every
  open-cube Nash cell of `boundaryZeroSet p`.
- `Papers.arxiv_2405_03020.theorem_zeroset`: Theorem 1, decomposing the boundary zero set into
  finitely many pairwise-disjoint Nash submanifolds Nash-diffeomorphic to open hypercubes
  $(-1, 1)^{m_i}$ with $m_i \le n - 1$ and real-analytic, complex-tangential parameterizations.
- `Papers.arxiv_2405_03020.theorem_zeroset_finite_of_dim_zero`,
  `Papers.arxiv_2405_03020.theorem_zeroset_finite_of_le_one`: finiteness of `boundaryZeroSet p`
  when all cells are $0$-dimensional (in particular for $n \le 1$).

## Source correspondence

Source paper (`arXiv:2405.03020v1`):
- Section 1.2–1.3: `zeroSet`, `boundaryZeroSet`, `IsZeroFreeOnBall`, and Theorem 1
  (`theorem_zeroset`, `theorem_zeroset_finite_of_dim_zero`).
- Section 2.2: `rePoly`, `imPoly`, `spherePoly`,
  `mem_image_euclideanComplexToReal_boundaryZeroSet_iff`, and `isSemialgebraic_boundaryZeroSet`.
- Section 2.3: `boundaryZeroSet_nash_cell_properties`,
  `boundaryZeroSet_nash_cell_dim_ne_sphere_dim`, and proof of `theorem_zeroset`.
-/

@[expose] public section

open Filter Function MvPolynomial Set Topology

namespace Papers.arxiv_2405_03020

/-! ### 1. Zero Sets and Boundary Zeroes on the Unit Ball -/

section ZeroSets

/-- The zero set $\mathcal{Z}(p) = \{z \in \mathbb{C}^n : p(z) = 0\}$ of a multivariate complex
polynomial `p : MvPolynomial (Fin n) ℂ` in `EuclideanSpace ℂ (Fin n)`. -/
def zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | MvPolynomial.eval z.ofLp p = 0}

/-- Definitional unfolding of `zeroSet`. -/
theorem zeroSet_def {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    zeroSet p = {z | MvPolynomial.eval z.ofLp p = 0} :=
  rfl

/-- Membership characterization for `zeroSet`. -/
@[simp]
theorem mem_zeroSet_iff {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ zeroSet p ↔ MvPolynomial.eval z.ofLp p = 0 :=
  Iff.rfl

/-- The set of boundary zeroes $\mathcal{Z}(p) \cap \mathbb{S}_n$ of a multivariate complex
polynomial `p : MvPolynomial (Fin n) ℂ` on the unit sphere of `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def boundaryZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  zeroSet p ∩ Metric.sphere 0 1

/-- Definitional unfolding of `boundaryZeroSet`. -/
theorem boundaryZeroSet_def {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    boundaryZeroSet p = zeroSet p ∩ Metric.sphere 0 1 :=
  rfl

/-- Membership characterization for `boundaryZeroSet`. -/
@[simp]
theorem mem_boundaryZeroSet_iff {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ boundaryZeroSet p ↔
      MvPolynomial.eval z.ofLp p = 0 ∧ z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Iff.rfl

/-- Rewriting `boundaryZeroSet p` with the sphere on the left. -/
theorem boundaryZeroSet_eq_sphere_inter {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    boundaryZeroSet p =
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ {z | MvPolynomial.eval z.ofLp p = 0} :=
  Set.inter_comm _ _

/-- `boundaryZeroSet p` is contained in `zeroSet p`. -/
theorem boundaryZeroSet_subset_zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    boundaryZeroSet p ⊆ zeroSet p :=
  Set.inter_subset_left

/-- `boundaryZeroSet p` is contained in the unit sphere `Metric.sphere 0 1`. -/
theorem boundaryZeroSet_subset_sphere {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    boundaryZeroSet p ⊆ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Set.inter_subset_right

/-- A multivariate complex polynomial `p : MvPolynomial (Fin n) ℂ` is *zero-free on the open unit
ball* if $p(z) \ne 0$ for every $z \in \mathbb{B}_n$. -/
def IsZeroFreeOnBall {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, MvPolynomial.eval z.ofLp p ≠ 0

/-- Definitional unfolding of `IsZeroFreeOnBall`. -/
theorem isZeroFreeOnBall_def {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    IsZeroFreeOnBall p =
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, MvPolynomial.eval z.ofLp p ≠ 0 :=
  rfl

/-- Characterization of `IsZeroFreeOnBall`. -/
@[simp]
theorem isZeroFreeOnBall_iff {n : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    IsZeroFreeOnBall p ↔
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, MvPolynomial.eval z.ofLp p ≠ 0 :=
  Iff.rfl

/-- If `p` is zero-free on the open unit ball, then `boundaryZeroSet p` is a $(Z)$-set for the
ball algebra $A(\mathbb{B}_n)$. -/
theorem isBallZeroSet_boundaryZeroSet {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : IsZeroFreeOnBall p) : Complex.IsBallZeroSet (boundaryZeroSet p) := by
  rw [boundaryZeroSet_eq_sphere_inter]
  exact Complex.isBallZeroSet_sphere_inter_mvPolynomial p hp

/-- The boundary zero set of any polynomial is compact. -/
theorem isCompact_boundaryZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    IsCompact (boundaryZeroSet p) := by
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval z.ofLp p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      have hcoord : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ z.ofLp i) :=
        (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℂ).continuous
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul hcoord
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).inter_left
    (isClosed_singleton.preimage hcont)

end ZeroSets

/-! ### 2. Realification and Semialgebraicity of Boundary Zero Sets -/

section Semialgebraic

/-- The complex-coefficient linear polynomial $y_{2j} + i y_{2j+1}$ representing the $j$-th
complex coordinate in `Fin (2 * n) → ℝ`. -/
noncomputable def complexVarPoly {n : ℕ} (j : Fin n) : MvPolynomial (Fin (2 * n)) ℂ :=
  MvPolynomial.X ⟨2 * j.val, by omega⟩ + MvPolynomial.X ⟨2 * j.val + 1, by omega⟩ *
    MvPolynomial.C Complex.I

/-- Evaluating `complexVarPoly j` at real coordinates `y` recovers the $j$-th complex coordinate
of `(Complex.euclideanComplexToReal n).symm y`. -/
theorem eval_ofReal_complexVarPoly {n : ℕ} (y : Fin (2 * n) → ℝ) (j : Fin n) :
    MvPolynomial.eval (fun i : Fin (2 * n) ↦ (y i : ℂ)) (complexVarPoly j) =
      ((Complex.euclideanComplexToReal n).symm y).ofLp j := by
  apply Complex.ext <;>
    simp [complexVarPoly, Complex.euclideanComplexToReal_symm_apply,
      TauCeti.complexPiEquivRealPi_symm_apply]

/-- Substitution of $z_j = y_{2j} + i y_{2j+1}$ into `p : MvPolynomial (Fin n) ℂ`, yielding a
complex polynomial in $2n$ real variables. -/
noncomputable def complexifyMvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (2 * n)) ℂ :=
  MvPolynomial.bind₁ complexVarPoly p

/-- Evaluating `complexifyMvPolynomial p` at real coordinates `y` equals evaluating `p` at
`((Complex.euclideanComplexToReal n).symm y).ofLp`. -/
theorem eval_ofReal_complexifyMvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (y : Fin (2 * n) → ℝ) :
    MvPolynomial.eval (fun i : Fin (2 * n) ↦ (y i : ℂ)) (complexifyMvPolynomial p) =
      MvPolynomial.eval ((Complex.euclideanComplexToReal n).symm y).ofLp p := by
  have hvars :
      (fun j : Fin n ↦
        MvPolynomial.eval (fun i : Fin (2 * n) ↦ (y i : ℂ)) (complexVarPoly j)) =
      ((Complex.euclideanComplexToReal n).symm y).ofLp :=
    funext (eval_ofReal_complexVarPoly y)
  calc
    MvPolynomial.eval (fun i : Fin (2 * n) ↦ (y i : ℂ)) (complexifyMvPolynomial p)
        = MvPolynomial.eval
            (fun j : Fin n ↦
              MvPolynomial.eval (fun i : Fin (2 * n) ↦ (y i : ℂ)) (complexVarPoly j)) p := by
          simp only [complexifyMvPolynomial, ← MvPolynomial.coe_aeval_eq_eval]
          exact MvPolynomial.aeval_bind₁
            (fun i : Fin (2 * n) ↦ (y i : ℂ)) complexVarPoly p
    _ = MvPolynomial.eval ((Complex.euclideanComplexToReal n).symm y).ofLp p := by rw [hvars]

/-- The real polynomial $\mathrm{Re}\, p \in \mathbb{R}[y_0, \dots, y_{2n-1}]$ obtained by
taking the real parts of the coefficients of `complexifyMvPolynomial p`. -/
noncomputable def rePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∑ d ∈ (complexifyMvPolynomial p).support,
    MvPolynomial.monomial d ((complexifyMvPolynomial p).coeff d).re

/-- The real polynomial $\mathrm{Im}\, p \in \mathbb{R}[y_0, \dots, y_{2n-1}]$ obtained by
taking the imaginary parts of the coefficients of `complexifyMvPolynomial p`. -/
noncomputable def imPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∑ d ∈ (complexifyMvPolynomial p).support,
    MvPolynomial.monomial d ((complexifyMvPolynomial p).coeff d).im

/-- Evaluating `rePoly p` at `y : Fin (2 * n) → ℝ` gives the real part of `p` evaluated at
`(Complex.euclideanComplexToReal n).symm y`. -/
theorem eval_rePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (y : Fin (2 * n) → ℝ) :
    MvPolynomial.eval y (rePoly p) =
      (MvPolynomial.eval ((Complex.euclideanComplexToReal n).symm y).ofLp p).re := by
  have hmon (d : Fin (2 * n) →₀ ℕ) :
      ∏ i ∈ d.support, (y i : ℂ) ^ d i = ((∏ i ∈ d.support, y i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [← eval_ofReal_complexifyMvPolynomial, rePoly, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, hmon, Complex.re_mul_ofReal]
  rfl

/-- Evaluating `imPoly p` at `y : Fin (2 * n) → ℝ` gives the imaginary part of `p` evaluated at
`(Complex.euclideanComplexToReal n).symm y`. -/
theorem eval_imPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (y : Fin (2 * n) → ℝ) :
    MvPolynomial.eval y (imPoly p) =
      (MvPolynomial.eval ((Complex.euclideanComplexToReal n).symm y).ofLp p).im := by
  have hmon (d : Fin (2 * n) →₀ ℕ) :
      ∏ i ∈ d.support, (y i : ℂ) ^ d i = ((∏ i ∈ d.support, y i ^ d i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [← eval_ofReal_complexifyMvPolynomial, imPoly, map_sum, MvPolynomial.eval_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, hmon, Complex.im_mul_ofReal]
  rfl

/-- The defining real polynomial $\sum_{i=0}^{2n-1} y_i^2 - 1 \in \mathbb{R}[y_0, \dots, y_{2n-1}]$
of the unit sphere $\mathbb{S}_n \subset \mathbb{R}^{2n}$. -/
noncomputable def spherePoly (n : ℕ) : MvPolynomial (Fin (2 * n)) ℝ :=
  (∑ i : Fin (2 * n), MvPolynomial.X i ^ 2) - 1

/-- Evaluating `spherePoly n` at `y : Fin (2 * n) → ℝ` yields `∑ i, (y i) ^ 2 - 1`. -/
theorem eval_spherePoly {n : ℕ} (y : Fin (2 * n) → ℝ) :
    MvPolynomial.eval y (spherePoly n) = (∑ i : Fin (2 * n), (y i) ^ 2) - 1 := by
  simp [spherePoly]

/-- Characterization of the real coordinate image `(Complex.euclideanComplexToReal n) ''
boundaryZeroSet p` as the common real zero locus of `rePoly p`, `imPoly p`, and `spherePoly n`. -/
theorem mem_image_euclideanComplexToReal_boundaryZeroSet_iff {n : ℕ}
    {p : MvPolynomial (Fin n) ℂ} {y : Fin (2 * n) → ℝ} :
    y ∈ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p ↔
      MvPolynomial.eval y (rePoly p) = 0 ∧
      MvPolynomial.eval y (imPoly p) = 0 ∧
      MvPolynomial.eval y (spherePoly n) = 0 := by
  rw [(Complex.euclideanComplexToReal n).image_eq_preimage_symm, Set.mem_preimage,
    mem_boundaryZeroSet_iff, Complex.symm_mem_sphere_zero_one_iff, Complex.ext_iff, ← eval_rePoly,
    ← eval_imPoly, eval_spherePoly, sub_eq_zero]
  simp [and_assoc]

/-- In real coordinates `Fin (2 * n) → ℝ`, the boundary zero set
`(Complex.euclideanComplexToReal n) '' boundaryZeroSet p` is semialgebraic. -/
theorem isSemialgebraic_boundaryZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    TauCeti.IsSemialgebraic ((Complex.euclideanComplexToReal n) '' boundaryZeroSet p) := by
  have heq : (Complex.euclideanComplexToReal n) '' boundaryZeroSet p =
      {y : Fin (2 * n) → ℝ | MvPolynomial.eval y (rePoly p) = 0} ∩
        ({y : Fin (2 * n) → ℝ | MvPolynomial.eval y (imPoly p) = 0} ∩
          {y : Fin (2 * n) → ℝ | MvPolynomial.eval y (spherePoly n) = 0}) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_image_euclideanComplexToReal_boundaryZeroSet_iff]
  rw [heq]
  exact (TauCeti.isSemialgebraic_eval_eq_zero _).inter
    ((TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_eq_zero _))

end Semialgebraic

/-! ### 3. Complex Tangentiality and Dimension Bound on Nash Cells -/

section CellProperties

/-- Any map `φ : α → Fin (2 * n) → ℝ` sending `U` into
`(Complex.euclideanComplexToReal n) '' boundaryZeroSet p` lifts via
`(Complex.euclideanComplexToReal n).symm` into `Metric.sphere 0 1`. -/
theorem mapsTo_lift_sphere_of_subset_image_boundaryZeroSet {α : Type*} {n : ℕ}
    {p : MvPolynomial (Fin n) ℂ} {U : Set α} {φ : α → Fin (2 * n) → ℝ}
    (hsub : φ '' U ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p) :
    Set.MapsTo ((Complex.euclideanComplexToReal n).symm ∘ φ) U
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  intro x hx
  have hy : φ x ∈ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p :=
    hsub (Set.mem_image_of_mem φ hx)
  obtain ⟨z, hz, hzy⟩ := hy
  have hl : (Complex.euclideanComplexToReal n).symm (φ x) = z := by
    rw [← hzy, ContinuousLinearEquiv.symm_apply_apply]
  simpa [Function.comp_apply, hl] using hz.2

/-- Any map `φ : α → Fin (2 * n) → ℝ` sending `U` into
`(Complex.euclideanComplexToReal n) '' boundaryZeroSet p` lifts to a map on which `p` vanishes. -/
theorem eval_lift_eq_zero_of_subset_image_boundaryZeroSet {α : Type*} {n : ℕ}
    {p : MvPolynomial (Fin n) ℂ} {U : Set α} {φ : α → Fin (2 * n) → ℝ}
    (hsub : φ '' U ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p) :
    ∀ x ∈ U, MvPolynomial.eval (((Complex.euclideanComplexToReal n).symm ∘ φ) x).ofLp p = 0 := by
  intro x hx
  have hy : φ x ∈ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p :=
    hsub (Set.mem_image_of_mem φ hx)
  obtain ⟨z, hz, hzy⟩ := hy
  have hl : (Complex.euclideanComplexToReal n).symm (φ x) = z := by
    rw [← hzy, ContinuousLinearEquiv.symm_apply_apply]
  simpa [Function.comp_apply, hl] using hz.1

/-- For a polynomial `p` zero-free on the open unit ball, every Nash diffeomorphism
`φ : (Fin d → ℝ) → Fin (2 * n) → ℝ` from `RealAlgebraic.openCube d` onto a subset `M` of
`(Complex.euclideanComplexToReal n) '' boundaryZeroSet p` lifts to a real-analytic,
complex-tangential, non-singular map into `EuclideanSpace ℂ (Fin n)` and satisfies `d ≤ n - 1`. -/
theorem boundaryZeroSet_nash_cell_properties {n d : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : IsZeroFreeOnBall p) {M : Set (Fin (2 * n) → ℝ)}
    {φ : (Fin d → ℝ) → Fin (2 * n) → ℝ}
    (hφ : RealAlgebraic.IsNashDiffeomorphismOn d d φ (RealAlgebraic.openCube d) M)
    (hM_sub : M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p) :
    AnalyticOnNhd ℝ ((Complex.euclideanComplexToReal n).symm ∘ φ) (RealAlgebraic.openCube d) ∧
    Complex.IsComplexTangentialOn ((Complex.euclideanComplexToReal n).symm ∘ φ)
      (RealAlgebraic.openCube d) ∧
    Complex.IsNonSingularOn ((Complex.euclideanComplexToReal n).symm ∘ φ)
      (RealAlgebraic.openCube d) ∧
    d ≤ n - 1 := by
  have hsub :
      φ '' RealAlgebraic.openCube d ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p :=
    hφ.bijOn.image_eq ▸ hM_sub
  have hana :
      AnalyticOnNhd ℝ ((Complex.euclideanComplexToReal n).symm ∘ φ) (RealAlgebraic.openCube d) :=
    Complex.analyticOnNhd_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn hφ
      (RealAlgebraic.isOpen_openCube d)
  have hsphere :
      Set.MapsTo ((Complex.euclideanComplexToReal n).symm ∘ φ) (RealAlgebraic.openCube d)
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    mapsTo_lift_sphere_of_subset_image_boundaryZeroSet hsub
  have hvan :
      ∀ x ∈ RealAlgebraic.openCube d,
        MvPolynomial.eval (((Complex.euclideanComplexToReal n).symm ∘ φ) x).ofLp p = 0 :=
    eval_lift_eq_zero_of_subset_image_boundaryZeroSet hsub
  have hct :
      Complex.IsComplexTangentialOn ((Complex.euclideanComplexToReal n).symm ∘ φ)
        (RealAlgebraic.openCube d) :=
    Complex.inner_fderiv_eq_zero_of_analyticOnNhd_mvPolynomial (RealAlgebraic.isOpen_openCube d)
      hana hsphere hp hvan
  have hns :
      Complex.IsNonSingularOn ((Complex.euclideanComplexToReal n).symm ∘ φ)
        (RealAlgebraic.openCube d) :=
    Complex.isNonSingularOn_comp_euclideanComplexToReal_symm_of_isNashDiffeomorphismOn hφ
      (RealAlgebraic.isOpen_openCube d)
  have hdim : d ≤ n - 1 :=
    Complex.le_sub_one_of_isComplexTangentialOn_isNashDiffeomorphismOn_openCube hφ hsphere hct
  exact ⟨hana, hct, hns, hdim⟩

/-- When `1 ≤ n`, no open-cube Nash cell inside `(Complex.euclideanComplexToReal n) ''
boundaryZeroSet p` can have the sphere dimension `2 * n - 1`. -/
theorem boundaryZeroSet_nash_cell_dim_ne_sphere_dim {n d : ℕ} (hn : 1 ≤ n)
    {p : MvPolynomial (Fin n) ℂ} (hp : IsZeroFreeOnBall p) {M : Set (Fin (2 * n) → ℝ)}
    {φ : (Fin d → ℝ) → Fin (2 * n) → ℝ}
    (hφ : RealAlgebraic.IsNashDiffeomorphismOn d d φ (RealAlgebraic.openCube d) M)
    (hM_sub : M ⊆ (Complex.euclideanComplexToReal n) '' boundaryZeroSet p) :
    d ≠ 2 * n - 1 := by
  have hd : d ≤ n - 1 := (boundaryZeroSet_nash_cell_properties hp hφ hM_sub).2.2.2
  omega

end CellProperties

/-! ### 4. Decomposition of Boundary Zeroes (Theorem 1) -/

section Theorem1

/-- **Vavitsas–Zarvalis Theorem 1.**
Let $p \in \mathbb{C}[z_1, \dots, z_n]$ be a multivariate polynomial that is zero-free on the open
unit ball $\mathbb{B}_n$. Then in real coordinates $\mathbb{R}^{2n}$, the boundary zero set
$\mathcal{Z}(p) \cap \mathbb{S}_n$ is a finite pairwise-disjoint union $\bigsqcup_{i < k} M_i$ of
Nash submanifolds $M_i \subseteq \mathbb{R}^{2n}$ of dimensions $m_i \le n - 1$, each Nash
diffeomorphic to the open hypercube $(-1, 1)^{m_i}$ via a map $\varphi_i$ whose complex lift
$(-1, 1)^{m_i} \to \mathbb{S}_n \subset \mathbb{C}^n$ is real-analytic and complex-tangential. -/
theorem theorem_zeroset {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : IsZeroFreeOnBall p) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (M : Fin k → Set (Fin (2 * n) → ℝ))
      (φ : ∀ i : Fin k, (Fin (m i) → ℝ) → Fin (2 * n) → ℝ),
      (Complex.euclideanComplexToReal n) '' boundaryZeroSet p = (⋃ i : Fin k, M i) ∧
      Pairwise (Disjoint on M) ∧
      (∀ i : Fin k, m i ≤ n - 1) ∧
      (∀ i : Fin k, RealAlgebraic.IsNashSubmanifold (m i) (M i)) ∧
      (∀ i : Fin k,
        RealAlgebraic.IsNashDiffeomorphismOn (m i) (m i) (φ i)
          (RealAlgebraic.openCube (m i)) (M i)) ∧
      (∀ i : Fin k,
        AnalyticOnNhd ℝ ((Complex.euclideanComplexToReal n).symm ∘ φ i)
          (RealAlgebraic.openCube (m i))) ∧
      (∀ i : Fin k,
        Complex.IsComplexTangentialOn ((Complex.euclideanComplexToReal n).symm ∘ φ i)
          (RealAlgebraic.openCube (m i))) := by
  obtain ⟨k, m, M, φ, hunion, hdisj, _, hM_nash, _, hφ⟩ :=
    (isSemialgebraic_boundaryZeroSet p).exists_nash_openCube_partition
  have hcell (i : Fin k) :=
    boundaryZeroSet_nash_cell_properties hp (hφ i) (hunion ▸ Set.subset_iUnion M i)
  exact ⟨k, m, M, φ, hunion, hdisj, fun i ↦ (hcell i).2.2.2, hM_nash, hφ,
    fun i ↦ (hcell i).1, fun i ↦ (hcell i).2.1⟩

/-- If every cell in a finite open-cube Nash decomposition of `(Complex.euclideanComplexToReal n) ''
boundaryZeroSet p` has dimension `0`, then `boundaryZeroSet p` is finite. -/
theorem theorem_zeroset_finite_of_dim_zero {n k : ℕ} {p : MvPolynomial (Fin n) ℂ}
    {m : Fin k → ℕ} {M : Fin k → Set (Fin (2 * n) → ℝ)}
    {φ : ∀ i : Fin k, (Fin (m i) → ℝ) → Fin (2 * n) → ℝ}
    (hunion : (Complex.euclideanComplexToReal n) '' boundaryZeroSet p = ⋃ i : Fin k, M i)
    (hφ : ∀ i : Fin k,
      RealAlgebraic.IsNashDiffeomorphismOn (m i) (m i) (φ i) (RealAlgebraic.openCube (m i)) (M i))
    (hm0 : ∀ i : Fin k, m i = 0) :
    (boundaryZeroSet p).Finite := by
  have hcell_fin (i : Fin k) : (M i).Finite := by
    have hsub : IsEmpty (Fin (m i)) := by
      rw [hm0 i]
      exact Fin.isEmpty
    have hcube_fin : (RealAlgebraic.openCube (m i)).Finite := Set.toFinite _
    rw [← (hφ i).bijOn.image_eq]
    exact hcube_fin.image (φ i)
  have himg_fin : ((Complex.euclideanComplexToReal n) '' boundaryZeroSet p).Finite := by
    rw [hunion]
    exact Set.finite_iUnion hcell_fin
  exact himg_fin.of_finite_image (Complex.euclideanComplexToReal n).injective.injOn

/-- In complex dimensions `n ≤ 1`, every polynomial `p` zero-free on the open unit ball has
finitely many boundary zeroes. -/
theorem theorem_zeroset_finite_of_le_one {n : ℕ} (hn : n ≤ 1) {p : MvPolynomial (Fin n) ℂ}
    (hp : IsZeroFreeOnBall p) : (boundaryZeroSet p).Finite := by
  obtain ⟨k, m, M, φ, hunion, _, hm_le, _, hφ, _, _⟩ := theorem_zeroset hp
  exact theorem_zeroset_finite_of_dim_zero hunion hφ fun i ↦ by
    have hi := hm_le i
    omega

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: there exists a polynomial `p` zero-free on
the open unit ball whose boundary zero set is nonempty. -/
theorem exists_zeroFreeOnBall_nonempty_boundaryZeroSet_fin_two :
    ∃ p : MvPolynomial (Fin 2) ℂ, IsZeroFreeOnBall p ∧ (boundaryZeroSet p).Nonempty := by
  obtain ⟨p, γ, hp_ball, _, hγ⟩ := Complex.exists_zeroFree_mvPolynomial_and_curve_fin_two
  obtain ⟨_, hγ0_sphere, hγ0_van, _⟩ := hγ 0
  exact ⟨p, hp_ball, ⟨γ 0, hγ0_van, hγ0_sphere⟩⟩

end Theorem1

end Papers.arxiv_2405_03020
