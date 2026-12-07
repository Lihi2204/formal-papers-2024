module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v3), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
public import Papers.arxiv_2410_11678.TensorsAndReps
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Spatial Differential Calculus and Integration by Parts on $\mathbb{R}^d$

This module develops the spatial differential operators and compactly supported integration-by-parts
identities on $\mathbb{R}^d$ (`Space d`) underlying the multipole conservation laws of Erica
Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_11678.partialDeriv`, `iteratedPartial`, `laplacianField`,
  `polyharmonicOp`, `polyToField`, `coordMonomial`: spatial partial derivatives, Laplacian, and
  iterated polyharmonic operators on $\mathbb{R}^d$, intertwined with `MvPolynomial.pderiv` and
  `MvPolynomial.laplacian`.
* `Papers.arxiv_2410_11678.partialDeriv_comm`: symmetry of second-order spatial partial
  derivatives $\partial_a \partial_b G = \partial_b \partial_a G$ for $C^2$ scalar fields.
* `Papers.arxiv_2410_11678.integrable_and_integral_partialDeriv_eq_zero`,
  `integral_mul_partialDeriv_eq_neg`, `integral_mul_iteratedPartial_eq`,
  `integral_mul_laplacianField_eq`, `integral_mul_polyharmonicOp_eq`,
  `domainBoundaryFlux`, `ibpFluxVectorField`, `setIntegral_domain_mul_iteratedPartial_eq`:
  divergence theorem, compactly supported and bounded-domain iterated integration by parts on
  $\mathbb{R}^d$.

## Source correspondence

* Section 2 (`forme-frattoniche2.tex`, lines 104–143, `eqs. (4), (9)`): spatial differential
  operators and $k$-fold integration by parts.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Spatial partial derivatives and polynomial-to-field correspondence -/

/-- Directional partial derivative $\partial_i f(x)$ along the $i$-th standard basis vector of
$\mathbb{R}^d$. -/
noncomputable def partialDeriv (d : ℕ) (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialDeriv_def (d : ℕ) (i : Fin d) (f : Space d → ℝ) :
    partialDeriv d i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by
  unfold partialDeriv; rfl

@[simp]
theorem partialDeriv_apply (d : ℕ) (i : Fin d) (f : Space d → ℝ) (x : Space d) :
    partialDeriv d i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  unfold partialDeriv; rfl

/-- Iterated spatial partial derivative $\partial_{i_1} \dots \partial_{i_k} f$. -/
noncomputable def iteratedPartial (d : ℕ) :
    ∀ {k : ℕ}, (Fin k → Fin d) → (Space d → ℝ) → Space d → ℝ
  | 0, _, f => f
  | _ + 1, idx, f =>
    partialDeriv d (idx 0) (iteratedPartial d (fun s ↦ idx s.succ) f)

@[simp]
theorem iteratedPartial_zero (d : ℕ) (idx : Fin 0 → Fin d) (f : Space d → ℝ) :
    iteratedPartial d idx f = f := by
  unfold iteratedPartial; rfl

@[simp]
theorem iteratedPartial_succ (d k : ℕ) (idx : Fin (k + 1) → Fin d) (f : Space d → ℝ) :
    iteratedPartial d idx f =
      partialDeriv d (idx 0) (iteratedPartial d (fun s ↦ idx s.succ) f) := by
  conv_lhs => unfold iteratedPartial

/-- Spatial Laplacian $\Delta f = \sum_{i=1}^d \partial_i \partial_i f$ on $\mathbb{R}^d$. -/
noncomputable def laplacianField (d : ℕ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, partialDeriv d i (partialDeriv d i f) x

theorem laplacianField_def (d : ℕ) (f : Space d → ℝ) :
    laplacianField d f = fun x ↦ ∑ i : Fin d, partialDeriv d i (partialDeriv d i f) x := by
  unfold laplacianField; rfl

@[simp]
theorem laplacianField_apply (d : ℕ) (f : Space d → ℝ) (x : Space d) :
    laplacianField d f x = ∑ i : Fin d, partialDeriv d i (partialDeriv d i f) x := by
  unfold laplacianField; rfl

/-- Iterated polyharmonic operator $\Delta^m f$ on $\mathbb{R}^d$. -/
noncomputable def polyharmonicOp (d m : ℕ) (f : Space d → ℝ) : Space d → ℝ :=
  (laplacianField d)^[m] f

theorem polyharmonicOp_def (d m : ℕ) (f : Space d → ℝ) :
    polyharmonicOp d m f = (laplacianField d)^[m] f := by
  unfold polyharmonicOp; rfl

@[simp]
theorem polyharmonicOp_zero (d : ℕ) (f : Space d → ℝ) :
    polyharmonicOp d 0 f = f := by
  unfold polyharmonicOp; rfl

@[simp]
theorem polyharmonicOp_succ (d m : ℕ) (f : Space d → ℝ) :
    polyharmonicOp d (m + 1) f = polyharmonicOp d m (laplacianField d f) := by
  rw [polyharmonicOp_def, polyharmonicOp_def, Function.iterate_succ_apply]

/-- Evaluate a multivariate polynomial $p \in \mathbb{R}[X_1, \dots, X_d]$ as a smooth scalar
field on $\mathbb{R}^d$. -/
noncomputable def polyToField {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Space d) : ℝ :=
  MvPolynomial.eval (fun i ↦ x.ofLp i) p

theorem polyToField_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    polyToField p = fun x ↦ MvPolynomial.eval (fun i ↦ x.ofLp i) p := by
  unfold polyToField; rfl

@[simp]
theorem polyToField_apply {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Space d) :
    polyToField p x = MvPolynomial.eval (fun i ↦ x.ofLp i) p := by
  unfold polyToField; rfl

@[simp]
theorem polyToField_zero {d : ℕ} : polyToField (0 : MvPolynomial (Fin d) ℝ) = 0 := by
  ext x
  simp

@[simp]
theorem polyToField_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    polyToField (p + q) = polyToField p + polyToField q := by
  ext x
  simp

@[simp]
theorem polyToField_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    polyToField (p * q) = polyToField p * polyToField q := by
  ext x
  simp

@[simp]
theorem polyToField_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    polyToField (c • p) = c • polyToField p := by
  ext x
  simp [smul_eq_mul]

/-- The squared Euclidean norm $|x|^2 = \sum_i (x^i)^2$ as a polynomial field. -/
theorem normSq_polyToField {d : ℕ} (x : Space d) :
    polyToField (MvPolynomial.normSq (Fin d) ℝ) x = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  simp

/-- Every polynomial field on $\mathbb{R}^d$ is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_polyToField {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (polyToField p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hconst : polyToField (MvPolynomial.C (σ := Fin d) a) = fun _ ↦ a := by
      ext x; simp
    rw [hconst]
    exact contDiff_const
  | add p q hp hq =>
    rw [polyToField_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [polyToField_mul]
    have hX : polyToField (MvPolynomial.X (R := ℝ) i) = fun x : Space d ↦ x.ofLp i := by
      ext x; simp
    rw [hX]
    exact hp.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

/-- Every polynomial field on $\mathbb{R}^d$ is differentiable everywhere. -/
theorem differentiable_polyToField {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (polyToField p) :=
  ContDiff.differentiable (contDiff_polyToField p) (by simp)

/-- Spatial partial derivative $\partial_i$ of a polynomial field equals the field of the
formal partial derivative $\partial_{X_i} p$. -/
theorem partialDeriv_polyToField {d : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    partialDeriv d i (polyToField p) = polyToField (MvPolynomial.pderiv i p) := by
  ext x
  simp only [partialDeriv_apply]
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    have hconst : polyToField (MvPolynomial.C (σ := Fin d) a) = fun _ ↦ a := by
      ext y; simp
    rw [hconst]
    simp
  | add p q hp hq =>
    rw [polyToField_add,
      fderiv_add (differentiable_polyToField p x) (differentiable_polyToField q x)]
    rw [add_apply, hp x, hq x]
    simp
  | mul_X p j hp =>
    have hX : polyToField (MvPolynomial.X (R := ℝ) j) = fun y : Space d ↦ y.ofLp j := by
      ext y; simp
    have hX_diff : DifferentiableAt ℝ (fun y : Space d ↦ y.ofLp j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable x
    have hX_fderiv :
        fderiv ℝ (fun y : Space d ↦ y.ofLp j) x (EuclideanSpace.single i 1) =
          if j = i then 1 else 0 := by
      have hproj :
          fderiv ℝ (fun y : Space d ↦ y.ofLp j) x =
            (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv
      rw [hproj]
      simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    have hmul_fd :
        fderiv ℝ (fun y : Space d ↦ polyToField p y * y.ofLp j) x =
          polyToField p x • fderiv ℝ (fun y : Space d ↦ y.ofLp j) x +
            x.ofLp j • fderiv ℝ (polyToField p) x :=
      fderiv_mul (differentiable_polyToField p x) hX_diff
    rw [polyToField_mul, hX]
    change (fderiv ℝ (fun y : Space d ↦ polyToField p y * y.ofLp j) x)
      (EuclideanSpace.single i 1) = _
    rw [hmul_fd, add_apply, smul_apply, smul_apply, hp x, hX_fderiv]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, polyToField_add,
      polyToField_mul, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    split_ifs with hji
    · subst hji
      simp [polyToField_apply, MvPolynomial.eval_X]
      ring
    · simp [polyToField_apply, MvPolynomial.eval_X]
      ring

/-- Iterated spatial partial derivatives of a polynomial field correspond to `List.foldr pderiv`. -/
theorem iteratedPartial_polyToField {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (p : MvPolynomial (Fin d) ℝ),
      iteratedPartial d idx (polyToField p) =
        polyToField ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) p)
  | 0, _, p => by simp
  | _ + 1, idx, p => by
    simp only [iteratedPartial_succ, List.ofFn_succ, List.foldr_cons]
    rw [iteratedPartial_polyToField (fun s ↦ idx s.succ) p, partialDeriv_polyToField]

/-- The spatial Laplacian of a polynomial field equals the field of `MvPolynomial.laplacian p`. -/
theorem laplacianField_polyToField {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    laplacianField d (polyToField p) = polyToField (MvPolynomial.laplacian p) := by
  ext x
  simp only [laplacianField_apply, MvPolynomial.laplacian_apply, partialDeriv_polyToField,
    polyToField_apply, map_sum]

/-- Iterated spatial Laplacian $\Delta^m$ of a polynomial field equals the field of
`(MvPolynomial.laplacian)^[m] p`. -/
theorem polyharmonicOp_polyToField {d m : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    polyharmonicOp d m (polyToField p) = polyToField ((MvPolynomial.laplacian)^[m] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [polyharmonicOp_succ, laplacianField_polyToField, ih, ← Function.iterate_succ_apply]

/-- Coordinate monomial $x^{j_1} \dots x^{j_l}$ as a smooth scalar field on $\mathbb{R}^d$. -/
noncomputable def coordMonomial {d l : ℕ} (j : Fin l → Fin d) (x : Space d) : ℝ :=
  ∏ r : Fin l, x.ofLp (j r)

theorem coordMonomial_def {d l : ℕ} (j : Fin l → Fin d) :
    coordMonomial j = fun x ↦ ∏ r : Fin l, x.ofLp (j r) := by
  unfold coordMonomial; rfl

@[simp]
theorem coordMonomial_apply {d l : ℕ} (j : Fin l → Fin d) (x : Space d) :
    coordMonomial j x = ∏ r : Fin l, x.ofLp (j r) := by
  unfold coordMonomial; rfl

theorem coordMonomial_eq_polyToField {d l : ℕ} (j : Fin l → Fin d) :
    coordMonomial j = polyToField (∏ r : Fin l, MvPolynomial.X (R := ℝ) (j r)) := by
  ext x
  simp [coordMonomial_apply]

/-- Iterated formal partial differentiation vanishes when the number of derivatives exceeds the
homogeneous degree. -/
theorem foldr_pderiv_eq_zero_of_lt {d : ℕ} :
    ∀ (xs : List (Fin d)) {q : MvPolynomial (Fin d) ℝ} {m : ℕ},
      q.IsHomogeneous m → m < xs.length →
        xs.foldr (fun i q' ↦ MvPolynomial.pderiv i q') q = 0
  | [], _, _, _, hlen => by simp at hlen
  | a :: t, q, 0, hq, _ => by
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hq
    have h0 : ∀ (ys : List (Fin d)) (c : ℝ),
        ys.foldr (fun i q' ↦ MvPolynomial.pderiv i q') (MvPolynomial.C (σ := Fin d) c) = 0 ∨
          ys = [] := by
      intro ys c
      induction ys with
      | nil => exact Or.inr rfl
      | cons b t' iht =>
        left
        rw [List.foldr_cons]
        rcases iht with h1 | rfl
        · rw [h1, map_zero]
        · simp
    rw [List.foldr_cons, hq]
    rcases h0 t (q.coeff 0) with h1 | rfl
    · rw [h1, map_zero]
    · simp
  | a :: t, q, m + 1, hq, hlen => by
    rw [List.length_cons, Nat.succ_lt_succ_iff] at hlen
    have hcomm : ∀ (ys : List (Fin d)) (p : MvPolynomial (Fin d) ℝ),
        MvPolynomial.pderiv a (ys.foldr (fun i q' ↦ MvPolynomial.pderiv i q') p) =
          ys.foldr (fun i q' ↦ MvPolynomial.pderiv i q') (MvPolynomial.pderiv a p) := by
      intro ys p
      induction ys with
      | nil => rfl
      | cons b t' iht => simp [iht, MvPolynomial.pderiv_comm a b]
    rw [List.foldr_cons, hcomm, foldr_pderiv_eq_zero_of_lt t hq.pderiv hlen]

/-- Whenever $l < k$, every $k$-th order partial derivative of a degree-$l$ coordinate monomial
vanishes identically. -/
theorem iteratedPartial_monomial_eq_zero_of_lt {d k l : ℕ} (hlk : l < k)
    (idx : Fin k → Fin d) (j : Fin l → Fin d) :
    iteratedPartial d idx (coordMonomial j) = 0 := by
  rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField]
  have hhom : (∏ r : Fin l, MvPolynomial.X (R := ℝ) (j r)).IsHomogeneous l := by
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin l))
      (fun r ↦ MvPolynomial.X (R := ℝ) (j r)) (fun _ ↦ 1)
      (fun r _ ↦ MvPolynomial.isHomogeneous_X ℝ (j r))
  have hlen : l < (List.ofFn idx).length := by
    rw [List.length_ofFn]
    exact hlk
  rw [foldr_pderiv_eq_zero_of_lt (List.ofFn idx) hhom hlen, polyToField_zero]

/-! ### 2. Symmetry of mixed partials and integration by parts -/

/-- Symmetry of second-order spatial partial derivatives $\partial_a \partial_b G =
\partial_b \partial_a G$ for any $C^2$ scalar field $G : \mathbb{R}^d \to \mathbb{R}$. -/
theorem partialDeriv_comm {d : ℕ} (a b : Fin d) {G : Space d → ℝ} (hG : ContDiff ℝ 2 G) :
    partialDeriv d a (partialDeriv d b G) = partialDeriv d b (partialDeriv d a G) := by
  ext x
  simp only [partialDeriv_def, partialDeriv_apply]
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (by decide)).differentiable one_ne_zero x
  rw [fderiv_clm_apply hdiff_fd (differentiableAt_const _),
    fderiv_clm_apply hdiff_fd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)).symm

/-- Divergence theorem for a single partial derivative: if $F : \mathbb{R}^d \to \mathbb{R}$ is
$C^1$ and compactly supported, then $\partial_i F$ is integrable and $\int \partial_i F = 0$. -/
theorem integrable_and_integral_partialDeriv_eq_zero {d : ℕ} (i : Fin d)
    {F : Space d → ℝ} (hF : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) :
    MeasureTheory.Integrable (partialDeriv d i F) ∧
      (∫ x : Space d, partialDeriv d i F x) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] Space (n + 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun x j ↦ if j = i then F (e x) else 0
    have hf_cd : ContDiff ℝ 1 f := by
      rw [contDiff_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        have hcomp : (fun x : Fin (n + 1) → ℝ ↦ f x j) = F ∘ e := by
          ext x; simp [f]
        rw [hcomp]
        exact hF.comp e.contDiff
      · have hzero : (fun x : Fin (n + 1) → ℝ ↦ f x j) = 0 := by
          ext x; simp [f, hji]
        rw [hzero]
        exact contDiff_const
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hF_supp.comp_homeomorph e.toHomeomorph) ?_
      intro x hx
      by_contra hnx
      have hnx' : e x ∉ tsupport F := by
        rwa [tsupport_comp_eq_preimage F e.toHomeomorph, Set.mem_preimage] at hnx
      have hFx : F (e x) = 0 := image_eq_zero_of_notMem_tsupport hnx'
      apply hx
      ext j
      simp [f, hFx]
    obtain ⟨hdiv_int, hdiv_zero⟩ := MeasureTheory.integral_divergence_eq_zero hf_cd hf_supp
    have hdiv_eq : ∀ x : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ f x (Pi.single j 1) j) = partialDeriv (n + 1) i F (e x) := by
      intro x
      have hfderiv_j : ∀ j : Fin (n + 1),
          fderiv ℝ f x (Pi.single j 1) j =
            if j = i then partialDeriv (n + 1) i F (e x) else 0 := by
        intro j
        have heval_fderiv :
            fderiv ℝ (fun y ↦ f y j) x =
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp (fderiv ℝ f x) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt.comp x
            (hf_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
        have hcomp_j :
            (fderiv ℝ f x) (Pi.single j 1) j =
              (fderiv ℝ (fun y ↦ f y j) x) (Pi.single j 1) := by
          rw [heval_fderiv]
          rfl
        rw [hcomp_j]
        by_cases hji : j = i
        · subst hji
          have hfi : (fun y : Fin (n + 1) → ℝ ↦ f y j) = F ∘ e := by
            ext y; simp [f]
          rw [hfi, fderiv_comp x (hF.differentiable one_ne_zero (e x)) e.differentiableAt,
            ContinuousLinearMap.comp_apply, e.fderiv]
          have he_single : (e : (Fin (n + 1) → ℝ) →L[ℝ] Space (n + 1)) (Pi.single j 1) =
              EuclideanSpace.single j 1 := by
            ext k
            simp [e, EuclideanSpace.single, PiLp.single_apply]
          rw [he_single, partialDeriv_apply]
          simp
        · have hfz : (fun y : Fin (n + 1) → ℝ ↦ f y j) = 0 := by
            ext y; simp [f, hji]
          rw [hfz, fderiv_zero]
          simp [hji]
      simp_rw [hfderiv_j]
      simp
    simp_rw [hdiv_eq] at hdiv_int hdiv_zero
    have hmp : MeasureTheory.MeasurePreserving (@WithLp.ofLp 2 (Fin (n + 1) → ℝ))
        MeasureTheory.volume MeasureTheory.volume :=
      PiLp.volume_preserving_ofLp (Fin (n + 1))
    have hemb :
        MeasurableEmbedding (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) :=
      (PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).toMeasurableEquiv.measurableEmbedding
    have hcomp_eq : (fun x : Fin (n + 1) → ℝ ↦ partialDeriv (n + 1) i F (e x)) ∘
        (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) = partialDeriv (n + 1) i F := by
      ext y; rfl
    refine ⟨?_, ?_⟩
    · rw [← hcomp_eq]
      exact (hmp.integrable_comp_emb hemb).2 hdiv_int
    · rw [← hcomp_eq]
      exact (hmp.integral_comp hemb
        (fun x : Fin (n + 1) → ℝ ↦ partialDeriv (n + 1) i F (e x))).trans hdiv_zero

/-- Integration by parts for a single spatial derivative: for $G \in C^1(\mathbb{R}^d)$ and
$F \in C^1_c(\mathbb{R}^d)$,
$$\int_{\mathbb{R}^d} G(x) \, (\partial_i F)(x) \, dx =
  -\int_{\mathbb{R}^d} (\partial_i G)(x) \, F(x) \, dx.$$ -/
theorem integral_mul_partialDeriv_eq_neg {d : ℕ} (i : Fin d)
    {G F : Space d → ℝ} (hG : ContDiff ℝ 1 G) (hF : ContDiff ℝ 1 F)
    (hF_supp : HasCompactSupport F) :
    (∫ x : Space d, G x * partialDeriv d i F x) =
      -(∫ x : Space d, partialDeriv d i G x * F x) := by
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ G x * F x) := hG.mul hF
  have hprod_supp : HasCompactSupport (fun x ↦ G x * F x) := hF_supp.mul_left
  obtain ⟨hint_prod, hzero_prod⟩ :=
    integrable_and_integral_partialDeriv_eq_zero i hprod_cd hprod_supp
  have hleib : ∀ x : Space d,
      partialDeriv d i (fun y ↦ G y * F y) x =
        partialDeriv d i G x * F x + G x * partialDeriv d i F x := by
    intro x
    simp only [partialDeriv_apply]
    have hfd :
        fderiv ℝ (fun y ↦ G y * F y) x =
          G x • fderiv ℝ F x + F x • fderiv ℝ G x :=
      ((hG.differentiable one_ne_zero x).hasFDerivAt.mul
        (hF.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hcont_dG : Continuous (fun x ↦ partialDeriv d i G x * F x) := by
    have hdG : Continuous (partialDeriv d i G) :=
      ((ContDiff.continuous_fderiv hG one_ne_zero).clm_apply continuous_const)
    exact hdG.mul hF.continuous
  have hint1 : MeasureTheory.Integrable (fun x ↦ partialDeriv d i G x * F x) :=
    hcont_dG.integrable_of_hasCompactSupport hF_supp.mul_left
  have hint2 : MeasureTheory.Integrable (fun x ↦ G x * partialDeriv d i F x) := by
    have hsub : (fun x ↦ G x * partialDeriv d i F x) =
        fun x ↦ partialDeriv d i (fun y ↦ G y * F y) x - partialDeriv d i G x * F x := by
      ext x; rw [hleib x]; ring
    rw [hsub]
    exact hint_prod.sub hint1
  simp_rw [hleib] at hzero_prod
  rw [MeasureTheory.integral_add hint1 hint2] at hzero_prod
  linarith

/-- Smoothness of `iteratedPartial d idx F` when `F` has `ContDiff ℝ (k + r) F`. -/
theorem contDiff_iteratedPartial {d r : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) {F : Space d → ℝ},
      ContDiff ℝ (k + r) F → ContDiff ℝ r (iteratedPartial d idx F)
  | 0, _, _, hF => by simpa [iteratedPartial_zero] using hF
  | k + 1, idx, F, hF => by
    rw [iteratedPartial_succ]
    have h1 : ContDiff ℝ (k + (r + 1)) F :=
      hF.of_le (by exact_mod_cast (show k + (r + 1) ≤ (k + 1) + r by omega))
    have hsub := contDiff_iteratedPartial (fun s ↦ idx s.succ) h1
    exact ((hsub.fderiv_right le_rfl).clm_apply contDiff_const)

/-- Compact support of `iteratedPartial d idx F`. -/
theorem hasCompactSupport_iteratedPartial {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) {F : Space d → ℝ},
      HasCompactSupport F → HasCompactSupport (iteratedPartial d idx F)
  | 0, _, _, hF => by simpa [iteratedPartial_zero] using hF
  | _ + 1, idx, _, hF => by
    rw [iteratedPartial_succ]
    exact (hasCompactSupport_iteratedPartial (fun s ↦ idx s.succ) hF).fderiv ℝ |>.comp_left
      (g := fun L : Space d →L[ℝ] ℝ ↦ L (EuclideanSpace.single (idx 0) 1))
      (zero_apply _)

/-- Commutativity of `partialDeriv` and `iteratedPartial` on sufficiently smooth functions. -/
theorem partialDeriv_iteratedPartial_comm {d : ℕ} (a : Fin d) :
    ∀ {k : ℕ} (idx : Fin k → Fin d) {G : Space d → ℝ},
      ContDiff ℝ (k + 2) G →
      partialDeriv d a (iteratedPartial d idx G) =
        iteratedPartial d idx (partialDeriv d a G)
  | 0, _, _, _ => rfl
  | k + 1, idx, G, hG => by
    rw [iteratedPartial_succ, iteratedPartial_succ]
    rw [← partialDeriv_iteratedPartial_comm a (fun s ↦ idx s.succ)
      (hG.of_le (by exact_mod_cast (show k + 2 ≤ (k + 1) + 2 by omega)))]
    have hcd2 : ContDiff ℝ 2 (iteratedPartial d (fun s ↦ idx s.succ) G) :=
      contDiff_iteratedPartial (r := 2) (fun s ↦ idx s.succ)
        (hG.of_le (by exact_mod_cast (show k + 2 ≤ (k + 1) + 2 by omega)))
    exact partialDeriv_comm a (idx 0) hcd2

/-- Iterated integration by parts: for $G \in C^{k+1}(\mathbb{R}^d)$ and
$F \in C^k_c(\mathbb{R}^d)$,
$$\int_{\mathbb{R}^d} G(x) \, (\partial_{i_1}\dots\partial_{i_k} F)(x) \, dx =
  (-1)^k \int_{\mathbb{R}^d} (\partial_{i_1}\dots\partial_{i_k} G)(x) \, F(x) \, dx.$$ -/
theorem integral_mul_iteratedPartial_eq {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) {G F : Space d → ℝ},
      ContDiff ℝ (k + 1) G → ContDiff ℝ k F → HasCompactSupport F →
      (∫ x : Space d, G x * iteratedPartial d idx F x) =
        (-1 : ℝ) ^ k * ∫ x : Space d, iteratedPartial d idx G x * F x
  | 0, _, _, _, _, _, _ => by simp [iteratedPartial_zero]
  | k + 1, idx, G, F, hG, hF, hF_supp => by
    simp only [iteratedPartial_succ]
    have hF_k : ContDiff ℝ k F := hF.of_le (by exact_mod_cast Nat.le_succ k)
    have hG_1 : ContDiff ℝ 1 G :=
      hG.of_le (by exact_mod_cast (show 1 ≤ (k + 1) + 1 by omega))
    have hiterF_1 : ContDiff ℝ 1 (iteratedPartial d (fun s ↦ idx s.succ) F) :=
      contDiff_iteratedPartial (r := 1) (fun s ↦ idx s.succ)
        (hF.of_le (by exact_mod_cast (show k + 1 ≤ k + 1 by omega)))
    have hiterF_supp := hasCompactSupport_iteratedPartial (fun s ↦ idx s.succ) hF_supp
    rw [integral_mul_partialDeriv_eq_neg (idx 0) hG_1 hiterF_1 hiterF_supp]
    have hdG_k : ContDiff ℝ (k + 1) (partialDeriv d (idx 0) G) :=
      ((hG.fderiv_right le_rfl).clm_apply contDiff_const)
    rw [integral_mul_iteratedPartial_eq (fun s ↦ idx s.succ) hdG_k hF_k hF_supp,
      partialDeriv_iteratedPartial_comm (idx 0) (fun s ↦ idx s.succ)
        (hG.of_le (by exact_mod_cast (show k + 2 ≤ (k + 1) + 1 by omega))),
      pow_succ']
    ring

/-- Integration by parts for the Laplacian: for $G \in C^3(\mathbb{R}^d)$ and
$F \in C^2_c(\mathbb{R}^d)$, $\int G \, \Delta F = \int (\Delta G) \, F$. -/
theorem integral_mul_laplacianField_eq {d : ℕ} {G F : Space d → ℝ}
    (hG : ContDiff ℝ 3 G) (hF : ContDiff ℝ 2 F) (hF_supp : HasCompactSupport F) :
    (∫ x : Space d, G x * laplacianField d F x) =
      ∫ x : Space d, laplacianField d G x * F x := by
  simp only [laplacianField_apply, Finset.mul_sum, Finset.sum_mul]
  have hint1 : ∀ i : Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦ G x * partialDeriv d i (partialDeriv d i F) x) := by
    intro i
    have h2 : ContDiff ℝ 0 (partialDeriv d i (partialDeriv d i F)) :=
      contDiff_iteratedPartial (r := 0) ![i, i] (by simpa using hF)
    have hs : HasCompactSupport (partialDeriv d i (partialDeriv d i F)) :=
      hasCompactSupport_iteratedPartial ![i, i] hF_supp
    exact (hG.continuous.mul h2.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hint2 : ∀ i : Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦ partialDeriv d i (partialDeriv d i G) x * F x) := by
    intro i
    have h2 : ContDiff ℝ 0 (partialDeriv d i (partialDeriv d i G)) :=
      contDiff_iteratedPartial (r := 0) ![i, i]
        (hG.of_le (by exact_mod_cast (show 2 + 0 ≤ 3 by omega)))
    exact (h2.continuous.mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦ hint1 i,
    MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦ hint2 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∫ x : Space d, G x * partialDeriv d i (partialDeriv d i F) x) =
      (-1 : ℝ) ^ 2 * ∫ x : Space d, partialDeriv d i (partialDeriv d i G) x * F x :=
    integral_mul_iteratedPartial_eq ![i, i] hG hF hF_supp
  simpa using h1

/-- Smoothness of `polyharmonicOp d m F`. -/
theorem contDiff_polyharmonicOp {d r : ℕ} :
    ∀ {m : ℕ} {F : Space d → ℝ},
      ContDiff ℝ (2 * m + r) F → ContDiff ℝ r (polyharmonicOp d m F)
  | 0, _, hF => by simpa [polyharmonicOp_zero] using hF
  | m + 1, F, hF => by
    rw [polyharmonicOp_def, Function.iterate_succ_apply']
    have hstep : ContDiff ℝ (2 * m + (r + 2)) F :=
      hF.of_le (by exact_mod_cast (show 2 * m + (r + 2) ≤ 2 * (m + 1) + r by omega))
    have hm := contDiff_polyharmonicOp (r := r + 2) hstep
    rw [laplacianField_def]
    refine ContDiff.sum (𝕜 := ℝ) (s := Finset.univ)
      (f := fun i : Fin d ↦ partialDeriv d i (partialDeriv d i (polyharmonicOp d m F)))
      fun i _ ↦ ?_
    exact contDiff_iteratedPartial (r := r) ![i, i]
      (hm.of_le (by exact_mod_cast (show 2 + r ≤ r + 2 by omega)))

/-- Compact support of `polyharmonicOp d m F`. -/
theorem hasCompactSupport_polyharmonicOp {d : ℕ} :
    ∀ {m : ℕ} {F : Space d → ℝ},
      HasCompactSupport F → HasCompactSupport (polyharmonicOp d m F)
  | 0, _, hF => by simpa [polyharmonicOp_zero] using hF
  | m + 1, F, hF => by
    rw [polyharmonicOp_def, Function.iterate_succ_apply']
    have heq :
        (∑ i : Fin d, partialDeriv d i (partialDeriv d i ((laplacianField d)^[m] F))) =
          laplacianField d ((laplacianField d)^[m] F) := by
      ext x; simp [laplacianField_apply]
    rw [← heq]
    exact HasCompactSupport.finset_sum fun i _ ↦
      hasCompactSupport_iteratedPartial ![i, i] (hasCompactSupport_polyharmonicOp hF)

/-- Iterated integration by parts for $\Delta^m$: for $G \in C^{2m+1}(\mathbb{R}^d)$ and
$F \in C^{2m}_c(\mathbb{R}^d)$, $\int G \, \Delta^m F = \int (\Delta^m G) \, F$. -/
theorem integral_mul_polyharmonicOp_eq {d : ℕ} :
    ∀ {m : ℕ} {G F : Space d → ℝ},
      ContDiff ℝ (2 * m + 1) G → ContDiff ℝ (2 * m) F → HasCompactSupport F →
      (∫ x : Space d, G x * polyharmonicOp d m F x) =
        ∫ x : Space d, polyharmonicOp d m G x * F x
  | 0, _, _, _, _, _ => by simp [polyharmonicOp_zero]
  | m + 1, G, F, hG, hF, hF_supp => by
    have hF_m : ContDiff ℝ (2 * m) (laplacianField d F) := by
      rw [laplacianField_def]
      refine ContDiff.sum (𝕜 := ℝ) (s := Finset.univ)
        (f := fun i : Fin d ↦ partialDeriv d i (partialDeriv d i F)) fun i _ ↦ ?_
      exact contDiff_iteratedPartial (r := 2 * m) ![i, i]
        (hF.of_le (by exact_mod_cast (show 2 + 2 * m ≤ 2 * (m + 1) by omega)))
    have hF_supp' : HasCompactSupport (laplacianField d F) := by
      have heqF :
          (∑ i : Fin d, partialDeriv d i (partialDeriv d i F)) = laplacianField d F := by
        ext x; simp [laplacianField_apply]
      rw [← heqF]
      exact HasCompactSupport.finset_sum fun i _ ↦
        hasCompactSupport_iteratedPartial ![i, i] hF_supp
    have hG_m : ContDiff ℝ (2 * m + 1) G :=
      hG.of_le (by exact_mod_cast (show 2 * m + 1 ≤ 2 * (m + 1) + 1 by omega))
    have hG_poly3 : ContDiff ℝ 3 (polyharmonicOp d m G) :=
      contDiff_polyharmonicOp (r := 3)
        (hG.of_le (by exact_mod_cast (show 2 * m + 3 ≤ 2 * (m + 1) + 1 by omega)))
    have hF_2 : ContDiff ℝ 2 F :=
      hF.of_le (by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega))
    rw [polyharmonicOp_def, polyharmonicOp_def,
      Function.iterate_succ_apply, Function.iterate_succ_apply']
    change (∫ x : Space d, G x * polyharmonicOp d m (laplacianField d F) x) =
      ∫ x : Space d, laplacianField d (polyharmonicOp d m G) x * F x
    rw [integral_mul_polyharmonicOp_eq hG_m hF_m hF_supp',
      integral_mul_laplacianField_eq hG_poly3 hF_2 hF_supp]

/-! ### 3. Bounded-domain surface flux and integration by parts -/

section LocalBoundaryFlux

open scoped RealInnerProductSpace

/-- Boundary surface-flux integral
$\oint_{\partial U} d^{d-1}x \, \langle V(x), \nu_U(x) \rangle$ of a vector field
$V : \mathbb{R}^d \to \mathbb{R}^d$ over the frontier of a spatial region $U \subseteq \mathbb{R}^d$
against the $(d-1)$-dimensional Euclidean Hausdorff measure and outward unit normal $\nu_U$. -/
noncomputable def domainBoundaryFlux {d : ℕ} (U : Set (Space d))
    (V : Space d → Space d) : ℝ :=
  ∫ y in frontier U,
    ⟪V y, TauCeti.outerNormal MeasureTheory.volume (⊤ : TopologicalSpace.Opens (Space d)) U y⟫
      ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)

theorem domainBoundaryFlux_def {d : ℕ} (U : Set (Space d)) (V : Space d → Space d) :
    domainBoundaryFlux U V =
      ∫ y in frontier U,
        ⟪V y,
          TauCeti.outerNormal MeasureTheory.volume (⊤ : TopologicalSpace.Opens (Space d)) U y⟫
          ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) := by
  unfold domainBoundaryFlux; rfl

/-- If a vector field $V$ vanishes everywhere on `frontier U`, then `domainBoundaryFlux U V = 0`. -/
theorem domainBoundaryFlux_eq_zero_of_eqOn_frontier {d : ℕ} {U : Set (Space d)}
    {V : Space d → Space d} (hV : ∀ y ∈ frontier U, V y = 0) :
    domainBoundaryFlux U V = 0 := by
  rw [domainBoundaryFlux_def]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [hV y hy, inner_zero_left]

/-- Explicit local boundary-flux vector field $V_k[\mathrm{idx}](G, F) : \mathbb{R}^d \to
\mathbb{R}^d$ arising from $k$-fold integration by parts of
$G \cdot \partial_{i_1}\dots\partial_{i_k} F$:
$$\mathrm{div} V_k[\mathrm{idx}](G, F)
  = G \cdot \partial_{i_1}\dots\partial_{i_k} F
    - (-1)^k (\partial_{i_1}\dots\partial_{i_k} G) \cdot F.$$
At each point $x$, $V_k[\mathrm{idx}](G, F)(x)$ depends only on $G$ and the spatial derivatives of
$F$ of order $< k$ evaluated at $x$. -/
noncomputable def ibpFluxVectorField (d : ℕ) :
    ∀ {k : ℕ}, (Fin k → Fin d) → (Space d → ℝ) → (Space d → ℝ) → Space d → Space d
  | 0, _, _, _, _ => 0
  | k + 1, idx, G, F, x =>
    (G x * iteratedPartial d (fun s : Fin k ↦ idx s.succ) F x) •
        EuclideanSpace.single (idx 0) (1 : ℝ) -
      ibpFluxVectorField d (fun s : Fin k ↦ idx s.succ) (partialDeriv d (idx 0) G) F x

@[simp]
theorem ibpFluxVectorField_zero (d : ℕ) (idx : Fin 0 → Fin d) (G F : Space d → ℝ) :
    ibpFluxVectorField d idx G F = 0 := by
  funext x; rfl

@[simp]
theorem ibpFluxVectorField_succ (d k : ℕ) (idx : Fin (k + 1) → Fin d) (G F : Space d → ℝ)
    (x : Space d) :
    ibpFluxVectorField d idx G F x =
      (G x * iteratedPartial d (fun s : Fin k ↦ idx s.succ) F x) •
          EuclideanSpace.single (idx 0) (1 : ℝ) -
        ibpFluxVectorField d (fun s : Fin k ↦ idx s.succ) (partialDeriv d (idx 0) G) F x := by
  conv_lhs => unfold ibpFluxVectorField

private lemma tsupport_partialDeriv_subset_local {d : ℕ} (i : Fin d) (F : Space d → ℝ) :
    tsupport (partialDeriv d i F) ⊆ tsupport F := by
  refine Set.Subset.trans (closure_mono ?_) (tsupport_fderiv_subset ℝ)
  intro w hw
  rw [Function.mem_support] at hw ⊢
  intro h0
  exact hw (by simp [partialDeriv_apply, h0])

private lemma tsupport_iteratedPartial_subset_local {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (F : Space d → ℝ),
      tsupport (iteratedPartial d idx F) ⊆ tsupport F
  | 0, _, _ => by simp [iteratedPartial_zero]
  | _ + 1, idx, F => by
    rw [iteratedPartial_succ]
    exact (tsupport_partialDeriv_subset_local (idx 0) _).trans
      (tsupport_iteratedPartial_subset_local (fun s ↦ idx s.succ) F)

/-- Outside `tsupport F`, every local integration-by-parts flux field `ibpFluxVectorField` vanishes
identically. -/
theorem ibpFluxVectorField_eq_zero_of_notMem_tsupport {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (G : Space d → ℝ) {F : Space d → ℝ} {x : Space d},
      x ∉ tsupport F → ibpFluxVectorField d idx G F x = 0
  | 0, _, _, _, _, _ => by simp [ibpFluxVectorField_zero]
  | _ + 1, idx, G, F, x, hx => by
    rw [ibpFluxVectorField_succ]
    have h1 : iteratedPartial d (fun s ↦ idx s.succ) F x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (tsupport_iteratedPartial_subset_local (fun s ↦ idx s.succ) F hm)
    have h2 := ibpFluxVectorField_eq_zero_of_notMem_tsupport (fun s ↦ idx s.succ)
      (partialDeriv d (idx 0) G) hx
    simp [h1, h2]

private lemma trace_fderiv_smul_single {d : ℕ} (i₀ : Fin d) {g : Space d → ℝ} {x : Space d}
    (hg : DifferentiableAt ℝ g x) :
    LinearMap.trace ℝ (Space d)
        (fderiv ℝ (fun y ↦ g y • EuclideanSpace.single i₀ (1 : ℝ)) x : Space d →ₗ[ℝ] Space d) =
      partialDeriv d i₀ g x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd :
      fderiv ℝ (fun y ↦ g y • EuclideanSpace.single i₀ (1 : ℝ)) x =
        (fderiv ℝ g x).smulRight (EuclideanSpace.single i₀ (1 : ℝ)) :=
    (hg.hasFDerivAt.smul_const (EuclideanSpace.single i₀ (1 : ℝ))).fderiv
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, hfd, ContinuousLinearMap.smulRight_apply]
  have hb_single : ∀ i : Fin d, b.toBasis i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  have hrepr : ∀ i : Fin d,
      b.toBasis.repr (fderiv ℝ g x (b.toBasis i) • EuclideanSpace.single i₀ (1 : ℝ)) i =
        if i = i₀ then fderiv ℝ g x (EuclideanSpace.single i₀ (1 : ℝ)) else 0 := by
    intro i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hb_single i₀, b.toBasis.repr_self,
      Finsupp.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp [hb_single]
    · simp [Ne.symm hi, hi]
  simp_rw [hrepr]
  simp [partialDeriv_apply]

/-- For $G \in C^{k+1}(\mathbb{R}^d)$ and $F \in C^k(\mathbb{R}^d)$, `ibpFluxVectorField` is
$C^1$ everywhere and its divergence equals
$G \cdot \partial_{\mathrm{idx}} F - (-1)^k (\partial_{\mathrm{idx}} G) \cdot F$. -/
theorem contDiff_ibpFluxVectorField_and_trace {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) {G F : Space d → ℝ},
      ContDiff ℝ (k + 1) G → ContDiff ℝ k F →
      ContDiff ℝ 1 (ibpFluxVectorField d idx G F) ∧
        ∀ x : Space d,
          LinearMap.trace ℝ (Space d)
              (fderiv ℝ (ibpFluxVectorField d idx G F) x : Space d →ₗ[ℝ] Space d) =
            G x * iteratedPartial d idx F x - (-1 : ℝ) ^ k * iteratedPartial d idx G x * F x
  | 0, idx, G, F, _, _ => by
    refine ⟨?_, fun x ↦ ?_⟩
    · simp only [ibpFluxVectorField_zero]; exact contDiff_const
    · simp [ibpFluxVectorField_zero, iteratedPartial_zero]
  | k + 1, idx, G, F, hG, hF => by
    let i₀ := idx 0
    let tail : Fin k → Fin d := fun s ↦ idx s.succ
    have hG_1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))
    have hdG_k : ContDiff ℝ (k + 1) (partialDeriv d i₀ G) :=
      (hG.fderiv_right le_rfl).clm_apply contDiff_const
    have hF_k : ContDiff ℝ k F := hF.of_le (by exact_mod_cast Nat.le_succ k)
    have htailF_1 : ContDiff ℝ 1 (iteratedPartial d tail F) :=
      contDiff_iteratedPartial (r := 1) tail hF
    let W₁ : Space d → Space d :=
      fun x ↦ (G x * iteratedPartial d tail F x) • EuclideanSpace.single i₀ (1 : ℝ)
    let W₂ : Space d → Space d := ibpFluxVectorField d tail (partialDeriv d i₀ G) F
    have hW₁_cd : ContDiff ℝ 1 W₁ := (hG_1.mul htailF_1).smul contDiff_const
    obtain ⟨hW₂_cd, hW₂_tr⟩ := contDiff_ibpFluxVectorField_and_trace tail hdG_k hF_k
    have hV_eq : ibpFluxVectorField d idx G F = W₁ - W₂ :=
      funext fun x ↦ ibpFluxVectorField_succ d k idx G F x
    refine ⟨by rw [hV_eq]; exact hW₁_cd.sub hW₂_cd, fun x ↦ ?_⟩
    rw [hV_eq, fderiv_sub (hW₁_cd.differentiable one_ne_zero x)
      (hW₂_cd.differentiable one_ne_zero x)]
    change LinearMap.trace ℝ (Space d)
        ((fderiv ℝ W₁ x : Space d →ₗ[ℝ] Space d) -
          (fderiv ℝ W₂ x : Space d →ₗ[ℝ] Space d)) = _
    rw [map_sub, hW₂_tr x, trace_fderiv_smul_single i₀
      ((hG_1.mul htailF_1).differentiable one_ne_zero x)]
    have hleib :
        partialDeriv d i₀ (fun y ↦ G y * iteratedPartial d tail F y) x =
          partialDeriv d i₀ G x * iteratedPartial d tail F x +
            G x * partialDeriv d i₀ (iteratedPartial d tail F) x := by
      simp only [partialDeriv_apply]
      have hfd :
          fderiv ℝ (fun y ↦ G y * iteratedPartial d tail F y) x =
            G x • fderiv ℝ (iteratedPartial d tail F) x +
              iteratedPartial d tail F x • fderiv ℝ G x :=
        ((hG_1.differentiable one_ne_zero x).hasFDerivAt.mul
          (htailF_1.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hcomm :
        iteratedPartial d tail (partialDeriv d i₀ G) x =
          partialDeriv d i₀ (iteratedPartial d tail G) x :=
      (partialDeriv_iteratedPartial_comm i₀ tail
        (hG.of_le (by exact_mod_cast (show k + 2 ≤ (k + 1) + 1 by omega)))).symm ▸ rfl
    rw [hleib, hcomm]
    simp only [iteratedPartial_succ, pow_succ']
    dsimp only [i₀, tail]
    ring

/-- Every continuous scalar function on `Space d` is integrable on any bounded set. -/
theorem integrableOn_of_continuous_isBounded {d : ℕ} {U : Set (Space d)}
    (hU : Bornology.IsBounded U) {f : Space d → ℝ} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f U :=
  (hf.continuousOn.integrableOn_compact hU.isCompact_closure).mono_set subset_closure

/-- Scalar linearity of `domainBoundaryFlux`. -/
theorem domainBoundaryFlux_const_smul {d : ℕ} (c : ℝ) (U : Set (Space d)) (V : Space d → Space d) :
    domainBoundaryFlux U (fun x ↦ c • V x) = c * domainBoundaryFlux U V := by
  simp only [domainBoundaryFlux_def, inner_smul_left, RCLike.conj_to_real,
    MeasureTheory.integral_const_mul]

/-- Finite-sum linearity of `domainBoundaryFlux` for $C^1$ vector fields on a bounded Lipschitz
domain. -/
theorem domainBoundaryFlux_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    (V : ι → Space d → Space d) (hV : ∀ i ∈ s, ContDiff ℝ 1 (V i)) :
    domainBoundaryFlux U (fun x ↦ ∑ i ∈ s, V i x) = ∑ i ∈ s, domainBoundaryFlux U (V i) := by
  have hsum_cd : ContDiff ℝ 1 (fun x ↦ ∑ i ∈ s, V i x) := ContDiff.sum hV
  rw [domainBoundaryFlux_def, ← hU.integral_trace_fderiv_eq_frontier hsum_cd]
  have htr : ∀ x : Space d,
      LinearMap.trace ℝ (Space d)
          (fderiv ℝ (fun y ↦ ∑ i ∈ s, V i y) x : Space d →ₗ[ℝ] Space d) =
        ∑ i ∈ s, LinearMap.trace ℝ (Space d) (fderiv ℝ (V i) x : Space d →ₗ[ℝ] Space d) := by
    intro x
    rw [fderiv_fun_sum fun i hi ↦ (hV i hi).differentiable one_ne_zero x,
      ContinuousLinearMap.toLinearMap_sum, map_sum]
  simp_rw [htr]
  have hU_bdd : Bornology.IsBounded U := (MeasureTheory.isBoundedLipschitzDomain_iff.1 hU).1
  have hint : ∀ i ∈ s,
      MeasureTheory.IntegrableOn
        (fun x ↦ LinearMap.trace ℝ (Space d) (fderiv ℝ (V i) x : Space d →ₗ[ℝ] Space d)) U := by
    intro i hi
    refine integrableOn_of_continuous_isBounded hU_bdd ?_
    exact ((LinearMap.trace ℝ (Space d)).comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.comp
      ((hV i hi).continuous_fderiv one_ne_zero)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hU.integral_trace_fderiv_eq_frontier (hV i hi), domainBoundaryFlux_def]

/-- **Bounded-domain $k$-fold integration by parts** (`Section 2`, `eq. (9)`):
for any bounded Lipschitz domain $U \subseteq \mathbb{R}^d$, $G \in C^{k+1}(\mathbb{R}^d)$, and
$F \in C^k(\mathbb{R}^d)$ (without compact support),
$$\int_U G(x) \, (\partial_{i_1}\dots\partial_{i_k} F)(x) \, dx
  = (-1)^k \int_U (\partial_{i_1}\dots\partial_{i_k} G)(x) \, F(x) \, dx
    + \oint_{\partial U} d^{d-1}x \, \langle V_k[\mathrm{idx}](G, F)(x), \nu_U(x) \rangle.$$ -/
theorem setIntegral_domain_mul_iteratedPartial_eq {d : ℕ}
    {U : Set (Space d)} (hU : MeasureTheory.IsBoundedLipschitzDomain U)
    {k : ℕ} (idx : Fin k → Fin d) {G F : Space d → ℝ}
    (hG : ContDiff ℝ (k + 1) G) (hF : ContDiff ℝ k F) :
    (∫ x in U, G x * iteratedPartial d idx F x) =
      (-1 : ℝ) ^ k * (∫ x in U, iteratedPartial d idx G x * F x) +
        domainBoundaryFlux U (ibpFluxVectorField d idx G F) := by
  obtain ⟨hV_cd, hV_tr⟩ := contDiff_ibpFluxVectorField_and_trace idx hG hF
  have hgg := hU.integral_trace_fderiv_eq_frontier hV_cd
  simp_rw [hV_tr] at hgg
  have hU_bdd : Bornology.IsBounded U := (MeasureTheory.isBoundedLipschitzDomain_iff.1 hU).1
  have hG_cont : Continuous G := hG.continuous
  have hdG_cont : Continuous (iteratedPartial d idx G) :=
    (contDiff_iteratedPartial (r := 0) idx
      (hG.of_le (by exact_mod_cast (show (k + 0 : ℕ) ≤ k + 1 by omega)))).continuous
  have hF_cont : Continuous F := hF.continuous
  have hdF_cont : Continuous (iteratedPartial d idx F) :=
    (contDiff_iteratedPartial (r := 0) idx (by simpa using hF)).continuous
  have h1 : MeasureTheory.IntegrableOn (fun x ↦ G x * iteratedPartial d idx F x) U :=
    integrableOn_of_continuous_isBounded hU_bdd (hG_cont.mul hdF_cont)
  have h2 :
      MeasureTheory.IntegrableOn (fun x ↦ (-1 : ℝ) ^ k * iteratedPartial d idx G x * F x) U :=
    integrableOn_of_continuous_isBounded hU_bdd
      ((continuous_const.mul hdG_cont).mul hF_cont)
  rw [MeasureTheory.integral_sub h1 h2] at hgg
  have h2' :
      (∫ x in U, (-1 : ℝ) ^ k * iteratedPartial d idx G x * F x) =
        (-1 : ℝ) ^ k * ∫ x in U, iteratedPartial d idx G x * F x := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h2'] at hgg
  rw [← domainBoundaryFlux_def] at hgg
  linarith

/-- Any finite family of compactly supported functions on `Space d` has topological supports
contained in an open ball `Metric.ball 0 R` for some `0 < R`. -/
theorem exists_ball_superset_tsupport {d nR : ℕ} (E : Space d → Fin nR → ℝ)
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) :
    ∃ R : ℝ, 0 < R ∧ ∀ A : Fin nR, tsupport (fun x ↦ E x A) ⊆ Metric.ball (0 : Space d) R := by
  have hcomp : IsCompact (⋃ A : Fin nR, tsupport (fun x ↦ E x A)) :=
    isCompact_iUnion fun A ↦ (hE_supp A).isCompact
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_ball (0 : Space d)
  refine ⟨max R₀ 1, by positivity, fun A x hx ↦ ?_⟩
  exact lt_of_lt_of_le (hR₀ (Set.mem_iUnion.2 ⟨A, hx⟩)) (le_max_left R₀ 1)

/-- Outside `tsupport F`, every iterated partial derivative `iteratedPartial d idx F` vanishes. -/
theorem iteratedPartial_eq_zero_of_notMem_tsupport {d k : ℕ}
    (idx : Fin k → Fin d) {F : Space d → ℝ} {x : Space d} (hx : x ∉ tsupport F) :
    iteratedPartial d idx F x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_iteratedPartial_subset_local idx F hm)

end LocalBoundaryFlux

end Papers.arxiv_2410_11678
