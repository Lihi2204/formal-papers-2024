module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.PathSignature
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Piecewise Linear Paths, Iterated-Integral Signatures, and Signature Polynomials

Formalization of Sections 1 and 2 (`sec:Hnd`) of Felix Lotter and Rosa Preiß,
*Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v1`,
Le Matematiche 80(1), 2025, 365–385):

- Piecewise linear paths `{x₁ → ... → xₙ}` in `PL^d_n`, dyadic concatenation `X ⊔ Y`,
  Chen's identity (`prop:chen`), and Ree's shuffle identity (`Ree58`).
- The canonical coordinate dual basis of `(ℝ^d)*`, word basis of `T((ℝ^d)*)`, and the
  signature polynomial homomorphism `H^d_n : ℝ⟨1, ..., d⟩_⊔ →ₐ[ℝ] ℝ[x₁, ..., xₙ]`
  (`def:Hnd_via_sig`), its recursive formula (`eq:Hnd_recursive1`), two-point formula,
  and explicit degree-3 three-point example.
- Vanishing ideal `I(PL^d_n)`, signature polynomial ring `S^d[x₁, ..., xₙ]`, and the
  first-isomorphism quotient equivalence `ℝ⟨1, ..., d⟩_⊔ / I(PL^d_n) ≃ₐ[ℝ] S^d[x₁, ..., xₙ]`.
  (Invariances, restriction maps `sigPolyRestrict`, and `invWords` live in `SignatureRings.lean`.)

## Main declarations

- `coordDual`, `coordBasis`, `wordBasis`, `letterWord`, `tensorWord`, `shuffleWord`:
  letter/word basis of `TensorWords` and `ShuffleTensorWords` on `StrongDual ℝ (ℝ^d)`.
- `evalSignature`, `plPath`, `plSig`, `concatPath`, `chen_identity`, `ree_shuffle_identity`:
  piecewise linear path signatures and Hopf/shuffle identities.
- `sigPolyLin`, `sigPolyHom`, `aeval_sigPolyHom`, `sigPolyLin_unique`,
  `sigPolyHom_recursive`, `sigPolyHom_two_word`, `example_H33_123`:
  algebra homomorphism `H^d_n` and recursive/base formulas.
- `plIdeal`, `sigPolyRing`, `sigPolyQuotEquiv`:
  vanishing ideal, coordinate-ring subalgebra, and quotient isomorphism.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 80–100 and 171–280
(Sections 1 and `\label{sec:Hnd}`).

## Formalization Notes

None in Sections 1–2. (See `README.md#formalization-notes` for later sections.)
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum RealInnerProductSpace TensorProduct

/-! ### 1. Coordinate duals, words, and piecewise linear paths -/

section WordsAndPaths

/-- Standard coordinate linear functional `x ↦ x i` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordDual (d : ℕ) (i : Fin d) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `coordDual`. -/
theorem coordDual_def (d : ℕ) (i : Fin d) :
    coordDual d i = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Coordinate evaluation of `coordDual d i`. -/
@[simp]
theorem coordDual_apply (d : ℕ) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordDual d i v = v i := by
  simp [coordDual, EuclideanSpace.inner_single_left]

private lemma linearIndependent_coordDual (d : ℕ) : LinearIndependent ℝ (coordDual d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦
    φ (EuclideanSpace.single i (1 : ℝ))) hc
  simpa [coordDual_apply, PiLp.ofLp_single] using h

private lemma span_coordDual_eq_top (d : ℕ) :
    Submodule.span ℝ (Set.range (coordDual d)) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  have hφ : φ = ∑ i : Fin d, φ (EuclideanSpace.single i (1 : ℝ)) • coordDual d i := by
    ext v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [PiLp.ofLp_single, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hφ]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical basis of `StrongDual ℝ (EuclideanSpace ℝ (Fin d))` by coordinate functionals. -/
noncomputable def coordBasis (d : ℕ) :
    Module.Basis (Fin d) ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  Module.Basis.mk (linearIndependent_coordDual d) (le_of_eq (span_coordDual_eq_top d).symm)

/-- Pointwise evaluation of `coordBasis d`. -/
@[simp]
theorem coordBasis_apply (d : ℕ) (i : Fin d) : coordBasis d i = coordDual d i := by
  simp [coordBasis]

/-- Tensor-power word basis of degree `k` over `StrongDual ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def wordBasis (d k : ℕ) :
    Module.Basis (Fin k → Fin d) ℝ
      (TensorPower ℝ k (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :=
  Basis.piTensorProduct (fun _ : Fin k ↦ coordBasis d)

/-- Evaluation of `wordBasis d k` on a word `u : Fin k → Fin d`. -/
@[simp]
theorem wordBasis_apply (d k : ℕ) (u : Fin k → Fin d) :
    wordBasis d k u = PiTensorProduct.tprod ℝ (fun r ↦ coordDual d (u r)) := by
  simp [wordBasis, Basis.piTensorProduct_apply]

/-- Single-letter element in `TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))`. -/
noncomputable def letterWord (d : ℕ) (i : Fin d) :
    TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.TensorWords.of ℝ _ 1 (PiTensorProduct.tprod ℝ ![coordDual d i])

/-- Word element associated to `u : Fin k → Fin d` in `TensorWords`. -/
noncomputable def tensorWord (d : ℕ) {k : ℕ} (u : Fin k → Fin d) :
    TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.TensorWords.of ℝ _ k (PiTensorProduct.tprod ℝ (fun r ↦ coordDual d (u r)))

/-- Definitional unfolding of `tensorWord`. -/
theorem tensorWord_def (d : ℕ) {k : ℕ} (u : Fin k → Fin d) :
    tensorWord d u =
      TauCeti.TensorWords.of ℝ _ k (PiTensorProduct.tprod ℝ (fun r ↦ coordDual d (u r))) := by
  rfl

/-- Word element in `ShuffleTensorWords`. -/
noncomputable def shuffleWord (d : ℕ) {k : ℕ} (u : Fin k → Fin d) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.ShuffleTensorWords.toShuffle ℝ _ (tensorWord d u)

/-- Evaluation of `ofShuffle` on `shuffleWord`. -/
@[simp]
theorem ofShuffle_shuffleWord (d : ℕ) {k : ℕ} (u : Fin k → Fin d) :
    (shuffleWord d u).ofShuffle = tensorWord d u :=
  TauCeti.ShuffleTensorWords.ofShuffle_toShuffle (tensorWord d u)

/-- Concatenation product of two words `u : Fin k → Fin d` and `v : Fin l → Fin d`. -/
theorem tensorWord_append (d : ℕ) {k l : ℕ} (u : Fin k → Fin d) (v : Fin l → Fin d) :
    tensorWord d u * tensorWord d v = tensorWord d (Fin.append u v) := by
  refine (TauCeti.TensorWords.of_tprod_mul_of_tprod ℝ _
      (fun r ↦ coordDual d (u r)) (fun r ↦ coordDual d (v r))).trans
      (TauCeti.TensorWords.of_tprod_congr ℝ _ fun r ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp

/-- Evaluation pairing `⟨S(γ), w⟩` on `[0, 1]` for `γ : ℝ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def evalSignature (d : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  PathSignature.pathSignature γ 0 1 w

/-- Definitional unfolding of `evalSignature`. -/
theorem evalSignature_def (d : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d γ w = PathSignature.pathSignature γ 0 1 w := by rfl

/-- Piecewise linear path `{x₀ → ... → x_{n-1}}` through `n ≥ 1` control points. -/
noncomputable def plPath {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  PathSignature.polygonalPath (n := n - 1) (fun j ↦ x (j.cast (Nat.sub_add_cancel hn)))

/-- Every piecewise linear path `plPath hn x` is piecewise-`C¹` on `[0, 1]`. -/
theorem isPiecewiseC1On_plPath {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    TauCeti.IsPiecewiseC1On (plPath hn x) 0 1 :=
  PathSignature.isPiecewiseC1On_polygonalPath _

/-- `plPath hn x` starts at `x 0`. -/
@[simp]
theorem plPath_zero {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plPath hn x 0 = x ⟨0, hn⟩ := by
  rw [plPath, PathSignature.polygonalPath_zero]
  exact congrArg x (Fin.ext rfl)

/-- `plPath hn x` ends at the last control point `x ⟨n - 1, _⟩`. -/
@[simp]
theorem plPath_one {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plPath hn x 1 = x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [plPath, PathSignature.polygonalPath_one]
  exact congrArg x (Fin.ext (by simp))

/-- Polygonal signature `⟨S({x₀ → ... → x_{n-1}}), w⟩` for `1 ≤ n`. -/
noncomputable def plSig {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  PathSignature.polygonalSignature (n := n - 1) (fun j ↦ x (j.cast (Nat.sub_add_cancel hn))) w

/-- Definitional unfolding of `plSig`. -/
theorem plSig_def {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    plSig hn x w = PathSignature.polygonalSignature (n := n - 1)
      (fun j ↦ x (j.cast (Nat.sub_add_cancel hn))) w := by rfl

/-- `plSig` agrees with `evalSignature` on `plPath`. -/
theorem plSig_eq_evalSignature {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    plSig hn x w = evalSignature d (plPath hn x) w := by
  rw [plSig, evalSignature, PathSignature.polygonalSignature_def, plPath]

/-- Dyadic path concatenation `X ⊔ Y` on `[0, 1]`. -/
noncomputable def concatPath {d : ℕ}
    (X Y : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  PathSignature.pathConcat X Y

/-- **Chen's identity (`prop:chen`)** for dyadic path concatenation on `[0, 1]`. -/
theorem chen_identity {d : ℕ} {X Y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) (hY : TauCeti.IsPiecewiseC1On Y 0 1)
    (hglue : X 1 = Y 0)
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d (concatPath X Y) w =
      LinearMap.mul' ℝ ℝ
        (TensorProduct.map (PathSignature.pathSignature X 0 1)
          (PathSignature.pathSignature Y 0 1)
          (TauCeti.TensorWords.deconcatenation ℝ _ w)) :=
  PathSignature.pathSignature_pathConcat hX hY hglue w

/-- **Ree's shuffle identity (`Ree58`)** along any piecewise-`C¹` path in `ℝ^d`. -/
theorem ree_shuffle_identity {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : TauCeti.IsPiecewiseC1On X 0 1)
    (u v : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d X (TauCeti.TensorWords.shuffleMul ℝ _ u v) =
      evalSignature d X u * evalSignature d X v :=
  PathSignature.pathSignature_shuffleMul hX u v

end WordsAndPaths

/-! ### 2. Signature polynomial homomorphism `H^d_n`, recursion, and ideals -/

section SignaturePolynomials

private noncomputable def sigPolyAux (d m k : ℕ) (u : Fin k → Fin d) :
    MvPolynomial (Fin (m + 1) × Fin d) ℝ :=
  ∑ c : { c : Fin (m + 1) → Fin (k + 1) //
      Monotone c ∧ c 0 = 0 ∧ c (Fin.last m) = Fin.last k },
    ∏ i : Fin m,
      (MvPolynomial.C ((Nat.factorial ((c.1 i.succ).1 - (c.1 i.castSucc).1) : ℝ)⁻¹) *
        ∏ r : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1),
          (MvPolynomial.X (i.succ, u ⟨(c.1 i.castSucc).1 + r.1, by
              have h1 := c.2.1 (Fin.castSucc_le_succ i)
              have h2 := c.2.1 (Fin.le_last i.succ)
              rw [c.2.2.2] at h2; have hr := r.isLt
              simp only [Fin.le_def, Fin.val_last] at h1 h2; omega⟩) -
            MvPolynomial.X (i.castSucc, u ⟨(c.1 i.castSucc).1 + r.1, by
              have h1 := c.2.1 (Fin.castSucc_le_succ i)
              have h2 := c.2.1 (Fin.le_last i.succ)
              rw [c.2.2.2] at h2; have hr := r.isLt
              simp only [Fin.le_def, Fin.val_last] at h1 h2; omega⟩)))

private noncomputable def sigPolyWord (d n k : ℕ) (u : Fin k → Fin d) :
    MvPolynomial (Fin n × Fin d) ℝ :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | m + 1 => sigPolyAux d m k u

private lemma aeval_sigPolyAux {d m k : ℕ} (u : Fin k → Fin d)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.aeval (fun p : Fin (m + 1) × Fin d ↦ x p.1 p.2) (sigPolyAux d m k u) =
      PathSignature.polygonalSignature x (tensorWord d u) := by
  simp only [sigPolyAux, map_sum, map_prod, map_mul, map_sub, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [tensorWord, PathSignature.pathSignature_polygonalPath_apply_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [coordDual_apply, PiLp.sub_apply]

/-- The signature polynomial linear map `H^d_n : T((ℝ^d)*) →ₗ[ℝ] ℝ[x₁, ..., xₙ]`. -/
noncomputable def sigPolyLin (d n : ℕ) :
    TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      MvPolynomial (Fin n × Fin d) ℝ :=
  DirectSum.toModule ℝ ℕ (MvPolynomial (Fin n × Fin d) ℝ)
    fun k ↦ (wordBasis d k).constr ℝ (sigPolyWord d n k)

private lemma sigPolyLin_tensorWord (d n k : ℕ) (u : Fin k → Fin d) :
    sigPolyLin d n (tensorWord d u) = sigPolyWord d n k u := by
  rw [tensorWord, ← wordBasis_apply d k u, sigPolyLin, TauCeti.TensorWords.toModule_of,
    Module.Basis.constr_basis]

/-- Evaluating `sigPolyLin d n w` at control points `x : Fin n → ℝ^d` recovers `plSig hn x w`
(`def:Hnd_via_sig`). -/
theorem aeval_sigPolyLin {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (sigPolyLin d n w) =
      plSig hn x w := by
  let lhs : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ :=
    (MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2)).toLinearMap.comp (sigPolyLin d n)
  let rhs : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ] ℝ :=
    PathSignature.polygonalSignature (n := n - 1) (fun j ↦ x (j.cast (Nat.sub_add_cancel hn)))
  suffices h : lhs = rhs from LinearMap.congr_fun h w
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine TauCeti.TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_
  have hcomp : TauCeti.TensorWords.of ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) k
      (PiTensorProduct.tprod ℝ φ) =
      ∑ u : Fin k → Fin d,
        ((wordBasis d k).repr (PiTensorProduct.tprod ℝ φ) u) • tensorWord d u := by
    conv_lhs => rw [← (wordBasis d k).sum_repr (PiTensorProduct.tprod ℝ φ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, wordBasis_apply, tensorWord]
  rw [hcomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  simp only [lhs, rhs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, sigPolyLin_tensorWord,
    sigPolyWord]
  rw [aeval_sigPolyAux]
  rfl

/-- `sigPolyLin d n w` is the unique polynomial in `ℝ[x₁, ..., xₙ]` computing `plSig hn x w`. -/
theorem sigPolyLin_unique {d n : ℕ} (hn : 1 ≤ n)
    {w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    {P : MvPolynomial (Fin n × Fin d) ℝ}
    (hP : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P = plSig hn x w) :
    P = sigPolyLin d n w := by
  refine MvPolynomial.funext fun y ↦ ?_
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun j ↦ y (i, j))
  have hy : (fun p : Fin n × Fin d ↦ x p.1 p.2) = y := funext fun p ↦ rfl
  have h1 := hP x
  have h2 := aeval_sigPolyLin hn x w
  rw [hy] at h1 h2
  simpa only [MvPolynomial.aeval_eq_eval] using h1.trans h2.symm

/-- When `n = 0`, `sigPolyLin d 0` reduces to the counit composed with `MvPolynomial.C`. -/
theorem sigPolyLin_zero (d : ℕ)
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    sigPolyLin d 0 w = MvPolynomial.C (TauCeti.TensorWords.counit ℝ _ w) := by
  let lhs := sigPolyLin d 0
  let rhs := (Algebra.ofId ℝ (MvPolynomial (Fin 0 × Fin d) ℝ)).toLinearMap.comp
    (TauCeti.TensorWords.counit ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))
  suffices h : lhs = rhs from LinearMap.congr_fun h w
  refine TauCeti.TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_
  have hcomp : TauCeti.TensorWords.of ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) k
      (PiTensorProduct.tprod ℝ φ) =
      ∑ u : Fin k → Fin d,
        ((wordBasis d k).repr (PiTensorProduct.tprod ℝ φ) u) • tensorWord d u := by
    conv_lhs => rw [← (wordBasis d k).sum_repr (PiTensorProduct.tprod ℝ φ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, wordBasis_apply, tensorWord]
  rw [hcomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  simp only [lhs, rhs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
    MvPolynomial.algebraMap_eq, sigPolyLin_tensorWord, sigPolyWord]
  rcases k with _ | k
  · have h1 : tensorWord d u = 1 := by
      rw [TauCeti.TensorWords.one_eq_of_zero]
      exact TauCeti.TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0
    rw [h1, TauCeti.TensorWords.counit_one]; simp
  · rw [tensorWord, TauCeti.TensorWords.counit_of_of_ne_zero ℝ _ (Nat.succ_ne_zero k)]; simp

@[simp]
private lemma plSig_one {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plSig hn x 1 = 1 := by
  rw [plSig, PathSignature.polygonalSignature_def, PathSignature.pathSignature_one]

/-- **Signature polynomial algebra homomorphism (`def:Hnd_via_sig`, Ree Corollary)**
`H^d_n : ShuffleTensorWords ℝ (StrongDual ℝ (ℝ^d)) →ₐ[ℝ] ℝ[x₁, ..., xₙ]`. -/
noncomputable def sigPolyHom (d n : ℕ) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₐ[ℝ]
      MvPolynomial (Fin n × Fin d) ℝ where
  toFun x := sigPolyLin d n x.ofShuffle
  map_one' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [TauCeti.ShuffleTensorWords.ofShuffle_one, sigPolyLin_zero,
        TauCeti.TensorWords.counit_one, map_one]
    · symm
      refine sigPolyLin_unique hn fun x ↦ ?_
      simp [TauCeti.ShuffleTensorWords.ofShuffle_one]
  map_mul' a b := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [TauCeti.ShuffleTensorWords.ofShuffle_mul, sigPolyLin_zero,
        TauCeti.TensorWords.counit_shuffleMul, map_mul]
    · refine MvPolynomial.funext fun y ↦ ?_
      let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun j ↦ y (i, j))
      have hy : (fun p : Fin n × Fin d ↦ x p.1 p.2) = y := funext fun p ↦ rfl
      have h1 := aeval_sigPolyLin hn x (a * b).ofShuffle
      have h2 := aeval_sigPolyLin hn x a.ofShuffle
      have h3 := aeval_sigPolyLin hn x b.ofShuffle
      rw [hy] at h1 h2 h3
      simp only [MvPolynomial.aeval_eq_eval] at h1 h2 h3
      rw [h1, map_mul, h2, h3, TauCeti.ShuffleTensorWords.ofShuffle_mul, plSig_eq_evalSignature,
        plSig_eq_evalSignature, plSig_eq_evalSignature]
      exact PathSignature.pathSignature_shuffleMul (isPiecewiseC1On_plPath hn x) _ _
  map_zero' := by simp
  map_add' _ _ := by simp [map_add]
  commutes' r := by
    rw [TauCeti.ShuffleTensorWords.ofShuffle_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [sigPolyLin_zero, TauCeti.TensorWords.counit_one, map_one,
        ← Algebra.algebraMap_eq_smul_one]
    · have h1 : sigPolyLin d n 1 = 1 := by
        symm; exact sigPolyLin_unique hn fun x ↦ by simp
      rw [h1, ← Algebra.algebraMap_eq_smul_one]

/-- Pointwise evaluation of `sigPolyHom` extracts `x.ofShuffle`. -/
@[simp]
theorem sigPolyHom_apply (d n : ℕ)
    (x : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    sigPolyHom d n x = sigPolyLin d n x.ofShuffle := by rfl

/-- Evaluating `sigPolyHom` on `toShuffle ℝ _ w` recovers `sigPolyLin d n w`. -/
theorem sigPolyHom_toShuffle (d n : ℕ)
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    sigPolyHom d n (TauCeti.ShuffleTensorWords.toShuffle ℝ _ w) = sigPolyLin d n w := by
  rw [sigPolyHom_apply, TauCeti.ShuffleTensorWords.ofShuffle_toShuffle]

/-- Evaluating `sigPolyHom d n w` at `x : Fin n → ℝ^d` recovers `plSig hn x w.ofShuffle`. -/
theorem aeval_sigPolyHom {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (sigPolyHom d n w) =
      plSig hn x w.ofShuffle :=
  aeval_sigPolyLin hn x w.ofShuffle

/-- **Two-point base formula (`eq:H2`)**:
`H^d_2(i₁...iₖ)(x₀, x₁) = (1 / k!) * ∏ m, (x₁_{i_m} - x₀_{i_m})`. -/
theorem sigPolyHom_two_word (d k : ℕ) (u : Fin k → Fin d) :
    sigPolyHom d 2 (shuffleWord d u) =
      MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
        ∏ m : Fin k,
          (MvPolynomial.X ((1 : Fin 2), u m) - MvPolynomial.X ((0 : Fin 2), u m)) := by
  rw [sigPolyHom_apply, ofShuffle_shuffleWord]
  symm
  refine sigPolyLin_unique (by decide : 1 ≤ 2) fun x ↦ ?_
  simp only [map_mul, map_prod, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, plSig]
  have hconv := congrArg (fun f ↦ f.ofConv (tensorWord d u))
    (PathSignature.toConv_polygonalSignature_eq_listProd (n := 1)
      (fun j ↦ x (j.cast rfl)))
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    WithConv.ofConv_toConv] at hconv
  rw [show (fun j : Fin 2 ↦ x (j.cast rfl)) = x from rfl] at hconv
  rw [show (fun j : Fin 2 ↦ x (j.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2)))) = x from rfl,
    hconv, tensorWord, PathSignature.pathSignature_lineMap]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, coordDual_apply, PiLp.sub_apply]
  rfl

/-- **Recursive formula (`eq:Hnd_recursive1`)**: for `n ≥ 2`, `H^d_n(i₁...iₖ)(x₀, ..., x_{n-1})`
equals
`∑ j=0..k, (1/j!) * H^d_{n-1}(i_{j+1}...iₖ)(x₁, ..., x_{n-1}) * ∏_{m < j} (x₁ - x₀)_{i_m}`. -/
theorem sigPolyHom_recursive (d : ℕ) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (u : Fin k → Fin d) :
    sigPolyHom d n (shuffleWord d u) =
      ∑ j : Fin (k + 1),
        MvPolynomial.C ((Nat.factorial j.1 : ℝ)⁻¹) *
          MvPolynomial.rename
            (fun p : Fin (n - 1) × Fin d ↦ (p.1.succ.cast (by omega), p.2))
            (sigPolyHom d (n - 1)
              (shuffleWord d (fun r : Fin (k - j.1) ↦ u ⟨j.1 + r.1, by omega⟩))) *
          ∏ m : Fin j.1,
            (MvPolynomial.X (⟨1, by omega⟩, u (Fin.castLE (by omega) m)) -
              MvPolynomial.X (⟨0, by omega⟩, u (Fin.castLE (by omega) m))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sigPolyHom_apply, ofShuffle_shuffleWord]
  symm
  refine sigPolyLin_unique (by omega : 1 ≤ m + 2) fun x ↦ ?_
  simp only [map_sum, map_mul, map_prod, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.aeval_rename]
  have hn1 : 1 ≤ m + 1 := by omega
  let x' : Fin (m + 1 + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ x (j.cast rfl)
  let x_tail : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ x (j.succ.cast (by omega))
  have hconv := congrArg (fun f ↦ f.ofConv (tensorWord d u))
    (PathSignature.toConv_polygonalSignature_eq_listProd (n := m + 1) x')
  rw [List.ofFn_succ, List.prod_cons] at hconv
  have htail_conv :
      (List.ofFn fun i : Fin m ↦
        WithConv.toConv (PathSignature.pathSignature
          (AffineMap.lineMap (x' i.succ.castSucc) (x' i.succ.succ)) 0 1)).prod =
        WithConv.toConv (PathSignature.polygonalSignature (fun i : Fin (m + 1) ↦ x' i.succ)) := by
    rw [PathSignature.toConv_polygonalSignature_eq_listProd]
    congr 2
  rw [htail_conv] at hconv
  simp only [LinearMap.convMul_apply,
    TauCeti.TensorWords.comul_eq_deconcatenation, tensorWord,
    TauCeti.TensorWords.deconcatenation_of, TauCeti.TensorWords.deconcatenationComponent_tprod,
    map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
    PathSignature.pathSignature_lineMap] at hconv
  rw [show plSig (by omega : 1 ≤ m + 2) x (tensorWord d u) =
      PathSignature.polygonalSignature x' (TauCeti.TensorWords.of ℝ _ k
        (PiTensorProduct.tprod ℝ fun r ↦ coordDual d (u r))) from rfl, hconv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htail :
      MvPolynomial.aeval ((fun p : Fin (m + 2) × Fin d ↦ x p.1 p.2) ∘
        fun p : Fin (m + 2 - 1) × Fin d ↦ (p.1.succ.cast (by omega), p.2))
        (sigPolyHom d (m + 2 - 1)
          (shuffleWord d fun r : Fin (k - j.1) ↦ u ⟨j.1 + r.1, by omega⟩)) =
      PathSignature.polygonalSignature (fun i : Fin (m + 1) ↦ x' i.succ)
        (TauCeti.TensorWords.of ℝ _ (k - j.1) (PiTensorProduct.tprod ℝ fun r ↦
          coordDual d (u ⟨j.1 + r.1, by omega⟩))) := by
    have hae := aeval_sigPolyHom hn1 x_tail
      (shuffleWord d fun r : Fin (k - j.1) ↦ u ⟨j.1 + r.1, by omega⟩)
    rw [ofShuffle_shuffleWord, tensorWord, plSig] at hae
    exact hae
  rw [htail]
  have hx0 : (⟨0, by omega⟩ : Fin (m + 2)) = Fin.cast rfl 0 := Fin.ext rfl
  have hx1 : (⟨1, by omega⟩ : Fin (m + 2)) = Fin.cast rfl 1 := Fin.ext rfl
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, coordDual_apply, PiLp.sub_apply, x',
    hx0, hx1]
  ring

/-- **Worked example (L234)**: `H^3_3(123)(x₁, x₂, x₃)` expanded in increments
`a_i = x_{i+1} - x_i`. -/
theorem example_H33_123 (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    let a₁ : EuclideanSpace ℝ (Fin 3) := x 1 - x 0
    let a₂ : EuclideanSpace ℝ (Fin 3) := x 2 - x 1
    MvPolynomial.aeval (fun p : Fin 3 × Fin 3 ↦ x p.1 p.2)
      (sigPolyHom 3 3 (shuffleWord 3 ![0, 1, 2])) =
      (6 : ℝ)⁻¹ * (a₂ 0 * a₂ 1 * a₂ 2) + (2 : ℝ)⁻¹ * (a₂ 1 * a₂ 2) * a₁ 0 +
      a₂ 2 * ((2 : ℝ)⁻¹ * (a₁ 0 * a₁ 1)) + (6 : ℝ)⁻¹ * (a₁ 0 * a₁ 1 * a₁ 2) := by
  intro a₁ a₂
  rw [sigPolyHom_recursive 3 (by decide : 2 ≤ 3) 3 ![0, 1, 2]]
  have hsub (k : ℕ) (v : Fin k → Fin 3) (f : Fin (3 - 1) × Fin 3 → ℝ) :
      MvPolynomial.aeval f (sigPolyHom 3 (3 - 1) (shuffleWord 3 v)) =
        ((k.factorial : ℝ)⁻¹) * ∏ r : Fin k, (f (1, v r) - f (0, v r)) := by
    change MvPolynomial.aeval (fun p : Fin 2 × Fin 3 ↦ f (p.1, p.2))
      (sigPolyHom 3 2 (shuffleWord 3 v)) = _
    rw [sigPolyHom_two_word 3 k v]
    simp
  simp only [map_sum, map_mul, map_prod, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, hsub, Function.comp_def]
  rw [Fin.sum_univ_four]
  have hu : ∀ m : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) m = m := fun m ↦ by fin_cases m <;> rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.sub_zero, show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
    show (3 - 3 : ℕ) = 0 from rfl]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_succ, Fin.val_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, show Nat.factorial 3 = 6 by decide,
    Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, mul_one, hu]
  have hf0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have hf1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hf2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  have hc2 : ∀ h, (Fin.cast h (2 : Fin (3 - 1 + 1)) : Fin 3) = 2 := fun _ ↦ rfl
  have hc1 : ∀ h, (Fin.cast h (1 : Fin (3 - 1 + 1)) : Fin 3) = 1 := fun _ ↦ rfl
  have hprod0 (g : Fin (3 - (3 : Fin 4).1) → ℝ) : ∏ i, g i = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hi := i.isLt
      have h3 : (3 : Fin 4).1 = 3 := rfl
      omega
  have hprod3 (g : Fin (3 : Fin 4).1 → ℝ) :
      ∏ i, g i = g ⟨0, by decide⟩ * g ⟨1, by decide⟩ * g ⟨2, by decide⟩ := by
    rw [← Fintype.prod_equiv (finCongr (by decide : 3 = (3 : Fin 4).1))
      (fun i ↦ g (finCongr (by decide : 3 = (3 : Fin 4).1) i)) g fun _ ↦ rfl,
      Fin.prod_univ_three]
    rfl
  rw [hprod0, hprod3]
  dsimp only [a₁, a₂]
  simp only [PiLp.sub_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hc2, hc1,
    show (0 + 0 : ℕ) = 0 from rfl, show (0 + 1 : ℕ) = 1 from rfl,
    show (1 + 1 : ℕ) = 2 from rfl, hf0, hf1, hf2,
    show (Fin.castLE (by omega : 1 ≤ 3) (0 : Fin 1) : Fin 3) = 0 from rfl,
    show (Fin.castLE (by omega : 2 ≤ 3) (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castLE (by omega : 2 ≤ 3) (1 : Fin 2) : Fin 3) = 1 from rfl]
  norm_num
  ring

end SignaturePolynomials

/-! ### 3. Vanishing ideal and signature polynomial ring -/

section InvariantsAndIdeals

/-- The vanishing ideal `I(PL^d_n) := ker H^d_n` inside `ℝ⟨1, ..., d⟩_⊔`. -/
noncomputable def plIdeal (d n : ℕ) :
    Ideal (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :=
  RingHom.ker (sigPolyHom d n).toRingHom

/-- Membership in `plIdeal d n`. -/
@[simp]
theorem mem_plIdeal_iff (d n : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ plIdeal d n ↔ sigPolyHom d n w = 0 :=
  Iff.rfl

/-- The ring of signature polynomials `S^d[x₁, ..., xₙ] := im H^d_n ≤ ℝ[x₁, ..., xₙ]`. -/
noncomputable def sigPolyRing (d n : ℕ) : Subalgebra ℝ (MvPolynomial (Fin n × Fin d) ℝ) :=
  (sigPolyHom d n).range

/-- Membership in `sigPolyRing d n`. -/
@[simp]
theorem mem_sigPolyRing_iff (d n : ℕ) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    P ∈ sigPolyRing d n ↔
      ∃ w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))),
        sigPolyHom d n w = P :=
  Iff.rfl

/-- Canonical isomorphism `ℝ⟨1, ..., d⟩_⊔ / I(PL^d_n) ≃ₐ[ℝ] S^d[x₁, ..., xₙ]`. -/
noncomputable def sigPolyQuotEquiv (d n : ℕ) :
    (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) ⧸ plIdeal d n) ≃ₐ[ℝ]
      sigPolyRing d n :=
  let hker : plIdeal d n = RingHom.ker (sigPolyHom d n).rangeRestrict.toRingHom :=
    Ideal.ext fun _ ↦ by simp [plIdeal, RingHom.mem_ker, Subtype.ext_iff]
  (Ideal.quotientEquivAlgOfEq ℝ hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AlgHom.rangeRestrict_surjective (sigPolyHom d n)))

end InvariantsAndIdeals

end Papers.arxiv_2412_11283
