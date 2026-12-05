module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, "Manin triples and bialgebras of
   Left-Alia algebras associated to invariant theory", arXiv:2403.05339 (v1),
   https://arxiv.org/abs/2403.05339. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import PaperLib.Algebra.NonAssociative.LeftAlia.Representation
public import PaperLib.Algebra.NonAssociative.LeftAlia.Bialgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Alia Algebras, Representations, Matched Pairs, and Quadratic Forms (`arXiv:2403.05339v1`)

This module formalizes Section 3 ("Left-Alia Algebras and Their Representations") and Theorem A(a)
of Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, *Manin triples and bialgebras of
Left-Alia algebras associated to invariant theory* (`arXiv:2403.05339v1`,
`main.tex`).

## Main declarations

- **Section 3.1 (Left-Alia algebras and twisted derivations)**:
  `Papers.arxiv_2403_05339.lie_iff_skew_of_isLeftAlia`,
  `Papers.arxiv_2403_05339.isLeftAlia_of_comm`,
  `Papers.arxiv_2403_05339.twistedDeriv_comm_identity`,
  `Papers.arxiv_2403_05339.isLeftAlia_twistedBracket`,
  `Papers.arxiv_2403_05339.twistedBracket_eq_specialBracket`,
  `Papers.arxiv_2403_05339.isLeftAlia_specialBracket`.
- **Section 3.2 (Structure constants, 2-dimensional algebras, Example 3.8, and right Leibniz)**:
  `Papers.arxiv_2403_05339.isLeftAlia_iff_structConst`,
  `Papers.arxiv_2403_05339.structConst_sum_discrepancy_counterexample`,
  `Papers.arxiv_2403_05339.isLeftAlia_dim_two`,
  `Papers.arxiv_2403_05339.example38Bracket`,
  `Papers.arxiv_2403_05339.isLeftAlia_example38Bracket`,
  `Papers.arxiv_2403_05339.rightLeibniz_jacobi_eq_symJacobi`,
  `Papers.arxiv_2403_05339.rightLeibniz_isLeftAlia_of_jacobi`.
- **Sections 3.3–3.4 (Anti-pre-Lie algebras and Lie triple systems)**:
  `Papers.arxiv_2403_05339.isAntiPreLie_of_isLeftAlia`,
  `Papers.arxiv_2403_05339.isLieTripleSystem_twistedHalfCommTriple`,
  `Papers.arxiv_2403_05339.isLieTripleSystem_commTriple`.
- **Section 3.5 (Representations, duals, right-Alia duality, and matched pairs)**:
  `Papers.arxiv_2403_05339.isRepresentation_lie_neg_and_two`,
  `Papers.arxiv_2403_05339.isRepresentation_iff_semidirect`,
  `Papers.arxiv_2403_05339.isRepresentation_adjoint_and_lie`,
  `Papers.arxiv_2403_05339.isRepresentation_dual_and_coadjoint`,
  `Papers.arxiv_2403_05339.lie_coadjoint_semidirect`,
  `Papers.arxiv_2403_05339.rightAlia_opposite_and_dual`,
  `Papers.arxiv_2403_05339.isMatchedPair_iff_reps_and_compat`,
  `Papers.arxiv_2403_05339.matchedPair_eq_discrepancy_counterexample`.
- **Section 3.6 (Quadratic left-Alia algebras and invariant tensors)**:
  `Papers.arxiv_2403_05339.isInvariantBilin_skew_second`,
  `Papers.arxiv_2403_05339.isRepEquiv_adjoint_coadjoint`,
  `Papers.arxiv_2403_05339.isQuadraticLeftAlia_specialBracket_adjoint`,
  `Papers.arxiv_2403_05339.isQuadraticLeftAlia_semidirect_coadjoint`,
  `Papers.arxiv_2403_05339.isQuadraticLeftAlia_lie_semidirect_coadjoint`,
  `Papers.arxiv_2403_05339.isQuadraticLeftAlia_iff_bilinTensor`.

## Source correspondence

- Section 1.2, Theorem A(a) & Section 3.1 (ll. 272–273, 452–525):
  `lie_iff_skew_of_isLeftAlia`, `isLeftAlia_of_comm`, `twistedDeriv_comm_identity`,
  `isLeftAlia_twistedBracket`, `twistedBracket_eq_specialBracket`, `isLeftAlia_specialBracket`.
- Section 3.2, Proposition on structure constants (ll. 563–586):
  `isLeftAlia_iff_structConst`, `structConst_sum_discrepancy_counterexample`.
- Section 3.2, Proposition on 2-dimensional algebras (ll. 589–593): `isLeftAlia_dim_two`.
- Section 3.2, Example `\ref{ex:3-left}` (ll. 596–605): `example38Bracket`,
  `isLeftAlia_example38Bracket`.
- Section 3.2, Remark on right-Leibniz algebras (ll. 611–627):
  `rightLeibniz_jacobi_eq_symJacobi`, `rightLeibniz_isLeftAlia_of_jacobi`.
- Section 3.3, Remark on anti-pre-Lie algebras (ll. 633–654): `isAntiPreLie_of_isLeftAlia`.
- Section 3.4, Proposition & Remark on Lie triple systems (ll. 669–698):
  `isLieTripleSystem_twistedHalfCommTriple`, `isLieTripleSystem_commTriple`.
- Section 3.5, Representations, Proposition `\ref{pro:semi}`, Proposition `\ref{pro:dual rep}`,
  Examples & Right-Alia Remark (ll. 703–842): `isRepresentation_lie_neg_and_two`,
  `isRepresentation_iff_semidirect`, `isRepresentation_adjoint_and_lie`,
  `isRepresentation_dual_and_coadjoint`, `lie_coadjoint_semidirect`, `rightAlia_opposite_and_dual`.
- Section 3.5, Definition `\ref{match}` & Proposition `\ref{pro:322}` (ll. 861–884):
  `isMatchedPair_iff_reps_and_compat`, `matchedPair_eq_discrepancy_counterexample`.
- Section 3.6, Definition `\ref{qua}`, Remark, Lemma, Proposition `\ref{pro:2.8}`,
  Example `\ref{ex:2.9}`, Lie Remark, and Tensor Characterization Proposition (ll. 892–1041):
  `isInvariantBilin_skew_second`, `isRepEquiv_adjoint_coadjoint`,
  `isQuadraticLeftAlia_specialBracket_adjoint`, `isQuadraticLeftAlia_semidirect_coadjoint`,
  `isQuadraticLeftAlia_lie_semidirect_coadjoint`, `isQuadraticLeftAlia_iff_bilinTensor`.

## Formalization Notes

1. **Section 3.2, Structure-constants Proposition, Eq. `\eqref{structural-constants}` (l. 571 of
   `arXiv:2403.05339v1`)**: Eq. `\eqref{structural-constants}` sums over both `k` and `m`,
   `\sum_{k,m=1}^n (...) = 0`, instead of requiring the `m`-th coordinate `\sum_{k=1}^n (...) = 0`
   for each `m` separately. Summing over `m` loses sufficiency
   (`structConst_sum_discrepancy_counterexample` exhibits a 3-dimensional algebra over `ℂ`
   satisfying Eq. `\eqref{structural-constants}` that is not left-Alia). The repaired
   characterization is `isLeftAlia_iff_structConst`.
2. **Section 3.5, Proposition `\ref{pro:322}`, Eqs. `\eqref{eq:defi:matched pairs1}`–
   `\eqref{eq:defi:matched pairs2}` (ll. 874–877 of `arXiv:2403.05339v1`)**: In the first two terms
   on the right-hand side of `\eqref{eq:defi:matched pairs1}`, the source prints
   `(l_B - r_B)(a)[y, x]_A + (r_B - l_B)(a)[x, y]_A` instead of
   `[(l_B - r_B)(a)y, x]_A + [(r_B - l_B)(a)x, y]_A` (and symmetrically in
   `\eqref{eq:defi:matched pairs2}`). As literally printed, those two terms collapse to
   `(r_B - l_B)(a)([x, y]_A - [y, x]_A)`, which is violated by genuine matched pairs
   (`matchedPair_eq_discrepancy_counterexample`). The repaired characterization is
   `isMatchedPair_iff_reps_and_compat`.
3. **Section 1.2 (l. 268) vs. Section 3.1 Eq. `\eqref{eq:R-der}` (l. 486)**: Line 268 prints
   `[f, g]_R = D(f) g - R(f) D(g)` whereas Theorem `\ref{thm:R-D}` defines
   `[x, y]_R = x D(y) - R(y) D(x)`. Note that `D(f) g - R(f) D(g) = -(twistedBracket R D g f)`
   satisfies the right-Alia identity (`isRightAlia_introTwistedBracket`), whereas the Section 3.1
   definition `[x, y]_R = x D(y) - R(y) D(x)` is left-Alia (`isLeftAlia_twistedBracket`).
-/

@[expose] public section

namespace Papers.arxiv_2403_05339

open PaperLib.LeftAlia

/-! ### Section 3.1: Left-Alia Algebras and Twisted Derivations -/

section Section31

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Remark after Definition 3.1: an alternating left-Alia bracket over a ring where `2` is
invertible is skew-symmetric and satisfies the Jacobi identity (conversely, every Lie algebra is
left-Alia via `LeftAlia.isLeftAlia_lieBracket`). -/
theorem lie_iff_skew_of_isLeftAlia [Invertible (2 : R)] {μ : A →ₗ[R] A →ₗ[R] A}
    (hμ : IsLeftAlia μ) (halt : ∀ x : A, μ x x = 0) :
    (∀ x y : A, μ y x = -μ x y) ∧
      (∀ x y z : A, μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = 0) :=
  jacobi_of_isLeftAlia_alternating_of_invertible_two hμ halt

/-- Remark after Definition 3.1: every commutative bilinear operation defines a left-Alia algebra.
-/
theorem isLeftAlia_of_comm {μ : A →ₗ[R] A →ₗ[R] A} (hcomm : ∀ x y : A, μ x y = μ y x) :
    IsLeftAlia μ :=
  PaperLib.LeftAlia.isLeftAlia_of_comm hcomm

/-- Section 3.1 Lemma (Eq. `\eqref{eq:d-use}`): a twisted derivation `D` with respect to `σ` on a
commutative associative `R`-algebra satisfies `x * D y - D x * y = σ x * D y - D x * σ y`. -/
theorem twistedDeriv_comm_identity {B : Type*} [CommRing B] [Algebra R B] {σ D : B →ₗ[R] B}
    (hD : IsTwistedDerivation σ D) (x y : B) :
    x * D y - D x * y = σ x * D y - D x * σ y :=
  hD.comm_identity x y

/-- Theorem A(a) / Theorem `\ref{thm:R-D}`: for any twisted derivation `D` with respect to `σ` on a
commutative associative algebra `B`, `(B, twistedBracket σ D)` is a left-Alia algebra. -/
theorem isLeftAlia_twistedBracket {B : Type*} [CommRing B] [Algebra R B] {σ D : B →ₗ[R] B}
    (hD : IsTwistedDerivation σ D) :
    IsLeftAlia (twistedBracket σ D) :=
  hD.isLeftAlia_twistedBracket

/-- Special-bracket identification from the Remark after Theorem `\ref{thm:R-D}`:
`twistedBracket σ D = specialBracket ((2 : R) • D) (-D)`. -/
theorem twistedBracket_eq_specialBracket {B : Type*} [CommRing B] [Algebra R B] {σ D : B →ₗ[R] B}
    (hD : IsTwistedDerivation σ D) :
    twistedBracket σ D = specialBracket ((2 : R) • D) (-D) :=
  hD.twistedBracket_eq_specialBracket

/-- Remark after Theorem `\ref{thm:R-D}`: the special left-Alia bracket
`[x, y] = x * f y + g (x * y)` makes any commutative associative algebra `B` a left-Alia algebra.
-/
theorem isLeftAlia_specialBracket {B : Type*} [CommRing B] [Algebra R B] (f g : B →ₗ[R] B) :
    IsLeftAlia (specialBracket f g) :=
  PaperLib.LeftAlia.isLeftAlia_specialBracket f g

/-- The bracket `[f, g] = D(f) * g - σ(f) * D(g)` printed in Section 1.2 (l. 268) is the negated
opposite of `twistedBracket σ D`, hence defines a right-Alia algebra whenever `D` is a twisted
derivation with respect to `σ`. -/
theorem isRightAlia_introTwistedBracket {B : Type*} [CommRing B] [Algebra R B] {σ D : B →ₗ[R] B}
    (hD : IsTwistedDerivation σ D) :
    IsRightAlia (-(twistedBracket σ D).flip) := by
  rw [isRightAlia_iff_isLeftAlia_flip]
  intro x y z
  have h := hD.isLeftAlia_twistedBracket x y z
  change twistedBracket σ D (twistedBracket σ D x y) z +
      twistedBracket σ D (twistedBracket σ D y z) x +
      twistedBracket σ D (twistedBracket σ D z x) y =
    twistedBracket σ D (twistedBracket σ D y x) z +
      twistedBracket σ D (twistedBracket σ D z y) x +
      twistedBracket σ D (twistedBracket σ D x z) y at h
  simpa only [LinearMap.flip_apply, LinearMap.neg_apply, map_neg, neg_neg] using h

end Section31

/-! ### Section 3.2: Structure Constants, 2D Algebras, Example 3.8, and Right Leibniz Algebras -/

section Section32

/-- Repaired Proposition on structure constants (Section 3.2, ll. 563–586): an `R`-bilinear
operation `μ` on a free module with finite basis `b` is left-Alia if and only if for every
`i, j, l, m`, the `m`-th coordinate sum vanishes. -/
theorem isLeftAlia_iff_structConst {R A ι : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Fintype ι] (b : Module.Basis ι R A) (μ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftAlia μ ↔
      ∀ i j l m : ι,
        ∑ k : ι,
          ((structConst b μ i j k - structConst b μ j i k) * structConst b μ k l m +
            (structConst b μ j l k - structConst b μ l j k) * structConst b μ k i m +
            (structConst b μ l i k - structConst b μ i l k) * structConst b μ k j m) = 0 :=
  PaperLib.LeftAlia.isLeftAlia_iff_structConst b μ

/-- Counterexample showing that summing over `m` in Eq. `\eqref{structural-constants}` (l. 571 of
`arXiv:2403.05339v1`) is strictly weaker than `IsLeftAlia`: on `Fin 3 → ℂ` with the standard basis,
the bilinear map `[e₀, e₁] = e₀`, `[e₀, e₂] = e₁ - e₂` (other basis products zero) satisfies the
double sum `\sum_{k,m} (...) = 0` for all `i, j, l` yet fails the symmetric Jacobi identity. -/
theorem structConst_sum_discrepancy_counterexample :
    ∃ μ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ),
      (∀ i j l : Fin 3,
        ∑ m : Fin 3, ∑ k : Fin 3,
          ((structConst (Pi.basisFun ℂ (Fin 3)) μ i j k -
              structConst (Pi.basisFun ℂ (Fin 3)) μ j i k) *
            structConst (Pi.basisFun ℂ (Fin 3)) μ k l m +
            (structConst (Pi.basisFun ℂ (Fin 3)) μ j l k -
              structConst (Pi.basisFun ℂ (Fin 3)) μ l j k) *
            structConst (Pi.basisFun ℂ (Fin 3)) μ k i m +
            (structConst (Pi.basisFun ℂ (Fin 3)) μ l i k -
              structConst (Pi.basisFun ℂ (Fin 3)) μ i l k) *
            structConst (Pi.basisFun ℂ (Fin 3)) μ k j m) = 0) ∧
      ¬ IsLeftAlia μ := by
  let μ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.mk₂ ℂ
      (fun x y k ↦
        match k with
        | 0 => x 0 * y 1
        | 1 => x 0 * y 2
        | 2 => -(x 0 * y 2))
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
      (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
  refine ⟨μ, fun i j l ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [μ, structConst_apply, Pi.basisFun_apply, Pi.basisFun_repr, Fin.sum_univ_three]
  · have h1 := congrFun (h ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 1
    simp [μ] at h1

/-- Section 3.2 Proposition (ll. 589–593): on any 2-dimensional vector space over a field `K` (in
particular over `ℂ`), every `K`-bilinear map defines a left-Alia algebra. -/
theorem isLeftAlia_dim_two {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (h : Module.finrank K A = 2) (μ : A →ₗ[K] A →ₗ[K] A) : IsLeftAlia μ :=
  isLeftAlia_of_finrank_eq_two h μ

/-- Example `\ref{ex:3-left}` (ll. 596–605): the 3-dimensional left-Alia algebra bracket on
`Fin 3 → K` (in particular for `K = ℂ`) given on the standard basis by
`[e₁, e₂] = [e₁, e₃] = e₁`, `[e₂, e₁] = e₂`, `[e₃, e₁] = e₃`, and
`[e₁, e₁] = [e₂, e₂] = [e₃, e₃] = [e₂, e₃] = [e₃, e₂] = e₁ + e₂ + e₃`. -/
def example38Bracket (K : Type*) [CommRing K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y k ↦
      let s : K := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1
      match k with
      | 0 => s + x 0 * y 1 + x 0 * y 2
      | 1 => s + x 1 * y 0
      | 2 => s + x 2 * y 0)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp <;> ring)

/-- Definitional unfolding of `example38Bracket`. -/
theorem example38Bracket_def (K : Type*) [CommRing K] (x y : Fin 3 → K) (k : Fin 3) :
    example38Bracket K x y k =
      match k with
      | 0 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) +
          x 0 * y 1 + x 0 * y 2
      | 1 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) + x 1 * y 0
      | 2 => (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1) + x 2 * y 0 := by
  fin_cases k <;> rfl

@[simp, grind =] theorem example38Bracket_apply_zero (K : Type*) [CommRing K] (x y : Fin 3 → K) :
    example38Bracket K x y 0 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 0 * y 1 + x 0 * y 2 := rfl

@[simp, grind =] theorem example38Bracket_apply_one (K : Type*) [CommRing K] (x y : Fin 3 → K) :
    example38Bracket K x y 1 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 1 * y 0 := rfl

@[simp, grind =] theorem example38Bracket_apply_two (K : Type*) [CommRing K] (x y : Fin 3 → K) :
    example38Bracket K x y 2 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 1 * y 2 + x 2 * y 1 + x 2 * y 0 := rfl

/-- Verification of the basis table for Example `\ref{ex:3-left}` on `Fin 3 → K`. -/
theorem example38Bracket_basis (K : Type*) [CommRing K] :
    let e : Fin 3 → (Fin 3 → K) := fun i ↦ Pi.single i (1 : K)
    let u : Fin 3 → K := e 0 + e 1 + e 2
    example38Bracket K (e 0) (e 1) = e 0 ∧
    example38Bracket K (e 0) (e 2) = e 0 ∧
    example38Bracket K (e 1) (e 0) = e 1 ∧
    example38Bracket K (e 2) (e 0) = e 2 ∧
    example38Bracket K (e 0) (e 0) = u ∧
    example38Bracket K (e 1) (e 1) = u ∧
    example38Bracket K (e 2) (e 2) = u ∧
    example38Bracket K (e 1) (e 2) = u ∧
    example38Bracket K (e 2) (e 1) = u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> simp)

/-- Example `\ref{ex:3-left}`: `(Fin 3 → K, example38Bracket K)` is a 3-dimensional left-Alia
algebra over any commutative ring `K` (in particular `K = ℂ`). -/
theorem isLeftAlia_example38Bracket (K : Type*) [CommRing K] :
    IsLeftAlia (example38Bracket K) := by
  intro x y z
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      example38Bracket_apply_zero, example38Bracket_apply_one, example38Bracket_apply_two] <;>
    ring

/-- Section 3.2 Remark on right-Leibniz algebras (ll. 611–627): the cyclic right-nested Jacobi sum
equals the symmetric Jacobiator. -/
theorem rightLeibniz_jacobi_eq_symJacobi (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] (x y z : A) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ =
      symJacobi (rightLeibnizBracket R A) x y z :=
  PaperLib.LeftAlia.rightLeibniz_jacobi_eq_symJacobi R A x y z

/-- Section 3.2 Remark on right-Leibniz algebras: a right-Leibniz algebra satisfying the cyclic
right-nested Jacobi identity is a left-Alia algebra (and conversely). -/
theorem rightLeibniz_isLeftAlia_of_jacobi (R A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A]
    (h : ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0) :
    IsLeftAlia (rightLeibnizBracket R A) :=
  (isLeftAlia_rightLeibnizBracket_iff R A).mpr h

end Section32

/-! ### Sections 3.3–3.4: Anti-Pre-Lie Algebras and Lie Triple Systems -/

section Sections33And34

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Section 3.3 Remark (Eq. `\eqref{eq:anti-pre-Lie}`, ll. 648–654): a left-Alia algebra satisfying
`[x, [y, z]] - [y, [x, z]] = [[y, x] - [x, y], z]` is an anti-pre-Lie algebra. -/
theorem isAntiPreLie_of_isLeftAlia {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (h : ∀ x y z : A, μ x (μ y z) - μ y (μ x z) = μ (μ y x) z - μ (μ x y) z) :
    IsAntiPreLie μ :=
  (isAntiPreLie_iff_of_isLeftAlia hμ).mpr fun x y z ↦ by
    rw [map_sub, LinearMap.sub_apply]
    exact h x y z

/-- Section 3.4 Proposition (ll. 681–693): for a twisted derivation `D` with respect to `σ` on a
commutative associative algebra `B` over a ring where `2` is invertible, the ternary bracket
`[x, y, z]_σ = (1/2) [[x, y]_σ - [y, x]_σ, z]_σ` defines a Lie triple system whenever it satisfies
the fundamental identity `\eqref{eq:F-J}`. -/
theorem isLieTripleSystem_twistedHalfCommTriple [Invertible (2 : R)] {B : Type*} [CommRing B]
    [Algebra R B] {σ D : B →ₗ[R] B} (hD : IsTwistedDerivation σ D)
    (hfund : ∀ a b x y z : B,
      halfCommTriple (twistedBracket σ D) a b (halfCommTriple (twistedBracket σ D) x y z) =
        halfCommTriple (twistedBracket σ D) (halfCommTriple (twistedBracket σ D) a b x) y z +
        halfCommTriple (twistedBracket σ D) x (halfCommTriple (twistedBracket σ D) a b y) z +
        halfCommTriple (twistedBracket σ D) x y (halfCommTriple (twistedBracket σ D) a b z)) :
    IsLieTripleSystem (halfCommTriple (twistedBracket σ D)) :=
  hD.isLeftAlia_twistedBracket.isLieTripleSystem_halfCommTriple_of_fundamental hfund

/-- Section 3.4 Remark (ll. 695–698): for any left-Alia algebra `(A, μ)`, the ternary bracket
`[x, y, z] = [[x, y] - [y, x], z]` defines a Lie triple system whenever it satisfies the
fundamental identity `\eqref{eq:F-J}`. -/
theorem isLieTripleSystem_commTriple {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ)
    (hfund : ∀ a b x y z : A,
      commTriple μ a b (commTriple μ x y z) =
        commTriple μ (commTriple μ a b x) y z +
        commTriple μ x (commTriple μ a b y) z +
        commTriple μ x y (commTriple μ a b z)) :
    IsLieTripleSystem (commTriple μ) :=
  hμ.isLieTripleSystem_commTriple_of_fundamental hfund

end Sections33And34

/-! ### Section 3.5: Representations, Duals, Right-Alia Duality, and Matched Pairs -/

section Section35

variable {R A B V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]

/-- Section 3.5 Example (ll. 716–723): any representation `(ρ, V)` of a Lie algebra `L` induces
two left-Alia representations `(ρ, -ρ, V)` and `(ρ, 2 • ρ, V)` of `L`. -/
theorem isRepresentation_lie_neg_and_two {L : Type*} [LieRing L] [LieAlgebra R L]
    (ρ : L →ₗ[R] Module.End R V)
    (hρ : ∀ x y : L, ∀ v : V, ρ ⁅x, y⁆ v = ρ x (ρ y v) - ρ y (ρ x v)) :
    IsRepresentation (lieBracket R L) ρ (-ρ) ∧
      IsRepresentation (lieBracket R L) ρ ((2 : R) • ρ) :=
  ⟨isRepresentation_lie_neg ρ hρ, isRepresentation_lie_two ρ hρ⟩

/-- Section 3.5 Proposition `\ref{pro:semi}` (ll. 739–750): `(l, r, V)` is a representation of a
left-Alia algebra `(A, μ)` if and only if the semi-direct product `semidirectBracket μ l r` makes
`A × V` a left-Alia algebra. -/
theorem isRepresentation_iff_semidirect {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation μ l r ↔ IsLeftAlia (semidirectBracket μ l r) :=
  isRepresentation_iff_isLeftAlia_semidirect hA l r

/-- Section 3.5 Adjoint Representation Example (ll. 757–765): `(leftMul μ, rightMul μ)` is a
representation of any left-Alia algebra `(A, μ)`, and for a Lie algebra `L` it equals
`(ad, -ad)`. -/
theorem isRepresentation_adjoint_and_lie {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    {L : Type*} [LieRing L] [LieAlgebra R L] :
    IsRepresentation μ (leftMul μ) (rightMul μ) ∧
      leftMul (lieBracket R L) = (LieAlgebra.ad R L : L →ₗ[R] Module.End R L) ∧
      rightMul (lieBracket R L) = -(LieAlgebra.ad R L : L →ₗ[R] Module.End R L) ∧
      IsRepresentation (lieBracket R L) (LieAlgebra.ad R L : L →ₗ[R] Module.End R L)
        (-(LieAlgebra.ad R L : L →ₗ[R] Module.End R L)) :=
  ⟨hA.isRepresentation_adjoint, leftMul_lieBracket, rightMul_lieBracket,
    by
      rw [← rightMul_lieBracket (R := R) (L := L), ← leftMul_lieBracket (R := R) (L := L)]
      exact (isLeftAlia_lieBracket R L).isRepresentation_adjoint⟩

/-- Section 3.5 Proposition `\ref{pro:dual rep}` (ll. 778–795): the dual of a representation
`(l, r, V)` is `(l*, l* - r*, V*)`; in particular, `(L*, L* - R*, A*)` is the coadjoint
representation of any left-Alia algebra `(A, μ)`. -/
theorem isRepresentation_dual_and_coadjoint {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    {l r : A →ₗ[R] Module.End R V} (h : IsRepresentation μ l r) :
    IsRepresentation μ (negDualMap l) (negDualMap l - negDualMap r) ∧
      IsRepresentation μ (negDualMap (leftMul μ))
        (negDualMap (leftMul μ) - negDualMap (rightMul μ)) :=
  ⟨h.dual, hA.isRepresentation_coadjoint⟩

/-- Section 3.5 Lie Coadjoint Example (ll. 797–805): for a Lie algebra `L`, the coadjoint
representation as a left-Alia algebra is `(ad*, 2 ad*, L*)`, giving a left-Alia algebra structure
`L ⋉_{ad*, 2 ad*} L*` on `L × L*`. -/
theorem lie_coadjoint_semidirect (L : Type*) [LieRing L] [LieAlgebra R L] :
    negDualMap (leftMul (lieBracket R L)) - negDualMap (rightMul (lieBracket R L)) =
        (2 : R) • negDualMap (LieAlgebra.ad R L : L →ₗ[R] Module.End R L) ∧
      IsLeftAlia (semidirectBracket (lieBracket R L)
        (negDualMap (LieAlgebra.ad R L : L →ₗ[R] Module.End R L))
        ((2 : R) • negDualMap (LieAlgebra.ad R L : L →ₗ[R] Module.End R L))) := by
  have hsub :
      negDualMap (leftMul (lieBracket R L)) - negDualMap (rightMul (lieBracket R L)) =
        (2 : R) • negDualMap (LieAlgebra.ad R L : L →ₗ[R] Module.End R L) := by
    rw [leftMul_lieBracket, rightMul_lieBracket, negDualMap_neg, sub_neg_eq_add, two_smul]
  refine ⟨hsub, ?_⟩
  rw [← semidirectBracket_coadjoint_lieBracket (R := R) L]
  exact (isLeftAlia_lieBracket R L).isRepresentation_coadjoint.isLeftAlia_semidirect
    (isLeftAlia_lieBracket R L)

/-- Section 3.5 Right-Alia Remark (ll. 829–842): `(A, μ)` is right-Alia if and only if its opposite
`(A, μ.flip)` is left-Alia, and the dual of a right-Alia representation `(l, r, V)` is
`(r* - l*, r*, V*)`. -/
theorem rightAlia_opposite_and_dual (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    (IsRightAlia μ ↔ IsLeftAlia μ.flip) ∧
      (IsRightAliaRepresentation μ l r →
        IsRightAliaRepresentation μ (negDualMap r - negDualMap l) (negDualMap r)) :=
  ⟨isRightAlia_iff_isLeftAlia_flip μ, fun h ↦ h.dual⟩

/-- Section 3.5 Proposition `\ref{pro:322}` (repaired Eqs. `\eqref{eq:defi:matched pairs1}`–
`\eqref{eq:defi:matched pairs2}`, ll. 870–884): characterization of matched pairs of left-Alia
algebras in terms of representations and the two compatibility equations. -/
theorem isMatchedPair_iff_reps_and_compat {μA : A →ₗ[R] A →ₗ[R] A} {μB : B →ₗ[R] B →ₗ[R] B}
    (hA : IsLeftAlia μA) (hB : IsLeftAlia μB)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    IsMatchedPair μA μB lA rA lB rB ↔
      IsRepresentation μA lA rA ∧ IsRepresentation μB lB rB ∧
        IsMatchedPairCompat μA lA rA lB rB ∧ IsMatchedPairCompat μB lB rB lA rA :=
  PaperLib.LeftAlia.isMatchedPair_iff_reps_and_compat hA hB lA rA lB rB

private def aff2LieBracket :
    (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y k ↦ if k = 1 then x 0 * y 1 - x 1 * y 0 else 0)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)

private def aff2DerivLeft : ℂ →ₗ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun a x k ↦ if k = 1 then a * x 1 else 0)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)
    (fun _ _ _ ↦ by ext k; fin_cases k <;> simp; ring)

/-- Counterexample showing that the literally printed Eq. `\eqref{eq:defi:matched pairs1}` (l. 874
of `arXiv:2403.05339v1`, which applies `(l_B - r_B)(a)` outside `[y, x]_A` instead of inside)
fails for a genuine matched pair over `ℂ`: take `A = Fin 2 → ℂ` with the non-abelian Lie bracket
`[e₀, e₁] = e₁`, `B = ℂ` with zero bracket, `l_A = r_A = 0`, and `B` acting on `A` by the inner
derivation `D(x₀, x₁) = (0, x₁)` via `l_B(a) = a • D` and `r_B(a) = -a • D`. -/
theorem matchedPair_eq_discrepancy_counterexample :
    ∃ (μA : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      (μB : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)
      (lA rA : (Fin 2 → ℂ) →ₗ[ℂ] Module.End ℂ ℂ)
      (lB rB : ℂ →ₗ[ℂ] Module.End ℂ (Fin 2 → ℂ)),
      IsLeftAlia μA ∧ IsLeftAlia μB ∧
      IsMatchedPair μA μB lA rA lB rB ∧
      ¬ (∀ (x y : Fin 2 → ℂ) (a : ℂ),
        rB a (μA x y - μA y x) =
          (lB - rB) a (μA y x) + (rB - lB) a (μA x y) +
            lB ((rA - lA) y a) x + lB ((lA - rA) x a) y) := by
  have hA : IsLeftAlia aff2LieBracket :=
    isLeftAlia_of_basis_fin_two (Pi.basisFun ℂ (Fin 2)) aff2LieBracket
  have hB : IsLeftAlia (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) := isLeftAlia_zero
  have hmp : IsMatchedPair aff2LieBracket (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) 0 0
      aff2DerivLeft (-aff2DerivLeft) := by
    rw [isMatchedPair_iff_reps_and_compat hA hB]
    refine ⟨isRepresentation_zero _, ?_, ?_, isMatchedPairCompat_zero_left _ _⟩
    · intro a b x; ext k; fin_cases k <;> simp [aff2DerivLeft]; ring
    · intro x y a; ext k; fin_cases k <;> simp [aff2LieBracket, aff2DerivLeft]; ring
  refine ⟨aff2LieBracket, 0, 0, 0, aff2DerivLeft, -aff2DerivLeft, hA, hB, hmp, fun hlit ↦ ?_⟩
  have h1 := congrFun (hlit ![1, 0] ![0, 1] 1) 1
  simp [aff2LieBracket, aff2DerivLeft] at h1
  norm_num at h1

end Section35

/-! ### Section 3.6: Quadratic Left-Alia Algebras and Invariant Tensors -/

section Section36

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Section 3.6 Remark (Eq. `\eqref{eq:inv}`, ll. 899–904): a symmetric invariant bilinear form
satisfies `B([x, y], z) + B(y, [x, z]) = 0`. -/
theorem isInvariantBilin_skew_second {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hInv : IsInvariantBilin μ B) (hSymm : B.IsSymm) (x y z : A) :
    B (μ x y) z + B y (μ x z) = 0 :=
  hInv.skew_second hSymm x y z

/-- Section 3.6 Lemma (ll. 908–925): for a quadratic left-Alia algebra `(A, μ, B)`, the induced
isomorphism `B^♮ : A ≃ₗ[R] A*` is an equivalence between the adjoint and coadjoint representations.
-/
theorem isRepEquiv_adjoint_coadjoint {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A}
    (h : IsQuadraticLeftAlia μ B) :
    IsRepEquiv (leftMul μ) (rightMul μ) (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ)) h.toDualEquiv :=
  h.isRepEquiv_adjoint_coadjoint

/-- Section 3.6 Proposition `\ref{pro:2.8}` (ll. 929–955): on a commutative associative algebra `A`
with a nondegenerate symmetric invariant bilinear form `B` and `B`-adjoint maps `f, fHat`,
`(A, specialBracket f (-fHat), B)` is a quadratic left-Alia algebra. -/
theorem isQuadraticLeftAlia_specialBracket_adjoint {BAlg : Type*} [CommRing BAlg] [Algebra R BAlg]
    (B : LinearMap.BilinForm R BAlg) (hSymm : B.IsSymm) (hBij : Function.Bijective B)
    (hAssocInv : ∀ x y z : BAlg, B (x * y) z = B x (y * z)) (f fHat : BAlg →ₗ[R] BAlg)
    (hAdj : ∀ x y : BAlg, B (fHat x) y = B x (f y)) :
    IsQuadraticLeftAlia (specialBracket f (-fHat)) B :=
  PaperLib.LeftAlia.isQuadraticLeftAlia_specialBracket_adjoint B hSymm hBij hAssocInv f fHat hAdj

/-- Section 3.6 Example `\ref{ex:2.9}` (ll. 964–987): for a left-Alia algebra `(A, μ)` on a
reflexive `R`-module `A` (in particular any finite-dimensional vector space), the coadjoint
semi-direct product `A ⋉_{L*, L* - R*} A*` equipped with `doublePairing R A` is a quadratic
left-Alia algebra. -/
theorem isQuadraticLeftAlia_semidirect_coadjoint [Module.IsReflexive R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsLeftAlia μ) :
    IsQuadraticLeftAlia (semidirectBracket μ (negDualMap (leftMul μ))
      (negDualMap (leftMul μ) - negDualMap (rightMul μ))) (doublePairing R A) :=
  hμ.isQuadraticLeftAlia_semidirect_coadjoint

/-- Section 3.6 Remark after Example `\ref{ex:2.9}` (ll. 989–991): any Lie algebra `L` (whose
underlying module is reflexive) yields a quadratic left-Alia algebra
`(L ⋉_{ad*, 2 ad*} L*, B_d)`. -/
theorem isQuadraticLeftAlia_lie_semidirect_coadjoint (L : Type*) [LieRing L] [LieAlgebra R L]
    [Module.IsReflexive R L] :
    IsQuadraticLeftAlia (semidirectBracket (lieBracket R L) (negDualMap (LieAlgebra.ad R L))
      ((2 : R) • negDualMap (LieAlgebra.ad R L))) (doublePairing R L) :=
  PaperLib.LeftAlia.isQuadraticLeftAlia_lie_semidirect_coadjoint L

/-- Section 3.6 Tensor Characterization Proposition (ll. 1015–1041): for a left-Alia algebra
`(A, μ)` on a finitely generated free `R`-module `A` and a bijective bilinear form `B`,
`(A, μ, B)` is a quadratic left-Alia algebra if and only if the associated tensor
`bilinTensor B hBij` is symmetric and invariant. -/
theorem isQuadraticLeftAlia_iff_bilinTensor [Module.Free R A] [Module.Finite R A]
    {μ : A →ₗ[R] A →ₗ[R] A} (hA : IsLeftAlia μ)
    (B : LinearMap.BilinForm R A) (hBij : Function.Bijective B) :
    IsQuadraticLeftAlia μ B ↔
      tensorSwap R A (bilinTensor B hBij) = bilinTensor B hBij ∧
        IsInvariantTensor μ (bilinTensor B hBij) :=
  isQuadraticLeftAlia_iff_tensorSwap_and_isInvariantTensor hA B hBij

end Section36

end Papers.arxiv_2403_05339
