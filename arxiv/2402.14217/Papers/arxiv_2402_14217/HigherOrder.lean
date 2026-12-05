module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Nazar Korniichuk,
   Kostiantyn Molokanov, Severyn Khomych, "The diagonal derivative of a skew Schur polynomial",
   arXiv:2402.14217, https://arxiv.org/abs/2402.14217v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Second-Order Diagonal Differential Operator and Non-Locality in the Schur Basis

Section 7 (Final Remark 3) of Grinberg, Korniichuk, Molokanov, and Khomych (`arXiv:2402.14217v1`)
considers the second-order diagonal differential operator
$$\nabla' := \frac{\partial^2}{\partial x_1^2} + \frac{\partial^2}{\partial x_2^2} + \cdots +
\frac{\partial^2}{\partial x_N^2}$$
on the polynomial ring in $N$ variables — formalized by the canonical polynomial Laplacian
`MvPolynomial.laplacian` from `TauCeti.RingTheory.MvPolynomial.Harmonic` — and observes that,
unlike the first-order diagonal derivation, the Schur-basis expansion of
$\nabla'(s_{\lambda/\mu})$ loses locality: for $N = 3$, the expansion of $\nabla'(s_{(5,3,0)})$ in
the Schur basis contains $2 s_{(2,2,2)}$, where the diagram $(2, 2, 2)$ is not even contained in
$(5, 3, 0)$.

1. **Properties of `MvPolynomial.laplacian`**: we record evaluation on squared generators,
   naturality under coefficient homomorphisms and alphabet equivalences, symmetry preservation
   (complementing `MvPolynomial.IsHomogeneous.laplacian`), preservation of
   `TauCeti.symmetricHomogeneousSubmodule` (lowering degree by $2$), and a characteristic-zero
   witness that `MvPolynomial.laplacian` is not a derivation.
2. **Exact Schur expansion and non-locality for $N = 3$**: via the Jacobi–Trudi identity and the
   convolution recurrence between complete homogeneous and elementary symmetric polynomials in three
   variables, we establish over every commutative ring `R` that
   $$\nabla'\bigl(s_{(5,3,0)}\bigr) =
     8 s_{(5,1,0)} + 8 s_{(4,2,0)} + 30 s_{(3,3,0)} + 2 s_{(2,2,2)},$$
   extract the coordinate $2$ at $(2, 2, 2)$ in `TauCeti.schurPolyBasis (Fin 3) ℤ 6`, and verify
   $(2, 2, 2) \not\subseteq (5, 3, 0)$.

## Main declarations

- `Papers.arxiv_2402_14217.laplacian_X_sq`,
  `Papers.arxiv_2402_14217.laplacian_map`,
  `Papers.arxiv_2402_14217.laplacian_rename`: squared-generator evaluation and coefficient or
  variable naturality for `MvPolynomial.laplacian`.
- `Papers.arxiv_2402_14217.laplacian_X_mul_X_ne`: witness over any characteristic-zero
  commutative ring that `MvPolynomial.laplacian` does not satisfy the Leibniz derivation rule.
- `Papers.arxiv_2402_14217.isSymmetric_laplacian`,
  `Papers.arxiv_2402_14217.laplacian_mem_symmetricHomogeneousSubmodule`: symmetry preservation
  and action on `TauCeti.symmetricHomogeneousSubmodule`.
- `Papers.arxiv_2402_14217.laplacian_diagramSchurPoly_five_three`: exact Schur expansion of
  $\nabla'(s_{(5,3,0)})$ in $N = 3$ variables over any commutative ring.
- `Papers.arxiv_2402_14217.schurPolyBasis_repr_laplacian_five_three_at_two_two_two`: exact
  coordinate $2$ at $(2, 2, 2)$ in `TauCeti.schurPolyBasis (Fin 3) ℤ 6`.
- `Papers.arxiv_2402_14217.not_ofRowLens_two_two_two_le_five_three`: non-containment
  $(2, 2, 2) \not\subseteq (5, 3)$ witnessing failure of locality in the Schur basis.

## Source correspondence

Source file: `main.tex` (`arXiv:2402.14217v1`, Section 7, Final
Remark 3, lines 1019–1029)

- Operator $\nabla' = \sum_{k=1}^N \partial^2 / \partial x_k^2$ (lines 1020–1022): canonical
  `MvPolynomial.laplacian`, with `laplacian_X_mul_X_ne`, `isSymmetric_laplacian`, and
  `laplacian_mem_symmetricHomogeneousSubmodule`.
- Expansion of $\nabla'(s_{(5,3,0)})$ for $N = 3$ and its $2 s_{(2,2,2)}$ non-local term
  (lines 1026–1028): `laplacian_diagramSchurPoly_five_three`,
  `schurPolyBasis_repr_laplacian_five_three_at_two_two_two`,
  `not_ofRowLens_two_two_two_le_five_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14217

open Finset MvPolynomial TauCeti

/-! ### Properties of `MvPolynomial.laplacian` -/

section LaplacianAPI

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- `MvPolynomial.laplacian` sends every squared generator `X i ^ 2` to `2`. -/
theorem laplacian_X_sq (i : σ) :
    (MvPolynomial.laplacian ((X i : MvPolynomial σ R) ^ 2) : MvPolynomial σ R) = 2 := by
  classical
  rw [MvPolynomial.laplacian_apply, Finset.sum_eq_single i]
  · rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one,
      map_add, MvPolynomial.pderiv_X_self, one_add_one_eq_two]
  · intro j _ hji
    rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hji.symm,
      zero_mul, mul_zero, add_zero, map_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `MvPolynomial.laplacian` commutes with pushing forward coefficients along a semiring
homomorphism. -/
theorem laplacian_map {S : Type*} [CommSemiring S] (φ : R →+* S) (f : MvPolynomial σ R) :
    MvPolynomial.laplacian (MvPolynomial.map φ f) =
      MvPolynomial.map φ (MvPolynomial.laplacian f) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]

/-- `MvPolynomial.laplacian` commutes with renaming variables along an equivalence of alphabets. -/
theorem laplacian_rename {τ : Type*} [Fintype τ] (e : σ ≃ τ) (f : MvPolynomial σ R) :
    MvPolynomial.laplacian (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.laplacian f) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.pderiv_rename e.injective, MvPolynomial.pderiv_rename e.injective]

end LaplacianAPI

section NonDerivation

/-- Over any commutative ring of characteristic zero, `MvPolynomial.laplacian` fails the Leibniz
derivation identity on `X i * X i`. -/
theorem laplacian_X_mul_X_ne (R : Type*) [CommRing R] [CharZero R]
    {σ : Type*} [Fintype σ] (i : σ) :
    MvPolynomial.laplacian ((X i : MvPolynomial σ R) * X i) ≠
      X i * MvPolynomial.laplacian (X i) + MvPolynomial.laplacian (X i) * X i := by
  rw [← sq, laplacian_X_sq, MvPolynomial.laplacian_X, mul_zero, zero_mul, add_zero]
  intro h
  have h2 : (2 : R) = 0 := by
    simpa [map_ofNat] using congrArg MvPolynomial.constantCoeff h
  exact two_ne_zero h2

end NonDerivation

/-! ### Symmetry and Homogeneity Preservation -/

section SymmetryHomogeneity

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- `MvPolynomial.laplacian` preserves symmetric polynomials. -/
theorem isSymmetric_laplacian {f : MvPolynomial σ R}
    (hf : f.IsSymmetric) : (MvPolynomial.laplacian f).IsSymmetric := by
  intro e
  rw [← laplacian_rename e f, hf e]

/-- `MvPolynomial.laplacian` maps `TauCeti.symmetricHomogeneousSubmodule σ R (n + 2)` into
`TauCeti.symmetricHomogeneousSubmodule σ R n`. -/
theorem laplacian_mem_symmetricHomogeneousSubmodule {n : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ symmetricHomogeneousSubmodule σ R (n + 2)) :
    MvPolynomial.laplacian f ∈ symmetricHomogeneousSubmodule σ R n := by
  obtain ⟨hsym, hhom⟩ := mem_symmetricHomogeneousSubmodule.mp hf
  exact mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_laplacian hsym, by simpa using hhom.laplacian⟩

end SymmetryHomogeneity

/-! ### Exact Schur Expansion of $\nabla'(s_{(5,3,0)})$ for $N = 3$ and Non-Locality -/

section NonLocalityWitness

/-- Formal gradient dot product $\sum_{i=0}^2 (\partial_i f)(\partial_i g)$ in three variables over
`ℤ`, used as the bilinear cross-term in `MvPolynomial.laplacian_mul`. -/
private noncomputable def gradDot (f g : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ i : Fin 3, MvPolynomial.pderiv i f * MvPolynomial.pderiv i g

private theorem laplacian_mul_eq_gradDot (f g : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.laplacian (f * g) =
      MvPolynomial.laplacian f * g + 2 * gradDot f g + f * MvPolynomial.laplacian g :=
  MvPolynomial.laplacian_mul f g

private theorem gradDot_mul_left (f₁ f₂ g : MvPolynomial (Fin 3) ℤ) :
    gradDot (f₁ * f₂) g = f₁ * gradDot f₂ g + f₂ * gradDot f₁ g := by
  simp only [gradDot, MvPolynomial.pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gradDot_mul_right (f g₁ g₂ : MvPolynomial (Fin 3) ℤ) :
    gradDot f (g₁ * g₂) = g₁ * gradDot f g₂ + g₂ * gradDot f g₁ := by
  simp only [gradDot, MvPolynomial.pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gradDot_two_left (g : MvPolynomial (Fin 3) ℤ) :
    gradDot 2 g = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← map_ofNat MvPolynomial.C, MvPolynomial.pderiv_C, zero_mul]

/-- Explicit elementary symmetric polynomials in three variables over `ℤ`, together with vanishing
in degrees at least `4`. -/
private theorem esymm_fin_three :
    MvPolynomial.esymm (Fin 3) ℤ 1 = X 0 + X 1 + X 2 ∧
      MvPolynomial.esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 ∧
      MvPolynomial.esymm (Fin 3) ℤ 3 = X 0 * X 1 * X 2 ∧
      ∀ k : ℕ, 4 ≤ k → MvPolynomial.esymm (Fin 3) ℤ k = 0 := by
  have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by decide
  refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
  · simp (config := { decide := true }) only [MvPolynomial.esymm, h1, Finset.sum_insert,
      Finset.prod_singleton, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      add_assoc]
  · simp (config := { decide := true }) only [MvPolynomial.esymm, h2, Finset.sum_insert,
      Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton, Finset.mem_insert,
      Finset.mem_singleton, add_assoc]
  · simp (config := { decide := true }) only [MvPolynomial.esymm, h3, Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
      mul_assoc]
  · rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]

/-- Three-term recurrence for complete homogeneous symmetric polynomials in three variables:
$h_{m + 3} = e_1 h_{m + 2} - e_2 h_{m + 1} + e_3 h_m$. -/
private theorem hsymm_fin_three_rec (m : ℕ) :
    MvPolynomial.hsymm (Fin 3) ℤ (m + 3) =
      MvPolynomial.esymm (Fin 3) ℤ 1 * MvPolynomial.hsymm (Fin 3) ℤ (m + 2) -
        MvPolynomial.esymm (Fin 3) ℤ 2 * MvPolynomial.hsymm (Fin 3) ℤ (m + 1) +
        MvPolynomial.esymm (Fin 3) ℤ 3 * MvPolynomial.hsymm (Fin 3) ℤ m := by
  have hconv := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin 3) ℤ (m + 3)
  rw [ite_eq_right (by omega)] at hconv
  obtain ⟨_, _, _, hzero⟩ := esymm_fin_three
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ] at hconv
  have htail : ∑ r ∈ Finset.range m,
      MvPolynomial.hsymm (Fin 3) ℤ r *
        ((-1 : MvPolynomial (Fin 3) ℤ) ^ (m + 3 - r) *
          MvPolynomial.esymm (Fin 3) ℤ (m + 3 - r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hlt : r < m := Finset.mem_range.mp hr
    rw [hzero (m + 3 - r) (by omega), mul_zero, mul_zero]
  rw [htail, zero_add, Nat.sub_self, MvPolynomial.esymm_zero,
    show m + 3 - (m + 2) = 1 by omega,
    show m + 3 - (m + 1) = 2 by omega,
    show m + 3 - m = 3 by omega] at hconv
  linear_combination hconv

/-- Jacobi–Trudi formula specialized to a two-row diagram `[a, b]` in three variables over `ℤ`. -/
private theorem diagramSchurPoly_ofRowLens_pair (a b : ℕ) (hab : [a, b].SortedGE)
    (ha : 0 < a) (hb : 0 < b) :
    diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [a, b] hab) =
      MvPolynomial.hsymm (Fin 3) ℤ a * MvPolynomial.hsymm (Fin 3) ℤ b -
        MvPolynomial.hsymm (Fin 3) ℤ (a + 1) * MvPolynomial.hsymm (Fin 3) ℤ (b - 1) := by
  have hcol : (YoungDiagram.ofRowLens [a, b] hab).colLen 0 ≤ 2 := by
    rw [← YoungDiagram.length_rowLens,
      YoungDiagram.rowLens_length_ofRowLens (by simp [ha, hb])]
    rfl
  have hr0 : (YoungDiagram.ofRowLens [a, b] hab).rowLen 0 = a :=
    YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩
  have hr1 : (YoungDiagram.ofRowLens [a, b] hab).rowLen 1 = b :=
    YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩
  rw [diagramSchurPoly_eq_det_hsymmInt 3 _ hcol, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1, Nat.cast_zero, Nat.cast_one]
  have ha1 : (a : ℤ) - 0 + 0 = (a : ℕ) := by omega
  have ha2 : (a : ℤ) - 0 + 1 = ((a + 1 : ℕ) : ℤ) := by omega
  have hb1 : (b : ℤ) - 1 + 0 = ((b - 1 : ℕ) : ℤ) := by omega
  have hb2 : (b : ℤ) - 1 + 1 = (b : ℕ) := by omega
  rw [ha1, ha2, hb1, hb2, hsymmInt_natCast, hsymmInt_natCast, hsymmInt_natCast, hsymmInt_natCast]

/-- Integer-coefficient specialization of `laplacian_diagramSchurPoly_five_three`. -/
private theorem laplacian_diagramSchurPoly_five_three_int :
    MvPolynomial.laplacian
        (diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 3] (by decide))) =
      8 • diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 1] (by decide)) +
        8 • diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [4, 2] (by decide)) +
        30 • diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [3, 3] (by decide)) +
        2 • diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [2, 2, 2] (by decide)) := by
  obtain ⟨he1_eq, he2_eq, he3_eq, _⟩ := esymm_fin_three
  set e1 : MvPolynomial (Fin 3) ℤ := X 0 + X 1 + X 2
  set e2 : MvPolynomial (Fin 3) ℤ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  set e3 : MvPolynomial (Fin 3) ℤ := X 0 * X 1 * X 2
  have hh0 : MvPolynomial.hsymm (Fin 3) ℤ 0 = 1 := MvPolynomial.hsymm_zero (Fin 3) ℤ
  have hh1 : MvPolynomial.hsymm (Fin 3) ℤ 1 = e1 := by
    have hc := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin 3) ℤ 1
    rw [ite_eq_right one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one, hh0, he1_eq,
      MvPolynomial.esymm_zero] at hc
    linear_combination hc
  have hh2 : MvPolynomial.hsymm (Fin 3) ℤ 2 = e1 ^ 2 - e2 := by
    have hc := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin 3) ℤ 2
    rw [ite_eq_right two_ne_zero, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hh0, hh1, he1_eq, he2_eq, MvPolynomial.esymm_zero] at hc
    linear_combination hc
  have hh3 : MvPolynomial.hsymm (Fin 3) ℤ 3 = e1 ^ 3 - 2 * e1 * e2 + e3 := by
    rw [hsymm_fin_three_rec 0, he1_eq, he2_eq, he3_eq, hh2, hh1, hh0]
    ring
  have hh4 : MvPolynomial.hsymm (Fin 3) ℤ 4 = e1 ^ 4 - 3 * e1 ^ 2 * e2 + 2 * e1 * e3 + e2 ^ 2 := by
    rw [hsymm_fin_three_rec 1, he1_eq, he2_eq, he3_eq, hh3, hh2, hh1]
    ring
  have hh5 : MvPolynomial.hsymm (Fin 3) ℤ 5 =
      e1 ^ 5 - 4 * e1 ^ 3 * e2 + 3 * e1 ^ 2 * e3 + 3 * e1 * e2 ^ 2 - 2 * e2 * e3 := by
    rw [hsymm_fin_three_rec 2, he1_eq, he2_eq, he3_eq, hh4, hh3, hh2]
    ring
  have hh6 : MvPolynomial.hsymm (Fin 3) ℤ 6 =
      e1 ^ 6 - 5 * e1 ^ 4 * e2 + 4 * e1 ^ 3 * e3 + 6 * e1 ^ 2 * e2 ^ 2 -
        6 * e1 * e2 * e3 + e3 ^ 2 - e2 ^ 3 := by
    rw [hsymm_fin_three_rec 3, he1_eq, he2_eq, he3_eq, hh5, hh4, hh3]
    ring
  have hs53 : diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 3] (by decide)) =
      2 * (e1 * e1) * (e3 * e3) - 2 * (e1 * e1 * e1) * (e2 * e3) +
        (e1 * e1) * (e2 * e2 * e2) + (e1 * e2) * (e2 * e3) -
        (e2 * e2) * (e2 * e2) - e2 * (e3 * e3) := by
    rw [diagramSchurPoly_ofRowLens_pair 5 3 (by decide) (by decide) (by decide),
      hh5, hh3, hh6, hh2]
    ring
  have hs51 : diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 1] (by decide)) =
      e1 ^ 4 * e2 - e1 ^ 3 * e3 - 3 * e1 ^ 2 * e2 ^ 2 + 4 * e1 * e2 * e3 - e3 ^ 2 + e2 ^ 3 := by
    rw [diagramSchurPoly_ofRowLens_pair 5 1 (by decide) (by decide) (by decide),
      hh5, hh1, hh6, hh0]
    ring
  have hs42 : diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [4, 2] (by decide)) =
      e1 ^ 2 * e2 ^ 2 - e1 ^ 3 * e3 - e2 ^ 3 := by
    rw [diagramSchurPoly_ofRowLens_pair 4 2 (by decide) (by decide) (by decide),
      hh4, hh2, hh5, hh1]
    ring
  have hs33 : diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [3, 3] (by decide)) =
      -2 * e1 * e2 * e3 + e2 ^ 3 + e3 ^ 2 := by
    rw [diagramSchurPoly_ofRowLens_pair 3 3 (by decide) (by decide) (by decide),
      hh3, hh4, hh2]
    ring
  have hs222 : diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [2, 2, 2] (by decide)) = e3 ^ 2 := by
    have hcol : (YoungDiagram.ofRowLens [2, 2, 2] (by decide)).colLen 0 ≤ 3 := by
      rw [← YoungDiagram.length_rowLens,
        YoungDiagram.rowLens_length_ofRowLens (by decide)]
      rfl
    have hrows : ∀ j < 3,
        (YoungDiagram.ofRowLens [2, 2, 2] (by decide)).rowLen j =
          (⊥ : YoungDiagram).rowLen j + 2 := by
      intro j hj
      have hj' : j < ([2, 2, 2] : List ℕ).length := hj
      rw [YoungDiagram.rowLen_ofRowLens ⟨j, hj'⟩, YoungDiagram.rowLen_bot, zero_add]
      rcases j with _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · omega
    rw [diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℤ (by simp) hcol hrows,
      diagramSchurPoly_bot, mul_one, Fin.prod_univ_three]
  have hp_e1 : ∀ i : Fin 3, MvPolynomial.pderiv i e1 = 1 := by
    intro i; fin_cases i <;> simp [e1]
  have hp0_2 : MvPolynomial.pderiv (0 : Fin 3) e2 = X 1 + X 2 := by simp [e2]
  have hp1_2 : MvPolynomial.pderiv (1 : Fin 3) e2 = X 0 + X 2 := by simp [e2]
  have hp2_2 : MvPolynomial.pderiv (2 : Fin 3) e2 = X 0 + X 1 := by simp [e2]
  have hp0_3 : MvPolynomial.pderiv (0 : Fin 3) e3 = X 1 * X 2 := by simp only [e3, pderiv_mul]; simp
  have hp1_3 : MvPolynomial.pderiv (1 : Fin 3) e3 = X 0 * X 2 := by
    simp only [e3, pderiv_mul]; simp
  have hp2_3 : MvPolynomial.pderiv (2 : Fin 3) e3 = X 0 * X 1 := by simp [e3]
  have hL1 : MvPolynomial.laplacian e1 = 0 := by
    simp [MvPolynomial.laplacian_apply, hp_e1]
  have hL2 : MvPolynomial.laplacian e2 = 0 := by
    simp [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hp0_2, hp1_2, hp2_2]
  have hL3 : MvPolynomial.laplacian e3 = 0 := by
    simp [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hp0_3, hp1_3, hp2_3]
  have hL_two : MvPolynomial.laplacian (2 : MvPolynomial (Fin 3) ℤ) = 0 := by
    rw [← map_ofNat MvPolynomial.C, MvPolynomial.laplacian_C]
  have hg11 : gradDot e1 e1 = 3 := by
    simp [gradDot, hp_e1]
  have hg12 : gradDot e1 e2 = 2 * e1 := by
    simp only [gradDot, Fin.sum_univ_three, hp_e1, hp0_2, hp1_2, hp2_2, e1]; ring
  have hg13 : gradDot e1 e3 = e2 := by
    simp only [gradDot, Fin.sum_univ_three, hp_e1, hp0_3, hp1_3, hp2_3, e2]; ring
  have hg22 : gradDot e2 e2 = 2 * e1 ^ 2 - 2 * e2 := by
    simp only [gradDot, Fin.sum_univ_three, hp0_2, hp1_2, hp2_2, e1, e2]; ring
  have hg23 : gradDot e2 e3 = e1 * e2 - 3 * e3 := by
    simp only [gradDot, Fin.sum_univ_three, hp0_2, hp1_2, hp2_2, hp0_3, hp1_3, hp2_3,
      e1, e2, e3]; ring
  have hg33 : gradDot e3 e3 = e2 ^ 2 - 2 * e1 * e3 := by
    simp only [gradDot, Fin.sum_univ_three, hp0_3, hp1_3, hp2_3, e1, e2, e3]; ring
  rw [hs53, hs51, hs42, hs33, hs222]
  simp only [map_add, map_sub, laplacian_mul_eq_gradDot, gradDot_mul_left, gradDot_mul_right,
    gradDot_two_left, hL1, hL2, hL3, hL_two, hg11, hg12, hg13, hg22, hg23, hg33,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Exact Schur expansion of $\nabla'(s_{(5,3,0)})$ in $N = 3$ variables**: over every
commutative ring `R`,
$$\nabla'\bigl(s_{(5,3,0)}\bigr) =
  8 s_{(5,1,0)} + 8 s_{(4,2,0)} + 30 s_{(3,3,0)} + 2 s_{(2,2,2)}.$$ -/
theorem laplacian_diagramSchurPoly_five_three (R : Type*) [CommRing R] :
    MvPolynomial.laplacian
        (diagramSchurPoly 3 R (YoungDiagram.ofRowLens [5, 3] (by decide))) =
      8 • diagramSchurPoly 3 R (YoungDiagram.ofRowLens [5, 1] (by decide)) +
        8 • diagramSchurPoly 3 R (YoungDiagram.ofRowLens [4, 2] (by decide)) +
        30 • diagramSchurPoly 3 R (YoungDiagram.ofRowLens [3, 3] (by decide)) +
        2 • diagramSchurPoly 3 R (YoungDiagram.ofRowLens [2, 2, 2] (by decide)) := by
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R))
    laplacian_diagramSchurPoly_five_three_int
  simpa only [← laplacian_map, map_diagramSchurPoly, map_add, map_nsmul] using hmap

/-- In `TauCeti.schurPolyBasis (Fin 3) ℤ 6`, the Schur expansion of $\nabla'(s_{(5,3,0)})$ has
exact coordinate `2` at the partition `(2, 2, 2) : Nat.Partition 6`. -/
theorem schurPolyBasis_repr_laplacian_five_three_at_two_two_two :
    (schurPolyBasis (Fin 3) ℤ 6).repr
        ⟨MvPolynomial.laplacian
            (diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 3] (by decide))),
          laplacian_mem_symmetricHomogeneousSubmodule <|
            mem_symmetricHomogeneousSubmodule.mpr
              ⟨isSymmetric_diagramSchurPoly 3 ℤ _,
                (show (YoungDiagram.ofRowLens [5, 3] (by decide)).card = 6 + 2 by decide) ▸
                  isHomogeneous_diagramSchurPoly⟩⟩
        ⟨Nat.Partition.ofSums 6 [2, 2, 2] (by decide), by decide⟩ = 2 := by
  let b := schurPolyBasis (Fin 3) ℤ 6
  let ν51 : {ν : (6 : ℕ).Partition // ν.parts.card ≤ Fintype.card (Fin 3)} :=
    ⟨Nat.Partition.ofSums 6 [5, 1] (by decide), by decide⟩
  let ν42 : {ν : (6 : ℕ).Partition // ν.parts.card ≤ Fintype.card (Fin 3)} :=
    ⟨Nat.Partition.ofSums 6 [4, 2] (by decide), by decide⟩
  let ν33 : {ν : (6 : ℕ).Partition // ν.parts.card ≤ Fintype.card (Fin 3)} :=
    ⟨Nat.Partition.ofSums 6 [3, 3] (by decide), by decide⟩
  let ν222 : {ν : (6 : ℕ).Partition // ν.parts.card ≤ Fintype.card (Fin 3)} :=
    ⟨Nat.Partition.ofSums 6 [2, 2, 2] (by decide), by decide⟩
  have hschur : ∀ (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
      (hsum : (w : Multiset ℕ).sum = 6) (hcard : (YoungDiagram.ofRowLens w hw).card = 6),
      schurPoly (Fin 3) ℤ (Nat.Partition.ofSums 6 w hsum) =
        diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens w hw) := by
    intro w hw hpos hsum hcard
    have hp : Nat.Partition.ofSums 6 w hsum = (YoungDiagram.ofRowLens w hw).toPartition hcard := by
      apply Nat.Partition.ext
      rw [Nat.Partition.ofSums_parts, YoungDiagram.toPartition_parts,
        YoungDiagram.rowLens_ofRowLens_eq_self hpos, Multiset.filter_eq_self]
      intro x hx
      exact (hpos x (Multiset.mem_coe.mp hx)).ne'
    rw [hp, schurPoly_eq_rename, YoungDiagram.ofPartition_toPartition, rename_diagramSchurPoly]
  have hmem :
      MvPolynomial.laplacian
          (diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 3] (by decide))) ∈
        symmetricHomogeneousSubmodule (Fin 3) ℤ 6 :=
    laplacian_mem_symmetricHomogeneousSubmodule <|
      mem_symmetricHomogeneousSubmodule.mpr
        ⟨isSymmetric_diagramSchurPoly 3 ℤ _,
          (show (YoungDiagram.ofRowLens [5, 3] (by decide)).card = 6 + 2 by decide) ▸
            isHomogeneous_diagramSchurPoly⟩
  have helem :
      (⟨MvPolynomial.laplacian
          (diagramSchurPoly 3 ℤ (YoungDiagram.ofRowLens [5, 3] (by decide))), hmem⟩ :
        symmetricHomogeneousSubmodule (Fin 3) ℤ 6) =
      8 • b ν51 + 8 • b ν42 + 30 • b ν33 + 2 • b ν222 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, b, coe_schurPolyBasis,
      ν51, ν42, ν33, ν222]
    rw [laplacian_diagramSchurPoly_five_three ℤ,
      hschur [5, 1] (by decide) (by decide) (by decide) (by decide),
      hschur [4, 2] (by decide) (by decide) (by decide) (by decide),
      hschur [3, 3] (by decide) (by decide) (by decide) (by decide),
      hschur [2, 2, 2] (by decide) (by decide) (by decide) (by decide)]
  change b.repr ⟨_, hmem⟩ ν222 = 2
  rw [helem, map_add, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
    b.repr_self, b.repr_self, b.repr_self, b.repr_self]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  rw [Finsupp.single_eq_of_ne (show ν222 ≠ ν51 by decide),
    Finsupp.single_eq_of_ne (show ν222 ≠ ν42 by decide),
    Finsupp.single_eq_of_ne (show ν222 ≠ ν33 by decide),
    Finsupp.single_eq_same]
  norm_num

/-- **Non-locality witness**: the Young diagram `(2, 2, 2)` appearing with coefficient `2` in
$\nabla'(s_{(5,3,0)})$ is not contained in `(5, 3)`, showing that `MvPolynomial.laplacian` can add
boxes outside the original diagram. -/
theorem not_ofRowLens_two_two_two_le_five_three :
    ¬ YoungDiagram.ofRowLens [2, 2, 2] (by decide) ≤
        YoungDiagram.ofRowLens [5, 3] (by decide) := by
  intro hle
  have hmem : ((2, 0) : ℕ × ℕ) ∈ YoungDiagram.ofRowLens [2, 2, 2] (by decide) := by
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  have hmem' : ((2, 0) : ℕ × ℕ) ∈ YoungDiagram.ofRowLens [5, 3] (by decide) := hle hmem
  rw [YoungDiagram.mem_ofRowLens] at hmem'
  obtain ⟨h, _⟩ := hmem'
  simp at h

end NonLocalityWitness

end Papers.arxiv_2402_14217
