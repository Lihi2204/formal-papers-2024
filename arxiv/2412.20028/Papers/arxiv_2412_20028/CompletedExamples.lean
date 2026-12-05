module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.CompletedBialgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Completed Bialgebra Examples and Perm Algebra Affinization

This module completes Section 4 of Bo Hou and Zhanpeng Cui, *Quasi-triangular,
triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation*
(`arXiv:2412.20028`), under standard Lean axioms, formalizing the concrete $2$- and
$3$-dimensional affine completed bialgebra examples and left-perm algebra affinization together
with the $2$-variable Laurent Witt-type perm algebra of Lin, Zhou, and Bai.

## Main declarations

- `lambda21LaurentCompletedBialgebra`, `lambda21Laurent_mul_e₀`, `lambda21Laurent_comul_e₀`,
  `ex3DCompBil`, `Ex3DComp`, `ex3DCompComul`, `isAntiLeibnizBialgebra_ex3DCompComul`,
  `ex3DLaurentCompletedBialgebra`, `ex3DLaurent_mul_e₂`, `ex3DLaurent_mul_e₃`,
  `ex3DLaurent_comul_e₂`.
- `IsLeftPerm`, `isLeftPerm_iff`, `IsLeftPerm.mul_mul_comm_left`,
  `instIsAntiLeibnizAffineAlgOfLeftPerm`, `affineZGradedAntiLeibnizAlgebraOfLeftPerm`, `Laurent2`,
  `permWittBil`, `PermWitt`, `permWittMonomial`, `permWittMonomial_mul`, `instIsLeftPermPermWitt`,
  `not_comm_permWitt`, `permWittPiece`, `mem_permWittPiece_monomial`, `permWittPiece_mul_mem`,
  `permWittDecomp`, `isInternal_permWittPiece`, `isAntiLeibniz_affineAlg_permWitt`,
  `not_finiteDimensional_permWittPiece`, `not_exists_nondegenerate_assocInvariantForm_permWitt`.

## Source correspondence

- `\label{ex:comp-bia}` (`antLeib.tex`, lines 2827–2846): `lambda21LaurentCompletedBialgebra`,
  `lambda21Laurent_mul_e₀`, `lambda21Laurent_comul_e₀`, `Ex3DComp`, `ex3DCompComul`,
  `ex3DLaurentCompletedBialgebra`, `ex3DLaurent_mul_e₂`, `ex3DLaurent_mul_e₃`,
  `ex3DLaurent_comul_e₂`.
- `\label{rmk:aff}` (`antLeib.tex`, lines 2848–2869): `IsLeftPerm`,
  `instIsAntiLeibnizAffineAlgOfLeftPerm`, `PermWitt`, `permWittMonomial_mul`, `permWittPiece`,
  `permWittDecomp`, `permWittPiece_mul_mem`, `isAntiLeibniz_affineAlg_permWitt`.

## Formalization Notes

- In `\label{rmk:aff}` (`antLeib.tex`, lines 2867–2868), replacing $k[\mathbb{t}, \mathbb{t}^{-1}]$
  by the $2$-variable Laurent Witt-type perm algebra $P$ preserves the $\mathbb{Z}$-graded
  anti-Leibniz algebra affinization (`instIsAntiLeibnizAffineAlgOfLeftPerm`,
  `isAntiLeibniz_affineAlg_permWitt`), whereas the quadratic dual completed cocommutative coalgebra
  and completed bialgebra constructions of Section 4 do not carry over directly to $P$: every
  homogeneous piece $P_i$ over $k[x_1^{\pm 1}, x_2^{\pm 1}]$ is infinite-dimensional
  (`not_finiteDimensional_permWittPiece`), $P$ is noncommutative (`not_comm_permWitt`), and $P$
  admits no nondegenerate associative-invariant bilinear form
  (`not_exists_nondegenerate_assocInvariantForm_permWitt`).
-/

public section

open scoped TensorProduct DirectSum

namespace Papers.arxiv_2412_20028

/-! ### Concrete $2$- and $3$-dimensional affine completed bialgebras -/

section Examples

/-- Infinite-dimensional affine completed anti-Leibniz bialgebra on
$\Lambda^2_1 \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$ induced by $(\Lambda^2_1, \Delta_1)$. -/
@[expose] noncomputable def lambda21LaurentCompletedBialgebra (k : Type*) [Field k] :
    CompletedAntiLeibnizBialgebra k (AffineAlg k (Lambda21 k) (LaurentPolynomial k)) :=
  laurentAffineCompletedAntiLeibnizBialgebra (isAntiLeibnizBialgebra_lambda21Comul (1 : k))

/-- Homogeneous generator product $(e_0 \otimes \mathbb{t}^i) \diamond (e_0 \otimes \mathbb{t}^j) =
e_1 \otimes \mathbb{t}^{i + j}$ in $\Lambda^2_1 \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$. -/
theorem lambda21Laurent_mul_e₀ {k : Type*} [Field k] (i j : ℤ) :
    affineTmul k (Lambda21.e₀ k) (LaurentPolynomial.T i : LaurentPolynomial k) *
        affineTmul k (Lambda21.e₀ k) (LaurentPolynomial.T j : LaurentPolynomial k) =
      affineTmul k (Lambda21.e₁ k) (LaurentPolynomial.T (i + j) : LaurentPolynomial k) := by
  have he : Lambda21.e₀ k * Lambda21.e₀ k = Lambda21.e₁ k :=
    (BilAlg.toVal (lambda21Bil k)).injective (Prod.ext rfl (mul_one 1))
  rw [affineTmul_mul, he, ← LaurentPolynomial.T_add]

/-- Explicit bidegree-$(i, j)$ slice of the completed coproduct on $e_0 \otimes \mathbb{t}^m$ in
`lambda21LaurentCompletedBialgebra`. -/
theorem lambda21Laurent_comul_e₀ {k : Type*} [Field k] (m i j : ℤ) :
    (lambda21LaurentCompletedBialgebra k).comul
        (affineTmul k (Lambda21.e₀ k) (LaurentPolynomial.T m)) i j =
      if i + j = m then
        affineGradingPieceEquiv (Lambda21 k) (laurentGrading k) i
            (Lambda21.e₁ k ⊗ₜ[k] laurentGen k i) ⊗ₜ[k]
          affineGradingPieceEquiv (Lambda21 k) (laurentGrading k) j
            (Lambda21.e₁ k ⊗ₜ[k] laurentGen k j)
      else 0 := by
  have hcom : lambda21Comul (1 : k) (Lambda21.e₀ k) = Lambda21.e₁ k ⊗ₜ[k] Lambda21.e₁ k := by
    rw [lambda21Comul_apply]
    have he0 : (BilAlg.toVal (lambda21Bil k) (Lambda21.e₀ k)).1 = 1 := rfl
    change ((1 : k) * (BilAlg.toVal (lambda21Bil k) (Lambda21.e₀ k)).1) • _ = _
    rw [he0, mul_one, one_smul]
  change affineCompletedComul (lambda21Comul (1 : k)) (laurentComul k)
    (affineTmul k (Lambda21.e₀ k) (LaurentPolynomial.T m)) i j = _
  rw [affineCompletedComul_affineTmul, completedBullet2_apply, hcom, laurentComul_T]
  split_ifs with h
  · rw [tensorBullet2Piece_tmul]
  · rw [map_zero]

/-- Bilinear multiplication $(x_1, x_2, x_3), (y_1, y_2, y_3) \mapsto (x_2 y_2 + x_3 y_3, 0, 0)$
defining the $3$-dimensional anti-Leibniz algebra with $e_2 e_2 = e_1 = e_3 e_3$. -/
def ex3DCompBil (R : Type*) [CommRing R] :
    (R × R × R) →ₗ[R] (R × R × R) →ₗ[R] (R × R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.2.1 * y.2.1 + x.2.2 * y.2.2, 0, 0))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))

@[simp] private theorem ex3DCompBil_apply {R : Type*} [CommRing R] (x y : R × R × R) :
    ex3DCompBil R x y = (x.2.1 * y.2.1 + x.2.2 * y.2.2, 0, 0) := rfl

/-- `ex3DCompBil` satisfies `IsAntiLeibnizMul` since every triple product vanishes. -/
instance instIsAntiLeibnizMulEx3DComp (R : Type*) [CommRing R] :
    IsAntiLeibnizMul (ex3DCompBil R) where
  anti_leibniz _ _ _ := Prod.ext (by simp) (by simp)

/-- The $3$-dimensional anti-Leibniz algebra $k\{e_1, e_2, e_3\}$ with nonzero basis products
$e_2 e_2 = e_1 = e_3 e_3$. -/
abbrev Ex3DComp (R : Type*) [CommRing R] : Type _ := BilAlg (ex3DCompBil R)

namespace Ex3DComp
/-- Basis vector $e_1 = (1, 0, 0)$ of `Ex3DComp R`. -/
def e₁ (R : Type*) [CommRing R] : Ex3DComp R := BilAlg.ofVal (ex3DCompBil R) (1, 0, 0)
/-- Basis vector $e_2 = (0, 1, 0)$ of `Ex3DComp R`. -/
def e₂ (R : Type*) [CommRing R] : Ex3DComp R := BilAlg.ofVal (ex3DCompBil R) (0, 1, 0)
/-- Basis vector $e_3 = (0, 0, 1)$ of `Ex3DComp R`. -/
def e₃ (R : Type*) [CommRing R] : Ex3DComp R := BilAlg.ofVal (ex3DCompBil R) (0, 0, 1)

/-- Defining relation $e_2 e_2 = e_1$ in `Ex3DComp R`. -/
@[simp, grind =] theorem e₂_mul_e₂ (R : Type*) [CommRing R] : e₂ R * e₂ R = e₁ R :=
  (BilAlg.toVal (ex3DCompBil R)).injective (Prod.ext (by simp [e₁, e₂, BilAlg.toVal_mul]) rfl)
/-- Defining relation $e_3 e_3 = e_1$ in `Ex3DComp R`. -/
@[simp, grind =] theorem e₃_mul_e₃ (R : Type*) [CommRing R] : e₃ R * e₃ R = e₁ R :=
  (BilAlg.toVal (ex3DCompBil R)).injective (Prod.ext (by simp [e₁, e₃, BilAlg.toVal_mul]) rfl)
/-- Left annihilation $e_1 x = 0$ in `Ex3DComp R`. -/
@[simp] theorem e₁_mul {R : Type*} [CommRing R] (x : Ex3DComp R) : e₁ R * x = 0 :=
  (BilAlg.toVal (ex3DCompBil R)).injective (Prod.ext (by simp [e₁, BilAlg.toVal_mul]) rfl)
/-- Right annihilation $x e_1 = 0$ in `Ex3DComp R`. -/
@[simp] theorem mul_e₁ {R : Type*} [CommRing R] (x : Ex3DComp R) : x * e₁ R = 0 :=
  (BilAlg.toVal (ex3DCompBil R)).injective (Prod.ext (by simp [e₁, BilAlg.toVal_mul]) rfl)
end Ex3DComp

/-- Comultiplication $\Delta : \mathrm{Ex3DComp}\,R \to_R \mathrm{Ex3DComp}\,R \otimes_R
\mathrm{Ex3DComp}\,R$ defined by $\Delta(e_2) = e_1 \otimes e_1$ and
$\Delta(e_1) = \Delta(e_3) = 0$. -/
def ex3DCompComul (R : Type*) [CommRing R] : Ex3DComp R →ₗ[R] Ex3DComp R ⊗[R] Ex3DComp R :=
  (LinearMap.toSpanSingleton R _ (Ex3DComp.e₁ R ⊗ₜ[R] Ex3DComp.e₁ R)).comp
    ((LinearMap.fst R R R).comp
      ((LinearMap.snd R R (R × R)).comp (BilAlg.toVal (ex3DCompBil R)).toLinearMap))

private theorem ex3DCompComul_apply {R : Type*} [CommRing R] (x : Ex3DComp R) :
    ex3DCompComul R x =
      (BilAlg.toVal (ex3DCompBil R) x).2.1 • (Ex3DComp.e₁ R ⊗ₜ[R] Ex3DComp.e₁ R) := rfl

/-- Evaluation of `ex3DCompComul` on $e_1$. -/
@[simp] theorem ex3DCompComul_e₁ (R : Type*) [CommRing R] :
    ex3DCompComul R (Ex3DComp.e₁ R) = 0 := by simp [ex3DCompComul_apply, Ex3DComp.e₁]
/-- Evaluation of `ex3DCompComul` on $e_2$. -/
@[simp] theorem ex3DCompComul_e₂ (R : Type*) [CommRing R] :
    ex3DCompComul R (Ex3DComp.e₂ R) = Ex3DComp.e₁ R ⊗ₜ[R] Ex3DComp.e₁ R := by
  simp [ex3DCompComul_apply, Ex3DComp.e₂]
/-- Evaluation of `ex3DCompComul` on $e_3$. -/
@[simp] theorem ex3DCompComul_e₃ (R : Type*) [CommRing R] :
    ex3DCompComul R (Ex3DComp.e₃ R) = 0 := by simp [ex3DCompComul_apply, Ex3DComp.e₃]

/-- $(\mathrm{Ex3DComp}\,R, \cdot, \Delta)$ is an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_ex3DCompComul (R : Type*) [CommRing R] :
    IsAntiLeibnizBialgebra (ex3DCompComul R) := by
  let E := Ex3DComp R
  refine ⟨fun a ↦ ?_, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩
  · rw [ex3DCompComul_apply a]; simp [map_smul, ex3DCompComul_e₁]
  · have hmul : ex3DCompComul R (a₁ * a₂) = 0 := by
      rw [ex3DCompComul_apply, BilAlg.toVal_mul]; simp
    have hcomm : ex3DCompComul R a₁ - TensorProduct.comm R E E (ex3DCompComul R a₁) = 0 := by
      rw [ex3DCompComul_apply]; simp
    change ex3DCompComul R (a₁ * a₂) +
      ((rightMul R E a₂).lTensor E - (rightMul R E a₂).rTensor E + (leftMul R E a₂).rTensor E)
        (ex3DCompComul R a₁ - TensorProduct.comm R E E (ex3DCompComul R a₁)) +
      ((leftMul R E a₁).lTensor E + (leftMul R E a₁).rTensor E) (ex3DCompComul R a₂) = 0
    rw [hmul, hcomm, map_zero, ex3DCompComul_apply a₂]; simp [E, map_smul]
  · change (rightMul R E a₁).rTensor E (ex3DCompComul R a₂) -
      TensorProduct.comm R E E ((rightMul R E a₂).rTensor E (ex3DCompComul R a₁)) = 0
    rw [ex3DCompComul_apply a₁, ex3DCompComul_apply a₂]; simp [E, map_smul]

/-- Infinite-dimensional affine completed anti-Leibniz bialgebra on
$\mathrm{Ex3DComp}\,k \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$. -/
@[expose] noncomputable def ex3DLaurentCompletedBialgebra (k : Type*) [Field k] :
    CompletedAntiLeibnizBialgebra k (AffineAlg k (Ex3DComp k) (LaurentPolynomial k)) :=
  laurentAffineCompletedAntiLeibnizBialgebra (isAntiLeibnizBialgebra_ex3DCompComul k)

/-- Homogeneous product $(e_2 \otimes \mathbb{t}^i) \diamond (e_2 \otimes \mathbb{t}^j) =
e_1 \otimes \mathbb{t}^{i + j}$ in
$\mathrm{Ex3DComp}\,k \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$. -/
theorem ex3DLaurent_mul_e₂ {k : Type*} [Field k] (i j : ℤ) :
    affineTmul k (Ex3DComp.e₂ k) (LaurentPolynomial.T i : LaurentPolynomial k) *
        affineTmul k (Ex3DComp.e₂ k) (LaurentPolynomial.T j : LaurentPolynomial k) =
      affineTmul k (Ex3DComp.e₁ k) (LaurentPolynomial.T (i + j) : LaurentPolynomial k) := by
  rw [affineTmul_mul, Ex3DComp.e₂_mul_e₂, ← LaurentPolynomial.T_add]

/-- Homogeneous product $(e_3 \otimes \mathbb{t}^i) \diamond (e_3 \otimes \mathbb{t}^j) =
e_1 \otimes \mathbb{t}^{i + j}$ in
$\mathrm{Ex3DComp}\,k \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}]$. -/
theorem ex3DLaurent_mul_e₃ {k : Type*} [Field k] (i j : ℤ) :
    affineTmul k (Ex3DComp.e₃ k) (LaurentPolynomial.T i : LaurentPolynomial k) *
        affineTmul k (Ex3DComp.e₃ k) (LaurentPolynomial.T j : LaurentPolynomial k) =
      affineTmul k (Ex3DComp.e₁ k) (LaurentPolynomial.T (i + j) : LaurentPolynomial k) := by
  rw [affineTmul_mul, Ex3DComp.e₃_mul_e₃, ← LaurentPolynomial.T_add]

/-- Explicit bidegree-$(i, j)$ slice of the completed coproduct on $e_2 \otimes \mathbb{t}^m$ in
`ex3DLaurentCompletedBialgebra`. -/
theorem ex3DLaurent_comul_e₂ {k : Type*} [Field k] (m i j : ℤ) :
    (ex3DLaurentCompletedBialgebra k).comul
        (affineTmul k (Ex3DComp.e₂ k) (LaurentPolynomial.T m)) i j =
      if i + j = m then
        affineGradingPieceEquiv (Ex3DComp k) (laurentGrading k) i
            (Ex3DComp.e₁ k ⊗ₜ[k] laurentGen k i) ⊗ₜ[k]
          affineGradingPieceEquiv (Ex3DComp k) (laurentGrading k) j
            (Ex3DComp.e₁ k ⊗ₜ[k] laurentGen k j)
      else 0 := by
  change affineCompletedComul (ex3DCompComul k) (laurentComul k)
    (affineTmul k (Ex3DComp.e₂ k) (LaurentPolynomial.T m)) i j = _
  rw [affineCompletedComul_affineTmul, completedBullet2_apply, ex3DCompComul_e₂, laurentComul_T]
  split_ifs with h
  · rw [tensorBullet2Piece_tmul]
  · rw [map_zero]

end Examples

/-! ### Left-perm algebra affinization and the Witt-type perm algebra -/

section PermAffinization

/-- Class characterizing a left-perm ring: an associative non-unital ring satisfying left
permutativity $x (y z) = y (x z)$ for all $x, y, z$. -/
class IsLeftPerm (P : Type*) [NonUnitalNonAssocRing P] : Prop where
  /-- Associativity $(x y) z = x (y z)$. -/
  mul_assoc : ∀ x y z : P, (x * y) * z = x * (y * z)
  /-- Left permutativity $x (y z) = y (x z)$. -/
  left_perm : ∀ x y z : P, x * (y * z) = y * (x * z)

/-- Equational characterization of `IsLeftPerm`. -/
@[simp, grind =] theorem isLeftPerm_iff (P : Type*) [NonUnitalNonAssocRing P] :
    IsLeftPerm P ↔ (∀ x y z : P, (x * y) * z = x * (y * z)) ∧
      (∀ x y z : P, x * (y * z) = y * (x * z)) :=
  ⟨fun h ↦ ⟨h.mul_assoc, h.left_perm⟩, fun ⟨ha, hp⟩ ↦ ⟨ha, hp⟩⟩

/-- In any left-perm ring, left factors commute inside a right multiplication:
$(x y) z = (y x) z$. -/
theorem IsLeftPerm.mul_mul_comm_left {P : Type*} [NonUnitalNonAssocRing P] [IsLeftPerm P]
    (x y z : P) : (x * y) * z = (y * x) * z := by
  rw [IsLeftPerm.mul_assoc, IsLeftPerm.left_perm, ← IsLeftPerm.mul_assoc]

/-- If $A$ is an anti-Leibniz algebra and $P$ is a left-perm algebra over $R$, then the tensor
algebra `AffineAlg R A P` satisfies `IsAntiLeibniz`. -/
instance instIsAntiLeibnizAffineAlgOfLeftPerm {R A P : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAntiLeibniz A] [NonUnitalNonAssocRing P] [Module R P] [IsScalarTower R P P]
    [SMulCommClass R P P] [IsLeftPerm P] : IsAntiLeibniz (AffineAlg R A P) where
  anti_leibniz x y z := by
    let tri (u v w : AffineAlg R A P) := u * (v * w) + (u * v) * w + v * (u * w)
    change tri x y z = 0
    induction x using affineAlg_inductionOn with
    | hadd u v hu hv =>
      have h : tri (u + v) y z = tri u y z + tri v y z := by
        dsimp only [tri]; simp only [add_mul, mul_add]; abel
      rw [h, hu, hv, add_zero]
    | htmul a₁ p₁ =>
      induction y using affineAlg_inductionOn with
      | hadd u v hu hv =>
        have h : tri (affineTmul R a₁ p₁) (u + v) z =
            tri (affineTmul R a₁ p₁) u z + tri (affineTmul R a₁ p₁) v z := by
          dsimp only [tri]; simp only [add_mul, mul_add]; abel
        rw [h, hu, hv, add_zero]
      | htmul a₂ p₂ =>
        induction z using affineAlg_inductionOn with
        | hadd u v hu hv =>
          have h : tri (affineTmul R a₁ p₁) (affineTmul R a₂ p₂) (u + v) =
              tri (affineTmul R a₁ p₁) (affineTmul R a₂ p₂) u +
                tri (affineTmul R a₁ p₁) (affineTmul R a₂ p₂) v := by
            dsimp only [tri]; simp only [mul_add]; abel
          rw [h, hu, hv, add_zero]
        | htmul a₃ p₃ =>
          dsimp only [tri]; simp only [affineTmul_mul]
          rw [IsLeftPerm.mul_assoc p₁ p₂ p₃, ← IsLeftPerm.left_perm p₁ p₂ p₃,
            ← affineTmul_add_left, ← affineTmul_add_left,
            IsAntiLeibniz.anti_leibniz a₁ a₂ a₃, affineTmul_zero_left]

/-- Affinization of a finite-dimensional anti-Leibniz algebra $A$ by any $\mathbb{Z}$-graded
left-perm algebra $(P, GP)$ with finite-dimensional pieces produces a
`ZGradedAntiLeibnizAlgebra`. -/
noncomputable def affineZGradedAntiLeibnizAlgebraOfLeftPerm {k A P : Type*} [Field k]
    [AntiLeibnizRing A] [AntiLeibnizAlgebra k A] [FiniteDimensional k A]
    [NonUnitalNonAssocRing P] [Module k P] [IsScalarTower k P P] [SMulCommClass k P P]
    [IsLeftPerm P] (GP : ZGradedSpace k P) (hGP : IsGradedMul GP) :
    ZGradedAntiLeibnizAlgebra k (AffineAlg k A P) where
  toZGradedSpace := affineGrading A GP
  isAntiLeibniz := inferInstance
  mul_mem := isGradedMul_affineGrading A GP hGP

/-- Two-variable Laurent polynomial algebra $R[x_1^{\pm 1}, x_2^{\pm 1}]$ modeled as
`AddMonoidAlgebra R (ℤ × ℤ)`. -/
abbrev Laurent2 (R : Type*) [CommRing R] : Type _ := AddMonoidAlgebra R (ℤ × ℤ)

private noncomputable abbrev l2c (R : Type*) [CommRing R] : Laurent2 R ≃ₗ[R] ((ℤ × ℤ) →₀ R) :=
  AddMonoidAlgebra.coeffLinearEquiv R

private theorem l2c_single {R : Type*} [CommRing R] (m : ℤ × ℤ) (c : R) :
    l2c R (AddMonoidAlgebra.single m c) = Finsupp.single m c := rfl

private theorem laurent2_sum_single {R : Type*} [CommRing R] (f : Laurent2 R) :
    (l2c R f).sum (fun m c ↦ AddMonoidAlgebra.single m c) = f :=
  (l2c R).injective <| by rw [Finsupp.sum, map_sum]; exact Finsupp.sum_single (l2c R f)

private noncomputable def permWittWeight (R : Type*) [CommRing R] :
    (Laurent2 R × Laurent2 R) →ₗ[R] Laurent2 R where
  toFun f := AddMonoidAlgebra.single (1, 0) (1 : R) * f.1 +
    AddMonoidAlgebra.single (0, 1) (1 : R) * f.2
  map_add' _ _ := by dsimp; ring
  map_smul' _ _ := by dsimp; rw [mul_smul_comm, mul_smul_comm, smul_add]

/-- Bilinear multiplication on $R[x_1^{\pm 1}, x_2^{\pm 1}] \partial_1 \oplus
R[x_1^{\pm 1}, x_2^{\pm 1}] \partial_2$ defined on basis elements by
$(x_1^{i_1} x_2^{i_2} \partial_s) \cdot (x_1^{j_1} x_2^{j_2} \partial_t) =
\delta_{s, 1} x_1^{i_1 + j_1 + 1} x_2^{i_2 + j_2} \partial_t +
\delta_{s, 2} x_1^{i_1 + j_1} x_2^{i_2 + j_2 + 1} \partial_t$. -/
noncomputable def permWittBil (R : Type*) [CommRing R] :
    (Laurent2 R × Laurent2 R) →ₗ[R] (Laurent2 R × Laurent2 R) →ₗ[R] (Laurent2 R × Laurent2 R) :=
  LinearMap.mk₂ R (fun f g ↦ (permWittWeight R f * g.1, permWittWeight R f * g.2))
    (fun _ _ _ ↦ by rw [map_add]; exact Prod.ext (add_mul _ _ _) (add_mul _ _ _))
    (fun _ _ _ ↦ by rw [map_smul]; exact Prod.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (mul_smul_comm _ _ _))

/-- The $2$-variable Laurent Witt-type perm algebra $P = \{ f_1 \partial_1 + f_2 \partial_2 \mid
f_1, f_2 \in R[x_1^{\pm 1}, x_2^{\pm 1}] \}$ of Lin, Zhou, and Bai. -/
abbrev PermWitt (R : Type*) [CommRing R] : Type _ := BilAlg (permWittBil R)

/-- Monomial basis element $x_1^{i_1} x_2^{i_2} \partial_{s + 1}$ ($s \in \mathrm{Fin}\,2$) inside
`PermWitt R`. -/
noncomputable def permWittMonomial (R : Type*) [CommRing R] (i₁ i₂ : ℤ) (s : Fin 2) : PermWitt R :=
  BilAlg.ofVal (permWittBil R) <|
    if s = 0 then (AddMonoidAlgebra.single (i₁, i₂) 1, 0)
    else (0, AddMonoidAlgebra.single (i₁, i₂) 1)

private theorem permWittWeight_single0 {R : Type*} [CommRing R] (i₁ i₂ : ℤ) :
    permWittWeight R (AddMonoidAlgebra.single (i₁, i₂) (1 : R), 0) =
      AddMonoidAlgebra.single (i₁ + 1, i₂) 1 := by
  dsimp [permWittWeight]; rw [mul_zero, add_zero, AddMonoidAlgebra.single_mul_single, one_mul]
  exact congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
    (Prod.ext (by change 1 + i₁ = i₁ + 1; omega) (by change 0 + i₂ = i₂; omega))

private theorem permWittWeight_single1 {R : Type*} [CommRing R] (i₁ i₂ : ℤ) :
    permWittWeight R (0, AddMonoidAlgebra.single (i₁, i₂) (1 : R)) =
      AddMonoidAlgebra.single (i₁, i₂ + 1) 1 := by
  dsimp [permWittWeight]; rw [mul_zero, zero_add, AddMonoidAlgebra.single_mul_single, one_mul]
  exact congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
    (Prod.ext (by change 0 + i₁ = i₁; omega) (by change 1 + i₂ = i₂ + 1; omega))

/-- Explicit Kronecker-delta multiplication formula on monomials in `PermWitt R`:
$(x_1^{i_1} x_2^{i_2} \partial_s) \cdot (x_1^{j_1} x_2^{j_2} \partial_t) =
\delta_{s, 1} x_1^{i_1 + j_1 + 1} x_2^{i_2 + j_2} \partial_t +
\delta_{s, 2} x_1^{i_1 + j_1} x_2^{i_2 + j_2 + 1} \partial_t$. -/
theorem permWittMonomial_mul {R : Type*} [CommRing R] (i₁ i₂ j₁ j₂ : ℤ) (s t : Fin 2) :
    permWittMonomial R i₁ i₂ s * permWittMonomial R j₁ j₂ t =
      if s = 0 then permWittMonomial R (i₁ + j₁ + 1) (i₂ + j₂) t
      else permWittMonomial R (i₁ + j₁) (i₂ + j₂ + 1) t := by
  apply (BilAlg.toVal (permWittBil R)).injective; rw [BilAlg.toVal_mul]
  let m₀ := AddMonoidAlgebra.single (i₁, i₂) (1 : R)
  let n₀ := AddMonoidAlgebra.single (j₁, j₂) (1 : R)
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;>
    simp only [permWittMonomial, hs, ht, ↓reduceIte]
  · change (permWittWeight R (m₀, 0) * n₀, permWittWeight R (m₀, 0) * 0) = _
    rw [permWittWeight_single0, mul_zero, AddMonoidAlgebra.single_mul_single, one_mul]
    exact Prod.ext (congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
      (Prod.ext (by change i₁ + 1 + j₁ = i₁ + j₁ + 1; omega) rfl)) rfl
  · change (permWittWeight R (m₀, 0) * 0, permWittWeight R (m₀, 0) * n₀) = _
    rw [permWittWeight_single0, mul_zero, AddMonoidAlgebra.single_mul_single, one_mul]
    exact Prod.ext rfl (congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
      (Prod.ext (by change i₁ + 1 + j₁ = i₁ + j₁ + 1; omega) rfl))
  · change (permWittWeight R (0, m₀) * n₀, permWittWeight R (0, m₀) * 0) = _
    rw [permWittWeight_single1, mul_zero, AddMonoidAlgebra.single_mul_single, one_mul]
    exact Prod.ext (congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
      (Prod.ext rfl (by change i₂ + 1 + j₂ = i₂ + j₂ + 1; omega))) rfl
  · change (permWittWeight R (0, m₀) * 0, permWittWeight R (0, m₀) * n₀) = _
    rw [permWittWeight_single1, mul_zero, AddMonoidAlgebra.single_mul_single, one_mul]
    exact Prod.ext rfl (congrArg (fun p ↦ AddMonoidAlgebra.single p (1 : R))
      (Prod.ext rfl (by change i₂ + 1 + j₂ = i₂ + j₂ + 1; omega)))

private theorem permWittWeight_mul {R : Type*} [CommRing R] (f g : Laurent2 R × Laurent2 R) :
    permWittWeight R (permWittBil R f g) = permWittWeight R f * permWittWeight R g := by
  change AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R) * (permWittWeight R f * g.1) +
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) * (permWittWeight R f * g.2) =
    permWittWeight R f * (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : R) * g.1 +
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) * g.2)
  ring

/-- `PermWitt R` is a left-perm ring over any commutative ring $R$. -/
instance instIsLeftPermPermWitt (R : Type*) [CommRing R] : IsLeftPerm (PermWitt R) where
  mul_assoc x y z := (BilAlg.toVal (permWittBil R)).injective <| by
    let fx := BilAlg.toVal (permWittBil R) x
    let fy := BilAlg.toVal (permWittBil R) y; let fz := BilAlg.toVal (permWittBil R) z
    change (permWittWeight R (permWittBil R fx fy) * fz.1,
        permWittWeight R (permWittBil R fx fy) * fz.2) =
      (permWittWeight R fx * (permWittWeight R fy * fz.1),
        permWittWeight R fx * (permWittWeight R fy * fz.2))
    rw [permWittWeight_mul]; exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  left_perm x y z := (BilAlg.toVal (permWittBil R)).injective <| by
    let fx := BilAlg.toVal (permWittBil R) x
    let fy := BilAlg.toVal (permWittBil R) y; let fz := BilAlg.toVal (permWittBil R) z
    change (permWittWeight R fx * (permWittWeight R fy * fz.1),
        permWittWeight R fx * (permWittWeight R fy * fz.2)) =
      (permWittWeight R fy * (permWittWeight R fx * fz.1),
        permWittWeight R fy * (permWittWeight R fx * fz.2))
    exact Prod.ext (by ring) (by ring)

/-- `PermWitt R` is noncommutative whenever $R$ is nontrivial:
$(1 \partial_1) \cdot (1 \partial_2) = x_1 \partial_2 \neq x_2 \partial_1 =
(1 \partial_2) \cdot (1 \partial_1)$. -/
theorem not_comm_permWitt (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∀ x y : PermWitt R, x * y = y * x := fun hcomm ↦ by
  have h := hcomm (permWittMonomial R 0 0 0) (permWittMonomial R 0 0 1)
  rw [permWittMonomial_mul, permWittMonomial_mul] at h
  have h1 := congrArg (fun p : PermWitt R ↦ l2c R (BilAlg.toVal (permWittBil R) p).1 (0, 1)) h
  simp [permWittMonomial] at h1

private def laurent2Homog (R : Type*) [CommRing R] (d : ℤ) : Submodule R (Laurent2 R) where
  carrier := { f | ∀ m : ℤ × ℤ, m.1 + m.2 ≠ d → l2c R f m = 0 }
  add_mem' {f g} hf hg m hm := by
    rw [map_add, Finsupp.coe_add, Pi.add_apply, hf m hm, hg m hm, add_zero]
  zero_mem' m _ := by rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  smul_mem' r {f} hf m hm := by
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, hf m hm, smul_zero]

private theorem laurent2Homog_single {R : Type*} [CommRing R] {m : ℤ × ℤ} {d : ℤ}
    (hm : m.1 + m.2 = d) (c : R) : AddMonoidAlgebra.single m c ∈ laurent2Homog R d :=
  fun n hn ↦ by rw [l2c_single]; exact Finsupp.single_eq_of_ne (Ne.symm fun h ↦ hn (h ▸ hm))

private theorem laurent2Homog_mul {R : Type*} [CommRing R] {a b : ℤ} {f g : Laurent2 R}
    (hf : f ∈ laurent2Homog R a) (hg : g ∈ laurent2Homog R b) :
    f * g ∈ laurent2Homog R (a + b) := by
  rw [← laurent2_sum_single f, ← laurent2_sum_single g, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  by_cases hma : m.1 + m.2 = a
  · rw [Finsupp.sum, Finset.mul_sum]; refine Submodule.sum_mem _ fun n _ ↦ ?_
    by_cases hnb : n.1 + n.2 = b
    · rw [AddMonoidAlgebra.single_mul_single]
      exact laurent2Homog_single (by change m.1 + n.1 + (m.2 + n.2) = a + b; omega) _
    · rw [hg n hnb, AddMonoidAlgebra.single_zero, mul_zero]; exact Submodule.zero_mem _
  · exact False.elim ((Finsupp.mem_support_iff.mp hm) (hf m hma))

/-- Homogeneous piece $P_i \subseteq \mathrm{PermWitt}\,R$ of degree $i \in \mathbb{Z}$, consisting
of elements $f_1 \partial_1 + f_2 \partial_2$ whose components $f_1, f_2$ are homogeneous of total
Laurent degree $i - 1$. -/
def permWittPiece (R : Type*) [CommRing R] (i : ℤ) : Submodule R (PermWitt R) where
  carrier := { p | (BilAlg.toVal (permWittBil R) p).1 ∈ laurent2Homog R (i - 1) ∧
    (BilAlg.toVal (permWittBil R) p).2 ∈ laurent2Homog R (i - 1) }
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  smul_mem' r _ hp := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact ⟨Submodule.smul_mem _ r hp.1, Submodule.smul_mem _ r hp.2⟩

private theorem mem_permWittPiece_iff {R : Type*} [CommRing R] {i : ℤ} {p : PermWitt R} :
    p ∈ permWittPiece R i ↔ (BilAlg.toVal (permWittBil R) p).1 ∈ laurent2Homog R (i - 1) ∧
      (BilAlg.toVal (permWittBil R) p).2 ∈ laurent2Homog R (i - 1) := Iff.rfl

/-- Membership of `permWittMonomial R i₁ i₂ s` in `permWittPiece R (i₁ + i₂ + 1)`. -/
theorem mem_permWittPiece_monomial {R : Type*} [CommRing R] (i₁ i₂ : ℤ) (s : Fin 2) :
    permWittMonomial R i₁ i₂ s ∈ permWittPiece R (i₁ + i₂ + 1) := by
  rw [mem_permWittPiece_iff]
  by_cases hs : s = 0 <;> simp only [permWittMonomial, hs, ↓reduceIte, BilAlg.toVal_ofVal]
  · exact ⟨laurent2Homog_single (by omega) 1, Submodule.zero_mem _⟩
  · exact ⟨Submodule.zero_mem _, laurent2Homog_single (by omega) 1⟩

/-- Graded multiplication $P_i \cdot P_j \subseteq P_{i + j}$ on `PermWitt R`. -/
theorem permWittPiece_mul_mem {R : Type*} [CommRing R] {i j : ℤ} {p q : PermWitt R}
    (hp : p ∈ permWittPiece R i) (hq : q ∈ permWittPiece R j) :
    p * q ∈ permWittPiece R (i + j) := by
  have hw : permWittWeight R (BilAlg.toVal (permWittBil R) p) ∈ laurent2Homog R i := by
    have h1 := laurent2Homog_mul (laurent2Homog_single (d := 1) (m := (1, 0)) (by omega) (1 : R))
      hp.1
    have h2 := laurent2Homog_mul (laurent2Homog_single (d := 1) (m := (0, 1)) (by omega) (1 : R))
      hp.2
    rw [show 1 + (i - 1) = i by omega] at h1 h2; exact Submodule.add_mem _ h1 h2
  have hm1 := laurent2Homog_mul hw hq.1; have hm2 := laurent2Homog_mul hw hq.2
  rw [show i + (j - 1) = i + j - 1 by omega] at hm1 hm2; exact ⟨hm1, hm2⟩

private noncomputable def l2SingleLin (R : Type*) [CommRing R] (m : ℤ × ℤ) : R →ₗ[R] Laurent2 R :=
  (l2c R).symm.toLinearMap.comp (Finsupp.lsingle m)

private theorem l2SingleLin_apply {R : Type*} [CommRing R] (m : ℤ × ℤ) (c : R) :
    l2SingleLin R m c = AddMonoidAlgebra.single m c := (l2c R).injective (by simp [l2SingleLin])

private noncomputable def permWittPairSingleLin (R : Type*) [CommRing R] (s : Fin 2)
    (m : ℤ × ℤ) : R →ₗ[R] PermWitt R :=
  (BilAlg.ofVal (permWittBil R)).toLinearMap.comp <|
    (if s = 0 then LinearMap.inl R (Laurent2 R) (Laurent2 R)
     else LinearMap.inr R (Laurent2 R) (Laurent2 R)).comp (l2SingleLin R m)

private theorem toVal_permWittPairSingleLin {R : Type*} [CommRing R] (s : Fin 2) (m : ℤ × ℤ)
    (c : R) : BilAlg.toVal (permWittBil R) (permWittPairSingleLin R s m c) =
      if s = 0 then (AddMonoidAlgebra.single m c, 0) else (0, AddMonoidAlgebra.single m c) := by
  by_cases hs : s = 0 <;> simp [permWittPairSingleLin, hs, l2SingleLin_apply]

private theorem permWittPairSingleLin_mem {R : Type*} [CommRing R] (s : Fin 2) (m : ℤ × ℤ)
    {i : ℤ} (hm : m.1 + m.2 + 1 = i) (c : R) :
    permWittPairSingleLin R s m c ∈ permWittPiece R i := by
  rw [mem_permWittPiece_iff, toVal_permWittPairSingleLin]
  by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte]
  · exact ⟨laurent2Homog_single (by omega) c, Submodule.zero_mem _⟩
  · exact ⟨Submodule.zero_mem _, laurent2Homog_single (by omega) c⟩

private noncomputable def permWittLof (R : Type*) [CommRing R] (s : Fin 2) (m : ℤ × ℤ) :
    R →ₗ[R] ⨁ i : ℤ, permWittPiece R i :=
  (DirectSum.lof R ℤ (fun i ↦ permWittPiece R i) (m.1 + m.2 + 1)).comp
    ((permWittPairSingleLin R s m).codRestrict (permWittPiece R (m.1 + m.2 + 1))
      (permWittPairSingleLin_mem s m rfl))

private theorem permWittLof_eq_lof {R : Type*} [CommRing R] (s : Fin 2) (m : ℤ × ℤ)
    {i : ℤ} (hmi : m.1 + m.2 + 1 = i) (c : R) :
    permWittLof R s m c = DirectSum.lof R ℤ (fun j ↦ permWittPiece R j) i
      ⟨permWittPairSingleLin R s m c, permWittPairSingleLin_mem s m hmi c⟩ := by
  subst hmi; rfl

private noncomputable def permWittDecompLin (R : Type*) [CommRing R] :
    PermWitt R →ₗ[R] ⨁ i : ℤ, permWittPiece R i :=
  ((Finsupp.lsum R (permWittLof R 0)).comp ((l2c R).toLinearMap.comp
      ((LinearMap.fst R _ _).comp (BilAlg.toVal (permWittBil R)).toLinearMap))) +
    ((Finsupp.lsum R (permWittLof R 1)).comp ((l2c R).toLinearMap.comp
      ((LinearMap.snd R _ _).comp (BilAlg.toVal (permWittBil R)).toLinearMap)))

private theorem prod_sum_left {R : Type*} [CommRing R] (S : Finset (ℤ × ℤ))
    (F : (ℤ × ℤ) → Laurent2 R) : (∑ m ∈ S, (F m, (0 : Laurent2 R))) = (∑ m ∈ S, F m, 0) :=
  Prod.ext
    (by change LinearMap.fst R (Laurent2 R) _ (∑ m ∈ S, (F m, 0)) = _; rw [map_sum]; rfl)
    (by change LinearMap.snd R _ (Laurent2 R) (∑ m ∈ S, (F m, 0)) = 0; rw [map_sum]; simp)

private theorem prod_sum_right {R : Type*} [CommRing R] (S : Finset (ℤ × ℤ))
    (F : (ℤ × ℤ) → Laurent2 R) : (∑ m ∈ S, ((0 : Laurent2 R), F m)) = (0, ∑ m ∈ S, F m) :=
  Prod.ext
    (by change LinearMap.fst R (Laurent2 R) _ (∑ m ∈ S, (0, F m)) = 0; rw [map_sum]; simp)
    (by change LinearMap.snd R _ (Laurent2 R) (∑ m ∈ S, (0, F m)) = _; rw [map_sum]; rfl)

private theorem permWittLof_lsum_homog {R : Type*} [CommRing R] (s : Fin 2) (i : ℤ)
    (f : Laurent2 R) (hf : f ∈ laurent2Homog R (i - 1)) :
    Finsupp.lsum R (permWittLof R s) (l2c R f) =
      DirectSum.lof R ℤ (fun j ↦ permWittPiece R j) i
        ⟨BilAlg.ofVal (permWittBil R) (if s = 0 then (f, 0) else (0, f)), by
          rw [mem_permWittPiece_iff, BilAlg.toVal_ofVal]
          by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte]
          · exact ⟨hf, Submodule.zero_mem _⟩
          · exact ⟨Submodule.zero_mem _, hf⟩⟩ := by
  have hsupp : ∀ m ∈ (l2c R f).support, m.1 + m.2 + 1 = i := fun m hm ↦ by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hm) (hf m (by omega))
  let term (m : ℤ × ℤ) : permWittPiece R i :=
    if hmi : m.1 + m.2 + 1 = i then
      ⟨permWittPairSingleLin R s m (l2c R f m), permWittPairSingleLin_mem s m hmi _⟩
    else 0
  rw [Finsupp.lsum_apply, Finsupp.sum]
  have hsum : ∑ m ∈ (l2c R f).support, permWittLof R s m (l2c R f m) =
      ∑ m ∈ (l2c R f).support, DirectSum.lof R ℤ (fun j ↦ permWittPiece R j) i (term m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m.1 + m.2 + 1 = i := hsupp m hm
    have htm : term m = ⟨permWittPairSingleLin R s m (l2c R f m),
        permWittPairSingleLin_mem s m hmi _⟩ := by
      simp only [term, hmi, ↓reduceDIte]
    rw [htm, permWittLof_eq_lof s m hmi]
  rw [hsum, ← map_sum]; congr 1
  refine Subtype.ext <| (BilAlg.toVal (permWittBil R)).injective ?_
  change BilAlg.toVal (permWittBil R)
    ((permWittPiece R i).subtype (∑ m ∈ (l2c R f).support, term m)) = _
  rw [map_sum, map_sum]
  have hterm : ∑ m ∈ (l2c R f).support,
      BilAlg.toVal (permWittBil R) ((permWittPiece R i).subtype (term m)) =
      ∑ m ∈ (l2c R f).support,
        (if s = 0 then (AddMonoidAlgebra.single m (l2c R f m), 0)
         else (0, AddMonoidAlgebra.single m (l2c R f m))) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m.1 + m.2 + 1 = i := hsupp m hm
    have htm : term m = ⟨permWittPairSingleLin R s m (l2c R f m),
        permWittPairSingleLin_mem s m hmi _⟩ := by
      simp only [term, hmi, ↓reduceDIte]
    rw [htm]; exact toVal_permWittPairSingleLin s m (l2c R f m)
  rw [hterm, BilAlg.toVal_ofVal]
  have hf_sum : ∑ m ∈ (l2c R f).support, AddMonoidAlgebra.single m (l2c R f m) = f :=
    laurent2_sum_single f
  by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte]
  · rw [prod_sum_left, hf_sum]
  · rw [prod_sum_right, hf_sum]

/-- Canonical $R$-linear direct-sum decomposition $P \simeq_R \bigoplus_{i \in \mathbb{Z}} P_i$ of
`PermWitt R`. -/
noncomputable def permWittDecomp (R : Type*) [CommRing R] :
    PermWitt R ≃ₗ[R] ⨁ i : ℤ, permWittPiece R i where
  toFun := permWittDecompLin R
  invFun := DirectSum.coeLinearMap (permWittPiece R)
  left_inv p := (BilAlg.toVal (permWittBil R)).injective <| by
    have hS : ∀ (s : Fin 2) (f : Laurent2 R), BilAlg.toVal (permWittBil R)
        (DirectSum.coeLinearMap (permWittPiece R) (Finsupp.lsum R (permWittLof R s) (l2c R f))) =
        if s = 0 then (f, 0) else (0, f) := fun s f ↦ by
      rw [Finsupp.lsum_apply, Finsupp.sum, map_sum, map_sum]
      have h1 : ∑ m ∈ (l2c R f).support, BilAlg.toVal (permWittBil R)
          (DirectSum.coeLinearMap (permWittPiece R) (permWittLof R s m (l2c R f m))) =
          ∑ m ∈ (l2c R f).support,
            (if s = 0 then (AddMonoidAlgebra.single m (l2c R f m), 0)
             else (0, AddMonoidAlgebra.single m (l2c R f m))) :=
        Finset.sum_congr rfl fun m _ ↦ by
          simp only [permWittLof, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
            LinearMap.codRestrict_apply]
          exact toVal_permWittPairSingleLin s m (l2c R f m)
      rw [h1]
      have hf_sum : ∑ m ∈ (l2c R f).support, AddMonoidAlgebra.single m (l2c R f m) = f :=
        laurent2_sum_single f
      by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte]
      · rw [prod_sum_left, hf_sum]
      · rw [prod_sum_right, hf_sum]
    change BilAlg.toVal (permWittBil R) (DirectSum.coeLinearMap (permWittPiece R)
      (Finsupp.lsum R (permWittLof R 0) (l2c R (BilAlg.toVal (permWittBil R) p).1) +
        Finsupp.lsum R (permWittLof R 1) (l2c R (BilAlg.toVal (permWittBil R) p).2))) =
      BilAlg.toVal (permWittBil R) p
    rw [map_add, map_add, hS 0, hS 1]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]; exact Prod.ext (add_zero _) (zero_add _)
  right_inv x := by
    have hcomp : (permWittDecompLin R).comp (DirectSum.coeLinearMap (permWittPiece R)) =
        LinearMap.id := DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change Finsupp.lsum R (permWittLof R 0) (l2c R (BilAlg.toVal (permWittBil R) y.1).1) +
        Finsupp.lsum R (permWittLof R 1) (l2c R (BilAlg.toVal (permWittBil R) y.1).2) =
        DirectSum.lof R ℤ (fun j ↦ permWittPiece R j) i y
      rw [permWittLof_lsum_homog 0 i _ y.2.1, permWittLof_lsum_homog 1 i _ y.2.2, ← map_add]
      congr 1; exact Subtype.ext <| (BilAlg.toVal (permWittBil R)).injective <| by
        simp only [↓reduceIte, Fin.one_eq_zero_iff, Submodule.coe_add, map_add, BilAlg.toVal_ofVal]
        exact Prod.ext (add_zero _) (zero_add _)
    exact LinearMap.congr_fun hcomp x
  map_add' := map_add _
  map_smul' := map_smul _

/-- Internal direct-sum decomposition $P = \bigoplus_{i \in \mathbb{Z}} P_i$ of `PermWitt R`. -/
theorem isInternal_permWittPiece (R : Type*) [CommRing R] :
    DirectSum.IsInternal (permWittPiece R) := (permWittDecomp R).symm.bijective

/-- For any anti-Leibniz $R$-algebra $A$, the tensor affinization $A \otimes_R P$ by `PermWitt R`
is an anti-Leibniz algebra. -/
theorem isAntiLeibniz_affineAlg_permWitt {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAntiLeibniz A] :
    IsAntiLeibniz (AffineAlg R A (PermWitt R)) := inferInstance

/-- Over any field $k$, every homogeneous piece `permWittPiece k i` of the $2$-variable Laurent
Witt-type perm algebra is infinite-dimensional over $k$. -/
theorem not_finiteDimensional_permWittPiece (k : Type*) [Field k] (i : ℤ) :
    ¬ FiniteDimensional k (permWittPiece k i) := fun _ ↦ by
  let α : ℤ × ℤ → k →ₗ[k] LaurentPolynomial k :=
    fun m ↦ LinearMap.toSpanSingleton k (LaurentPolynomial k) (LaurentPolynomial.T m.1)
  let ψ : permWittPiece k i →ₗ[k] LaurentPolynomial k :=
    (Finsupp.lsum k α).comp ((l2c k).toLinearMap.comp
      ((LinearMap.fst k (Laurent2 k) (Laurent2 k)).comp
        ((BilAlg.toVal (permWittBil k)).toLinearMap.comp (permWittPiece k i).subtype)))
  have hsurj : Function.Surjective ψ := fun p ↦ by
    let σ₀ : ℤ → k →ₗ[k] permWittPiece k i := fun n ↦
      (permWittPairSingleLin k 0 (n, i - 1 - n)).codRestrict (permWittPiece k i)
        (permWittPairSingleLin_mem 0 (n, i - 1 - n) (by omega))
    let σ : LaurentPolynomial k →ₗ[k] permWittPiece k i :=
      (Finsupp.lsum k σ₀).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    refine ⟨σ p, LaurentPolynomial.induction_on' p
      (fun f g hf hg ↦ by rw [map_add, map_add, hf, hg]) fun n c ↦ ?_⟩
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    have hσ : (BilAlg.toVal (permWittBil k) (σ (AddMonoidAlgebra.single n c)).1).1 =
        AddMonoidAlgebra.single (n, i - 1 - n) c := by
      change (BilAlg.toVal (permWittBil k) ((Finsupp.lsum k σ₀ (Finsupp.single n c)).1)).1 = _
      rw [Finsupp.lsum_single]; simp [σ₀, toVal_permWittPairSingleLin]
    change Finsupp.lsum k α
      (l2c k (BilAlg.toVal (permWittBil k) (σ (AddMonoidAlgebra.single n c)).1).1) = _
    rw [hσ, l2c_single, Finsupp.lsum_single]
    simp [α, LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.single_eq_C_mul_T]
  have _ : FiniteDimensional k (LaurentPolynomial k) := Module.Finite.of_surjective ψ hsurj
  exact not_finiteDimensional_laurentPolynomial k inferInstance

/-- `PermWitt R` admits no nondegenerate associative-invariant bilinear form over any nontrivial
commutative ring $R$: $e_{L, 1} = x_1^{-1} \partial_1$ and $e_{L, 2} = x_2^{-1} \partial_2$ are
distinct left identities, so $(e_{L, 1} - e_{L, 2}) \cdot e_{L, 1} = 0$ forces
$B(e_{L, 1} - e_{L, 2}, z) = B((e_{L, 1} - e_{L, 2}) e_{L, 1}, z) = 0$ for all $z \in P$. -/
theorem not_exists_nondegenerate_assocInvariantForm_permWitt (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ ∃ B : PermWitt R →ₗ[R] PermWitt R →ₗ[R] R,
      IsAssocInvariantForm B ∧ IsNondegenerateForm B := by
  rintro ⟨B, hinv, hnd⟩
  rw [isAssocInvariantForm_iff] at hinv
  let eL₁ : PermWitt R := permWittMonomial R (-1) 0 0
  let eL₂ : PermWitt R := permWittMonomial R 0 (-1) 1
  have hw₁ : permWittWeight R (BilAlg.toVal (permWittBil R) eL₁) = 1 := by
    change permWittWeight R (AddMonoidAlgebra.single (-1, 0) 1, 0) = 1
    have h0 : ((-1 : ℤ) + 1, (0 : ℤ)) = 0 := by simp
    rw [permWittWeight_single0, h0, ← AddMonoidAlgebra.one_def]
  have hw₂ : permWittWeight R (BilAlg.toVal (permWittBil R) eL₂) = 1 := by
    change permWittWeight R (0, AddMonoidAlgebra.single (0, -1) 1) = 1
    have h0 : ((0 : ℤ), (-1 : ℤ) + 1) = 0 := by simp
    rw [permWittWeight_single1, h0, ← AddMonoidAlgebra.one_def]
  have hmul₁ : ∀ z : PermWitt R, eL₁ * z = z := fun z ↦
    (BilAlg.toVal (permWittBil R)).injective <| by
      change (permWittWeight R (BilAlg.toVal (permWittBil R) eL₁) *
        (BilAlg.toVal (permWittBil R) z).1,
        permWittWeight R (BilAlg.toVal (permWittBil R) eL₁) *
        (BilAlg.toVal (permWittBil R) z).2) = BilAlg.toVal (permWittBil R) z
      rw [hw₁, one_mul, one_mul]
  have hmul₂ : ∀ z : PermWitt R, eL₂ * z = z := fun z ↦
    (BilAlg.toVal (permWittBil R)).injective <| by
      change (permWittWeight R (BilAlg.toVal (permWittBil R) eL₂) *
        (BilAlg.toVal (permWittBil R) z).1,
        permWittWeight R (BilAlg.toVal (permWittBil R) eL₂) *
        (BilAlg.toVal (permWittBil R) z).2) = BilAlg.toVal (permWittBil R) z
      rw [hw₂, one_mul, one_mul]
  have hdiff_mul : (eL₁ - eL₂) * eL₁ = 0 := by rw [sub_mul, hmul₁, hmul₂, sub_self]
  have hzero : eL₁ - eL₂ = 0 := hnd (eL₁ - eL₂) fun z ↦ by
    rw [← hmul₁ z, ← hinv (eL₁ - eL₂) eL₁ z, hdiff_mul, map_zero, LinearMap.zero_apply]
  have h1 := congrArg (fun p : PermWitt R ↦ l2c R (BilAlg.toVal (permWittBil R) p).1 (-1, 0))
    (sub_eq_zero.mp hzero)
  simp [eL₁, eL₂, permWittMonomial] at h1

end PermAffinization

end Papers.arxiv_2412_20028
