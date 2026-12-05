module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_03732.Defs
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Asymmetric Expansion Hierarchy and Jacobian Niceness Criterion

This file formalizes Tao's five-level asymmetric expansion hierarchy and the formal Jacobian
sufficiency criterion for algebraic independence and `IsNice`, following Section 1 of Nuno Arala
and Sam Chow, *Expansion properties of polynomials over finite fields* (`arXiv:2403.03732v1`).

## Main declarations

* `IsWeakAsymmetricExpander`, `IsModerateAsymmetricExpander`,
  `IsAlmostStrongAsymmetricExpander`, `IsStrongAsymmetricExpander`,
  `IsVeryStrongAsymmetricExpander`: Tao's five-level hierarchy of asymmetric expansion properties
  for families of polynomials over finite fields, together with the hierarchy implications
  `(v) → (iv) → (iii) → (ii) → (i)`.
* `jacobiMatrix`, `jacobianDet`, `algebraicIndependent_of_jacobianDet_ne_zero`,
  `isNice_of_jacobianDet_ne_zero`: formal Jacobian matrix and determinant of a polynomial family,
  the Jacobian criterion for algebraic independence over an arbitrary field, and the resulting
  sufficiency criterion for `IsNice`.

## Source correspondence

* Asymmetric expansion hierarchy (`main.tex`, lines 333–342): `IsWeakAsymmetricExpander`,
  `IsModerateAsymmetricExpander`, `IsAlmostStrongAsymmetricExpander`,
  `IsStrongAsymmetricExpander`, `IsVeryStrongAsymmetricExpander`.
* Jacobian criterion for niceness (`main.tex`, lines 352–356):
  `algebraicIndependent_of_jacobianDet_ne_zero`, `isNice_of_jacobianDet_ne_zero`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial

/-! ### Tao's asymmetric expansion hierarchy -/

section AsymmetricExpansion

variable {Ι σ : Type*}

/-- **Weak asymmetric expansion** for a family of polynomials `P ι` over finite fields `F ι` of
cardinality $q = |F_\iota|$: there exist absolute constants $c, C > 0$ such that
$|P_\iota(A_1, \ldots, A_k)| \ge C^{-1} \min_j |A_j|^{1 - c} q^c$ whenever every
$|A_j| \ge C q^{1 - c}$. -/
def IsWeakAsymmetricExpander [Fintype σ] [Nonempty σ] (F : Ι → Type*) [∀ ι, Field (F ι)]
    [∀ ι, Fintype (F ι)] (P : ∀ ι, MvPolynomial σ (F ι)) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
    (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
      C⁻¹ * ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A j).card) : ℕ) : ℝ) ^ (1 - c) *
          (Fintype.card (F ι) : ℝ) ^ c ≤
        ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ)

/-- Unfolding `IsWeakAsymmetricExpander`. -/
theorem isWeakAsymmetricExpander_def [Fintype σ] [Nonempty σ] (F : Ι → Type*) [∀ ι, Field (F ι)]
    [∀ ι, Fintype (F ι)] (P : ∀ ι, MvPolynomial σ (F ι)) :
    IsWeakAsymmetricExpander F P ↔
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
        (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
          C⁻¹ * ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A j).card) : ℕ) : ℝ) ^ (1 - c) *
              (Fintype.card (F ι) : ℝ) ^ c ≤
            ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ) := by rfl

/-- **Moderate asymmetric expansion** for a family of polynomials `P ι` over finite fields `F ι` of
cardinality $q = |F_\iota|$: there exist absolute constants $c, C > 0$ such that
$|P_\iota(A_1, \ldots, A_k)| \ge C^{-1} q$ whenever every $|A_j| \ge C q^{1 - c}$. -/
def IsModerateAsymmetricExpander (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
    (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
      C⁻¹ * (Fintype.card (F ι) : ℝ) ≤
        ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ)

/-- Unfolding `IsModerateAsymmetricExpander`. -/
theorem isModerateAsymmetricExpander_def (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) :
    IsModerateAsymmetricExpander F P ↔
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
        (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
          C⁻¹ * (Fintype.card (F ι) : ℝ) ≤
            ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ) := by rfl

/-- **Almost strong asymmetric expansion** for a family of polynomials `P ι` over finite fields
`F ι` of cardinality $q = |F_\iota|$: there exist absolute constants $c, C > 0$ such that
$|P_\iota(A_1, \ldots, A_k)| \ge q - C q^{1 - c}$ whenever every $|A_j| \ge C q^{1 - c}$. -/
def IsAlmostStrongAsymmetricExpander (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
    (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
      (Fintype.card (F ι) : ℝ) - C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤
        ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ)

/-- Unfolding `IsAlmostStrongAsymmetricExpander`. -/
theorem isAlmostStrongAsymmetricExpander_def (F : Ι → Type*) [∀ ι, Field (F ι)]
    [∀ ι, Fintype (F ι)] (P : ∀ ι, MvPolynomial σ (F ι)) :
    IsAlmostStrongAsymmetricExpander F P ↔
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
        (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
          (Fintype.card (F ι) : ℝ) - C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤
            ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ) := by rfl

/-- **Strong asymmetric expansion** for a family of polynomials `P ι` over finite fields `F ι` of
cardinality $q = |F_\iota|$: there exist absolute constants $c, C > 0$ such that
$|P_\iota(A_1, \ldots, A_k)| \ge q - C$ whenever every $|A_j| \ge C q^{1 - c}$. -/
def IsStrongAsymmetricExpander (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
    (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
      (Fintype.card (F ι) : ℝ) - C ≤
        ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ)

/-- Unfolding `IsStrongAsymmetricExpander`. -/
theorem isStrongAsymmetricExpander_def (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) :
    IsStrongAsymmetricExpander F P ↔
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
        (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
          (Fintype.card (F ι) : ℝ) - C ≤
            ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ) := by rfl

/-- **Very strong asymmetric expansion** for a family of polynomials `P ι` over finite fields `F ι`
of cardinality $q = |F_\iota|$: there exist absolute constants $c, C > 0$ such that
$P_\iota(A_1, \ldots, A_k) = F_\iota$ whenever every $|A_j| \ge C q^{1 - c}$. -/
def IsVeryStrongAsymmetricExpander (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial σ (F ι)) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
    (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
      evalImage (P ι) (fun i ↦ (A i : Set (F ι))) = Set.univ

/-- Unfolding `IsVeryStrongAsymmetricExpander`. -/
theorem isVeryStrongAsymmetricExpander_def (F : Ι → Type*) [∀ ι, Field (F ι)]
    [∀ ι, Fintype (F ι)] (P : ∀ ι, MvPolynomial σ (F ι)) :
    IsVeryStrongAsymmetricExpander F P ↔
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ι : Ι) (A : σ → Finset (F ι)),
        (∀ j, C * (Fintype.card (F ι) : ℝ) ^ (1 - c) ≤ ((A j).card : ℝ)) →
          evalImage (P ι) (fun i ↦ (A i : Set (F ι))) = Set.univ := by rfl

/-- Very strong asymmetric expansion implies strong asymmetric expansion (`(v) → (iv)`). -/
theorem isStrongAsymmetricExpander_of_veryStrong {F : Ι → Type*}
    [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)] {P : ∀ ι, MvPolynomial σ (F ι)}
    (h : IsVeryStrongAsymmetricExpander F P) :
    IsStrongAsymmetricExpander F P := by
  obtain ⟨c, hc, C, hC, hP⟩ := h
  refine ⟨c, hc, C, hC, fun ι A hA ↦ ?_⟩
  rw [hP ι A hA, Set.ncard_univ, Nat.card_eq_fintype_card]
  linarith

/-- Strong asymmetric expansion implies almost strong asymmetric expansion (`(iv) → (iii)`). -/
theorem isAlmostStrongAsymmetricExpander_of_strong {F : Ι → Type*}
    [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)] {P : ∀ ι, MvPolynomial σ (F ι)}
    (h : IsStrongAsymmetricExpander F P) :
    IsAlmostStrongAsymmetricExpander F P := by
  obtain ⟨c₀, hc₀, C, hC, hP⟩ := h
  refine ⟨min c₀ 1, lt_min hc₀ zero_lt_one, C, hC, fun ι A hA ↦ ?_⟩
  set q : ℝ := (Fintype.card (F ι) : ℝ)
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hpow : q ^ (1 - c₀) ≤ q ^ (1 - min c₀ 1) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [min_le_left c₀ 1])
  have hA₀ : ∀ j, C * q ^ (1 - c₀) ≤ ((A j).card : ℝ) := fun j ↦
    (mul_le_mul_of_nonneg_left hpow hC.le).trans (hA j)
  have hone : 1 ≤ q ^ (1 - min c₀ 1) :=
    Real.one_le_rpow hq1 (by linarith [min_le_right c₀ 1])
  have hCle : C ≤ C * q ^ (1 - min c₀ 1) := le_mul_of_one_le_right hC.le hone
  linarith [hP ι A hA₀]

/-- Almost strong asymmetric expansion implies moderate asymmetric expansion (`(iii) → (ii)`)
for polynomials in at least one variable. -/
theorem isModerateAsymmetricExpander_of_almostStrong [Nonempty σ] {F : Ι → Type*}
    [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)] {P : ∀ ι, MvPolynomial σ (F ι)}
    (h : IsAlmostStrongAsymmetricExpander F P) :
    IsModerateAsymmetricExpander F P := by
  obtain ⟨c, hc, C₀, hC₀, hP⟩ := h
  set C₁ : ℝ := 2 * max C₀ 1
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨c, hc, C₁, hC₁, fun ι A hA ↦ ?_⟩
  set q : ℝ := (Fintype.card (F ι) : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hpow0 : 0 ≤ q ^ (1 - c) := Real.rpow_nonneg hq0 _
  have hC₀_le : C₀ ≤ C₁ := by linarith [le_max_left C₀ 1, le_max_right C₀ 1]
  have hA₀ : ∀ j, C₀ * q ^ (1 - c) ≤ ((A j).card : ℝ) := fun j ↦
    (mul_le_mul_of_nonneg_right hC₀_le hpow0).trans (hA j)
  obtain ⟨j₀⟩ := ‹Nonempty σ›
  have hAj₀ : ((A j₀).card : ℝ) ≤ q := Nat.cast_le.mpr (Finset.card_le_univ (A j₀))
  have h2C₀ : 2 * C₀ ≤ C₁ := mul_le_mul_of_nonneg_left (le_max_left C₀ 1) zero_le_two
  have hbound : 2 * (C₀ * q ^ (1 - c)) ≤ q := calc
    2 * (C₀ * q ^ (1 - c)) = 2 * C₀ * q ^ (1 - c) := by ring
    _ ≤ C₁ * q ^ (1 - c) := mul_le_mul_of_nonneg_right h2C₀ hpow0
    _ ≤ ((A j₀).card : ℝ) := hA j₀
    _ ≤ q := hAj₀
  have hinv : C₁⁻¹ ≤ (1 / 2 : ℝ) :=
    one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two (by linarith [le_max_right C₀ 1])
  have hhalf : C₁⁻¹ * q ≤ q - C₀ * q ^ (1 - c) :=
    (mul_le_mul_of_nonneg_right hinv hq0).trans (by linarith)
  exact hhalf.trans (hP ι A hA₀)

/-- Moderate asymmetric expansion implies weak asymmetric expansion (`(ii) → (i)`). -/
theorem isWeakAsymmetricExpander_of_moderate [Fintype σ] [Nonempty σ]
    {F : Ι → Type*} [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)] {P : ∀ ι, MvPolynomial σ (F ι)}
    (h : IsModerateAsymmetricExpander F P) :
    IsWeakAsymmetricExpander F P := by
  obtain ⟨c₀, hc₀, C, hC, hP⟩ := h
  set c : ℝ := min c₀ 1
  refine ⟨c, lt_min hc₀ zero_lt_one, C, hC, fun ι A hA ↦ ?_⟩
  set q : ℝ := (Fintype.card (F ι) : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hpow : q ^ (1 - c₀) ≤ q ^ (1 - c) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [min_le_left c₀ 1])
  have hA₀ : ∀ j, C * q ^ (1 - c₀) ≤ ((A j).card : ℝ) := fun j ↦
    (mul_le_mul_of_nonneg_left hpow hC.le).trans (hA j)
  set m : ℝ := ((Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A j).card) : ℕ) : ℝ)
  obtain ⟨j₀⟩ := ‹Nonempty σ›
  have hm_le : m ≤ q := by
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A j).card) ≤ (A j₀).card :=
      Finset.inf'_le _ (Finset.mem_univ j₀)
    have h2 : (A j₀).card ≤ Fintype.card (F ι) := Finset.card_le_univ (A j₀)
    exact Nat.cast_le.mpr (h1.trans h2)
  have hm_pow : m ^ (1 - c) ≤ q ^ (1 - c) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by linarith [min_le_right c₀ 1])
  have hq_split : q ^ (1 - c) * q ^ c = q := by
    rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
  calc
    C⁻¹ * m ^ (1 - c) * q ^ c ≤ C⁻¹ * q ^ (1 - c) * q ^ c := by gcongr
    _ = C⁻¹ * (q ^ (1 - c) * q ^ c) := by ring
    _ = C⁻¹ * q := by rw [hq_split]
    _ ≤ ((evalImage (P ι) (fun i ↦ (A i : Set (F ι)))).ncard : ℝ) := hP ι A hA₀

end AsymmetricExpansion

/-! ### Formal Jacobian matrix, Jacobian determinant, and niceness criterion -/

section Jacobian

section CommSemiring

variable {σ ι R : Type*} [CommSemiring R]

/-- The formal Jacobian matrix $(\partial P_i / \partial x_j)_{i \in \iota, j \in \sigma}$ of a
polynomial family `P : ι → MvPolynomial σ R`. -/
noncomputable def jacobiMatrix (P : ι → MvPolynomial σ R) : Matrix ι σ (MvPolynomial σ R) :=
  Matrix.of fun i j ↦ pderiv j (P i)

/-- Unfolding `jacobiMatrix`. -/
theorem jacobiMatrix_def (P : ι → MvPolynomial σ R) :
    jacobiMatrix P = Matrix.of fun i j ↦ pderiv j (P i) := by rfl

@[simp, grind =]
theorem jacobiMatrix_apply (P : ι → MvPolynomial σ R) (i : ι) (j : σ) :
    jacobiMatrix P i j = pderiv j (P i) := by rfl

@[simp]
theorem map_eval_jacobiMatrix (P : ι → MvPolynomial σ R) (v : σ → R) :
    (jacobiMatrix P).map (eval v) = TauCeti.jacobiMatrixAt P v := by
  ext i j; simp

@[simp]
theorem map_map_jacobiMatrix {S : Type*} [CommSemiring S] (φ : R →+* S)
    (P : ι → MvPolynomial σ R) :
    (jacobiMatrix P).map (MvPolynomial.map φ) = jacobiMatrix (fun i ↦ (P i).map φ) := by
  ext i j; simp [pderiv_map]

end CommSemiring

section CommRing

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- The formal Jacobian determinant $\det(\partial P_i / \partial x_j)_{i, j \in \sigma}$ of a
square polynomial family `P : σ → MvPolynomial σ R`. -/
noncomputable def jacobianDet (P : σ → MvPolynomial σ R) : MvPolynomial σ R :=
  (jacobiMatrix P).det

/-- Unfolding `jacobianDet`. -/
theorem jacobianDet_def (P : σ → MvPolynomial σ R) :
    jacobianDet P = (jacobiMatrix P).det := by rfl

@[simp]
theorem eval_jacobianDet (P : σ → MvPolynomial σ R) (v : σ → R) :
    eval v (jacobianDet P) = (TauCeti.jacobiMatrixAt P v).det := by
  rw [jacobianDet_def, RingHom.map_det, RingHom.mapMatrix_apply, map_eval_jacobiMatrix]

@[simp]
theorem map_jacobianDet {S : Type*} [CommRing S] (φ : R →+* S) (P : σ → MvPolynomial σ R) :
    MvPolynomial.map φ (jacobianDet P) = jacobianDet (fun i ↦ (P i).map φ) := by
  rw [jacobianDet_def, jacobianDet_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_map_jacobiMatrix]

end CommRing

section Field

/-- **Jacobian criterion for algebraic independence** (Lefschetz, Ch. I, (11.4)): over any field
`F` (of arbitrary characteristic), if a square family `P : σ → MvPolynomial σ F` has non-zero
Jacobian determinant, then `P` is algebraically independent over `F`. -/
theorem algebraicIndependent_of_jacobianDet_ne_zero {σ F : Type*} [Field F] [Fintype σ]
    [DecidableEq σ] {P : σ → MvPolynomial σ F} (hJ : jacobianDet P ≠ 0) :
    AlgebraicIndependent F P := by
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  set PK : σ → MvPolynomial σ K := fun i ↦ (P i).map φ
  have hJK : jacobianDet PK ≠ 0 := by
    rw [← map_jacobianDet φ P]
    exact fun h ↦ hJ (map_injective φ φ.injective (h.trans (map_zero (MvPolynomial.map φ)).symm))
  have hex : ∃ v : σ → K, eval v (jacobianDet PK) ≠ 0 := by
    by_contra! hall
    apply hJK
    exact MvPolynomial.funext fun v ↦ by simp [hall v]
  obtain ⟨v, hv⟩ := hex
  rw [eval_jacobianDet] at hv
  have hunit : IsUnit (TauCeti.jacobiMatrixAt PK v).det := isUnit_iff_ne_zero.mpr hv
  have hsurj : (TauCeti.jacobiMatrixAt PK v).mulVec.Surjective := fun y ↦ by
    refine ⟨(TauCeti.jacobiMatrixAt PK v)⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have halgK : AlgebraicIndependent K PK :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj
  rw [algebraicIndependent_iff] at halgK ⊢
  intro q hq
  have hcomm : (aeval PK).toRingHom.comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (aeval P).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by simp [PK])
  have hqK : aeval PK (q.map φ) = 0 := by
    change ((aeval PK).toRingHom.comp (MvPolynomial.map φ)) q = 0
    rw [hcomm, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hq, map_zero]
  exact map_injective φ φ.injective (by simpa using halgK (q.map φ) hqK)

/-- **Jacobian sufficiency criterion for `IsNice`**: if $P \in F[x_1, \ldots, x_{d+1}]$ has total
degree $d \ge 1$ and decomposes as
$P = a x_{d+1}^d + \sum_{k=1}^d P_k(x_1, \ldots, x_d) x_{d+1}^{d - k}$ with $\deg P_k \le k$ and
non-zero Jacobian determinant $\det(\partial P_k / \partial x_j)_{k, j} \ne 0$, then $P$ is
nice. -/
theorem isNice_of_jacobianDet_ne_zero {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin (d + 1)) F} (hdeg : P.totalDegree = d) {a : F}
    {coeff : Fin d → MvPolynomial (Fin d) F}
    (hP : P = C a * X (Fin.last d) ^ d +
      ∑ k : Fin d, rename Fin.castSucc (coeff k) * X (Fin.last d) ^ (d - 1 - k.1))
    (hcoeff : ∀ k : Fin d, (coeff k).totalDegree ≤ k.1 + 1)
    (hJ : jacobianDet coeff ≠ 0) :
    IsNice P := by
  rw [isNice_fin_succ_iff]
  have halg : AlgebraicIndependent F coeff := algebraicIndependent_of_jacobianDet_ne_zero hJ
  refine ⟨hdeg.symm ▸ hd, hd, 1, a, coeff ∘ Fin.cast hdeg, ?_, fun k ↦ ?_, ?_⟩
  · have hid : rename (1 : Equiv.Perm (Fin (d + 1))) P = P := by simp
    conv_lhs => rw [hid, hP]
    congr 1
    · rw [hdeg]
    · rw [← Equiv.sum_comp (Fin.castOrderIso hdeg).toEquiv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hdeg]
  · simpa using hcoeff (Fin.cast hdeg k)
  · exact algebraicIndependent_equiv (Fin.castOrderIso hdeg).toEquiv |>.mpr halg

end Field

end Jacobian

end Papers.arxiv_2403_03732
