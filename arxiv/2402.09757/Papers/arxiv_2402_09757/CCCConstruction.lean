module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sachin Pathak, "Construction
   of CCC and ZCCS Through Additive Characters Over Galois Field", arXiv:2402.09757 (v1),
   https://arxiv.org/abs/2402.09757. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2402_09757.Preliminaries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Construction of Complete Complementary Codes Over Galois Fields

This module formalizes Section 3 (*Constructions of CCC*) of Gobinda Ghosh and Sachin Pathak,
*Construction of CCC and ZCCS Through Additive Characters Over Galois Field* (`arXiv:2402.09757v1`),
covering:

1. **Primitive-element field enumeration (`gfEnum`, `gfEnumEquiv`)**:
   - Ordering $a(0) = 0$ and $a(i) = \alpha^{i - 1}$ for $0 < i < p^r$ from a primitive element
     $\alpha$ of $GF^*(p^r)$, establishing bijectivity `Fin (p ^ r) ≃ F`.
2. **Additive-character CCC construction and Theorem 1 (`cccEntry`, `cccSeq`, `cccCode`,
   `cccCodeSet`, `theorem1_ccc`, `theorem1_exists_ccc`)**:
   - Defining $S_{k,l}(i) = \omega_p^{(\mathbf{k} \cdot \mathbf{i}) + \mathrm{Tr}(a(i) a(l))}$
     via little-endian base-$p$ radix vectors $\mathbf{k}, \mathbf{i}$ and finite-field trace, and
     proving that $S = \{\psi(S_k) : 0 \le k < p^r\}$ is a unimodular $(p^r, p^r, p^r)$-CCC for
     every prime $p$ and positive integer $r$.
3. **Example 1 over $GF(3^2) = \mathbb{F}_3[x]/\langle x^2 + x + 2 \rangle$ (`Example1Field`,
   `example1Alpha`, `example1_ccc`)**:
   - Instantiating the construction for $p = 3$, $r = 2$ on the explicit quotient field
     $\mathbb{F}_3[x]/\langle x^2 + x + 2 \rangle$ with primitive root $\alpha^2 + \alpha + 2 = 0$
     to obtain a $(9, 9, 9)$-CCC.

## References

* G. Ghosh and S. Pathak, *Construction of CCC and ZCCS Through Additive Characters Over Galois
  Field*, `arXiv:2402.09757v1` (2024), Section 3.
-/

@[expose] public section

open scoped BigOperators Polynomial
open PaperLib

namespace Papers.arxiv_2402_09757

/-! ### 1. Primitive-Element Enumeration of Finite Fields -/

section FieldEnumeration

/-- Ordering $a(0) = 0$ and $a(i) = \alpha^{i - 1}$ ($0 < i < p^r$) of $GF(p^r)$ induced by an
element $\alpha \in F$. -/
def gfEnum (p r : ℕ) (F : Type*) [Semiring F] (α : F) (i : Fin (p ^ r)) : F :=
  if i.val = 0 then 0 else α ^ (i.val - 1)

/-- Definitional formula for `gfEnum`. -/
theorem gfEnum_def (p r : ℕ) (F : Type*) [Semiring F] (α : F) (i : Fin (p ^ r)) :
    gfEnum p r F α i = if i.val = 0 then 0 else α ^ (i.val - 1) := rfl

/-- Evaluation of `gfEnum` at index $0$: $a(0) = 0$. -/
@[simp, grind =]
theorem gfEnum_zero (p r : ℕ) [NeZero (p ^ r)] (F : Type*) [Semiring F] (α : F) :
    gfEnum p r F α 0 = 0 := by
  simp [gfEnum]

/-- Evaluation of `gfEnum` at nonzero index $i$: $a(i) = \alpha^{i - 1}$. -/
theorem gfEnum_of_ne_zero (p r : ℕ) (F : Type*) [Semiring F] (α : F)
    {i : Fin (p ^ r)} (hi : i.val ≠ 0) :
    gfEnum p r F α i = α ^ (i.val - 1) :=
  ite_eq_right hi

/-- Injectivity of `gfEnum` when $F$ is a finite field of order $p^r$ and $\alpha$ is a
primitive $(p^r - 1)$-th root of unity in $F$. -/
theorem gfEnum_injective (p r : ℕ) {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ r) {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    Function.Injective (gfEnum p r F α) := by
  have hlt : 1 < p ^ r := hcard ▸ Fintype.one_lt_card
  have hne0 : α ≠ 0 := hα.ne_zero (by omega)
  intro i j hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (by omega)
  · exfalso
    rw [gfEnum_def, ite_eq_left hi, gfEnum_def, ite_eq_right hj] at hij
    exact pow_ne_zero (j.val - 1) hne0 hij.symm
  · exfalso
    rw [gfEnum_def, ite_eq_right hi, gfEnum_def, ite_eq_left hj] at hij
    exact pow_ne_zero (i.val - 1) hne0 hij
  · rw [gfEnum_def, ite_eq_right hi, gfEnum_def, ite_eq_right hj] at hij
    have heq : i.val - 1 = j.val - 1 :=
      hα.pow_inj (by have := i.isLt; omega) (by have := j.isLt; omega) hij
    exact Fin.ext (by omega)

/-- Bijectivity of `gfEnum` onto a finite field $F$ of order $p^r$ for any primitive element
$\alpha$ of $F^*$. -/
theorem gfEnum_bijective (p r : ℕ) {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ r) {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    Function.Bijective (gfEnum p r F α) :=
  (Fintype.bijective_iff_injective_and_card (gfEnum p r F α)).mpr
    ⟨gfEnum_injective p r hcard hα, by rw [Fintype.card_fin, hcard]⟩

/-- Canonical bijection `Fin (p ^ r) ≃ F` given by $0 \mapsto 0$ and $i \mapsto \alpha^{i - 1}$
for $0 < i < p^r$. -/
noncomputable def gfEnumEquiv (p r : ℕ) {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ r) {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    Fin (p ^ r) ≃ F :=
  Equiv.ofBijective (gfEnum p r F α) (gfEnum_bijective p r hcard hα)

/-- Forward evaluation of `gfEnumEquiv`. -/
@[simp, grind =]
theorem gfEnumEquiv_apply (p r : ℕ) {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ r) {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1))
    (i : Fin (p ^ r)) :
    gfEnumEquiv p r hcard hα i = gfEnum p r F α i := rfl

/-- Every finite field $F$ of cardinality $p^r$ possesses a primitive element $\alpha \in F$
satisfying `IsPrimitiveRoot α (p ^ r - 1)`. -/
theorem exists_isPrimitiveRoot_of_card (p r : ℕ) {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ r) :
    ∃ α : F, IsPrimitiveRoot α (p ^ r - 1) := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf u = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  refine ⟨(u : F), ⟨?_, fun l hl ↦ ?_⟩⟩
  · rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  · rw [← hord, orderOf_dvd_iff_pow_eq_one]
    exact Units.ext (by simpa using hl)

end FieldEnumeration

/-! ### 2. Construction of CCC Over Galois Fields (Section 3, Theorem 1) -/

section CCCConstruction

/-- **Section 3 (Equation (4))**: for prime $p$, $r \in \mathbb{N}$, $\alpha \in F$, and
$k, l, i \in \mathrm{Fin}\,(p^r)$,
$$S_{k,l}(i) = \omega_p^{(\mathbf{k} \cdot \mathbf{i}) + \mathrm{Tr}(a(i) a(l))},$$
where $\mathbf{k}, \mathbf{i}$ are the little-endian base-$p$ digit vectors of $k, i$. -/
noncomputable def cccEntry (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l i : Fin (p ^ r)) : ℂ :=
  let hp : 0 < p := (Fact.out : p.Prime).pos
  InformationTheory.rootOfUnity p hp
    ((∑ m : Fin r,
        ((InformationTheory.littleEndianDigit p r hp k m).val : ZMod p) *
        ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) +
      Algebra.trace (ZMod p) F (gfEnum p r F α i * gfEnum p r F α l))

/-- Definitional formula for `cccEntry`. -/
theorem cccEntry_def (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l i : Fin (p ^ r)) :
    cccEntry p r α k l i =
      let hp : 0 < p := (Fact.out : p.Prime).pos
      InformationTheory.rootOfUnity p hp
        ((∑ m : Fin r,
            ((InformationTheory.littleEndianDigit p r hp k m).val : ZMod p) *
            ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) +
          Algebra.trace (ZMod p) F (gfEnum p r F α i * gfEnum p r F α l)) := rfl

/-- Factorization $S_{k,l}(i) = \omega_p^{\mathbf{k} \cdot \mathbf{i}} \chi_{a(i)}(a(l))$. -/
theorem cccEntry_eq_rootOfUnity_mul_gfAddChar (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (α : F) (k l i : Fin (p ^ r)) :
    cccEntry p r α k l i =
      let hp : 0 < p := (Fact.out : p.Prime).pos
      InformationTheory.rootOfUnity p hp
        (∑ m : Fin r,
          ((InformationTheory.littleEndianDigit p r hp k m).val : ZMod p) *
          ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) *
      gfAddChar p (gfEnum p r F α i) (gfEnum p r F α l) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [cccEntry_def, InformationTheory.rootOfUnity_add hp, gfAddChar_def]

/-- Unimodularity $\lvert S_{k,l}(i) \rvert = 1$ of every CCC sequence entry. -/
@[simp]
theorem norm_cccEntry (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l i : Fin (p ^ r)) :
    ‖cccEntry p r α k l i‖ = 1 :=
  InformationTheory.norm_rootOfUnity (Fact.out : p.Prime).pos _

/-- Sequence $\psi(S_{k,l}) = (S_{k,l}(0), \dots, S_{k,l}(p^r - 1)) \in \mathbb{C}^{p^r}$. -/
noncomputable def cccSeq (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l : Fin (p ^ r)) : Fin (p ^ r) → ℂ :=
  fun i ↦ cccEntry p r α k l i

/-- Definitional formula for `cccSeq`. -/
theorem cccSeq_def (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l : Fin (p ^ r)) :
    cccSeq p r α k l = fun i ↦ cccEntry p r α k l i := rfl

/-- Evaluation of `cccSeq` at coordinate $i$. -/
@[simp, grind =]
theorem cccSeq_apply (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l i : Fin (p ^ r)) :
    cccSeq p r α k l i = cccEntry p r α k l i := rfl

/-- Component code matrix $\psi(S_k) \in \mathbb{C}^{p^r \times p^r}$ whose $l$-th row is
$\psi(S_{k,l})$. -/
noncomputable def cccCode (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k : Fin (p ^ r)) : Matrix (Fin (p ^ r)) (Fin (p ^ r)) ℂ :=
  Matrix.of fun l i ↦ cccEntry p r α k l i

/-- Definitional formula for `cccCode`. -/
theorem cccCode_def (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k : Fin (p ^ r)) :
    cccCode p r α k = Matrix.of fun l i ↦ cccEntry p r α k l i := rfl

/-- Evaluation of `cccCode` at row $l$ and column $i$. -/
@[simp, grind =]
theorem cccCode_apply (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l i : Fin (p ^ r)) :
    cccCode p r α k l i = cccEntry p r α k l i := rfl

/-- Row identification `(cccCode p r α k) l = cccSeq p r α k l`. -/
theorem cccCode_row (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k l : Fin (p ^ r)) :
    cccCode p r α k l = cccSeq p r α k l := rfl

/-- Complete complementary code set $S = \{\psi(S_k) : 0 \le k < p^r\}$. -/
noncomputable def cccCodeSet (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) : Fin (p ^ r) → Matrix (Fin (p ^ r)) (Fin (p ^ r)) ℂ :=
  fun k ↦ cccCode p r α k

/-- Definitional formula for `cccCodeSet`. -/
theorem cccCodeSet_def (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) :
    cccCodeSet p r α = fun k ↦ cccCode p r α k := rfl

/-- Evaluation of `cccCodeSet` at user index $k$. -/
@[simp, grind =]
theorem cccCodeSet_apply (p r : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (α : F) (k : Fin (p ^ r)) :
    cccCodeSet p r α k = cccCode p r α k := rfl

private lemma cccEntry_mul_star_sum_row (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) (k₁ k₂ i j : Fin (p ^ r)) :
    (∑ l : Fin (p ^ r), cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l j)) =
      if i = j then
        (p ^ r : ℂ) * InformationTheory.rootOfUnity p (Fact.out : p.Prime).pos
          (∑ m : Fin r,
            (((InformationTheory.littleEndianDigit p r
                (Fact.out : p.Prime).pos k₁ m).val : ZMod p) -
              ((InformationTheory.littleEndianDigit p r
                (Fact.out : p.Prime).pos k₂ m).val : ZMod p)) *
            ((InformationTheory.littleEndianDigit p r
              (Fact.out : p.Prime).pos i m).val : ZMod p))
      else 0 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hterm : ∀ l : Fin (p ^ r),
      cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l j) =
        InformationTheory.rootOfUnity p hp
          ((∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₁ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) -
            (∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₂ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp j m).val : ZMod p))) *
        (gfAddChar p (gfEnum p r F α i) (gfEnum p r F α l) *
          star (gfAddChar p (gfEnum p r F α j) (gfEnum p r F α l))) := by
    intro l
    rw [cccEntry_eq_rootOfUnity_mul_gfAddChar, cccEntry_eq_rootOfUnity_mul_gfAddChar, star_mul]
    have h1 :
        (InformationTheory.rootOfUnity p hp
            (∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₁ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) *
          gfAddChar p (gfEnum p r F α i) (gfEnum p r F α l)) *
        (star (gfAddChar p (gfEnum p r F α j) (gfEnum p r F α l)) *
          star (InformationTheory.rootOfUnity p hp
            (∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₂ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp j m).val : ZMod p)))) =
        (InformationTheory.rootOfUnity p hp
            (∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₁ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) *
          star (InformationTheory.rootOfUnity p hp
            (∑ m : Fin r,
              ((InformationTheory.littleEndianDigit p r hp k₂ m).val : ZMod p) *
              ((InformationTheory.littleEndianDigit p r hp j m).val : ZMod p)))) *
        (gfAddChar p (gfEnum p r F α i) (gfEnum p r F α l) *
          star (gfAddChar p (gfEnum p r F α j) (gfEnum p r F α l))) := by
      ring
    rw [h1, InformationTheory.rootOfUnity_mul_star]
  simp_rw [hterm, ← Finset.mul_sum]
  have hchar :
      (∑ l : Fin (p ^ r),
        gfAddChar p (gfEnum p r F α i) (gfEnum p r F α l) *
          star (gfAddChar p (gfEnum p r F α j) (gfEnum p r F α l))) =
      ∑ c : F, gfAddChar p (gfEnum p r F α i) c * star (gfAddChar p (gfEnum p r F α j) c) :=
    Fintype.sum_equiv (gfEnumEquiv p r hcard hα) _ _ (fun _ ↦ rfl)
  rw [hchar, gfAddChar_sum_mul_star_eq_ite_of_card p r hcard]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hdot :
        (∑ m : Fin r,
            ((InformationTheory.littleEndianDigit p r hp k₁ m).val : ZMod p) *
            ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) -
          (∑ m : Fin r,
            ((InformationTheory.littleEndianDigit p r hp k₂ m).val : ZMod p) *
            ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p)) =
        ∑ m : Fin r,
          (((InformationTheory.littleEndianDigit p r hp k₁ m).val : ZMod p) -
            ((InformationTheory.littleEndianDigit p r hp k₂ m).val : ZMod p)) *
          ((InformationTheory.littleEndianDigit p r hp i m).val : ZMod p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hdot, mul_comm]
    push_cast
    rfl
  · have hne : gfEnum p r F α i ≠ gfEnum p r F α j :=
      fun h ↦ hij (gfEnum_injective p r hcard hα h)
    rw [ite_eq_right hne, ite_eq_right hij, mul_zero]

private lemma codeSetACCS_cccCode_of_nonneg (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) (k₁ k₂ : Fin (p ^ r))
    {τ : ℤ} (hτ : 0 ≤ τ) :
    codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) τ =
      if k₁ = k₂ ∧ τ = 0 then (((p ^ r) * (p ^ r) : ℕ) : ℂ) else 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hlt : τ < ((p ^ r : ℕ) : ℤ)
  · have hcond : 0 ≤ τ ∧ τ < ((p ^ r : ℕ) : ℤ) := ⟨hτ, hlt⟩
    rw [codeSetACCS_def]
    have hrow : ∀ l : Fin (p ^ r),
        accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) τ =
          ∑ i : Fin (p ^ r),
            if h : i.val + τ.natAbs < p ^ r then
              cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l ⟨i.val + τ.natAbs, h⟩)
            else 0 := by
      intro l
      rw [accf_def, ite_eq_left hcond]
      rfl
    simp_rw [hrow]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin (p ^ r),
        (∑ l : Fin (p ^ r),
          if h : i.val + τ.natAbs < p ^ r then
            cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l ⟨i.val + τ.natAbs, h⟩)
          else 0) =
        if h : i.val + τ.natAbs < p ^ r then
          ∑ l : Fin (p ^ r),
            cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l ⟨i.val + τ.natAbs, h⟩)
        else 0 := by
      intro i
      split_ifs <;> simp
    simp_rw [hinner]
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hsum :
          (∑ i : Fin (p ^ r),
            if h : i.val + (0 : ℤ).natAbs < p ^ r then
              ∑ l : Fin (p ^ r),
                cccEntry p r α k₁ l i * star (cccEntry p r α k₂ l ⟨i.val + (0 : ℤ).natAbs, h⟩)
            else 0) =
          (p ^ r : ℂ) * ∑ i : Fin (p ^ r),
            InformationTheory.rootOfUnity p (Fact.out : p.Prime).pos
              (∑ m : Fin r,
                (((InformationTheory.littleEndianDigit p r (Fact.out : p.Prime).pos k₁ m).val :
                    ZMod p) -
                  ((InformationTheory.littleEndianDigit p r (Fact.out : p.Prime).pos k₂ m).val :
                    ZMod p)) *
                ((InformationTheory.littleEndianDigit p r (Fact.out : p.Prime).pos i m).val :
                  ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.val + (0 : ℤ).natAbs < p ^ r := by simp [i.isLt]
        rw [dite_eq_left hi]
        have heq : (⟨i.val + (0 : ℤ).natAbs, hi⟩ : Fin (p ^ r)) = i :=
          Fin.ext (by simp)
        rw [heq, cccEntry_mul_star_sum_row p r hcard hα k₁ k₂ i i, ite_eq_left rfl]
      rw [hsum, InformationTheory.sum_rootOfUnity_dotProduct_eq_ite hp2 k₁ k₂]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [and_self, ↓reduceIte]
        push_cast
        rfl
      · simp [hk]
    · have hne : ¬ (k₁ = k₂ ∧ τ = 0) := fun h ↦ hτ0 h.2
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.val + τ.natAbs < p ^ r
      · rw [dite_eq_left hi, cccEntry_mul_star_sum_row p r hcard hα]
        have hij : i ≠ ⟨i.val + τ.natAbs, hi⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        rw [ite_eq_right hij]
      · rw [dite_eq_right hi]
  · have hge : ((p ^ r : ℕ) : ℤ) ≤ |τ| := by
      rw [abs_of_nonneg hτ]
      omega
    have hne : ¬ (k₁ = k₂ ∧ τ = 0) := by
      rintro ⟨_, rfl⟩
      have hpos : (0 : ℤ) < ((p ^ r : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos
      omega
    rw [ite_eq_right hne, codeSetACCS_eq_codeCrossCorr_neg]
    exact InformationTheory.codeCrossCorr_eq_zero_of_le (cccCode p r α k₁) (cccCode p r α k₂)
      (by simpa [abs_neg] using hge)

/-- Exact aperiodic cross-correlation sum between $\psi(S_{k_1})$ and $\psi(S_{k_2})$ at any
integer shift $\tau \in \mathbb{Z}$: equals $p^{2r}$ when $k_1 = k_2$ and $\tau = 0$, and $0$
otherwise. -/
theorem codeSetACCS_cccCode (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) (k₁ k₂ : Fin (p ^ r)) (τ : ℤ) :
    codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) τ =
      if k₁ = k₂ ∧ τ = 0 then (((p ^ r) * (p ^ r) : ℕ) : ℂ) else 0 := by
  by_cases hτ : 0 ≤ τ
  · exact codeSetACCS_cccCode_of_nonneg p r hcard hα k₁ k₂ hτ
  · have hpos : 0 ≤ -τ := by omega
    have hne1 : ¬ (k₁ = k₂ ∧ τ = 0) := fun h ↦ hτ (by rw [h.2])
    have hne2 : ¬ (k₂ = k₁ ∧ -τ = 0) := fun h ↦ hτ (by omega)
    rw [ite_eq_right hne1]
    have hsym := codeSetACCS_neg (cccCode p r α k₁) (cccCode p r α k₂) (-τ)
    rw [neg_neg] at hsym
    rw [hsym, codeSetACCS_cccCode_of_nonneg p r hcard hα k₂ k₁ hpos, ite_eq_right hne2, star_zero]

/-- **Theorem 1 (`arXiv:2402.09757v1`, Section 3)**: for any prime $p$, $r \in \mathbb{N}$,
finite field $F = GF(p^r)$ of order $p^r$, and primitive element $\alpha \in F^*$, the code set
$S = \{\psi(S_k) : 0 \le k < p^r\}$ is a Complete Complementary Code with parameters
$(p^r, p^r, p^r)$. -/
theorem theorem1_ccc (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    IsCCC (p ^ r) (p ^ r) (cccCodeSet p r α) := by
  refine ⟨fun k₁ k₂ ↦ ?_, fun k₁ k₂ τ hτ ↦ ?_⟩
  · simp only [cccCodeSet_apply, codeSetACCS_cccCode p r hcard hα k₁ k₂ 0, and_true]
  · have hne : ¬ (k₁ = k₂ ∧ τ = 0) := fun h ↦ hτ h.2
    simp only [cccCodeSet_apply, codeSetACCS_cccCode p r hcard hα k₁ k₂ τ, ite_eq_right hne]

/-- Existence corollary of Theorem 1: for every prime $p$ and positive integer $r \ge 1$, there
exists a unimodular $(p^r, p^r, p^r)$-CCC over `GaloisField p r`. -/
theorem theorem1_exists_ccc (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    ∃ D : Fin (p ^ r) → Matrix (Fin (p ^ r)) (Fin (p ^ r)) ℂ,
      (∀ (k l i : Fin (p ^ r)), ‖D k l i‖ = 1) ∧ IsCCC (p ^ r) (p ^ r) D := by
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hnat : Nat.card (GaloisField p r) = p ^ r := GaloisField.card p r (by omega)
  have hcard : Fintype.card (GaloisField p r) = p ^ r :=
    (Nat.card_eq_fintype_card (α := GaloisField p r)).symm.trans hnat
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_card p r hcard
  refine ⟨cccCodeSet p r α, fun k l i ↦ norm_cccEntry p r α k l i,
    theorem1_ccc p r hcard hα⟩

end CCCConstruction

/-! ### 3. Example 1 Over $GF(3^2) = \mathbb{F}_3[x]/\langle x^2 + x + 2 \rangle$ -/

section Example1

/-- Defining polynomial $x^2 + x + 2 \in \mathbb{F}_3[x]$ of $GF(3^2)$ in Example 1. -/
noncomputable def example1Poly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 2 + Polynomial.X + 2

/-- Definitional formula for `example1Poly`. -/
theorem example1Poly_def :
    example1Poly = Polynomial.X ^ 2 + Polynomial.X + 2 := rfl

/-- Monicity of $x^2 + x + 2 \in \mathbb{F}_3[x]$. -/
theorem example1Poly_monic : example1Poly.Monic := by
  have h2 : (2 : Polynomial (ZMod 3)) = Polynomial.C 2 := rfl
  rw [example1Poly_def, h2, add_assoc]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  rw [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]
  decide

private lemma example1Poly_natDegree : example1Poly.natDegree = 2 := by
  have h2 : (2 : Polynomial (ZMod 3)) = Polynomial.C 2 := rfl
  rw [example1Poly_def, h2, add_assoc]
  have hdeg2 : (Polynomial.X + Polynomial.C (2 : ZMod 3)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 2
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_X_pow, hdeg2]; decide), Polynomial.natDegree_X_pow]

/-- Irreducibility of $x^2 + x + 2$ over $\mathbb{F}_3$. -/
theorem example1Poly_irreducible : Irreducible example1Poly := by
  have hdeg : example1Poly.natDegree = 2 := example1Poly_natDegree
  have hne0 : example1Poly ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · refine Or.inl ?_
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ ha0 ?_)
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
    · by_cases hb : b.natDegree = 0
      · refine Or.inr ?_
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine Polynomial.isUnit_C.mpr (Ne.isUnit fun hc ↦ hb0 ?_)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hc1 : a.coeff 1 ≠ 0 := by
          have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          rwa [Polynomial.leadingCoeff, ha1] at hlc
        let r : ZMod 3 := -(a.coeff 0) * (a.coeff 1)⁻¹
        have har : a.eval r = 0 := by
          have haeq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          conv_lhs => rw [haeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          calc a.coeff 1 * (-a.coeff 0 * (a.coeff 1)⁻¹) + a.coeff 0
              = -(a.coeff 0 * (a.coeff 1 * (a.coeff 1)⁻¹)) + a.coeff 0 := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hc1, mul_one, neg_add_cancel]
        have hfr : example1Poly.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        have hno : ∀ x : ZMod 3, example1Poly.eval x ≠ 0 := by
          intro x
          rw [example1Poly_def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_ofNat]
          fin_cases x <;> decide
        exact hno r hfr

instance instFactIrreducibleExample1Poly : Fact (Irreducible example1Poly) :=
  ⟨example1Poly_irreducible⟩

/-- The Galois field $GF(3^2) = \mathbb{F}_3[x]/\langle x^2 + x + 2 \rangle$ of Example 1. -/
abbrev Example1Field : Type := AdjoinRoot example1Poly

noncomputable instance instFintypeExample1Field : Fintype Example1Field :=
  let _ : Module.Finite (ZMod 3) Example1Field := example1Poly_monic.finite_adjoinRoot
  let _ : Finite Example1Field := Module.finite_of_finite (ZMod 3)
  Fintype.ofFinite Example1Field

/-- Canonical primitive root $\alpha = x + \langle x^2 + x + 2 \rangle \in GF(3^2)$ of
Example 1. -/
noncomputable def example1Alpha : Example1Field := AdjoinRoot.root example1Poly

/-- Defining relation $\alpha^2 + \alpha + 2 = 0$ in $GF(3^2)$. -/
theorem example1Alpha_spec : example1Alpha ^ 2 + example1Alpha + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root example1Poly
  rw [example1Poly_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
  exact h

/-- Cardinality $\lvert GF(3^2) \rvert = 3^2 = 9$ of `Example1Field`. -/
theorem example1Field_card : Fintype.card Example1Field = 3 ^ 2 := by
  let pb := AdjoinRoot.powerBasis' example1Poly_monic
  have hdim : pb.dim = 2 := by
    change example1Poly.natDegree = 2
    exact example1Poly_natDegree
  rw [Module.card_fintype pb.basis, ZMod.card, hdim, Fintype.card_fin]

/-- Any root $\alpha$ of $\alpha^2 + \alpha + 2 = 0$ in a field $F$ over $\mathbb{F}_3$ is a
primitive $8$-th root of unity in $F^*$. -/
theorem isPrimitiveRoot_of_sq_add_self_add_two {F : Type*} [Field F] [Algebra (ZMod 3) F]
    {α : F} (hα : α ^ 2 + α + 2 = 0) :
    IsPrimitiveRoot α (3 ^ 2 - 1) := by
  have hchar : CharP F 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2ne0 : (2 : F) ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp h
    omega
  have hsq : α ^ 2 = 2 * α + 1 := by
    calc α ^ 2 = (α ^ 2 + α + 2) + (2 * α + 1) - 3 * α - 3 := by ring
      _ = 0 + (2 * α + 1) - 0 * α - 0 := by rw [hα, h3]
      _ = 2 * α + 1 := by ring
  have h4 : α ^ 4 = -1 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = (2 * α + 1) ^ 2 := by rw [hsq]
      _ = 4 * α ^ 2 + 4 * α + 1 := by ring
      _ = 4 * (2 * α + 1) + 4 * α + 1 := by rw [hsq]
      _ = 4 * (3 * α) + 2 * 3 - 1 := by ring
      _ = 4 * (0 * α) + 2 * 0 - 1 := by rw [h3]
      _ = -1 := by ring
  have h4ne1 : α ^ 4 ≠ 1 := by
    rw [h4]
    intro h
    apply h2ne0
    calc (2 : F) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := by ring
  have h8 : α ^ (3 ^ 2 - 1) = 1 := by
    calc α ^ (3 ^ 2 - 1) = (α ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  refine IsPrimitiveRoot.mk_of_lt α (by decide) h8 fun l hl0 hl8 ↦ ?_
  intro hl
  have hgcd : α ^ Nat.gcd 8 l = 1 :=
    (pow_gcd_eq_one : α ^ Nat.gcd 8 l = 1 ↔ α ^ 8 = 1 ∧ α ^ l = 1).mpr ⟨h8, hl⟩
  have hdvd4 : Nat.gcd 8 l ∣ 4 := by
    have hdvd8 : Nat.gcd 8 l ∣ 8 := Nat.gcd_dvd_left 8 l
    have hle : Nat.gcd 8 l ≤ l := Nat.gcd_le_right 8 hl0
    have hl7 : l ≤ 7 := by omega
    have hpos : 0 < Nat.gcd 8 l := Nat.gcd_pos_of_pos_left l (by decide)
    rcases hdvd8 with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by nlinarith
    have hq8 : q ≤ 8 := by nlinarith
    interval_cases q
    · exact ⟨1, by omega⟩
    · omega
    · exact ⟨2, by omega⟩
    · omega
    · omega
    · omega
    · exact ⟨4, by omega⟩
  rcases hdvd4 with ⟨m, hm⟩
  apply h4ne1
  rw [hm, pow_mul, hgcd, one_pow]

/-- **Example 1 (`arXiv:2402.09757v1`, Section 3)**: over $GF(3^2) = \mathbb{F}_3[x]/\langle
x^2 + x + 2 \rangle$ with primitive root $\alpha$ satisfying $\alpha^2 + \alpha + 2 = 0$, the code
set $S = \{\psi(S_k) : 0 \le k \le 8\}$ forms a $(9, 9, 9)$-CCC. -/
theorem example1_ccc :
    IsCCC 9 9 (cccCodeSet 3 2 example1Alpha) := by
  simpa using
    theorem1_ccc 3 2 example1Field_card (isPrimitiveRoot_of_sq_add_self_add_two example1Alpha_spec)

/-- General form of Example 1 for any finite field $F$ of cardinality $3^2$ over $\mathbb{F}_3$
equipped with a root $\alpha$ of $\alpha^2 + \alpha + 2 = 0$. -/
theorem example1_ccc_of_root {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (hcard : Fintype.card F = 3 ^ 2) {α : F} (hα : α ^ 2 + α + 2 = 0) :
    IsCCC 9 9 (cccCodeSet 3 2 α) := by
  simpa using theorem1_ccc 3 2 hcard (isPrimitiveRoot_of_sq_add_self_add_two hα)

end Example1

end Papers.arxiv_2402_09757
