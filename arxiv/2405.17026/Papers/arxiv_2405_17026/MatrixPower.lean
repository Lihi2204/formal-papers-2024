module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Word maps, polynomial maps
and image ratios", arXiv:2405.17026 (v1), https://arxiv.org/abs/2405.17026v1. Original paper
copyright (c) 2024 Saikat Panja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2405_17026/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Power Maps on $2 \times 2$ General Linear Groups and Matrix Rings over Finite Fields

This module characterizes and counts the images of power maps $x \mapsto x^M$ on the general linear
group $\mathrm{GL}_2(\mathbb{F}_q)$ when $p \mid M$ and $\gcd(q^2 - 1, M) = 1$, establishes the
four-family $\mathrm{GL}_2(F)$-conjugacy classifications of both $\mathrm{GL}_2(F)$ and
$\mathrm{M}_2(F)$ over any field together with a concrete $\mathbb{F}_3$ example illustrating the
companion-matrix sign convention, and characterizes and counts the image of $2^a$-th power maps
($a \ge 1$) on the full $2 \times 2$ matrix ring $\mathrm{M}_2(\mathbb{F}_{2^r})$ in
characteristic $2$.

## Main declarations

- **Nilpotent $2 \times 2$ matrices of index $2$** (`Matrix`):
  - `Matrix.neZeroSqEqZeroFinTwoEquiv`, `Matrix.natCard_ne_zero_and_sq_eq_zero_fin_two`: explicit
    equivalence between nonzero square-zero $2 \times 2$ matrices over $F$ and
    $F^\times \oplus (F^\times \times F)$, giving count $q^2 - 1$ when $|F| = q$.
- **Power maps and conjugacy representatives on $\mathrm{GL}_2$** (`Matrix.GeneralLinearGroup`):
  - `Matrix.GeneralLinearGroup.isConj_fin_two_classification`,
    `Matrix.GeneralLinearGroup.paperCompanionZModThree_isConj_diagonal`: four-family conjugacy
    classification of $\mathrm{GL}_2(F)$ over any field and $\mathbb{F}_3$ companion-sign witness.
  - `Matrix.GeneralLinearGroup.isConj_jordan_iff_exists_scalar_add_ne_zero_sq_zero`,
    `Matrix.GeneralLinearGroup.pow_card_sq_sub_one_ne_one_fin_two_iff`: characterization of
    Jordan-block conjugacy via nonzero square-zero nilpotent parts, and equivalence with
    $g^{q^2 - 1} \ne 1$ over a finite field.
  - `Matrix.GeneralLinearGroup.mem_range_pow_fin_two_iff`,
    `Matrix.GeneralLinearGroup.notMem_range_pow_fin_two_iff_isConj_jordan`: when $p \mid M$ and
    $\gcd(q^2 - 1, M) = 1$, $g$ lies in the image of $x \mapsto x^M$ iff $g^{q^2 - 1} = 1$, and
    fails to lie in the image iff $g$ is conjugate to an upper-triangular Jordan block.
  - `Matrix.GeneralLinearGroup.powCardSqSubOneNeOneFinTwoEquiv`,
    `Matrix.GeneralLinearGroup.natCard_pow_card_sq_sub_one_ne_one_fin_two`,
    `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two`,
    `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two_factored`: equivalence and counts
    $(q - 1)(q^2 - 1)$ for the non-image and
    $(q^2 - 1)(q^2 - q) - (q - 1)(q^2 - 1) = (q^2 - 1)(q - 1)^2$ for the image of $x \mapsto x^M$.
- **Similarity classification and characteristic-$2$ power maps on $\mathrm{M}_2$** (`Matrix`):
  - `Matrix.exists_conj_fin_two_classification`,
    `Matrix.exists_conj_fin_two_classification_char_two`: four-family $\mathrm{GL}_2(F)$-similarity
    classification of $\mathrm{M}_2(F)$ over any field and its characteristic-$2$ specialization.
  - `Matrix.mem_range_pow_two_pow_fin_two_iff`,
    `Matrix.notMem_range_pow_two_pow_fin_two_iff_isConj_jordan`: over a finite field $F$ of
    characteristic $2$ ($a \ge 1$), $A \in \mathrm{M}_2(F)$ is a $2^a$-th power iff
    $\mathrm{tr}(A) \ne 0$ or $A$ is scalar, and is omitted iff $A$ is similar via
    $\mathrm{GL}_2(F)$ to $\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$.
  - `Matrix.natCard_range_pow_two_pow_fin_two`, `Matrix.natCard_range_sq_fin_two_zmod_two`: image
    cardinality $q^4 - q^3 + q$ on $\mathrm{M}_2(F)$ and value $10$ on $\mathrm{M}_2(\mathbb{F}_2)$.

## Source correspondence

- `sec-power-group.tex` (`\label{sec:finite-groups}`, lines 29–56):
  - Conjugacy class representatives of $\mathrm{GL}_2(q)$ (lines 33–47):
    `Matrix.GeneralLinearGroup.isConj_fin_two_classification`,
    `Matrix.GeneralLinearGroup.paperCompanionZModThree_isConj_diagonal`.
  - Non-survival of Jordan blocks under $\theta_M(g) = g^M$ and image size formula (lines 48–56):
    `Matrix.GeneralLinearGroup.isConj_jordan_iff_exists_scalar_add_ne_zero_sq_zero`,
    `Matrix.GeneralLinearGroup.pow_card_sq_sub_one_ne_one_fin_two_iff`,
    `Matrix.GeneralLinearGroup.mem_range_pow_fin_two_iff`,
    `Matrix.GeneralLinearGroup.notMem_range_pow_fin_two_iff_isConj_jordan`,
    `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two`,
    `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two_factored`.
- `sec-power-ring.tex` (`\label{sec:ratio-ring}`, lines 4–25):
  - Four-family $\mathrm{GL}_2$-conjugacy classification of $\mathrm{M}_2(2^r)$ (lines 5–19):
    `Matrix.exists_conj_fin_two_classification`,
    `Matrix.exists_conj_fin_two_classification_char_two`.
  - Omission of Jordan blocks from the image of $B \mapsto B^{2^a}$ on $\mathrm{M}_2(2^r)$ and image
    cardinality (lines 20–25):
    `Matrix.mem_range_pow_two_pow_fin_two_iff`,
    `Matrix.notMem_range_pow_two_pow_fin_two_iff_isConj_jordan`,
    `Matrix.natCard_range_pow_two_pow_fin_two`,
    `Matrix.natCard_range_sq_fin_two_zmod_two`.
-/

public section

open Polynomial

namespace Papers.arxiv_2405_17026

/-! ### Nonzero square-zero $2 \times 2$ matrices over a field -/

namespace Matrix

open _root_.Matrix

section NilpotentFinTwo

variable {F : Type*} [Field F]

private lemma trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero
    {N : Matrix (Fin 2) (Fin 2) F} (hN0 : N ≠ 0) (hN2 : N ^ 2 = 0) :
    N.trace = 0 ∧ N.det = 0 := by
  have hdet : N.det = 0 := mul_self_eq_zero.mp (by rw [← sq, ← det_pow, hN2, det_zero])
  have hch := sq_eq_trace_smul_sub_det_smul_one_fin_two N
  rw [hN2, hdet, zero_smul, sub_zero] at hch
  exact ⟨(smul_eq_zero.mp hch.symm).resolve_right hN0, hdet⟩

private lemma sq_eq_zero_of_trace_eq_zero_of_det_eq_zero {N : Matrix (Fin 2) (Fin 2) F}
    (htr : N.trace = 0) (hdet : N.det = 0) : N ^ 2 = 0 := by
  rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, htr, hdet, zero_smul, zero_smul, sub_zero]

private lemma det_scalar_add_fin_two (a : F) (N : Matrix (Fin 2) (Fin 2) F) :
    (Matrix.scalar (Fin 2) a + N).det = a * a + a * N.trace + N.det := by
  have h01 : Matrix.diagonal (fun _ : Fin 2 ↦ a) 0 1 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  have h10 : Matrix.diagonal (fun _ : Fin 2 ↦ a) 1 0 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  simp only [det_fin_two, trace_fin_two, Matrix.add_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, h01, h10, zero_add]
  ring

private lemma ne_zero_and_sq_eq_zero_inl_aux (u : Fˣ) :
    Matrix.of ![![(0 : F), 0], ![(u : F), 0]] ≠ 0 ∧
      Matrix.of ![![(0 : F), 0], ![(u : F), 0]] ^ 2 = 0 :=
  ⟨fun h ↦ u.ne_zero (by simpa using congr_fun₂ h 1 0),
    sq_eq_zero_of_trace_eq_zero_of_det_eq_zero (by simp [trace_fin_two_of])
      (by simp [det_fin_two_of])⟩

private lemma ne_zero_and_sq_eq_zero_inr_aux (p : Fˣ × F) :
    Matrix.of ![![p.2, (p.1 : F)], ![-(p.2 ^ 2) * ((p.1⁻¹ : Fˣ) : F), -p.2]] ≠ 0 ∧
      Matrix.of ![![p.2, (p.1 : F)], ![-(p.2 ^ 2) * ((p.1⁻¹ : Fˣ) : F), -p.2]] ^ 2 = 0 := by
  refine ⟨fun h ↦ p.1.ne_zero (by simpa using congr_fun₂ h 0 1),
    sq_eq_zero_of_trace_eq_zero_of_det_eq_zero (by simp [trace_fin_two_of]) ?_⟩
  rw [det_fin_two_of]
  linear_combination p.2 ^ 2 * Units.mul_inv p.1

private lemma diag_eq_zero_of_apply_zero_one_eq_zero
    {N : Matrix (Fin 2) (Fin 2) F} (hN0 : N ≠ 0) (hN2 : N ^ 2 = 0) (h01 : N 0 1 = 0) :
    N 0 0 = 0 ∧ N 1 1 = 0 := by
  obtain ⟨htr, hdet⟩ := trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero hN0 hN2
  rw [trace_fin_two] at htr; rw [det_fin_two, h01, zero_mul, sub_zero] at hdet
  have h00 : N 0 0 = 0 := mul_self_eq_zero.mp (by linear_combination N 0 0 * htr - hdet)
  exact ⟨h00, by linear_combination htr - h00⟩

private lemma entry_one_zero_ne_zero_of_apply_zero_one_eq_zero
    {N : Matrix (Fin 2) (Fin 2) F} (hN0 : N ≠ 0) (hN2 : N ^ 2 = 0) (h01 : N 0 1 = 0) :
    N 1 0 ≠ 0 := fun h10 ↦ hN0 <| by
  obtain ⟨h00, h11⟩ := diag_eq_zero_of_apply_zero_one_eq_zero hN0 hN2 h01
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

variable (F) in
/-- Explicit equivalence between nonzero square-zero $2 \times 2$ matrices over a field $F$ and
$F^\times \oplus (F^\times \times F)$, obtained by splitting on whether the upper-right entry
vanishes. -/
noncomputable def neZeroSqEqZeroFinTwoEquiv :
    {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0} ≃ Fˣ ⊕ (Fˣ × F) := by
  classical
  refine
    { toFun := fun N ↦
        if h01 : N.1 0 1 = 0 then
          Sum.inl (Units.mk0 (N.1 1 0)
            (entry_one_zero_ne_zero_of_apply_zero_one_eq_zero N.2.1 N.2.2 h01))
        else
          Sum.inr (Units.mk0 (N.1 0 1) h01, N.1 0 0)
      invFun := fun s ↦
        match s with
        | Sum.inl u => ⟨Matrix.of ![![0, 0], ![(u : F), 0]], ne_zero_and_sq_eq_zero_inl_aux u⟩
        | Sum.inr p =>
          ⟨Matrix.of ![![p.2, (p.1 : F)], ![-(p.2 ^ 2) * ((p.1⁻¹ : Fˣ) : F), -p.2]],
            ne_zero_and_sq_eq_zero_inr_aux p⟩
      left_inv := fun ⟨N, hN0, hN2⟩ ↦ ?_
      right_inv := fun s ↦ ?_ }
  · by_cases h01 : N 0 1 = 0
    · obtain ⟨h00, h11⟩ := diag_eq_zero_of_apply_zero_one_eq_zero hN0 hN2 h01
      simp only [h01, ↓reduceDIte, Units.val_mk0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]
    · obtain ⟨htr, hdet⟩ := trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero hN0 hN2
      rw [trace_fin_two] at htr; rw [det_fin_two] at hdet
      simp only [h01, ↓reduceDIte, Units.val_mk0]
      have h11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right htr
      have h10 : N 1 0 = -(N 0 0 ^ 2) * ((Units.mk0 (N 0 1) h01)⁻¹ : Fˣ) := by
        have hinv : N 0 1 * (((Units.mk0 (N 0 1) h01)⁻¹ : Fˣ) : F) = 1 :=
          Units.mul_inv (Units.mk0 (N 0 1) h01)
        rw [h11] at hdet
        linear_combination -(((Units.mk0 (N 0 1) h01)⁻¹ : Fˣ) : F) * hdet - N 1 0 * hinv
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
  · rcases s with u | ⟨u, a⟩ <;> simp [Units.ne_zero]

/-- On `Sum.inl u`, `(neZeroSqEqZeroFinTwoEquiv F).symm` produces the strictly lower-triangular
matrix with $(1, 0)$-entry $u$. -/
@[simp, grind =]
theorem coe_neZeroSqEqZeroFinTwoEquiv_symm_inl (u : Fˣ) :
    ((neZeroSqEqZeroFinTwoEquiv F).symm (Sum.inl u) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![0, 0], ![(u : F), 0]] := by
  simp [neZeroSqEqZeroFinTwoEquiv]

/-- On `Sum.inr (u, a)`, `(neZeroSqEqZeroFinTwoEquiv F).symm` produces the trace-zero,
determinant-zero matrix with upper row $(a, u)$. -/
@[simp, grind =]
theorem coe_neZeroSqEqZeroFinTwoEquiv_symm_inr (p : Fˣ × F) :
    ((neZeroSqEqZeroFinTwoEquiv F).symm (Sum.inr p) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![p.2, (p.1 : F)], ![-(p.2 ^ 2) * ((p.1⁻¹ : Fˣ) : F), -p.2]] := by
  simp [neZeroSqEqZeroFinTwoEquiv]

/-- Evaluation of `neZeroSqEqZeroFinTwoEquiv` when the upper-right entry vanishes. -/
theorem neZeroSqEqZeroFinTwoEquiv_of_eq_zero
    (N : {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0}) (h01 : N.1 0 1 = 0) :
    ∃ u : Fˣ, (u : F) = N.1 1 0 ∧ neZeroSqEqZeroFinTwoEquiv F N = Sum.inl u := by
  refine ⟨Units.mk0 (N.1 1 0)
    (entry_one_zero_ne_zero_of_apply_zero_one_eq_zero N.2.1 N.2.2 h01), rfl, ?_⟩
  simp [neZeroSqEqZeroFinTwoEquiv, h01]

/-- Evaluation of `neZeroSqEqZeroFinTwoEquiv` when the upper-right entry is nonzero. -/
theorem neZeroSqEqZeroFinTwoEquiv_of_ne_zero
    (N : {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0}) (h01 : N.1 0 1 ≠ 0) :
    neZeroSqEqZeroFinTwoEquiv F N = Sum.inr (Units.mk0 (N.1 0 1) h01, N.1 0 0) := by
  simp [neZeroSqEqZeroFinTwoEquiv, h01]

/-- Over a finite field $F$ of cardinality $q$, the number of nonzero $2 \times 2$ matrices $N$
satisfying $N^2 = 0$ is $(q - 1) + (q - 1) q = q^2 - 1$. -/
theorem natCard_ne_zero_and_sq_eq_zero_fin_two [Finite F] :
    Nat.card {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0} = Nat.card F ^ 2 - 1 := by
  rw [Nat.card_congr (neZeroSqEqZeroFinTwoEquiv F), Nat.card_sum, Nat.card_prod, Nat.card_units]
  have hq : 1 ≤ Nat.card F := Nat.succ_le_of_lt Nat.card_pos
  zify [hq, Nat.one_le_pow 2 (Nat.card F) Nat.card_pos]
  ring

end NilpotentFinTwo

end Matrix

/-! ### Power map image and conjugacy representatives on $\mathrm{GL}_2$ -/

namespace Matrix.GeneralLinearGroup

open _root_.Matrix _root_.Matrix.GeneralLinearGroup

section ConjugacyClassification

variable {F : Type*} [Field F]

/-- Every element of $\mathrm{GL}_2(F)$ over a field $F$ is conjugate in $\mathrm{GL}_2(F)$ to an
element whose underlying matrix has one of the four canonical shapes:
1. a scalar matrix $\mathrm{scalar}(c)$ ($c \in F^\times$),
2. a split diagonal matrix $\mathrm{diag}(c, d)$ ($c, d \in F^\times$, $c \ne d$),
3. an upper-triangular Jordan block $\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$
   ($c \in F^\times$),
4. a companion matrix $\begin{pmatrix} 0 & -\beta \\ 1 & \alpha \end{pmatrix}$ whose characteristic
   polynomial $X^2 - \alpha X + \beta$ is irreducible in $F[X]$. -/
theorem isConj_fin_two_classification (g : GL (Fin 2) F) :
    ∃ h : GL (Fin 2) F, IsConj g h ∧
      ((∃ c : Fˣ, h.1 = Matrix.scalar (Fin 2) (c : F)) ∨
        (∃ c d : Fˣ, c ≠ d ∧ h.1 = Matrix.diagonal ![(c : F), (d : F)]) ∨
        (∃ c : Fˣ, h.1 = Matrix.of ![![(c : F), 1], ![0, (c : F)]]) ∨
        (∃ α β : F, Irreducible (X ^ 2 - C α * X + C β : F[X]) ∧
          h.1 = Matrix.of ![![0, -β], ![1, α]])) := by
  by_cases hsc : (g : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2))
  · obtain ⟨a, ha⟩ := hsc
    have ha0 : a ≠ 0 := fun h0 ↦ g.det_ne_zero (by rw [← ha, h0, map_zero, Matrix.det_zero])
    exact ⟨g, IsConj.refl g, Or.inl ⟨Units.mk0 a ha0, ha.symm⟩⟩
  · set P : F[X] := X ^ 2 - C g.1.trace * X + C g.1.det with hPdef
    by_cases hroot : ∃ r : F, P.IsRoot r
    · obtain ⟨r₁, hr₁⟩ := hroot
      rw [Polynomial.IsRoot, hPdef, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_C,
        eval_X] at hr₁
      set r₂ : F := g.1.trace - r₁
      have htr : g.1.trace = r₁ + r₂ := by simp [r₂]
      have hdet : g.1.det = r₁ * r₂ := by dsimp only [r₂]; linear_combination hr₁
      obtain ⟨hr₁0, hr₂0⟩ := mul_ne_zero_iff.mp (hdet ▸ g.det_ne_zero)
      let c : Fˣ := Units.mk0 r₁ hr₁0
      let d : Fˣ := Units.mk0 r₂ hr₂0
      by_cases hcd : c = d
      · have hr12 : r₁ = r₂ := congr_arg Units.val hcd
        have htr' : g.1.trace = 2 * (c : F) := by
          change g.1.trace = 2 * r₁; rw [htr, ← hr12, two_mul]
        have hdet' : g.1.det = (c : F) * c := by change g.1.det = r₁ * r₁; rw [hdet, ← hr12]
        exact ⟨TauCeti.jordanGL c (1 : F),
          TauCeti.isConj_jordanGL_one_of_trace_of_det hsc htr' hdet',
          Or.inr (Or.inr (Or.inl ⟨c, TauCeti.coe_jordanGL c 1⟩))⟩
      · refine ⟨TauCeti.diagGL ![c, d], TauCeti.isConj_diagGL_of_trace_of_det hcd htr hdet,
          Or.inr (Or.inl ⟨c, d, hcd, ?_⟩)⟩
        rw [TauCeti.diagGL_coe]; congr 1; ext i; fin_cases i <;> rfl
    · push Not at hroot
      have hdeg : P.natDegree = 2 := by rw [hPdef]; compute_degree!
      have hirr : Irreducible P :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) hroot
      refine ⟨TauCeti.companionGL g.1.trace (Matrix.GeneralLinearGroup.det g),
        TauCeti.isConj_companionGL hsc,
        Or.inr (Or.inr (Or.inr ⟨g.1.trace, g.1.det, hirr, ?_⟩))⟩
      rw [TauCeti.coe_companionGL, TauCeti.companionFinTwo_def, val_det_apply]

/-- Over $\mathbb{F}_3$, the quadratic polynomial $X^2 - 0 \cdot X + 1 = X^2 + 1$ is irreducible,
yet the sign-flipped companion matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ lifts to an
element of $\mathrm{GL}_2(\mathbb{F}_3)$ that is conjugate to the split diagonal element
$\mathrm{diag}(1, 2)$. -/
theorem paperCompanionZModThree_isConj_diagonal :
    Irreducible (X ^ 2 - C (0 : ZMod 3) * X + C 1 : (ZMod 3)[X]) ∧
      ∃ g h : GL (Fin 2) (ZMod 3),
        g.1 = Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]] ∧
          h.1 = Matrix.diagonal ![(1 : ZMod 3), 2] ∧
          IsConj g h := by
  have hno_root : ∀ r : ZMod 3, r ^ 2 - (0 : ZMod 3) * r + 1 ≠ 0 := by decide
  have hinv : Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]] *
      Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let g : GL (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]],
      Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], hinv, hinv⟩
  let u₂ : (ZMod 3)ˣ := ⟨2, 2, rfl, rfl⟩
  let h : GL (Fin 2) (ZMod 3) := TauCeti.diagGL ![1, u₂]
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, g, h, rfl, ?_, ?_⟩
  · set P : (ZMod 3)[X] := X ^ 2 - C (0 : ZMod 3) * X + C 1 with hPdef
    have hdeg : P.natDegree = 2 := by rw [hPdef]; compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun r hr ↦ ?_
    rw [Polynomial.IsRoot, hPdef, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_C,
      eval_X] at hr
    exact hno_root r hr
  · rw [TauCeti.diagGL_coe]; congr 1; ext i; fin_cases i <;> rfl
  · refine TauCeti.isConj_diagGL_of_trace_of_det (a := 1) (b := u₂)
      (fun heq ↦ h12 (congr_arg Units.val heq)) ?_ ?_
    · change (Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]]).trace = (1 : ZMod 3) + 2
      rw [trace_fin_two_of]; rfl
    · change (Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]]).det = (1 : ZMod 3) * 2
      rw [det_fin_two_of]; rfl

end ConjugacyClassification

section PowerMapGL2

private lemma scalar_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] (a : R)
    {N : Matrix (Fin 2) (Fin 2) R} (hN2 : N ^ 2 = 0) (n : ℕ) :
    (Matrix.scalar (Fin 2) a + N) ^ (n + 1) =
      Matrix.scalar (Fin 2) (a ^ (n + 1)) + (n + 1 : ℕ) • (a ^ n • N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hscN : ∀ b : R, Matrix.scalar (Fin 2) b * N = b • N := fun b ↦ by
      ext i j; simp [Matrix.scalar_apply]
    have hNsc : ∀ b : R, N * Matrix.scalar (Fin 2) b = b • N := fun b ↦ by
      ext i j; simp [Matrix.scalar_apply, mul_comm]
    have hNN : N * N = 0 := by rwa [← sq]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, ← map_mul, ← pow_succ, hscN, smul_mul_assoc,
      smul_mul_assoc, hNsc, smul_mul_assoc, smul_mul_assoc, hNN, smul_zero, smul_zero, add_zero,
      smul_smul, ← pow_succ, add_assoc, ← succ_nsmul']

private lemma units_pow_card_sq_sub_one {F : Type*} [Field F] [Finite F] (c : Fˣ) :
    c ^ (Nat.card F ^ 2 - 1) = 1 := by
  have h1 : 1 ≤ Nat.card F := Nat.succ_le_of_lt Nat.card_pos
  have hfac : Nat.card F ^ 2 - 1 = (Nat.card F - 1) * (Nat.card F + 1) := by
    zify [h1, Nat.one_le_pow 2 (Nat.card F) Nat.card_pos]; ring
  have hord : c ^ (Nat.card F - 1) = 1 := by rw [← Nat.card_units]; exact pow_card_eq_one'
  rw [hfac, pow_mul, hord, one_pow]

private lemma cast_card_sq_sub_one_eq_neg_one (F : Type*) [Field F] [Finite F] :
    ((Nat.card F ^ 2 - 1 : ℕ) : F) = -1 := by
  let := Fintype.ofFinite F
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨r, -, hr⟩ := FiniteField.card F p
  have hq0 : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card, hr, Nat.cast_pow, CharP.cast_eq_zero, zero_pow r.ne_zero]
  have h1 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) Nat.card_pos
  rw [Nat.cast_sub h1, Nat.cast_pow, hq0, zero_pow two_ne_zero, zero_sub, Nat.cast_one]

/-- Over any field $F$, an element $g \in \mathrm{GL}_2(F)$ is conjugate in $\mathrm{GL}_2(F)$ to an
upper-triangular Jordan block $\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$ ($c \in F^\times$) if
and only if $g - \mathrm{scalar}(c)$ is nonzero and squares to zero for some $c \in F^\times$. -/
theorem isConj_jordan_iff_exists_scalar_add_ne_zero_sq_zero
    {F : Type*} [Field F] (g : GL (Fin 2) F) :
    (∃ (c : Fˣ) (h : GL (Fin 2) F),
        h.1 = Matrix.of ![![(c : F), 1], ![0, (c : F)]] ∧ IsConj g h) ↔
      ∃ c : Fˣ, (g.1 - Matrix.scalar (Fin 2) (c : F)) ≠ 0 ∧
        (g.1 - Matrix.scalar (Fin 2) (c : F)) ^ 2 = 0 := by
  constructor
  · rintro ⟨c, h, hh, hconj⟩
    obtain ⟨p, hp⟩ := isConj_iff.mp hconj.symm
    set J : Matrix (Fin 2) (Fin 2) F := h.1 - Matrix.scalar (Fin 2) (c : F)
    have hJ_eq : J = Matrix.of ![![0, 1], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, hh, Matrix.scalar_apply]
    have hJ0 : J ≠ 0 := fun h0 ↦ one_ne_zero (α := F)
      (by simpa [hJ_eq] using (congr_fun₂ h0 0 1).symm)
    have hJ2 : J ^ 2 = 0 := Matrix.sq_eq_zero_of_trace_eq_zero_of_det_eq_zero
      (by simp [hJ_eq, trace_fin_two_of]) (by simp [hJ_eq, det_fin_two_of])
    have hsub : g.1 - Matrix.scalar (Fin 2) (c : F) = p.1 * J * (p⁻¹).1 := by
      have hsc : p * scalar (Fin 2) c * p⁻¹ = scalar (Fin 2) c := by
        rw [(scalar_commute c p).symm, mul_assoc, mul_inv_cancel, mul_one]
      calc g.1 - Matrix.scalar (Fin 2) (c : F)
          = (p * h * p⁻¹).1 - (p * scalar (Fin 2) c * p⁻¹).1 := by rw [hp, hsc]; rfl
        _ = p.1 * J * (p⁻¹).1 := by simp [J, Units.val_mul, mul_sub, sub_mul]
    refine ⟨c, fun h0 ↦ hJ0 ?_, ?_⟩
    · calc J = (p⁻¹ * p).1 * J * (p⁻¹ * p).1 := by simp
        _ = (p⁻¹).1 * (p.1 * J * (p⁻¹).1) * p.1 := by simp [mul_assoc]
        _ = 0 := by rw [← hsub, h0, mul_zero, zero_mul]
    · calc (g.1 - Matrix.scalar (Fin 2) (c : F)) ^ 2
          = p.1 * J * ((p⁻¹ * p).1 * J) * (p⁻¹).1 := by
            rw [hsub, sq, Units.val_mul]; simp only [mul_assoc]
        _ = p.1 * J ^ 2 * (p⁻¹).1 := by simp [sq, mul_assoc]
        _ = 0 := by rw [hJ2, mul_zero, zero_mul]
  · rintro ⟨c, hN0, hN2⟩
    set N : Matrix (Fin 2) (Fin 2) F := g.1 - Matrix.scalar (Fin 2) (c : F)
    obtain ⟨htrN, hdetN⟩ := Matrix.trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero hN0 hN2
    have hgN : g.1 = Matrix.scalar (Fin 2) (c : F) + N := (add_sub_cancel _ _).symm
    have hsc : g.1 ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rintro ⟨d, hd⟩
      have hNsc : Matrix.scalar (Fin 2) (d - c) = N := by rw [map_sub, hd]
      have hdc : (d - c) * (d - c) = 0 := by simpa [← hNsc, Matrix.scalar_apply] using hdetN
      exact hN0 (by rw [← hNsc, mul_self_eq_zero.mp hdc, map_zero])
    have htr : g.1.trace = 2 * (c : F) := by
      rw [hgN, trace_add, htrN, add_zero, Matrix.scalar_apply, trace_diagonal, Fin.sum_univ_two,
        two_mul]
    have hdet : g.1.det = (c : F) * c := by
      rw [hgN, Matrix.det_scalar_add_fin_two, htrN, hdetN]; ring
    exact ⟨c, TauCeti.jordanGL c (1 : F), TauCeti.coe_jordanGL c 1,
      TauCeti.isConj_jordanGL_one_of_trace_of_det hsc htr hdet⟩

/-- Over a finite field $F$ of cardinality $q$, an element $g \in \mathrm{GL}_2(F)$ satisfies
$g^{q^2 - 1} \ne 1$ if and only if $g$ decomposes as $\mathrm{scalar}(c) + N$ for some unit
$c \in F^\times$ and some nonzero square-zero matrix $N \in \mathrm{M}_2(F)$. -/
theorem pow_card_sq_sub_one_ne_one_fin_two_iff
    {F : Type*} [Field F] [Finite F] (g : GL (Fin 2) F) :
    g ^ (Nat.card F ^ 2 - 1) ≠ 1 ↔
      ∃ c : Fˣ, (g.1 - Matrix.scalar (Fin 2) (c : F)) ≠ 0 ∧
        (g.1 - Matrix.scalar (Fin 2) (c : F)) ^ 2 = 0 := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq4 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have hm2 : 2 ≤ Nat.card F ^ 2 - 1 := by omega
  constructor
  · contrapose!
    intro hall
    obtain ⟨h, hgh, hcases⟩ := isConj_fin_two_classification g
    obtain ⟨x, hx⟩ := isConj_iff.mp hgh.symm
    suffices hh1 : h ^ (Nat.card F ^ 2 - 1) = 1 by
      rw [← hx, conj_pow, hh1, mul_one, mul_inv_cancel]
    rcases hcases with ⟨c, hc⟩ | ⟨c, d, -, hcd⟩ | ⟨c, hc⟩ | ⟨α, β, hirr, hcomp⟩
    · have hh : h = scalar (Fin 2) c := Units.ext hc
      rw [hh, ← map_pow, units_pow_card_sq_sub_one, map_one]
    · have hh : h = TauCeti.diagGL ![c, d] := Units.ext
        (hcd.trans (by rw [TauCeti.diagGL_coe]; congr 1; ext i; fin_cases i <;> rfl))
      rw [hh, ← map_pow]
      convert map_one TauCeti.diagGL
      ext i; fin_cases i <;> exact congr_arg Units.val (units_pow_card_sq_sub_one _)
    · obtain ⟨c', h1, h2⟩ :=
        (isConj_jordan_iff_exists_scalar_add_ne_zero_sq_zero g).mp ⟨c, h, hc, hgh⟩
      exact absurd h2 (hall c' h1)
    · set A : Matrix (Fin 2) (Fin 2) F := h.1
      have htr : A.trace = α := by simp [A, hcomp, trace_fin_two_of]
      have hdet : A.det = β := by simp [A, hcomp, det_fin_two_of]
      set P : F[X] := X ^ 2 - C α * X + C β with hPdef
      have hPA : aeval A P = 0 := by
        rw [hPdef, ← htr, ← hdet, map_add, map_sub, map_pow, map_mul, aeval_C, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          sq_eq_trace_smul_sub_det_smul_one_fin_two]
        abel
      have hdeg : P.natDegree = 2 := by rw [hPdef]; compute_degree!
      have hmonic : P.Monic := by rw [hPdef]; monicity!
      have : Fact (Irreducible P) := ⟨hirr⟩
      let pb := AdjoinRoot.powerBasis hmonic.ne_zero
      have hcardE : Nat.card (AdjoinRoot P) = Nat.card F ^ 2 := by
        rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
          AdjoinRoot.powerBasis_dim, hdeg]
      have : Finite (AdjoinRoot P) := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
      have hr0 : AdjoinRoot.root P ≠ 0 := by
        intro h0
        have hev : aeval (AdjoinRoot.root P) (X ^ 2 - C α * X + C β) = 0 := by
          rw [← hPdef, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        rw [map_add, map_sub, map_pow, map_mul, aeval_C, aeval_C, aeval_X, h0,
          zero_pow two_ne_zero, mul_zero, sub_zero, zero_add] at hev
        exact h.det_ne_zero (hdet ▸ (algebraMap F (AdjoinRoot P)).injective
          (hev.trans (map_zero _).symm))
      let u : (AdjoinRoot P)ˣ := Units.mk0 (AdjoinRoot.root P) hr0
      have hupow : u ^ (Nat.card F ^ 2 - 1) = 1 := by
        rw [← hcardE, ← Nat.card_units]; exact pow_card_eq_one'
      have hrpow : AdjoinRoot.root P ^ (Nat.card F ^ 2 - 1) = 1 := by
        simpa [u] using congr_arg Units.val hupow
      have hmk0 : AdjoinRoot.mk P (X ^ (Nat.card F ^ 2 - 1) - 1) = 0 := by
        rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, hrpow, sub_self]
      obtain ⟨Q, hQ⟩ := AdjoinRoot.mk_eq_zero.mp hmk0
      exact Units.ext (sub_eq_zero.mp (by simpa [hPA] using congr_arg (aeval A) hQ))
  · rintro ⟨c, hN0, hN2⟩ hpow1
    set N : Matrix (Fin 2) (Fin 2) F := g.1 - Matrix.scalar (Fin 2) (c : F)
    have hgN : g.1 = Matrix.scalar (Fin 2) (c : F) + N := by simp [N]
    have hval1 : g.1 ^ (Nat.card F ^ 2 - 1) = 1 := congr_arg Units.val hpow1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.card F ^ 2 - 1 = k + 1 := ⟨Nat.card F ^ 2 - 2, by omega⟩
    rw [hgN, hk, scalar_add_pow_of_sq_eq_zero (c : F) hN2 k, ← hk] at hval1
    have hsc1 : Matrix.scalar (Fin 2) ((c : F) ^ (Nat.card F ^ 2 - 1)) = 1 := by
      have hc1 : (c : F) ^ (Nat.card F ^ 2 - 1) = 1 := by
        simpa using congr_arg Units.val (units_pow_card_sq_sub_one c)
      rw [hc1, map_one]
    rw [hsc1] at hval1
    have hterm0 : (Nat.card F ^ 2 - 1 : ℕ) • ((c : F) ^ k • N) = 0 :=
      add_left_cancel (hval1.trans (add_zero 1).symm)
    rw [← Nat.cast_smul_eq_nsmul F, cast_card_sq_sub_one_eq_neg_one F, smul_smul] at hterm0
    have hcoef : (-1 : F) * (c : F) ^ k ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero k c.ne_zero)
    exact hN0 ((smul_eq_zero.mp hterm0).resolve_left hcoef)

/-- Over a finite field $F$ of characteristic $p$ and cardinality $q$, if $p \mid M$ and
$\gcd(q^2 - 1, M) = 1$, then $g \in \mathrm{GL}_2(F)$ lies in the image of the power map
$x \mapsto x^M$ if and only if $g^{q^2 - 1} = 1$. -/
theorem mem_range_pow_fin_two_iff
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {M : ℕ}
    (hpM : p ∣ M) (hcop : Nat.Coprime (Nat.card F ^ 2 - 1) M) (g : GL (Fin 2) F) :
    g ∈ Set.range (fun x : GL (Fin 2) F ↦ x ^ M) ↔ g ^ (Nat.card F ^ 2 - 1) = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    dsimp only
    by_cases hx : x ^ (Nat.card F ^ 2 - 1) = 1
    · rw [pow_right_comm, hx, one_pow]
    · obtain ⟨c, -, hN2⟩ := (pow_card_sq_sub_one_ne_one_fin_two_iff x).mp hx
      set N : Matrix (Fin 2) (Fin 2) F := x.1 - Matrix.scalar (Fin 2) (c : F)
      have hxN : x.1 = Matrix.scalar (Fin 2) (c : F) + N := by simp [N]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
      have hxp_val : (x ^ p).1 = Matrix.scalar (Fin 2) ((c : F) ^ p) := by
        rw [Units.val_pow_eq_pow_val, hxN, hk, scalar_add_pow_of_sq_eq_zero (c : F) hN2 k, ← hk,
          ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul, add_zero]
      have hxp : x ^ p = scalar (Fin 2) (c ^ p) :=
        Units.ext (by rw [hxp_val, coe_scalar, Units.val_pow_eq_pow_val])
      obtain ⟨m, rfl⟩ := hpM
      rw [pow_mul, hxp, ← map_pow, ← map_pow, units_pow_card_sq_sub_one, map_one]
  · intro hg
    set n : ℕ := Nat.card F ^ 2 - 1
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hq4 : 4 ≤ Nat.card F ^ 2 := by nlinarith
    have : Fact (1 < n) := ⟨by dsimp only [n]; omega⟩
    let u : ℕ := (((ZMod.unitOfCoprime M hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n).val
    have huM_zmod : ((u * M : ℕ) : ZMod n) = 1 := by
      dsimp only [u]
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M hcop.symm,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have huM_mod : u * M % n = 1 := by
      simpa only [ZMod.val_natCast, ZMod.val_one] using congr_arg ZMod.val huM_zmod
    have huM_eq : u * M = n * (u * M / n) + 1 := by have := Nat.div_add_mod (u * M) n; omega
    exact ⟨g ^ u, by dsimp only; rw [← pow_mul, huM_eq, pow_add, pow_mul, hg, one_pow, one_mul,
      pow_one]⟩

/-- Over a finite field $F$ of characteristic $p$ and cardinality $q$, if $p \mid M$ and
$\gcd(q^2 - 1, M) = 1$, then $g \in \mathrm{GL}_2(F)$ fails to lie in the image of $x \mapsto x^M$
if and only if $g$ is conjugate in $\mathrm{GL}_2(F)$ to an upper-triangular Jordan block
$\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$ ($c \in F^\times$). -/
theorem notMem_range_pow_fin_two_iff_isConj_jordan
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {M : ℕ}
    (hpM : p ∣ M) (hcop : Nat.Coprime (Nat.card F ^ 2 - 1) M) (g : GL (Fin 2) F) :
    g ∉ Set.range (fun x : GL (Fin 2) F ↦ x ^ M) ↔
      ∃ (c : Fˣ) (h : GL (Fin 2) F),
        h.1 = Matrix.of ![![(c : F), 1], ![0, (c : F)]] ∧ IsConj g h := by
  rw [mem_range_pow_fin_two_iff hpM hcop, ← Ne, pow_card_sq_sub_one_ne_one_fin_two_iff,
    isConj_jordan_iff_exists_scalar_add_ne_zero_sq_zero]

private def scalarAddNilpotentUnit {F : Type*} [Field F] (c : Fˣ)
    {N : Matrix (Fin 2) (Fin 2) F} (hN2 : N ^ 2 = 0) : GL (Fin 2) F :=
  have hmul : (Matrix.scalar (Fin 2) (c : F) + N) *
      (Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) - ((c⁻¹ : Fˣ) : F) ^ 2 • N) = 1 := by
    have hNN : N * N = 0 := by rwa [← sq]
    have hcinv : (c : F) * ((c⁻¹ : Fˣ) : F) = 1 := Units.mul_inv c
    have hsc1 : Matrix.scalar (Fin 2) (c : F) * N = (c : F) • N := by
      ext i j; simp [Matrix.scalar_apply]
    have hsc2 : N * Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) = ((c⁻¹ : Fˣ) : F) • N := by
      ext i j; simp [Matrix.scalar_apply, mul_comm]
    rw [add_mul, mul_sub, mul_sub, ← map_mul, hcinv, map_one, mul_smul_comm, hsc1, smul_smul,
      hsc2, mul_smul_comm, hNN, smul_zero, sub_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((c⁻¹ : Fˣ) : F) * N i j * hcinv
  have hcomm : Commute (Matrix.scalar (Fin 2) (c : F) + N)
      (Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) - ((c⁻¹ : Fˣ) : F) ^ 2 • N) :=
    (Matrix.scalar_commute (c : F) (Commute.all _) _).add_left
      ((Matrix.scalar_commute ((c⁻¹ : Fˣ) : F) (Commute.all _) N).symm.sub_right
        ((Commute.refl N).smul_right _))
  ⟨Matrix.scalar (Fin 2) (c : F) + N,
    Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) - ((c⁻¹ : Fˣ) : F) ^ 2 • N,
    hmul, hcomm.symm.eq.trans hmul⟩

private lemma scalarAddNilpotentUnit_val {F : Type*} [Field F] (c : Fˣ)
    {N : Matrix (Fin 2) (Fin 2) F} (hN2 : N ^ 2 = 0) :
    (scalarAddNilpotentUnit c hN2).1 = Matrix.scalar (Fin 2) (c : F) + N :=
  rfl

private def powCardSqSubOneNeOneFinTwoInvFun {F : Type*} [Field F] [Finite F]
    (p : Fˣ × {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0}) :
    {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} :=
  ⟨scalarAddNilpotentUnit p.1 p.2.2.2,
    (pow_card_sq_sub_one_ne_one_fin_two_iff (scalarAddNilpotentUnit p.1 p.2.2.2)).mpr
      ⟨p.1, by
        rw [scalarAddNilpotentUnit_val, add_sub_cancel_left]
        exact p.2.2⟩⟩

/-- Over a finite field $F$ of cardinality $q$, the set of elements $g \in \mathrm{GL}_2(F)$ with
$g^{q^2 - 1} \ne 1$ is in bijection with pairs $(c, N)$ consisting of a unit $c \in F^\times$ and a
nonzero square-zero matrix $N \in \mathrm{M}_2(F)$. -/
noncomputable def powCardSqSubOneNeOneFinTwoEquiv (F : Type*) [Field F] [Finite F] :
    {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} ≃
      Fˣ × {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0} :=
  (Equiv.ofBijective (powCardSqSubOneNeOneFinTwoInvFun (F := F))
    ⟨by
      rintro ⟨c₁, N₁, hN₁0, hN₁2⟩ ⟨c₂, N₂, hN₂0, hN₂2⟩ heq
      have hmat : Matrix.scalar (Fin 2) (c₁ : F) + N₁ = Matrix.scalar (Fin 2) (c₂ : F) + N₂ :=
        congr_arg (fun x : {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} ↦ x.1.1) heq
      obtain ⟨-, hdet₁⟩ :=
        Matrix.trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero hN₁0 hN₁2
      obtain ⟨htr₂, hdet₂⟩ :=
        Matrix.trace_eq_zero_and_det_eq_zero_of_ne_zero_of_sq_eq_zero hN₂0 hN₂2
      have hN₁_eq : N₁ = Matrix.scalar (Fin 2) ((c₂ : F) - (c₁ : F)) + N₂ := by
        calc N₁ = Matrix.scalar (Fin 2) (c₁ : F) + N₁ - Matrix.scalar (Fin 2) (c₁ : F) :=
              (add_sub_cancel_left _ _).symm
          _ = Matrix.scalar (Fin 2) ((c₂ : F) - (c₁ : F)) + N₂ := by rw [hmat, map_sub]; abel
      have hδ2 : ((c₂ : F) - (c₁ : F)) * ((c₂ : F) - (c₁ : F)) = 0 := by
        rw [hN₁_eq, Matrix.det_scalar_add_fin_two, htr₂, hdet₂] at hdet₁
        linear_combination hdet₁
      have hc : c₁ = c₂ := Units.ext (sub_eq_zero.mp (mul_self_eq_zero.mp hδ2)).symm
      subst hc
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hmat)),
    fun ⟨g, hg⟩ ↦ by
      obtain ⟨c, hN0, hN2⟩ := (pow_card_sq_sub_one_ne_one_fin_two_iff g).mp hg
      refine ⟨(c, ⟨g.1 - Matrix.scalar (Fin 2) (c : F), hN0, hN2⟩), Subtype.ext (Units.ext ?_)⟩
      change Matrix.scalar (Fin 2) (c : F) + (g.1 - Matrix.scalar (Fin 2) (c : F)) = g.1
      exact add_sub_cancel _ _⟩).symm

/-- Underlying matrix of `(powCardSqSubOneNeOneFinTwoEquiv F).symm (c, N)`. -/
@[simp, grind =]
theorem coe_powCardSqSubOneNeOneFinTwoEquiv_symm {F : Type*} [Field F] [Finite F]
    (p : Fˣ × {N : Matrix (Fin 2) (Fin 2) F // N ≠ 0 ∧ N ^ 2 = 0}) :
    (((powCardSqSubOneNeOneFinTwoEquiv F).symm p :
        {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1}).1 : Matrix (Fin 2) (Fin 2) F) =
      Matrix.scalar (Fin 2) (p.1 : F) + p.2.1 := by
  rw [powCardSqSubOneNeOneFinTwoEquiv, Equiv.symm_symm]
  rfl

/-- Additive scalar-plus-nilpotent decomposition recovered by `powCardSqSubOneNeOneFinTwoEquiv`. -/
@[grind =]
theorem scalar_add_powCardSqSubOneNeOneFinTwoEquiv {F : Type*} [Field F] [Finite F]
    (g : {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1}) :
    Matrix.scalar (Fin 2) ((powCardSqSubOneNeOneFinTwoEquiv F g).1 : F) +
      (powCardSqSubOneNeOneFinTwoEquiv F g).2.1 = g.1.1 := by
  simpa only [coe_powCardSqSubOneNeOneFinTwoEquiv_symm] using
    congr_arg (fun x : {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} ↦ x.1.1)
      ((powCardSqSubOneNeOneFinTwoEquiv F).symm_apply_apply g)

/-- Over a finite field $F$ of cardinality $q$, the number of elements $g \in \mathrm{GL}_2(F)$
satisfying $g^{q^2 - 1} \ne 1$ is $(q - 1)(q^2 - 1)$. -/
theorem natCard_pow_card_sq_sub_one_ne_one_fin_two (F : Type*) [Field F] [Finite F] :
    Nat.card {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} =
      (Nat.card F - 1) * (Nat.card F ^ 2 - 1) := by
  rw [Nat.card_congr (powCardSqSubOneNeOneFinTwoEquiv F), Nat.card_prod, Nat.card_units,
    Matrix.natCard_ne_zero_and_sq_eq_zero_fin_two]

/-- Over a finite field $F$ of characteristic $p$ and cardinality $q$, if $p \mid M$ and
$\gcd(q^2 - 1, M) = 1$, then the image of the power map $g \mapsto g^M$ on $\mathrm{GL}_2(F)$ has
cardinality $(q^2 - 1)(q^2 - q) - (q - 1)(q^2 - 1)$. -/
theorem natCard_range_pow_fin_two
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {M : ℕ}
    (hpM : p ∣ M) (hcop : Nat.Coprime (Nat.card F ^ 2 - 1) M) :
    Nat.card (Set.range fun g : GL (Fin 2) F ↦ g ^ M) =
      (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) -
        (Nat.card F - 1) * (Nat.card F ^ 2 - 1) := by
  classical
  have hrange : (Set.range fun g : GL (Fin 2) F ↦ g ^ M) =
      {g : GL (Fin 2) F | g ^ (Nat.card F ^ 2 - 1) = 1} := by
    ext g
    exact mem_range_pow_fin_two_iff hpM hcop g
  rw [hrange]
  have hsum : Nat.card {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) = 1} +
      Nat.card {g : GL (Fin 2) F // g ^ (Nat.card F ^ 2 - 1) ≠ 1} =
      Nat.card (GL (Fin 2) F) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun g : GL (Fin 2) F ↦ g ^ (Nat.card F ^ 2 - 1) = 1)
  have hGL : Nat.card (GL (Fin 2) F) =
      (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
    rw [TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul F, Nat.mul_sub_left_distrib, sq, mul_one]
  rw [natCard_pow_card_sq_sub_one_ne_one_fin_two F, hGL] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- Factored form of `Matrix.GeneralLinearGroup.natCard_range_pow_fin_two`: under $p \mid M$ and
$\gcd(q^2 - 1, M) = 1$, the image of $g \mapsto g^M$ on $\mathrm{GL}_2(F)$ has cardinality
$(q^2 - 1)(q - 1)^2$. -/
theorem natCard_range_pow_fin_two_factored
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {M : ℕ}
    (hpM : p ∣ M) (hcop : Nat.Coprime (Nat.card F ^ 2 - 1) M) :
    Nat.card (Set.range fun g : GL (Fin 2) F ↦ g ^ M) =
      (Nat.card F ^ 2 - 1) * (Nat.card F - 1) ^ 2 := by
  rw [natCard_range_pow_fin_two hpM hcop]
  have hsub : Nat.card F ^ 2 - Nat.card F = Nat.card F * (Nat.card F - 1) := by
    rw [Nat.mul_sub_left_distrib, sq, mul_one]
  rw [hsub, mul_comm (Nat.card F - 1) (Nat.card F ^ 2 - 1), ← Nat.mul_sub_left_distrib]
  congr 1
  nth_rw 2 [← one_mul (Nat.card F - 1)]
  rw [← Nat.sub_mul, ← sq]

end PowerMapGL2

end Matrix.GeneralLinearGroup

/-! ### Similarity classification and characteristic-$2$ power maps on $\mathrm{M}_2$ -/

namespace Matrix

open _root_.Matrix

section SimilarityClassification

variable {F : Type*} [Field F]

private lemma exists_conj_eq_of_notMem_range_scalar {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) (hB : B ∉ Set.range (Matrix.scalar (Fin 2)))
    (htr : A.trace = B.trace) (hdet : A.det = B.det) :
    ∃ P : GL (Fin 2) F, P.1 * A * P.inv = B := by
  obtain ⟨Q₁, hQ₁, hAQ₁⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hA
  obtain ⟨Q₂, hQ₂, hBQ₂⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hB
  let g₁ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Q₁ hQ₁
  let g₂ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Q₂ hQ₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  calc (g₂ * g₁⁻¹).1 * A * (g₂ * g₁⁻¹).inv
      = g₂.1 * g₁.inv * (A * g₁.1) * g₂.inv := by
        change (g₂.1 * g₁.inv) * A * (g₁ * g₂⁻¹).1 = _
        simp only [Units.val_mul, mul_assoc]; rfl
    _ = g₂.1 * g₁.inv * (g₁.1 * TauCeti.companionFinTwo B.trace B.det) * g₂.inv := by
        change g₂.1 * g₁.inv * (A * Q₁) * g₂.inv = _
        rw [hAQ₁, htr, hdet]; rfl
    _ = g₂.1 * TauCeti.companionFinTwo B.trace B.det * g₂.inv := by
        rw [mul_assoc g₂.1, ← mul_assoc g₁.inv, g₁.inv_val, one_mul]
    _ = B := by
        change Q₂ * TauCeti.companionFinTwo B.trace B.det * g₂.inv = B
        rw [← hBQ₂, mul_assoc]; change B * (g₂.1 * g₂.inv) = B; rw [g₂.val_inv, mul_one]

/-- Every $2 \times 2$ matrix $A \in \mathrm{M}_2(F)$ over a field $F$ is similar via
$\mathrm{GL}_2(F)$ to a matrix in one of the four canonical families:
1. a scalar matrix $\mathrm{scalar}(c)$ ($c \in F$),
2. a split diagonal matrix $\mathrm{diag}(c, d)$ ($c, d \in F$, $c \ne d$),
3. an upper-triangular Jordan block $\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$ ($c \in F$),
4. a companion matrix $\begin{pmatrix} 0 & -\beta \\ 1 & \alpha \end{pmatrix}$ whose characteristic
   polynomial $X^2 - \alpha X + \beta$ is irreducible in $F[X]$. -/
theorem exists_conj_fin_two_classification (A : Matrix (Fin 2) (Fin 2) F) :
    ∃ (P : GL (Fin 2) F) (B : Matrix (Fin 2) (Fin 2) F), P.1 * A * P.inv = B ∧
      ((∃ c : F, B = Matrix.scalar (Fin 2) c) ∨
        (∃ c d : F, c ≠ d ∧ B = Matrix.diagonal ![c, d]) ∨
        (∃ c : F, B = Matrix.of ![![c, 1], ![0, c]]) ∨
        (∃ α β : F, Irreducible (X ^ 2 - C α * X + C β : F[X]) ∧
          B = Matrix.of ![![0, -β], ![1, α]])) := by
  by_cases hsc : A ∈ Set.range (Matrix.scalar (Fin 2))
  · obtain ⟨c, hc⟩ := hsc
    exact ⟨1, A, by simp, Or.inl ⟨c, hc.symm⟩⟩
  · set q : F[X] := X ^ 2 - C A.trace * X + C A.det with hqdef
    by_cases hroot : ∃ r : F, q.IsRoot r
    · obtain ⟨r₁, hr₁⟩ := hroot
      rw [Polynomial.IsRoot, hqdef, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_C,
        eval_X] at hr₁
      set r₂ : F := A.trace - r₁
      have htr : A.trace = r₁ + r₂ := by simp [r₂]
      have hdet : A.det = r₁ * r₂ := by dsimp only [r₂]; linear_combination hr₁
      by_cases hr : r₁ = r₂
      · set B : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![r₁, 1], ![0, r₁]]
        have hB : B ∉ Set.range (Matrix.scalar (Fin 2)) := by
          rw [TauCeti.mem_range_scalar_fin_two_iff]; simp [B]
        obtain ⟨P, hP⟩ := exists_conj_eq_of_notMem_range_scalar hsc hB
          (by rw [htr, ← hr]; simp [B, trace_fin_two_of])
          (by rw [hdet, ← hr]; simp [B, det_fin_two_of])
        exact ⟨P, B, hP, Or.inr (Or.inr (Or.inl ⟨r₁, rfl⟩))⟩
      · set B : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![r₁, r₂]
        have hB : B ∉ Set.range (Matrix.scalar (Fin 2)) := by
          rw [TauCeti.mem_range_scalar_fin_two_iff]; simp [B, hr]
        obtain ⟨P, hP⟩ := exists_conj_eq_of_notMem_range_scalar hsc hB
          (by rw [htr]; simp [B, trace_diagonal, Fin.sum_univ_two])
          (by rw [hdet]; simp [B, det_diagonal, Fin.prod_univ_two])
        exact ⟨P, B, hP, Or.inr (Or.inl ⟨r₁, r₂, hr, rfl⟩)⟩
    · push Not at hroot
      have hdeg : q.natDegree = 2 := by rw [hqdef]; compute_degree!
      have hirr : Irreducible q :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) hroot
      obtain ⟨P, hP⟩ := exists_conj_eq_of_notMem_range_scalar hsc
        (TauCeti.companionFinTwo_notMem_range_scalar A.trace A.det)
        (TauCeti.trace_companionFinTwo A.trace A.det).symm
        (TauCeti.det_companionFinTwo A.trace A.det).symm
      exact ⟨P, TauCeti.companionFinTwo A.trace A.det, hP,
        Or.inr (Or.inr (Or.inr ⟨A.trace, A.det, hirr, TauCeti.companionFinTwo_def _ _⟩))⟩

end SimilarityClassification

section CharTwoHelpers

variable {F : Type*} [Field F] [CharP F 2]

/-- Over a field $F$ of characteristic $2$, negation is the identity, so the companion
representative $\begin{pmatrix} 0 & -\beta \\ 1 & \alpha \end{pmatrix}$ of
`Matrix.exists_conj_fin_two_classification` may equivalently be written as
$\begin{pmatrix} 0 & \beta \\ 1 & -\alpha \end{pmatrix}$. -/
theorem exists_conj_fin_two_classification_char_two (A : Matrix (Fin 2) (Fin 2) F) :
    ∃ (P : GL (Fin 2) F) (B : Matrix (Fin 2) (Fin 2) F), P.1 * A * P.inv = B ∧
      ((∃ c : F, B = Matrix.scalar (Fin 2) c) ∨
        (∃ c d : F, c ≠ d ∧ B = Matrix.diagonal ![c, d]) ∨
        (∃ c : F, B = Matrix.of ![![c, 1], ![0, c]]) ∨
        (∃ α β : F, Irreducible (X ^ 2 - C α * X + C β : F[X]) ∧
          B = Matrix.of ![![0, β], ![1, -α]])) := by
  obtain ⟨P, B, hP, h1 | h2 | h3 | ⟨α, β, hirr, hB⟩⟩ := exists_conj_fin_two_classification A
  · exact ⟨P, B, hP, Or.inl h1⟩
  · exact ⟨P, B, hP, Or.inr (Or.inl h2)⟩
  · exact ⟨P, B, hP, Or.inr (Or.inr (Or.inl h3))⟩
  · exact ⟨P, B, hP, Or.inr (Or.inr (Or.inr ⟨α, β, hirr, by simpa [CharTwo.neg_eq] using hB⟩))⟩

private lemma sq_eq_trace_smul_add_scalar_det_fin_two (B : Matrix (Fin 2) (Fin 2) F) :
    B ^ 2 = B.trace • B + Matrix.scalar (Fin 2) B.det := by
  rw [sq_eq_trace_smul_sub_det_smul_one_fin_two]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, CharTwo.sub_eq_add]

private lemma trace_scalar_fin_two_eq_zero (c : F) :
    (Matrix.scalar (Fin 2) c).trace = 0 := by
  rw [Matrix.scalar_apply, trace_diagonal, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

private lemma trace_sq_fin_two_char_two (B : Matrix (Fin 2) (Fin 2) F) :
    (B ^ 2).trace = B.trace ^ 2 := by
  rw [sq_eq_trace_smul_add_scalar_det_fin_two, trace_add, trace_smul, smul_eq_mul, ← sq,
    trace_scalar_fin_two_eq_zero, add_zero]

private lemma sq_inj_char_two {x y : F} (h : x ^ 2 = y ^ 2) : x = y := by
  have hadd : (x + y) * (x + y) = 0 := by
    rw [← sq, add_pow_char, h, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hadd)

end CharTwoHelpers

section CharTwoMatrixPower

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

/-- Over a finite field $F$ of characteristic $2$, for any integer $a \ge 1$, a $2 \times 2$ matrix
$A \in \mathrm{M}_2(F)$ lies in the image of $B \mapsto B^{2^a}$ if and only if
$\mathrm{tr}(A) \ne 0$ or $A$ is a scalar matrix. -/
theorem mem_range_pow_two_pow_fin_two_iff {a : ℕ} (ha : 1 ≤ a) (A : Matrix (Fin 2) (Fin 2) F) :
    A ∈ Set.range (fun B : Matrix (Fin 2) (Fin 2) F ↦ B ^ (2 ^ a)) ↔
      A.trace ≠ 0 ∨ ∃ c : F, A = Matrix.scalar (Fin 2) c := by
  constructor
  · rintro ⟨B, rfl⟩
    dsimp only
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ, pow_mul]
    set C : Matrix (Fin 2) (Fin 2) F := B ^ (2 ^ k)
    by_cases hC : C.trace = 0
    · exact Or.inr ⟨C.det, by
        rw [sq_eq_trace_smul_add_scalar_det_fin_two, hC, zero_smul, zero_add]⟩
    · exact Or.inl (by rw [trace_sq_fin_two_char_two]; exact pow_ne_zero 2 hC)
  · rintro (htr | ⟨c, rfl⟩)
    · let φ : F × F → Matrix (Fin 2) (Fin 2) F := fun p ↦ Matrix.scalar (Fin 2) p.1 + p.2 • A
      let step : F × F → F × F := fun p ↦ (p.1 ^ 2 + A.det * p.2 ^ 2, A.trace * p.2 ^ 2)
      have hφ_sq : ∀ p : F × F, φ p ^ 2 = φ (step p) := fun ⟨x, y⟩ ↦ by
        have hcomm : Commute (Matrix.scalar (Fin 2) x) (y • A) :=
          Matrix.scalar_commute x (fun _ ↦ mul_comm _ _) (y • A)
        have h2 : (2 : Matrix (Fin 2) (Fin 2) F) = 0 := by
          rw [← one_add_one_eq_two (R := Matrix (Fin 2) (Fin 2) F)]
          ext i j; rw [Matrix.add_apply, CharTwo.add_self_eq_zero, Matrix.zero_apply]
        dsimp only [φ, step]
        rw [hcomm.add_sq, h2, zero_mul, zero_mul, add_zero, ← map_pow, smul_pow,
          sq_eq_trace_smul_add_scalar_det_fin_two, smul_add, smul_smul, mul_comm (y ^ 2) A.trace]
        have hsc : y ^ 2 • Matrix.scalar (Fin 2) A.det = Matrix.scalar (Fin 2) (A.det * y ^ 2) := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, mul_comm]
        rw [hsc, ← add_assoc, add_right_comm, ← map_add]
      have hφ_iter : ∀ (n : ℕ) (p : F × F), φ p ^ (2 ^ n) = φ (step^[n] p) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => intro p; rw [pow_succ, pow_mul, ih, hφ_sq, Function.iterate_succ_apply']
      have hstep_inj : Function.Injective step := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        simp only [step, Prod.mk.injEq] at h
        have hy : y₁ = y₂ := sq_inj_char_two (mul_left_cancel₀ htr h.2)
        subst hy
        exact Prod.ext (sq_inj_char_two (add_right_cancel h.1)) rfl
      obtain ⟨p, hp⟩ := ((Finite.surjective_of_injective hstep_inj).iterate a) (0, 1)
      exact ⟨φ p, by dsimp only; rw [hφ_iter, hp]; simp [φ]⟩
    · obtain ⟨b, hb⟩ :=
        ((Finite.surjective_of_injective fun _ _ ↦ sq_inj_char_two).iterate a) c
      have hiter_pow : ∀ (n : ℕ) (x : F), ((fun y : F ↦ y ^ 2)^[n] x) = x ^ (2 ^ n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => intro x; rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
      rw [hiter_pow] at hb
      exact ⟨Matrix.scalar (Fin 2) b, by dsimp only; rw [← map_pow, hb]⟩

/-- Over a finite field $F$ of characteristic $2$, for any integer $a \ge 1$, a $2 \times 2$ matrix
$A \in \mathrm{M}_2(F)$ fails to lie in the image of $B \mapsto B^{2^a}$ if and only if $A$ is
similar via $\mathrm{GL}_2(F)$ to an upper-triangular Jordan block
$\begin{pmatrix} c & 1 \\ 0 & c \end{pmatrix}$ ($c \in F$). -/
theorem notMem_range_pow_two_pow_fin_two_iff_isConj_jordan {a : ℕ} (ha : 1 ≤ a)
    (A : Matrix (Fin 2) (Fin 2) F) :
    A ∉ Set.range (fun B : Matrix (Fin 2) (Fin 2) F ↦ B ^ (2 ^ a)) ↔
      ∃ (c : F) (P : GL (Fin 2) F), P.1 * A * P.inv = Matrix.of ![![c, 1], ![0, c]] := by
  rw [mem_range_pow_two_pow_fin_two_iff ha A, not_or, not_ne_iff]
  constructor
  · rintro ⟨htr, hsc⟩
    have hA : A ∉ Set.range (Matrix.scalar (Fin 2)) := fun ⟨c, hc⟩ ↦ hsc ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := (Finite.surjective_of_injective fun _ _ ↦ sq_inj_char_two) A.det
    dsimp only at hc
    set J : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![c, 1], ![0, c]]
    have hJ : J ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rw [TauCeti.mem_range_scalar_fin_two_iff]; simp [J]
    obtain ⟨P, hP⟩ := exists_conj_eq_of_notMem_range_scalar hA hJ
      (by rw [htr]; simp [J, trace_fin_two_of, CharTwo.add_self_eq_zero])
      (by rw [← hc, sq]; simp [J, det_fin_two_of])
    exact ⟨c, P, hP⟩
  · rintro ⟨c, P, hP⟩
    refine ⟨?_, ?_⟩
    · have htr : A.trace = (P.1 * A * P.inv).trace := (Matrix.trace_units_conj P A).symm
      rw [htr, hP, trace_fin_two_of, CharTwo.add_self_eq_zero]
    · rintro ⟨d, rfl⟩
      have hsc : P.1 * Matrix.scalar (Fin 2) d * P.inv = Matrix.scalar (Fin 2) d := by
        rw [(Matrix.scalar_commute d (Commute.all d) P.1).symm.eq, mul_assoc, P.val_inv, mul_one]
      exact one_ne_zero (α := F)
        (by simpa [Matrix.scalar_apply] using (congr_fun₂ (hsc.symm.trans hP) 0 1))

/-- Over a finite field $F$ of characteristic $2$ and cardinality $q$, for any integer $a \ge 1$,
the image of the power map $B \mapsto B^{2^a}$ on $\mathrm{M}_2(F)$ has cardinality
$q^4 - q^3 + q$. -/
theorem natCard_range_pow_two_pow_fin_two {a : ℕ} (ha : 1 ≤ a) :
    Nat.card (Set.range fun B : Matrix (Fin 2) (Fin 2) F ↦ B ^ (2 ^ a)) =
      Nat.card F ^ 4 - Nat.card F ^ 3 + Nat.card F := by
  classical
  have hrange : (Set.range fun B : Matrix (Fin 2) (Fin 2) F ↦ B ^ (2 ^ a)) =
      {A : Matrix (Fin 2) (Fin 2) F | A.trace ≠ 0 ∨ ∃ c : F, A = Matrix.scalar (Fin 2) c} := by
    ext A; exact mem_range_pow_two_pow_fin_two_iff ha A
  rw [hrange]
  have hsplit :
      ({A : Matrix (Fin 2) (Fin 2) F |
        A.trace ≠ 0 ∨ ∃ c : F, A = Matrix.scalar (Fin 2) c} : Type _) ≃
        {A : Matrix (Fin 2) (Fin 2) F // A.trace ≠ 0} ⊕ F :=
    (Equiv.ofBijective
      (fun s : {A : Matrix (Fin 2) (Fin 2) F // A.trace ≠ 0} ⊕ F ↦
        match s with
        | Sum.inl A => ⟨A.1, Or.inl A.2⟩
        | Sum.inr c => ⟨Matrix.scalar (Fin 2) c, Or.inr ⟨c, rfl⟩⟩)
      ⟨by
        rintro (⟨A₁, hA₁⟩ | c₁) (⟨A₂, hA₂⟩ | c₂) h <;> dsimp only at h
        · exact congr_arg Sum.inl (Subtype.ext (Subtype.mk.inj h))
        · exact absurd (Subtype.mk.inj h ▸ trace_scalar_fin_two_eq_zero c₂) hA₁
        · exact absurd ((Subtype.mk.inj h).symm ▸ trace_scalar_fin_two_eq_zero c₁) hA₂
        · exact congr_arg Sum.inr
            (by simpa [Matrix.scalar_apply] using congr_fun₂ (Subtype.mk.inj h) 0 0),
      fun ⟨A, hA⟩ ↦ by
        rcases hA with htr | ⟨c, rfl⟩
        · exact ⟨Sum.inl ⟨A, htr⟩, rfl⟩
        · exact ⟨Sum.inr c, rfl⟩⟩).symm
  rw [Nat.card_congr hsplit, Nat.card_sum]
  have htr0_equiv : {A : Matrix (Fin 2) (Fin 2) F // A.trace = 0} ≃ F × F × F :=
    { toFun := fun A ↦ (A.1 0 0, A.1 0 1, A.1 1 0)
      invFun := fun t ↦
        ⟨Matrix.of ![![t.1, t.2.1], ![t.2.2, -t.1]], by simp [trace_fin_two_of]⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        rw [trace_fin_two] at hA
        have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right hA
        ext i j; fin_cases i <;> fin_cases j <;> simp [h11]
      right_inv := fun ⟨x, y, z⟩ ↦ rfl }
  have htr0_card : Nat.card {A : Matrix (Fin 2) (Fin 2) F // A.trace = 0} = Nat.card F ^ 3 := by
    rw [Nat.card_congr htr0_equiv, Nat.card_prod, Nat.card_prod]; ring
  have hmat_card : Nat.card (Matrix (Fin 2) (Fin 2) F) = Nat.card F ^ 4 := by
    change Nat.card (Fin 2 → Fin 2 → F) = Nat.card F ^ 4
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin]; ring
  have hcompl : Nat.card {A : Matrix (Fin 2) (Fin 2) F // A.trace = 0} +
      Nat.card {A : Matrix (Fin 2) (Fin 2) F // A.trace ≠ 0} =
      Nat.card (Matrix (Fin 2) (Fin 2) F) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun A : Matrix (Fin 2) (Fin 2) F ↦ A.trace = 0)
  rw [htr0_card, hmat_card, add_comm] at hcompl
  rw [Nat.eq_sub_of_add_eq hcompl]

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, the image of the squaring map $B \mapsto B^2$ on
$\mathrm{M}_2(\mathbb{F}_2)$ has cardinality $2^4 - 2^3 + 2 = 10$. -/
theorem natCard_range_sq_fin_two_zmod_two :
    Nat.card (Set.range fun B : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ B ^ 2) = 10 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [Nat.card_zmod] using
    natCard_range_pow_two_pow_fin_two (F := ZMod 2) (a := 1) le_rfl

end CharTwoMatrixPower

end Matrix

end Papers.arxiv_2405_17026
