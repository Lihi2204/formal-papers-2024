module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "Non-vanishing elements and
   complex group algebras", arXiv:2410.11313 (v1), https://arxiv.org/abs/2410.11313. Original
   paper copyright (c) 2024 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_11313.MainTheorem
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Eleven
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Trace
import Papers.arxiv_2410_11313.MathieuClasses
import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.CharacterTable.Wedderburn
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Example 3.1: Character Degrees, Group Weight, and 5-Elements of $M_{11}$

This module formalizes Example 3.1 of Mahdi Ebrahimi, *Non-vanishing elements and complex group
algebras* (`arXiv:2410.11313v1`), on the canonical sporadic Mathieu group `TauCeti.Sporadic.M11`.

Using the $10$-class classification of `TauCeti.Sporadic.M11` in
`Papers.arxiv_2410_11313.MathieuClasses`, we construct all $10$ irreducible complex characters of
$M_{11}$ as $\mathbb{Z}$-linear combinations of permutation characters (on `Fin 11` and unordered
pairs from `Fin 11`), their tensor powers, and induced linear characters from cyclic subgroups of
orders $8$ and $11$. Verifying that each constructed virtual character has norm $1$, positive
degree, and pairwise distinct values determines the exact irreducible character degree multiset
`[1, 10, 10, 10, 11, 16, 16, 44, 45, 55]`, the Wedderburn decomposition
$$\mathbb{C}M_{11} \cong M_1(\mathbb{C}) \oplus M_{10}(\mathbb{C})^3 \oplus M_{11}(\mathbb{C})
  \oplus M_{16}(\mathbb{C})^2 \oplus M_{44}(\mathbb{C}) \oplus M_{45}(\mathbb{C})
  \oplus M_{55}(\mathbb{C}),$$
the group weight $\omega(M_{11}) = 218^2 / 7920 = 11881 / 1980 = 6 + 1/1980$, and—via the main
centralizer bound (`isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight`)—
that every element of order $5$ in $M_{11}$ is a vanishing element over $\mathbb{C}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2410_11313`:

* `m11CharDeg`, `m11CharDeg_apply`: the $10$ irreducible character degrees of $M_{11}$.
* `exists_equiv_characterDegree_m11`, `sum_characterDegree_m11`: exact identification of the
  character degrees of `TauCeti.Sporadic.M11` and their sum $218$.
* `nonempty_algEquiv_monoidAlgebra_m11_pi`, `nonempty_algEquiv_monoidAlgebra_m11`: explicit
  Wedderburn decompositions of $\mathbb{C}[M_{11}]$.
* `groupWeight_m11`, `groupWeight_m11_eq_six_add`: exact group weight
  $\omega(M_{11}) = 11881 / 1980 = 6 + 1/1980$.
* `isVanishingElement_of_orderOf_eq_five_m11`, `example_m11_five_element`: Example 3.1 conclusion
  that every $5$-element of $M_{11}$ is a vanishing element over $\mathbb{C}$.

## Source correspondence

* `main.tex` (`arXiv:2410.11313v1`), Example 3.1 (lines 108--112):
  `nonempty_algEquiv_monoidAlgebra_m11`, `groupWeight_m11`, `groupWeight_m11_eq_six_add`,
  `isVanishingElement_of_orderOf_eq_five_m11`, `example_m11_five_element`.
-/

public section

namespace Papers.arxiv_2410_11313

open TauCeti TauCeti.Sporadic CharacterTheory

/-- The ten irreducible complex character degrees of `TauCeti.Sporadic.M11`:
`1, 10, 10, 10, 11, 16, 16, 44, 45, 55`. -/
def m11CharDeg : Fin 10 → ℕ := ![1, 10, 10, 10, 11, 16, 16, 44, 45, 55]

/-- Evaluation formula for `Papers.arxiv_2410_11313.m11CharDeg`. -/
@[simp] theorem m11CharDeg_apply (i : Fin 10) :
    m11CharDeg i = ![1, 10, 10, 10, 11, 16, 16, 44, 45, 55] i := by
  rfl

/-! ### 1. Permutation representations and fixed-point character formula -/

private def permRep {G X : Type} [Group G] (φ : G →* Equiv.Perm X) :
    Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun f x ↦ f ((φ g)⁻¹ x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_inv_rev]

private lemma permRep_character {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (φ : G →* Equiv.Perm X) (g : G) :
    (permRep φ).character g = ((Finset.univ.filter fun x : X ↦ φ g x = x).card : ℂ) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have hterm : ∀ x : X,
      (permRep φ g) (Pi.single (M := fun _ : X ↦ ℂ) x (1 : ℂ)) x =
        if φ g x = x then (1 : ℂ) else 0 := fun x ↦ by
    change Pi.single (M := fun _ : X ↦ ℂ) x (1 : ℂ) ((φ g)⁻¹ x) = _
    by_cases hx : φ g x = x
    · have hinv : (φ g)⁻¹ x = x := (φ g).symm_apply_eq.mpr hx.symm
      simp only [hinv, Pi.single_eq_same, hx, ↓reduceIte]
    · have hinv : (φ g)⁻¹ x ≠ x := fun h ↦ hx ((φ g).symm_apply_eq.mp h).symm
      simp only [Pi.single_eq_of_ne hinv, hx, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_boole]

private lemma permRep_character_mem_vc {G X : Type} [Group G] [Finite X]
    (φ : G →* Equiv.Perm X) :
    (permRep φ).character ∈ virtualCharacters ℂ G := by
  let _ : Fintype X := Fintype.ofFinite X
  simpa using character_mem_virtualCharacters (FDRep.of (permRep φ))

private lemma permRep_character_inv {G X : Type} [Group G] [Finite X]
    (φ : G →* Equiv.Perm X) (g : G) :
    (permRep φ).character g⁻¹ = (permRep φ).character g := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [permRep_character, permRep_character]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_inv]
  exact ⟨fun h ↦ ((φ g).symm_apply_eq.mp h).symm, fun h ↦ (φ g).symm_apply_eq.mpr h.symm⟩

private lemma eq_of_isConj_permRep {X : Type} (φ : M11 →* Equiv.Perm X)
    {x y : M11} (h : IsConj x y) :
    (permRep φ).character x = (permRep φ).character y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact ((permRep φ).char_conj x c).symm

private abbrev Pair11 := {ab : Fin 11 × Fin 11 // ab.1 ≤ ab.2}

private def pairAct (p : Equiv.Perm (Fin 11)) (q : Pair11) : Pair11 :=
  ⟨(min (p q.1.1) (p q.1.2), max (p q.1.1) (p q.1.2)), min_le_max⟩

private lemma pairAct_comp (p r : Equiv.Perm (Fin 11)) (q : Pair11) :
    pairAct (p * r) q = pairAct p (pairAct r q) := by
  apply Subtype.ext
  dsimp only [pairAct, Equiv.Perm.mul_apply]
  rcases le_total (r q.1.1) (r q.1.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_comm, max_comm]

private lemma pairAct_one (q : Pair11) : pairAct 1 q = q := by
  apply Subtype.ext
  dsimp only [pairAct, Equiv.Perm.one_apply]
  rw [min_eq_left q.2, max_eq_right q.2]

private def pairHom : M11 →* Equiv.Perm Pair11 where
  toFun g :=
    { toFun := pairAct g.1
      invFun := pairAct g.1⁻¹
      left_inv := fun q ↦ by rw [← pairAct_comp, inv_mul_cancel, pairAct_one]
      right_inv := fun q ↦ by rw [← pairAct_comp, mul_inv_cancel, pairAct_one] }
  map_one' := Equiv.Perm.ext fun q ↦ pairAct_one q
  map_mul' g h := Equiv.Perm.ext fun q ↦ pairAct_comp g.1 h.1 q

private noncomputable def pi11 : M11 → ℂ := (permRep M11.subtype).character
private noncomputable def pi66 : M11 → ℂ := (permRep pairHom).character
private noncomputable def chi2 : M11 → ℂ := pi11 - 1
private noncomputable def pi55 : M11 → ℂ := pi66 - pi11

private lemma pi11_mem_vc : pi11 ∈ virtualCharacters ℂ M11 :=
  permRep_character_mem_vc M11.subtype

private lemma pi66_mem_vc : pi66 ∈ virtualCharacters ℂ M11 :=
  permRep_character_mem_vc pairHom

private lemma chi2_mem_vc : chi2 ∈ virtualCharacters ℂ M11 :=
  sub_mem pi11_mem_vc one_mem_virtualCharacters

private lemma pi55_mem_vc : pi55 ∈ virtualCharacters ℂ M11 :=
  sub_mem pi66_mem_vc pi11_mem_vc

/-! ### 2. Concrete witnesses of each element order in `M11` and permutation character values -/

private abbrev P11 := Equiv.Perm (Fin 11)

private def mkP (f g : Fin 11 → Fin 11)
    (hl : ∀ x, g (f x) = x := by decide +kernel)
    (hr : ∀ x, f (g x) = x := by decide +kernel) : P11 :=
  ⟨f, g, hl, hr⟩

private def aM : M11 := ⟨M11.a, M11.a_mem⟩
private def bM : M11 := ⟨M11.b, M11.b_mem⟩

private def aTable : P11 :=
  mkP ![0, 9, 2, 10, 6, 5, 4, 8, 7, 1, 3] ![0, 9, 2, 10, 6, 5, 4, 8, 7, 1, 3]

private def bTable : P11 :=
  mkP ![3, 4, 7, 2, 5, 8, 6, 0, 1, 9, 10] ![7, 8, 3, 0, 1, 4, 6, 2, 5, 9, 10]

private lemma aTable_eq : aTable = M11.a := by rw [M11.a_def]; decide +kernel
private lemma bTable_eq : bTable = M11.b := by rw [M11.b_def]; decide +kernel

private def witM : Fin 8 → M11
  | 0 => 1
  | 1 => aM
  | 2 => bM⁻¹ * aM * bM * bM * aM * bM⁻¹
  | 3 => bM
  | 4 => bM⁻¹ * aM * bM * aM * bM⁻¹ * aM * bM⁻¹
  | 5 => bM⁻¹ * aM * bM⁻¹
  | 6 => bM⁻¹ * aM * bM⁻¹ * aM * bM⁻¹ * aM * bM * aM
  | 7 => aM * bM

private def witTable : Fin 8 → P11
  | 0 => 1
  | 1 => aTable
  | 2 => mkP ![6, 10, 0, 3, 8, 1, 2, 7, 9, 4, 5] ![2, 5, 6, 3, 9, 10, 0, 7, 4, 8, 1]
  | 3 => bTable
  | 4 => mkP ![2, 5, 3, 9, 6, 4, 8, 0, 1, 7, 10] ![7, 8, 0, 2, 5, 1, 4, 9, 6, 3, 10]
  | 5 => mkP ![5, 2, 10, 7, 9, 6, 1, 3, 4, 8, 0] ![10, 6, 1, 7, 8, 0, 5, 3, 9, 4, 2]
  | 6 => mkP ![7, 3, 6, 5, 8, 10, 1, 2, 4, 9, 0] ![10, 6, 7, 1, 8, 3, 2, 0, 4, 9, 5]
  | 7 => mkP ![10, 6, 8, 2, 5, 7, 4, 0, 9, 1, 3] ![7, 9, 3, 10, 6, 4, 1, 5, 2, 8, 0]

private lemma witM_val (i : Fin 8) : (witM i).1 = witTable i := by
  fin_cases i
  · rfl
  · exact aTable_eq.symm
  · change (bM⁻¹ * aM * bM * bM * aM * bM⁻¹).1 = witTable 2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, aM, bM, ← aTable_eq, ← bTable_eq]
    decide +kernel
  · exact bTable_eq.symm
  · change (bM⁻¹ * aM * bM * aM * bM⁻¹ * aM * bM⁻¹).1 = witTable 4
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, aM, bM, ← aTable_eq, ← bTable_eq]
    decide +kernel
  · change (bM⁻¹ * aM * bM⁻¹).1 = witTable 5
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, aM, bM, ← aTable_eq, ← bTable_eq]
    decide +kernel
  · change (bM⁻¹ * aM * bM⁻¹ * aM * bM⁻¹ * aM * bM * aM).1 = witTable 6
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, aM, bM, ← aTable_eq, ← bTable_eq]
    decide +kernel
  · change (aM * bM).1 = witTable 7
    simp only [Subgroup.coe_mul, aM, bM, ← aTable_eq, ← bTable_eq]
    decide +kernel

private lemma orderOf_eq_of_check {p : P11} {n : ℕ} (hn : 0 < n)
    (h1 : p ^ n = 1) (h2 : ∀ k : Fin n, 0 < k.1 → p ^ k.1 ≠ 1) : orderOf p = n := by
  rw [orderOf_eq_iff hn]
  exact ⟨h1, fun m hm hm0 ↦ h2 ⟨m, hm⟩ hm0⟩

private lemma witM_orderOf (i : Fin 8) :
    orderOf (witM i) = ![1, 2, 3, 4, 5, 6, 8, 11] i := by
  have hcoe : orderOf (witM i) = orderOf (witM i).1 :=
    (orderOf_injective M11.subtype Subtype.val_injective (witM i)).symm
  rw [hcoe, witM_val]
  fin_cases i <;>
    exact orderOf_eq_of_check (by decide) (by decide +kernel) (by decide +kernel)

private lemma isConj_orderOf_eq {x y : M11} (h : IsConj x y) : orderOf x = orderOf y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  exact ((MulAut.conj c).orderOf_eq x).symm

private lemma classIdx_of_orderOf (x : M11) :
    ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] (m11ClassEquiv.symm (ConjClasses.mk x)) = orderOf x := by
  rw [← m11Rep_orderOf]
  have hmk : ConjClasses.mk (m11Rep (m11ClassEquiv.symm (ConjClasses.mk x))) =
      ConjClasses.mk x := by
    rw [← m11ClassEquiv_apply, Equiv.apply_symm_apply]
  exact isConj_orderOf_eq (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)

private lemma isConj_of_classIdx_eq {x : M11} {i : Fin 10}
    (h : m11ClassEquiv.symm (ConjClasses.mk x) = i) : IsConj x (m11Rep i) := by
  have hmk : ConjClasses.mk x = ConjClasses.mk (m11Rep i) := by
    rw [← m11ClassEquiv_apply, ← h, Equiv.apply_symm_apply]
  exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk

private lemma isConj_rep_of_unique_order {x : M11} {i : Fin 10}
    (hi : ∀ j : Fin 10, ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] j =
      ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] i → j = i)
    (hx : orderOf x = ![1, 2, 3, 4, 5, 6, 8, 8, 11, 11] i) :
    IsConj x (m11Rep i) :=
  isConj_of_classIdx_eq (hi _ ((classIdx_of_orderOf x).trans hx))

private lemma permRep_m11Rep_eq {X : Type} [Finite X]
    (φ : M11 →* Equiv.Perm X) (i : Fin 10) :
    (permRep φ).character (m11Rep i) =
      (permRep φ).character (witM (![0, 1, 2, 3, 4, 5, 6, 6, 7, 7] i)) := by
  have h67 : (permRep φ).character (m11Rep 6) = (permRep φ).character (m11Rep 7) := by
    rw [m11Rep_seven, permRep_character_inv]
  have h89 : (permRep φ).character (m11Rep 8) = (permRep φ).character (m11Rep 9) := by
    rw [m11Rep_nine, permRep_character_inv]
  have h8 : IsConj (witM 6) (m11Rep 6) ∨ IsConj (witM 6) (m11Rep 7) := by
    have hord := (classIdx_of_orderOf (witM 6)).trans (witM_orderOf 6)
    have hcases : m11ClassEquiv.symm (ConjClasses.mk (witM 6)) = 6 ∨
        m11ClassEquiv.symm (ConjClasses.mk (witM 6)) = 7 := by
      generalize m11ClassEquiv.symm (ConjClasses.mk (witM 6)) = j at hord ⊢
      fin_cases j <;> simp_all
    exact hcases.imp isConj_of_classIdx_eq isConj_of_classIdx_eq
  have h11 : IsConj (witM 7) (m11Rep 8) ∨ IsConj (witM 7) (m11Rep 9) := by
    have hord := (classIdx_of_orderOf (witM 7)).trans (witM_orderOf 7)
    have hcases : m11ClassEquiv.symm (ConjClasses.mk (witM 7)) = 8 ∨
        m11ClassEquiv.symm (ConjClasses.mk (witM 7)) = 9 := by
      generalize m11ClassEquiv.symm (ConjClasses.mk (witM 7)) = j at hord ⊢
      fin_cases j <;> simp_all
    exact hcases.imp isConj_of_classIdx_eq isConj_of_classIdx_eq
  fin_cases i <;> dsimp only
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 0) (by decide)
      (witM_orderOf 0))).symm
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 1) (by decide)
      (witM_orderOf 1))).symm
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 2) (by decide)
      (witM_orderOf 2))).symm
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 3) (by decide)
      (witM_orderOf 3))).symm
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 4) (by decide)
      (witM_orderOf 4))).symm
  · exact (eq_of_isConj_permRep φ (isConj_rep_of_unique_order (i := 5) (by decide)
      (witM_orderOf 5))).symm
  · exact h8.elim (fun h ↦ (eq_of_isConj_permRep φ h).symm)
      (fun h ↦ h67.trans (eq_of_isConj_permRep φ h).symm)
  · exact h8.elim (fun h ↦ h67.symm.trans (eq_of_isConj_permRep φ h).symm)
      (fun h ↦ (eq_of_isConj_permRep φ h).symm)
  · exact h11.elim (fun h ↦ (eq_of_isConj_permRep φ h).symm)
      (fun h ↦ h89.trans (eq_of_isConj_permRep φ h).symm)
  · exact h11.elim (fun h ↦ h89.symm.trans (eq_of_isConj_permRep φ h).symm)
      (fun h ↦ (eq_of_isConj_permRep φ h).symm)

private lemma pi11_rep (i : Fin 10) :
    pi11 (m11Rep i) = ((![11, 3, 2, 3, 1, 0, 1, 1, 0, 0] : Fin 10 → ℕ) i : ℂ) := by
  rw [pi11, permRep_m11Rep_eq, permRep_character]
  congr 1
  change (Finset.univ.filter fun x : Fin 11 ↦
    (witM (![0, 1, 2, 3, 4, 5, 6, 6, 7, 7] i)).1 x = x).card = _
  rw [witM_val]
  fin_cases i <;> decide +kernel

private lemma pi66_rep (i : Fin 10) :
    pi66 (m11Rep i) = ((![66, 10, 3, 6, 1, 1, 2, 2, 0, 0] : Fin 10 → ℕ) i : ℂ) := by
  rw [pi66, permRep_m11Rep_eq, permRep_character]
  congr 1
  change (Finset.univ.filter fun q : Pair11 ↦
    pairAct (witM (![0, 1, 2, 3, 4, 5, 6, 6, 7, 7] i)).1 q = q).card = _
  rw [witM_val]
  fin_cases i <;> decide +kernel

private lemma chi2_rep (i : Fin 10) :
    chi2 (m11Rep i) = (![10, 2, 1, 2, 0, -1, 0, 0, -1, -1] i : ℂ) := by
  simp only [chi2, Pi.sub_apply, Pi.one_apply, pi11_rep i]
  fin_cases i <;> norm_num

private lemma pi55_rep (i : Fin 10) :
    pi55 (m11Rep i) = (![55, 7, 1, 3, 0, 1, 1, 1, 0, 0] i : ℂ) := by
  simp only [pi55, Pi.sub_apply, pi66_rep i, pi11_rep i]
  fin_cases i <;> norm_num

/-! ### 3. Induced linear characters from cyclic subgroups of orders `8` and `11` -/

private lemma zpow_eq_of_orderOf {G : Type*} [Group G] {h : G} {n : ℕ}
    (hn : orderOf h = n) {ζ : ℂˣ} (hζ : ζ ^ n = 1) {a b : ℤ} (hab : h ^ a = h ^ b) :
    ζ ^ a = ζ ^ b := by
  have hsub : h ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
  have hdvd : (n : ℤ) ∣ a - b := by rw [← hn]; exact orderOf_dvd_iff_zpow_eq_one.mpr hsub
  obtain ⟨m, hm⟩ := hdvd
  have hζsub : ζ ^ (a - b) = 1 := by rw [hm, zpow_mul, zpow_natCast, hζ, one_zpow]
  rw [zpow_sub] at hζsub
  exact mul_inv_eq_one.mp hζsub

private noncomputable def zpowersLinChar {G : Type*} [Group G] (h : G) {n : ℕ}
    (hn : orderOf h = n) (ζ : ℂˣ) (hζ : ζ ^ n = 1) : Subgroup.zpowers h →* ℂˣ where
  toFun s := ζ ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp s.2))
  map_one' := by
    have hspec := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (1 : Subgroup.zpowers h).2)
    have h0 : h ^ (0 : ℤ) = (1 : Subgroup.zpowers h).1 := by simp
    rw [zpow_eq_of_orderOf hn hζ (hspec.trans h0.symm), zpow_zero]
  map_mul' s t := by
    have hs := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp s.2)
    have ht := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp t.2)
    have hst := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (s * t).2)
    have hm : h ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp s.2) +
        Classical.choose (Subgroup.mem_zpowers_iff.mp t.2)) = (s * t).1 := by
      rw [zpow_add, hs, ht]; rfl
    rw [zpow_eq_of_orderOf hn hζ (hst.trans hm.symm), zpow_add]

private lemma zpowersLinChar_pow {G : Type*} [Group G] (h : G) {n : ℕ}
    (hn : orderOf h = n) (ζ : ℂˣ) (hζ : ζ ^ n = 1) (k : ℕ)
    (hk : h ^ k ∈ Subgroup.zpowers h) :
    zpowersLinChar h hn ζ hζ ⟨h ^ k, hk⟩ = ζ ^ k := by
  dsimp only [zpowersLinChar, MonoidHom.coe_mk, OneHom.coe_mk]
  have hspec := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp hk)
  rw [zpow_eq_of_orderOf hn hζ (hspec.trans (zpow_natCast h k).symm), zpow_natCast]

private noncomputable def indZpowersChar {G : Type*} [Group G] [Finite G] (h : G) {n : ℕ}
    (hn : orderOf h = n) (ζ : ℂˣ) (hζ : ζ ^ n = 1) : G → ℂ :=
  (indFDRep (k := ℂ) (G := G) (FDRep.ofLinearCharacter (zpowersLinChar h hn ζ hζ))).character

private lemma indZpowersChar_mem_vc {G : Type*} [Group G] [Finite G] (h : G) {n : ℕ}
    (hn : orderOf h = n) (ζ : ℂˣ) (hζ : ζ ^ n = 1) :
    indZpowersChar h hn ζ hζ ∈ virtualCharacters ℂ G :=
  character_mem_virtualCharacters _

private lemma indZpowersChar_apply {G : Type*} [Group G] [Finite G] (h : G) {n : ℕ}
    (hn : orderOf h = n) (ζ : ℂˣ) (hζ : ζ ^ n = 1) (g : G)
    (p : Fin n → Prop) [DecidablePred p] (hp : ∀ k : Fin n, p k ↔ IsConj g (h ^ (k : ℕ))) :
    indZpowersChar h hn ζ hζ g =
      (n : ℂ)⁻¹ * (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) *
        ∑ k : Fin n, if p k then ((ζ : ℂ) ^ (k : ℕ)) else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set S : Subgroup G := Subgroup.zpowers h
  have hcardS : Nat.card S = n := by rw [Nat.card_zpowers, hn]
  have hn_pos : 0 < n := hn ▸ orderOf_pos h
  have hSunit : IsUnit (Nat.card S : ℂ) := by
    rw [hcardS]
    exact IsUnit.mk0 (n : ℂ) (Nat.cast_ne_zero.mpr hn_pos.ne')
  rw [indZpowersChar, character_ind hSunit, hcardS]
  set f : S → ℂ := fun s ↦ (zpowersLinChar h hn ζ hζ s : ℂ)
  have hA : ∀ s : S, (FDRep.ofLinearCharacter (zpowersLinChar h hn ζ hζ)).character s = f s :=
    fun s ↦ FDRep.char_ofLinearCharacter _ s
  simp_rw [hA]
  have hpart :
      (∑ x : G, if hx : x⁻¹ * g * x ∈ S then f ⟨x⁻¹ * g * x, hx⟩ else 0) =
        ∑ s : S, ((Finset.univ.filter fun x : G ↦ x⁻¹ * g * x = s.1).card : ℂ) * f s := by
    have hsplit : ∀ s : S,
        ((Finset.univ.filter fun x : G ↦ x⁻¹ * g * x = s.1).card : ℂ) * f s =
          ∑ x : G, if x⁻¹ * g * x = s.1 then f s else 0 := fun s ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x⁻¹ * g * x ∈ S
    · simp only [hx, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨x⁻¹ * g * x, hx⟩ : S)]
      · simp
      · intro s _ hs
        simp only [ite_eq_right_iff]
        intro heq
        exact absurd (Subtype.ext heq.symm) hs
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hx, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : x⁻¹ * g * x ≠ s.1 := fun heq ↦ hx (heq ▸ s.2)
      simp only [hne, ↓reduceIte]
  have hfiber : ∀ s : S,
      ((Finset.univ.filter fun x : G ↦ x⁻¹ * g * x = s.1).card : ℂ) =
        if IsConj g s.1 then (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) else 0 := by
    intro s
    by_cases hc : IsConj g s.1
    · simp only [hc, ↓reduceIte]
      obtain ⟨c, hc'⟩ := isConj_iff.mp hc
      set x₀ : G := c⁻¹
      have hx₀ : x₀⁻¹ * g * x₀ = s.1 := by simpa [x₀] using hc'
      let e : Subgroup.centralizer ({g} : Set G) ≃
          {x : G // x ∈ Finset.univ.filter fun x : G ↦ x⁻¹ * g * x = s.1} :=
        { toFun := fun z ↦ ⟨z.1 * x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hz : z.1 * g = g * z.1 := Subgroup.mem_centralizer_singleton_iff.mp z.2
            have hinv : z.1⁻¹ * g * z.1 = g := by
              rw [mul_assoc, ← hz, ← mul_assoc, inv_mul_cancel, one_mul]
            calc (z.1 * x₀)⁻¹ * g * (z.1 * x₀)
                = x₀⁻¹ * (z.1⁻¹ * g * z.1) * x₀ := by group
              _ = x₀⁻¹ * g * x₀ := by rw [hinv]
              _ = s.1 := hx₀⟩
          invFun := fun y ↦ ⟨y.1 * x₀⁻¹, by
            have hy : y.1⁻¹ * g * y.1 = s.1 := (Finset.mem_filter.mp y.2).2
            rw [Subgroup.mem_centralizer_singleton_iff]
            have h1 : x₀ * y.1⁻¹ * g = g * (x₀ * y.1⁻¹) := by
              have h2 := congrArg (fun u ↦ x₀ * u * x₀⁻¹) (hy.trans hx₀.symm)
              simpa [mul_assoc] using congrArg (fun u ↦ u * (x₀ * y.1⁻¹)) h2
            have h3 := congrArg (fun u ↦ y.1 * x₀⁻¹ * u * (y.1 * x₀⁻¹)) h1
            simpa [Commute, SemiconjBy, mul_assoc] using h3.symm⟩
          left_inv := fun z ↦ Subtype.ext (by simp)
          right_inv := fun y ↦ Subtype.ext (by simp) }
      have hcard_eq : Nat.card (Subgroup.centralizer ({g} : Set G)) =
          (Finset.univ.filter fun x : G ↦ x⁻¹ * g * x = s.1).card := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hcard_eq]
    · simp only [hc, ↓reduceIte]
      have hemp : Finset.univ.filter (fun x : G ↦ x⁻¹ * g * x = s.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ heq
        exact hc (isConj_iff.mpr ⟨x⁻¹, by simpa using heq⟩)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  let eS : Fin n ≃ S := Equiv.ofBijective
    (fun k : Fin n ↦ ⟨h ^ (k : ℕ), Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), zpow_natCast h k⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ by
        have hpow : h ^ (a : ℕ) = h ^ (b : ℕ) := congrArg Subtype.val hab
        exact Fin.ext (pow_injOn_Iio_orderOf (hn.symm ▸ a.2) (hn.symm ▸ b.2) hpow),
       by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardS]⟩)
  rw [hpart]
  simp_rw [hfiber]
  rw [← Equiv.sum_comp eS]
  have hterm : ∀ k : Fin n,
      (if IsConj g (eS k).1 then (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) else 0) *
        f (eS k) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℂ) *
        if p k then ((ζ : ℂ) ^ (k : ℕ)) else 0 := fun k ↦ by
    have hfval : f (eS k) = (ζ : ℂ) ^ (k : ℕ) := by
      change (zpowersLinChar h hn ζ hζ ⟨h ^ (k : ℕ), _⟩ : ℂ) = (ζ : ℂ) ^ (k : ℕ)
      rw [zpowersLinChar_pow]
      simp
    rw [hfval]
    change (if IsConj g (h ^ (k : ℕ)) then _ else 0) * _ = _
    by_cases hpk : p k
    · have hc : IsConj g (h ^ (k : ℕ)) := (hp k).mp hpk
      simp only [hc, hpk, ↓reduceIte]
    · have hc : ¬ IsConj g (h ^ (k : ℕ)) := fun h' ↦ hpk ((hp k).mpr h')
      simp only [hc, hpk, ↓reduceIte, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, ← mul_assoc]

/-! ### 4. Roots of unity and induced characters `indC8`, `indC11` -/

private noncomputable def z8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

private lemma z8_pow_four : z8 ^ 4 = -1 := by
  rw [z8, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 8) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma z8_pow_eight : z8 ^ 8 = 1 := by
  have h : z8 ^ 8 = (z8 ^ 4) ^ 2 := by ring
  rw [h, z8_pow_four]
  norm_num

private lemma z8_pow_mod (k : ℕ) : z8 ^ k = z8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8]
  rw [pow_add, pow_mul, z8_pow_eight, one_pow, one_mul]

private noncomputable def u8 : ℂˣ :=
  Units.mkOfMulEqOne z8 (z8 ^ 7) (by rw [← pow_succ', z8_pow_eight])

private lemma u8_pow_eight : u8 ^ 8 = 1 := by
  ext; simpa [u8] using z8_pow_eight

private noncomputable def alpha8 : ℂ := z8 + z8 ^ 3

private lemma alpha8_sq : alpha8 ^ 2 = -2 := by
  have h4 := z8_pow_four
  dsimp only [alpha8]
  linear_combination 2 * h4 + z8 ^ 2 * h4

private lemma z8_pow_five_add_seven : z8 ^ 5 + z8 ^ 7 = -alpha8 := by
  dsimp only [alpha8]
  linear_combination (z8 + z8 ^ 3) * z8_pow_four

private lemma alpha8_ne_neg : alpha8 ≠ -alpha8 := by
  intro h
  have h0 : alpha8 = 0 := by linear_combination h / 2
  have h2 := alpha8_sq
  rw [h0] at h2
  norm_num at h2

private lemma m11Rep6_orderOf : orderOf (m11Rep 6) = 8 := m11Rep_orderOf 6
private lemma m11Rep8_orderOf : orderOf (m11Rep 8) = 11 := m11Rep_orderOf 8

private noncomputable def indC8 (r : ℕ) : M11 → ℂ :=
  indZpowersChar (m11Rep 6) m11Rep6_orderOf (u8 ^ r)
    (by rw [← pow_mul, mul_comm, pow_mul, u8_pow_eight, one_pow])

private lemma indC8_mem_vc (r : ℕ) : indC8 r ∈ virtualCharacters ℂ M11 :=
  indZpowersChar_mem_vc _ _ _ _

private lemma indC8_rep (r : ℕ) (i : Fin 10) :
    indC8 r (m11Rep i) =
      (8 : ℂ)⁻¹ * (m11CentralizerCard i : ℂ) *
        ∑ k : Fin 8, if ![0, 6, 3, 6, 1, 7, 3, 7] k = i then z8 ^ (r * (k : ℕ)) else 0 := by
  rw [indC8, indZpowersChar_apply _ _ _ _ _ (fun k : Fin 8 ↦ ![0, 6, 3, 6, 1, 7, 3, 7] k = i)
    (fun k ↦ by
      rw [← m11ClassEquiv_symm_pow_rep6 k, Equiv.symm_apply_eq, m11ClassEquiv_apply,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]), m11_card_centralizer_rep i]
  simp only [Units.val_pow_eq_pow_val, u8, Units.val_mkOfMulEqOne, ← pow_mul, Nat.cast_ofNat]

private lemma indC8_zero_rep (i : Fin 10) :
    indC8 0 (m11Rep i) = (![990, 6, 0, 2, 0, 0, 2, 2, 0, 0] i : ℂ) := by
  rw [indC8_rep 0 i]
  fin_cases i <;>
    simp only [Fin.sum_univ_eight, m11CentralizerCard_def, Matrix.cons_val_zero,
      zero_mul, pow_zero, Fin.isValue] <;>
    norm_num

private lemma indC8_one_rep (i : Fin 10) :
    indC8 1 (m11Rep i) = ![990, -6, 0, 0, 0, 0, alpha8, -alpha8, 0, 0] i := by
  rw [indC8_rep 1 i]
  have h4 := z8_pow_four
  have h57 := z8_pow_five_add_seven
  fin_cases i <;>
    simp only [Fin.sum_univ_eight, m11CentralizerCard_def, Matrix.cons_val_zero,
      one_mul, Fin.isValue] <;>
    norm_num
  · linear_combination 6 * h4
  · linear_combination z8 ^ 2 * h4
  · rfl
  · linear_combination h57

private lemma indC8_four_rep (i : Fin 10) :
    indC8 4 (m11Rep i) = (![990, 6, 0, 2, 0, 0, -2, -2, 0, 0] i : ℂ) := by
  rw [indC8_rep 4 i]
  have h4 := z8_pow_four
  fin_cases i <;>
    simp only [Fin.sum_univ_eight, m11CentralizerCard_def, Matrix.cons_val_zero, Fin.isValue] <;>
    norm_num
  · rw [z8_pow_mod 16]; norm_num
  · rw [z8_pow_mod 8, z8_pow_mod 24]; norm_num
  · rw [z8_pow_mod 12]; linear_combination 2 * h4
  · rw [z8_pow_mod 20, z8_pow_mod 28]; linear_combination 2 * h4

private lemma indC8_five_rep (i : Fin 10) :
    indC8 5 (m11Rep i) = ![990, -6, 0, 0, 0, 0, -alpha8, alpha8, 0, 0] i := by
  rw [indC8_rep 5 i]
  have h4 := z8_pow_four
  have h57 := z8_pow_five_add_seven
  fin_cases i <;>
    simp only [Fin.sum_univ_eight, m11CentralizerCard_def, Matrix.cons_val_zero, Fin.isValue] <;>
    norm_num
  · rw [z8_pow_mod 20]; linear_combination 6 * h4
  · rw [z8_pow_mod 10, z8_pow_mod 30]; linear_combination z8 ^ 2 * h4
  · rw [z8_pow_mod 15]; linear_combination h57
  · rw [z8_pow_mod 25, z8_pow_mod 35]; dsimp only [alpha8]; ring

private noncomputable def z11 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)

private lemma z11_pow_eleven : z11 ^ 11 = 1 := by
  rw [z11, ← Complex.exp_nat_mul]
  have h : (11 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 11) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma z11_pow_mod (k : ℕ) : z11 ^ k = z11 ^ (k % 11) := by
  conv_lhs => rw [← Nat.div_add_mod k 11]
  rw [pow_add, pow_mul, z11_pow_eleven, one_pow, one_mul]

private lemma z11_ne_one : z11 ≠ 1 := by
  intro h
  rw [z11, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (11 : ℂ) * (n : ℂ) = 1 := by
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (1 / 11) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      linear_combination hn
    have h3 := mul_left_cancel₀ hpi h2
    linear_combination -11 * h3
  have hZ : (11 : ℤ) * n = 1 := by exact_mod_cast h1
  omega

private noncomputable def u11 : ℂˣ :=
  Units.mkOfMulEqOne z11 (z11 ^ 10) (by rw [← pow_succ', z11_pow_eleven])

private lemma u11_pow_eleven : u11 ^ 11 = 1 := by
  ext; simpa [u11] using z11_pow_eleven

private noncomputable def beta11 : ℂ :=
  z11 + z11 ^ 3 + z11 ^ 4 + z11 ^ 5 + z11 ^ 9

private noncomputable def beta11' : ℂ :=
  z11 ^ 2 + z11 ^ 6 + z11 ^ 7 + z11 ^ 8 + z11 ^ 10

private lemma beta11_add_beta11' : beta11 + beta11' = -1 := by
  have hfac : (z11 - 1) * (1 + beta11 + beta11') = 0 := by
    dsimp only [beta11, beta11']
    linear_combination z11_pow_eleven
  have hsum : 1 + beta11 + beta11' = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr z11_ne_one)
  linear_combination hsum

private lemma beta11_mul_beta11' : beta11 * beta11' = 3 := by
  have h11 := z11_pow_eleven
  have hsum : 1 + beta11 + beta11' = 0 := by linear_combination beta11_add_beta11'
  dsimp only [beta11, beta11'] at hsum ⊢
  linear_combination 2 * hsum +
    (z11 ^ 8 + z11 ^ 6 + z11 ^ 5 + 2 * z11 ^ 4 + z11 ^ 3 +
      2 * z11 ^ 2 + 2 * z11 + 5) * h11

private lemma beta11_ne_beta11' : beta11 ≠ beta11' := by
  intro h
  have hsum := beta11_add_beta11'
  have hmul := beta11_mul_beta11'
  rw [h] at hsum hmul
  have hcontra : (11 : ℂ) = 0 := by
    linear_combination (2 * beta11' - 1) * hsum - 4 * hmul
  norm_num at hcontra

private noncomputable def indC11 (r : ℕ) : M11 → ℂ :=
  indZpowersChar (m11Rep 8) m11Rep8_orderOf (u11 ^ r)
    (by rw [← pow_mul, mul_comm, pow_mul, u11_pow_eleven, one_pow])

private lemma indC11_mem_vc (r : ℕ) : indC11 r ∈ virtualCharacters ℂ M11 :=
  indZpowersChar_mem_vc _ _ _ _

private lemma indC11_rep (r : ℕ) (i : Fin 10) :
    indC11 r (m11Rep i) =
      (11 : ℂ)⁻¹ * (m11CentralizerCard i : ℂ) *
        ∑ k : Fin 11, if ![0, 8, 9, 8, 8, 8, 9, 9, 9, 8, 9] k = i
          then z11 ^ (r * (k : ℕ)) else 0 := by
  rw [indC11, indZpowersChar_apply _ _ _ _ _
    (fun k : Fin 11 ↦ ![0, 8, 9, 8, 8, 8, 9, 9, 9, 8, 9] k = i)
    (fun k ↦ by
      rw [← m11ClassEquiv_symm_pow_rep8 k, Equiv.symm_apply_eq, m11ClassEquiv_apply,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]), m11_card_centralizer_rep i]
  simp only [Units.val_pow_eq_pow_val, u11, Units.val_mkOfMulEqOne, ← pow_mul, Nat.cast_ofNat]

private lemma indC11_one_rep (i : Fin 10) :
    indC11 1 (m11Rep i) = ![720, 0, 0, 0, 0, 0, 0, 0, beta11, beta11'] i := by
  rw [indC11_rep 1 i]
  fin_cases i <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, m11CentralizerCard_def,
      Matrix.cons_val_zero, Matrix.cons_val_succ, one_mul, Fin.isValue] <;>
    norm_num <;>
    dsimp only [beta11, beta11'] <;>
    ring

private lemma indC11_two_rep (i : Fin 10) :
    indC11 2 (m11Rep i) = ![720, 0, 0, 0, 0, 0, 0, 0, beta11', beta11] i := by
  rw [indC11_rep 2 i]
  fin_cases i <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, m11CentralizerCard_def,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue] <;>
    norm_num
  · rw [z11_pow_mod 18]; dsimp only [beta11']; ring
  · rw [z11_pow_mod 12, z11_pow_mod 14, z11_pow_mod 16, z11_pow_mod 20]
    dsimp only [beta11]; ring

/-! ### 5. The ten irreducible characters of `M11` -/

private noncomputable def m11IrrFun : Fin 10 → (M11 → ℂ)
  | 0 => 1
  | 1 => chi2
  | 2 => indC8 1 - indC8 0 + 2 • pi55 - chi2 ^ 2
  | 3 => indC8 5 - indC8 0 + 2 • pi55 - chi2 ^ 2
  | 4 => 1 + 2 • chi2 - chi2 ^ 3 + indC8 4
  | 5 => 1 - 3 • chi2 - 3 • chi2 ^ 2 + 2 • chi2 ^ 3 - indC8 0 - indC11 2 + pi55
  | 6 => 1 - 3 • chi2 - 3 • chi2 ^ 2 + 2 • chi2 ^ 3 - indC8 0 - indC11 1 + pi55
  | 7 => pi55 - 1 - chi2
  | 8 => chi2 ^ 2 - pi55
  | 9 => 2 • chi2 + chi2 ^ 2 - chi2 ^ 3 + indC8 0 - pi55

private lemma chi2_sq_mem_vc : chi2 ^ 2 ∈ virtualCharacters ℂ M11 := by
  rw [sq]; exact mul_mem_virtualCharacters chi2_mem_vc chi2_mem_vc

private lemma chi2_cube_mem_vc : chi2 ^ 3 ∈ virtualCharacters ℂ M11 := by
  rw [pow_succ]; exact mul_mem_virtualCharacters chi2_sq_mem_vc chi2_mem_vc

private lemma m11IrrFun_mem_vc (i : Fin 10) : m11IrrFun i ∈ virtualCharacters ℂ M11 := by
  fin_cases i
  · exact one_mem_virtualCharacters
  · exact chi2_mem_vc
  · exact sub_mem (add_mem (sub_mem (indC8_mem_vc 1) (indC8_mem_vc 0))
      (nsmul_mem pi55_mem_vc 2)) chi2_sq_mem_vc
  · exact sub_mem (add_mem (sub_mem (indC8_mem_vc 5) (indC8_mem_vc 0))
      (nsmul_mem pi55_mem_vc 2)) chi2_sq_mem_vc
  · exact add_mem (sub_mem (add_mem one_mem_virtualCharacters (nsmul_mem chi2_mem_vc 2))
      chi2_cube_mem_vc) (indC8_mem_vc 4)
  · exact add_mem (sub_mem (sub_mem (add_mem (sub_mem (sub_mem one_mem_virtualCharacters
      (nsmul_mem chi2_mem_vc 3)) (nsmul_mem chi2_sq_mem_vc 3)) (nsmul_mem chi2_cube_mem_vc 2))
      (indC8_mem_vc 0)) (indC11_mem_vc 2)) pi55_mem_vc
  · exact add_mem (sub_mem (sub_mem (add_mem (sub_mem (sub_mem one_mem_virtualCharacters
      (nsmul_mem chi2_mem_vc 3)) (nsmul_mem chi2_sq_mem_vc 3)) (nsmul_mem chi2_cube_mem_vc 2))
      (indC8_mem_vc 0)) (indC11_mem_vc 1)) pi55_mem_vc
  · exact sub_mem (sub_mem pi55_mem_vc one_mem_virtualCharacters) chi2_mem_vc
  · exact sub_mem chi2_sq_mem_vc pi55_mem_vc
  · exact sub_mem (add_mem (sub_mem (add_mem (nsmul_mem chi2_mem_vc 2) chi2_sq_mem_vc)
      chi2_cube_mem_vc) (indC8_mem_vc 0)) pi55_mem_vc

private noncomputable def m11IrrCF (i : Fin 10) : ClassFunction ℂ M11 :=
  ⟨m11IrrFun i, virtualCharacters_le_classFunction (m11IrrFun_mem_vc i)⟩

private def invIdx : Fin 10 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7, 6, 9, 8]

private lemma isConj_inv_m11Rep (i : Fin 10) : IsConj (m11Rep i)⁻¹ (m11Rep (invIdx i)) := by
  fin_cases i
  · exact isConj_rep_of_unique_order (i := 0) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 0)
  · exact isConj_rep_of_unique_order (i := 1) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 1)
  · exact isConj_rep_of_unique_order (i := 2) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 2)
  · exact isConj_rep_of_unique_order (i := 3) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 3)
  · exact isConj_rep_of_unique_order (i := 4) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 4)
  · exact isConj_rep_of_unique_order (i := 5) (by decide)
      (by rw [orderOf_inv]; exact m11Rep_orderOf 5)
  · change IsConj (m11Rep 6)⁻¹ (m11Rep 7); rw [m11Rep_seven]
  · change IsConj (m11Rep 7)⁻¹ (m11Rep 6); rw [m11Rep_seven, inv_inv]
  · change IsConj (m11Rep 8)⁻¹ (m11Rep 9); rw [m11Rep_nine]
  · change IsConj (m11Rep 9)⁻¹ (m11Rep 8); rw [m11Rep_nine, inv_inv]

private lemma characterPairing_self_m11 {_ : Fintype M11} (f : ClassFunction ℂ M11) :
    ClassFunction.characterPairing f f =
      (7920 : ℂ)⁻¹ * ∑ j : Fin 10,
        (m11ClassCard j : ℂ) * (f.1 (m11Rep j) * f.1 (m11Rep (invIdx j))) := by
  rw [ClassFunction.characterPairing_apply, card_M11]
  have hcf : ∀ x y : M11, IsConj x y → f.1 x * f.1 x⁻¹ = f.1 y * f.1 y⁻¹ := fun x y hxy ↦ by
    have hinv : IsConj x⁻¹ y⁻¹ := by
      obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
      exact isConj_iff.mpr ⟨c, by group⟩
    rw [ClassFunction.eq_of_isConj f hxy, ClassFunction.eq_of_isConj f hinv]
  rw [sum_m11_eq_sum_classes hcf]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ClassFunction.eq_of_isConj f (isConj_inv_m11Rep j)]

private noncomputable def m11CharTableVal : Fin 10 → Fin 10 → ℂ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![10, 2, 1, 2, 0, -1, 0, 0, -1, -1],
    ![10, -2, 1, 0, 0, 1, alpha8, -alpha8, -1, -1],
    ![10, -2, 1, 0, 0, 1, -alpha8, alpha8, -1, -1],
    ![11, 3, 2, -1, 1, 0, -1, -1, 0, 0],
    ![16, 0, -2, 0, 1, 0, 0, 0, beta11, beta11'],
    ![16, 0, -2, 0, 1, 0, 0, 0, beta11', beta11],
    ![44, 4, -1, 0, -1, 1, 0, 0, 0, 0],
    ![45, -3, 0, 1, 0, 0, -1, -1, 1, 1],
    ![55, -1, 1, -1, 0, -1, 1, 1, 0, 0]]

private lemma m11IrrFun_rep (i j : Fin 10) :
    m11IrrFun i (m11Rep j) = m11CharTableVal i j := by
  have hbeta := beta11_add_beta11'
  fin_cases i
  · fin_cases j <;> simp [m11IrrFun, m11CharTableVal]
  · simp only [m11IrrFun, chi2_rep j, m11CharTableVal]; fin_cases j <;> norm_num
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, indC8_one_rep j, indC8_zero_rep j, pi55_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> simp <;> ring
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, indC8_five_rep j, indC8_zero_rep j, pi55_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> simp <;> ring
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, indC8_four_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> norm_num
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, indC8_zero_rep j, indC11_two_rep j, pi55_rep j, chi2_rep j,
      m11CharTableVal]
    fin_cases j <;>
      simp only [Nat.cast_ofNat, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;>
      first | (norm_num; done) | linear_combination -hbeta
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, indC8_zero_rep j, indC11_one_rep j, pi55_rep j, chi2_rep j,
      m11CharTableVal]
    fin_cases j <;>
      simp only [Nat.cast_ofNat, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;>
      first | (norm_num; done) | linear_combination -hbeta
  · simp only [m11IrrFun, Pi.sub_apply, Pi.one_apply, pi55_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> norm_num
  · simp only [m11IrrFun, Pi.sub_apply, Pi.pow_apply, pi55_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> norm_num
  · simp only [m11IrrFun, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, indC8_zero_rep j, pi55_rep j, chi2_rep j, m11CharTableVal]
    fin_cases j <;> norm_num

private lemma m11IrrCF_norm_one {_ : Fintype M11} (i : Fin 10) :
    ClassFunction.characterPairing (m11IrrCF i) (m11IrrCF i) = 1 := by
  rw [characterPairing_self_m11]
  have hval : ∀ j : Fin 10, (m11IrrCF i).1 (m11Rep j) = m11CharTableVal i j :=
    fun j ↦ m11IrrFun_rep i j
  simp_rw [hval]
  have hα := alpha8_sq
  have hβ := beta11_mul_beta11'
  fin_cases i <;>
    simp [Fin.sum_univ_succ, m11ClassCard_def, invIdx, m11CharTableVal]
  · norm_num
  · norm_num
  · linear_combination -1 / 4 * hα
  · linear_combination -1 / 4 * hα
  · norm_num
  · linear_combination 2 / 11 * hβ
  · linear_combination 2 / 11 * hβ
  · norm_num
  · norm_num
  · norm_num

private lemma m11IrrFun_one (i : Fin 10) : m11IrrFun i 1 = (m11CharDeg i : ℂ) := by
  rw [← m11Rep_zero, m11IrrFun_rep i 0]
  fin_cases i <;> simp [m11CharTableVal, m11CharDeg]

private lemma m11IrrFun_mem_irr (i : Fin 10) :
    m11IrrFun i ∈ irreducibleCharacters ℂ M11 := by
  let _ : Fintype M11 := Fintype.ofFinite M11
  exact mem_irreducibleCharacters_of_characterPairing_self_eq_one
    (f := m11IrrCF i) (m11IrrFun_mem_vc i) (m11IrrCF_norm_one i) (m11IrrFun_one i)

private lemma m11IrrFun_injective : Function.Injective m11IrrFun := by
  intro i j hij
  have h0 : m11CharTableVal i 0 = m11CharTableVal j 0 := by
    rw [← m11IrrFun_rep, ← m11IrrFun_rep, hij]
  have h1 : m11CharTableVal i 1 = m11CharTableVal j 1 := by
    rw [← m11IrrFun_rep, ← m11IrrFun_rep, hij]
  have h6 : m11CharTableVal i 6 = m11CharTableVal j 6 := by
    rw [← m11IrrFun_rep, ← m11IrrFun_rep, hij]
  have h8 : m11CharTableVal i 8 = m11CharTableVal j 8 := by
    rw [← m11IrrFun_rep, ← m11IrrFun_rep, hij]
  fin_cases i <;> fin_cases j <;>
    simp only [m11CharTableVal, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val',
      Matrix.cons_val_fin_one] at h0 h1 h6 h8
  all_goals first
    | rfl
    | (norm_num at h0; done)
    | (norm_num at h1; done)
    | exact False.elim (alpha8_ne_neg h6)
    | exact False.elim (alpha8_ne_neg (Eq.symm h6))
    | exact False.elim (beta11_ne_beta11' h8)
    | exact False.elim (beta11_ne_beta11' (Eq.symm h8))

/-! ### 6. Character degrees, Wedderburn decomposition, group weight, and Example 3.1 -/

/-- There is a bijection between `Fin 10` and the irreducible character indices of
`TauCeti.Sporadic.M11` realizing the exact degree multiset
`[1, 10, 10, 10, 11, 16, 16, 44, 45, 55]`. -/
theorem exists_equiv_characterDegree_m11 :
    ∃ e : Fin 10 ≃ Fin (Nat.card (ConjClasses M11)),
      ∀ i : Fin 10, characterDegree ℂ (G := M11) (e i) = m11CharDeg i := by
  choose f hf using fun i : Fin 10 ↦ exists_irreducibleCharacter_eq ℂ (m11IrrFun_mem_irr i)
  have hinj : Function.Injective f := fun i j hij ↦
    m11IrrFun_injective (by rw [← hf i, ← hf j, hij])
  have hcard : Fintype.card (Fin 10) = Fintype.card (Fin (Nat.card (ConjClasses M11))) := by
    rw [Fintype.card_fin, Fintype.card_fin, card_conjClasses_m11]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩),
    fun i ↦ ?_⟩
  have h1 : (characterDegree ℂ (G := M11) (f i) : ℂ) = (m11CharDeg i : ℂ) := by
    rw [← irreducibleCharacter_one ℂ (f i), hf i, m11IrrFun_one i]
  exact_mod_cast h1

/-- The sum of the irreducible complex character degrees of `TauCeti.Sporadic.M11` is `218`. -/
theorem sum_characterDegree_m11 :
    ∑ i : Fin (Nat.card (ConjClasses M11)), characterDegree ℂ (G := M11) i = 218 := by
  obtain ⟨e, he⟩ := exists_equiv_characterDegree_m11
  rw [← Equiv.sum_comp e]
  simp_rw [he]
  decide

private def m11MatrixPiToProd :
    (Π i : Fin 10, Matrix (Fin (m11CharDeg i)) (Fin (m11CharDeg i)) ℂ) ≃ₐ[ℂ]
      Matrix (Fin 1) (Fin 1) ℂ ×
      (Fin 3 → Matrix (Fin 10) (Fin 10) ℂ) ×
      Matrix (Fin 11) (Fin 11) ℂ ×
      (Fin 2 → Matrix (Fin 16) (Fin 16) ℂ) ×
      Matrix (Fin 44) (Fin 44) ℂ ×
      Matrix (Fin 45) (Fin 45) ℂ ×
      Matrix (Fin 55) (Fin 55) ℂ where
  toFun f := (f 0, ![f 1, f 2, f 3], f 4, ![f 5, f 6], f 7, f 8, f 9)
  invFun x i :=
    match i with
    | 0 => x.1
    | 1 => x.2.1 0
    | 2 => x.2.1 1
    | 3 => x.2.1 2
    | 4 => x.2.2.1
    | 5 => x.2.2.2.1 0
    | 6 => x.2.2.2.1 1
    | 7 => x.2.2.2.2.1
    | 8 => x.2.2.2.2.2.1
    | 9 => x.2.2.2.2.2.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨a0, a10, a11, a16, a44, a45, a55⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · funext k; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl
  map_mul' f g := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · funext k; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl
  map_add' f g := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · funext k; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl
  commutes' c := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · funext k; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl

/-- Indexed Wedderburn decomposition of the complex group algebra $\mathbb{C}[M_{11}]$ into
$10$ matrix blocks of sizes `m11CharDeg = ![1, 10, 10, 10, 11, 16, 16, 44, 45, 55]`. -/
theorem nonempty_algEquiv_monoidAlgebra_m11_pi :
    Nonempty (MonoidAlgebra ℂ M11 ≃ₐ[ℂ]
      Π i : Fin 10, Matrix (Fin (m11CharDeg i)) (Fin (m11CharDeg i)) ℂ) := by
  have : NeZero (Nat.card M11 : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨eW⟩⟩ := exists_algEquiv_pi_matrix ℂ M11
  have := hd
  have hirr : ∀ a : Fin n, (blockRepresentation eW a).IsIrreducible :=
    fun a ↦ isIrreducible_blockRepresentation eW a
  choose σ hσ using fun a : Fin n ↦
    ClassFunction.exists_nonempty_equiv (irreducibleRepresentation ℂ (G := M11))
      (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp) (blockRepresentation eW a)
  have hinj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    obtain ⟨φ⟩ := hσ a
    obtain ⟨ψ⟩ := hσ b
    have hφ : (blockRepresentation eW a).Equiv (irreducibleRepresentation ℂ (σ b)) := hab ▸ φ
    exact (isEmpty_equiv_blockRepresentation eW hne).elim (hφ.trans ψ.symm)
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin (Nat.card (ConjClasses M11))) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact eW.card_eq_card_conjClasses_of_pi_matrix
  let σEquiv : Fin n ≃ Fin (Nat.card (ConjClasses M11)) :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, hcard⟩)
  obtain ⟨eDeg, heDeg⟩ := exists_equiv_characterDegree_m11
  let τ : Fin n ≃ Fin 10 := σEquiv.trans eDeg.symm
  have hd_eq : ∀ i : Fin 10, d (τ.symm i) = m11CharDeg i := fun i ↦ by
    obtain ⟨φ⟩ := hσ (τ.symm i)
    have hrank := φ.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
    have hσi : σ (τ.symm i) = eDeg i := by
      change σEquiv (σEquiv.symm (eDeg i)) = eDeg i
      exact σEquiv.apply_symm_apply (eDeg i)
    rw [hrank, hσi, heDeg i]
  let e1 := eW.trans
    (AlgEquiv.piCongrLeft' ℂ (fun a : Fin n ↦ Matrix (Fin (d a)) (Fin (d a)) ℂ) τ)
  let e2 : (Π i : Fin 10, Matrix (Fin (d (τ.symm i))) (Fin (d (τ.symm i))) ℂ) ≃ₐ[ℂ]
      Π i : Fin 10, Matrix (Fin (m11CharDeg i)) (Fin (m11CharDeg i)) ℂ :=
    AlgEquiv.piCongrRight fun i ↦
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hd_eq i))
  exact ⟨e1.trans e2⟩

/-- Explicit Wedderburn decomposition of the complex group algebra $\mathbb{C}[M_{11}]$ as in
Example 3.1:
$$\mathbb{C}M_{11} \cong M_1(\mathbb{C}) \oplus M_{10}(\mathbb{C})^3 \oplus M_{11}(\mathbb{C})
  \oplus M_{16}(\mathbb{C})^2 \oplus M_{44}(\mathbb{C}) \oplus M_{45}(\mathbb{C})
  \oplus M_{55}(\mathbb{C}).$$ -/
theorem nonempty_algEquiv_monoidAlgebra_m11 :
    Nonempty (MonoidAlgebra ℂ M11 ≃ₐ[ℂ]
      Matrix (Fin 1) (Fin 1) ℂ ×
      (Fin 3 → Matrix (Fin 10) (Fin 10) ℂ) ×
      Matrix (Fin 11) (Fin 11) ℂ ×
      (Fin 2 → Matrix (Fin 16) (Fin 16) ℂ) ×
      Matrix (Fin 44) (Fin 44) ℂ ×
      Matrix (Fin 45) (Fin 45) ℂ ×
      Matrix (Fin 55) (Fin 55) ℂ) := by
  obtain ⟨e⟩ := nonempty_algEquiv_monoidAlgebra_m11_pi
  exact ⟨e.trans m11MatrixPiToProd⟩

/-- Exact group weight $\omega(M_{11}) = 218^2 / 7920 = 11881 / 1980$. -/
theorem groupWeight_m11 : groupWeight M11 = 11881 / 1980 := by
  rw [groupWeight_def, sum_characterDegree_m11, card_M11]
  norm_num

/-- Equivalent form $\omega(M_{11}) = 6 + 1/1980 = 6.00\overline{05}$ matching Example 3.1. -/
theorem groupWeight_m11_eq_six_add : groupWeight M11 = 6 + 1 / 1980 := by
  rw [groupWeight_m11]
  norm_num

/-- **Example 3.1**: every element $x \in M_{11}$ of order $5$ is a vanishing element over
$\mathbb{C}$, proved directly from the main centralizer bound via rationality,
$|C_{M_{11}}(x)| = 5$, and $\omega(M_{11}) = 11881 / 1980 > 5$. -/
theorem isVanishingElement_of_orderOf_eq_five_m11 {x : M11} (hx : orderOf x = 5) :
    IsVanishingElement ℂ x := by
  refine isVanishingElement_of_isRationalElement_of_card_centralizer_lt_groupWeight
    (isRationalElement_of_orderOf_eq_five hx) ?_
  rw [card_centralizer_of_orderOf_eq_five hx, groupWeight_m11]
  norm_num

/-- Concrete bundled witness for Example 3.1 on `TauCeti.Sporadic.M11`: there exists an element
$x \in M_{11}$ of order $5$ which is rational, has centralizer order $5 < \omega(M_{11}) =
11881 / 1980$, and is a vanishing element over $\mathbb{C}$. -/
theorem example_m11_five_element :
    ∃ x : M11,
      orderOf x = 5 ∧
      IsRationalElement x ∧
      Nat.card (Subgroup.centralizer ({x} : Set M11)) = 5 ∧
      groupWeight M11 = 11881 / 1980 ∧
      (Nat.card (Subgroup.centralizer ({x} : Set M11)) : ℚ) < groupWeight M11 ∧
      IsVanishingElement ℂ x := by
  refine ⟨m11Elem5, orderOf_m11Elem5, isRationalElement_of_orderOf_eq_five orderOf_m11Elem5,
    card_centralizer_of_orderOf_eq_five orderOf_m11Elem5, groupWeight_m11, ?_,
    isVanishingElement_of_orderOf_eq_five_m11 orderOf_m11Elem5⟩
  rw [card_centralizer_of_orderOf_eq_five orderOf_m11Elem5, groupWeight_m11]
  norm_num

end Papers.arxiv_2410_11313
