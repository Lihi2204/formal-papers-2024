module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Kornev, "$n$-valued Coset Groups
   and Dynamics", arXiv:2401.12718v1, https://arxiv.org/abs/2401.12718v1, DOI:
   https://doi.org/10.1134/S000143462407006X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.CosetGroup
public import Papers.arxiv_2401_12718.NValuedCompat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shared Free-Product Coset Group Framework for `arxiv-2401.12718`

This module sets up the canonical free-product groups
`FreeCyclicProduct m s = Monoid.CoprodI (fun _ : Fin s ↦ Multiplicative (ZMod m))` modeling
$(\mathbb{Z}/m\mathbb{Z})^{* s} = \langle a_1, \dots, a_s \mid a_1^m = \dots = a_s^m = 1 \rangle$,
the cyclic generator-permutation automorphism `cyclicShiftAut m s` of order dividing `s`, the
associated `s`-valued Buchstaber coset group `CyclicCosetGroup m s`, the canonical generator orbit
`cosetGen m s = [a_1, ..., a_s]`, and the normal-form word-length theory linking `leftMulGrowth`
to canonical normalized reduced words.

## Main declarations

* `Papers.arxiv_2401_12718.FreeCyclicProduct`: the free product $(\mathbb{Z}/m\mathbb{Z})^{*s}$.
* `Papers.arxiv_2401_12718.gen`: the `i`-th generator $a_i$ of order dividing `m`.
* `Papers.arxiv_2401_12718.cyclicShiftAut`, `Papers.arxiv_2401_12718.cyclicShiftHom`:
  the cyclic shift automorphism $a_i \mapsto a_{i+1}$ and induced $\mathbb{Z}/s\mathbb{Z}$-action.
* `Papers.arxiv_2401_12718.CyclicCosetGroup`, `Papers.arxiv_2401_12718.cosetGen`:
  the $s$-valued coset group $\mathbb{G}_\varphi((\mathbb{Z}/m\mathbb{Z})^{*s})$ and generator.
* `Papers.arxiv_2401_12718.wordLength`, `Papers.arxiv_2401_12718.CanonicalWord`:
  total syllable-exponent length on `Monoid.CoprodI.Word` and normal forms starting with $a_0$.
* `Papers.arxiv_2401_12718.cyclicCosetGroup_isCyclic`: cyclicity for `2 ≤ m` and `NeZero s`.
* `Papers.arxiv_2401_12718.leftMulGrowth_cosetGen_eq_one_add_sum`: unified counting identity
  $\xi_k = 1 + \sum_{\ell = 1}^k |\mathrm{CanonicalWord}(m, s, \ell)|$.

## Source correspondence

* Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`),
  Section 1 and Section 2.

## Formalization Notes

None in this foundational setup module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12718

open PaperLib.Group

/-- The free product $(\mathbb{Z}/m\mathbb{Z})^{* s}$ of `s` copies of the cyclic group
`Multiplicative (ZMod m)`. -/
abbrev FreeCyclicProduct (m s : ℕ) : Type :=
  Monoid.CoprodI (fun _ : Fin s ↦ Multiplicative (ZMod m))

/-- The `i`-th canonical generator $a_i$ of $(\mathbb{Z}/m\mathbb{Z})^{* s}$. -/
def gen (m s : ℕ) (i : Fin s) : FreeCyclicProduct m s :=
  Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i)
    (Multiplicative.ofAdd (1 : ZMod m))

/-- Unfolding formula for `gen`. -/
theorem gen_def (m s : ℕ) (i : Fin s) :
    gen m s i = Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i)
      (Multiplicative.ofAdd (1 : ZMod m)) := by
  rfl

/-- Every generator `gen m s i` satisfies `(gen m s i) ^ m = 1`. -/
@[simp]
theorem gen_pow_self (m s : ℕ) (i : Fin s) : (gen m s i) ^ m = 1 := by
  rw [gen_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
    map_one]

/-- Raising `gen m s i` to a natural power `k` yields the `i`-th summand element `ofAdd (k)`. -/
@[simp]
theorem gen_pow (m s : ℕ) (i : Fin s) (k : ℕ) :
    (gen m s i) ^ k = Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i)
      (Multiplicative.ofAdd (k : ZMod m)) := by
  rw [gen_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

section CyclicShift

variable (m s : ℕ) [NeZero s]

private def cyclicShiftHomAux : FreeCyclicProduct m s →* FreeCyclicProduct m s :=
  Monoid.CoprodI.lift fun i : Fin s ↦
    Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i + 1)

private def cyclicShiftInvAux : FreeCyclicProduct m s →* FreeCyclicProduct m s :=
  Monoid.CoprodI.lift fun i : Fin s ↦
    Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i - 1)

/-- The cyclic automorphism $\varphi$ of $(\mathbb{Z}/m\mathbb{Z})^{* s}$ sending the `i`-th
summand identically onto the `(i + 1)`-st summand (modulo `s`). -/
def cyclicShiftAut : MulAut (FreeCyclicProduct m s) where
  toFun := cyclicShiftHomAux m s
  invFun := cyclicShiftInvAux m s
  left_inv x := by
    have hcomp : (cyclicShiftInvAux m s).comp (cyclicShiftHomAux m s) = .id _ := by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext a
      simp [cyclicShiftHomAux, cyclicShiftInvAux]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : (cyclicShiftHomAux m s).comp (cyclicShiftInvAux m s) = .id _ := by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext a
      simp [cyclicShiftHomAux, cyclicShiftInvAux]
    exact DFunLike.congr_fun hcomp x
  map_mul' := (cyclicShiftHomAux m s).map_mul

/-- Action of `cyclicShiftAut` on a summand inclusion `Monoid.CoprodI.of`. -/
@[simp]
theorem cyclicShiftAut_of (i : Fin s) (a : Multiplicative (ZMod m)) :
    cyclicShiftAut m s
        (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a) =
      Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i + 1) a := by
  change cyclicShiftHomAux m s
      (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a) = _
  simp [cyclicShiftHomAux]

/-- Action of `cyclicShiftAut` on canonical generators: $\varphi(a_i) = a_{i+1}$. -/
@[simp]
theorem cyclicShiftAut_gen (i : Fin s) :
    cyclicShiftAut m s (gen m s i) = gen m s (i + 1) := by
  rw [gen_def, gen_def, cyclicShiftAut_of]

/-- Iterated action of `cyclicShiftAut` on a summand inclusion shifts the index by `k`. -/
@[simp]
theorem cyclicShiftAut_pow_of (k : ℕ) (i : Fin s) (a : Multiplicative (ZMod m)) :
    ((cyclicShiftAut m s) ^ k)
        (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a) =
      Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m))
        (i := i + Fin.ofNat s k) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, cyclicShiftAut_of, add_assoc]
    have hsucc : Fin.ofNat s (k + 1) = Fin.ofNat s k + 1 := by
      ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [hsucc]

/-- Iterated action of `cyclicShiftAut` on canonical generators. -/
@[simp]
theorem cyclicShiftAut_pow_gen (k : ℕ) (i : Fin s) :
    ((cyclicShiftAut m s) ^ k) (gen m s i) = gen m s (i + Fin.ofNat s k) := by
  rw [gen_def, gen_def, cyclicShiftAut_pow_of]

/-- The `s`-th power of `cyclicShiftAut m s` is the identity automorphism. -/
@[simp]
theorem cyclicShiftAut_pow_self : (cyclicShiftAut m s) ^ s = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply Monoid.CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro a
  change ((cyclicShiftAut m s) ^ s)
      (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a) =
    Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a
  rw [cyclicShiftAut_pow_of]
  have hs0 : Fin.ofNat s s = 0 := by
    ext
    simp [Fin.ofNat]
  rw [hs0, add_zero]

/-- The group homomorphism $\mathbb{Z}/s\mathbb{Z} \to \mathrm{Aut}((\mathbb{Z}/m\mathbb{Z})^{*s})$
generated by `cyclicShiftAut m s`. -/
def cyclicShiftHom : Multiplicative (Fin s) →* MulAut (FreeCyclicProduct m s) :=
  NValuedGroup.multiplicativeFinAutHom (cyclicShiftAut m s) s (cyclicShiftAut_pow_self m s)

/-- Action of `cyclicShiftHom` on a summand inclusion shifts the index by `k : Fin s`. -/
@[simp]
theorem cyclicShiftHom_of (k i : Fin s) (a : Multiplicative (ZMod m)) :
    cyclicShiftHom m s (Multiplicative.ofAdd k)
        (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a) =
      Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i + k) a := by
  rw [cyclicShiftHom, NValuedGroup.multiplicativeFinAutHom_apply, cyclicShiftAut_pow_of]
  have hk : Fin.ofNat s k.val = k := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]
  rw [hk]

/-- Action of `cyclicShiftHom` on canonical generators. -/
@[simp]
theorem cyclicShiftHom_gen (k i : Fin s) :
    cyclicShiftHom m s (Multiplicative.ofAdd k) (gen m s i) = gen m s (i + k) := by
  rw [gen_def, gen_def, cyclicShiftHom_of]

/-- The `s`-valued Buchstaber coset group $\mathbb{G}_\varphi((\mathbb{Z}/m\mathbb{Z})^{* s})$. -/
abbrev CyclicCosetGroup : Type :=
  NValuedGroup.CosetAutQuot (cyclicShiftHom m s)

/-- The orbit projection $\pi : (\mathbb{Z}/m\mathbb{Z})^{* s} \to \mathbb{G}_\varphi$. -/
def cosetProj (g : FreeCyclicProduct m s) : CyclicCosetGroup m s :=
  NValuedGroup.cosetAutProj (cyclicShiftHom m s) g

/-- Unfolding formula for `cosetProj`. -/
theorem cosetProj_def (g : FreeCyclicProduct m s) :
    cosetProj m s g = NValuedGroup.cosetAutProj (cyclicShiftHom m s) g := by
  rfl

/-- The distinguished generator orbit $g = [a_1, \dots, a_s]$ of `CyclicCosetGroup m s`. -/
def cosetGen : CyclicCosetGroup m s :=
  cosetProj m s (gen m s 0)

/-- Unfolding formula for `cosetGen`. -/
theorem cosetGen_def : cosetGen m s = cosetProj m s (gen m s 0) := by
  rfl

/-- Every generator `gen m s i` projects to `cosetGen m s`. -/
@[simp]
theorem cosetProj_gen (i : Fin s) : cosetProj m s (gen m s i) = cosetGen m s := by
  rw [cosetGen_def, cosetProj_def, cosetProj_def]
  have h : cyclicShiftHom m s (Multiplicative.ofAdd i) (gen m s 0) = gen m s i := by
    rw [cyclicShiftHom_gen, zero_add]
  rw [← h, NValuedGroup.cosetAutProj_apply]

/-- Projection is invariant under `cyclicShiftAut`. -/
@[simp]
theorem cosetProj_cyclicShiftAut (g : FreeCyclicProduct m s) :
    cosetProj m s (cyclicShiftAut m s g) = cosetProj m s g := by
  rw [cosetProj_def, cosetProj_def]
  have h : cyclicShiftHom m s (Multiplicative.ofAdd (1 : Fin s)) g = cyclicShiftAut m s g := by
    rw [cyclicShiftHom, NValuedGroup.multiplicativeFinAutHom_apply]
    have h1 : (1 : Fin s).val = 1 % s := rfl
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne s)) with hs1 | hs1
    · have : Subsingleton (Fin s) := by
        rw [← hs1]
        infer_instance
      have h0 : (1 : Fin s) = 0 := Subsingleton.elim _ _
      have hpow : cyclicShiftAut m s = 1 := by
        simpa [← hs1] using cyclicShiftAut_pow_self m s
      simp [h0, hpow]
    · rw [h1, Nat.mod_eq_of_lt hs1, pow_one]
  rw [← h, NValuedGroup.cosetAutProj_apply]

/-- Equality of coset projections holds iff representatives differ by some cyclic shift. -/
theorem cosetProj_eq_iff {x y : FreeCyclicProduct m s} :
    cosetProj m s x = cosetProj m s y ↔
      ∃ k : Fin s, cyclicShiftHom m s (Multiplicative.ofAdd k) y = x := by
  rw [cosetProj_def, cosetProj_def, NValuedGroup.cosetAutProj_eq_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨Multiplicative.toAdd h, hh⟩,
    fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, hk⟩⟩

end CyclicShift

section WordLength

variable {m s : ℕ}

/-- Abbreviated reduced-word type for `FreeCyclicProduct m s`. -/
abbrev ReducedWord (m s : ℕ) : Type :=
  Monoid.CoprodI.Word (fun _ : Fin s ↦ Multiplicative (ZMod m))

/-- `Word.equiv` is the left inverse of `Word.prod`. -/
@[scoped simp]
theorem wordEquiv_prod (w : ReducedWord m s) :
    Monoid.CoprodI.Word.equiv (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) w.prod = w :=
  Monoid.CoprodI.Word.equiv.apply_symm_apply w

/-- `Word.prod` is the right inverse of `Word.equiv`. -/
@[scoped simp]
theorem prod_wordEquiv (g : FreeCyclicProduct m s) :
    (Monoid.CoprodI.Word.equiv g).prod = g :=
  Monoid.CoprodI.Word.equiv.symm_apply_apply g

/-- Total letter length of a syllable list over `Multiplicative (ZMod m)`, summing canonical
representatives `a.val ∈ {0, ..., m - 1}`. -/
def syllableListLength (l : List (Σ _ : Fin s, Multiplicative (ZMod m))) : ℕ :=
  (l.map fun x ↦ (Multiplicative.toAdd x.2).val).sum

/-- Unfolding formula for `syllableListLength`. -/
theorem syllableListLength_def (l : List (Σ _ : Fin s, Multiplicative (ZMod m))) :
    syllableListLength l = (l.map fun x ↦ (Multiplicative.toAdd x.2).val).sum := by
  rfl

/-- The empty syllable list has length zero. -/
@[simp]
theorem syllableListLength_nil :
    syllableListLength ([] : List (Σ _ : Fin s, Multiplicative (ZMod m))) = 0 := by
  rfl

/-- Prepending a syllable adds its canonical exponent to `syllableListLength`. -/
@[simp]
theorem syllableListLength_cons (x : Σ _ : Fin s, Multiplicative (ZMod m))
    (l : List (Σ _ : Fin s, Multiplicative (ZMod m))) :
    syllableListLength (x :: l) = (Multiplicative.toAdd x.2).val + syllableListLength l := by
  rfl

/-- Normal-form letter length of an element `g : FreeCyclicProduct m s`. -/
def wordLength (g : FreeCyclicProduct m s) : ℕ :=
  syllableListLength (Monoid.CoprodI.Word.equiv g).toList

/-- Unfolding formula for `wordLength`. -/
theorem wordLength_def (g : FreeCyclicProduct m s) :
    wordLength g = syllableListLength (Monoid.CoprodI.Word.equiv g).toList := by
  rfl

/-- The identity element has word length `0`. -/
@[simp]
theorem wordLength_one : wordLength (1 : FreeCyclicProduct m s) = 0 := by
  have heq : Monoid.CoprodI.Word.equiv (1 : FreeCyclicProduct m s) = Monoid.CoprodI.Word.empty :=
    (Monoid.CoprodI.Word.equiv.eq_symm_apply).1 Monoid.CoprodI.Word.prod_empty.symm
  rw [wordLength_def, heq]
  rfl

private theorem list_length_le_syllableListLength (w : ReducedWord m s) :
    w.toList.length ≤ syllableListLength w.toList := by
  have hmem : ∀ l : List (Σ _ : Fin s, Multiplicative (ZMod m)),
      (∀ x ∈ l, x.2 ≠ 1) → l.length ≤ syllableListLength l := by
    intro l hl
    induction l with
    | nil => simp
    | cons x t ih =>
      have hx : 1 ≤ (Multiplicative.toAdd x.2).val := by
        have hne : Multiplicative.toAdd x.2 ≠ 0 := by
          intro h0
          exact hl x List.mem_cons_self (by simpa using congrArg Multiplicative.ofAdd h0)
        exact Nat.pos_of_ne_zero fun hv ↦ hne ((ZMod.val_eq_zero _).1 hv)
      have ht := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, syllableListLength_cons]
      omega
  exact hmem w.toList w.ne_one

/-- An element has word length `0` iff it is the identity. -/
@[simp]
theorem wordLength_eq_zero_iff {g : FreeCyclicProduct m s} :
    wordLength g = 0 ↔ g = 1 := by
  constructor
  · intro h0
    have hlen := list_length_le_syllableListLength (Monoid.CoprodI.Word.equiv g)
    rw [← wordLength_def, h0] at hlen
    have hnil : (Monoid.CoprodI.Word.equiv g).toList = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hw : Monoid.CoprodI.Word.equiv g = Monoid.CoprodI.Word.empty := by
      cases h : Monoid.CoprodI.Word.equiv g
      rw [h] at hnil
      simp only at hnil
      subst hnil
      rfl
    have hprod := congrArg Monoid.CoprodI.Word.prod hw
    simpa [prod_wordEquiv, Monoid.CoprodI.Word.prod_empty] using hprod
  · rintro rfl
    exact wordLength_one

private theorem isChain_map_shift (k : Fin s)
    (l : List (Σ _ : Fin s, Multiplicative (ZMod m)))
    (h : l.IsChain fun a b ↦ a.1 ≠ b.1) :
    (l.map fun x ↦ (⟨x.1 + k, x.2⟩ : Σ _ : Fin s, Multiplicative (ZMod m))).IsChain
      fun a b ↦ a.1 ≠ b.1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.isChain_cons_cons] at h
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      refine ⟨fun heq ↦ h.1 (add_right_cancel heq), ?_⟩
      simpa [List.map_cons] using ih h.2

/-- Shifting every syllable index of a reduced word by `k : Fin s`. -/
def shiftWord (k : Fin s) (w : ReducedWord m s) : ReducedWord m s where
  toList := w.toList.map fun x ↦ ⟨x.1 + k, x.2⟩
  ne_one := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨x, hx, rfl⟩
    exact w.ne_one x hx
  chain_ne := isChain_map_shift k w.toList w.chain_ne

/-- Shifting a reduced word preserves its total syllable length. -/
@[simp]
theorem syllableListLength_shiftWord (k : Fin s) (w : ReducedWord m s) :
    syllableListLength (shiftWord k w).toList = syllableListLength w.toList := by
  simp [syllableListLength, shiftWord, List.map_map, Function.comp_def]

/-- Shifting a reduced word shifts its first syllable index by `k`. -/
@[simp]
theorem fstIdx_shiftWord (k : Fin s) (w : ReducedWord m s) :
    (shiftWord k w).fstIdx = w.fstIdx.map (· + k) := by
  cases h : w.toList with
  | nil =>
    simp [Monoid.CoprodI.Word.fstIdx, shiftWord, h]
  | cons x t =>
    simp [Monoid.CoprodI.Word.fstIdx, shiftWord, h]

/-- Shifting a reduced word by `0` leaves it unchanged. -/
@[simp]
theorem shiftWord_zero [NeZero s] (w : ReducedWord m s) : shiftWord (0 : Fin s) w = w := by
  cases w
  simp [shiftWord]

/-- `shiftWord` is compatible with `cyclicShiftHom` via `Word.prod`. -/
theorem prod_shiftWord [NeZero s] (k : Fin s) (w : ReducedWord m s) :
    (shiftWord k w).prod = cyclicShiftHom m s (Multiplicative.ofAdd k) w.prod := by
  have hprod : ∀ l : List (Σ _ : Fin s, Multiplicative (ZMod m)),
      (l.map fun x ↦
          Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := x.1 + k) x.2).prod
        = cyclicShiftHom m s (Multiplicative.ofAdd k)
          (l.map fun x ↦
            Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := x.1) x.2).prod :=
    by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp [List.map_cons, List.prod_cons, map_mul, cyclicShiftHom_of, ih]
  simpa [Monoid.CoprodI.Word.prod, shiftWord, List.map_map, Function.comp_def] using
    hprod w.toList

/-- `Word.equiv` intertwines `cyclicShiftHom` with `shiftWord`. -/
@[simp]
theorem equiv_cyclicShiftHom [NeZero s] (k : Fin s) (g : FreeCyclicProduct m s) :
    Monoid.CoprodI.Word.equiv (cyclicShiftHom m s (Multiplicative.ofAdd k) g) =
      shiftWord k (Monoid.CoprodI.Word.equiv g) := by
  apply Monoid.CoprodI.Word.equiv.symm.injective
  rw [Monoid.CoprodI.Word.equiv.symm_apply_apply]
  change cyclicShiftHom m s (Multiplicative.ofAdd k) g =
    (shiftWord k (Monoid.CoprodI.Word.equiv g)).prod
  rw [prod_shiftWord, prod_wordEquiv]

/-- `wordLength` is invariant under the cyclic shift action. -/
@[simp]
theorem wordLength_cyclicShiftHom [NeZero s] (h : Multiplicative (Fin s))
    (g : FreeCyclicProduct m s) :
    wordLength (cyclicShiftHom m s h g) = wordLength g := by
  rw [wordLength_def, wordLength_def]
  have heq : h = Multiplicative.ofAdd (Multiplicative.toAdd h) := rfl
  rw [heq, equiv_cyclicShiftHom, syllableListLength_shiftWord]

private theorem wordLength_of_mul_le (i : Fin s) (g : FreeCyclicProduct m s) :
    wordLength (gen m s i * g) ≤ wordLength g + 1 := by
  set w := Monoid.CoprodI.Word.equiv g
  let a : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
  have heq : Monoid.CoprodI.Word.equiv (gen m s i * g) =
      Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a • w := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    rw [Monoid.CoprodI.Word.equiv.symm_apply_apply]
    change gen m s i * g =
      (Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := i) a • w).prod
    rw [Monoid.CoprodI.Word.prod_smul, gen_def, prod_wordEquiv]
  rw [wordLength_def, wordLength_def, heq, Monoid.CoprodI.Word.of_smul_def]
  set p := Monoid.CoprodI.Word.equivPair i w
  have hw_eq : w = Monoid.CoprodI.Word.rcons p :=
    ((Monoid.CoprodI.Word.equivPair i).symm_apply_apply w).symm
  have hrcons_len : ∀ (q : Monoid.CoprodI.Word.Pair (fun _ : Fin s ↦ Multiplicative (ZMod m)) i),
      syllableListLength (Monoid.CoprodI.Word.rcons q).toList =
        (Multiplicative.toAdd q.head).val + syllableListLength q.tail.toList := by
    intro q
    by_cases h1 : q.head = 1
    · have htoList : (Monoid.CoprodI.Word.rcons q).toList = q.tail.toList := by
        simp [Monoid.CoprodI.Word.rcons, h1]
      rw [htoList, h1, toAdd_one, ZMod.val_zero, zero_add]
    · have htoList : (Monoid.CoprodI.Word.rcons q).toList = ⟨i, q.head⟩ :: q.tail.toList := by
        simp [Monoid.CoprodI.Word.rcons, h1]
      rw [htoList, syllableListLength_cons]
  rw [hrcons_len]
  change (Multiplicative.toAdd (a * p.head)).val + syllableListLength p.tail.toList ≤
    syllableListLength w.toList + 1
  rw [hw_eq, hrcons_len]
  have hadd : (Multiplicative.toAdd (a * p.head)).val ≤
      (Multiplicative.toAdd p.head).val + 1 := by
    change (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod m) * p.head)).val ≤ _
    rw [toAdd_mul, toAdd_ofAdd, add_comm]
    calc
      (Multiplicative.toAdd p.head + (1 : ZMod m)).val
          ≤ (Multiplicative.toAdd p.head).val + (1 : ZMod m).val := ZMod.val_add_le _ _
      _ ≤ (Multiplicative.toAdd p.head).val + 1 := by
        have h1 : (1 : ZMod m).val ≤ 1 := by
          simpa using (ZMod.val_natCast (n := m) 1).le.trans (Nat.mod_le 1 m)
        omega
  omega

/-- Multiplying on the left by any generator increases `wordLength` by at most `1`. -/
theorem wordLength_gen_mul_le (i : Fin s) (g : FreeCyclicProduct m s) :
    wordLength (gen m s i * g) ≤ wordLength g + 1 :=
  wordLength_of_mul_le i g

/-- A product of `k` shifted copies of `gen m s 0` has word length at most `k`. -/
theorem wordLength_prod_ofFn_le [NeZero s] {k : ℕ}
    (hs : Fin k → Multiplicative (Fin s)) :
    wordLength (List.ofFn fun j ↦ cyclicShiftHom m s (hs j) (gen m s 0)).prod ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hhead : cyclicShiftHom m s (hs 0) (gen m s 0) =
        gen m s (Multiplicative.toAdd (hs 0)) := by
      simpa using cyclicShiftHom_gen m s (Multiplicative.toAdd (hs 0)) 0
    rw [hhead]
    exact (wordLength_gen_mul_le _ _).trans (Nat.add_le_add_right (ih (hs ∘ Fin.succ)) 1)

/-- Every element `g : FreeCyclicProduct m s` is a product of `wordLength g` generators. -/
theorem exists_ofFn_eq_of_wordLength [NeZero m] [NeZero s] (g : FreeCyclicProduct m s) :
    ∃ hs : Fin (wordLength g) → Multiplicative (Fin s),
      (List.ofFn fun j ↦ cyclicShiftHom m s (hs j) (gen m s 0)).prod = g := by
  have hword : ∀ l : List (Σ _ : Fin s, Multiplicative (ZMod m)),
      ∃ hs : Fin (syllableListLength l) → Multiplicative (Fin s),
        (List.ofFn fun j ↦ cyclicShiftHom m s (hs j) (gen m s 0)).prod =
          (l.map fun x ↦
            Monoid.CoprodI.of (M := fun _ : Fin s ↦ Multiplicative (ZMod m)) (i := x.1) x.2).prod :=
    by
    intro l
    induction l with
    | nil =>
      refine ⟨Fin.elim0, ?_⟩
      simp
    | cons x t ih =>
      rcases ih with ⟨hs_t, hst⟩
      set e := (Multiplicative.toAdd x.2).val
      let hs_x : Fin e → Multiplicative (Fin s) := fun _ ↦ Multiplicative.ofAdd x.1
      refine ⟨Fin.append hs_x hs_t, ?_⟩
      change (List.ofFn fun j : Fin (e + syllableListLength t) ↦
          cyclicShiftHom m s (Fin.append hs_x hs_t j) (gen m s 0)).prod = _
      have hfun : (fun j : Fin (e + syllableListLength t) ↦
          cyclicShiftHom m s (Fin.append hs_x hs_t j) (gen m s 0)) =
          Fin.append (fun j : Fin e ↦ cyclicShiftHom m s (hs_x j) (gen m s 0))
            (fun j : Fin (syllableListLength t) ↦ cyclicShiftHom m s (hs_t j) (gen m s 0)) := by
        funext j
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · simp
        · simp
      rw [hfun, List.ofFn_fin_append, List.prod_append, hst]
      have hconst : (List.ofFn fun _ : Fin e ↦
          cyclicShiftHom m s (Multiplicative.ofAdd x.1) (gen m s 0)) =
          List.replicate e (gen m s x.1) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp [cyclicShiftHom_gen]
      rw [hconst, List.prod_replicate, gen_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]
      rfl
  rcases hword (Monoid.CoprodI.Word.equiv g).toList with ⟨hs, hhs⟩
  refine ⟨hs, ?_⟩
  change (List.ofFn fun j : Fin (syllableListLength (Monoid.CoprodI.Word.equiv g).toList) ↦
      cyclicShiftHom m s (hs j) (gen m s 0)).prod = g
  rw [hhs]
  exact prod_wordEquiv g

/-- Any element `g` lies in the `(wordLength g)`-th power of `cosetGen m s`. -/
theorem cosetProj_mem_nvPow_wordLength [NeZero m] [NeZero s] (g : FreeCyclicProduct m s) :
    cosetProj m s g ∈
      NValuedGroup.nvPow (n := Fintype.card (Multiplicative (Fin s)))
        (cosetGen m s) (wordLength g) := by
  rw [cosetGen_def, cosetProj_def, cosetProj_def, NValuedGroup.mem_cosetAutQuot_nvPow]
  rcases exists_ofFn_eq_of_wordLength g with ⟨hs, hhs⟩
  exact ⟨hs, by rw [hhs]⟩

/-- The `s`-valued coset group `CyclicCosetGroup m s` is cyclic whenever `2 ≤ m` and `NeZero s`. -/
theorem cyclicCosetGroup_isCyclic [NeZero s] (hm : 2 ≤ m) :
    NValuedGroup.IsCyclic (CyclicCosetGroup m s) (Fintype.card (Multiplicative (Fin s))) := by
  have : NeZero m := ⟨by omega⟩
  apply NValuedGroup.cosetAutQuot_isCyclic_of_forall_exists (cyclicShiftHom m s) (gen m s 0)
  intro y
  by_cases hy : y = 1
  · subst hy
    refine ⟨m, by omega, fun _ ↦ 1, ?_⟩
    have hprod : (List.ofFn fun _ : Fin m ↦ cyclicShiftHom m s 1 (gen m s 0)).prod =
        (gen m s 0) ^ m := by
      have hlist : (List.ofFn fun _ : Fin m ↦ cyclicShiftHom m s 1 (gen m s 0)) =
          List.replicate m (gen m s 0) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp
      rw [hlist, List.prod_replicate]
    rw [hprod, gen_pow_self]
  · have hpos : 0 < wordLength y := Nat.pos_of_ne_zero fun h0 ↦ hy (wordLength_eq_zero_iff.1 h0)
    rcases exists_ofFn_eq_of_wordLength y with ⟨hs, hhs⟩
    exact ⟨wordLength y, hpos, hs, by rw [hhs]⟩

/-- Reachability characterization: `z` belongs to the `k`-step growth ball of `cosetGen m s` iff
`z` has a representative of normal-form word length at most `k`. -/
theorem mem_leftMulGrowthFinset_cosetGen_iff [NeZero m] [NeZero s] (k : ℕ)
    (z : CyclicCosetGroup m s) :
    z ∈ NValuedGroup.leftMulGrowthFinset (n := Fintype.card (Multiplicative (Fin s)))
        (cosetGen m s) k ↔
      ∃ g : FreeCyclicProduct m s, cosetProj m s g = z ∧ wordLength g ≤ k := by
  rw [NValuedGroup.mem_leftMulGrowthFinset]
  constructor
  · rintro ⟨i, hik, hi⟩
    rw [cosetGen_def, cosetProj_def, NValuedGroup.mem_cosetAutQuot_nvPow] at hi
    rcases hi with ⟨hs, rfl⟩
    exact ⟨(List.ofFn fun j ↦ cyclicShiftHom m s (hs j) (gen m s 0)).prod, rfl,
      (wordLength_prod_ofFn_le hs).trans hik⟩
  · rintro ⟨g, rfl, hgk⟩
    exact ⟨wordLength g, hgk, cosetProj_mem_nvPow_wordLength g⟩

/-- Canonical reduced words of length `l` in $(\mathbb{Z}/m\mathbb{Z})^{* s}$ whose leading
syllable lies in the `0`-th summand (unique representative of each nontrivial cyclic orbit). -/
abbrev CanonicalWord (m s l : ℕ) [NeZero s] : Type :=
  { w : ReducedWord m s // w.fstIdx = some 0 ∧ syllableListLength w.toList = l }

private theorem canonicalWord_finite [NeZero m] [NeZero s] (l : ℕ) :
    Finite (CanonicalWord m s l) := by
  let f : CanonicalWord m s l → (Σ n : Fin (l + 1), Fin n.val → Fin s × ZMod m) :=
    fun w ↦
      ⟨⟨w.1.toList.length,
          Nat.lt_succ_of_le ((list_length_le_syllableListLength w.1).trans w.2.2.le)⟩,
        fun j ↦ let x := w.1.toList[j.val]'j.isLt; (x.1, Multiplicative.toAdd x.2)⟩
  have hsigma : ∀ (p₁ p₂ : Σ n : Fin (l + 1), Fin n.val → Fin s × ZMod m),
      p₁ = p₂ → ∀ (j : ℕ) (h1 : j < p₁.1.val) (h2 : j < p₂.1.val),
        p₁.2 ⟨j, h1⟩ = p₂.2 ⟨j, h2⟩ := by
    rintro p₁ _ rfl j h1 h2
    rfl
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    have hlen : w₁.1.toList.length = w₂.1.toList.length :=
      congrArg (fun p ↦ p.1.val) h
    have hlist : w₁.1.toList = w₂.1.toList := by
      apply List.ext_getElem hlen
      intro j hj1 hj2
      have hfn := hsigma (f w₁) (f w₂) h j hj1 hj2
      rcases Prod.mk.inj hfn with ⟨h1, h2⟩
      have h2' : (w₁.1.toList[j]'hj1).2 = (w₂.1.toList[j]'hj2).2 :=
        Multiplicative.toAdd.injective h2
      exact Sigma.ext h1 (heq_of_eq h2')
    apply Subtype.ext
    cases hw₁ : w₁.1
    cases hw₂ : w₂.1
    rw [hw₁, hw₂] at hlist
    simp only at hlist
    subst hlist
    rfl
  exact Finite.of_injective f hf

/-- Every `CanonicalWord m s l` is finite. -/
instance instFiniteCanonicalWord [NeZero m] [NeZero s] (l : ℕ) :
    Finite (CanonicalWord m s l) :=
  canonicalWord_finite l

/-- Unified growth formula for $(\mathbb{Z}/m\mathbb{Z})^{* s}$ under cyclic generator permutation:
$\xi_k = 1 + \sum_{\ell = 1}^k |\mathrm{CanonicalWord}(m, s, \ell)|$. -/
theorem leftMulGrowth_cosetGen_eq_one_add_sum (m s : ℕ) [NeZero m] [NeZero s] (k : ℕ) :
    NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen m s) k =
      1 + ∑ l ∈ Finset.Icc 1 k, Nat.card (CanonicalWord m s l) := by
  classical
  have : ∀ l : Finset.Icc 1 k, Fintype (CanonicalWord m s l.1) :=
    fun l ↦ Fintype.ofFinite (CanonicalWord m s l.1)
  let S := NValuedGroup.leftMulGrowthFinset (n := Fintype.card (Multiplicative (Fin s)))
    (cosetGen m s) k
  let φ : Unit ⊕ (Σ l : Finset.Icc 1 k, CanonicalWord m s l.1) → S := fun x ↦
    match x with
    | Sum.inl () =>
      ⟨cosetProj m s 1, (mem_leftMulGrowthFinset_cosetGen_iff k _).2 ⟨1, rfl, by simp⟩⟩
    | Sum.inr ⟨⟨l, hl⟩, w⟩ =>
      ⟨cosetProj m s w.1.prod, (mem_leftMulGrowthFinset_cosetGen_iff k _).2
        ⟨w.1.prod, rfl, by
          rw [wordLength_def, wordEquiv_prod]
          exact w.2.2.le.trans (Finset.mem_Icc.1 hl).2⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ hx
      have hval : (φ x₁).1 = (φ x₂).1 := congrArg Subtype.val hx
      cases x₁ with
      | inl u₁ =>
        cases x₂ with
        | inl u₂ => rfl
        | inr p₂ =>
          rcases p₂ with ⟨⟨l₂, hl₂⟩, w₂⟩
          have h1 : w₂.1.prod = 1 :=
            (NValuedGroup.cosetAutProj_eq_one_iff (cyclicShiftHom m s)).1 hval.symm
          have hlen0 : syllableListLength w₂.1.toList = 0 := by
            have := congrArg (wordLength (m := m) (s := s)) h1
            rw [wordLength_def, wordEquiv_prod, wordLength_one] at this
            exact this
          have hge1 : 1 ≤ l₂ := (Finset.mem_Icc.1 hl₂).1
          have hw2 : syllableListLength w₂.1.toList = l₂ := w₂.2.2
          omega
      | inr p₁ =>
        cases x₂ with
        | inl u₂ =>
          rcases p₁ with ⟨⟨l₁, hl₁⟩, w₁⟩
          have h1 : w₁.1.prod = 1 :=
            (NValuedGroup.cosetAutProj_eq_one_iff (cyclicShiftHom m s)).1 hval
          have hlen0 : syllableListLength w₁.1.toList = 0 := by
            have := congrArg (wordLength (m := m) (s := s)) h1
            rw [wordLength_def, wordEquiv_prod, wordLength_one] at this
            exact this
          have hge1 : 1 ≤ l₁ := (Finset.mem_Icc.1 hl₁).1
          have hw1 : syllableListLength w₁.1.toList = l₁ := w₁.2.2
          omega
        | inr p₂ =>
          rcases p₁ with ⟨⟨l₁, hl₁⟩, w₁⟩
          rcases p₂ with ⟨⟨l₂, hl₂⟩, w₂⟩
          rcases (cosetProj_eq_iff m s).1 hval with ⟨r, hr⟩
          have hw : shiftWord r w₂.1 = w₁.1 := by
            have h1 := congrArg Monoid.CoprodI.Word.equiv hr
            rw [equiv_cyclicShiftHom, wordEquiv_prod, wordEquiv_prod] at h1
            exact h1
          have hfst := congrArg Monoid.CoprodI.Word.fstIdx hw
          rw [fstIdx_shiftWord, w₁.2.1, w₂.2.1] at hfst
          simp only [Option.map_some, Option.some.injEq, zero_add] at hfst
          subst hfst
          have hweq : w₂.1 = w₁.1 := by
            simpa [shiftWord_zero] using hw
          have hleq : l₁ = l₂ := by
            have hw1 : syllableListLength w₁.1.toList = l₁ := w₁.2.2
            have hw2 : syllableListLength w₂.1.toList = l₂ := w₂.2.2
            rw [← hw1, ← hw2, hweq]
          subst hleq
          have : w₁ = w₂ := Subtype.ext hweq.symm
          subst this
          rfl
    · rintro ⟨z, hz⟩
      rcases (mem_leftMulGrowthFinset_cosetGen_iff k z).1 hz with ⟨g, rfl, hgk⟩
      by_cases hg : g = 1
      · subst hg
        exact ⟨Sum.inl (), rfl⟩
      · set w := Monoid.CoprodI.Word.equiv g
        have hlen_pos : 1 ≤ wordLength g :=
          Nat.pos_of_ne_zero fun h0 ↦ hg (wordLength_eq_zero_iff.1 h0)
        have hne_nil : w.toList ≠ [] := by
          intro hnil
          have h0 : wordLength g = 0 := by
            rw [wordLength_def]
            change syllableListLength w.toList = 0
            rw [hnil]
            rfl
          omega
        obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hne_nil
        have hfst : w.fstIdx = some x.1 := by
          simp [Monoid.CoprodI.Word.fstIdx, hxt]
        let w' : ReducedWord m s := shiftWord (-x.1) w
        have hfst' : w'.fstIdx = some 0 := by
          simp [w', fstIdx_shiftWord, hfst]
        have hlen' : syllableListLength w'.toList = wordLength g := by
          simp [w', wordLength_def, w]
        have hmem_Icc : wordLength g ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hlen_pos, hgk⟩
        refine ⟨Sum.inr ⟨⟨wordLength g, hmem_Icc⟩, ⟨w', hfst', hlen'⟩⟩, ?_⟩
        apply Subtype.ext
        change cosetProj m s w'.prod = cosetProj m s g
        rw [prod_shiftWord, prod_wordEquiv, cosetProj_def, cosetProj_def,
          NValuedGroup.cosetAutProj_apply]
  have hcard : Fintype.card (Unit ⊕ (Σ l : Finset.Icc 1 k, CanonicalWord m s l.1)) =
      Fintype.card S := Fintype.card_of_bijective hbij
  have hS : Fintype.card S =
      NValuedGroup.leftMulGrowth (n := Fintype.card (Multiplicative (Fin s))) (cosetGen m s) k :=
    Fintype.card_coe S
  rw [← hS, ← hcard, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Icc 1 k) (fun l ↦ Nat.card (CanonicalWord m s l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Nat.card_eq_fintype_card).symm

end WordLength

end Papers.arxiv_2401_12718
