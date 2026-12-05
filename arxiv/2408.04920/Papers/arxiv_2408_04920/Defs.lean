module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Kazushi Taketsugu, Yuto
   Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski, "Tight bounds on the number of
   non-equivalent parameterized squares in a word", arXiv:2408.04920,
   https://arxiv.org/abs/2408.04920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Sign

/-!
# Core Definitions for Parameterized Squares and Parameterized Periods

Core definitions and foundational API for `arXiv:2408.04920` ("On the Number of Non-equivalent
Parameterized Squares in a String", `main.tex`, Section 2):

- Effective alphabet `alphabet s` ($\Sigma_s$), primitive strings `IsPrimitive`, and substrings
  `substrings s` ($\mathsf{Substr}(s)$).
- Parameterized equivalence `ParameterizedEquiv` ($\approx$), parameterized squares
  `IsParameterizedSquare`, strict parameterized squares `IsStrictParameterizedSquare`, and
  non-equivalent square counts `numNonEquivParameterizedSquares` ($\mathit{PS}(s)$) and
  `numNonEquivStrictParameterizedSquares` ($\mathit{PS}'(s)$).
- Parameterized periods `IsPPeriodBy` ($p \parallel_f s$), `IsPPeriod` ($p \parallel s$),
  smallest p-period `minPPeriod` ($\mathrm{p}(s)$), and unique parameterized square prefixes
  `uniquePSquarePrefixes`.
- Fact 1 (`fac:permutation`: `perm_eq_prod_swaps`, `perm_prod_swaps_parity_unique`),
  Fact 2 (`isPPeriodBy_getElem`), and `ParameterizedSquaresLinearConjecture` (Section 4).
-/

public section

namespace Papers.arxiv_2408_04920

section Strings

variable {α : Type*}

/-- The finite set $\Sigma_s$ of distinct characters occurring in a string `s`. -/
def alphabet [DecidableEq α] (s : List α) : Finset α :=
  s.toFinset

/-- A character belongs to `alphabet s` iff it occurs in `s`. -/
@[simp]
theorem mem_alphabet_iff [DecidableEq α] {s : List α} {c : α} :
    c ∈ alphabet s ↔ c ∈ s :=
  List.mem_toFinset

/-- The alphabet of the empty string is empty. -/
@[simp]
theorem alphabet_nil [DecidableEq α] : alphabet ([] : List α) = ∅ := by
  simp only [alphabet, List.toFinset_nil]

/-- The alphabet of a cons list inserts the head into the tail's alphabet. -/
@[simp]
theorem alphabet_cons [DecidableEq α] (a : α) (s : List α) :
    alphabet (a :: s) = insert a (alphabet s) := by
  ext c
  simp only [mem_alphabet_iff, List.mem_cons, Finset.mem_insert]

/-- The alphabet of a concatenation is the union of the alphabets. -/
@[simp]
theorem alphabet_append [DecidableEq α] (x y : List α) :
    alphabet (x ++ y) = alphabet x ∪ alphabet y := by
  ext c
  simp only [mem_alphabet_iff, List.mem_append, Finset.mem_union]

/-- The alphabet of a substring is contained in the alphabet of the ambient string. -/
theorem alphabet_subset_of_isInfix [DecidableEq α] {s' s : List α} (h : s' <:+: s) :
    alphabet s' ⊆ alphabet s := by
  intro c hc
  rw [mem_alphabet_iff] at hc ⊢
  exact h.subset hc

/-- The alphabet size of a substring is at most that of the ambient string. -/
theorem alphabet_card_le_of_isInfix [DecidableEq α] {s' s : List α} (h : s' <:+: s) :
    (alphabet s').card ≤ (alphabet s).card :=
  Finset.card_le_card (alphabet_subset_of_isInfix h)

/-- A string is non-empty iff its alphabet has positive cardinality. -/
theorem alphabet_card_pos_iff [DecidableEq α] {s : List α} :
    0 < (alphabet s).card ↔ s ≠ [] := by
  rw [Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨c, hc⟩ hs
    rw [mem_alphabet_iff, hs] at hc
    exact List.not_mem_nil hc
  · intro hs
    cases s with
    | nil => exact absurd rfl hs
    | cons a t => exact ⟨a, by simp only [mem_alphabet_iff, List.mem_cons, true_or]⟩

/-- A string `w` is primitive if it is non-empty and cannot be written as $x^k$ for any non-empty
string `x` and integer $k \ge 2$ (`main.tex` L133). -/
def IsPrimitive (w : List α) : Prop :=
  w ≠ [] ∧ ∀ (x : List α) (k : ℕ), x ≠ [] → 2 ≤ k → w ≠ (List.replicate k x).flatten

/-- The finite set $\mathsf{Substr}(s)$ of all substrings of `s`. -/
def substrings [DecidableEq α] (s : List α) : Finset (List α) :=
  (Finset.range (s.length + 1) ×ˢ Finset.range (s.length + 1)).image
    fun p ↦ (s.drop p.1).take p.2

/-- A string `w` belongs to `substrings s` iff `w` is an infix (substring) of `s`. -/
theorem mem_substrings_iff [DecidableEq α] {s w : List α} :
    w ∈ substrings s ↔ w <:+: s := by
  simp only [substrings, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, k, _, _, rfl⟩
    exact (List.take_prefix k (s.drop i)).isInfix.trans (List.drop_suffix i s).isInfix
  · rintro ⟨u, v, huv⟩
    refine ⟨u.length, w.length, ⟨?_, ?_⟩, ?_⟩
    · rw [← huv, List.length_append, List.length_append]
      omega
    · rw [← huv, List.length_append, List.length_append]
      omega
    · rw [← huv, List.append_assoc, List.drop_left, List.take_left]

/-- Every slice `(s.drop i).take len` is a substring of `s`. -/
theorem drop_take_isInfix (s : List α) (i len : ℕ) :
    (s.drop i).take len <:+: s :=
  (List.take_prefix len (s.drop i)).isInfix.trans (List.drop_suffix i s).isInfix

end Strings

section ParameterizedEquiv

variable {α : Type*}

/-- Two strings `x` and `y` over `Σ` are parameterized equivalent ($x \approx y$) iff there exists
a bijection $f : \Sigma \to \Sigma$ such that $f(x[i]) = y[i]$ for all positions $i$
(`main.tex` L80–81, L136–137). -/
def ParameterizedEquiv (x y : List α) : Prop :=
  ∃ f : Equiv.Perm α, x.map f = y

/-- Construct parameterized equivalence from an explicit permutation witness `f`. -/
theorem ParameterizedEquiv.of_map {x y : List α} (f : Equiv.Perm α) (h : x.map f = y) :
    ParameterizedEquiv x y :=
  ⟨f, h⟩

/-- Extract a witnessing permutation from parameterized equivalence. -/
theorem ParameterizedEquiv.exists_perm {x y : List α} (h : ParameterizedEquiv x y) :
    ∃ f : Equiv.Perm α, x.map f = y :=
  h

/-- Parameterized equivalence is reflexive. -/
theorem ParameterizedEquiv.refl (x : List α) : ParameterizedEquiv x x :=
  ⟨1, by simp only [Equiv.Perm.coe_one, List.map_id]⟩

/-- Parameterized equivalence is symmetric. -/
theorem ParameterizedEquiv.symm {x y : List α} (h : ParameterizedEquiv x y) :
    ParameterizedEquiv y x := by
  rcases h with ⟨f, rfl⟩
  refine ⟨f⁻¹, ?_⟩
  rw [List.map_map]
  have hcomp : (⇑(f⁻¹) ∘ ⇑f) = id := by
    funext a
    exact f.symm_apply_apply a
  rw [hcomp, List.map_id]

/-- Parameterized equivalence is transitive. -/
theorem ParameterizedEquiv.trans {x y z : List α}
    (hxy : ParameterizedEquiv x y) (hyz : ParameterizedEquiv y z) :
    ParameterizedEquiv x z := by
  rcases hxy with ⟨f, rfl⟩
  rcases hyz with ⟨g, rfl⟩
  exact ⟨g * f, by simp only [List.map_map, Equiv.Perm.coe_mul]⟩

/-- Parameterized equivalence as a `Setoid` on `List Σ`. -/
def parameterizedSetoid (α : Type*) : Setoid (List α) where
  r := ParameterizedEquiv
  iseqv := ⟨ParameterizedEquiv.refl, ParameterizedEquiv.symm, ParameterizedEquiv.trans⟩

/-- Equality in the quotient by `parameterizedSetoid` is `ParameterizedEquiv`. -/
theorem quotient_mk_eq_iff {x y : List α} :
    Quotient.mk (parameterizedSetoid α) x = Quotient.mk (parameterizedSetoid α) y ↔
      ParameterizedEquiv x y :=
  Quotient.eq (r := parameterizedSetoid α)

/-- The underlying relation of `parameterizedSetoid` is `ParameterizedEquiv`. -/
theorem parameterizedSetoid_rel {x y : List α} :
    (parameterizedSetoid α).r x y ↔ ParameterizedEquiv x y :=
  Iff.rfl

/-- Parameterized equivalent strings have the same length. -/
theorem ParameterizedEquiv.length_eq {x y : List α} (h : ParameterizedEquiv x y) :
    x.length = y.length := by
  rcases h with ⟨f, rfl⟩
  exact (List.length_map f).symm

/-- Parameterized equivalence is preserved by taking prefixes of the same length. -/
theorem ParameterizedEquiv.take {x y : List α} (h : ParameterizedEquiv x y) (n : ℕ) :
    ParameterizedEquiv (x.take n) (y.take n) := by
  rcases h with ⟨f, rfl⟩
  exact ⟨f, by rw [List.map_take]⟩

/-- Parameterized equivalence is preserved by dropping prefixes of the same length. -/
theorem ParameterizedEquiv.drop {x y : List α} (h : ParameterizedEquiv x y) (n : ℕ) :
    ParameterizedEquiv (x.drop n) (y.drop n) := by
  rcases h with ⟨f, rfl⟩
  exact ⟨f, by rw [List.map_drop]⟩

/-- Parameterized equivalent strings have equal character-equality patterns at all positions. -/
theorem ParameterizedEquiv.getElem_eq_iff {x y : List α} (h : ParameterizedEquiv x y)
    {i j : ℕ} (hi : i < x.length) (hj : j < x.length) :
    x[i] = x[j] ↔ y[i]'(h.length_eq ▸ hi) = y[j]'(h.length_eq ▸ hj) := by
  rcases h with ⟨f, rfl⟩
  simp only [List.getElem_map, EmbeddingLike.apply_eq_iff_eq]

/-- Auxiliary: extend a bijection `eUV : U ≃ V` between subsets `U, V ⊆ A` of a finite set `A`
to a permutation of `α` preserving `A` and fixing every element outside `A`. -/
private theorem exists_perm_extending_equiv {U V A : Finset α}
    (hU : U ⊆ A) (hV : V ⊆ A) (eUV : ↥U ≃ ↥V) :
    ∃ f' : Equiv.Perm α,
      (∀ (a : α) (ha : a ∈ U), f' a = (eUV ⟨a, ha⟩).1) ∧
      (∀ a ∈ A, f' a ∈ A) ∧
      (∀ a ∉ A, f' a = a) := by
  classical
  have hcardUV : U.card = V.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eUV
  have hcardDiff : (A \ U).card = (A \ V).card := by
    rw [Finset.card_sdiff_of_subset hU, Finset.card_sdiff_of_subset hV, hcardUV]
  let eDiff : ↥(A \ U) ≃ ↥(A \ V) := Finset.equivOfCardEq hcardDiff
  let toFun : α → α := fun a ↦
    if h1 : a ∈ U then (eUV ⟨a, h1⟩).1
    else if h2 : a ∈ A then (eDiff ⟨a, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).1
    else a
  let invFun : α → α := fun b ↦
    if h1 : b ∈ V then (eUV.symm ⟨b, h1⟩).1
    else if h2 : b ∈ A then (eDiff.symm ⟨b, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).1
    else b
  have hleft : Function.LeftInverse invFun toFun := by
    intro a
    by_cases h1 : a ∈ U
    · set v : ↥V := eUV ⟨a, h1⟩
      have hto : toFun a = v.1 := by simp only [toFun, h1, ↓reduceDIte, v]
      rw [hto]
      simp only [invFun, v.2, ↓reduceDIte]
      change (eUV.symm v).1 = a
      simp only [v, Equiv.symm_apply_apply]
    · by_cases h2 : a ∈ A
      · set y : ↥(A \ V) := eDiff ⟨a, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
        have hyA : y.1 ∈ A := (Finset.mem_sdiff.mp y.2).1
        have hyV : y.1 ∉ V := (Finset.mem_sdiff.mp y.2).2
        have hto : toFun a = y.1 := by simp only [toFun, h1, h2, ↓reduceDIte, y]
        rw [hto]
        simp only [invFun, hyV, hyA, ↓reduceDIte]
        change (eDiff.symm y).1 = a
        simp only [y, Equiv.symm_apply_apply]
      · have haV : a ∉ V := fun h ↦ h2 (hV h)
        simp only [toFun, invFun, h1, h2, haV, ↓reduceDIte]
  have hright : Function.RightInverse invFun toFun := by
    intro b
    by_cases h1 : b ∈ V
    · set u : ↥U := eUV.symm ⟨b, h1⟩
      have hinv : invFun b = u.1 := by simp only [invFun, h1, ↓reduceDIte, u]
      rw [hinv]
      simp only [toFun, u.2, ↓reduceDIte]
      change (eUV u).1 = b
      simp only [u, Equiv.apply_symm_apply]
    · by_cases h2 : b ∈ A
      · set x : ↥(A \ U) := eDiff.symm ⟨b, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
        have hxA : x.1 ∈ A := (Finset.mem_sdiff.mp x.2).1
        have hxU : x.1 ∉ U := (Finset.mem_sdiff.mp x.2).2
        have hinv : invFun b = x.1 := by simp only [invFun, h1, h2, ↓reduceDIte, x]
        rw [hinv]
        simp only [toFun, hxU, hxA, ↓reduceDIte]
        change (eDiff x).1 = b
        simp only [x, Equiv.apply_symm_apply]
      · have hbU : b ∉ U := fun h ↦ h2 (hU h)
        simp only [toFun, invFun, h1, h2, hbU, ↓reduceDIte]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_, ?_, ?_⟩
  · intro a ha
    change toFun a = (eUV ⟨a, ha⟩).1
    simp only [toFun, ha, ↓reduceDIte]
  · intro a ha
    change toFun a ∈ A
    by_cases h1 : a ∈ U
    · simp only [toFun, h1, ↓reduceDIte]
      exact hV (eUV ⟨a, h1⟩).2
    · simp only [toFun, h1, ha, ↓reduceDIte]
      exact (Finset.mem_sdiff.mp (eDiff ⟨a, Finset.mem_sdiff.mpr ⟨ha, h1⟩⟩).2).1
  · intro a ha
    have h1 : a ∉ U := fun h ↦ ha (hU h)
    change toFun a = a
    simp only [toFun, h1, ha, ↓reduceDIte]

/-- Any bijection `f : Equiv.Perm α` mapping a subset `U ⊆ A` of a finite set `A` into `A` can be
replaced by a permutation `f' : Equiv.Perm α` that agrees with `f` on `U`, preserves `A`, and
fixes all elements outside `A`. -/
theorem exists_perm_agree_mapsTo_finset
    (f : Equiv.Perm α) (U A : Finset α) (hU : U ⊆ A) (hfU : ∀ a ∈ U, f a ∈ A) :
    ∃ f' : Equiv.Perm α, (∀ a ∈ U, f' a = f a) ∧ (∀ a ∈ A, f' a ∈ A) ∧ (∀ a ∉ A, f' a = a) := by
  classical
  let V : Finset α := U.image f
  have hVA : V ⊆ A := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact hfU a ha
  let eUV : ↥U ≃ ↥V :=
    Equiv.ofBijective (fun a ↦ ⟨f a.1, Finset.mem_image_of_mem f a.2⟩)
      ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
       fun b ↦ by
         rcases Finset.mem_image.mp b.2 with ⟨a, ha, hfa⟩
         exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
  obtain ⟨f', hagree, hmaps, hfix⟩ := exists_perm_extending_equiv hU hVA eUV
  exact ⟨f', fun a ha ↦ hagree a ha, hmaps, hfix⟩

/-- Parameterized equivalence is completely characterized by equal length and equal
character-equality relations. -/
theorem parameterizedEquiv_iff_getElem {x y : List α} :
    ParameterizedEquiv x y ↔
      ∃ hlen : x.length = y.length,
        ∀ (i j : ℕ) (hi : i < x.length) (hj : j < x.length),
          (x[i] = x[j] ↔ y[i]'(hlen ▸ hi) = y[j]'(hlen ▸ hj)) := by
  constructor
  · intro h
    refine ⟨h.length_eq, fun i j hi hj ↦ ?_⟩
    exact h.getElem_eq_iff hi hj
  · rintro ⟨hlen, heq⟩
    classical
    let U : Finset α := alphabet x
    let V : Finset α := alphabet y
    have hex : ∀ a ∈ U, ∃ i : Fin x.length, x[i.1] = a := by
      intro a ha
      rw [mem_alphabet_iff] at ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    let φ : U → V := fun a ↦
      let i := (hex a.1 a.2).choose
      ⟨y[i.1]'(hlen ▸ i.2), by
        rw [mem_alphabet_iff]
        exact List.getElem_mem _⟩
    have hφ_eq : ∀ (a : U) (k : ℕ) (hk : k < x.length), x[k] = a.1 →
        (φ a).1 = y[k]'(hlen ▸ hk) := by
      intro a k hk hxk
      dsimp only [φ]
      set i := (hex a.1 a.2).choose
      have hi : x[i.1] = a.1 := (hex a.1 a.2).choose_spec
      exact (heq i.1 k i.2 hk).mp (hi.trans hxk.symm)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      set ia := (hex a.1 a.2).choose
      set ib := (hex b.1 b.2).choose
      have hia : x[ia.1] = a.1 := (hex a.1 a.2).choose_spec
      have hib : x[ib.1] = b.1 := (hex b.1 b.2).choose_spec
      have hyab : y[ia.1]'(hlen ▸ ia.2) = y[ib.1]'(hlen ▸ ib.2) := congrArg Subtype.val hab
      rw [← hia, ← hib]
      exact (heq ia.1 ib.1 ia.2 ib.2).mpr hyab
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨b, hb⟩
      rw [mem_alphabet_iff] at hb
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      have hkx : k < x.length := hlen.symm ▸ hk
      refine ⟨⟨x[k], mem_alphabet_iff.mpr (List.getElem_mem hkx)⟩, ?_⟩
      apply Subtype.ext
      exact hφ_eq _ k hkx rfl
    let eUV : ↥U ≃ ↥V := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    obtain ⟨f', hagree, _, _⟩ :=
      exists_perm_extending_equiv Finset.subset_union_left Finset.subset_union_right eUV
    refine ⟨f', ?_⟩
    apply List.ext_getElem
    · simp only [List.length_map, hlen]
    · intro k hk₁ hk₂
      simp only [List.getElem_map]
      have hkx : k < x.length := by simpa only [List.length_map] using hk₁
      have hmem : x[k] ∈ U := mem_alphabet_iff.mpr (List.getElem_mem hkx)
      rw [hagree x[k] hmem]
      exact hφ_eq ⟨x[k], hmem⟩ k hkx rfl

end ParameterizedEquiv

section ParameterizedSquares

variable {α : Type*}

/-- A non-empty string `w` is a parameterized square if $w = xy$ for some strings $x, y$ with
$x \approx y$ (`main.tex` L87, L146, L160). -/
def IsParameterizedSquare (w : List α) : Prop :=
  w ≠ [] ∧ ∃ x y : List α, w = x ++ y ∧ ParameterizedEquiv x y

/-- A non-empty string `w` is a strict (non-standard) parameterized square if $w = xy$ for some
strings $x, y$ with $x \approx y$ and $x \neq y$ (`main.tex` L172). -/
def IsStrictParameterizedSquare (w : List α) : Prop :=
  w ≠ [] ∧ ∃ x y : List α, w = x ++ y ∧ ParameterizedEquiv x y ∧ x ≠ y

/-- Construct `IsParameterizedSquare` from a split $w = xy$ with $x \approx y$ and $w \ne []$. -/
theorem IsParameterizedSquare.mk {w x y : List α} (hne : w ≠ []) (hxy : w = x ++ y)
    (heq : ParameterizedEquiv x y) : IsParameterizedSquare w :=
  ⟨hne, x, y, hxy, heq⟩

/-- Every parameterized square is non-empty. -/
theorem IsParameterizedSquare.ne_nil {w : List α} (h : IsParameterizedSquare w) : w ≠ [] :=
  h.1

/-- Extract the parameterized-equivalent halves of a parameterized square. -/
theorem IsParameterizedSquare.exists_split {w : List α} (h : IsParameterizedSquare w) :
    ∃ x y : List α, w = x ++ y ∧ ParameterizedEquiv x y :=
  h.2

/-- Construct `IsStrictParameterizedSquare` from a split $w = xy$ with $x \approx y$, $x \ne y$,
and $w \ne []$. -/
theorem IsStrictParameterizedSquare.mk {w x y : List α} (hne : w ≠ []) (hxy : w = x ++ y)
    (heq : ParameterizedEquiv x y) (hneq : x ≠ y) : IsStrictParameterizedSquare w :=
  ⟨hne, x, y, hxy, heq, hneq⟩

/-- Extract the distinct parameterized-equivalent halves of a strict parameterized square. -/
theorem IsStrictParameterizedSquare.exists_split {w : List α} (h : IsStrictParameterizedSquare w) :
    ∃ x y : List α, w = x ++ y ∧ ParameterizedEquiv x y ∧ x ≠ y :=
  h.2

/-- Every strict parameterized square is a parameterized square. -/
theorem IsStrictParameterizedSquare.isParameterizedSquare {w : List α}
    (h : IsStrictParameterizedSquare w) : IsParameterizedSquare w :=
  ⟨h.1, let ⟨x, y, hxy, heq, _⟩ := h.2; ⟨x, y, hxy, heq⟩⟩

/-- Every parameterized square has length at least 2 and even length. -/
theorem IsParameterizedSquare.two_le_length {w : List α} (h : IsParameterizedSquare w) :
    2 ≤ w.length := by
  rcases h with ⟨hne, x, y, rfl, heq⟩
  have hlen : x.length = y.length := heq.length_eq
  have hx : 0 < x.length := by
    by_contra hx0
    have hxz : x.length = 0 := by omega
    have hyz : y.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hxz hyz
    exact hne (by simp only [hxz, hyz, List.append_nil])
  simp only [List.length_append]
  omega

/-- Parameterized squareness is preserved under parameterized equivalence. -/
theorem IsParameterizedSquare.of_parameterizedEquiv {w z : List α}
    (hw : IsParameterizedSquare w) (heq : ParameterizedEquiv w z) :
    IsParameterizedSquare z := by
  rcases hw with ⟨hne, x, y, rfl, hxy⟩
  rcases heq with ⟨f, rfl⟩
  refine ⟨by simp only [ne_eq, List.map_eq_nil_iff]; exact hne, x.map f, y.map f,
    List.map_append, ?_⟩
  exact (ParameterizedEquiv.symm ⟨f, rfl⟩).trans (hxy.trans ⟨f, rfl⟩)

/-- The finite set $\mathsf{PS}(s)$ of all parameterized squares occurring as substrings of `s`
(`main.tex` L148). -/
noncomputable def parameterizedSquares (s : List α) : Finset (List α) := by
  classical
  exact (substrings s).filter IsParameterizedSquare

/-- Membership in `parameterizedSquares s`. -/
theorem mem_parameterizedSquares_iff {s w : List α} :
    w ∈ parameterizedSquares s ↔ w <:+: s ∧ IsParameterizedSquare w := by
  classical
  simp only [parameterizedSquares, Finset.mem_filter, mem_substrings_iff]

/-- The finite set $\mathsf{PS}'(s)$ of all strict (non-standard) parameterized squares occurring
as substrings of `s` (`main.tex` L172). -/
noncomputable def strictParameterizedSquares (s : List α) : Finset (List α) := by
  classical
  exact (substrings s).filter IsStrictParameterizedSquare

/-- Membership in `strictParameterizedSquares s`. -/
theorem mem_strictParameterizedSquares_iff {s w : List α} :
    w ∈ strictParameterizedSquares s ↔ w <:+: s ∧ IsStrictParameterizedSquare w := by
  classical
  simp only [strictParameterizedSquares, Finset.mem_filter, mem_substrings_iff]

/-- $\mathsf{PS}'(s) \subseteq \mathsf{PS}(s)$ (`main.tex` L174). -/
theorem strictParameterizedSquares_subset (s : List α) :
    strictParameterizedSquares s ⊆ parameterizedSquares s := by
  intro w hw
  rw [mem_strictParameterizedSquares_iff] at hw
  rw [mem_parameterizedSquares_iff]
  exact ⟨hw.1, hw.2.isParameterizedSquare⟩

/-- The finite set of parameterized equivalence classes of parameterized squares in `s`. -/
noncomputable def pSquareClasses (s : List α) : Finset (Quotient (parameterizedSetoid α)) := by
  classical
  exact (parameterizedSquares s).image (Quotient.mk (parameterizedSetoid α))

/-- Membership in `pSquareClasses s`. -/
theorem mem_pSquareClasses_iff {s : List α} {c : Quotient (parameterizedSetoid α)} :
    c ∈ pSquareClasses s ↔
      ∃ w ∈ parameterizedSquares s, Quotient.mk (parameterizedSetoid α) w = c := by
  classical
  simp only [pSquareClasses, Finset.mem_image]

/-- The number $\mathit{PS}(s)$ of non-equivalent parameterized squares in `s`, defined as the
number of equivalence classes on $\mathsf{PS}(s)$ with respect to $\approx$ (`main.tex` L149–151).
-/
noncomputable def numNonEquivParameterizedSquares (s : List α) : ℕ :=
  (pSquareClasses s).card

/-- `numNonEquivParameterizedSquares s` equals the cardinality of `pSquareClasses s`. -/
theorem numNonEquivParameterizedSquares_eq_card (s : List α) :
    numNonEquivParameterizedSquares s = (pSquareClasses s).card := by
  rfl

/-- The finite set of parameterized equivalence classes of strict parameterized squares in `s`. -/
noncomputable def strictPSquareClasses (s : List α) :
    Finset (Quotient (parameterizedSetoid α)) := by
  classical
  exact (strictParameterizedSquares s).image (Quotient.mk (parameterizedSetoid α))

/-- Membership in `strictPSquareClasses s`. -/
theorem mem_strictPSquareClasses_iff {s : List α} {c : Quotient (parameterizedSetoid α)} :
    c ∈ strictPSquareClasses s ↔
      ∃ w ∈ strictParameterizedSquares s, Quotient.mk (parameterizedSetoid α) w = c := by
  classical
  simp only [strictPSquareClasses, Finset.mem_image]

/-- The number $\mathit{PS}'(s)$ of non-equivalent strict parameterized squares in `s`
(`main.tex` L173). -/
noncomputable def numNonEquivStrictParameterizedSquares (s : List α) : ℕ :=
  (strictPSquareClasses s).card

/-- `numNonEquivStrictParameterizedSquares s` equals the cardinality of
`strictPSquareClasses s`. -/
theorem numNonEquivStrictParameterizedSquares_eq_card (s : List α) :
    numNonEquivStrictParameterizedSquares s = (strictPSquareClasses s).card := by
  rfl

/-- $\mathit{PS}'(s) \le \mathit{PS}(s)$ for every string `s` (`main.tex` L174). -/
theorem numNonEquivStrictParameterizedSquares_le (s : List α) :
    numNonEquivStrictParameterizedSquares s ≤ numNonEquivParameterizedSquares s := by
  apply Finset.card_le_card
  intro c hc
  rw [mem_strictPSquareClasses_iff] at hc
  rw [mem_pSquareClasses_iff]
  rcases hc with ⟨w, hw, rfl⟩
  exact ⟨w, strictParameterizedSquares_subset s hw, rfl⟩

/-- A prefix `w` of `s` has no other parameterized occurrence in `s` if no substring of `s`
starting at a positive index `j > 0` is parameterized equivalent to `w` (`main.tex` L243). -/
def HasNoOtherPOccurrence (s w : List α) : Prop :=
  ∀ j : ℕ, 0 < j → j + w.length ≤ s.length →
    ¬ ParameterizedEquiv w ((s.drop j).take w.length)

/-- Characterization of `HasNoOtherPOccurrence`. -/
theorem hasNoOtherPOccurrence_iff {s w : List α} :
    HasNoOtherPOccurrence s w ↔
      ∀ j : ℕ, 0 < j → j + w.length ≤ s.length →
        ¬ ParameterizedEquiv w ((s.drop j).take w.length) :=
  Iff.rfl

/-- The finite set of prefixes of `s` that are parameterized squares and have no other
parameterized occurrence in `s` (`main.tex` L242–243, L481–482). -/
noncomputable def uniquePSquarePrefixes (s : List α) : Finset (List α) := by
  classical
  exact ((Finset.range (s.length + 1)).image (fun k ↦ s.take k)).filter
    fun w ↦ IsParameterizedSquare w ∧ HasNoOtherPOccurrence s w

/-- Membership in `uniquePSquarePrefixes s`. -/
theorem mem_uniquePSquarePrefixes_iff {s w : List α} :
    w ∈ uniquePSquarePrefixes s ↔
      w <+: s ∧ IsParameterizedSquare w ∧ HasNoOtherPOccurrence s w := by
  classical
  simp only [uniquePSquarePrefixes, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, hsq, hno⟩
    exact ⟨List.take_prefix k s, hsq, hno⟩
  · rintro ⟨hpre, hsq, hno⟩
    refine ⟨⟨w.length, Nat.lt_succ_of_le hpre.length_le, ?_⟩, hsq, hno⟩
    rcases hpre with ⟨t, rfl⟩
    exact List.take_left

end ParameterizedSquares

section PermutationFact

/-- **Fact 1 (`fac:permutation`, `main.tex` L181–184, part 1):**
Every permutation of a finite alphabet can be represented as a product of transpositions. -/
theorem perm_eq_prod_swaps {α : Type*} [Finite α] [DecidableEq α] (f : Equiv.Perm α) :
    ∃ l : List (Equiv.Perm α), (∀ τ ∈ l, Equiv.Perm.IsSwap τ) ∧ l.prod = f := by
  have := Fintype.ofFinite α
  refine Equiv.Perm.swap_induction_on f ⟨[], by simp only [List.not_mem_nil, false_implies,
    implies_true, List.prod_nil, and_self]⟩ ?_
  intro g x y hxy ⟨l, hl, hprod⟩
  refine ⟨Equiv.swap x y :: l, ?_, by simp only [List.prod_cons, hprod]⟩
  intro τ hτ
  rcases List.mem_cons.mp hτ with rfl | hmem
  · exact ⟨x, y, hxy, rfl⟩
  · exact hl τ hmem

/-- **Fact 1 (`fac:permutation`, `main.tex` L181–184, part 2):**
The parity (even or odd) of the number of transpositions in any transposition decomposition of a
permutation `f` is uniquely determined by `f`. -/
theorem perm_prod_swaps_parity_unique {α : Type*} [Finite α] [DecidableEq α]
    {f : Equiv.Perm α} {l₁ l₂ : List (Equiv.Perm α)}
    (h₁ : ∀ τ ∈ l₁, Equiv.Perm.IsSwap τ) (h₂ : ∀ τ ∈ l₂, Equiv.Perm.IsSwap τ)
    (hp₁ : l₁.prod = f) (hp₂ : l₂.prod = f) :
    Even l₁.length ↔ Even l₂.length := by
  have := Fintype.ofFinite α
  have hsign : ∀ l : List (Equiv.Perm α), (∀ τ ∈ l, Equiv.Perm.IsSwap τ) →
      Equiv.Perm.sign l.prod = (-1 : ℤˣ) ^ l.length := by
    intro l hl
    induction l with
    | nil => simp only [List.prod_nil, map_one, List.length_nil, pow_zero]
    | cons τ t ih =>
      rw [List.prod_cons, map_mul, List.length_cons, pow_succ']
      rw [Equiv.Perm.IsSwap.sign_eq (hl τ (List.mem_cons_self ..)),
        ih (fun σ hσ ↦ hl σ (List.mem_cons_of_mem τ hσ))]
  have hpow : (-1 : ℤˣ) ^ l₁.length = (-1 : ℤˣ) ^ l₂.length := by
    rw [← hsign l₁ h₁, ← hsign l₂ h₂, hp₁, hp₂]
  have hcast : (-1 : ℤ) ^ l₁.length = (-1 : ℤ) ^ l₂.length := by
    have h1 := congrArg (Units.val : ℤˣ → ℤ) hpow
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using h1
  rcases Nat.even_or_odd l₁.length with he1 | ho1 <;>
    rcases Nat.even_or_odd l₂.length with he2 | ho2
  · exact iff_of_true he1 he2
  · rw [he1.neg_one_pow, ho2.neg_one_pow] at hcast
    exact absurd hcast (by decide)
  · rw [ho1.neg_one_pow, he2.neg_one_pow] at hcast
    exact absurd hcast (by decide)
  · exact iff_of_false (Nat.not_even_iff_odd.mpr ho1) (Nat.not_even_iff_odd.mpr ho2)

end PermutationFact

section ParameterizedPeriods

variable {α : Type*}

/-- A positive integer `p` is a parameterized period of `s` witnessed by bijection `f`
($p \parallel_f s$) if $s[1..|s|-p]$ maps via `f` to $s[p+1..|s|]$ (`main.tex` L187–190). -/
def IsPPeriodBy (p : ℕ) (f : Equiv.Perm α) (s : List α) : Prop :=
  0 < p ∧ (s.take (s.length - p)).map f = s.drop p

/-- Construct `IsPPeriodBy` from `0 < p` and `(s.take (s.length - p)).map f = s.drop p`. -/
theorem IsPPeriodBy.mk {p : ℕ} {f : Equiv.Perm α} {s : List α}
    (hp : 0 < p) (hmap : (s.take (s.length - p)).map f = s.drop p) : IsPPeriodBy p f s :=
  ⟨hp, hmap⟩

/-- Every p-period witnessed by a bijection is positive. -/
theorem IsPPeriodBy.pos {p : ℕ} {f : Equiv.Perm α} {s : List α} (h : IsPPeriodBy p f s) :
    0 < p :=
  h.1

/-- The prefix-to-suffix mapping identity of `IsPPeriodBy`. -/
theorem IsPPeriodBy.map_take_eq_drop {p : ℕ} {f : Equiv.Perm α} {s : List α}
    (h : IsPPeriodBy p f s) : (s.take (s.length - p)).map f = s.drop p :=
  h.2

/-- A positive integer `p` is a parameterized period of `s` ($p \parallel s$) if $p \parallel_f s$
for some bijection $f : \Sigma \to \Sigma$ (`main.tex` L187–191). -/
def IsPPeriod (p : ℕ) (s : List α) : Prop :=
  ∃ f : Equiv.Perm α, IsPPeriodBy p f s

/-- Construct `IsPPeriod` from a witnessing bijection. -/
theorem IsPPeriod.of_by {p : ℕ} {f : Equiv.Perm α} {s : List α} (h : IsPPeriodBy p f s) :
    IsPPeriod p s :=
  ⟨f, h⟩

/-- Extract a witnessing bijection from `IsPPeriod`. -/
theorem IsPPeriod.exists_by {p : ℕ} {s : List α} (h : IsPPeriod p s) :
    ∃ f : Equiv.Perm α, IsPPeriodBy p f s :=
  h

/-- Characterizing `IsPPeriod` directly via `ParameterizedEquiv`. -/
theorem isPPeriod_iff_parameterizedEquiv {p : ℕ} {s : List α} :
    IsPPeriod p s ↔ 0 < p ∧ ParameterizedEquiv (s.take (s.length - p)) (s.drop p) := by
  constructor
  · rintro ⟨f, hp, hmap⟩
    exact ⟨hp, f, hmap⟩
  · rintro ⟨hp, f, hmap⟩
    exact ⟨f, hp, hmap⟩

/-- **Fact 2 (cf. [SCER-period], `main.tex` L195–198):**
If $p \parallel_f s$, then $f(s[i]) = s[i + p]$ for every position $i$ with $i + p < |s|$. -/
theorem isPPeriodBy_getElem {p : ℕ} {f : Equiv.Perm α} {s : List α}
    (h : IsPPeriodBy p f s) {i : ℕ} (hi : i + p < s.length) :
    f s[i] = s[i + p] := by
  have hlen : i < (s.drop p).length := by
    simp only [List.length_drop]
    omega
  have hget := congrArg (fun l : List α ↦ l[i]?) h.2
  have htake : i < (s.take (s.length - p)).length := by
    simp only [List.length_take]
    omega
  rw [List.getElem?_map, List.getElem?_eq_getElem htake, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.some.injEq, List.getElem_take, List.getElem_drop] at hget
  simpa only [Nat.add_comm] using hget

/-- Characterizing `IsPPeriodBy p f s` pointwise on indices. -/
theorem isPPeriodBy_iff_getElem {p : ℕ} {f : Equiv.Perm α} {s : List α} :
    IsPPeriodBy p f s ↔ 0 < p ∧ ∀ (i : ℕ) (hi : i + p < s.length), f s[i] = s[i + p] := by
  constructor
  · intro h
    exact ⟨h.1, fun i hi ↦ isPPeriodBy_getElem h hi⟩
  · rintro ⟨hp, hget⟩
    refine ⟨hp, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop]
      omega
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have hip : i + p < s.length := by
        simp only [List.length_drop] at hi₂
        omega
      simpa only [Nat.add_comm] using hget i hip

/-- Every p-period of `s` is positive. -/
theorem IsPPeriod.pos {p : ℕ} {s : List α} (h : IsPPeriod p s) : 0 < p :=
  let ⟨_, hf⟩ := h; hf.1

/-- Iterating the p-period bijection: if $p \parallel_f s$ and $i + r p < |s|$, then
$f^r(s[i]) = s[i + r p]$. -/
theorem isPPeriodBy_iterate_getElem {p : ℕ} {f : Equiv.Perm α} {s : List α}
    (h : IsPPeriodBy p f s) {i r : ℕ} (hir : i + r * p < s.length) :
    (f ^ r) s[i] = s[i + r * p] := by
  induction r with
  | zero => simp only [pow_zero, Equiv.Perm.coe_one, id_eq, zero_mul, add_zero]
  | succ r ih =>
    have hir' : i + r * p < s.length := by
      have : r * p ≤ (r + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ r)
      omega
    have hstep : (i + r * p) + p < s.length := by
      have : (r + 1) * p = r * p + p := Nat.succ_mul r p
      omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hir']
    have heq := isPPeriodBy_getElem h hstep
    convert heq using 2
    have : (r + 1) * p = r * p + p := Nat.succ_mul r p
    omega

/-- Every string `s` has at least one p-period (e.g. `max s.length 1`). -/
theorem exists_isPPeriod (s : List α) : ∃ p : ℕ, IsPPeriod p s := by
  refine ⟨max s.length 1, 1, by omega, ?_⟩
  have h1 : s.length - max s.length 1 = 0 := by omega
  rw [h1, List.take_zero, List.map_nil, List.drop_eq_nil_of_le (le_max_left _ _)]

/-- The smallest parameterized period $\mathrm{p}(s)$ of a string `s` (`main.tex` L192). -/
noncomputable def minPPeriod (s : List α) : ℕ := by
  classical
  exact Nat.find (exists_isPPeriod s)

/-- `minPPeriod s` is a p-period of `s`. -/
theorem isPPeriod_minPPeriod (s : List α) : IsPPeriod (minPPeriod s) s := by
  classical
  exact Nat.find_spec (exists_isPPeriod s)

/-- `minPPeriod s` is positive. -/
theorem minPPeriod_pos (s : List α) : 0 < minPPeriod s :=
  (isPPeriod_minPPeriod s).pos

/-- `minPPeriod s` is at most any p-period of `s`. -/
theorem minPPeriod_le {p : ℕ} {s : List α} (hp : IsPPeriod p s) : minPPeriod s ≤ p := by
  classical
  exact Nat.find_min' (exists_isPPeriod s) hp

/-- Any p-period witnessed by `f` of `s` is also a p-period witnessed by `f` of every substring
`s'` of `s`. -/
theorem isPPeriodBy_of_isInfix {p : ℕ} {f : Equiv.Perm α} {s' s : List α}
    (hp : IsPPeriodBy p f s) (hsub : s' <:+: s) : IsPPeriodBy p f s' := by
  rcases hsub with ⟨u, v, rfl⟩
  rw [isPPeriodBy_iff_getElem] at hp ⊢
  refine ⟨hp.1, fun i hi ↦ ?_⟩
  have hu : (u.length + i) + p < (u ++ s' ++ v).length := by
    simp only [List.length_append]
    omega
  have hget := hp.2 (u.length + i) hu
  have h1 : (u ++ s' ++ v)[u.length + i] = s'[i] := by
    have ha : (u ++ s' ++ v)[u.length + i] = (u ++ (s' ++ v))[u.length + i]'(by
        simp only [List.length_append] at hu ⊢; omega) := by
      simp only [List.append_assoc]
    rw [ha, List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by omega)]
  have h2 : (u ++ s' ++ v)[u.length + i + p] = s'[i + p] := by
    have ha : (u ++ s' ++ v)[u.length + i + p] = (u ++ (s' ++ v))[u.length + i + p]'(by
        simp only [List.length_append] at hu ⊢; omega) := by
      simp only [List.append_assoc]
    rw [ha, List.getElem_append_right (by omega)]
    have hidx : u.length + i + p - u.length = i + p := by omega
    simp only [hidx]
    rw [List.getElem_append_left hi]
  rw [h1, h2] at hget
  exact hget

/-- Any p-period of `s` is a p-period of every substring `s'` of `s`. -/
theorem isPPeriod_of_isInfix {p : ℕ} {s' s : List α}
    (hp : IsPPeriod p s) (hsub : s' <:+: s) : IsPPeriod p s' :=
  let ⟨f, hf⟩ := hp; ⟨f, isPPeriodBy_of_isInfix hf hsub⟩

/-- Parameterized periods are invariant under parameterized equivalence. -/
theorem isPPeriod_of_parameterizedEquiv {p : ℕ} {x y : List α}
    (hp : IsPPeriod p x) (heq : ParameterizedEquiv x y) : IsPPeriod p y := by
  rcases hp with ⟨f, hf⟩
  rcases heq with ⟨h, rfl⟩
  refine ⟨h * f * h⁻¹, hf.1, ?_⟩
  rw [List.length_map, ← List.map_take, ← List.map_drop, List.map_map]
  have hcomp : (⇑(h * f * h⁻¹) ∘ ⇑h) = (⇑h ∘ ⇑f) := by
    funext a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    change h (f (h.symm (h a))) = h (f a)
    rw [h.symm_apply_apply]
  rw [hcomp, ← List.map_map, hf.2]

/-- If `p` is a p-period of `s`, then `p` is witnessed by a permutation preserving `alphabet s`
and fixing every character outside `alphabet s`. -/
theorem exists_isPPeriodBy_mapsTo_alphabet [DecidableEq α] {p : ℕ} {s : List α}
    (hp : IsPPeriod p s) :
    ∃ f : Equiv.Perm α, IsPPeriodBy p f s ∧
      (∀ c ∈ alphabet s, f c ∈ alphabet s) ∧ (∀ c ∉ alphabet s, f c = c) := by
  rcases hp with ⟨f, hf⟩
  let U : Finset α := alphabet (s.take (s.length - p))
  have hU : U ⊆ alphabet s := alphabet_subset_of_isInfix (List.take_prefix _ s).isInfix
  have hfU : ∀ a ∈ U, f a ∈ alphabet s := by
    intro a ha
    rw [mem_alphabet_iff] at ha ⊢
    have hmem : f a ∈ (s.take (s.length - p)).map f := List.mem_map_of_mem ha
    rw [hf.2] at hmem
    exact (List.drop_suffix p s).isInfix.subset hmem
  obtain ⟨f', hagree, hmaps, hfix⟩ := exists_perm_agree_mapsTo_finset f U (alphabet s) hU hfU
  refine ⟨f', ⟨hf.1, ?_⟩, hmaps, hfix⟩
  rw [← hf.2]
  apply List.map_congr_left
  intro a ha
  exact hagree a (mem_alphabet_iff.mpr ha)

/-- Any string over at most one distinct character has every positive integer as a p-period
witnessed by the identity permutation. -/
theorem isPPeriodBy_one_of_alphabet_card_le_one [DecidableEq α] {s : List α}
    (hcard : (alphabet s).card ≤ 1) {p : ℕ} (hp : 0 < p) :
    IsPPeriodBy p 1 s := by
  rw [isPPeriodBy_iff_getElem]
  refine ⟨hp, fun i hi ↦ ?_⟩
  simp only [Equiv.Perm.coe_one, id_eq]
  have h1 : s[i] ∈ alphabet s := mem_alphabet_iff.mpr (List.getElem_mem _)
  have h2 : s[i + p] ∈ alphabet s := mem_alphabet_iff.mpr (List.getElem_mem hi)
  exact Finset.card_le_one.mp hcard _ h1 _ h2

/-- **Conjecture (Section 4 of `arXiv:2408.04920`, `main.tex` L472–474):**
Every non-empty string `s` of length `n` contains strictly fewer than `n` non-equivalent
parameterized squares. -/
def ParameterizedSquaresLinearConjecture.{u} : Prop :=
  ∀ (α : Type u) (s : List α), s ≠ [] → numNonEquivParameterizedSquares s < s.length

end ParameterizedPeriods

end Papers.arxiv_2408_04920
