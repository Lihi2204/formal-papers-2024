module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Dietrich Kuske,
   Christian Schwarz, "Boolean basis, formula size, and number of modal operators",
   arXiv:2408.11651, https://arxiv.org/abs/2408.11651v2, DOI:
   https://doi.org/10.46298/lmcs-21(3:10)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11651.Defs

import Papers.arxiv_2408_11651.CollapseS5
import Papers.arxiv_2408_11651.DerivativeRank
import Papers.arxiv_2408_11651.Representations
import Papers.arxiv_2408_11651.SeparationT
import Mathlib.Tactic.FinCases

/-!
# Dichotomy of Modal Succinctness Classes and Collapse in $\mathrm{S5}$

Formalization of the main succinctness dichotomy over `classK` and arbitrary Kripke classes
(Theorem 3.2 and Corollary 3.3), exact separation into two succinctness classes over `classT` and
`classK`, collapse to a single succinctness class over `classS5` (Theorem 4.4), and concrete
non-vacuity instantiations for `{maj}`, `{nand}`, and `{xor, conj, verum}`, under standard Lean
axioms.

## Main declarations
* `Papers.arxiv_2408_11651.hasPolyTranslations_classK_of_finite`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_of_finite`: polynomial translations between
  modal logics over finite source and complete target Boolean bases.
* `Papers.arxiv_2408_11651.equallySuccinct_deMorgan_or_extDeMorgan_classK`,
  `Papers.arxiv_2408_11651.equallySuccinct_deMorgan_or_extDeMorgan`: every modal logic over a
  finite complete basis is equally succinct to `ML[deMorganBasis]` or `ML[extDeMorganBasis]`.
* `Papers.arxiv_2408_11651.equallySuccinct_deMorgan_classK_iff`,
  `Papers.arxiv_2408_11651.equallySuccinct_extDeMorgan_classK_iff`,
  `Papers.arxiv_2408_11651.equallySuccinct_deMorgan_classT_iff`,
  `Papers.arxiv_2408_11651.equallySuccinct_extDeMorgan_classT_iff`: exact characterization of
  the two distinct succinctness classes over `classK` and `classT`.
* `Papers.arxiv_2408_11651.hasPolyTranslations_deMorgan_classS5_of_finite`,
  `Papers.arxiv_2408_11651.equallySuccinct_classS5_of_complete`: polynomial translation into
  `ML[deMorganBasis]` and collapse to one succinctness class over `classS5`.
* `Papers.arxiv_2408_11651.isComplete_nandBasis`,
  `Papers.arxiv_2408_11651.isComplete_xorConjVerumBasis`,
  `Papers.arxiv_2408_11651.not_equallySuccinct_xorConjVerumBasis_nandBasis_classT`,
  `Papers.arxiv_2408_11651.equallySuccinct_xorConjVerumBasis_nandBasis_classS5`: concrete
  completeness and separation/collapse witnesses over `V = ℕ`.

## Source correspondence & errata
* `final.tex` (`arXiv:2408.11651v2`): Theorem 3.2
  (`\label{T-main}`, lines 587–594 and 1678–1727), Corollary 3.3
  (`\label{C-two-succinctness-classes}`, lines 603–629 and 1776–1779), and Theorem 4.4
  (`\label{T:one-succinctness-class-in-S5}`, lines 2234–2237 and 2492–2502).
* Errata: None.
-/

public section

universe w u

namespace Papers.arxiv_2408_11651

open BooleanOp PointedKripke

/-! ### Main Polynomial Translation Theorem and At-Most-Two-Classes Corollary -/

private lemma deMorganNoConj_hasRepresentations (V : Type u) {G : Set BooleanOp}
    (hG : IsComplete V G) : HasRepresentations V deMorganNoConj (G ∪ {verum, falsum}) := by
  have hGplus : IsComplete V (G ∪ {verum, falsum}) := hG.mono Set.subset_union_left
  have hver : verum ∈ G ∪ {verum, falsum} := .inr (.inl rfl)
  have hfals : falsum ∈ G ∪ {verum, falsum} := .inr (.inr rfl)
  intro f hf hpos
  rcases mem_deMorganNoConj_iff.mp hf with rfl | rfl | rfl | rfl
  · exact absurd hpos (by decide)
  · exact absurd hpos (by decide)
  · exact hasOpRepresentations_neg hGplus hfals hver
  · exact hasOpRepresentations_disj hGplus hver hfals

private lemma extDeMorganNoConj_hasRepresentations (V : Type u) {G : Set BooleanOp}
    (hG : IsComplete V G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    HasRepresentations V extDeMorganNoConj (G ∪ {verum, falsum}) := by
  have hGplus : IsComplete V (G ∪ {verum, falsum}) := hG.mono Set.subset_union_left
  have hver : verum ∈ G ∪ {verum, falsum} := .inr (.inl rfl)
  have hfals : falsum ∈ G ∪ {verum, falsum} := .inr (.inr rfl)
  have hnonplus : ∃ g ∈ G ∪ {verum, falsum}, ¬ g.IsLocallyMonotone :=
    let ⟨g, hg, hgn⟩ := hnon; ⟨g, .inl hg, hgn⟩
  intro f hf hpos
  rcases mem_extDeMorganNoConj_iff.mp hf with rfl | rfl | rfl | rfl | rfl
  · exact absurd hpos (by decide)
  · exact absurd hpos (by decide)
  · exact hasOpRepresentations_neg hGplus hfals hver
  · exact hasOpRepresentations_disj hGplus hver hfals
  · exact hasOpRepresentations_biimp hGplus hver hfals hnonplus

/-- If `F` is finite and `G` is complete, and either every `f ∈ F` is locally monotone or some
`g ∈ G` is not locally monotone, then `ML[F]` has polynomial translations wrt `classK` in
`ML[G]`. -/
theorem hasPolyTranslations_classK_of_finite (V : Type u) [Infinite V] {F G : Set BooleanOp}
    (hF : F.Finite) (hG : IsComplete V G)
    (hcase : (∀ f ∈ F, f.IsLocallyMonotone) ∨ (∃ g ∈ G, ¬ g.IsLocallyMonotone)) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) F G := by
  have hverPlus : verum ∈ G ∪ {verum, falsum} := .inr (.inl rfl)
  have hfalsPlus : falsum ∈ G ∪ {verum, falsum} := .inr (.inr rfl)
  rcases hcase with hmono | hnon
  · have h1 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) F deMorganBasis :=
      hasPolyTranslations_of_hasRepresentations V hF
        (hasRepresentations_deMorganBasis_of_forall_isLocallyMonotone hmono)
        verum_mem_deMorganBasis falsum_mem_deMorganBasis
    have h2 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
        deMorganBasis deMorganNoConj :=
      hasPolyTranslations_deMorgan_to_noConj V
    have h3 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
        deMorganNoConj (G ∪ {verum, falsum}) :=
      hasPolyTranslations_of_hasRepresentations V finite_deMorganNoConj
        (deMorganNoConj_hasRepresentations V hG) hverPlus hfalsPlus
    exact ((h1.trans h2).trans h3).trans (hasPolyTranslations_elimConstants hG)
  · have h1 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) F extDeMorganBasis :=
      hasPolyTranslations_of_hasRepresentations V hF
        (hasRepresentations_extDeMorganBasis_all V F)
        (deMorganBasis_subset_extDeMorganBasis verum_mem_deMorganBasis)
        (deMorganBasis_subset_extDeMorganBasis falsum_mem_deMorganBasis)
    have h2 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
        extDeMorganBasis extDeMorganNoConj :=
      hasPolyTranslations_extDeMorgan_to_noConj V
    have h3 : HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
        extDeMorganNoConj (G ∪ {verum, falsum}) :=
      hasPolyTranslations_of_hasRepresentations V finite_extDeMorganNoConj
        (extDeMorganNoConj_hasRepresentations V hG hnon) hverPlus hfalsPlus
    exact ((h1.trans h2).trans h3).trans (hasPolyTranslations_elimConstants hG)

/-- Polynomial translation dichotomy over an arbitrary class `𝒮` of pointed Kripke structures. -/
theorem hasPolyTranslations_of_finite (V : Type u) [Infinite V]
    (𝒮 : Set (PointedKripke.{w, u} V)) {F G : Set BooleanOp}
    (hF : F.Finite) (hG : IsComplete V G)
    (hcase : (∀ f ∈ F, f.IsLocallyMonotone) ∨ (∃ g ∈ G, ¬ g.IsLocallyMonotone)) :
    HasPolyTranslations V 𝒮 F G :=
  (hasPolyTranslations_classK_of_finite V hF hG hcase).anti_class (Set.subset_univ 𝒮)

/-- For any finite complete Boolean basis `G`, `ML[G]` is equally succinct wrt `classK` either to
`ML[deMorganBasis]` or to `ML[extDeMorganBasis]`. -/
theorem equallySuccinct_deMorgan_or_extDeMorgan_classK (V : Type u) [Infinite V]
    {G : Set BooleanOp} (hGfin : G.Finite) (hG : IsComplete V G) :
    EquallySuccinct V (classK : Set (PointedKripke.{w, u} V)) G deMorganBasis ∨
      EquallySuccinct V (classK : Set (PointedKripke.{w, u} V)) G extDeMorganBasis := by
  by_cases hmono : ∀ g ∈ G, g.IsLocallyMonotone
  · refine Or.inl (equallySuccinct_iff.mpr ⟨?_, ?_⟩)
    · exact hasPolyTranslations_classK_of_finite V hGfin (isComplete_deMorganBasis V) (.inl hmono)
    · exact hasPolyTranslations_classK_of_finite V finite_deMorganBasis hG
        (.inl fun _ hg ↦ isLocallyMonotone_of_mem_deMorganBasis hg)
  · push Not at hmono
    refine Or.inr (equallySuccinct_iff.mpr ⟨?_, ?_⟩)
    · exact hasPolyTranslations_classK_of_finite V hGfin (isComplete_extDeMorganBasis V)
        (.inr exists_mem_extDeMorganBasis_not_isLocallyMonotone)
    · exact hasPolyTranslations_classK_of_finite V finite_extDeMorganBasis hG (.inr hmono)

/-- For any class `𝒮` of pointed Kripke structures and any finite complete Boolean basis `G`,
`ML[G]` is equally succinct wrt `𝒮` either to `ML[deMorganBasis]` or to
`ML[extDeMorganBasis]`. -/
theorem equallySuccinct_deMorgan_or_extDeMorgan (V : Type u) [Infinite V]
    (𝒮 : Set (PointedKripke.{w, u} V)) {G : Set BooleanOp} (hGfin : G.Finite)
    (hG : IsComplete V G) :
    EquallySuccinct V 𝒮 G deMorganBasis ∨ EquallySuccinct V 𝒮 G extDeMorganBasis :=
  (equallySuccinct_deMorgan_or_extDeMorgan_classK V hGfin hG).imp
    (EquallySuccinct.anti_class (Set.subset_univ 𝒮))
    (EquallySuccinct.anti_class (Set.subset_univ 𝒮))

/-! ### Exact Classification of the Two Succinctness Classes Over `classK` and `classT` -/

/-- A finite complete basis `G` is equally succinct to `deMorganBasis` wrt `classK` iff every
operation in `G` is locally monotone. -/
theorem equallySuccinct_deMorgan_classK_iff (V : Type u) [Infinite V] {G : Set BooleanOp}
    (hGfin : G.Finite) (hG : IsComplete V G) :
    EquallySuccinct V (classK : Set (PointedKripke.{w, u} V)) G deMorganBasis ↔
      ∀ g ∈ G, g.IsLocallyMonotone := by
  refine ⟨fun heq ↦ ?_, fun hmono ↦ ?_⟩
  · by_contra hnon; push Not at hnon
    exact not_hasPolyTranslations_classK hG hnon (equallySuccinct_iff.mp heq).1
  · exact equallySuccinct_iff.mpr
      ⟨hasPolyTranslations_classK_of_finite V hGfin (isComplete_deMorganBasis V) (.inl hmono),
        hasPolyTranslations_classK_of_finite V finite_deMorganBasis hG
          (.inl fun _ hg ↦ isLocallyMonotone_of_mem_deMorganBasis hg)⟩

/-- A finite complete basis `G` is equally succinct to `deMorganBasis` wrt `classT` iff every
operation in `G` is locally monotone. -/
theorem equallySuccinct_deMorgan_classT_iff (V : Type u) [Infinite V] {G : Set BooleanOp}
    (hGfin : G.Finite) (hG : IsComplete V G) :
    EquallySuccinct V (classT : Set (PointedKripke.{w, u} V)) G deMorganBasis ↔
      ∀ g ∈ G, g.IsLocallyMonotone := by
  refine ⟨fun heq ↦ ?_, fun hmono ↦ ?_⟩
  · by_contra hnon; push Not at hnon
    exact not_hasPolyTranslations_classT hG hnon (equallySuccinct_iff.mp heq).1
  · exact ((equallySuccinct_deMorgan_classK_iff V hGfin hG).mpr hmono).anti_class
      classT_subset_classK

/-- A finite complete basis `G` is equally succinct to `extDeMorganBasis` wrt `classK` iff `G`
contains a non-locally-monotone operation. -/
theorem equallySuccinct_extDeMorgan_classK_iff (V : Type u) [Infinite V] {G : Set BooleanOp}
    (hGfin : G.Finite) (hG : IsComplete V G) :
    EquallySuccinct V (classK : Set (PointedKripke.{w, u} V)) G extDeMorganBasis ↔
      ∃ g ∈ G, ¬ g.IsLocallyMonotone := by
  refine ⟨fun heq ↦ ?_, fun hnon ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hdm := (equallySuccinct_deMorgan_classK_iff V hGfin hG).mpr hno
    exact not_equallySuccinct_extDeMorgan_deMorgan_classK V (heq.symm.trans hdm)
  · exact equallySuccinct_iff.mpr
      ⟨hasPolyTranslations_classK_of_finite V hGfin (isComplete_extDeMorganBasis V)
          (.inr exists_mem_extDeMorganBasis_not_isLocallyMonotone),
        hasPolyTranslations_classK_of_finite V finite_extDeMorganBasis hG (.inr hnon)⟩

/-- A finite complete basis `G` is equally succinct to `extDeMorganBasis` wrt `classT` iff `G`
contains a non-locally-monotone operation. -/
theorem equallySuccinct_extDeMorgan_classT_iff (V : Type u) [Infinite V] {G : Set BooleanOp}
    (hGfin : G.Finite) (hG : IsComplete V G) :
    EquallySuccinct V (classT : Set (PointedKripke.{w, u} V)) G extDeMorganBasis ↔
      ∃ g ∈ G, ¬ g.IsLocallyMonotone := by
  refine ⟨fun heq ↦ ?_, fun hnon ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hdm := (equallySuccinct_deMorgan_classT_iff V hGfin hG).mpr hno
    exact not_equallySuccinct_extDeMorgan_deMorgan_classT V (heq.symm.trans hdm)
  · exact ((equallySuccinct_extDeMorgan_classK_iff V hGfin hG).mpr hnon).anti_class
      classT_subset_classK

/-! ### Collapse to a Single Succinctness Class in `classS5` -/

/-- For every finite set `F` of Boolean operations, `ML[F]` has polynomial translations with
respect to `classS5` in `ML[deMorganBasis]`. -/
theorem hasPolyTranslations_deMorgan_classS5_of_finite (V : Type u) [Infinite V]
    {F : Set BooleanOp} (hF : F.Finite) :
    HasPolyTranslations V (classS5 : Set (PointedKripke.{w, u} V)) F deMorganBasis :=
  (hasPolyTranslations_of_finite V classS5 hF (isComplete_extDeMorganBasis V)
    (.inr exists_mem_extDeMorganBasis_not_isLocallyMonotone)).trans
    (hasPolyTranslations_extDeMorgan_deMorgan_classS5 V)

/-- With respect to `classS5`, any two finite complete Boolean bases `F` and `G` give equally
succinct modal logics (a single succinctness class). -/
theorem equallySuccinct_classS5_of_complete (V : Type u) [Infinite V] {F G : Set BooleanOp}
    (hF : F.Finite) (hG : G.Finite) (hFc : IsComplete V F) (hGc : IsComplete V G) :
    EquallySuccinct V (classS5 : Set (PointedKripke.{w, u} V)) F G := by
  have hDM_G : HasPolyTranslations V (classS5 : Set (PointedKripke.{w, u} V)) deMorganBasis G :=
    hasPolyTranslations_of_finite V classS5 finite_deMorganBasis hGc
      (.inl fun _ hf ↦ isLocallyMonotone_of_mem_deMorganBasis hf)
  have hDM_F : HasPolyTranslations V (classS5 : Set (PointedKripke.{w, u} V)) deMorganBasis F :=
    hasPolyTranslations_of_finite V classS5 finite_deMorganBasis hFc
      (.inl fun _ hf ↦ isLocallyMonotone_of_mem_deMorganBasis hf)
  exact equallySuccinct_iff.mpr
    ⟨(hasPolyTranslations_deMorgan_classS5_of_finite V hF).trans hDM_G,
      (hasPolyTranslations_deMorgan_classS5_of_finite V hG).trans hDM_F⟩

/-! ### Concrete Completeness and Joint Non-Vacuity Witnesses (`V = ℕ`) -/

/-- The singleton Sheffer-stroke basis `{nand}`. -/
def nandBasis : Set BooleanOp := {nand}

/-- Finiteness of `{nand}`. -/
theorem finite_nandBasis : nandBasis.Finite := Set.finite_singleton nand

/-- `{nand}` is locally monotone. -/
theorem forall_isLocallyMonotone_nandBasis : ∀ f ∈ nandBasis, f.IsLocallyMonotone := by
  rintro f rfl; exact isLocallyMonotone_nand

private lemma mem_nandBasis : nand ∈ nandBasis := Set.mem_singleton nand

private def nandNeg {V : Type u} (α : PropBasisFormula nandBasis V) :
    PropBasisFormula nandBasis V :=
  .app nand mem_nandBasis (Fin.cons α (fun _ ↦ α) : Fin nand.arity → _)

private def nandConj {V : Type u} (α β : PropBasisFormula nandBasis V) :
    PropBasisFormula nandBasis V :=
  nandNeg (.app nand mem_nandBasis (Fin.cons α (fun _ ↦ β) : Fin nand.arity → _))

private def nandDisj {V : Type u} (α β : PropBasisFormula nandBasis V) :
    PropBasisFormula nandBasis V :=
  .app nand mem_nandBasis
    (Fin.cons (nandNeg α) (fun _ ↦ nandNeg β) : Fin nand.arity → _)

private def nandVerum {V : Type u} (x₀ : V) : PropBasisFormula nandBasis V :=
  .app nand mem_nandBasis
    (Fin.cons (.var x₀) (fun _ ↦ nandNeg (.var x₀)) : Fin nand.arity → _)

private lemma eval_nandNeg {V : Type u} (α : PropBasisFormula nandBasis V) (I : V → Bool) :
    (nandNeg α).eval I = !(α.eval I) := by
  dsimp only [nandNeg]; rw [PropBasisFormula.eval_def]; simp

private lemma eval_nandConj {V : Type u} (α β : PropBasisFormula nandBasis V) (I : V → Bool) :
    (nandConj α β).eval I = (α.eval I && β.eval I) := by
  dsimp only [nandConj]; rw [eval_nandNeg, PropBasisFormula.eval_def]; simp

private lemma eval_nandDisj {V : Type u} (α β : PropBasisFormula nandBasis V) (I : V → Bool) :
    (nandDisj α β).eval I = (α.eval I || β.eval I) := by
  dsimp only [nandDisj]; rw [PropBasisFormula.eval_def]; simp [eval_nandNeg]

private lemma eval_nandVerum {V : Type u} (x₀ : V) (I : V → Bool) :
    (nandVerum x₀).eval I = true := by
  dsimp only [nandVerum]; rw [PropBasisFormula.eval_def]; simp [eval_nandNeg]

private def transToNand {V : Type u} (x₀ : V) :
    PropBasisFormula deMorganBasis V → PropBasisFormula nandBasis V
  | .var p => .var p
  | .app f _ a =>
      if h : f = neg then nandNeg (transToNand x₀ (a ⟨0, by rw [h]; decide⟩))
      else if h : f = conj then
        nandConj (transToNand x₀ (a ⟨0, by rw [h]; decide⟩))
          (transToNand x₀ (a ⟨1, by rw [h]; decide⟩))
      else if h : f = disj then
        nandDisj (transToNand x₀ (a ⟨0, by rw [h]; decide⟩))
          (transToNand x₀ (a ⟨1, by rw [h]; decide⟩))
      else if f = verum then nandVerum x₀
      else nandNeg (nandVerum x₀)

private lemma eval_transToNand {V : Type u} (x₀ : V) (ψ : PropBasisFormula deMorganBasis V)
    (I : V → Bool) : (transToNand x₀ ψ).eval I = ψ.eval I := by
  induction ψ with
  | var _ => rfl
  | app f hf a ih =>
    rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · simpa [transToNand, eval_nandNeg] using congrArg Bool.not (ih ⟨0, by decide⟩)
    · have h0 := ih ⟨0, by decide⟩
      have h1 := ih ⟨1, by decide⟩
      simpa [transToNand, show conj ≠ neg by decide, eval_nandConj] using
        congr (congrArg Bool.and h0) h1
    · have h0 := ih ⟨0, by decide⟩
      have h1 := ih ⟨1, by decide⟩
      simpa [transToNand, show disj ≠ neg by decide, show disj ≠ conj by decide, eval_nandDisj]
        using congr (congrArg Bool.or h0) h1
    · simp [transToNand, show verum ≠ neg by decide, show verum ≠ conj by decide,
        show verum ≠ disj by decide, eval_nandVerum]
    · simp [transToNand, show falsum ≠ neg by decide, show falsum ≠ conj by decide,
        show falsum ≠ disj by decide, show falsum ≠ verum by decide, eval_nandNeg, eval_nandVerum]

/-- Over any nonempty variable type `V`, `{nand}` is expressively complete. -/
theorem isComplete_nandBasis (V : Type u) [Nonempty V] : IsComplete V nandBasis := by
  let x₀ : V := Classical.arbitrary V
  exact isComplete_iff.mpr fun ψ ↦
    ⟨transToNand x₀ ψ, PropBasisFormula.equiv_iff.mpr (eval_transToNand x₀ ψ)⟩

/-- The finite basis `{xor, conj, verum}` containing non-locally-monotone `xor`. -/
def xorConjVerumBasis : Set BooleanOp := {BooleanOp.xor, conj, verum}

/-- Finiteness of `{xor, conj, verum}`. -/
theorem finite_xorConjVerumBasis : xorConjVerumBasis.Finite := by
  dsimp [xorConjVerumBasis]; exact Set.toFinite _

/-- `{xor, conj, verum}` contains the non-locally-monotone operation `xor`. -/
theorem exists_not_isLocallyMonotone_xorConjVerumBasis :
    ∃ g ∈ xorConjVerumBasis, ¬ g.IsLocallyMonotone :=
  ⟨BooleanOp.xor, Set.mem_insert _ _, not_isLocallyMonotone_xor⟩

private lemma mem_xorConjVerum_xor : BooleanOp.xor ∈ xorConjVerumBasis := Set.mem_insert _ _
private lemma mem_xorConjVerum_conj : conj ∈ xorConjVerumBasis :=
  Set.mem_insert_of_mem _ (Set.mem_insert _ _)
private lemma mem_xorConjVerum_verum : verum ∈ xorConjVerumBasis :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private def xorNeg {V : Type u} (α : PropBasisFormula xorConjVerumBasis V) :
    PropBasisFormula xorConjVerumBasis V :=
  .app BooleanOp.xor mem_xorConjVerum_xor
    (Fin.cons α (fun _ ↦ .verum mem_xorConjVerum_verum) : Fin BooleanOp.xor.arity → _)

private def xorConj {V : Type u} (α β : PropBasisFormula xorConjVerumBasis V) :
    PropBasisFormula xorConjVerumBasis V :=
  .app conj mem_xorConjVerum_conj (Fin.cons α (fun _ ↦ β) : Fin conj.arity → _)

private def xorDisj {V : Type u} (α β : PropBasisFormula xorConjVerumBasis V) :
    PropBasisFormula xorConjVerumBasis V :=
  xorNeg (xorConj (xorNeg α) (xorNeg β))

private lemma eval_xorNeg {V : Type u} (α : PropBasisFormula xorConjVerumBasis V) (I : V → Bool) :
    (xorNeg α).eval I = !(α.eval I) := by
  dsimp only [xorNeg]; rw [PropBasisFormula.eval_def]; simp

private lemma eval_xorConj {V : Type u} (α β : PropBasisFormula xorConjVerumBasis V)
    (I : V → Bool) : (xorConj α β).eval I = (α.eval I && β.eval I) := by
  dsimp only [xorConj]; rw [PropBasisFormula.eval_def]; simp

private lemma eval_xorDisj {V : Type u} (α β : PropBasisFormula xorConjVerumBasis V)
    (I : V → Bool) : (xorDisj α β).eval I = (α.eval I || β.eval I) := by
  simp only [xorDisj, eval_xorNeg, eval_xorConj]
  cases α.eval I <;> cases β.eval I <;> rfl

private def transToXor {V : Type u} :
    PropBasisFormula deMorganBasis V → PropBasisFormula xorConjVerumBasis V
  | .var p => .var p
  | .app f _ a =>
      if h : f = neg then xorNeg (transToXor (a ⟨0, by rw [h]; decide⟩))
      else if h : f = conj then
        xorConj (transToXor (a ⟨0, by rw [h]; decide⟩)) (transToXor (a ⟨1, by rw [h]; decide⟩))
      else if h : f = disj then
        xorDisj (transToXor (a ⟨0, by rw [h]; decide⟩)) (transToXor (a ⟨1, by rw [h]; decide⟩))
      else if f = verum then .verum mem_xorConjVerum_verum
      else xorNeg (.verum mem_xorConjVerum_verum)

private lemma eval_transToXor {V : Type u} (ψ : PropBasisFormula deMorganBasis V) (I : V → Bool) :
    (transToXor ψ).eval I = ψ.eval I := by
  induction ψ with
  | var _ => rfl
  | app f hf a ih =>
    rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · simpa [transToXor, eval_xorNeg] using congrArg Bool.not (ih ⟨0, by decide⟩)
    · have h0 := ih ⟨0, by decide⟩
      have h1 := ih ⟨1, by decide⟩
      simpa [transToXor, show conj ≠ neg by decide, eval_xorConj] using
        congr (congrArg Bool.and h0) h1
    · have h0 := ih ⟨0, by decide⟩
      have h1 := ih ⟨1, by decide⟩
      simpa [transToXor, show disj ≠ neg by decide, show disj ≠ conj by decide, eval_xorDisj]
        using congr (congrArg Bool.or h0) h1
    · simp [transToXor, show verum ≠ neg by decide, show verum ≠ conj by decide,
        show verum ≠ disj by decide]
    · simp [transToXor, show falsum ≠ neg by decide, show falsum ≠ conj by decide,
        show falsum ≠ disj by decide, show falsum ≠ verum by decide, eval_xorNeg]

/-- Over any variable type `V`, `{xor, conj, verum}` is expressively complete. -/
theorem isComplete_xorConjVerumBasis (V : Type u) : IsComplete V xorConjVerumBasis :=
  isComplete_iff.mpr fun ψ ↦ ⟨transToXor ψ, PropBasisFormula.equiv_iff.mpr (eval_transToXor ψ)⟩

/-- Joint non-vacuity witness for Case 1 of the main translation theorem: `ML[{maj}]` admits
polynomial translations in `ML[{nand}]` over `classK` on `V = ℕ`. -/
theorem hasPolyTranslations_maj_nand_classK :
    HasPolyTranslations ℕ (classK : Set (PointedKripke.{w, 0} ℕ)) {maj} nandBasis :=
  hasPolyTranslations_classK_of_finite ℕ (Set.finite_singleton maj) (isComplete_nandBasis ℕ)
    (.inl fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ isLocallyMonotone_maj)

/-- Over `V = ℕ`, `ML[{nand}]` lies in the De Morgan succinctness class wrt `classK`. -/
theorem equallySuccinct_nandBasis_deMorgan_classK :
    EquallySuccinct ℕ (classK : Set (PointedKripke.{w, 0} ℕ)) nandBasis deMorganBasis :=
  (equallySuccinct_deMorgan_classK_iff ℕ finite_nandBasis (isComplete_nandBasis ℕ)).mpr
    forall_isLocallyMonotone_nandBasis

/-- Over `V = ℕ`, `ML[{xor, conj, verum}]` lies in the extended De Morgan succinctness class wrt
`classK`. -/
theorem equallySuccinct_xorConjVerumBasis_extDeMorgan_classK :
    EquallySuccinct ℕ (classK : Set (PointedKripke.{w, 0} ℕ))
      xorConjVerumBasis extDeMorganBasis :=
  (equallySuccinct_extDeMorgan_classK_iff ℕ finite_xorConjVerumBasis
    (isComplete_xorConjVerumBasis ℕ)).mpr exists_not_isLocallyMonotone_xorConjVerumBasis

/-- Concrete separation over `V = ℕ`: `ML[{xor, conj, verum}]` and `ML[{nand}]` belong to
distinct succinctness classes wrt `classT`. -/
theorem not_equallySuccinct_xorConjVerumBasis_nandBasis_classT :
    ¬ EquallySuccinct ℕ (classT : Set (PointedKripke.{w, 0} ℕ)) xorConjVerumBasis nandBasis := by
  intro heq
  have h1 : HasPolyTranslations ℕ (classT : Set (PointedKripke.{w, 0} ℕ))
      xorConjVerumBasis deMorganBasis :=
    (equallySuccinct_iff.mp heq).1.trans
      (equallySuccinct_iff.mp
        (equallySuccinct_nandBasis_deMorgan_classK.anti_class classT_subset_classK)).1
  exact not_hasPolyTranslations_classT (isComplete_xorConjVerumBasis ℕ)
    exists_not_isLocallyMonotone_xorConjVerumBasis h1

/-- Concrete separation over `V = ℕ`: `ML[{xor, conj, verum}]` and `ML[{nand}]` belong to
distinct succinctness classes wrt `classK`. -/
theorem not_equallySuccinct_xorConjVerumBasis_nandBasis_classK :
    ¬ EquallySuccinct ℕ (classK : Set (PointedKripke.{w, 0} ℕ)) xorConjVerumBasis nandBasis :=
  fun heq ↦ not_equallySuccinct_xorConjVerumBasis_nandBasis_classT
    (heq.anti_class classT_subset_classK)

/-- Concrete collapse witness over `V = ℕ`: `ML[{xor, conj, verum}]` and `ML[{nand}]` are equally
succinct wrt `classS5`. -/
theorem equallySuccinct_xorConjVerumBasis_nandBasis_classS5 :
    EquallySuccinct ℕ (classS5 : Set (PointedKripke.{w, 0} ℕ)) xorConjVerumBasis nandBasis :=
  equallySuccinct_classS5_of_complete ℕ finite_xorConjVerumBasis finite_nandBasis
    (isComplete_xorConjVerumBasis ℕ) (isComplete_nandBasis ℕ)

end Papers.arxiv_2408_11651
