module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami and Themba Dube, "Revisiting Baer elements", arXiv:2405.11665 (v1),
https://arxiv.org/abs/2405.11665v1 (published in Int. Electron. J. Algebra, 37 (2025), pp. 201-219).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2405_11665.BaerClosures

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2405.11665`)

This module supplies compiling counterexamples on genuine reduced, compactly generated
multiplicative lattices (with `⊤` compact and products of compact elements compact) witnessing
every statement discrepancy documented in `README.md#formalization-notes`:

## Main declarations

- **Finite chain `OfFrame (Fin 3)`**:
  - `not_isCompactZElement_bot_fin3`, `not_isZElement_bot_fin3`: refutes the unguarded algebraic
    frame corollary (`main.tex` lines 404--406) since `OfFrame (Fin 3)` is a non-semisimple
    finite algebraic frame whose `⊥` Baer element fails to be a compact $z$-element.
  - `baerClosure_mid_fin3`, `not_isMultiplicativeNucleus_baerClosure_fin3`: refutes
    `baerClosure a = ⊤ → a = ⊤` (`\label{lclk}`(3)) and the multiplicative-nucleus claim
    (`main.tex` lines 574--580).
  - `maximal_isBaer_bot_fin3`, `not_isMaximal_bot_fin3`: refutes the maximal-Baer equivalence
    (`main.tex` lines 607--617), showing `⊥` is maximal among proper Baer elements of
    `OfFrame (Fin 3)` without being maximal in `OfFrame (Fin 3)`.
  - `baerElem_fin3_not_equiv`: shows `BaerElem (OfFrame (Fin 3))` has only two elements while
    `OfFrame (Fin 3)` has three, so `MulLatticeHom.id` does not factor through `BaerElem`.
- **Two-element domain `OfFrame Bool`**:
  - `top_isBaer_and_ne_bot_bool`: refutes the literal phrasing of Theorem `\label{cdbe}` ("no
    non-zero Baer element") and its proof claim `a⊥⊥ = ⊥`.
- **Semisimple coherent algebraic frame `OfFrame (TopologicalSpace.Opens BaerPt)`**:
  - `BaerPt`, `instTopologicalSpaceBaerPt`, `instIsCompactlyGeneratedMulOpensBaerPt`,
    `isSemisimple_opensBaerPt`, `natOpens`, `isBaer_natOpens`, `not_isZElement_natOpens`:
    a semisimple coherent algebraic frame whose non-compact Baer element `natOpens` fails to be
    a $z$-element, refuting the uncompactified Theorem `\label{beiz}` (`main.tex` lines
    390--402).
  - `ultrafilterHom`, `ultrafilterHom_surjective`, `not_sSup_preserving_ultrafilterHom`:
    a surjective multiplicative lattice homomorphism (preserving binary joins, binary meets, and
    multiplication) that fails to preserve arbitrary joins and hence cannot arise from any closure
    operator (`main.tex` lines 591--596).
- **Four-element reduced multiplicative lattice `FourChain`**:
  - `FourChain`, `fourToThreeHom`, `fourToThreeHom_surjective`, `fourToThreeHom_sSup`,
    `not_exists_strictQuanticNucleus_fourToThree`, `canonical_closure_not_strictQuanticNucleus`:
    a surjective arbitrary-join-preserving multiplicative lattice homomorphism onto
    `OfFrame (Fin 3)` that cannot arise from any strict quantic nucleus satisfying
    `j (a * b) = j a * j b` (`main.tex` lines 556--559, 591--596).

## Source correspondence

Corresponds to `README.md#formalization-notes` and `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11665

open MultiplicativeLattice

/-! ### Finite Frame Counterexamples on `OfFrame (Fin 3)` and `OfFrame Bool` -/

section FiniteFrameWitnesses

private lemma isCompactElement_fin3 (x : OfFrame (Fin 3)) : IsCompactElement x := by
  have : Finite (OfFrame (Fin 3)) := Finite.of_equiv (Fin 3) OfFrame.equiv.symm
  have : WellFoundedGT (OfFrame (Fin 3)) := Finite.to_wellFoundedGT
  exact IsCompactElement.of_wellFoundedGT x

private lemma fin3_mid_ne_top : (⟨1⟩ : OfFrame (Fin 3)) ≠ ⊤ :=
  fun h ↦ absurd (congrArg OfFrame.of h) (by decide)

private lemma fin3_mid_lt_top : (⟨1⟩ : OfFrame (Fin 3)) < ⊤ :=
  lt_top_iff_ne_top.mpr fin3_mid_ne_top

private lemma fin3_bot_lt_top : IsProper (⊥ : OfFrame (Fin 3)) :=
  lt_top_iff_ne_top.mpr fun h ↦ absurd (congrArg OfFrame.of h) (by decide)

private lemma not_isBaer_mid_fin3 : ¬ IsBaer (⟨1⟩ : OfFrame (Fin 3)) := by
  intro hbaer
  have hle : ann (ann (⟨1⟩ : OfFrame (Fin 3))) ≤ ⟨1⟩ :=
    hbaer ⟨1⟩ (isCompactElement_fin3 ⟨1⟩) le_rfl
  have hann1 : ann (⟨1⟩ : OfFrame (Fin 3)) = ⊥ := by
    apply le_bot_iff.mp
    have hm : ∀ y : OfFrame (Fin 3), y * ⟨1⟩ = ⊥ → y = ⊥ := by
      rintro ⟨y⟩ hy
      have hy' : min y 1 = 0 := congrArg OfFrame.of hy
      fin_cases y
      · rfl
      · exact absurd hy' (by decide)
      · exact absurd hy' (by decide)
    rw [ann_def]
    exact sSup_le fun y hy ↦ (hm y hy).le
  have hann2 : ann (ann (⟨1⟩ : OfFrame (Fin 3))) = ⊤ := by
    rw [hann1, ann_bot]
  rw [hann2] at hle
  exact fin3_mid_lt_top.not_ge hle

/-- In `OfFrame (Fin 3)`, every maximal element equals `⟨1⟩`. -/
private lemma eq_mid_of_isMaximal_fin3 {m : OfFrame (Fin 3)} (hm : IsMaximal m) : m = ⟨1⟩ := by
  rcases m with ⟨m⟩
  fin_cases m
  · exfalso
    have hle : (⟨0⟩ : OfFrame (Fin 3)) ≤ ⟨1⟩ := by decide
    have heq := hm.2 ⟨1⟩ hle fin3_mid_lt_top
    exact absurd (congrArg OfFrame.of heq) (by decide)
  · rfl
  · exact absurd (OfFrame.ext rfl) hm.1.ne

/-- Counterexample for Corollary (lines 404--406): `OfFrame (Fin 3)` is a finite algebraic frame
satisfying all standing assumptions, yet `⊥` is a Baer element that is not a compact
$z$-element (because `OfFrame (Fin 3)` is not semisimple). -/
theorem not_isCompactZElement_bot_fin3 : ¬ IsCompactZElement (⊥ : OfFrame (Fin 3)) := by
  intro hz
  have hmax_eq : maxAbove (⟨1⟩ : OfFrame (Fin 3)) = maxAbove (⊥ : OfFrame (Fin 3)) := by
    ext m
    simp only [mem_maxAbove_iff]
    constructor
    · rintro ⟨hm, _⟩; exact ⟨hm, bot_le⟩
    · rintro ⟨hm, _⟩; exact ⟨hm, (eq_mid_of_isMaximal_fin3 hm).ge⟩
  have hle : (⟨1⟩ : OfFrame (Fin 3)) ≤ ⊥ :=
    hz ⟨1⟩ ⊥ (isCompactElement_fin3 ⟨1⟩) IsCompactElement.bot hmax_eq le_rfl
  exact absurd (OfFrame.of_le_of.mpr hle) (by decide)

/-- `⊥` in `OfFrame (Fin 3)` is likewise not a $z$-element. -/
theorem not_isZElement_bot_fin3 : ¬ IsZElement (⊥ : OfFrame (Fin 3)) := by
  intro hz
  exact not_isCompactZElement_bot_fin3 fun a b _ _ hab hbx ↦ hz a b hab hbx

/-- Counterexample for Proposition `\label{lclk}`(3) (lines 471--472): in `OfFrame (Fin 3)`,
`⟨1⟩ ≠ ⊤` yet `baerClosure ⟨1⟩ = ⊤`. -/
theorem baerClosure_mid_fin3 :
    baerClosure (⟨1⟩ : OfFrame (Fin 3)) = ⊤ ∧ (⟨1⟩ : OfFrame (Fin 3)) ≠ ⊤ := by
  refine ⟨top_unique (le_sInf ?_), fin3_mid_ne_top⟩
  rintro ⟨x⟩ ⟨hxbaer, hxle⟩
  fin_cases x
  · exact absurd (OfFrame.of_le_of.mpr hxle) (by decide)
  · exact absurd hxbaer not_isBaer_mid_fin3
  · exact le_rfl

/-- Counterexample for Proposition (lines 574--580, second claim): `baerClosure` on
`OfFrame (Fin 3)` is not a multiplicative nucleus. -/
theorem not_isMultiplicativeNucleus_baerClosure_fin3 :
    ¬ IsMultiplicativeNucleus (baerClosure : OfFrame (Fin 3) → OfFrame (Fin 3)) := by
  intro hmult
  have h1 := (hmult.2.1 ⟨1⟩).mp baerClosure_mid_fin3.1
  exact baerClosure_mid_fin3.2 h1

/-- Counterexample for Proposition (lines 607--617): in `OfFrame (Fin 3)`, `⊥` is maximal among
proper Baer elements, yet `⊥` is not maximal in `OfFrame (Fin 3)`. -/
theorem maximal_isBaer_bot_fin3 :
    Maximal (fun x : OfFrame (Fin 3) ↦ IsBaer x ∧ IsProper x) ⊥ := by
  refine ⟨⟨isBaer_bot, fin3_bot_lt_top⟩, fun x hx _ ↦ ?_⟩
  rcases x with ⟨x⟩
  fin_cases x
  · exact le_rfl
  · exact absurd hx.1 not_isBaer_mid_fin3
  · exact absurd (OfFrame.ext rfl) hx.2.ne

/-- `⊥` is not a maximal element in `OfFrame (Fin 3)`. -/
theorem not_isMaximal_bot_fin3 : ¬ IsMaximal (⊥ : OfFrame (Fin 3)) := by
  intro hm
  exact absurd (congrArg OfFrame.of (eq_mid_of_isMaximal_fin3 hm)) (by decide)

private lemma not_equiv_fin3_of_two_values {α : Type*} (u v : α)
    (hmem : ∀ x : α, x = u ∨ x = v) : IsEmpty (α ≃ OfFrame (Fin 3)) := by
  refine ⟨fun e ↦ ?_⟩
  let a := e.symm ⟨0⟩
  let b := e.symm ⟨1⟩
  let c := e.symm ⟨2⟩
  have hab : a ≠ b := fun h ↦ by
    have := congrArg e h
    simp only [a, b, Equiv.apply_symm_apply] at this
    exact absurd (congrArg OfFrame.of this) (by decide)
  have hac : a ≠ c := fun h ↦ by
    have := congrArg e h
    simp only [a, c, Equiv.apply_symm_apply] at this
    exact absurd (congrArg OfFrame.of this) (by decide)
  have hbc : b ≠ c := fun h ↦ by
    have := congrArg e h
    simp only [b, c, Equiv.apply_symm_apply] at this
    exact absurd (congrArg OfFrame.of this) (by decide)
  rcases hmem a with ha | ha <;> rcases hmem b with hb | hb <;> rcases hmem c with hc | hc
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)
  · exact hac (ha.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hac (ha.trans hc.symm)
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)

/-- Counterexample for the literal `baerClosure`-quotient reading of Theorem (lines 591--596):
`OfFrame (Fin 3)` has 3 elements whereas `BaerElem (OfFrame (Fin 3))` has only 2 elements, so no
bijection `BaerElem (OfFrame (Fin 3)) ≃ OfFrame (Fin 3)` exists. -/
theorem baerElem_fin3_not_equiv : IsEmpty (BaerElem (OfFrame (Fin 3)) ≃ OfFrame (Fin 3)) := by
  refine not_equiv_fin3_of_two_values ⊥ ⊤ fun x ↦ ?_
  rcases x with ⟨⟨x⟩, hx⟩
  fin_cases x
  · exact Or.inl (BaerElem.ext (by rw [BaerElem.coe_bot]; rfl))
  · exact absurd hx not_isBaer_mid_fin3
  · exact Or.inr (BaerElem.ext (by rw [BaerElem.coe_top]; rfl))

/-- Counterexample for Theorem `\label{cdbe}` (lines 414--421): `OfFrame Bool` is a domain
satisfying all standing assumptions, yet `⊤` is a nonzero Baer element with `ann (ann ⊤) ≠ ⊥`. -/
theorem top_isBaer_and_ne_bot_bool :
    IsDomain (OfFrame Bool) ∧ IsBaer (⊤ : OfFrame Bool) ∧
      (⊤ : OfFrame Bool) ≠ ⊥ ∧ ann (ann (⊤ : OfFrame Bool)) ≠ ⊥ := by
  refine ⟨isDomain_ofFrame_bool, isBaer_top, fun h ↦ absurd (congrArg OfFrame.of h) (by decide),
    fun h ↦ ?_⟩
  rw [ann_ann_top] at h
  exact absurd (congrArg OfFrame.of h) (by decide)

end FiniteFrameWitnesses

/-! ### Semisimple Coherent Frame Witness (`BaerPt`) and Ultrafilter Homomorphism -/

section CoherentFrameWitness

open TopologicalSpace

/-- Underlying point type `ℕ ∪ {η, ∞}` for a semisimple coherent algebraic frame where a
non-compact Baer element fails `IsZElement`, and where a non-principal ultrafilter produces a
surjective `MulLatticeHom` failing arbitrary-join preservation. -/
inductive BaerPt : Type
  | nat : ℕ → BaerPt
  | eta : BaerPt
  | infty : BaerPt
  deriving DecidableEq

/-- Topology on `BaerPt`: every subset of `ℕ` is open; neighborhoods of `η` are cofinite in `ℕ`;
neighborhoods of `∞` contain `η` and are cofinite in `ℕ`. -/
instance instTopologicalSpaceBaerPt : TopologicalSpace BaerPt where
  IsOpen U :=
    (BaerPt.eta ∈ U → {n : ℕ | BaerPt.nat n ∉ U}.Finite) ∧
    (BaerPt.infty ∈ U → BaerPt.eta ∈ U ∧ {n : ℕ | BaerPt.nat n ∉ U}.Finite)
  isOpen_univ := ⟨fun _ ↦ by simp, fun _ ↦ ⟨Set.mem_univ _, by simp⟩⟩
  isOpen_inter U V hU hV := by
    have hfin : ∀ {A B : Set BaerPt}, {n : ℕ | BaerPt.nat n ∉ A}.Finite →
        {n : ℕ | BaerPt.nat n ∉ B}.Finite → {n : ℕ | BaerPt.nat n ∉ A ∩ B}.Finite := by
      intro A B hA hB
      refine (hA.union hB).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and] at hn
      by_cases hnA : BaerPt.nat n ∈ A
      · exact Or.inr (hn hnA)
      · exact Or.inl hnA
    exact ⟨fun ⟨h1, h2⟩ ↦ hfin (hU.1 h1) (hV.1 h2),
      fun ⟨h1, h2⟩ ↦ ⟨⟨(hU.2 h1).1, (hV.2 h2).1⟩, hfin (hU.2 h1).2 (hV.2 h2).2⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨U, hUS, hU⟩ ↦ ?_, fun ⟨U, hUS, hU⟩ ↦ ⟨⟨U, hUS, (hS U hUS).2 hU |>.1⟩, ?_⟩⟩
    · exact ((hS U hUS).1 hU).subset fun n hn hmem ↦ hn ⟨U, hUS, hmem⟩
    · exact ((hS U hUS).2 hU).2.subset fun n hn hmem ↦ hn ⟨U, hUS, hmem⟩

private def singletonNatOpen (n : ℕ) : Opens BaerPt where
  carrier := {BaerPt.nat n}
  is_open' :=
    ⟨fun h ↦ absurd (Set.mem_singleton_iff.mp h) (fun hh ↦ BaerPt.noConfusion hh),
     fun h ↦ absurd (Set.mem_singleton_iff.mp h) (fun hh ↦ BaerPt.noConfusion hh)⟩

private lemma isCompactElement_singletonNat (n : ℕ) :
    IsCompactElement (OfFrame.toOfFrame (singletonNatOpen n)) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S _ _ hle
  have hmem : BaerPt.nat n ∈ (sSup (OfFrame.of '' S) : Opens BaerPt) := by
    rw [← OfFrame.of_sSup]
    exact hle (by rfl : BaerPt.nat n ∈ singletonNatOpen n)
  rw [Opens.mem_sSup] at hmem
  rcases hmem with ⟨_, ⟨U, hUS, rfl⟩, hnU⟩
  refine ⟨U, hUS, fun p hp ↦ ?_⟩
  cases hp
  exact hnU

private lemma isCompactElement_of_eta_mem {U : Opens BaerPt}
    (heta : BaerPt.eta ∈ U) : IsCompactElement (OfFrame.toOfFrame U) := by
  classical
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S _ hSdir hle
  have hle' : U ≤ sSup (OfFrame.of '' S) := by
    rw [← OfFrame.of_sSup]
    exact hle
  have heta_sup : BaerPt.eta ∈ sSup (OfFrame.of '' S) := hle' heta
  rw [Opens.mem_sSup] at heta_sup
  rcases heta_sup with ⟨_, ⟨U₀, hU₀S, rfl⟩, hetaU₀⟩
  have hfin : {n : ℕ | BaerPt.nat n ∉ U₀.of}.Finite := U₀.of.2.1 hetaU₀
  let F : Finset ℕ := hfin.toFinset.filter (fun n ↦ BaerPt.nat n ∈ U)
  have hF_cov : ∀ G : Finset ℕ, G ⊆ F →
      ∃ W ∈ S, U₀ ≤ W ∧ ∀ n ∈ G, BaerPt.nat n ∈ W.of := by
    intro G hG
    induction G using Finset.induction_on with
    | empty => exact ⟨U₀, hU₀S, le_rfl, fun _ h ↦ by simp at h⟩
    | @insert k G _ ih =>
      obtain ⟨W₁, hW₁S, hU₀W₁, hGcov⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert k G) hG)
      have hkU : BaerPt.nat k ∈ U := (Finset.mem_filter.mp (hG (Finset.mem_insert_self k G))).2
      have hksup : BaerPt.nat k ∈ sSup (OfFrame.of '' S) := hle' hkU
      rw [Opens.mem_sSup] at hksup
      rcases hksup with ⟨_, ⟨Wk, hWkS, rfl⟩, hkWk⟩
      obtain ⟨W, hWS, hW₁W, hWkW⟩ := hSdir W₁ hW₁S Wk hWkS
      refine ⟨W, hWS, hU₀W₁.trans hW₁W, fun n hn ↦ ?_⟩
      rcases Finset.mem_insert.mp hn with rfl | hnG
      · exact hWkW hkWk
      · exact hW₁W (hGcov n hnG)
  obtain ⟨W₁, hW₁S, hU₀W₁, hFcov⟩ := hF_cov F Finset.Subset.rfl
  obtain ⟨W, hWS, hW₁W, hinfW⟩ :
      ∃ W ∈ S, W₁ ≤ W ∧ (BaerPt.infty ∈ U → BaerPt.infty ∈ W.of) := by
    by_cases hinf : BaerPt.infty ∈ U
    · have hinf_sup : BaerPt.infty ∈ sSup (OfFrame.of '' S) := hle' hinf
      rw [Opens.mem_sSup] at hinf_sup
      rcases hinf_sup with ⟨_, ⟨Winf, hWinfS, rfl⟩, hinfWinf⟩
      obtain ⟨W, hWS, hW₁W, hWinfW⟩ := hSdir W₁ hW₁S Winf hWinfS
      exact ⟨W, hWS, hW₁W, fun _ ↦ hWinfW hinfWinf⟩
    · exact ⟨W₁, hW₁S, le_rfl, fun h ↦ absurd h hinf⟩
  refine ⟨W, hWS, fun p hp ↦ ?_⟩
  cases p with
  | nat n =>
    by_cases hnU₀ : BaerPt.nat n ∈ U₀.of
    · exact hW₁W (hU₀W₁ hnU₀)
    · have hnF : n ∈ F := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hnU₀, hp⟩
      exact hW₁W (hFcov n hnF)
  | eta => exact hW₁W (hU₀W₁ hetaU₀)
  | infty => exact hinfW hp

private lemma of_finset_sup_baerPt (t : Finset (OfFrame (Opens BaerPt))) :
    (t.sup id).of = t.sup (fun u ↦ u.of) := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert u t _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, id_eq, OfFrame.of_sup, ih]

private lemma finite_nat_of_isCompactElement_of_eta_notMem
    {c : OfFrame (Opens BaerPt)} (hc : IsCompactElement c) (heta : BaerPt.eta ∉ c.of) :
    {n : ℕ | BaerPt.nat n ∈ c.of}.Finite := by
  classical
  let s : Set (OfFrame (Opens BaerPt)) :=
    {u : OfFrame (Opens BaerPt) | ∃ n : ℕ, BaerPt.nat n ∈ c.of ∧
      u = OfFrame.toOfFrame (singletonNatOpen n)}
  have hle : c ≤ sSup s := by
    change c.of ≤ (sSup s).of
    rw [OfFrame.of_sSup]
    intro p hp
    cases p with
    | nat n =>
      rw [Opens.mem_sSup]
      refine ⟨singletonNatOpen n, ⟨OfFrame.toOfFrame (singletonNatOpen n),
        ⟨n, hp, rfl⟩, rfl⟩, rfl⟩
    | eta => exact absurd hp heta
    | infty => exact absurd (c.of.2.2 hp).1 heta
  obtain ⟨t, hts, hct⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup c).mp hc s hle
  have hsub : {n : ℕ | BaerPt.nat n ∈ c.of} ⊆
      ⋃ u ∈ t, {n : ℕ | BaerPt.nat n ∈ u.of} := by
    intro n hn
    have hn_sup : BaerPt.nat n ∈ (t.sup id : OfFrame (Opens BaerPt)).of := hct hn
    rw [of_finset_sup_baerPt] at hn_sup
    change BaerPt.nat n ∈ (t.sup (fun u ↦ u.of) : Opens BaerPt) at hn_sup
    rw [← SetLike.mem_coe, Opens.coe_finset_sup] at hn_sup
    have hmem : ∃ u ∈ t, BaerPt.nat n ∈ u.of := by
      simpa [Finset.sup_eq_iSup] using hn_sup
    rcases hmem with ⟨u, hut, hnu⟩
    exact Set.mem_biUnion hut (show n ∈ {k : ℕ | BaerPt.nat k ∈ u.of} from hnu)
  refine (t.finite_toSet.biUnion fun u hu ↦ ?_).subset hsub
  obtain ⟨m, _, rfl⟩ := hts hu
  refine (Set.finite_singleton m).subset fun n hn ↦ ?_
  cases hn
  rfl

private lemma isCompactElement_of_fin_nat_subset {a : OfFrame (Opens BaerPt)}
    (heta : BaerPt.eta ∉ a.of) (hinf : BaerPt.infty ∉ a.of)
    (hfin : {n : ℕ | BaerPt.nat n ∈ a.of}.Finite) : IsCompactElement a := by
  have heq : a = hfin.toFinset.sup fun n ↦ OfFrame.toOfFrame (singletonNatOpen n) := by
    apply le_antisymm
    · intro p hp
      cases p with
      | nat n =>
        have hnF : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hp
        have hle := Finset.le_sup (f := fun k ↦ OfFrame.toOfFrame (singletonNatOpen k)) hnF
        exact hle (by rfl : BaerPt.nat n ∈ singletonNatOpen n)
      | eta => exact absurd hp heta
      | infty => exact absurd hp hinf
    · refine Finset.sup_le fun n hn p hp ↦ ?_
      cases hp
      exact hfin.mem_toFinset.mp hn
  rw [heq]
  exact isCompactElement_finsetSup hfin.toFinset fun n _ ↦ isCompactElement_singletonNat n

/-- `OfFrame (TopologicalSpace.Opens BaerPt)` satisfies `IsCompactlyGeneratedMul` (and is in fact
a coherent algebraic frame). -/
instance instIsCompactlyGeneratedMulOpensBaerPt :
    IsCompactlyGeneratedMul (OfFrame (Opens BaerPt)) where
  exists_isLUB a := by
    by_cases heta : BaerPt.eta ∈ a.of
    · exact ⟨{a}, fun _ hx ↦ hx ▸ isCompactElement_of_eta_mem heta, isLUB_singleton⟩
    · refine ⟨{u | ∃ n : ℕ, BaerPt.nat n ∈ a.of ∧
          u = OfFrame.toOfFrame (singletonNatOpen n)}, ?_, ?_⟩
      · rintro _ ⟨n, _, rfl⟩
        exact isCompactElement_singletonNat n
      · constructor
        · rintro _ ⟨n, hn, rfl⟩ p hp
          cases hp
          exact hn
        · intro b hb p hp
          cases p with
          | nat n =>
            exact hb ⟨n, hp, rfl⟩ (by rfl : BaerPt.nat n ∈ singletonNatOpen n)
          | eta => exact absurd hp heta
          | infty => exact absurd (a.of.2.2 hp).1 heta
  isCompactElement_top := isCompactElement_of_eta_mem (Set.mem_univ _)
  isCompactElement_mul a b ha hb := by
    by_cases ha_eta : BaerPt.eta ∈ a.of
    · by_cases hb_eta : BaerPt.eta ∈ b.of
      · exact isCompactElement_of_eta_mem ⟨ha_eta, hb_eta⟩
      · exact isCompactElement_of_fin_nat_subset (fun h ↦ hb_eta h.2)
          (fun h ↦ hb_eta (b.of.2.2 h.2).1)
          ((finite_nat_of_isCompactElement_of_eta_notMem hb hb_eta).subset fun _ h ↦ h.2)
    · exact isCompactElement_of_fin_nat_subset (fun h ↦ ha_eta h.1)
        (fun h ↦ ha_eta (a.of.2.2 h.1).1)
        ((finite_nat_of_isCompactElement_of_eta_notMem ha ha_eta).subset fun _ h ↦ h.1)

private def complNatOpen (n : ℕ) : Opens BaerPt where
  carrier := {p : BaerPt | p ≠ BaerPt.nat n}
  is_open' :=
    ⟨fun _ ↦ (Set.finite_singleton n).subset fun m hm ↦ by
       simp only [Set.mem_ofPred_eq, not_ne_iff] at hm
       exact Set.mem_singleton_iff.mpr (BaerPt.nat.inj hm),
     fun _ ↦ ⟨fun h ↦ BaerPt.noConfusion h, (Set.finite_singleton n).subset fun m hm ↦ by
       simp only [Set.mem_ofPred_eq, not_ne_iff] at hm
       exact Set.mem_singleton_iff.mpr (BaerPt.nat.inj hm)⟩⟩

/-- The open set `BaerPt \ {∞}`, which is maximal in `Opens BaerPt`. -/
def etaOpens : OfFrame (Opens BaerPt) :=
  OfFrame.toOfFrame
    ⟨{p : BaerPt | p ≠ BaerPt.infty},
     ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h⟩⟩

/-- The open set `Set.range BaerPt.nat`, a non-compact Baer element in `OfFrame (Opens BaerPt)`
that fails `IsZElement`. -/
def natOpens : OfFrame (Opens BaerPt) :=
  OfFrame.toOfFrame
    ⟨Set.range BaerPt.nat,
     ⟨fun ⟨_, h⟩ ↦ BaerPt.noConfusion h, fun ⟨_, h⟩ ↦ BaerPt.noConfusion h⟩⟩

private lemma isMaximal_complSingleton {pt : BaerPt}
    {U : Opens BaerPt} (hU : (U : Set BaerPt) = {p : BaerPt | p ≠ pt}) :
    IsMaximal (OfFrame.toOfFrame U) := by
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun x hle hlt ↦ ?_⟩
  · have hmem : pt ∈ (⊤ : Opens BaerPt) := trivial
    have hpt : pt ∈ U := by
      have hU_top : U = ⊤ := congrArg OfFrame.of htop
      rw [hU_top]
      exact hmem
    rw [← SetLike.mem_coe, hU] at hpt
    exact hpt rfl
  · apply OfFrame.ext
    ext p
    by_cases hp : p = pt
    · subst hp
      constructor
      · intro h
        exfalso
        have hmem : p ∈ (U : Set BaerPt) := h
        rw [hU] at hmem
        exact hmem rfl
      · intro hx
        exfalso
        apply hlt.ne
        apply OfFrame.ext
        ext q
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        by_cases hq : q = p
        · exact hq ▸ hx
        · have hmem : q ∈ (U : Set BaerPt) := by rw [hU]; exact hq
          exact hle hmem
    · have hmemU : p ∈ (U : Set BaerPt) := by rw [hU]; exact hp
      exact ⟨fun _ ↦ hle hmemU, fun _ ↦ hmemU⟩

/-- `OfFrame (TopologicalSpace.Opens BaerPt)` is semisimple. -/
theorem isSemisimple_opensBaerPt : IsSemisimple (OfFrame (Opens BaerPt)) := by
  rw [isSemisimple_iff, jacobsonRadical_def]
  apply le_bot_iff.mp
  let J := sInf {m : OfFrame (Opens BaerPt) | IsMaximal m}
  have hJn : ∀ n : ℕ, BaerPt.nat n ∉ J.of := fun n hn ↦ by
    have hm : IsMaximal (OfFrame.toOfFrame (complNatOpen n)) :=
      isMaximal_complSingleton (pt := BaerPt.nat n) rfl
    exact (sInf_le hm : J ≤ OfFrame.toOfFrame (complNatOpen n)) hn rfl
  have hJinf : BaerPt.infty ∉ J.of := fun hinf ↦ by
    have hm : IsMaximal etaOpens :=
      isMaximal_complSingleton (pt := BaerPt.infty) rfl
    exact (sInf_le hm : J ≤ etaOpens) hinf rfl
  have hJeta : BaerPt.eta ∉ J.of := fun heta ↦ by
    have hfin := J.of.2.1 heta
    have huniv : (Set.univ : Set ℕ).Finite := hfin.subset fun n _ ↦ hJn n
    exact Set.infinite_univ huniv
  intro p hp
  cases p with
  | nat n => exact absurd hp (hJn n)
  | eta => exact absurd hp hJeta
  | infty => exact absurd hp hJinf

/-- `natOpens` is a Baer element in `OfFrame (Opens BaerPt)`. -/
theorem isBaer_natOpens : IsBaer natOpens := by
  intro c hc hle
  have heta : BaerPt.eta ∉ c.of := fun h ↦ by
    rcases hle h with ⟨_, hnat⟩
    exact BaerPt.noConfusion hnat
  have hfin : {n : ℕ | BaerPt.nat n ∈ c.of}.Finite :=
    finite_nat_of_isCompactElement_of_eta_notMem hc heta
  have hfin_compl : {n : ℕ | BaerPt.nat n ∉ (c.of : Set BaerPt)ᶜ}.Finite := by
    simpa only [Set.mem_compl_iff, SetLike.mem_coe, not_not] using hfin
  have hopen_compl : IsOpen (c.of : Set BaerPt)ᶜ :=
    ⟨fun _ ↦ hfin_compl, fun _ ↦ ⟨fun h ↦ heta h, hfin_compl⟩⟩
  have hann_c : (ann c).of = ⟨(c.of : Set BaerPt)ᶜ, hopen_compl⟩ := by
    ext p
    rw [OfFrame.of_ann, Opens.coe_compl_eq_interior_compl, hopen_compl.interior_eq]
    rfl
  have hann_ann_c : ann (ann c) = c := by
    apply OfFrame.ext
    ext p
    rw [OfFrame.of_ann, Opens.coe_compl_eq_interior_compl]
    have hcomp_eq : ((ann c).of : Set BaerPt)ᶜ = (c.of : Set BaerPt) := by
      rw [hann_c]
      exact compl_compl _
    rw [hcomp_eq, c.of.isOpen.interior_eq]
  rw [hann_ann_c]
  exact hle

/-- Counterexample for uncompactified Theorem `\label{beiz}` (lines 390--402): in the semisimple
coherent algebraic frame `OfFrame (TopologicalSpace.Opens BaerPt)`, `natOpens` is a Baer
element that is not a $z$-element. -/
theorem not_isZElement_natOpens : ¬ IsZElement natOpens := by
  intro hz
  have hnat_le_eta : natOpens ≤ etaOpens := fun p hp ↦ by
    rcases hp with ⟨n, rfl⟩
    intro h
    exact BaerPt.noConfusion h
  have hmax_eq : maxAbove etaOpens = maxAbove natOpens := by
    ext m
    simp only [mem_maxAbove_iff]
    constructor
    · rintro ⟨hm, hle⟩
      exact ⟨hm, hnat_le_eta.trans hle⟩
    · rintro ⟨hm, hle⟩
      refine ⟨hm, fun p hp ↦ ?_⟩
      cases p with
      | nat n => exact hle ⟨n, rfl⟩
      | eta =>
        by_contra hneta
        have hlt_eta : natOpens < etaOpens := by
          refine lt_of_le_of_ne hnat_le_eta fun heq ↦ ?_
          have hmem : BaerPt.eta ∈ etaOpens.of := fun h ↦ BaerPt.noConfusion h
          rw [← heq] at hmem
          rcases hmem with ⟨_, h⟩
          exact BaerPt.noConfusion h
        have hm_le_nat : m ≤ natOpens := fun q hq ↦ by
          cases q with
          | nat k => exact ⟨k, rfl⟩
          | eta => exact absurd hq hneta
          | infty => exact absurd (m.of.2.2 hq).1 hneta
        have hm_eq_nat : m = natOpens := le_antisymm hm_le_nat hle
        have hlt_top : etaOpens < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
          have hmem : BaerPt.infty ∈ (⊤ : Opens BaerPt) := trivial
          have heq' : etaOpens.of = ⊤ := congrArg OfFrame.of htop
          have hmem' : BaerPt.infty ∈ etaOpens.of := heq' ▸ hmem
          exact hmem' rfl
        have hlt' : m < etaOpens := hm_eq_nat ▸ hlt_eta
        exact hlt'.ne (hm.2 etaOpens hlt'.le hlt_top)
      | infty => exact absurd rfl hp
  have hle : etaOpens ≤ natOpens := hz etaOpens natOpens hmax_eq le_rfl
  have hmem : BaerPt.eta ∈ natOpens.of := hle (fun h ↦ BaerPt.noConfusion h)
  rcases hmem with ⟨_, h⟩
  exact BaerPt.noConfusion h

/-- Non-principal ultrafilter homomorphism `OfFrame (Opens BaerPt) → OfFrame Bool` induced by
`Filter.hyperfilter ℕ`, preserving finite joins, finite meets, and multiplication. -/
noncomputable def ultrafilterHom :
    MulLatticeHom (OfFrame (Opens BaerPt)) (OfFrame Bool) where
  toFun U :=
    let _ := Classical.propDecidable
    if {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥
  map_sup' U V := by
    classical
    have hset : {n : ℕ | BaerPt.nat n ∈ (U ⊔ V).of} =
        {n : ℕ | BaerPt.nat n ∈ U.of} ∪ {n : ℕ | BaerPt.nat n ∈ V.of} := rfl
    change (if {n : ℕ | BaerPt.nat n ∈ (U ⊔ V).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥) =
      (if {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥) ⊔
      (if {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥)
    rw [hset]
    by_cases hU : {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ <;>
      by_cases hV : {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ <;>
      simp [Ultrafilter.union_mem_iff, hU, hV]
  map_inf' U V := by
    classical
    have hset : {n : ℕ | BaerPt.nat n ∈ (U ⊓ V).of} =
        {n : ℕ | BaerPt.nat n ∈ U.of} ∩ {n : ℕ | BaerPt.nat n ∈ V.of} := rfl
    have hinter : ∀ A B : Set ℕ,
        A ∩ B ∈ Filter.hyperfilter ℕ ↔ A ∈ Filter.hyperfilter ℕ ∧ B ∈ Filter.hyperfilter ℕ :=
      fun _ _ ↦ Filter.inter_mem_iff
    change (if {n : ℕ | BaerPt.nat n ∈ (U ⊓ V).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥) =
      (if {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥) ⊓
      (if {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥)
    rw [hset]
    by_cases hU : {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ <;>
      by_cases hV : {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ <;>
      simp [hinter, hU, hV]
  map_mul' U V := by
    classical
    have hset : {n : ℕ | BaerPt.nat n ∈ (U * V).of} =
        {n : ℕ | BaerPt.nat n ∈ U.of} ∩ {n : ℕ | BaerPt.nat n ∈ V.of} := rfl
    have hinter : ∀ A B : Set ℕ,
        A ∩ B ∈ Filter.hyperfilter ℕ ↔ A ∈ Filter.hyperfilter ℕ ∧ B ∈ Filter.hyperfilter ℕ :=
      fun _ _ ↦ Filter.inter_mem_iff
    change (if {n : ℕ | BaerPt.nat n ∈ (U * V).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥) =
      (if {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥) *
      (if {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ then ⊤ else ⊥)
    rw [hset]
    by_cases hU : {n : ℕ | BaerPt.nat n ∈ U.of} ∈ Filter.hyperfilter ℕ <;>
      by_cases hV : {n : ℕ | BaerPt.nat n ∈ V.of} ∈ Filter.hyperfilter ℕ <;>
      simp [hinter, hU, hV]

/-- `ultrafilterHom` is surjective onto `OfFrame Bool`. -/
theorem ultrafilterHom_surjective : Function.Surjective ultrafilterHom := by
  classical
  rintro ⟨b⟩
  cases b
  · refine ⟨⊥, OfFrame.ext ?_⟩
    have hemp : {n : ℕ | BaerPt.nat n ∈ (⊥ : OfFrame (Opens BaerPt)).of} = ∅ := rfl
    change (if {n : ℕ | BaerPt.nat n ∈ (⊥ : OfFrame (Opens BaerPt)).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥).of = false
    rw [hemp]
    simp [Ultrafilter.empty_notMem]
  · refine ⟨⊤, OfFrame.ext ?_⟩
    have huniv : {n : ℕ | BaerPt.nat n ∈ (⊤ : OfFrame (Opens BaerPt)).of} = Set.univ := rfl
    have hmem : (Set.univ : Set ℕ) ∈ Filter.hyperfilter ℕ := Ultrafilter.mem_coe.mp Filter.univ_mem
    change (if {n : ℕ | BaerPt.nat n ∈ (⊤ : OfFrame (Opens BaerPt)).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥).of = true
    rw [huniv]
    simp [hmem]

/-- Counterexample for the arbitrary-join gap in Theorem (lines 591--596): `ultrafilterHom` is
a surjective multiplicative lattice homomorphism (line 122) that does not preserve `sSup`, and
therefore cannot factor through any closure operator `j` via a complete-lattice isomorphism. -/
theorem not_sSup_preserving_ultrafilterHom :
    ¬ ∀ S : Set (OfFrame (Opens BaerPt)),
      ultrafilterHom (sSup S) = sSup (ultrafilterHom '' S) := by
  classical
  intro hpres
  let S : Set (OfFrame (Opens BaerPt)) :=
    Set.range fun n : ℕ ↦ OfFrame.toOfFrame (singletonNatOpen n)
  have h1 : ultrafilterHom (sSup S) = ⊤ := by
    have hset : {n : ℕ | BaerPt.nat n ∈ (sSup S).of} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, OfFrame.of_sSup]
      rw [Opens.mem_sSup]
      exact ⟨singletonNatOpen n, ⟨OfFrame.toOfFrame (singletonNatOpen n), ⟨n, rfl⟩, rfl⟩, rfl⟩
    have hmem : (Set.univ : Set ℕ) ∈ Filter.hyperfilter ℕ := Ultrafilter.mem_coe.mp Filter.univ_mem
    change (if {n : ℕ | BaerPt.nat n ∈ (sSup S).of} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥) = ⊤
    rw [hset]
    simp [hmem]
  have h2 : sSup (ultrafilterHom '' S) = ⊥ := by
    apply le_bot_iff.mp
    refine sSup_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hsing : {m : ℕ | BaerPt.nat m ∈ singletonNatOpen n} = {n} := by
      ext m
      exact ⟨fun h ↦ BaerPt.nat.inj h, fun h ↦ congrArg BaerPt.nat h⟩
    have hnot : ({n} : Set ℕ) ∉ Filter.hyperfilter ℕ :=
      (Set.finite_singleton n).notMem_hyperfilter
    change (if {m : ℕ | BaerPt.nat m ∈ singletonNatOpen n} ∈ Filter.hyperfilter ℕ
      then (⊤ : OfFrame Bool) else ⊥) ≤ ⊥
    rw [hsing]
    simp [hnot]
  have heq := hpres S
  rw [h1, h2] at heq
  exact absurd (congrArg OfFrame.of heq) (by decide)

end CoherentFrameWitness

/-! ### Four-Element Reduced Chain Counterexample (`FourChain`) -/

section FourChainWitness

/-- Four-element chain `0 < 1 < 2 < 3` equipped with multiplication `2 * 2 = 2 * 1 = 1 * 1 = 1`,
`3 * x = x`, and `0 * x = 0`, forming a reduced finite multiplicative lattice that is not a
frame. -/
structure FourChain where
  /-- Element in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace FourChain

@[ext]
lemma ext {x y : FourChain} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Underlying bijection `FourChain ≃ Fin 4`. -/
def equiv : FourChain ≃ Fin 4 where
  toFun := FourChain.val
  invFun := FourChain.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite : Finite FourChain := Finite.of_equiv (Fin 4) equiv.symm

noncomputable instance : CompleteLattice FourChain := equiv.completeLattice

@[simp, grind =]
lemma val_le_val {x y : FourChain} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =]
lemma val_bot : (⊥ : FourChain).val = 0 := rfl

@[simp, grind =]
lemma val_top : (⊤ : FourChain).val = 3 := rfl

@[simp, grind =]
lemma val_sup (x y : FourChain) : (x ⊔ y).val = max x.val y.val := rfl

@[simp, grind =]
lemma val_inf (x y : FourChain) : (x ⊓ y).val = min x.val y.val := rfl

/-- Raw multiplication on `Fin 4` underlying `FourChain`. -/
def mulVal (a b : Fin 4) : Fin 4 :=
  if a = 0 ∨ b = 0 then 0
  else if a = 3 then b
  else if b = 3 then a
  else 1

lemma mulVal_assoc : ∀ a b c : Fin 4,
    mulVal (mulVal a b) c = mulVal a (mulVal b c) := by decide

lemma mulVal_one_mul : ∀ a : Fin 4, mulVal 3 a = a := by decide

lemma mulVal_mul_one : ∀ a : Fin 4, mulVal a 3 = a := by decide

lemma mulVal_comm : ∀ a b : Fin 4, mulVal a b = mulVal b a := by decide

lemma mulVal_max : ∀ a b c : Fin 4,
    mulVal a (max b c) = max (mulVal a b) (mulVal a c) := by decide

lemma mulVal_zero : ∀ a : Fin 4, mulVal a 0 = 0 := by decide

lemma mulVal_pos_of_pos : ∀ a b : Fin 4, 0 < a → 0 < b → 0 < mulVal a b := by decide

instance instCommMonoid : CommMonoid FourChain where
  mul x y := ⟨mulVal x.val y.val⟩
  one := ⟨3⟩
  mul_assoc x y z := ext (mulVal_assoc x.val y.val z.val)
  one_mul x := ext (mulVal_one_mul x.val)
  mul_one x := ext (mulVal_mul_one x.val)
  mul_comm x y := ext (mulVal_comm x.val y.val)

@[simp, grind =]
lemma val_mul (x y : FourChain) : (x * y).val = mulVal x.val y.val := rfl

instance instIsIntegral : IsIntegral FourChain := ⟨rfl⟩

instance instIsReduced : IsReduced FourChain where
  eq_bot_of_pow_eq_bot {a n} hn hpow := by
    by_contra hne
    have hpos : 0 < a.val := by
      rcases a with ⟨a⟩
      fin_cases a
      · exact absurd rfl hne
      · decide
      · decide
      · decide
    have hpow_pos : ∀ k : ℕ, 0 < k → 0 < (a ^ k).val := by
      intro k hk
      induction k with
      | zero => exact absurd hk (Nat.lt_irrefl 0)
      | succ m ih =>
        cases m with
        | zero => simpa using hpos
        | succ r =>
          rw [pow_succ, val_mul]
          exact mulVal_pos_of_pos _ _ (ih (Nat.succ_pos r)) hpos
    have := hpow_pos n hn
    rw [hpow, val_bot] at this
    exact (Nat.lt_irrefl 0 this).elim

lemma sSup_eq_finset_sup (S : Set FourChain) :
    sSup S = S.toFinite.toFinset.sup id := by
  apply le_antisymm
  · exact sSup_le fun x hx ↦ Finset.le_sup (f := id) (S.toFinite.mem_toFinset.mpr hx)
  · exact Finset.sup_le fun x hx ↦ le_sSup (S.toFinite.mem_toFinset.mp hx)

private lemma mul_sSup_distrib_fourChain (x : FourChain) (S : Set FourChain) :
    x * sSup S = ⨆ y ∈ S, x * y := by
  classical
  rw [sSup_eq_finset_sup S]
  have hfin : ∀ F : Finset FourChain, x * F.sup id = F.sup fun y ↦ x * y := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact ext (mulVal_zero x.val)
    | @insert a F _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, id_eq]
      have hstep : x * (a ⊔ F.sup id) = x * a ⊔ x * F.sup id :=
        ext (mulVal_max x.val a.val (F.sup id).val)
      rw [hstep, ih]
  rw [hfin]
  apply le_antisymm
  · refine Finset.sup_le fun y hy ↦ ?_
    exact le_iSup₂_of_le y (S.toFinite.mem_toFinset.mp hy) le_rfl
  · refine iSup₂_le fun y hy ↦ ?_
    exact Finset.le_sup (f := fun z ↦ x * z) (S.toFinite.mem_toFinset.mpr hy)

noncomputable instance instIsQuantale : IsQuantale FourChain where
  mul_sSup_distrib := mul_sSup_distrib_fourChain
  sSup_mul_distrib S y := by
    rw [mul_comm]
    have h : (⨆ x ∈ S, y * x) = ⨆ x ∈ S, x * y :=
      iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x
    rw [← h]
    exact mul_sSup_distrib_fourChain y S

instance instIsCompactlyGeneratedMul : IsCompactlyGeneratedMul FourChain := by
  have : WellFoundedGT FourChain := Finite.to_wellFoundedGT
  exact
    { exists_isLUB := fun a ↦ ⟨{a}, fun _ hx ↦ hx ▸ IsCompactElement.of_wellFoundedGT _,
        isLUB_singleton⟩
      isCompactElement_top := IsCompactElement.of_wellFoundedGT _
      isCompactElement_mul := fun _ _ _ _ ↦ IsCompactElement.of_wellFoundedGT _ }

end FourChain

/-- Surjective complete `MulLatticeHom` from `FourChain` onto `OfFrame (Fin 3)` sending
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`, `3 ↦ 2`. -/
def fourToThreeHom : MulLatticeHom FourChain (OfFrame (Fin 3)) where
  toFun x := if x.val = 0 then ⟨0⟩ else if x.val = 3 then ⟨2⟩ else ⟨1⟩
  map_sup' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    apply OfFrame.ext
    simp only [OfFrame.of_sup, FourChain.val_sup]
    fin_cases a <;> fin_cases b <;> decide
  map_inf' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    apply OfFrame.ext
    simp only [OfFrame.of_inf, FourChain.val_inf]
    fin_cases a <;> fin_cases b <;> decide
  map_mul' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    apply OfFrame.ext
    simp only [OfFrame.of_mul, FourChain.val_mul]
    fin_cases a <;> fin_cases b <;> decide

/-- `fourToThreeHom` is surjective. -/
theorem fourToThreeHom_surjective : Function.Surjective fourToThreeHom := by
  rintro ⟨x⟩
  fin_cases x
  · exact ⟨⟨0⟩, OfFrame.ext rfl⟩
  · exact ⟨⟨1⟩, OfFrame.ext rfl⟩
  · exact ⟨⟨3⟩, OfFrame.ext rfl⟩

/-- `fourToThreeHom` preserves arbitrary suprema `sSup`. -/
theorem fourToThreeHom_sSup (S : Set FourChain) :
    fourToThreeHom (sSup S) = sSup (fourToThreeHom '' S) := by
  classical
  rw [FourChain.sSup_eq_finset_sup S]
  have himg : sSup (fourToThreeHom '' S) = S.toFinite.toFinset.sup fourToThreeHom := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.le_sup (f := fourToThreeHom) (S.toFinite.mem_toFinset.mpr hx)
    · refine Finset.sup_le fun x hx ↦ ?_
      exact le_sSup ⟨x, S.toFinite.mem_toFinset.mp hx, rfl⟩
  rw [himg]
  clear himg
  induction S.toFinite.toFinset using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact OfFrame.ext (by rw [OfFrame.of_bot]; rfl)
  | @insert a F _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, id_eq, fourToThreeHom.map_sup, ih]

/-- Counterexample for the `[NR88]` definition/converse discrepancy (lines 556--559, 591--596):
the canonical induced closure `j x = sSup {y | fourToThreeHom y ≤ fourToThreeHom x}` fails
`IsQuanticNucleus` strictly (`j ⟨1⟩ * j ⟨1⟩ < j (⟨1⟩ * ⟨1⟩)`), and in fact NO strict quantic
nucleus `j` on `FourChain` has fixed-point quotient multiplicatively isomorphic to
`OfFrame (Fin 3)`. -/
theorem canonical_closure_not_strictQuanticNucleus :
    let j : FourChain → FourChain :=
      fun x ↦ sSup {y : FourChain | fourToThreeHom y ≤ fourToThreeHom x}
    ¬ IsQuanticNucleus j := by
  intro j hj
  have hj1 : j ⟨1⟩ = ⟨2⟩ := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro ⟨y⟩ hy
      have hy' : (fourToThreeHom ⟨y⟩).of ≤ (fourToThreeHom ⟨1⟩).of := OfFrame.of_le_of.mpr hy
      fin_cases y
      · decide
      · decide
      · decide
      · exact absurd hy' (by decide)
    · exact le_sSup (OfFrame.of_le_of.mp (by decide : (fourToThreeHom ⟨2⟩).of ≤
        (fourToThreeHom ⟨1⟩).of))
  have hmul := hj.2.2 ⟨1⟩ ⟨1⟩
  have h11 : (⟨1⟩ : FourChain) * ⟨1⟩ = ⟨1⟩ := FourChain.ext (by decide)
  rw [h11, hj1] at hmul
  have h22 : (⟨2⟩ : FourChain) * ⟨2⟩ = ⟨1⟩ := FourChain.ext (by decide)
  rw [h22] at hmul
  exact absurd (congrArg FourChain.val hmul) (by decide)

/-- No `IsQuanticNucleus j` on `FourChain` yields a fixed-point multiplicative quotient
isomorphic to `OfFrame (Fin 3)`. -/
theorem not_exists_strictQuanticNucleus_fourToThree :
    ¬ ∃ (j : FourChain → FourChain) (hj : IsQuanticNucleus j),
      ∃ e : {x : FourChain // j x = x} ≃ OfFrame (Fin 3),
        ∀ a b : {x : FourChain // j x = x},
          e ⟨j (a.1 * b.1), hj.2.1 (a.1 * b.1)⟩ = e a * e b := by
  rintro ⟨j, hj, e, hmul⟩
  have hidem_fix : ∀ a : {x : FourChain // j x = x}, a.1 * a.1 = a.1 := fun a ↦ by
    have haa : e ⟨j (a.1 * a.1), hj.2.1 (a.1 * a.1)⟩ = e a * e a := hmul a a
    have hframe : e a * e a = e a := OfFrame.ext (inf_idem (e a).of)
    rw [hframe] at haa
    have hfix : (⟨j (a.1 * a.1), hj.2.1 (a.1 * a.1)⟩ : {x : FourChain // j x = x}) = a :=
      e.injective haa
    have hj_aa : j (a.1 * a.1) = a.1 := congrArg Subtype.val hfix
    have hmul_aa : j (a.1 * a.1) = j a.1 * j a.1 := hj.2.2 a.1 a.1
    rw [a.2] at hmul_aa
    exact hmul_aa.symm.trans hj_aa
  have hnot_fix2 : j ⟨2⟩ ≠ ⟨2⟩ := fun h2 ↦ by
    have h : (⟨2⟩ : FourChain) * ⟨2⟩ = ⟨2⟩ := hidem_fix ⟨⟨2⟩, h2⟩
    exact absurd (congrArg FourChain.val h) (by decide)
  have h2_le : (⟨2⟩ : FourChain) ≤ j ⟨2⟩ := hj.1 ⟨2⟩
  have hj2_val : j ⟨2⟩ = ⟨3⟩ := by
    apply FourChain.ext
    have hge2 : (2 : Fin 4) ≤ (j ⟨2⟩).val := h2_le
    have hne2 : (j ⟨2⟩).val ≠ 2 := fun h ↦ hnot_fix2 (FourChain.ext h)
    have hge_nat : (2 : ℕ) ≤ (j ⟨2⟩).val.val := Fin.val_le_of_le hge2
    rcases hmem : (j ⟨2⟩).val with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rw [hmem] at hge_nat
    rcases hv' with rfl | rfl | rfl | rfl
    · simp only at hge_nat; omega
    · simp only at hge_nat; omega
    · exact absurd hmem hne2
    · rfl
  have h22 := hj.2.2 ⟨2⟩ ⟨2⟩
  have h22_lhs : (⟨2⟩ : FourChain) * ⟨2⟩ = ⟨1⟩ := FourChain.ext (by decide)
  have h33 : (⟨3⟩ : FourChain) * ⟨3⟩ = ⟨3⟩ := FourChain.ext (by decide)
  rw [h22_lhs, hj2_val, h33] at h22
  have hnot_fix1 : j ⟨1⟩ ≠ ⟨1⟩ := fun h1 ↦ by
    rw [h22] at h1
    exact absurd (congrArg FourChain.val h1) (by decide)
  have hj3 : j ⟨3⟩ = ⟨3⟩ := top_unique (hj.1 ⟨3⟩)
  by_cases hj0 : j ⟨0⟩ = ⟨0⟩
  · refine (@not_equiv_fin3_of_two_values {x : FourChain // j x = x}
      ⟨⟨0⟩, hj0⟩ ⟨⟨3⟩, hj3⟩ fun x ↦ ?_).elim e
    rcases x with ⟨⟨v⟩, hv⟩
    fin_cases v
    · exact Or.inl (Subtype.ext rfl)
    · exact absurd hv hnot_fix1
    · exact absurd hv hnot_fix2
    · exact Or.inr (Subtype.ext rfl)
  · refine (@not_equiv_fin3_of_two_values {x : FourChain // j x = x}
      ⟨⟨3⟩, hj3⟩ ⟨⟨3⟩, hj3⟩ fun x ↦ ?_).elim e
    rcases x with ⟨⟨v⟩, hv⟩
    fin_cases v
    · exact absurd hv hj0
    · exact absurd hv hnot_fix1
    · exact absurd hv hnot_fix2
    · exact Or.inl (Subtype.ext rfl)

end FourChainWitness

end Papers.arxiv_2405_11665
