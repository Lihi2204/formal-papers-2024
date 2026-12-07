module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, Ian Shillito, Ranald
   Clouston, "Semantical Analysis of Intuitionistic Modal Logics between CK and IK",
   arXiv:2408.00262 (v3), https://arxiv.org/abs/2408.00262v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00262.CanonicalCK
public import Papers.arxiv_2408_00262.Correspondence

/-!
# Pruned Canonical Segment Models for $\mathsf{C}_\Diamond$ and $\mathsf{I}_{\Diamond\Box}$

Formalization of the pruned canonical segment constructions from Section VI
(`\label{sec:eight}`, lines 1416–1696) of Jim de Groot, Ian Shillito, and Ranald Clouston,
*"Semantical Analysis of Intuitionistic Modal Logics between CK and IK"*, `arXiv:2408.00262v3`
(`LICS2025-revision.tex`). All constructions and truth/frame
lemmas are parameterized over an arbitrary axiom set `Ax : Set (IntModalFormula P)` so that they
apply both to subsets of $\{\mathsf{N}_\Diamond, \mathsf{C}_\Diamond, \mathsf{I}_{\Diamond\Box}\}$
and to extensions with further axioms such as $\mathsf{N}_{\Diamond\Box}$. Every declaration holds
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Syntactic and Lindenbaum modal lifting helpers**:
  - `dia_disjList_imp_disjList_dia_or_dia_bot`, `dia_disjList_not_mem_of_forall`: distribution of
    $\Diamond$ over finite disjunctions `disjList` in the presence of `axCdFormula p q`.
  - `not_derives_boxPreimage_union_of_dia_not_mem`: non-derivability of `χ` from
    `□⁻¹(Γ) ∪ Δ` whenever `◇(Δ) ⊆ Γ` and `◇χ ∉ Γ`.
  - `not_pairDerives_union_diaImage_boxImage_compl`,
    `exists_primeTheory_superset_aTail_of_boxPreimage_subset`: Pair Lindenbaum lifting along
    `axIdbFormula p q` producing a prime theory `Θ ⊇ Γ` with `Δ' ∈ aTail Θ`.
- **A-segments, B-segments, and the canonical model $\mathfrak{M}_{AB}$**:
  - `aTail`, `bTail`, `abTail_boxreflect`, `aTail_diamwitness`, `bSegment`, `aSegment`,
    `exists_mem_aTail_superset`: A- and B-segment tails, segment verification, and forward
    confluence of `aTail`.
  - `IsABSegment`, `ABSegment`, `abSegmentFrame`, `abSegmentValuation`: pruned canonical frame
    $\mathfrak{X}_{AB}$ and valuation $\mathfrak{M}_{AB}$.
  - `abSegment_truth_lemma`, `validInConseq_abSegmentModel_iff`, `abSegment_strong_completeness`,
    `abSegment_sound_and_strongly_complete`: Truth Lemma and general completeness for
    $\mathfrak{M}_{AB}$.
  - `satisfiesCdSuff_abSegmentFrame`, `satisfiesNdCorr_abSegmentFrame`,
    `ckCd_sound_and_strongly_complete_suff`: frame properties of $\mathfrak{X}_{AB}$ and strong
    completeness of $\mathsf{CK} \oplus \mathsf{C}_\Diamond$ with respect to
    $(\mathrm{C}_\Diamond\text{-suff})$.
- **Purposeful segments (P-segments) and the canonical model $\mathfrak{M}_P$**:
  - `pTail`, `pSegmentOf`, `IsPSegment`, `PSegment`, `exists_pSegment_with_head`: purposeful
    segments $(\Gamma, U_{\Gamma,\pi})$ and universal head realizability.
  - `pSegmentFrame`, `pSegmentValuation`, `pSegment_truth_lemma`,
    `validInConseq_pSegmentModel_iff`, `pSegment_strong_completeness`,
    `pSegment_sound_and_strongly_complete`: canonical P-segment model $\mathfrak{M}_P$, Truth
    Lemma, and general completeness.
  - `satisfiesIdbSuff_pSegmentFrame`, `satisfiesNdSuff_pSegmentFrame`,
    `ckIdb_sound_and_strongly_complete_suff`, `ckIdb_sound_and_strongly_complete_corr`:
    verification of $(\mathrm{I}_{\Diamond\Box}\text{-suff})$ and
    $(\mathrm{N}_\Diamond\text{-suff})$ on $\mathfrak{X}_P$, and strong completeness of
    $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$.

## Source correspondence

- Source file: `LICS2025-revision.tex` (`arXiv:2408.00262v3`).
- Section VI (`\label{sec:eight}`, lines 1416–1696):
  - Definition of A- and B-segments (lines 1419–1435): `aTail`, `bTail`, `topTheory_mem_bTail`,
    `topTheory_mem_aTail_iff`, `IsABSegment`, `ABSegment`.
  - Segment verification lemma and `\label{eq:Cd-truth}` (lines 1437–1479):
    `dia_disjList_imp_disjList_dia_or_dia_bot`, `dia_disjList_not_mem_of_forall`,
    `abTail_boxreflect`, `aTail_diamwitness`, `bSegment`, `aSegment`.
  - Canonical model $\mathfrak{M}_{AB}$ and Truth Lemma (lines 1481–1504): `abSegmentFrame`,
    `abSegmentValuation`, `abSegment_truth_lemma`, `validInConseq_abSegmentModel_iff`.
  - Lemma `\label{lem:CF_suff_Cd}` and `\label{eq:corr-Cd2}` (lines 1509–1547):
    `exists_mem_aTail_superset`, `satisfiesCdSuff_abSegmentFrame`,
    `satisfiesNdCorr_abSegmentFrame`.
  - Soundness and strong completeness of $\mathsf{CK} \oplus \mathsf{C}_\Diamond$
    (lines 1551–1554): `ckCd_strong_completeness_suff`, `ckCd_sound_and_strongly_complete_suff`.
  - Definition `\label{def:p-seg}` and Lemma `\label{lem:seg-Idb}` (lines 1559–1598): `pTail`,
    `pSegmentOf`, `IsPSegment`, `PSegment`, `exists_pSegment_with_head`.
  - Canonical model $\mathfrak{M}_P$ and Truth Lemma (lines 1599–1635): `pSegmentFrame`,
    `pSegmentValuation`, `pSegment_truth_lemma`, `validInConseq_pSegmentModel_iff`.
  - Lemma `CF_Idb`, and `\label{eq:Idb-corr-2}` (lines 1639–1691):
    `not_pairDerives_union_diaImage_boxImage_compl`,
    `exists_primeTheory_superset_aTail_of_boxPreimage_subset`, `satisfiesIdbSuff_pSegmentFrame`,
    `satisfiesNdSuff_pSegmentFrame`.
  - Soundness and strong completeness of $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$
    (lines 1693–1696): `ckIdb_sound_and_strongly_complete_suff`,
    `ckIdb_sound_and_strongly_complete_corr`.
-/

public section

namespace Papers.arxiv_2408_00262

open PaperLib.IntuitionisticModal

universe u v w

/-! ### Syntactic and Lindenbaum Modal Lifting Helpers -/

section ModalLiftingHelpers
variable {P : Type u}

/-- When `axCdFormula p q ∈ Ax` with `p ≠ q`, `◇` distributes over any finite list disjunction up
to `◇⊥`: `Γ ⊢ ◇(⋁ L) → (⋁ (L.map ◇)) ∨ ◇⊥`. -/
theorem dia_disjList_imp_disjList_dia_or_dia_bot {Ax Γ : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (L : List (IntModalFormula P)) :
    CKDerives Ax Γ
      ((IntModalFormula.disjList L).dia.imp
        ((IntModalFormula.disjList (L.map .dia)).or IntModalFormula.bot.dia)) := by
  induction L with
  | nil =>
    exact CKDerives.axD2 IntModalFormula.bot IntModalFormula.bot.dia
  | cons a tl ih =>
    cases tl with
    | nil => exact CKDerives.axD1 a.dia IntModalFormula.bot.dia
    | cons b rest =>
      have hax : CKDerives Ax Γ
          (IntModalFormula.axCdSchema a (IntModalFormula.disjList (b :: rest))) :=
        CKDerives.axExt
          (IntModalFormula.axCdSchema_mem_substClosure hpq hCd a
            (IntModalFormula.disjList (b :: rest)))
      rw [IntModalFormula.axCdSchema_def] at hax
      have hleft : CKDerives Ax Γ
          (a.dia.imp
            ((a.dia.or (IntModalFormula.disjList ((b :: rest).map .dia))).or
              IntModalFormula.bot.dia)) :=
        CKDerives.imp_trans
          (CKDerives.axD1 a.dia (IntModalFormula.disjList ((b :: rest).map .dia)))
          (CKDerives.axD1 (a.dia.or (IntModalFormula.disjList ((b :: rest).map .dia)))
            IntModalFormula.bot.dia)
      have hright : CKDerives Ax Γ
          ((IntModalFormula.disjList (b :: rest)).dia.imp
            ((a.dia.or (IntModalFormula.disjList ((b :: rest).map .dia))).or
              IntModalFormula.bot.dia)) := by
        refine CKDerives.imp_trans ih ?_
        refine CKDerives.insert_iff.mp (CKDerives.or_elim ?_ ?_
          (CKDerives.hyp (Set.mem_insert _ _)))
        · exact CKDerives.imp_trans
            (CKDerives.axD2 a.dia (IntModalFormula.disjList ((b :: rest).map .dia)))
            (CKDerives.axD1 _ IntModalFormula.bot.dia)
        · exact CKDerives.axD2 (a.dia.or (IntModalFormula.disjList ((b :: rest).map .dia)))
            IntModalFormula.bot.dia
      refine CKDerives.imp_trans hax ?_
      exact CKDerives.insert_iff.mp
        (CKDerives.or_elim (hleft.mono (Set.subset_insert _ _))
          (hright.mono (Set.subset_insert _ _)) (CKDerives.hyp (Set.mem_insert _ _)))

/-- In a prime theory `Γ` over `Ax` containing `axCdFormula p q` (`p ≠ q`) and omitting `◇⊥`, if
`◇θ ∉ Γ` for every `θ ∈ L`, then `◇(⋁ L) ∉ Γ`. -/
theorem dia_disjList_not_mem_of_forall {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) {Γ : PrimeTheory Ax}
    (hbot : (IntModalFormula.bot : IntModalFormula P).dia ∉ Γ)
    {L : List (IntModalFormula P)} (hL : ∀ θ ∈ L, θ.dia ∉ Γ) :
    (IntModalFormula.disjList L).dia ∉ Γ := by
  have hbot_not : IntModalFormula.bot ∉ Γ := fun hb ↦
    hbot (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _)
  intro hmem
  have hor : (IntModalFormula.disjList (L.map .dia)).or IntModalFormula.bot.dia ∈ Γ :=
    Γ.mp_mem (Γ.closed (dia_disjList_imp_disjList_dia_or_dia_bot hpq hCd L)) hmem
  rcases Γ.prime hor with hdisj | hdb
  · obtain ⟨ξ, hξL, hξΓ⟩ := (PrimeTheory.disjList_mem_iff hbot_not).mp hdisj
    rcases List.mem_map.mp hξL with ⟨θ, hθL, rfl⟩
    exact hL θ hθL hξΓ
  · exact hbot hdb

/-- If every `δ ∈ Δ` has `◇δ ∈ Γ` and `◇χ ∉ Γ`, then `□⁻¹(Γ) ∪ Δ` does not derive `χ`. -/
theorem not_derives_boxPreimage_union_of_dia_not_mem {Ax : Set (IntModalFormula P)}
    {Γ Δ : PrimeTheory Ax} {χ : IntModalFormula P}
    (hΔ : ∀ δ ∈ Δ, δ.dia ∈ Γ) (hχ : χ.dia ∉ Γ) :
    ¬ CKDerives Ax
      (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ∪
        (Δ : Set (IntModalFormula P))) χ := by
  classical
  intro hder
  obtain ⟨F₀, hF₀, hF₀der⟩ := CKDerives.iff_exists_finset_subset.mp hder
  let LΔ : List (IntModalFormula P) := F₀.toList.filter (· ∈ Δ)
  let δ : IntModalFormula P := IntModalFormula.conjList LΔ
  have hδΔ : δ ∈ Δ :=
    PrimeTheory.conjList_mem_iff.mpr fun α hα ↦ of_decide_eq_true (List.mem_filter.mp hα).2
  have hδdia : δ.dia ∈ Γ := hΔ δ hδΔ
  have hins : CKDerives Ax
      (insert δ (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)))) χ :=
    hF₀der.of_forall_derives fun α hα ↦ by
      by_cases hαΔ : α ∈ Δ
      · have hmem : α ∈ LΔ :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr hα, decide_eq_true hαΔ⟩
        exact CKDerives.mp (CKDerives.conjList_imp_mem hmem)
          (CKDerives.hyp (Set.mem_insert _ _))
      · have hαBox : α ∈ IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) :=
          (hF₀ hα).resolve_right hαΔ
        exact CKDerives.hyp (Set.mem_insert_of_mem _ hαBox)
  exact not_derives_insert_boxPreimage_of_dia_not_mem hχ hδdia hins

private lemma exists_not_mem_and_disjList_imp_box {Ax : Set (IntModalFormula P)}
    {Δ' : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Δ')
    {L : List (IntModalFormula P)}
    (hL : ∀ χ ∈ L, χ ∈ IntModalFormula.boxImage ((Δ' : Set (IntModalFormula P))ᶜ)) :
    ∃ ψ : IntModalFormula P, ψ ∉ Δ' ∧
      CKDerives Ax ∅ ((IntModalFormula.disjList L).imp ψ.box) := by
  induction L with
  | nil =>
    exact ⟨IntModalFormula.bot, hbot, CKDerives.axEFQ IntModalFormula.bot.box⟩
  | cons χ tl ih =>
    cases tl with
    | nil =>
      rcases IntModalFormula.mem_boxImage_iff.mp (hL χ List.mem_cons_self) with ⟨ψ₁, hψ₁, rfl⟩
      exact ⟨ψ₁, hψ₁, CKDerives.imp_self ψ₁.box⟩
    | cons η rest =>
      obtain ⟨ψ₂, hψ₂, himp₂⟩ := ih fun θ hθ ↦ hL θ (List.mem_cons_of_mem χ hθ)
      rcases IntModalFormula.mem_boxImage_iff.mp (hL χ List.mem_cons_self) with ⟨ψ₁, hψ₁, rfl⟩
      refine ⟨ψ₁.or ψ₂, fun hor ↦ (Δ'.prime hor).elim hψ₁ hψ₂, ?_⟩
      have h₁ : CKDerives Ax ∅ (ψ₁.box.imp (ψ₁.or ψ₂).box) :=
        CKDerives.box_imp (CKDerives.axD1 ψ₁ ψ₂)
      have h₂ : CKDerives Ax ∅ ((IntModalFormula.disjList (η :: rest)).imp (ψ₁.or ψ₂).box) :=
        CKDerives.imp_trans himp₂ (CKDerives.box_imp (CKDerives.axD2 ψ₁ ψ₂))
      exact CKDerives.insert_iff.mp
        (CKDerives.or_elim (h₁.mono (Set.empty_subset _)) (h₂.mono (Set.empty_subset _))
          (CKDerives.hyp (Set.mem_insert _ _)))

/-- When `axIdbFormula p q ∈ Ax` (`p ≠ q`), `⊥ ∉ Δ'`, and `□⁻¹(Γ) ⊆ Δ'`, the set `Γ ∪ ◇(Δ')`
does not pair-derive `□((Δ')ᶜ)`. -/
theorem not_pairDerives_union_diaImage_boxImage_compl {Ax : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax)
    {Γ Δ' : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Δ')
    (hbox : IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ') :
    ¬ CKPairDerives Ax
      ((Γ : Set (IntModalFormula P)) ∪ IntModalFormula.diaImage (Δ' : Set (IntModalFormula P)))
      (IntModalFormula.boxImage ((Δ' : Set (IntModalFormula P))ᶜ)) := by
  classical
  rintro ⟨L, hL, hder⟩
  obtain ⟨ψ, hψ_not, himp_box⟩ := exists_not_mem_and_disjList_imp_box hbot hL
  have hder_box : CKDerives Ax
      ((Γ : Set (IntModalFormula P)) ∪ IntModalFormula.diaImage (Δ' : Set (IntModalFormula P)))
      ψ.box :=
    CKDerives.mp (himp_box.mono (Set.empty_subset _)) hder
  obtain ⟨F₀, hF₀, hF₀der⟩ := CKDerives.iff_exists_finset_subset.mp hder_box
  let pick : {α : IntModalFormula P // α ∈ F₀} → IntModalFormula P := fun α ↦
    if hα : α.1 ∈ (Γ : Set (IntModalFormula P)) then IntModalFormula.top
    else Classical.choose (IntModalFormula.mem_diaImage_iff.mp ((hF₀ α.2).resolve_left hα))
  let Lθ : List (IntModalFormula P) := F₀.attach.toList.map pick
  let δ : IntModalFormula P := IntModalFormula.conjList Lθ
  have hδΔ' : δ ∈ Δ' := by
    refine PrimeTheory.conjList_mem_iff.mpr ?_
    intro θ hθ
    rcases List.mem_map.mp hθ with ⟨α, _, rfl⟩
    dsimp only [pick]
    split_ifs with hα
    · exact Δ'.top_mem
    · exact (Classical.choose_spec
        (IntModalFormula.mem_diaImage_iff.mp ((hF₀ α.2).resolve_left hα))).1
  have hins : CKDerives Ax (insert δ.dia (Γ : Set (IntModalFormula P))) ψ.box :=
    hF₀der.of_forall_derives fun α hαF₀ ↦ by
      by_cases hαΓ : α ∈ (Γ : Set (IntModalFormula P))
      · exact CKDerives.hyp (Set.mem_insert_of_mem _ hαΓ)
      · have hspec := Classical.choose_spec
          (IntModalFormula.mem_diaImage_iff.mp ((hF₀ hαF₀).resolve_left hαΓ))
        have hpick_eq : pick ⟨α, hαF₀⟩ = Classical.choose
            (IntModalFormula.mem_diaImage_iff.mp ((hF₀ hαF₀).resolve_left hαΓ)) := by
          dsimp only [pick]; split_ifs; rfl
        have hmemL : pick ⟨α, hαF₀⟩ ∈ Lθ :=
          List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach F₀ ⟨α, hαF₀⟩))
        have hdia_imp : CKDerives Ax (insert δ.dia (Γ : Set (IntModalFormula P)))
            (δ.dia.imp (pick ⟨α, hαF₀⟩).dia) :=
          CKDerives.dia_imp (CKDerives.conjList_imp_mem hmemL)
        have hdia_pick : CKDerives Ax (insert δ.dia (Γ : Set (IntModalFormula P)))
            (pick ⟨α, hαF₀⟩).dia :=
          CKDerives.mp hdia_imp (CKDerives.hyp (Set.mem_insert _ _))
        rw [hpick_eq, hspec.2] at hdia_pick
        exact hdia_pick
  have himp_dia_box : CKDerives Ax (Γ : Set (IntModalFormula P)) (δ.dia.imp ψ.box) :=
    CKDerives.insert_iff.mp hins
  have haxIdb : CKDerives Ax (Γ : Set (IntModalFormula P)) (IntModalFormula.axIdbSchema δ ψ) :=
    CKDerives.axExt (IntModalFormula.axIdbSchema_mem_substClosure hpq hIdb δ ψ)
  rw [IntModalFormula.axIdbSchema_def] at haxIdb
  have hbox_imp : (δ.imp ψ).box ∈ Γ := Γ.closed (CKDerives.mp haxIdb himp_dia_box)
  exact hψ_not (Δ'.mp_mem (hbox hbox_imp) hδΔ')

end ModalLiftingHelpers

/-! ### A-Segments, B-Segments, and the Canonical Model $\mathfrak{M}_{AB}$ -/

section ABSegments
variable {P : Type u}

/-- Tail $A$ of the A-segment associated with a prime theory `Γ`: prime theories `Δ` containing
`□⁻¹(Γ)` and mapped into `Γ` by `◇`. -/
def aTail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) : Set (PrimeTheory Ax) :=
  {Δ : PrimeTheory Ax | (∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ) ∧
    (∀ φ : IntModalFormula P, φ ∈ Δ → φ.dia ∈ Γ)}

/-- Definitional expansion of `aTail`. -/
theorem aTail_def {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    aTail Γ = {Δ : PrimeTheory Ax | (∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ) ∧
      (∀ φ : IntModalFormula P, φ ∈ Δ → φ.dia ∈ Γ)} := by rfl

/-- Membership characterization for `aTail Γ`. -/
@[simp, grind =] theorem mem_aTail_iff {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax} :
    Δ ∈ aTail Γ ↔
      (∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ) ∧
        (∀ φ : IntModalFormula P, φ ∈ Δ → φ.dia ∈ Γ) := by rfl

/-- Tail $B$ of the B-segment associated with a prime theory `Γ`: all prime theories `Δ`
containing `□⁻¹(Γ)`. -/
def bTail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) : Set (PrimeTheory Ax) :=
  {Δ : PrimeTheory Ax | IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ}

/-- Definitional expansion of `bTail`. -/
theorem bTail_def {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    bTail Γ =
      {Δ : PrimeTheory Ax | IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ} := by
  rfl

/-- Membership characterization for `bTail Γ`. -/
@[simp, grind =] theorem mem_bTail_iff {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax} :
    Δ ∈ bTail Γ ↔ ∀ φ : IntModalFormula P, φ.box ∈ Γ → φ ∈ Δ := by rfl

/-- Set-inclusion characterization of `bTail Γ` via `IntModalFormula.boxPreimage`. -/
theorem mem_bTail_iff_boxPreimage_subset {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax} :
    Δ ∈ bTail Γ ↔ IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ := by rfl

/-- Every `aTail Γ` is contained in `bTail Γ`. -/
theorem aTail_subset_bTail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    aTail Γ ⊆ bTail Γ := fun _ hΔ φ hφ ↦ hΔ.1 φ hφ

/-- The inconsistent prime theory `PrimeTheory.topTheory Ax` always belongs to `bTail Γ`. -/
theorem topTheory_mem_bTail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    PrimeTheory.topTheory Ax ∈ bTail Γ :=
  fun _ _ ↦ PrimeTheory.mem_topTheory _

/-- `PrimeTheory.topTheory Ax` belongs to `aTail Γ` if and only if `◇⊥ ∈ Γ`. -/
theorem topTheory_mem_aTail_iff {Ax : Set (IntModalFormula P)} {Γ : PrimeTheory Ax} :
    PrimeTheory.topTheory Ax ∈ aTail Γ ↔ (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ := by
  rw [mem_aTail_iff]
  refine ⟨fun h ↦ h.2 IntModalFormula.bot (bot_mem_topTheory Ax), fun hbot ↦ ?_⟩
  refine ⟨fun _ _ ↦ PrimeTheory.mem_topTheory _, fun φ _ ↦ ?_⟩
  exact Γ.mp_mem (Γ.closed (CKDerives.dia_imp (CKDerives.axEFQ φ))) hbot

/-- On `PrimeTheory.topTheory Ax`, `aTail` collapses to `{PrimeTheory.topTheory Ax}`. -/
@[simp] theorem aTail_topTheory (Ax : Set (IntModalFormula P)) :
    aTail (PrimeTheory.topTheory Ax) = {PrimeTheory.topTheory Ax} := by
  ext Δ
  rw [Set.mem_singleton_iff, PrimeTheory.eq_topTheory_iff_bot_mem, mem_aTail_iff]
  refine ⟨fun h ↦ h.1 IntModalFormula.bot (PrimeTheory.mem_topTheory _), fun hb ↦ ?_⟩
  rw [PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb]
  exact ⟨fun _ _ ↦ PrimeTheory.mem_topTheory _, fun _ _ ↦ PrimeTheory.mem_topTheory _⟩

/-- On `PrimeTheory.topTheory Ax`, `bTail` collapses to `{PrimeTheory.topTheory Ax}`. -/
@[simp] theorem bTail_topTheory (Ax : Set (IntModalFormula P)) :
    bTail (PrimeTheory.topTheory Ax) = {PrimeTheory.topTheory Ax} := by
  ext Δ
  rw [Set.mem_singleton_iff, PrimeTheory.eq_topTheory_iff_bot_mem, mem_bTail_iff]
  refine ⟨fun h ↦ h IntModalFormula.bot (PrimeTheory.mem_topTheory _), fun hb _ _ ↦ ?_⟩
  rw [PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb]
  exact PrimeTheory.mem_topTheory _

/-- Pair Lindenbaum lifting along `axIdbFormula p q` (`p ≠ q`): if `⊥ ∉ Δ'` and
`□⁻¹(Γ) ⊆ Δ'`, there exists a prime theory `Θ ⊇ Γ` such that `Δ' ∈ aTail Θ`. -/
theorem exists_primeTheory_superset_aTail_of_boxPreimage_subset
    {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax)
    {Γ Δ' : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Δ')
    (hbox : IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ') :
    ∃ Θ : PrimeTheory Ax, (Γ : Set (IntModalFormula P)) ⊆ Θ ∧ Δ' ∈ aTail Θ := by
  obtain ⟨Θ, hsub, hnot⟩ :=
    lindenbaum_pair (not_pairDerives_union_diaImage_boxImage_compl hpq hIdb hbot hbox)
  have hdisj := ((primeTheory_not_pairDerives_iff Θ _).mp hnot).2
  refine ⟨Θ, fun γ hγ ↦ hsub (Or.inl hγ), mem_aTail_iff.mpr ⟨fun φ hφ ↦ ?_, fun δ hδ ↦ ?_⟩⟩
  · by_contra hφΔ'
    exact hdisj φ.box (IntModalFormula.box_mem_boxImage_iff.mpr hφΔ') hφ
  · exact hsub (Or.inr (IntModalFormula.dia_mem_diaImage_iff.mpr hδ))

/-- Box reflection holds across `aTail Γ ∪ bTail Γ`: if `□φ ∈ Γ`, then `φ ∈ Δ` for every
`Δ ∈ aTail Γ ∪ bTail Γ`. -/
theorem abTail_boxreflect {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax}
    (hΔ : Δ ∈ aTail Γ ∪ bTail Γ) {φ : IntModalFormula P} (hφ : φ.box ∈ Γ) :
    φ ∈ Δ := by
  rcases hΔ with ha | hb
  · exact ha.1 φ hφ
  · exact hb hφ

/-- Diamond witnessing for `aTail Γ` when `axCdFormula p q ∈ Ax` (`p ≠ q`): if `◇φ ∈ Γ`, then
`φ ∈ Δ` for some `Δ ∈ aTail Γ`. -/
theorem aTail_diamwitness {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax)
    {φ : IntModalFormula P} (hφ : φ.dia ∈ Γ) :
    ∃ Δ ∈ aTail Γ, φ ∈ Δ := by
  by_cases hbot : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ
  · exact ⟨PrimeTheory.topTheory Ax, topTheory_mem_aTail_iff.mpr hbot,
      PrimeTheory.mem_topTheory φ⟩
  · have hnot : ¬ CKPairDerives Ax
        (insert φ (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P))))
        {θ : IntModalFormula P | θ.dia ∉ Γ} := by
      rintro ⟨L, hL, hder⟩
      have hdisj : (IntModalFormula.disjList L).dia ∉ Γ :=
        dia_disjList_not_mem_of_forall hpq hCd hbot hL
      exact not_derives_insert_boxPreimage_of_dia_not_mem hdisj hφ hder
    obtain ⟨Δ, hsub, hnot'⟩ := lindenbaum_pair hnot
    have hdisj := ((primeTheory_not_pairDerives_iff Δ _).mp hnot').2
    refine ⟨Δ, mem_aTail_iff.mpr ⟨fun ψ hψ ↦ hsub (Set.mem_insert_of_mem φ hψ), fun ψ hψ ↦ ?_⟩,
      hsub (Set.mem_insert φ _)⟩
    by_contra hψdia
    exact hdisj ψ hψdia hψ

/-- Forward confluence of `aTail` under `axCdFormula p q ∈ Ax` (`p ≠ q`): if `Γ ⊆ Γ'` and
`Δ ∈ aTail Γ`, there exists `Δ' ∈ aTail Γ'` with `Δ ⊆ Δ'`. -/
theorem exists_mem_aTail_superset {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) {Γ Γ' Δ : PrimeTheory Ax}
    (hle : (Γ : Set (IntModalFormula P)) ⊆ Γ') (hΔ : Δ ∈ aTail Γ) :
    ∃ Δ' ∈ aTail Γ', (Δ : Set (IntModalFormula P)) ⊆ Δ' := by
  by_cases hbot : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ'
  · exact ⟨PrimeTheory.topTheory Ax, topTheory_mem_aTail_iff.mpr hbot,
      fun _ _ ↦ PrimeTheory.mem_topTheory _⟩
  · have hΔdia : ∀ δ ∈ Δ, δ.dia ∈ Γ' := fun δ hδ ↦ hle (hΔ.2 δ hδ)
    have hnot : ¬ CKPairDerives Ax
        (IntModalFormula.boxPreimage (Γ' : Set (IntModalFormula P)) ∪
          (Δ : Set (IntModalFormula P)))
        {ψ : IntModalFormula P | ψ.dia ∉ Γ'} := by
      rintro ⟨L, hL, hder⟩
      have hdisj : (IntModalFormula.disjList L).dia ∉ Γ' :=
        dia_disjList_not_mem_of_forall hpq hCd hbot hL
      exact not_derives_boxPreimage_union_of_dia_not_mem hΔdia hdisj hder
    obtain ⟨Δ', hsub, hnot'⟩ := lindenbaum_pair hnot
    have hdisj := ((primeTheory_not_pairDerives_iff Δ' _).mp hnot').2
    refine ⟨Δ', mem_aTail_iff.mpr ⟨fun ψ hψ ↦ hsub (Or.inl hψ), fun ψ hψ ↦ ?_⟩,
      fun δ hδ ↦ hsub (Or.inr hδ)⟩
    by_contra hψdia
    exact hdisj ψ hψdia hψ

/-- The B-segment $(\Gamma, B)$ associated with any prime theory `Γ`. -/
def bSegment {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) : Segment Ax where
  head := Γ
  tail := bTail Γ
  box_mem := fun {_} hφ {_} hΔ ↦ hΔ hφ
  dia_mem := fun {_} _ ↦
    ⟨PrimeTheory.topTheory Ax, topTheory_mem_bTail Γ, PrimeTheory.mem_topTheory _⟩

/-- Head of `bSegment Γ`. -/
@[simp, grind =] theorem bSegment_head {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    (bSegment Γ).head = Γ := by rfl

/-- Tail of `bSegment Γ`. -/
@[simp, grind =] theorem bSegment_tail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    (bSegment Γ).tail = bTail Γ := by rfl

/-- The A-segment $(\Gamma, A)$ associated with a prime theory `Γ` when `axCdFormula p q ∈ Ax`
(`p ≠ q`). -/
def aSegment {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax) : Segment Ax where
  head := Γ
  tail := aTail Γ
  box_mem := fun {φ} hφ {_} hΔ ↦ hΔ.1 φ hφ
  dia_mem := fun {_} hφ ↦ aTail_diamwitness hpq hCd Γ hφ

/-- Head of `aSegment hpq hCd Γ`. -/
@[simp, grind =] theorem aSegment_head {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax) :
    (aSegment hpq hCd Γ).head = Γ := by rfl

/-- Tail of `aSegment hpq hCd Γ`. -/
@[simp, grind =] theorem aSegment_tail {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax) :
    (aSegment hpq hCd Γ).tail = aTail Γ := by rfl

/-- Predicate selecting A-segments and B-segments inside `Segment Ax`. -/
def IsABSegment {Ax : Set (IntModalFormula P)} (S : Segment Ax) : Prop :=
  S.tail = aTail S.head ∨ S.tail = bTail S.head

/-- Definitional expansion of `IsABSegment`. -/
theorem isABSegment_def {Ax : Set (IntModalFormula P)} (S : Segment Ax) :
    IsABSegment S = (S.tail = aTail S.head ∨ S.tail = bTail S.head) := by rfl

/-- Characterization of `IsABSegment`. -/
@[simp, grind =] theorem isABSegment_iff {Ax : Set (IntModalFormula P)} {S : Segment Ax} :
    IsABSegment S ↔ S.tail = aTail S.head ∨ S.tail = bTail S.head := by rfl

/-- Carrier of A- and B-segments for $\mathsf{CK} \oplus \mathsf{Ax}$. -/
@[expose] def ABSegment (Ax : Set (IntModalFormula P)) : Type u :=
  {S : Segment Ax // IsABSegment S}

/-- Definitional expansion of `ABSegment`. -/
theorem abSegment_def (Ax : Set (IntModalFormula P)) :
    ABSegment Ax = {S : Segment Ax // IsABSegment S} := by rfl

namespace ABSegment
variable {Ax : Set (IntModalFormula P)}

/-- Extensionality for `ABSegment Ax` via underlying `Segment Ax` equality. -/
theorem ext {S₁ S₂ : ABSegment Ax} (h : S₁.1 = S₂.1) : S₁ = S₂ := Subtype.ext h

/-- Exploding world $(\mathbf{L}, \{\mathbf{L}\})$ in `ABSegment Ax`. -/
def expl (Ax : Set (IntModalFormula P)) : ABSegment Ax :=
  ⟨Segment.expl Ax, Or.inl (by simp)⟩

/-- Underlying segment of `ABSegment.expl Ax`. -/
@[simp, grind =] theorem expl_val (Ax : Set (IntModalFormula P)) :
    (expl Ax).1 = Segment.expl Ax := by rfl

/-- Default inhabitant of `ABSegment Ax`. -/
instance instInhabited (Ax : Set (IntModalFormula P)) : Inhabited (ABSegment Ax) := ⟨expl Ax⟩

/-- Canonical B-segment element of `ABSegment Ax` with head `Γ`. -/
def ofBSegment (Γ : PrimeTheory Ax) : ABSegment Ax := ⟨bSegment Γ, Or.inr rfl⟩

/-- Head of `ABSegment.ofBSegment Γ`. -/
@[simp, grind =] theorem ofBSegment_head (Γ : PrimeTheory Ax) :
    (ofBSegment Γ).1.head = Γ := by rfl

/-- Tail of `ABSegment.ofBSegment Γ`. -/
@[simp, grind =] theorem ofBSegment_tail (Γ : PrimeTheory Ax) :
    (ofBSegment Γ).1.tail = bTail Γ := by rfl

/-- Canonical A-segment element of `ABSegment Ax` with head `Γ` when `axCdFormula p q ∈ Ax`
(`p ≠ q`). -/
def ofASegment {p q : P} (hpq : p ≠ q) (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (Γ : PrimeTheory Ax) : ABSegment Ax :=
  ⟨aSegment hpq hCd Γ, Or.inl rfl⟩

/-- Head of `ABSegment.ofASegment hpq hCd Γ`. -/
@[simp, grind =] theorem ofASegment_head {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax) :
    (ofASegment hpq hCd Γ).1.head = Γ := by rfl

/-- Tail of `ABSegment.ofASegment hpq hCd Γ`. -/
@[simp, grind =] theorem ofASegment_tail {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (Γ : PrimeTheory Ax) :
    (ofASegment hpq hCd Γ).1.tail = aTail Γ := by rfl

/-- Underlying segment injectivity for `ABSegment Ax`. -/
theorem val_inj {S₁ S₂ : ABSegment Ax} : S₁.1 = S₂.1 ↔ S₁ = S₂ :=
  ⟨ext, congrArg Subtype.val⟩

/-- An `ABSegment` equals `ABSegment.expl Ax` if and only if `⊥` belongs to its head. -/
theorem eq_expl_iff_bot_mem {S : ABSegment Ax} :
    S = expl Ax ↔ IntModalFormula.bot ∈ S.1.head := by
  rw [← val_inj, expl_val, Segment.eq_expl_iff_bot_mem]

end ABSegment

/-- Pruned canonical $\mathsf{CK}$-frame $\mathfrak{X}_{AB}$ on `ABSegment Ax`. -/
def abSegmentFrame (Ax : Set (IntModalFormula P)) : CKFrame (ABSegment Ax) where
  le S₁ S₂ := (S₁.1.head : Set (IntModalFormula P)) ⊆ S₂.1.head
  le_refl _ := Set.Subset.rfl
  le_trans h₁ h₂ := h₁.trans h₂
  expl := ABSegment.expl Ax
  eq_of_expl_le := fun {_} hle ↦
    ABSegment.eq_expl_iff_bot_mem.mpr (hle (by simp [ABSegment.expl_val, Segment.expl_head]))
  rel S₁ S₂ := S₂.1.head ∈ S₁.1.tail
  rel_expl_iff := fun {S} ↦ by
    rw [ABSegment.expl_val, Segment.expl_tail, Set.mem_singleton_iff,
      ← Segment.eq_expl_iff_head_eq_topTheory, ← ABSegment.expl_val, ABSegment.val_inj]

/-- Intuitionistic order on `abSegmentFrame Ax` is head inclusion. -/
@[simp, grind =] theorem abSegmentFrame_le (Ax : Set (IntModalFormula P))
    (S₁ S₂ : ABSegment Ax) :
    (abSegmentFrame Ax).le S₁ S₂ ↔ (S₁.1.head : Set (IntModalFormula P)) ⊆ S₂.1.head := by rfl

/-- Exploding world of `abSegmentFrame Ax`. -/
@[simp, grind =] theorem abSegmentFrame_expl (Ax : Set (IntModalFormula P)) :
    (abSegmentFrame Ax).expl = ABSegment.expl Ax := by rfl

/-- Modal accessibility on `abSegmentFrame Ax`. -/
@[simp, grind =] theorem abSegmentFrame_rel (Ax : Set (IntModalFormula P))
    (S₁ S₂ : ABSegment Ax) :
    (abSegmentFrame Ax).rel S₁ S₂ ↔ S₂.1.head ∈ S₁.1.tail := by rfl

/-- Canonical valuation $V(p) = \{(\Gamma, U) \in \mathrm{ABSegment} \mid p \in \Gamma\}$ on
`abSegmentFrame Ax`, forming the model $\mathfrak{M}_{AB}$. -/
def abSegmentValuation (Ax : Set (IntModalFormula P)) :
    CKValuation P (abSegmentFrame Ax) where
  val p := {S : ABSegment Ax | IntModalFormula.var p ∈ S.1.head}
  val_upper _ := fun {_ _} hle hp ↦ hle hp
  expl_mem _ := by simp [abSegmentFrame_expl, ABSegment.expl_val, Segment.expl_head]

/-- Underlying set assigned to `p` by `abSegmentValuation Ax`. -/
theorem abSegmentValuation_apply (Ax : Set (IntModalFormula P)) (p : P) :
    abSegmentValuation Ax p = {S : ABSegment Ax | IntModalFormula.var p ∈ S.1.head} := by rfl

/-- Membership characterization for `abSegmentValuation Ax`. -/
@[simp, grind =] theorem mem_abSegmentValuation_iff (Ax : Set (IntModalFormula P)) (p : P)
    (S : ABSegment Ax) :
    S ∈ abSegmentValuation Ax p ↔ IntModalFormula.var p ∈ S.1.head := by rfl

/-- **AB-Segment Truth Lemma**: when `axCdFormula p q ∈ Ax` (`p ≠ q`), an A- or B-segment `S` in
$\mathfrak{M}_{AB}$ forces `φ` if and only if `φ ∈ S.1.head`. -/
theorem abSegment_truth_lemma {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) (S : ABSegment Ax) (φ : IntModalFormula P) :
    IntModalFormula.CKForces (abSegmentFrame Ax) (abSegmentValuation Ax) S φ ↔ φ ∈ S.1.head := by
  induction φ generalizing S with
  | var r => simp
  | bot =>
    rw [IntModalFormula.ckForces_bot, abSegmentFrame_expl, ABSegment.eq_expl_iff_bot_mem]
  | and ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_and, ih₁ S, ih₂ S, PrimeTheory.and_mem_iff]
  | or ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_or, ih₁ S, ih₂ S, PrimeTheory.or_mem_iff]
  | imp ψ χ ih₁ ih₂ =>
    rw [IntModalFormula.ckForces_imp]
    refine ⟨fun h ↦ ?_, fun himp S' hle hψ ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Γ', hsub, hψ, hχ⟩ :=
        (PrimeTheory.not_imp_mem_iff_exists_primeTheory S.1.head ψ χ).mp hnot
      let S' : ABSegment Ax := ABSegment.ofBSegment Γ'
      have hle : (abSegmentFrame Ax).le S S' := hsub
      exact hχ ((ih₂ S').mp (h hle ((ih₁ S').mpr hψ)))
    · rw [abSegmentFrame_le] at hle
      exact (ih₂ S').mpr (S'.1.head.mp_mem (hle himp) ((ih₁ S').mp hψ))
  | box ψ ih =>
    rw [IntModalFormula.ckForces_box]
    refine ⟨fun h ↦ ?_, fun hbox S' T hle hrel ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, hsub, hψ⟩ :=
        lindenbaum_singleton (not_derives_boxPreimage_of_box_not_mem hnot)
      let S' : ABSegment Ax := ABSegment.ofBSegment S.1.head
      let T : ABSegment Ax := ABSegment.ofBSegment Δ
      have hle : (abSegmentFrame Ax).le S S' := Set.Subset.rfl
      have hrel : (abSegmentFrame Ax).rel S' T := hsub
      exact hψ ((ih T).mp (h hle hrel))
    · rw [abSegmentFrame_le] at hle; rw [abSegmentFrame_rel] at hrel
      exact (ih T).mpr (S'.1.box_mem (hle hbox) hrel)
  | dia ψ ih =>
    rw [IntModalFormula.ckForces_dia]
    refine ⟨fun h ↦ ?_, fun hdia S' hle ↦ ?_⟩
    · by_contra hnot
      let S' : ABSegment Ax := ABSegment.ofASegment hpq hCd S.1.head
      have hle : (abSegmentFrame Ax).le S S' := Set.Subset.rfl
      obtain ⟨T, hrel, hT⟩ := h hle
      rw [abSegmentFrame_rel, ABSegment.ofASegment_tail, mem_aTail_iff] at hrel
      exact hnot (hrel.2 ψ ((ih T).mp hT))
    · rw [abSegmentFrame_le] at hle
      obtain ⟨Δ, hΔ, hψΔ⟩ := S'.1.dia_mem (hle hdia)
      let T : ABSegment Ax := ABSegment.ofBSegment Δ
      exact ⟨T, hΔ, (ih T).mpr hψΔ⟩

/-- Consecution characterization in $\mathfrak{M}_{AB}$ when `axCdFormula p q ∈ Ax` (`p ≠ q`). -/
theorem validInConseq_abSegmentModel_iff {Ax Γ : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hCd : IntModalFormula.axCdFormula p q ∈ Ax) {φ : IntModalFormula P} :
    IntModalFormula.ValidInConseq (abSegmentFrame Ax) (abSegmentValuation Ax) Γ φ ↔
      CKDerives Ax Γ φ := by
  rw [IntModalFormula.validInConseq_iff]
  refine ⟨fun hval ↦ ?_, fun hder S hΓ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨Γ', hsub, hφ⟩ := lindenbaum_singleton hnot
    let S : ABSegment Ax := ABSegment.ofBSegment Γ'
    have hSφ := hval S fun ψ hψ ↦ (abSegment_truth_lemma hpq hCd S ψ).mpr (hsub hψ)
    exact hφ ((abSegment_truth_lemma hpq hCd S φ).mp hSφ)
  · refine (abSegment_truth_lemma hpq hCd S φ).mpr (S.1.head.closed (hder.mono fun ψ hψ ↦ ?_))
    exact (abSegment_truth_lemma hpq hCd S ψ).mp (hΓ ψ hψ)

/-- Strong completeness via `abSegmentFrame Ax` for any frame class `FClass` containing it. -/
theorem abSegment_strong_completeness {Ax Γ : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (abSegmentFrame Ax))
    (hEnt : IntModalFormula.CKEntails.{u, u} FClass Γ φ) :
    CKDerives Ax Γ φ :=
  (validInConseq_abSegmentModel_iff hpq hCd).mp
    (hEnt (abSegmentFrame Ax) hCanon (abSegmentValuation Ax))

/-- Soundness and strong completeness via `abSegmentFrame Ax`. -/
theorem abSegment_sound_and_strongly_complete {Ax Γ : Set (IntModalFormula P)} {p q : P}
    (hpq : p ≠ q) (hCd : IntModalFormula.axCdFormula p q ∈ Ax) {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (abSegmentFrame Ax))
    (hValid : ∀ {W : Type u} (F : CKFrame W),
      FClass F → IntModalFormula.ValidOnFrameAxioms F Ax) :
    CKDerives Ax Γ φ ↔ IntModalFormula.CKEntails.{u, u} FClass Γ φ :=
  ⟨ckAx_soundness hValid, abSegment_strong_completeness hpq hCd hCanon⟩

/-- **Canonical Sufficiency Lemma for $\mathsf{C}_\Diamond$**: when `axCdFormula p q ∈ Ax`
(`p ≠ q`), the pruned canonical frame `abSegmentFrame Ax` satisfies `SatisfiesCdSuff`. -/
theorem satisfiesCdSuff_abSegmentFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax) :
    SatisfiesCdSuff (abSegmentFrame Ax) := by
  rw [satisfiesCdSuff_iff]
  intro S
  refine ⟨ABSegment.ofASegment hpq hCd S.1.head, Set.Subset.rfl, fun S' T hle hrel ↦ ?_⟩
  rw [abSegmentFrame_le] at hle
  rw [abSegmentFrame_rel, ABSegment.ofASegment_tail] at hrel
  by_cases hexpl : PrimeTheory.topTheory Ax ∈ S'.1.tail
  · refine ⟨ABSegment.expl Ax, ?_, ?_⟩
    · rw [abSegmentFrame_rel, ABSegment.expl_val, Segment.expl_head]; exact hexpl
    · rw [abSegmentFrame_le, ABSegment.expl_val, Segment.expl_head]
      exact fun _ _ ↦ PrimeTheory.mem_topTheory _
  · have hA : S'.1.tail = aTail S'.1.head :=
      (isABSegment_iff.mp S'.2).resolve_right fun hB ↦
        hexpl (hB ▸ topTheory_mem_bTail S'.1.head)
    obtain ⟨Δ', hΔ'A, hsub⟩ := exists_mem_aTail_superset hpq hCd hle hrel
    refine ⟨ABSegment.ofBSegment Δ', ?_, hsub⟩
    rw [abSegmentFrame_rel, ABSegment.ofBSegment_head, hA]
    exact hΔ'A

/-- When `axCdFormula p q ∈ Ax` (`p ≠ q`) and `axNdFormula ∈ Ax`, `abSegmentFrame Ax` satisfies
`SatisfiesNdCorr`. -/
theorem satisfiesNdCorr_abSegmentFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hCd : IntModalFormula.axCdFormula p q ∈ Ax)
    (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    SatisfiesNdCorr (abSegmentFrame Ax) := by
  rw [satisfiesNdCorr_iff]
  intro S hS
  have hrel := hS (ABSegment.ofASegment hpq hCd S.1.head) Set.Subset.rfl
  rw [abSegmentFrame_expl, abSegmentFrame_rel, ABSegment.ofASegment_tail,
    ABSegment.expl_val, Segment.expl_head, topTheory_mem_aTail_iff] at hrel
  have hax : IntModalFormula.axNdFormula ∈ S.1.head :=
    S.1.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNd))
  rw [IntModalFormula.axNdFormula_def] at hax
  rw [abSegmentFrame_expl, ABSegment.eq_expl_iff_bot_mem]
  exact S.1.head.mp_mem hax hrel

/-- Strong completeness of $\mathsf{CK} \oplus \mathsf{C}_\Diamond$ with respect to the class of
frames satisfying `SatisfiesCdSuff`. -/
theorem ckCd_strong_completeness_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesCdSuff F) Γ φ) :
    CKDerives {IntModalFormula.axCdFormula p q} Γ φ :=
  abSegment_strong_completeness hpq (Set.mem_singleton _)
    (satisfiesCdSuff_abSegmentFrame hpq (Set.mem_singleton _)) hEnt

/-- **Soundness and Strong Completeness of $\mathsf{CK} \oplus \mathsf{C}_\Diamond$** with respect
to the class of frames satisfying `SatisfiesCdSuff`. -/
theorem ckCd_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives {IntModalFormula.axCdFormula p q} Γ φ ↔
      IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesCdSuff F) Γ φ := by
  refine abSegment_sound_and_strongly_complete hpq (Set.mem_singleton _)
    (satisfiesCdSuff_abSegmentFrame hpq (Set.mem_singleton _)) ?_
  intro _ F hF α hα
  rw [Set.mem_singleton_iff.mp hα]
  exact sufficient_Cd hF p q

end ABSegments

/-! ### Purposeful Segments (P-Segments) and the Canonical Model $\mathfrak{M}_P$ -/

section PSegments
variable {P : Type u}

/-- Purposeful segment tail $U_{\Gamma,\pi} := \{\Delta \mid \Box^{-1}(\Gamma) \subseteq \Delta
\text{ and } \pi \notin \Delta\}$. -/
def pTail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) (π : IntModalFormula P) :
    Set (PrimeTheory Ax) :=
  {Δ : PrimeTheory Ax |
    IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ ∧ π ∉ Δ}

/-- Definitional expansion of `pTail`. -/
theorem pTail_def {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) (π : IntModalFormula P) :
    pTail Γ π =
      {Δ : PrimeTheory Ax |
        IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ ∧ π ∉ Δ} := by rfl

/-- Membership characterization for `pTail Γ π`. -/
@[simp, grind =] theorem mem_pTail_iff {Ax : Set (IntModalFormula P)} {Γ Δ : PrimeTheory Ax}
    {π : IntModalFormula P} :
    Δ ∈ pTail Γ π ↔
      IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ ∧ π ∉ Δ := by rfl

/-- **Purposeful Segment Lemma**: if `◇π ∉ Γ`, then `(Γ, pTail Γ π)` is a valid `Segment Ax`. -/
def pSegmentOf {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) {π : IntModalFormula P}
    (hπ : π.dia ∉ Γ) : Segment Ax where
  head := Γ
  tail := pTail Γ π
  box_mem := fun {_} hφ {_} hΔ ↦ hΔ.1 hφ
  dia_mem := fun {φ} hφ ↦ by
    obtain ⟨Δ, hsub, hπΔ⟩ :=
      lindenbaum_singleton (not_derives_insert_boxPreimage_of_dia_not_mem hπ hφ)
    exact ⟨Δ, ⟨fun ψ hψ ↦ hsub (Set.mem_insert_of_mem φ hψ), hπΔ⟩,
      hsub (Set.mem_insert φ _)⟩

/-- Head of `pSegmentOf Γ hπ`. -/
@[simp, grind =] theorem pSegmentOf_head {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax)
    {π : IntModalFormula P} (hπ : π.dia ∉ Γ) :
    (pSegmentOf Γ hπ).head = Γ := by rfl

/-- Tail of `pSegmentOf Γ hπ`. -/
@[simp, grind =] theorem pSegmentOf_tail {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax)
    {π : IntModalFormula P} (hπ : π.dia ∉ Γ) :
    (pSegmentOf Γ hπ).tail = pTail Γ π := by rfl

/-- Predicate selecting purposeful segments (P-segments) inside `Segment Ax` according to the
three-way case distinction on `⊥ ∈ head` and `◇⊥ ∈ head`. -/
def IsPSegment {Ax : Set (IntModalFormula P)} (S : Segment Ax) : Prop :=
  (IntModalFormula.bot ∈ S.head ∧ S.tail = {S.head}) ∨
    (IntModalFormula.bot ∉ S.head ∧
      (IntModalFormula.bot : IntModalFormula P).dia ∈ S.head ∧
      S.tail = {Δ : PrimeTheory Ax |
        IntModalFormula.boxPreimage (S.head : Set (IntModalFormula P)) ⊆ Δ}) ∨
    (IntModalFormula.bot ∉ S.head ∧
      (IntModalFormula.bot : IntModalFormula P).dia ∉ S.head ∧
      ∃ π : IntModalFormula P, π.dia ∉ S.head ∧ S.tail = pTail S.head π)

/-- Definitional expansion of `IsPSegment`. -/
theorem isPSegment_def {Ax : Set (IntModalFormula P)} (S : Segment Ax) :
    IsPSegment S =
      ((IntModalFormula.bot ∈ S.head ∧ S.tail = {S.head}) ∨
        (IntModalFormula.bot ∉ S.head ∧
          (IntModalFormula.bot : IntModalFormula P).dia ∈ S.head ∧
          S.tail = {Δ : PrimeTheory Ax |
            IntModalFormula.boxPreimage (S.head : Set (IntModalFormula P)) ⊆ Δ}) ∨
        (IntModalFormula.bot ∉ S.head ∧
          (IntModalFormula.bot : IntModalFormula P).dia ∉ S.head ∧
          ∃ π : IntModalFormula P, π.dia ∉ S.head ∧ S.tail = pTail S.head π)) := by rfl

/-- Characterization of `IsPSegment`. -/
@[grind =] theorem isPSegment_iff {Ax : Set (IntModalFormula P)} {S : Segment Ax} :
    IsPSegment S ↔
      (IntModalFormula.bot ∈ S.head ∧ S.tail = {S.head}) ∨
        (IntModalFormula.bot ∉ S.head ∧
          (IntModalFormula.bot : IntModalFormula P).dia ∈ S.head ∧
          S.tail = {Δ : PrimeTheory Ax |
            IntModalFormula.boxPreimage (S.head : Set (IntModalFormula P)) ⊆ Δ}) ∨
        (IntModalFormula.bot ∉ S.head ∧
          (IntModalFormula.bot : IntModalFormula P).dia ∉ S.head ∧
          ∃ π : IntModalFormula P, π.dia ∉ S.head ∧ S.tail = pTail S.head π) := by rfl

/-- Carrier of purposeful segments (P-segments) for $\mathsf{CK} \oplus \mathsf{Ax}$. -/
@[expose] def PSegment (Ax : Set (IntModalFormula P)) : Type u :=
  {S : Segment Ax // IsPSegment S}

/-- Definitional expansion of `PSegment`. -/
theorem pSegment_def (Ax : Set (IntModalFormula P)) :
    PSegment Ax = {S : Segment Ax // IsPSegment S} := by rfl

namespace PSegment
variable {Ax : Set (IntModalFormula P)}

/-- Extensionality for `PSegment Ax` via underlying `Segment Ax` equality. -/
theorem ext {S₁ S₂ : PSegment Ax} (h : S₁.1 = S₂.1) : S₁ = S₂ := Subtype.ext h

/-- Exploding purposeful segment $(\mathbf{L}, \{\mathbf{L}\})$. -/
def expl (Ax : Set (IntModalFormula P)) : PSegment Ax :=
  ⟨Segment.expl Ax, by
    rw [isPSegment_iff, Segment.expl_head, Segment.expl_tail]
    exact Or.inl ⟨bot_mem_topTheory Ax, rfl⟩⟩

/-- Underlying segment of `PSegment.expl Ax`. -/
@[simp, grind =] theorem expl_val (Ax : Set (IntModalFormula P)) :
    (expl Ax).1 = Segment.expl Ax := by rfl

/-- Default inhabitant of `PSegment Ax`. -/
instance instInhabited (Ax : Set (IntModalFormula P)) : Inhabited (PSegment Ax) := ⟨expl Ax⟩

/-- Underlying segment injectivity for `PSegment Ax`. -/
theorem val_inj {S₁ S₂ : PSegment Ax} : S₁.1 = S₂.1 ↔ S₁ = S₂ :=
  ⟨ext, congrArg Subtype.val⟩

/-- A `PSegment` equals `PSegment.expl Ax` if and only if `⊥` belongs to its head. -/
theorem eq_expl_iff_bot_mem {S : PSegment Ax} :
    S = expl Ax ↔ IntModalFormula.bot ∈ S.1.head := by
  rw [← val_inj, expl_val, Segment.eq_expl_iff_bot_mem]

/-- Unique P-segment with head `Γ` when `⊥ ∉ Γ` and `◇⊥ ∈ Γ`. -/
def ofDiaBotMem {Γ : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Γ)
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ) : PSegment Ax :=
  ⟨bSegment Γ, Or.inr (Or.inl ⟨hbot, hdia, rfl⟩)⟩

/-- Head of `PSegment.ofDiaBotMem hbot hdia`. -/
@[simp, grind =] theorem ofDiaBotMem_head {Γ : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Γ)
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ) :
    (ofDiaBotMem hbot hdia).1.head = Γ := by rfl

/-- Tail of `PSegment.ofDiaBotMem hbot hdia`. -/
@[simp, grind =] theorem ofDiaBotMem_tail {Γ : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ Γ)
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ) :
    (ofDiaBotMem hbot hdia).1.tail = bTail Γ := by rfl

/-- Purposeful segment `(Γ, pTail Γ π)` in `PSegment Ax` when `◇⊥ ∉ Γ` and `◇π ∉ Γ`. -/
def ofDiaNotMem {Γ : PrimeTheory Ax}
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∉ Γ)
    {π : IntModalFormula P} (hπ : π.dia ∉ Γ) : PSegment Ax :=
  ⟨pSegmentOf Γ hπ, by
    rw [isPSegment_iff, pSegmentOf_head, pSegmentOf_tail]
    exact Or.inr (Or.inr ⟨fun hb ↦
      hdia (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _),
      hdia, π, hπ, rfl⟩)⟩

/-- Head of `PSegment.ofDiaNotMem hdia hπ`. -/
@[simp, grind =] theorem ofDiaNotMem_head {Γ : PrimeTheory Ax}
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∉ Γ)
    {π : IntModalFormula P} (hπ : π.dia ∉ Γ) :
    (ofDiaNotMem hdia hπ).1.head = Γ := by rfl

/-- Tail of `PSegment.ofDiaNotMem hdia hπ`. -/
@[simp, grind =] theorem ofDiaNotMem_tail {Γ : PrimeTheory Ax}
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∉ Γ)
    {π : IntModalFormula P} (hπ : π.dia ∉ Γ) :
    (ofDiaNotMem hdia hπ).1.tail = pTail Γ π := by rfl

/-- For any `S : PSegment Ax` with `⊥ ∉ S.1.head` and `◇⊥ ∈ S.1.head`, its tail is `bTail`. -/
theorem tail_eq_bTail_of_bot_not_mem_of_dia_bot_mem {S : PSegment Ax}
    (hbot : IntModalFormula.bot ∉ S.1.head)
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ S.1.head) :
    S.1.tail = bTail S.1.head := by
  rcases isPSegment_iff.mp S.2 with ⟨hb, _⟩ | ⟨_, _, htail⟩ | ⟨_, hndia, _⟩
  · exact False.elim (hbot hb)
  · exact htail
  · exact False.elim (hndia hdia)

/-- For any `S : PSegment Ax` with `◇⊥ ∉ S.1.head`, its tail has the form `pTail S.1.head π` for
some `π` with `◇π ∉ S.1.head`. -/
theorem exists_pTail_of_dia_bot_not_mem {S : PSegment Ax}
    (hdia : (IntModalFormula.bot : IntModalFormula P).dia ∉ S.1.head) :
    ∃ π : IntModalFormula P, π.dia ∉ S.1.head ∧ S.1.tail = pTail S.1.head π := by
  rcases isPSegment_iff.mp S.2 with ⟨hb, _⟩ | ⟨_, hd, _⟩ | ⟨_, _, hπ⟩
  · exact False.elim
      (hdia (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _))
  · exact False.elim (hdia hd)
  · exact hπ

/-- `PrimeTheory.topTheory Ax` belongs to the tail of a `PSegment` `S` if and only if
`◇⊥ ∈ S.1.head`. -/
theorem topTheory_mem_tail_iff {S : PSegment Ax} :
    PrimeTheory.topTheory Ax ∈ S.1.tail ↔
      (IntModalFormula.bot : IntModalFormula P).dia ∈ S.1.head := by
  rcases isPSegment_iff.mp S.2 with ⟨hb, htail⟩ | ⟨_, hd, htail⟩ | ⟨_, hnd, π, _, htail⟩
  · have hEq : S.1.head = PrimeTheory.topTheory Ax :=
      PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb
    rw [htail, hEq, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ PrimeTheory.mem_topTheory _, fun _ ↦ rfl⟩
  · rw [htail]
    exact ⟨fun _ ↦ hd, fun _ _ _ ↦ PrimeTheory.mem_topTheory _⟩
  · rw [htail, mem_pTail_iff]
    exact ⟨fun h ↦ False.elim (h.2 (PrimeTheory.mem_topTheory π)), fun hd ↦ False.elim (hnd hd)⟩

end PSegment

/-- Every prime theory `Γ` occurs as the head of at least one `PSegment Ax`. -/
theorem exists_pSegment_with_head {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    ∃ S : PSegment Ax, S.1.head = Γ := by
  by_cases hbot : IntModalFormula.bot ∈ Γ
  · refine ⟨PSegment.expl Ax, ?_⟩
    rw [PSegment.expl_val, Segment.expl_head]
    exact (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hbot).symm
  · by_cases hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ
    · exact ⟨PSegment.ofDiaBotMem hbot hdia, rfl⟩
    · exact ⟨PSegment.ofDiaNotMem hdia hdia, rfl⟩

/-- Pruned canonical $\mathsf{CK}$-frame $\mathfrak{X}_P$ on `PSegment Ax`. -/
def pSegmentFrame (Ax : Set (IntModalFormula P)) : CKFrame (PSegment Ax) where
  le S₁ S₂ := (S₁.1.head : Set (IntModalFormula P)) ⊆ S₂.1.head
  le_refl _ := Set.Subset.rfl
  le_trans h₁ h₂ := h₁.trans h₂
  expl := PSegment.expl Ax
  eq_of_expl_le := fun {_} hle ↦
    PSegment.eq_expl_iff_bot_mem.mpr (hle (by simp [PSegment.expl_val, Segment.expl_head]))
  rel S₁ S₂ := S₂.1.head ∈ S₁.1.tail
  rel_expl_iff := fun {S} ↦ by
    rw [PSegment.expl_val, Segment.expl_tail, Set.mem_singleton_iff,
      ← Segment.eq_expl_iff_head_eq_topTheory, ← PSegment.expl_val, PSegment.val_inj]

/-- Intuitionistic order on `pSegmentFrame Ax` is head inclusion. -/
@[simp, grind =] theorem pSegmentFrame_le (Ax : Set (IntModalFormula P))
    (S₁ S₂ : PSegment Ax) :
    (pSegmentFrame Ax).le S₁ S₂ ↔ (S₁.1.head : Set (IntModalFormula P)) ⊆ S₂.1.head := by rfl

/-- Exploding world of `pSegmentFrame Ax`. -/
@[simp, grind =] theorem pSegmentFrame_expl (Ax : Set (IntModalFormula P)) :
    (pSegmentFrame Ax).expl = PSegment.expl Ax := by rfl

/-- Modal accessibility on `pSegmentFrame Ax`. -/
@[simp, grind =] theorem pSegmentFrame_rel (Ax : Set (IntModalFormula P))
    (S₁ S₂ : PSegment Ax) :
    (pSegmentFrame Ax).rel S₁ S₂ ↔ S₂.1.head ∈ S₁.1.tail := by rfl

/-- Canonical valuation $V(p) = \{(\Gamma, U) \in \mathrm{PSegment} \mid p \in \Gamma\}$ on
`pSegmentFrame Ax`, forming the model $\mathfrak{M}_P$. -/
def pSegmentValuation (Ax : Set (IntModalFormula P)) :
    CKValuation P (pSegmentFrame Ax) where
  val p := {S : PSegment Ax | IntModalFormula.var p ∈ S.1.head}
  val_upper _ := fun {_ _} hle hp ↦ hle hp
  expl_mem _ := by simp [pSegmentFrame_expl, PSegment.expl_val, Segment.expl_head]

/-- Underlying set assigned to `p` by `pSegmentValuation Ax`. -/
theorem pSegmentValuation_apply (Ax : Set (IntModalFormula P)) (p : P) :
    pSegmentValuation Ax p = {S : PSegment Ax | IntModalFormula.var p ∈ S.1.head} := by rfl

/-- Membership characterization for `pSegmentValuation Ax`. -/
@[simp, grind =] theorem mem_pSegmentValuation_iff (Ax : Set (IntModalFormula P)) (p : P)
    (S : PSegment Ax) :
    S ∈ pSegmentValuation Ax p ↔ IntModalFormula.var p ∈ S.1.head := by rfl

/-- **P-Segment Truth Lemma**: a purposeful segment `S` in $\mathfrak{M}_P$ forces `φ` if and
only if `φ ∈ S.1.head`. -/
theorem pSegment_truth_lemma {Ax : Set (IntModalFormula P)} (S : PSegment Ax)
    (φ : IntModalFormula P) :
    IntModalFormula.CKForces (pSegmentFrame Ax) (pSegmentValuation Ax) S φ ↔ φ ∈ S.1.head := by
  induction φ generalizing S with
  | var r => simp
  | bot =>
    rw [IntModalFormula.ckForces_bot, pSegmentFrame_expl, PSegment.eq_expl_iff_bot_mem]
  | and ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_and, ih₁ S, ih₂ S, PrimeTheory.and_mem_iff]
  | or ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_or, ih₁ S, ih₂ S, PrimeTheory.or_mem_iff]
  | imp ψ χ ih₁ ih₂ =>
    rw [IntModalFormula.ckForces_imp]
    refine ⟨fun h ↦ ?_, fun himp S' hle hψ ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Γ', hsub, hψ, hχ⟩ :=
        (PrimeTheory.not_imp_mem_iff_exists_primeTheory S.1.head ψ χ).mp hnot
      obtain ⟨S', hhead⟩ := exists_pSegment_with_head Γ'
      have hle : (pSegmentFrame Ax).le S S' := by rw [pSegmentFrame_le, hhead]; exact hsub
      exact hχ (hhead ▸ (ih₂ S').mp (h hle ((ih₁ S').mpr (hhead.symm ▸ hψ))))
    · rw [pSegmentFrame_le] at hle
      exact (ih₂ S').mpr (S'.1.head.mp_mem (hle himp) ((ih₁ S').mp hψ))
  | box ψ ih =>
    rw [IntModalFormula.ckForces_box]
    refine ⟨fun h ↦ ?_, fun hbox S' T hle hrel ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, hsub, hψ⟩ :=
        lindenbaum_singleton (not_derives_boxPreimage_of_box_not_mem hnot)
      obtain ⟨T, hThead⟩ := exists_pSegment_with_head Δ
      have hbotS : IntModalFormula.bot ∉ S.1.head := fun hb ↦
        hnot (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _)
      have hbotΔ : IntModalFormula.bot ∉ Δ := fun hb ↦
        hψ (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _)
      by_cases hdia : (IntModalFormula.bot : IntModalFormula P).dia ∈ S.1.head
      · have htail := PSegment.tail_eq_bTail_of_bot_not_mem_of_dia_bot_mem hbotS hdia
        have hrel : (pSegmentFrame Ax).rel S T := by
          rw [pSegmentFrame_rel, htail, hThead]; exact hsub
        exact hψ (hThead ▸ (ih T).mp (h Set.Subset.rfl hrel))
      · let S' : PSegment Ax := PSegment.ofDiaNotMem hdia hdia
        have hle : (pSegmentFrame Ax).le S S' := Set.Subset.rfl
        have hrel : (pSegmentFrame Ax).rel S' T := by
          rw [pSegmentFrame_rel, PSegment.ofDiaNotMem_tail, hThead, mem_pTail_iff]
          exact ⟨hsub, hbotΔ⟩
        exact hψ (hThead ▸ (ih T).mp (h hle hrel))
    · rw [pSegmentFrame_le] at hle; rw [pSegmentFrame_rel] at hrel
      exact (ih T).mpr (S'.1.box_mem (hle hbox) hrel)
  | dia ψ ih =>
    rw [IntModalFormula.ckForces_dia]
    refine ⟨fun h ↦ ?_, fun hdia S' hle ↦ ?_⟩
    · by_contra hnot
      have hdia_bot : (IntModalFormula.bot : IntModalFormula P).dia ∉ S.1.head := fun hdb ↦
        hnot (S.1.head.mp_mem (S.1.head.closed (CKDerives.dia_imp (CKDerives.axEFQ ψ))) hdb)
      let S' : PSegment Ax := PSegment.ofDiaNotMem hdia_bot hnot
      obtain ⟨T, hrel, hT⟩ := h (show (pSegmentFrame Ax).le S S' from Set.Subset.rfl)
      rw [pSegmentFrame_rel, PSegment.ofDiaNotMem_tail, mem_pTail_iff] at hrel
      exact hrel.2 ((ih T).mp hT)
    · rw [pSegmentFrame_le] at hle
      obtain ⟨Δ, hΔ, hψΔ⟩ := S'.1.dia_mem (hle hdia)
      obtain ⟨T, hThead⟩ := exists_pSegment_with_head Δ
      refine ⟨T, ?_, (ih T).mpr (hThead.symm ▸ hψΔ)⟩
      rw [pSegmentFrame_rel, hThead]; exact hΔ

/-- Consecution characterization in $\mathfrak{M}_P$. -/
theorem validInConseq_pSegmentModel_iff {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} :
    IntModalFormula.ValidInConseq (pSegmentFrame Ax) (pSegmentValuation Ax) Γ φ ↔
      CKDerives Ax Γ φ := by
  rw [IntModalFormula.validInConseq_iff]
  refine ⟨fun hval ↦ ?_, fun hder S hΓ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨Γ', hsub, hφ⟩ := lindenbaum_singleton hnot
    obtain ⟨S, hhead⟩ := exists_pSegment_with_head Γ'
    have hSφ := hval S fun ψ hψ ↦ (pSegment_truth_lemma S ψ).mpr (hhead.symm ▸ hsub hψ)
    exact hφ (hhead ▸ (pSegment_truth_lemma S φ).mp hSφ)
  · refine (pSegment_truth_lemma S φ).mpr (S.1.head.closed (hder.mono fun ψ hψ ↦ ?_))
    exact (pSegment_truth_lemma S ψ).mp (hΓ ψ hψ)

/-- Strong completeness via `pSegmentFrame Ax` for any frame class `FClass` containing it. -/
theorem pSegment_strong_completeness {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (pSegmentFrame Ax))
    (hEnt : IntModalFormula.CKEntails.{u, u} FClass Γ φ) :
    CKDerives Ax Γ φ :=
  validInConseq_pSegmentModel_iff.mp
    (hEnt (pSegmentFrame Ax) hCanon (pSegmentValuation Ax))

/-- Soundness and strong completeness via `pSegmentFrame Ax`. -/
theorem pSegment_sound_and_strongly_complete {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (pSegmentFrame Ax))
    (hValid : ∀ {W : Type u} (F : CKFrame W),
      FClass F → IntModalFormula.ValidOnFrameAxioms F Ax) :
    CKDerives Ax Γ φ ↔ IntModalFormula.CKEntails.{u, u} FClass Γ φ :=
  ⟨ckAx_soundness hValid, pSegment_strong_completeness hCanon⟩

/-- **Canonical Sufficiency Lemma for $\mathsf{I}_{\Diamond\Box}$**: when
`axIdbFormula p q ∈ Ax` (`p ≠ q`), the purposeful canonical frame `pSegmentFrame Ax` satisfies
`SatisfiesIdbSuff`. -/
theorem satisfiesIdbSuff_pSegmentFrame {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (hIdb : IntModalFormula.axIdbFormula p q ∈ Ax) :
    SatisfiesIdbSuff (pSegmentFrame Ax) := by
  rw [satisfiesIdbSuff_iff]
  intro S T T' hSRT hTT'
  by_cases hT'expl : T' = PSegment.expl Ax
  · subst hT'expl
    have hexpl : (pSegmentFrame Ax).expl = PSegment.expl Ax := pSegmentFrame_expl Ax
    refine ⟨PSegment.expl Ax, ?_, hexpl ▸ (pSegmentFrame Ax).rel_expl_self, fun S'' hle ↦ ?_⟩
    · rw [pSegmentFrame_le, PSegment.expl_val, Segment.expl_head]
      exact fun _ _ ↦ PrimeTheory.mem_topTheory _
    · have hEq : S'' = (pSegmentFrame Ax).expl :=
        (pSegmentFrame Ax).eq_of_expl_le (hexpl.symm ▸ hle)
      exact ⟨(pSegmentFrame Ax).expl, hEq ▸ (pSegmentFrame Ax).rel_expl_self,
        hexpl ▸ (pSegmentFrame Ax).le_refl _⟩
  · have hbotT' : IntModalFormula.bot ∉ T'.1.head := mt PSegment.eq_expl_iff_bot_mem.mpr hT'expl
    rw [pSegmentFrame_rel] at hSRT
    rw [pSegmentFrame_le] at hTT'
    have hbox_sub :
        IntModalFormula.boxPreimage (S.1.head : Set (IntModalFormula P)) ⊆ T'.1.head :=
      (S.1.boxPreimage_subset_of_mem_tail hSRT).trans hTT'
    obtain ⟨Θ, hSΘ, hT'Θ⟩ :=
      exists_primeTheory_superset_aTail_of_boxPreimage_subset hpq hIdb hbotT' hbox_sub
    rw [mem_aTail_iff] at hT'Θ
    have hbotΘ : IntModalFormula.bot ∉ Θ := fun hb ↦
      hbotT' (hT'Θ.1 IntModalFormula.bot
        (PrimeTheory.eq_topTheory_iff_bot_mem.mpr hb ▸ PrimeTheory.mem_topTheory _))
    by_cases hdiaΘ : (IntModalFormula.bot : IntModalFormula P).dia ∈ Θ
    · let U : PSegment Ax := PSegment.ofDiaBotMem hbotΘ hdiaΘ
      refine ⟨U, hSΘ, ?_, fun S'' hUS'' ↦ ?_⟩
      · rw [pSegmentFrame_rel, PSegment.ofDiaBotMem_tail, mem_bTail_iff]
        exact hT'Θ.1
      · rw [pSegmentFrame_le, PSegment.ofDiaBotMem_head] at hUS''
        refine ⟨PSegment.expl Ax, ?_, ?_⟩
        · rw [pSegmentFrame_rel, PSegment.expl_val, Segment.expl_head,
            PSegment.topTheory_mem_tail_iff]
          exact hUS'' hdiaΘ
        · rw [pSegmentFrame_le, PSegment.expl_val, Segment.expl_head]
          exact fun _ _ ↦ PrimeTheory.mem_topTheory _
    · let U : PSegment Ax := PSegment.ofDiaNotMem hdiaΘ hdiaΘ
      refine ⟨U, hSΘ, ?_, fun S'' hUS'' ↦ ?_⟩
      · rw [pSegmentFrame_rel, PSegment.ofDiaNotMem_tail, mem_pTail_iff]
        exact ⟨fun φ hφ ↦ hT'Θ.1 φ hφ, hbotT'⟩
      · rw [pSegmentFrame_le, PSegment.ofDiaNotMem_head] at hUS''
        by_cases hdiaS'' : (IntModalFormula.bot : IntModalFormula P).dia ∈ S''.1.head
        · refine ⟨PSegment.expl Ax, ?_, ?_⟩
          · rw [pSegmentFrame_rel, PSegment.expl_val, Segment.expl_head,
              PSegment.topTheory_mem_tail_iff]
            exact hdiaS''
          · rw [pSegmentFrame_le, PSegment.expl_val, Segment.expl_head]
            exact fun _ _ ↦ PrimeTheory.mem_topTheory _
        · obtain ⟨π, hπ, htail⟩ := PSegment.exists_pTail_of_dia_bot_not_mem hdiaS''
          have hT'dia : ∀ δ ∈ T'.1.head, δ.dia ∈ S''.1.head :=
            fun δ hδ ↦ hUS'' (hT'Θ.2 δ hδ)
          obtain ⟨Δ'', hsub, hπΔ''⟩ :=
            lindenbaum_singleton (not_derives_boxPreimage_union_of_dia_not_mem hT'dia hπ)
          obtain ⟨W, hWhead⟩ := exists_pSegment_with_head Δ''
          refine ⟨W, ?_, ?_⟩
          · rw [pSegmentFrame_rel, htail, hWhead, mem_pTail_iff]
            exact ⟨fun φ hφ ↦ hsub (Or.inl hφ), hπΔ''⟩
          · rw [pSegmentFrame_le, hWhead]
            exact fun δ hδ ↦ hsub (Or.inr hδ)

/-- When `axNdFormula ∈ Ax`, `pSegmentFrame Ax` satisfies `(N_◇-suff)`. -/
theorem satisfiesNdSuff_pSegmentFrame {Ax : Set (IntModalFormula P)}
    (hNd : IntModalFormula.axNdFormula ∈ Ax) :
    (pSegmentFrame Ax).SatisfiesNdSuff := by
  rw [CKFrame.satisfiesNdSuff_iff]
  intro S hrel
  rw [pSegmentFrame_expl, pSegmentFrame_rel, PSegment.expl_val, Segment.expl_head,
    PSegment.topTheory_mem_tail_iff] at hrel
  have hax : IntModalFormula.axNdFormula ∈ S.1.head :=
    S.1.head.closed (CKDerives.axExt (IntModalFormula.subset_substClosure Ax hNd))
  rw [IntModalFormula.axNdFormula_def] at hax
  rw [pSegmentFrame_expl, PSegment.eq_expl_iff_bot_mem]
  exact S.1.head.mp_mem hax hrel

/-- Strong completeness of $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$ with respect to the
class of frames satisfying `SatisfiesIdbSuff`. -/
theorem ckIdb_strong_completeness_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesIdbSuff F) Γ φ) :
    CKDerives {IntModalFormula.axIdbFormula p q} Γ φ :=
  pSegment_strong_completeness (satisfiesIdbSuff_pSegmentFrame hpq (Set.mem_singleton _)) hEnt

/-- **Soundness and Strong Completeness of $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$** with
respect to the class of frames satisfying `SatisfiesIdbSuff`. -/
theorem ckIdb_sound_and_strongly_complete_suff {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives {IntModalFormula.axIdbFormula p q} Γ φ ↔
      IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesIdbSuff F) Γ φ := by
  refine pSegment_sound_and_strongly_complete
    (satisfiesIdbSuff_pSegmentFrame hpq (Set.mem_singleton _)) ?_
  intro _ F hF α hα
  rw [Set.mem_singleton_iff.mp hα]
  exact sufficient_Idb hF p q

/-- **Soundness and Strong Completeness of $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$** with
respect to the class of frames satisfying `SatisfiesIdbCorr`. -/
theorem ckIdb_sound_and_strongly_complete_corr {p q : P} (hpq : p ≠ q)
    {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives {IntModalFormula.axIdbFormula p q} Γ φ ↔
      IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} F ↦ SatisfiesIdbCorr F) Γ φ := by
  refine pSegment_sound_and_strongly_complete
    (satisfiesIdbCorr_of_idbSuff (satisfiesIdbSuff_pSegmentFrame hpq (Set.mem_singleton _))) ?_
  intro _ F hF α hα
  rw [Set.mem_singleton_iff.mp hα]
  exact validOnFrame_axIdbFormula_of_idbCorr hF p q

end PSegments

end Papers.arxiv_2408_00262
