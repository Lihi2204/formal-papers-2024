module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16133.CanonicalFrame
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Canonical Model, Completeness of $\mathsf{FOL\BOX}$, and Modal Thesis Characterization

This module constructs the canonical variable-domain structure $\mathcal{A}^{\mathcal{MC}}$ over
the family $\mathcal{MC}$ of $\exists$-saturated maximal $\mathsf{FOL\BOX}$-consistent sets, proves
unrestricted inhabitation of refuting worlds in $\mathcal{MC}$ for arbitrary first-order signatures
via finite relational sublanguage bootstrap and infinite-fiber valuations, establishes the full
modal-quantifier truth lemma and universality of $\mathcal{A}^{\mathcal{MC}}$, derives the
completeness theorem for $\mathsf{FOL\BOX}$, proves that satisfiability of $\BOX A$ in any
universal structure implies that $A$ is a thesis of $\mathsf{FOL\BOX}$, and formalizes the
existence of countable and non-isomorphic universal structures.

## Main declarations

- `Papers.arxiv_2406_16133.exists_mem_MC_of_not_isThesis`, `mc_nonempty`: every non-thesis of
  $\mathsf{FOL\BOX}$ is refuted in some $\Delta \in \mathcal{MC}$ over any infinite variable
  supply, with no cardinality restriction on the signature `L`.
- `Papers.arxiv_2406_16133.canonicalStructure`, `canonicalValuation`: the canonical
  variable-domain structure $\mathcal{A}^{\mathcal{MC}}$ and canonical valuation
  $v^{\mathcal{MC}}$.
- `Papers.arxiv_2406_16133.canonicalStructure_satisfies_iff`,
  `canonicalStructure_isUniversal`: the canonical truth lemma and membership of
  $\mathcal{A}^{\mathcal{MC}}$ in $\mathfrak{U}\mathfrak{C}$.
- `Papers.arxiv_2406_16133.completeness`, `isThesis_iff_logicallyValid`: completeness and exact
  equivalence between syntactic derivability in $\mathsf{FOL\BOX}$ and logical validity in
  $\mathfrak{U}\mathfrak{C}$.
- `Papers.arxiv_2406_16133.isThesis_of_satisfies_box`, `satisfies_box_iff_isThesis`:
  satisfiability of $\BOX A$ in any universal structure implies $A \in \mathsf{FOL\BOX}$.
- `Papers.arxiv_2406_16133.exists_countable_universal_structure`,
  `exists_nonisomorphic_universal_structures`: universal structures with countable domains and
  pairs of universal structures with non-equivalent world sets.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v2`): Section 2 (universal structure
  remarks, lines 97–98), Section 4 (canonical structure $\mathcal{A}^{\mathcal{MC}}$, truth lemma,
  and completeness `\label{completness}`, lines 246–259), and Section 5 (final theorem on
  satisfiability of $\BOX A$, lines 261–267). Verified under standard Lean axioms.

## Formalization Notes

- In the proof of the final theorem (`main.tex` line 266), the truth set
  $\Gamma = \{B \in \mathcal{L}(\forall, \BOX) \colon \mathcal{A}, v, w \models B\}$ at an
  arbitrary valuation `v` is maximal $\mathsf{FOL\BOX}$-consistent (`IsMaxConsistent`), though not
  necessarily $\exists$-saturated; `isThesis_of_satisfies_box` applies
  `isMaxConsistent_rel_universal` directly to $\Gamma$ and $\Delta \in \mathcal{MC}$. See
  `README.md#formalization-notes` for details and counterexamples.
-/

public section

namespace Papers.arxiv_2406_16133

open FirstOrder FirstOrder.Language IsThesis Cardinal

universe u v w₀ w d wb db

section AuxiliaryCanonicalModel

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

private lemma satisfies_of_derives {M : VariableDomainStructure.{u, v, wb, db} L}
    (hU : M.IsUniversal Var) {val : M.Valuation Var} {w' : M.Worlds}
    {T : Set (ModalFOFormula L Var)} (hT : ∀ C ∈ T, M.Satisfies val w' C)
    {A : ModalFOFormula L Var} (hd : Derives T A) : M.Satisfies val w' A := by
  induction hd with
  | hyp hm => exact hT _ hm
  | thesis ht => exact (ht.validIn_of_isUniversal hU) val w'
  | mp _ _ ih1 ih2 => exact ih1 ih2

private lemma isMaxConsistent_truthSet {M : VariableDomainStructure.{u, v, wb, db} L}
    (hU : M.IsUniversal Var) (val : M.Valuation Var) (w' : M.Worlds) :
    IsMaxConsistent { C : ModalFOFormula L Var | M.Satisfies val w' C } := by
  let Γ : Set (ModalFOFormula L Var) := { C | M.Satisfies val w' C }
  rw [isMaxConsistent_def]
  refine ⟨?_, ?_⟩
  · rw [consistent_def]
    rintro ⟨A, hd1, hd2⟩
    have h1 : M.Satisfies val w' A := satisfies_of_derives hU (fun _ h ↦ h) hd1
    have h2 : ¬ M.Satisfies val w' A := satisfies_of_derives hU (fun _ h ↦ h) hd2
    exact h2 h1
  · intro Δ hΔ hΓΔ A hAΔ
    by_contra hnA
    have hnegΓ : A.neg ∈ Γ := hnA
    have hnegΔ : A.neg ∈ Δ := hΓΔ hnegΓ
    rw [consistent_def] at hΔ
    exact hΔ ⟨A, .hyp hAΔ, .hyp hnegΔ⟩

private lemma satisfies_forallClose_exists {M : VariableDomainStructure.{u, v, w, d} L}
    (v' : M.Valuation Var) (w' : M.Worlds) (B : ModalFOFormula L Var) :
    ∀ (xs : List Var) (u₀ : M.Valuation Var),
      M.Satisfies u₀ w' (B.forallClose xs) →
      ∃ u₁ : M.Valuation Var,
        (∀ x ∈ xs, u₁ x w' = v' x w') ∧ (∀ x ∉ xs, u₁ x w' = u₀ x w') ∧
        M.Satisfies u₁ w' B := by
  intro xs
  induction xs with
  | nil =>
    intro u₀ h
    rw [ModalFOFormula.forallClose_nil] at h
    exact ⟨u₀, by simp, fun _ _ ↦ rfl, h⟩
  | cons x xs ih =>
    intro u₀ h
    rw [ModalFOFormula.forallClose_cons, VariableDomainStructure.satisfies_all] at h
    obtain ⟨u₁, hmem, hnmem, hsat⟩ := ih (u₀.update x w' (v' x w')) (h (v' x w'))
    refine ⟨u₁, ?_, ?_, hsat⟩
    · intro y hy
      by_cases hyxs : y ∈ xs
      · exact hmem y hyxs
      · have hyx : y = x := (List.mem_cons.mp hy).resolve_right hyxs
        subst hyx
        rw [hnmem y hyxs, VariableDomainStructure.Valuation.update_self]
    · intro y hy
      have hyx : y ≠ x := fun heq ↦ hy (List.mem_cons.mpr (Or.inl heq))
      have hyxs : y ∉ xs := fun hm ↦ hy (List.mem_cons.mpr (Or.inr hm))
      rw [hnmem y hyxs, VariableDomainStructure.Valuation.update_of_ne_var u₀ hyx]

private lemma satisfies_universalClosure_imp {M : VariableDomainStructure.{u, v, w, d} L}
    {u₀ : M.Valuation Var} (v' : M.Valuation Var) {w' : M.Worlds}
    {B : ModalFOFormula L Var} (h : M.Satisfies u₀ w' B.universalClosure) :
    M.Satisfies v' w' B := by
  rw [ModalFOFormula.universalClosure_def] at h
  obtain ⟨u₁, hmem, _, hsat⟩ := satisfies_forallClose_exists v' w' B B.freeVars.toList u₀ h
  refine (satisfies_congr_free fun x hx ↦ ?_).mp hsat
  exact hmem x (Finset.mem_toList.mpr ((ModalFOFormula.mem_freeVars_iff x B).mpr hx))

private noncomputable abbrev canonicalStructureAux [Nonempty Var]
    (hMC : Nonempty (MC L Var)) : VariableDomainStructure.{u, v, max v w₀, w₀} L where
  Worlds := MC L Var
  worldsNonempty := hMC
  Dom Γ := Quotient (mcSetoid Γ.2.1)
  domNonempty _ := ⟨Quotient.mk _ (Classical.arbitrary Var)⟩
  struct Γ := mcWorldStructure Γ.2.1

private abbrev canonicalValuationAux [Nonempty Var] (hMC : Nonempty (MC L Var)) :
    (canonicalStructureAux hMC).Valuation Var :=
  fun x Γ ↦ Quotient.mk (mcSetoid Γ.2.1) x

private lemma canonicalStructureAux_satisfies_iff [Infinite Var]
    (hMC : Nonempty (MC L Var))
    (hex : ∀ {B : ModalFOFormula L Var}, ¬ IsThesis B → ∃ Δ : MC L Var, B ∉ Δ.1)
    (A : ModalFOFormula L Var) (Γ : MC L Var) :
    (canonicalStructureAux hMC).Satisfies (canonicalValuationAux hMC) Γ A ↔ A ∈ Γ.1 := by
  let M_c := canonicalStructureAux hMC
  let v_c := canonicalValuationAux hMC
  suffices hmain : ∀ (dp : ℕ) (φ : ModalFOFormula L Var), φ.boxDepth = dp →
      ∀ Δ : MC L Var, M_c.Satisfies v_c Δ φ ↔ φ ∈ Δ.1 from
    hmain A.boxDepth A rfl Γ
  intro dp
  induction dp using Nat.strong_induction_on with
  | ind dp ih_dp =>
    suffices hsz : ∀ (sz : ℕ) (φ : ModalFOFormula L Var), φ.boxDepth ≤ dp → φ.size = sz →
        ∀ Δ : MC L Var, M_c.Satisfies v_c Δ φ ↔ φ ∈ Δ.1 by
      intro φ hdp Δ
      exact hsz φ.size φ (le_of_eq hdp) rfl Δ
    intro sz
    induction sz using Nat.strong_induction_on with
    | ind sz ih_sz =>
      intro φ hle hsz Δ
      cases φ with
      | rel R xs =>
        exact mcWorldStructure_relMap_mk_iff Δ.2.1 R xs
      | equal x y =>
        exact mcQuotient_mk_eq_iff Δ.2.1 x y
      | neg B =>
        have hbdB : B.boxDepth ≤ dp := by simpa using hle
        have hltB : B.size < sz := by
          rw [← hsz, ModalFOFormula.size_neg]
          omega
        rw [VariableDomainStructure.satisfies_neg, ih_sz B.size hltB B hbdB rfl Δ]
        have hm := Δ.2.1.mem_iff_neg_not_mem B
        tauto
      | imp B C =>
        rw [ModalFOFormula.boxDepth_imp, max_le_iff] at hle
        have hltB : B.size < sz := by
          rw [← hsz, ModalFOFormula.size_imp]
          omega
        have hltC : C.size < sz := by
          rw [← hsz, ModalFOFormula.size_imp]
          omega
        rw [VariableDomainStructure.satisfies_imp, ih_sz B.size hltB B hle.1 rfl Δ,
          ih_sz C.size hltC C hle.2 rfl Δ, Δ.2.1.imp_mem_iff]
        tauto
      | all x B =>
        have hbdB : B.boxDepth ≤ dp := by simpa using hle
        rw [VariableDomainStructure.satisfies_all]
        constructor
        · intro hall
          by_contra hnall
          have hnegAll : (B.all x).neg ∈ Δ.1 := by
            have hm := Δ.2.1.mem_iff_neg_not_mem (B.all x)
            tauto
          have hsatΔ := Δ.2.2
          rw [isExistsSaturated_def] at hsatΔ
          obtain ⟨y, hsub, hnegSub⟩ := hsatΔ x B hnegAll
          have hnSub : B.substFree y x ∉ Δ.1 :=
            fun hm ↦ ((Δ.2.1.mem_iff_neg_not_mem _).mp hm) hnegSub
          have hbdSub : (B.substFree y x).boxDepth ≤ dp := by
            simpa using hbdB
          have hltSub : (B.substFree y x).size < sz := by
            rw [ModalFOFormula.size_substFree, ← hsz, ModalFOFormula.size_all]
            omega
          have hnsat : ¬ M_c.Satisfies v_c Δ (B.substFree y x) :=
            fun hs ↦ hnSub ((ih_sz _ hltSub _ hbdSub rfl Δ).mp hs)
          have hsatSub : M_c.Satisfies v_c Δ (B.substFree y x) :=
            (satisfies_substFree_iff v_c Δ y x hsub).mpr
              (hall (Quotient.mk (mcSetoid Δ.2.1) y))
          exact hnsat hsatSub
        · intro hall a
          refine Quotient.inductionOn a fun z ↦ ?_
          obtain ⟨B', hbd', hsz', hsub', hiff', heqv⟩ :=
            exists_alpha_substitutable.{u, v, w₀, max v w₀, w₀} z x B
          have hall' : B'.all x ∈ Δ.1 :=
            ((Δ.2.1.iff_mem_iff _ _).mp (Δ.2.1.mem_of_isThesis (all_congr x hiff'))).mp hall
          have hax1 : ((B'.all x).imp (B'.substFree z x)) ∈ Δ.1 :=
            Δ.2.1.mem_of_isThesis (axAll1 hsub')
          have hmemSub : B'.substFree z x ∈ Δ.1 :=
            ((Δ.2.1.imp_mem_iff _ _).mp hax1).resolve_left (fun hn ↦ hn hall')
          have hbdSub : (B'.substFree z x).boxDepth ≤ dp := by
            rw [ModalFOFormula.boxDepth_substFree, hbd']
            exact hbdB
          have hltSub : (B'.substFree z x).size < sz := by
            rw [ModalFOFormula.size_substFree, hsz', ← hsz, ModalFOFormula.size_all]
            omega
          have hsatSub : M_c.Satisfies v_c Δ (B'.substFree z x) :=
            (ih_sz _ hltSub _ hbdSub rfl Δ).mpr hmemSub
          have hsatB' : M_c.Satisfies (v_c.update x Δ (v_c z Δ)) Δ B' :=
            (satisfies_substFree_iff v_c Δ z x hsub').mp hsatSub
          exact (heqv M_c (v_c.update x Δ (v_c z Δ)) Δ).mpr hsatB'
      | box B =>
        have hltDp : B.boxDepth < dp := by
          rw [ModalFOFormula.boxDepth_box] at hle
          omega
        rw [VariableDomainStructure.satisfies_box]
        constructor
        · intro hbox
          by_contra hnbox
          have hnB : ¬ IsThesis B :=
            fun ht ↦ hnbox (Δ.2.1.mem_of_isThesis (IsThesis.rg ht))
          obtain ⟨Ξ, hnΞ⟩ := hex hnB
          have hnsat : ¬ M_c.Satisfies v_c Ξ B :=
            fun hs ↦ hnΞ ((ih_dp B.boxDepth hltDp B rfl Ξ).mp hs)
          exact hnsat (hbox v_c Ξ)
        · intro hbox v' Ξ
          have himp : (B.box.imp B.universalClosure.box) ∈ Δ.1 :=
            Δ.2.1.mem_of_isThesis (box_imp_box_universalClosure B)
          have hboxClos : B.universalClosure.box ∈ Δ.1 :=
            ((Δ.2.1.imp_mem_iff _ _).mp himp).resolve_left (fun hn ↦ hn hbox)
          have hmemClos : B.universalClosure ∈ Ξ.1 := by
            have huniv := canonicalRel_universal Δ Ξ
            rw [canonicalRel_def] at huniv
            exact huniv B.universalClosure hboxClos
          have hbdClos : B.universalClosure.boxDepth = B.boxDepth :=
            ModalFOFormula.boxDepth_universalClosure B
          have hsatClos : M_c.Satisfies v_c Ξ B.universalClosure :=
            (ih_dp B.boxDepth hltDp B.universalClosure hbdClos Ξ).mpr hmemClos
          exact satisfies_universalClosure_imp v' hsatClos

private lemma canonicalStructureAux_isUniversal [Infinite Var]
    (hMC : Nonempty (MC L Var))
    (hex : ∀ {B : ModalFOFormula L Var}, ¬ IsThesis B → ∃ Δ : MC L Var, B ∉ Δ.1) :
    (canonicalStructureAux hMC).IsUniversal Var := by
  refine VariableDomainStructure.isUniversal_iff_forall_mem_FOL.mpr fun φ hbf hval ↦ ?_
  by_contra hnfol
  have hnφ : ¬ IsThesis φ := by
    intro ht
    let Γ₀ := hMC.some
    have hb1 : φ.box ∈ Γ₀.1 := Γ₀.2.1.mem_of_isThesis (IsThesis.rg ht)
    have hb2 : φ.box.neg ∈ Γ₀.1 := Γ₀.2.1.mem_of_isThesis (axBang hbf hnfol)
    exact ((Γ₀.2.1.mem_iff_neg_not_mem φ.box).mp hb1) hb2
  obtain ⟨Δ, hnΔ⟩ := hex hnφ
  have hnsat : ¬ (canonicalStructureAux hMC).Satisfies (canonicalValuationAux hMC) Δ φ :=
    fun hs ↦ hnΔ ((canonicalStructureAux_satisfies_iff hMC hex φ Δ).mp hs)
  exact hnsat (hval (canonicalValuationAux hMC) Δ)

end AuxiliaryCanonicalModel

section UnrestrictedMCExistence

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

private noncomputable abbrev disjUnionVDS
    (M₁ M₂ : VariableDomainStructure.{u, v, w, d} L) :
    VariableDomainStructure.{u, v, w, d} L :=
  { Worlds := M₁.Worlds ⊕ M₂.Worlds
    worldsNonempty := ⟨Sum.inl M₁.worldsNonempty.some⟩
    Dom := Sum.elim M₁.Dom M₂.Dom
    domNonempty := fun w ↦ match w with
      | Sum.inl w₁ => M₁.domNonempty w₁
      | Sum.inr w₂ => M₂.domNonempty w₂
    struct := fun w ↦ match w with
      | Sum.inl w₁ => M₁.struct w₁
      | Sum.inr w₂ => M₂.struct w₂ }

private lemma satisfies_disjUnionVDS_inl_boxFree
    (M₁ M₂ : VariableDomainStructure.{u, v, w, d} L)
    {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree)
    (vU : (disjUnionVDS M₁ M₂).Valuation Var) (v₁ : M₁.Valuation Var) (w₁ : M₁.Worlds)
    (hagree : ∀ x : Var, vU x (Sum.inl w₁) = v₁ x w₁) :
    (disjUnionVDS M₁ M₂).Satisfies vU (Sum.inl w₁) φ ↔ M₁.Satisfies v₁ w₁ φ := by
  induction φ generalizing vU v₁ with
  | rel R xs =>
    have hfun : (fun i ↦ vU (xs i) (Sum.inl w₁)) = (fun i ↦ v₁ (xs i) w₁) := by
      funext i
      exact hagree (xs i)
    change (@Structure.RelMap L (M₁.Dom w₁) (M₁.struct w₁) _ R
        (fun i ↦ vU (xs i) (Sum.inl w₁)) ↔
      @Structure.RelMap L (M₁.Dom w₁) (M₁.struct w₁) _ R (fun i ↦ v₁ (xs i) w₁))
    rw [hfun]
  | equal x y =>
    change vU x (Sum.inl w₁) = vU y (Sum.inl w₁) ↔ v₁ x w₁ = v₁ y w₁
    rw [hagree x, hagree y]
    exact Iff.rfl
  | neg _ ih =>
    simp only [VariableDomainStructure.satisfies_neg, ih hbf vU v₁ hagree]
  | imp _ _ ih1 ih2 =>
    simp only [VariableDomainStructure.satisfies_imp,
      ih1 hbf.1 vU v₁ hagree, ih2 hbf.2 vU v₁ hagree]
  | all x _ ih =>
    change (∀ a : M₁.Dom w₁, (disjUnionVDS M₁ M₂).Satisfies
        (vU.update x (Sum.inl w₁) a) (Sum.inl w₁) _) ↔
      (∀ a : M₁.Dom w₁, M₁.Satisfies (v₁.update x w₁ a) w₁ _)
    refine forall_congr' fun a ↦ ih hbf (vU.update x (Sum.inl w₁) a) (v₁.update x w₁ a) fun y ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      exact (VariableDomainStructure.Valuation.update_self
        (A := disjUnionVDS M₁ M₂) vU y (Sum.inl w₁) a).trans
        (VariableDomainStructure.Valuation.update_self (A := M₁) v₁ y w₁ a).symm
    · exact (VariableDomainStructure.Valuation.update_of_ne_var
        (A := disjUnionVDS M₁ M₂) vU hyx (Sum.inl w₁) (Sum.inl w₁) a).trans
        ((hagree y).trans
          (VariableDomainStructure.Valuation.update_of_ne_var (A := M₁) v₁ hyx w₁ w₁ a).symm)
  | box _ =>
    exact False.elim hbf

private lemma satisfies_disjUnionVDS_inr_boxFree
    (M₁ M₂ : VariableDomainStructure.{u, v, w, d} L)
    {φ : ModalFOFormula L Var} (hbf : φ.IsBoxFree)
    (vU : (disjUnionVDS M₁ M₂).Valuation Var) (v₂ : M₂.Valuation Var) (w₂ : M₂.Worlds)
    (hagree : ∀ x : Var, vU x (Sum.inr w₂) = v₂ x w₂) :
    (disjUnionVDS M₁ M₂).Satisfies vU (Sum.inr w₂) φ ↔ M₂.Satisfies v₂ w₂ φ := by
  induction φ generalizing vU v₂ with
  | rel R xs =>
    have hfun : (fun i ↦ vU (xs i) (Sum.inr w₂)) = (fun i ↦ v₂ (xs i) w₂) := by
      funext i
      exact hagree (xs i)
    change (@Structure.RelMap L (M₂.Dom w₂) (M₂.struct w₂) _ R
        (fun i ↦ vU (xs i) (Sum.inr w₂)) ↔
      @Structure.RelMap L (M₂.Dom w₂) (M₂.struct w₂) _ R (fun i ↦ v₂ (xs i) w₂))
    rw [hfun]
  | equal x y =>
    change vU x (Sum.inr w₂) = vU y (Sum.inr w₂) ↔ v₂ x w₂ = v₂ y w₂
    rw [hagree x, hagree y]
    exact Iff.rfl
  | neg _ ih =>
    simp only [VariableDomainStructure.satisfies_neg, ih hbf vU v₂ hagree]
  | imp _ _ ih1 ih2 =>
    simp only [VariableDomainStructure.satisfies_imp,
      ih1 hbf.1 vU v₂ hagree, ih2 hbf.2 vU v₂ hagree]
  | all x _ ih =>
    change (∀ a : M₂.Dom w₂, (disjUnionVDS M₁ M₂).Satisfies
        (vU.update x (Sum.inr w₂) a) (Sum.inr w₂) _) ↔
      (∀ a : M₂.Dom w₂, M₂.Satisfies (v₂.update x w₂ a) w₂ _)
    refine forall_congr' fun a ↦ ih hbf (vU.update x (Sum.inr w₂) a) (v₂.update x w₂ a) fun y ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      exact (VariableDomainStructure.Valuation.update_self
        (A := disjUnionVDS M₁ M₂) vU y (Sum.inr w₂) a).trans
        (VariableDomainStructure.Valuation.update_self (A := M₂) v₂ y w₂ a).symm
    · exact (VariableDomainStructure.Valuation.update_of_ne_var
        (A := disjUnionVDS M₁ M₂) vU hyx (Sum.inr w₂) (Sum.inr w₂) a).trans
        ((hagree y).trans
          (VariableDomainStructure.Valuation.update_of_ne_var (A := M₂) v₂ hyx w₂ w₂ a).symm)
  | box _ =>
    exact False.elim hbf

private lemma isUniversal_disjUnionVDS_of_right
    {M₁ M₂ : VariableDomainStructure.{u, v, w, d} L} (hU₂ : M₂.IsUniversal Var) :
    (disjUnionVDS M₁ M₂).IsUniversal Var := by
  refine VariableDomainStructure.isUniversal_iff_forall_mem_FOL.mpr fun φ hbf hval ↦ ?_
  refine hU₂.mem_FOL_of_validIn hbf fun v₂ w₂ ↦ ?_
  let vU : (disjUnionVDS M₁ M₂).Valuation Var := fun x w' ↦
    match w' with
    | Sum.inl w₁ => (M₁.domNonempty w₁).some
    | Sum.inr w₂' => v₂ x w₂'
  exact (satisfies_disjUnionVDS_inr_boxFree M₁ M₂ hbf vU v₂ w₂ (fun _ ↦ rfl)).mp
    (hval vU (Sum.inr w₂))

private lemma exists_mem_MC_listSubLanguage [Infinite Var]
    (rs : List (Σ n : ℕ, L.Relations n))
    {C₀ : ModalFOFormula (listSubLanguage rs) Var} (hnC₀ : ¬ IsThesis C₀) :
    ∃ Δ₀ : MC (listSubLanguage rs) Var, C₀ ∉ Δ₀.1 := by
  have hcons : Consistent ({C₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) := by
    have hins : ({C₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) = insert C₀.neg ∅ := by
      ext
      simp
    rw [hins, consistent_insert_neg_iff, derives_empty_iff]
    exact hnC₀
  have hsubFree : freeVarsSet ({C₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)) ⊆
      (C₀.neg.freeVars : Set Var) := by
    intro x hx
    rw [mem_freeVarsSet_iff] at hx
    obtain ⟨φ, hφ, hocc⟩ := hx
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact Finset.mem_coe.mpr ((ModalFOFormula.mem_freeVars_iff x C₀.neg).mpr hocc)
  have hfree : #(↥(freeVarsSet ({C₀.neg} : Set (ModalFOFormula (listSubLanguage rs) Var)))) <
      #Var :=
    (Cardinal.mk_subtype_mono hsubFree).trans_lt
      ((Cardinal.lt_aleph0_of_finite _).trans_le (Cardinal.aleph0_le_mk Var))
  obtain ⟨Γ₀, hsubΓ₀, hmax₀, hsat₀⟩ :=
    exists_saturated_maxConsistent (card_modalFOFormula_listSubLanguage_le rs) hcons hfree
  have hnegMem : C₀.neg ∈ Γ₀ := hsubΓ₀ (Set.mem_singleton C₀.neg)
  exact ⟨⟨Γ₀, hmax₀, hsat₀⟩, fun hm ↦ ((hmax₀.mem_iff_neg_not_mem C₀).mp hm) hnegMem⟩

/-- Every formula `B` that is not a thesis of $\mathsf{FOL\BOX}$ is refuted in at least one
$\exists$-saturated maximal $\mathsf{FOL\BOX}$-consistent world $\Delta \in \mathcal{MC}$ over any
infinite variable supply, with no cardinality bound on the signature `L`. -/
theorem exists_mem_MC_of_not_isThesis [Infinite Var] {B : ModalFOFormula L Var}
    (hB : ¬ IsThesis B) : ∃ Δ : MC L Var, B ∉ Δ.1 := by
  classical
  let rs := B.relList.dedup
  have hrs : rs.Nodup := List.nodup_dedup B.relList
  obtain ⟨B₀, hB₀_eq⟩ :=
    exists_preimage_embedFormula (rs := rs) fun p hp ↦ List.mem_dedup.mpr hp
  have hnB₀ : ¬ IsThesis B₀ := fun ht ↦ hB (hB₀_eq ▸ ht.embedFormula hrs)
  obtain ⟨Δ₀, hnΔ₀⟩ := exists_mem_MC_listSubLanguage rs hnB₀
  have hMC₀ : Nonempty (MC (listSubLanguage rs) Var) := ⟨Δ₀⟩
  let Cstruct := canonicalStructureAux hMC₀
  let cval := canonicalValuationAux hMC₀
  have hCU : Cstruct.IsUniversal Var :=
    canonicalStructureAux_isUniversal hMC₀ (exists_mem_MC_listSubLanguage rs)
  have hnsatB₀ : ¬ Cstruct.Satisfies cval Δ₀ B₀ :=
    fun hs ↦ hnΔ₀ ((canonicalStructureAux_satisfies_iff hMC₀
      (exists_mem_MC_listSubLanguage rs) B₀ Δ₀).mp hs)
  obtain ⟨U_L, hUL⟩ := exists_universal_structure L Var
  let E_L : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L :=
    { Worlds := ULift.{max v w₀, w₀} (MC (listSubLanguage rs) Var)
      worldsNonempty := ⟨ULift.up Δ₀⟩
      Dom := fun w ↦ ULift.{max u v w₀, w₀} (Cstruct.Dom w.down)
      domNonempty := fun w ↦ ⟨ULift.up (Cstruct.domNonempty w.down).some⟩
      struct := fun w ↦
        let sExp : L.Structure (Cstruct.Dom w.down) :=
          @expandStruct L rs (Cstruct.Dom w.down) (Cstruct.domNonempty w.down)
            (Cstruct.struct w.down)
        { funMap := fun f xs ↦ ULift.up
            (@Structure.funMap L (Cstruct.Dom w.down) sExp _ f fun i ↦ (xs i).down)
          RelMap := fun R xs ↦
            @Structure.RelMap L (Cstruct.Dom w.down) sExp _ R fun i ↦ (xs i).down } }
  let Aplus : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L := disjUnionVDS E_L U_L
  have hAplus : Aplus.IsUniversal Var := isUniversal_disjUnionVDS_of_right hUL
  have hbridge : ∀ (D₀ : ModalFOFormula (listSubLanguage rs) Var)
      (vP : Aplus.Valuation Var) (w₀' : MC (listSubLanguage rs) Var),
      Aplus.Satisfies vP (Sum.inl (ULift.up w₀')) (embedFormula rs D₀) ↔
        Cstruct.Satisfies (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down) w₀' D₀ := by
    intro D₀
    induction D₀ with
    | rel r xs =>
      intro vP w₀'
      rw [embedFormula_rel]
      let _ := Cstruct.domNonempty w₀'
      let _ := Cstruct.struct w₀'
      exact expandStruct_relMap_embed_iff hrs (Cstruct.Dom w₀') r
        (fun i ↦ (vP (xs i) (Sum.inl (ULift.up w₀'))).down)
    | equal x y =>
      intro vP w₀'
      simp only [embedFormula_equal, VariableDomainStructure.satisfies_equal]
      exact ⟨congrArg ULift.down, congrArg ULift.up⟩
    | neg E₀ ih =>
      intro vP w₀'
      simp only [embedFormula_neg, VariableDomainStructure.satisfies_neg, ih vP w₀']
    | imp E₁ E₂ ih1 ih2 =>
      intro vP w₀'
      simp only [embedFormula_imp, VariableDomainStructure.satisfies_imp, ih1 vP w₀', ih2 vP w₀']
    | all x E₀ ih =>
      intro vP w₀'
      simp only [embedFormula_all, VariableDomainStructure.satisfies_all]
      constructor
      · intro hall d₀
        have hstep := (ih (vP.update x (Sum.inl (ULift.up w₀')) (ULift.up d₀)) w₀').mp
          (hall (ULift.up d₀))
        refine (satisfies_congr_free (A := Cstruct) fun y _ ↦ ?_).mp hstep
        by_cases hyx : y = x
        · subst hyx
          exact (congrArg ULift.down (VariableDomainStructure.Valuation.update_self
            (A := Aplus) vP y (Sum.inl (ULift.up w₀')) (ULift.up d₀))).trans
            (VariableDomainStructure.Valuation.update_self
              (A := Cstruct) (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down) y w₀' d₀).symm
        · exact (congrArg ULift.down (VariableDomainStructure.Valuation.update_of_ne_var
            (A := Aplus) vP hyx (Sum.inl (ULift.up w₀')) (Sum.inl (ULift.up w₀'))
            (ULift.up d₀))).trans
            (VariableDomainStructure.Valuation.update_of_ne_var
              (A := Cstruct) (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down)
              hyx w₀' w₀' d₀).symm
      · intro hall ⟨d₀⟩
        refine (ih (vP.update x (Sum.inl (ULift.up w₀')) (ULift.up d₀)) w₀').mpr ?_
        refine (satisfies_congr_free (A := Cstruct) fun y _ ↦ ?_).mpr (hall d₀)
        by_cases hyx : y = x
        · subst hyx
          exact (congrArg ULift.down (VariableDomainStructure.Valuation.update_self
            (A := Aplus) vP y (Sum.inl (ULift.up w₀')) (ULift.up d₀))).trans
            (VariableDomainStructure.Valuation.update_self
              (A := Cstruct) (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down) y w₀' d₀).symm
        · exact (congrArg ULift.down (VariableDomainStructure.Valuation.update_of_ne_var
            (A := Aplus) vP hyx (Sum.inl (ULift.up w₀')) (Sum.inl (ULift.up w₀'))
            (ULift.up d₀))).trans
            (VariableDomainStructure.Valuation.update_of_ne_var
              (A := Cstruct) (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down)
              hyx w₀' w₀' d₀).symm
    | box E₀ _ =>
      intro vP w₀'
      rcases isThesis_box_or_neg_box E₀ with hth | hth
      · have hR : Cstruct.Satisfies (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down) w₀' E₀.box :=
          (hth.validIn_of_isUniversal hCU) _ w₀'
        have hL : Aplus.Satisfies vP (Sum.inl (ULift.up w₀')) (embedFormula rs E₀.box) :=
          ((hth.embedFormula hrs).validIn_of_isUniversal hAplus) vP (Sum.inl (ULift.up w₀'))
        exact iff_of_true hL hR
      · have hR : ¬ Cstruct.Satisfies (fun x w ↦ (vP x (Sum.inl (ULift.up w))).down) w₀' E₀.box :=
          (hth.validIn_of_isUniversal hCU) _ w₀'
        have hthL : IsThesis (embedFormula rs E₀.box).neg := by
          simpa only [embedFormula_neg] using hth.embedFormula hrs
        have hL : ¬ Aplus.Satisfies vP (Sum.inl (ULift.up w₀')) (embedFormula rs E₀.box) :=
          (hthL.validIn_of_isUniversal hAplus) vP (Sum.inl (ULift.up w₀'))
        exact iff_of_false hL hR
  let F : Set Var := (B₀.freeVars : Set Var)
  have hFlt : #↥F < #Var :=
    (Cardinal.lt_aleph0_of_finite ↥F).trans_le (Cardinal.aleph0_le_mk Var)
  have hFc : #↥Fᶜ = #Var := Cardinal.mk_compl_of_infinite F hFlt
  have hprod : #(Var × ULift.{w₀, 0} ℕ) = #Var := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk Var)
      (Cardinal.aleph0_le_mk Var) Cardinal.aleph0_ne_zero
  let eqv : ↥Fᶜ ≃ Var × ULift.{w₀, 0} ℕ :=
    Classical.choice (Cardinal.eq.mp (hFc.trans hprod.symm))
  let g : Var → Cstruct.Dom Δ₀ := fun x ↦
    if hx : x ∈ F then Quotient.mk (mcSetoid Δ₀.2.1) x
    else Quotient.mk (mcSetoid Δ₀.2.1) (eqv ⟨x, hx⟩).1
  let vLeft : (w : MC (listSubLanguage rs) Var) → Var → Cstruct.Dom w := fun w x ↦
    if h : w = Δ₀ then h.symm ▸ g x else Quotient.mk (mcSetoid w.2.1) x
  let wStar : Aplus.Worlds := Sum.inl (ULift.up Δ₀)
  let vPlus : Aplus.Valuation Var := fun x w' ↦
    Sum.rec (fun w ↦ ULift.up (vLeft w.down x)) (fun w ↦ (U_L.domNonempty w).some) w'
  have hvPlus_star : ∀ x : Var, vPlus x wStar = ULift.up (g x) := by
    intro x
    change ULift.up (vLeft Δ₀ x) = ULift.up (g x)
    simp [vLeft]
  have hnsatB_plus : ¬ Aplus.Satisfies vPlus wStar B := by
    rw [← hB₀_eq, hbridge B₀ vPlus Δ₀]
    intro hs
    refine hnsatB₀ ((satisfies_congr_free (A := Cstruct) fun x hx ↦ ?_).mp hs)
    have hxF : x ∈ F :=
      Finset.mem_coe.mpr ((ModalFOFormula.mem_freeVars_iff x B₀).mpr hx)
    have hvx : (vPlus x wStar).down = g x := congrArg ULift.down (hvPlus_star x)
    change (vPlus x wStar).down = cval x Δ₀
    rw [hvx]
    simp [g, hxF, cval]
  let Γplus : Set (ModalFOFormula L Var) := { C | Aplus.Satisfies vPlus wStar C }
  have hmaxPlus : IsMaxConsistent Γplus := isMaxConsistent_truthSet hAplus vPlus wStar
  have hsatPlus : IsExistsSaturated Γplus := by
    rw [isExistsSaturated_def]
    intro x C hex
    have hnotAll : ¬ Aplus.Satisfies vPlus wStar (C.all x) := hex
    rw [VariableDomainStructure.satisfies_all] at hnotAll
    push Not at hnotAll
    obtain ⟨⟨a₀⟩, hna₀⟩ := hnotAll
    obtain ⟨z, rfl⟩ := Quotient.exists_rep a₀
    let k : ℕ → Var := fun n ↦ (eqv.symm (z, ULift.up n)).1
    have hk_inj : Function.Injective k := by
      intro m n hmn
      have hsub : eqv.symm (z, ULift.up m) = eqv.symm (z, ULift.up n) := Subtype.ext hmn
      have hp := eqv.symm.injective hsub
      simpa using congrArg (ULift.down ∘ Prod.snd) hp
    have hex_n : ∃ n : ℕ, k n ∉ C.allVars := by
      let S := (Finset.range (C.allVars.card + 1)).image k
      have hnSub : ¬ S ⊆ C.allVars := by
        intro hsub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hk_inj, Finset.card_range] at hle
        omega
      obtain ⟨y, hyS, hyNot⟩ := Finset.not_subset.mp hnSub
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hyS
      exact ⟨n, hyNot⟩
    obtain ⟨n, hnVars⟩ := hex_n
    let y := k n
    have hyC : ¬ C.occurs y :=
      fun ho ↦ hnVars ((ModalFOFormula.mem_allVars_iff y C).mpr ho)
    have hsub : C.IsSubstitutable y x := ModalFOFormula.isSubstitutable_of_not_occurs hyC
    have hyF : y ∉ F := (eqv.symm (z, ULift.up n)).2
    have heqv_y : (eqv ⟨y, hyF⟩).1 = z := by
      have hpair : (⟨y, hyF⟩ : ↥Fᶜ) = eqv.symm (z, ULift.up n) := rfl
      rw [hpair, eqv.apply_symm_apply]
    have hgy : g y = Quotient.mk (mcSetoid Δ₀.2.1) z := by
      simp [g, hyF, heqv_y]
    have hvy : vPlus y wStar = ULift.up (Quotient.mk (mcSetoid Δ₀.2.1) z) := by
      rw [hvPlus_star y, hgy]
    refine ⟨y, hsub, ?_⟩
    change ¬ Aplus.Satisfies vPlus wStar (C.substFree y x)
    rw [satisfies_substFree_iff vPlus wStar y x hsub, hvy]
    exact hna₀
  exact ⟨⟨Γplus, hmaxPlus, hsatPlus⟩, hnsatB_plus⟩

/-- Over an infinite variable supply, the family $\mathcal{MC}$ of $\exists$-saturated maximal
$\mathsf{FOL\BOX}$-consistent sets is nonempty. -/
theorem mc_nonempty [Infinite Var] : Nonempty (MC L Var) := by
  obtain ⟨Δ, _⟩ := exists_mem_MC_of_not_isThesis (L := L)
    (not_isThesis_botWith (Classical.arbitrary Var))
  exact ⟨Δ⟩

end UnrestrictedMCExistence

section CanonicalModelAndCompleteness

variable {L : FirstOrder.Language.{u, v}} {Var : Type w₀}

/-- The canonical variable-domain structure $\mathcal{A}^{\mathcal{MC}}$ over the world set
$\mathcal{MC}$ with quotient object domains $\mathcal{D}_\Gamma$. -/
noncomputable abbrev canonicalStructure (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Infinite Var] : VariableDomainStructure.{u, v, max v w₀, w₀} L where
  Worlds := MC L Var
  worldsNonempty := mc_nonempty
  Dom Γ := Quotient (mcSetoid Γ.2.1)
  domNonempty _ := ⟨Quotient.mk _ (Classical.arbitrary Var)⟩
  struct Γ := mcWorldStructure Γ.2.1

/-- The canonical valuation $v^{\mathcal{MC}}$ mapping each variable `x` at world
$\Gamma \in \mathcal{MC}$ to its $\sim_\Gamma$-equivalence class. -/
abbrev canonicalValuation (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Infinite Var] : (canonicalStructure L Var).Valuation Var :=
  fun x Γ ↦ Quotient.mk (mcSetoid Γ.2.1) x

/-- Canonical truth lemma: $\mathcal{A}^{\mathcal{MC}}, v^{\mathcal{MC}}, \Gamma \models A$ holds
iff $A \in \Gamma$, for every formula `A` and every $\Gamma \in \mathcal{MC}$. -/
theorem canonicalStructure_satisfies_iff [Infinite Var] (A : ModalFOFormula L Var)
    (Γ : MC L Var) :
    (canonicalStructure L Var).Satisfies (canonicalValuation L Var) Γ A ↔ A ∈ Γ.1 :=
  canonicalStructureAux_satisfies_iff mc_nonempty exists_mem_MC_of_not_isThesis A Γ

/-- The canonical structure $\mathcal{A}^{\mathcal{MC}}$ is a universal structure in
$\mathfrak{U}\mathfrak{C}$. -/
theorem canonicalStructure_isUniversal [Infinite Var] :
    (canonicalStructure L Var).IsUniversal Var :=
  canonicalStructureAux_isUniversal mc_nonempty exists_mem_MC_of_not_isThesis

/-- Completeness of $\mathsf{FOL\BOX}$: every logically valid formula of
$\mathcal{L}(\forall, \BOX)$ over an infinite variable supply is a thesis of
$\mathsf{FOL\BOX}$. -/
theorem completeness [Infinite Var] {A : ModalFOFormula L Var}
    (h : LogicallyValid L Var A) : IsThesis A := by
  by_contra hnA
  obtain ⟨Δ, hnΔ⟩ := exists_mem_MC_of_not_isThesis hnA
  let A_lift : VariableDomainStructure.{u, v, max v w₀, max u v w₀} L :=
    VariableDomainStructure.ulift.{u, v, max v w₀, w₀, 0, max u v} (canonicalStructure L Var)
  have hU_lift : A_lift.IsUniversal Var := canonicalStructure_isUniversal.ulift
  have hval_lift : A_lift.ValidIn A := h A_lift hU_lift
  have hval : (canonicalStructure L Var).ValidIn A :=
    (VariableDomainStructure.validIn_ulift_iff (canonicalStructure L Var) A).mp hval_lift
  have hsat : (canonicalStructure L Var).Satisfies (canonicalValuation L Var) Δ A :=
    hval (canonicalValuation L Var) Δ
  exact hnΔ ((canonicalStructureAux_satisfies_iff mc_nonempty
    exists_mem_MC_of_not_isThesis A Δ).mp hsat)

/-- Soundness and completeness of $\mathsf{FOL\BOX}$: syntactic derivability coincides with
logical validity across universal structures $\mathfrak{U}\mathfrak{C}$. -/
theorem isThesis_iff_logicallyValid [Infinite Var] (A : ModalFOFormula L Var) :
    IsThesis A ↔ LogicallyValid L Var A :=
  ⟨soundness, completeness⟩

/-- Satisfiability of $\BOX A$ at any valuation and world of any universal structure
$\mathcal{B} \in \mathfrak{U}\mathfrak{C}$ implies that $A$ is a thesis of $\mathsf{FOL\BOX}$. -/
theorem isThesis_of_satisfies_box [Infinite Var]
    {B : VariableDomainStructure.{u, v, wb, db} L} (hU : B.IsUniversal Var)
    {v : B.Valuation Var} {w : B.Worlds} {A : ModalFOFormula L Var}
    (h : B.Satisfies v w A.box) : IsThesis A := by
  by_contra hnA
  have hnVal : ¬ LogicallyValid L Var A := fun hv ↦ hnA (completeness hv)
  obtain ⟨Δ, hnΔ⟩ := exists_mem_MC_of_not_isThesis (fun ht ↦ hnVal (soundness ht))
  let Γ : Set (ModalFOFormula L Var) := { C | B.Satisfies v w C }
  have hΓ : IsMaxConsistent Γ := isMaxConsistent_truthSet hU v w
  have hboxΓ : A.box ∈ Γ := h
  exact hnΔ (isMaxConsistent_rel_universal hΓ Δ.2.1 hboxΓ)

/-- In every universal structure $\mathcal{B} \in \mathfrak{U}\mathfrak{C}$, satisfaction of
$\BOX A$ at any valuation and world is equivalent to $A$ being a thesis of $\mathsf{FOL\BOX}$. -/
theorem satisfies_box_iff_isThesis [Infinite Var]
    {B : VariableDomainStructure.{u, v, wb, db} L} (hU : B.IsUniversal Var)
    (v : B.Valuation Var) (w : B.Worlds) (A : ModalFOFormula L Var) :
    B.Satisfies v w A.box ↔ IsThesis A :=
  ⟨isThesis_of_satisfies_box hU, fun hA ↦ ((IsThesis.rg hA).validIn_of_isUniversal hU) v w⟩

end CanonicalModelAndCompleteness

section UniversalStructureProperties

private def genPolishEncode {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    (encRel : (Σ n : ℕ, L.Relations n) → ℕ) :
    ModalFOFormula L Var → List (ℕ × Option Var)
  | .box A => (0, none) :: genPolishEncode encRel A
  | .equal x y => [(1, some x), (1, some y)]
  | .neg A => (2, none) :: genPolishEncode encRel A
  | .imp A B => (3, none) :: (genPolishEncode encRel A ++ genPolishEncode encRel B)
  | .all x A => (4, some x) :: genPolishEncode encRel A
  | @ModalFOFormula.rel _ _ n R xs =>
      (encRel ⟨n, R⟩ + 5, none) :: List.ofFn (fun i ↦ (0, some (xs i)))

private lemma genPolishEncode_append_inj {L : FirstOrder.Language.{u, v}} {Var : Type w₀}
    {encRel : (Σ n : ℕ, L.Relations n) → ℕ} (henc : Function.Injective encRel) :
    ∀ (A B : ModalFOFormula L Var) (rest₁ rest₂ : List (ℕ × Option Var)),
      genPolishEncode encRel A ++ rest₁ = genPolishEncode encRel B ++ rest₂ →
      A = B ∧ rest₁ = rest₂ := by
  intro A
  induction A with
  | box A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | box B =>
      simp only [genPolishEncode, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq
  | equal x₁ y₁ =>
    intro B rest₁ rest₂ heq
    cases B with
    | equal x₂ y₂ =>
      simp only [genPolishEncode, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq, Option.some.injEq, true_and] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq
  | neg A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | neg B =>
      simp only [genPolishEncode, List.cons_append, List.cons.injEq, true_and] at heq
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ heq
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq
  | imp A₁ A₂ ih1 ih2 =>
    intro B rest₁ rest₂ heq
    cases B with
    | imp B₁ B₂ =>
      simp only [genPolishEncode, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at heq
      obtain ⟨rfl, htail⟩ := ih1 B₁ (genPolishEncode encRel A₂ ++ rest₁)
        (genPolishEncode encRel B₂ ++ rest₂) heq
      obtain ⟨rfl, rfl⟩ := ih2 B₂ rest₁ rest₂ htail
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq
  | all x₁ A ih =>
    intro B rest₁ rest₂ heq
    cases B with
    | all x₂ B =>
      simp only [genPolishEncode, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        Option.some.injEq, true_and] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl⟩ := ih B rest₁ rest₂ htail
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq
  | @rel n₁ R₁ xs₁ =>
    intro B rest₁ rest₂ heq
    cases B with
    | @rel n₂ R₂ xs₂ =>
      simp only [genPolishEncode, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        and_true] at heq
      rcases heq with ⟨hidx, htail⟩
      have hsig : (⟨n₁, R₁⟩ : Σ n : ℕ, L.Relations n) = ⟨n₂, R₂⟩ :=
        henc (by omega)
      have hn : n₁ = n₂ := congrArg Sigma.fst hsig
      subst hn
      have hR : R₁ = R₂ := eq_of_heq (Sigma.mk.inj hsig).2
      subst hR
      have hlen : (List.ofFn fun i : Fin n₁ ↦ (0, some (xs₁ i))).length =
          (List.ofFn fun i : Fin n₁ ↦ (0, some (xs₂ i))).length := by
        simp
      obtain ⟨hfn, rfl⟩ := List.append_inj htail hlen
      have hxs : xs₁ = xs₂ := by
        funext i
        have hi := congrArg (fun f : Fin n₁ → ℕ × Option Var ↦ f i) (List.ofFn_inj.mp hfn)
        simpa using hi
      subst hxs
      exact ⟨rfl, rfl⟩
    | _ => simp [genPolishEncode] at heq

private lemma countable_modalFOFormula (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Countable (Σ n : ℕ, L.Relations n)] [Countable Var] :
    Countable (ModalFOFormula L Var) := by
  obtain ⟨encRel, henc⟩ := Countable.exists_injective_nat (Σ n : ℕ, L.Relations n)
  have hinj : Function.Injective (genPolishEncode encRel (Var := Var)) := fun A B h ↦
    (genPolishEncode_append_inj henc A B [] [] (by simpa using h)).1
  exact hinj.countable

/-- Over a countable relational signature and a countably infinite variable supply, there exists a
universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ whose world set, individual world
domains, and disjoint union of all object domains are countable. -/
theorem exists_countable_universal_structure
    (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Countable (Σ n, L.Relations n)] [Countable Var] [Infinite Var] :
    ∃ A : VariableDomainStructure.{u, v, max v w₀, w₀} L,
      A.IsUniversal Var ∧ Countable A.Worlds ∧
      (∀ w : A.Worlds, Countable (A.Dom w)) ∧ Countable (Σ w : A.Worlds, A.Dom w) := by
  have hCountFml : Countable (ModalFOFormula L Var) := countable_modalFOFormula L Var
  let W₀ := { φ : ModalFOFormula L Var // φ.IsBoxFree ∧ φ ∉ FOL L Var }
  have hW₀_ne : Nonempty W₀ :=
    ⟨⟨ModalFOFormula.botWith (Classical.arbitrary Var),
      ModalFOFormula.isBoxFree_botWith _, botWith_not_mem_FOL L _⟩⟩
  have hW₀_count : Countable W₀ := Subtype.countable
  have hex_world : ∀ w : W₀, ∃ Γ : MC L Var, w.1 ∉ Γ.1 := by
    intro w
    have hnTh : ¬ IsThesis w.1 := by
      intro ht
      obtain ⟨U, hU⟩ := exists_universal_structure L Var
      exact w.2.2 (hU.mem_FOL_of_validIn w.2.1 (ht.validIn_of_isUniversal hU))
    exact exists_mem_MC_of_not_isThesis hnTh
  let pickMC : W₀ → MC L Var := fun w ↦ Classical.choose (hex_world w)
  have hpickMC : ∀ w : W₀, w.1 ∉ (pickMC w).1 := fun w ↦ Classical.choose_spec (hex_world w)
  let A₁ : VariableDomainStructure.{u, v, max v w₀, w₀} L :=
    { Worlds := W₀
      worldsNonempty := hW₀_ne
      Dom := fun w ↦ Quotient (mcSetoid (pickMC w).2.1)
      domNonempty := fun w ↦ ⟨Quotient.mk (mcSetoid (pickMC w).2.1) (Classical.arbitrary Var)⟩
      struct := fun w ↦ mcWorldStructure (pickMC w).2.1 }
  have hloc : ∀ (w : W₀) {ψ : ModalFOFormula L Var} (hbf : ψ.IsBoxFree)
      (v₁ : A₁.Valuation Var) (v₀ : (mcSingleWorld (pickMC w).2.1).Valuation Var),
      (∀ x : Var, v₁ x w = v₀ x PUnit.unit) →
      (A₁.Satisfies v₁ w ψ ↔ (mcSingleWorld (pickMC w).2.1).Satisfies v₀ PUnit.unit ψ) := by
    intro w ψ hbf
    induction ψ with
    | rel R xs =>
      intro v₁ v₀ hag
      have hfun : (fun i ↦ v₁ (xs i) w) = (fun i ↦ v₀ (xs i) PUnit.unit) := by
        funext i
        exact hag (xs i)
      change (@Structure.RelMap L (Quotient (mcSetoid (pickMC w).2.1))
          (mcWorldStructure (pickMC w).2.1) _ R (fun i ↦ v₁ (xs i) w) ↔
        @Structure.RelMap L (Quotient (mcSetoid (pickMC w).2.1))
          (mcWorldStructure (pickMC w).2.1) _ R (fun i ↦ v₀ (xs i) PUnit.unit))
      rw [hfun]
    | equal x y =>
      intro v₁ v₀ hag
      change v₁ x w = v₁ y w ↔ v₀ x PUnit.unit = v₀ y PUnit.unit
      rw [hag x, hag y]
      exact Iff.rfl
    | neg _ ih =>
      intro v₁ v₀ hag
      change ¬ A₁.Satisfies v₁ w _ ↔ ¬ (mcSingleWorld (pickMC w).2.1).Satisfies v₀ PUnit.unit _
      exact not_congr (ih hbf v₁ v₀ hag)
    | imp _ _ ih1 ih2 =>
      intro v₁ v₀ hag
      change (A₁.Satisfies v₁ w _ → A₁.Satisfies v₁ w _) ↔
        ((mcSingleWorld (pickMC w).2.1).Satisfies v₀ PUnit.unit _ →
          (mcSingleWorld (pickMC w).2.1).Satisfies v₀ PUnit.unit _)
      exact imp_congr (ih1 hbf.1 v₁ v₀ hag) (ih2 hbf.2 v₁ v₀ hag)
    | all x _ ih =>
      intro v₁ v₀ hag
      change (∀ a, A₁.Satisfies (v₁.update x w a) w _) ↔
        (∀ a, (mcSingleWorld (pickMC w).2.1).Satisfies (v₀.update x PUnit.unit a) PUnit.unit _)
      refine forall_congr' fun a ↦ ih hbf (v₁.update x w a) (v₀.update x PUnit.unit a) fun y ↦ ?_
      by_cases hyx : y = x
      · subst hyx
        exact (VariableDomainStructure.Valuation.update_self (A := A₁) v₁ y w a).trans
          (VariableDomainStructure.Valuation.update_self
            (A := mcSingleWorld (pickMC w).2.1) v₀ y PUnit.unit a).symm
      · exact (VariableDomainStructure.Valuation.update_of_ne_var (A := A₁) v₁ hyx w w a).trans
          ((hag y).trans (VariableDomainStructure.Valuation.update_of_ne_var
            (A := mcSingleWorld (pickMC w).2.1) v₀ hyx PUnit.unit PUnit.unit a).symm)
    | box _ =>
      exact False.elim hbf
  have hU₁ : A₁.IsUniversal Var := by
    refine VariableDomainStructure.isUniversal_iff_forall_mem_FOL.mpr fun φ hbf hval ↦ ?_
    by_contra hnfol
    let w : W₀ := ⟨φ, hbf, hnfol⟩
    let v₁ : A₁.Valuation Var := fun x w' ↦ Quotient.mk (mcSetoid (pickMC w').2.1) x
    have hs₀ : (mcSingleWorld (pickMC w).2.1).Satisfies
        (mcSingleValuation (pickMC w).2.1) PUnit.unit φ :=
      (hloc w hbf v₁ (mcSingleValuation (pickMC w).2.1) (fun _ ↦ rfl)).mp (hval v₁ w)
    exact hpickMC w ((satisfies_mcSingleWorld_MC_iff (pickMC w) hbf).mp hs₀)
  have hDomCount : ∀ w : A₁.Worlds, Countable (A₁.Dom w) := by
    intro w
    have hsurj : Function.Surjective (Quotient.mk (mcSetoid (pickMC w).2.1)) :=
      fun q ↦ Quotient.exists_rep q
    exact hsurj.countable
  have hSigCount : Countable (Σ w : A₁.Worlds, A₁.Dom w) := by
    have : Countable A₁.Worlds := hW₀_count
    have : ∀ w : A₁.Worlds, Countable (A₁.Dom w) := hDomCount
    exact inferInstance
  exact ⟨A₁, hU₁, hW₀_count, hDomCount, hSigCount⟩

/-- Over a countable relational signature and a countably infinite variable supply, there exist
two universal structures $\mathcal{A}_1, \mathcal{A}_2 \in \mathfrak{U}\mathfrak{C}$ whose world
domains have strictly different cardinalities (one countable, one uncountable) and therefore admit
no bijection. -/
theorem exists_nonisomorphic_universal_structures
    (L : FirstOrder.Language.{u, v}) (Var : Type w₀)
    [Countable (Σ n, L.Relations n)] [Countable Var] [Infinite Var] :
    ∃ A₁ A₂ : VariableDomainStructure.{u, v, max v w₀, w₀} L,
      A₁.IsUniversal Var ∧ A₂.IsUniversal Var ∧
      Countable A₁.Worlds ∧ ¬ Countable A₂.Worlds ∧
      IsEmpty (A₁.Worlds ≃ A₂.Worlds) := by
  obtain ⟨A₁, hU₁, hCW₁, _, _⟩ := exists_countable_universal_structure L Var
  let w₀' : A₁.Worlds := A₁.worldsNonempty.some
  let Extra : VariableDomainStructure.{u, v, max v w₀, w₀} L :=
    { Worlds := ULift.{max v w₀, 0} (Set ℕ)
      worldsNonempty := ⟨ULift.up ∅⟩
      Dom := fun _ ↦ A₁.Dom w₀'
      domNonempty := fun _ ↦ A₁.domNonempty w₀'
      struct := fun _ ↦ A₁.struct w₀' }
  let A₂ : VariableDomainStructure.{u, v, max v w₀, w₀} L := disjUnionVDS A₁ Extra
  have hU₂ : A₂.IsUniversal Var := by
    refine VariableDomainStructure.isUniversal_iff_forall_mem_FOL.mpr fun φ hbf hval ↦ ?_
    refine hU₁.mem_FOL_of_validIn hbf fun v₁ w₁ ↦ ?_
    let vU : A₂.Valuation Var := fun x w' ↦
      match w' with
      | Sum.inl w₁' => v₁ x w₁'
      | Sum.inr _ => (A₁.domNonempty w₀').some
    exact (satisfies_disjUnionVDS_inl_boxFree A₁ Extra hbf vU v₁ w₁ (fun _ ↦ rfl)).mp
      (hval vU (Sum.inl w₁))
  have hnCW₂ : ¬ Countable A₂.Worlds := by
    intro hc₂
    have hinj : Function.Injective
        (fun S : Set ℕ ↦ (Sum.inr (ULift.up S) : A₂.Worlds)) := by
      intro S₁ S₂ h
      injection h with h'
      exact congrArg ULift.down h'
    have hSetCount : Countable (Set ℕ) := hinj.countable
    obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set ℕ)
    let D : Set ℕ := { n : ℕ | ∀ S : Set ℕ, g S = n → n ∉ S }
    have hdiag : g D ∈ D ↔ g D ∉ D :=
      ⟨fun h ↦ h D rfl, fun h S hS ↦ by rwa [hg hS]⟩
    exact not_iff_self hdiag.symm
  have hemp : IsEmpty (A₁.Worlds ≃ A₂.Worlds) := by
    have : Countable A₁.Worlds := hCW₁
    exact ⟨fun eqv ↦ hnCW₂ eqv.symm.injective.countable⟩
  exact ⟨A₁, A₂, hU₁, hU₂, hCW₁, hnCW₂, hemp⟩

end UniversalStructureProperties

end Papers.arxiv_2406_16133
