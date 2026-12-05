module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Papers.arxiv_2406_20034.TenseOperators

/-!
# Dedekind–MacNeille Completion Tense Operators and Preference Relation Constructions

This module formalizes Sections 4 and 5 of
*Tense logics based on posets* (`arXiv:2406.20034`) under standard Lean axioms:

- Lower-cut and Dedekind–MacNeille closure embeddings `dmLowerCut` and `dmClosureCut` of
  $\mathcal{P}_+(A^T)$ into $\mathbf{DM}(\mathbf{A})^T$, and the complete-lattice tense operators
  `hatG`, `hatP`, `hatH`, and `hatF` on $L^T$.
- Theorem `\label{thm:connect}` (`hatG_dmClosureCut`, `hatP_dmLowerCut`, `hatH_dmClosureCut`,
  `hatF_dmLowerCut`) and Corollary `\label{cor:connect}` (`hatG_dmLowerCut`,
  `hatP_dmClosureCut`, `hatH_dmLowerCut`, `hatF_dmClosureCut`) relating the poset tense operators
  `G`, `P`, `H`, `F` on `A` to `hatG`, `hatP`, `hatH`, `hatF` on `DedekindCut α`.
- The induced time-preference relation `inducedRel` ($R^*$) of Definition 5.1, the comparison
  inequalities of Theorem `\label{th4}` (`inducedRel_tense_bounds`), reflexivity under `(T3)` in
  Corollary `\label{corth4}` (`inducedRel_isReflexive_of_isT3Quadruple`), and exact recovery when
  the operators are induced by a serial time frame in Theorem `\label{th5}`
  (`inducedRel_of_timeFrame_eq`).
- The extended time frame $(\bar{T}, \bar{R})$ (`ExtTime`, `extFrame`) and proposition extensions
  `extBar` and `extHat`, the unconditional exact evaluation formulas (`extTenseP_eval`,
  `extTenseF_eval`, `extTenseH_eval`, `extTenseG_eval`), and the representation theorem
  `\label{othercons}` (`extFrame_tense_eq`).

## Main declarations

- `dmLowerCut`, `dmClosureCut`: embeddings of `NonemptySet (T → α)` into `T → DedekindCut α`.
- `hatG`, `hatP`, `hatH`, `hatF`: complete-lattice tense operators on `T → L`.
- `hatG_dmClosureCut`, `hatP_dmLowerCut`, `hatH_dmClosureCut`, `hatF_dmLowerCut`:
  Theorem `\label{thm:connect}`.
- `hatG_dmLowerCut`, `hatP_dmClosureCut`, `hatH_dmLowerCut`, `hatF_dmClosureCut`:
  Corollary `\label{cor:connect}`.
- `inducedRel`, `IsT3Quadruple`: induced relation $R^*$ (Definition 5.1) and condition `(T3)`.
- `inducedRel_tense_bounds`, `inducedRel_isReflexive_of_isT3Quadruple`,
  `inducedRel_of_timeFrame_eq`: Theorems `\label{th4}`, and `\label{th5}`.
- `ExtTime`, `extPast`, `extFuture`, `extNow`, `extFrame`, `extBar`, `extHat`,
  `extTenseP_eval`, `extTenseF_eval`, `extTenseH_eval`, `extTenseG_eval`, `extFrame_tense_eq`:
  extended time frame and Theorem `\label{othercons}`.

## Source correspondence

- `main.tex`:
  - Section 4 setup: `dmLowerCut`, `dmClosureCut`, `hatG`, `hatP`, `hatH`, `hatF`.
  - Theorem `\label{thm:connect}`: `hatG_dmClosureCut`, `hatP_dmLowerCut`, `hatH_dmClosureCut`,
    `hatF_dmLowerCut`.
  - Corollary `\label{cor:connect}`: `hatG_dmLowerCut`, `hatP_dmClosureCut`, `hatH_dmLowerCut`,
    `hatF_dmClosureCut`.
  - Definition 5.1: `inducedRel`.
  - Theorem `\label{th4}`: `inducedRel_tense_bounds`.
  - Corollary `\label{corth4}`: `IsT3Quadruple`, `inducedRel_isReflexive_of_isT3Quadruple`.
  - Theorem `\label{th5}`: `inducedRel_of_timeFrame_eq`.
  - Section 5 extended construction & Theorem `\label{othercons}`: `ExtTime`, `extPast`,
    `extFuture`, `extNow`, `extFrame`, `extBar`, `extHat`, `extTenseP_eval`, `extTenseF_eval`,
    `extTenseH_eval`, `extTenseG_eval`, `extFrame_tense_eq`.
-/

@[expose] public section

open Set OrderDual

namespace Papers.arxiv_2406_20034

/-! ### Section 4: Tense Operators in the Dedekind–MacNeille Completion -/

section DedekindMacNeilleOperators

section Cuts

variable {α T : Type*} [PartialOrder α]

/-- Lower-cut map $L : \mathcal{P}_+(A^T) \to \mathbf{DM}(\mathbf{A})^T$ sending $C$ and $t$ to
the normal cut with left set $L(\{q(t) \mid q \in C\})$. -/
def dmLowerCut (C : NonemptySet (T → α)) (t : T) : DedekindCut α :=
  (DedekindCut.normalCutOrderIso α).symm
    ⟨lowerBounds (projEval C t : Set α),
      Order.isNormalCut_iff_exists_lowerBounds.mpr ⟨_, rfl⟩⟩

/-- Closure-cut map $LU : \mathcal{P}_+(A^T) \to \mathbf{DM}(\mathbf{A})^T$ sending $C$ and $t$
to the normal cut with left set $LU(\{q(t) \mid q \in C\})$. -/
def dmClosureCut (C : NonemptySet (T → α)) (t : T) : DedekindCut α :=
  (DedekindCut.normalCutOrderIso α).symm
    ⟨lowerBounds (upperBounds (projEval C t : Set α)),
      Order.isNormalCut_dmClosure _⟩

/-- Left set of `dmLowerCut C t`. -/
@[simp, grind =]
lemma left_dmLowerCut (C : NonemptySet (T → α)) (t : T) :
    (dmLowerCut C t).left = lowerBounds (projEval C t : Set α) := rfl

/-- Left set of `dmClosureCut C t`. -/
@[simp, grind =]
lemma left_dmClosureCut (C : NonemptySet (T → α)) (t : T) :
    (dmClosureCut C t).left = lowerBounds (upperBounds (projEval C t : Set α)) := rfl

end Cuts

section CompleteLatticeOperators

variable {L T : Type*} [CompleteLattice L]

/-- Complete-lattice future universal operator
$\widehat{G}(p)(s) = \bigwedge_{\mathbf{L}} \{p(t) \mid s \mathrel{R} t\}$. -/
def hatG (F : TimeFrame T) (p : T → L) (s : T) : L :=
  sInf {x : L | ∃ t : T, F.rel s t ∧ p t = x}

/-- Complete-lattice past existential operator
$\widehat{P}(p)(s) = \bigvee_{\mathbf{L}} \{p(t) \mid t \mathrel{R} s\}$. -/
def hatP (F : TimeFrame T) (p : T → L) (s : T) : L :=
  sSup {x : L | ∃ t : T, F.rel t s ∧ p t = x}

/-- Complete-lattice past universal operator
$\widehat{H}(p)(s) = \bigwedge_{\mathbf{L}} \{p(t) \mid t \mathrel{R} s\}$. -/
def hatH (F : TimeFrame T) (p : T → L) (s : T) : L :=
  sInf {x : L | ∃ t : T, F.rel t s ∧ p t = x}

/-- Complete-lattice future existential operator
$\widehat{F}(p)(s) = \bigvee_{\mathbf{L}} \{p(t) \mid s \mathrel{R} t\}$. -/
def hatF (F : TimeFrame T) (p : T → L) (s : T) : L :=
  sSup {x : L | ∃ t : T, F.rel s t ∧ p t = x}

/-- Definitional unfolding of `hatG`. -/
lemma hatG_def (F : TimeFrame T) :
    hatG (L := L) F = fun p s ↦ sInf {x : L | ∃ t : T, F.rel s t ∧ p t = x} := rfl

/-- Definitional unfolding of `hatP`. -/
lemma hatP_def (F : TimeFrame T) :
    hatP (L := L) F = fun p s ↦ sSup {x : L | ∃ t : T, F.rel t s ∧ p t = x} := rfl

/-- Definitional unfolding of `hatH`. -/
lemma hatH_def (F : TimeFrame T) :
    hatH (L := L) F = fun p s ↦ sInf {x : L | ∃ t : T, F.rel t s ∧ p t = x} := rfl

/-- Definitional unfolding of `hatF`. -/
lemma hatF_def (F : TimeFrame T) :
    hatF (L := L) F = fun p s ↦ sSup {x : L | ∃ t : T, F.rel s t ∧ p t = x} := rfl

/-- Evaluation of `hatG`. -/
@[simp, grind =]
lemma hatG_apply (F : TimeFrame T) (p : T → L) (s : T) :
    hatG F p s = sInf {x : L | ∃ t : T, F.rel s t ∧ p t = x} := rfl

/-- Evaluation of `hatP`. -/
@[simp, grind =]
lemma hatP_apply (F : TimeFrame T) (p : T → L) (s : T) :
    hatP F p s = sSup {x : L | ∃ t : T, F.rel t s ∧ p t = x} := rfl

/-- Evaluation of `hatH`. -/
@[simp, grind =]
lemma hatH_apply (F : TimeFrame T) (p : T → L) (s : T) :
    hatH F p s = sInf {x : L | ∃ t : T, F.rel t s ∧ p t = x} := rfl

/-- Evaluation of `hatF`. -/
@[simp, grind =]
lemma hatF_apply (F : TimeFrame T) (p : T → L) (s : T) :
    hatF F p s = sSup {x : L | ∃ t : T, F.rel s t ∧ p t = x} := rfl

end CompleteLatticeOperators

section CutLatticeFormulas

variable {α T : Type*} [PartialOrder α]

/-- Left set of an infimum in `DedekindCut α` is the intersection of left sets. -/
private lemma left_sInf_dedekindCut (S : Set (DedekindCut α)) :
    (sInf S).left = ⋂ c ∈ S, c.left := rfl

/-- Left set of a supremum in `DedekindCut α` is the Dedekind–MacNeille closure of the union of
left sets. -/
private lemma left_sSup_dedekindCut (S : Set (DedekindCut α)) :
    (sSup S).left = lowerBounds (upperBounds (⋃ c ∈ S, c.left)) := by
  refine Set.Subset.antisymm ?_ ?_
  · let B : DedekindCut α :=
      (DedekindCut.normalCutOrderIso α).symm
        ⟨lowerBounds (upperBounds (⋃ c ∈ S, c.left)), Order.isNormalCut_dmClosure _⟩
    have hle : sSup S ≤ B := sSup_le fun c hc ↦
      DedekindCut.left_subset_left_iff.mp <|
        (Set.subset_iUnion₂ (s := fun c _ ↦ c.left) c hc).trans (subset_lowerBounds_upperBounds _)
    exact DedekindCut.left_subset_left_iff.mpr hle
  · have hsub : (⋃ c ∈ S, c.left) ⊆ (sSup S).left :=
      Set.iUnion₂_subset fun c hc ↦ DedekindCut.left_subset_left_iff.mpr (le_sSup hc)
    have hnorm : lowerBounds (upperBounds (sSup S).left) = (sSup S).left :=
      (sSup S).isNormalCut_left
    exact hnorm ▸ lowerBounds_mono_set (upperBounds_mono_set hsub)

/-- Left set of `hatG F p s` in `DedekindCut α`. -/
lemma left_hatG_apply (F : TimeFrame T) (p : T → DedekindCut α) (s : T) :
    (hatG F p s).left = ⋂ t, ⋂ (_ : F.rel s t), (p t).left := by
  rw [hatG_apply, left_sInf_dedekindCut]
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  exact ⟨fun h t hst ↦ h (p t) ⟨t, hst, rfl⟩, by rintro h _ ⟨t, hst, rfl⟩; exact h t hst⟩

/-- Left set of `hatH F p s` in `DedekindCut α`. -/
lemma left_hatH_apply (F : TimeFrame T) (p : T → DedekindCut α) (s : T) :
    (hatH F p s).left = ⋂ t, ⋂ (_ : F.rel t s), (p t).left :=
  left_hatG_apply F.dual p s

/-- Left set of `hatP F p s` in `DedekindCut α`. -/
lemma left_hatP_apply (F : TimeFrame T) (p : T → DedekindCut α) (s : T) :
    (hatP F p s).left = lowerBounds (upperBounds (⋃ t, ⋃ (_ : F.rel t s), (p t).left)) := by
  rw [hatP_apply, left_sSup_dedekindCut]
  have hunion :
      (⋃ c ∈ {x : DedekindCut α | ∃ t : T, F.rel t s ∧ p t = x}, c.left) =
        (⋃ t, ⋃ (_ : F.rel t s), (p t).left) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨by rintro ⟨_, ⟨t, hts, rfl⟩, hx⟩; exact ⟨t, hts, hx⟩,
      fun ⟨t, hts, hx⟩ ↦ ⟨p t, ⟨t, hts, rfl⟩, hx⟩⟩
  rw [hunion]

/-- Left set of `hatF F p s` in `DedekindCut α`. -/
lemma left_hatF_apply (F : TimeFrame T) (p : T → DedekindCut α) (s : T) :
    (hatF F p s).left = lowerBounds (upperBounds (⋃ t, ⋃ (_ : F.rel s t), (p t).left)) :=
  left_hatP_apply F.dual p s

end CutLatticeFormulas

section ConnectTheorems

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Coordinate projection of `L(C)` at `t` equals `lowerBounds (projEval C t)`. -/
lemma coe_projEval_lowerBoundsNonempty (C : NonemptySet (T → α)) (t : T) :
    (projEval (NonemptySet.lowerBoundsNonempty (C : Set (T → α))) t : Set α) =
      lowerBounds (projEval C t : Set α) := by
  classical
  ext a
  simp only [coe_projEval, mem_image, SetLike.mem_coe, mem_lowerBounds]
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    exact hq hp t
  · refine ⟨Function.update (fun _ ↦ (⊥ : α)) t a, fun p hp r ↦ ?_, Function.update_self ..⟩
    by_cases hrt : r = t
    · subst hrt
      simpa using ha (p r) ⟨p, hp, rfl⟩
    · simp [hrt]

/-- Coordinate projection of `U(C)` at `t` equals `upperBounds (projEval C t)`. -/
lemma coe_projEval_upperBoundsNonempty (C : NonemptySet (T → α)) (t : T) :
    (projEval (NonemptySet.upperBoundsNonempty (C : Set (T → α))) t : Set α) =
      upperBounds (projEval C t : Set α) := by
  classical
  ext a
  simp only [coe_projEval, mem_image, SetLike.mem_coe, mem_upperBounds]
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    exact hq hp t
  · refine ⟨Function.update (fun _ ↦ (⊤ : α)) t a, fun p hp r ↦ ?_, Function.update_self ..⟩
    by_cases hrt : r = t
    · subst hrt
      simpa using ha (p r) ⟨p, hp, rfl⟩
    · simp [hrt]

/-- Past values of `L(C)` at `s` equal the union of `lowerBounds (projEval C t)` for `t R s`. -/
lemma pastValues_lowerBoundsNonempty (F : TimeFrame T) (C : NonemptySet (T → α)) (s : T) :
    pastValues F (NonemptySet.lowerBoundsNonempty (C : Set (T → α))) s =
      ⋃ t, ⋃ (_ : F.rel t s), lowerBounds (projEval C t : Set α) := by
  ext a
  simp only [mem_pastValues_iff, mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, t, hts, rfl⟩
    refine ⟨t, hts, ?_⟩
    rw [← coe_projEval_lowerBoundsNonempty]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨t, hts, ha⟩
    rw [← coe_projEval_lowerBoundsNonempty] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    exact ⟨q, hq, t, hts, rfl⟩

/-- Future values of `U(C)` at `s` equal the union of `upperBounds (projEval C t)` for `s R t`. -/
lemma futureValues_upperBoundsNonempty (F : TimeFrame T) (C : NonemptySet (T → α)) (s : T) :
    futureValues F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s =
      ⋃ t, ⋃ (_ : F.rel s t), upperBounds (projEval C t : Set α) := by
  ext a
  simp only [mem_futureValues_iff, mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, t, hst, rfl⟩
    refine ⟨t, hst, ?_⟩
    rw [← coe_projEval_upperBoundsNonempty]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨t, hst, ha⟩
    rw [← coe_projEval_upperBoundsNonempty] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    exact ⟨q, hq, t, hst, rfl⟩

/-- Bounded-poset extension of `IsMLUBComplete.lowerBounds_minimals_upperBounds` to arbitrary
(possibly empty) subsets `M : Set α`. -/
lemma lowerBounds_minimals_upperBounds_of_bounded (hA : IsMLUBComplete α) (M : Set α) :
    lowerBounds {y | Minimal (· ∈ upperBounds M) y} = lowerBounds (upperBounds M) := by
  by_cases hM : M.Nonempty
  · exact hA.lowerBounds_minimals_upperBounds hM
  · rw [Set.not_nonempty_iff_eq_empty] at hM
    subst hM
    rw [upperBounds_empty]
    have hmin : {y : α | Minimal (· ∈ (Set.univ : Set α)) y} = {⊥} := by
      ext y
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hy ↦ le_antisymm (hy.2 (Set.mem_univ ⊥) bot_le) bot_le,
        by rintro rfl; exact ⟨Set.mem_univ ⊥, fun _ _ h ↦ le_antisymm h bot_le ▸ le_rfl⟩⟩
    rw [hmin]
    ext x
    simp

/-- Bounded-poset extension of `IsMLUBComplete.upperBounds_maximals_lowerBounds` to arbitrary
(possibly empty) subsets `M : Set α`. -/
lemma upperBounds_maximals_lowerBounds_of_bounded (hA : IsMLUBComplete α) (M : Set α) :
    upperBounds {y | Maximal (· ∈ lowerBounds M) y} = upperBounds (lowerBounds M) := by
  by_cases hM : M.Nonempty
  · exact hA.upperBounds_maximals_lowerBounds hM
  · rw [Set.not_nonempty_iff_eq_empty] at hM
    subst hM
    rw [lowerBounds_empty]
    have hmax : {y : α | Maximal (· ∈ (Set.univ : Set α)) y} = {⊤} := by
      ext y
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hy ↦ le_antisymm le_top (hy.2 (Set.mem_univ ⊤) le_top),
        by rintro rfl; exact ⟨Set.mem_univ ⊤, fun _ _ h ↦ le_antisymm le_top h ▸ le_rfl⟩⟩
    rw [hmax]
    ext x
    simp

/-- Theorem `\label{thm:connect}` (i):
$\Max \widehat{G}(LU(C))(s) = G(U(C))(s) = G(\Min U(C))(s)$. -/
theorem hatG_dmClosureCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) (s : T) :
    {x : α | Maximal (· ∈ (hatG F (dmClosureCut C) s).left) x} =
      (tenseG hA F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s : Set α) ∧
    (tenseG hA F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s : Set α) =
      (tenseG hA F (NonemptySet.minimalsUpperBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (C : Set (T → α))) s : Set α) := by
  have hleft :
      (hatG F (dmClosureCut C) s).left =
        lowerBounds (futureValues F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s) := by
    rw [left_hatG_apply, futureValues_upperBoundsNonempty]
    ext x
    simp only [left_dmClosureCut, mem_iInter, mem_lowerBounds, mem_iUnion, exists_prop]
    exact ⟨by rintro h _ ⟨t, hst, hy⟩; exact h t hst _ hy,
      fun h t hst y hy ↦ h y ⟨t, hst, hy⟩⟩
  refine ⟨?_, congrArg (fun f ↦ (f s : Set α)) (tenseG_upperBounds hA F C)⟩
  rw [hleft, coe_tenseG]

/-- Theorem `\label{thm:connect}` (ii):
$\widehat{P}(L(D))(s) = L(P(L(D))(s)) = L(P(\Max L(D))(s))$. -/
theorem hatP_dmLowerCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) (s : T) :
    (hatP F (dmLowerCut D) s).left =
      lowerBounds (tenseP hA F (NonemptySet.lowerBoundsNonempty (D : Set (T → α))) s : Set α) ∧
    lowerBounds (tenseP hA F (NonemptySet.lowerBoundsNonempty (D : Set (T → α))) s : Set α) =
      lowerBounds (tenseP hA F (NonemptySet.maximalsLowerBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (D : Set (T → α))) s : Set α) := by
  refine ⟨?_, ?_⟩
  · rw [left_hatP_apply, coe_tenseP, lowerBounds_minimals_upperBounds_of_bounded hA,
      pastValues_lowerBoundsNonempty]
    simp only [left_dmLowerCut]
  · rw [tenseP_lowerBounds hA F D]

/-- Theorem `\label{thm:connect}` (iii):
$\Max \widehat{H}(LU(C))(s) = H(U(C))(s) = H(\Min U(C))(s)$. -/
theorem hatH_dmClosureCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) (s : T) :
    {x : α | Maximal (· ∈ (hatH F (dmClosureCut C) s).left) x} =
      (tenseH hA F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s : Set α) ∧
    (tenseH hA F (NonemptySet.upperBoundsNonempty (C : Set (T → α))) s : Set α) =
      (tenseH hA F (NonemptySet.minimalsUpperBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (C : Set (T → α))) s : Set α) :=
  hatG_dmClosureCut hA F.dual C s

/-- Theorem `\label{thm:connect}` (iv):
$\widehat{F}(L(D))(s) = L(F(L(D))(s)) = L(F(\Max L(D))(s))$. -/
theorem hatF_dmLowerCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) (s : T) :
    (hatF F (dmLowerCut D) s).left =
      lowerBounds (tenseF hA F (NonemptySet.lowerBoundsNonempty (D : Set (T → α))) s : Set α) ∧
    lowerBounds (tenseF hA F (NonemptySet.lowerBoundsNonempty (D : Set (T → α))) s : Set α) =
      lowerBounds (tenseF hA F (NonemptySet.maximalsLowerBounds (IsMLUBComplete.pi fun _ ↦ hA)
        (D : Set (T → α))) s : Set α) :=
  hatP_dmLowerCut hA F.dual D s

/-- Helper identity: `dmClosureCut (L(C)) = dmLowerCut C`. -/
lemma dmClosureCut_lowerBoundsNonempty (C : NonemptySet (T → α)) :
    dmClosureCut (NonemptySet.lowerBoundsNonempty (C : Set (T → α))) = dmLowerCut C := by
  funext t
  apply DedekindCut.ext
  rw [left_dmClosureCut, coe_projEval_lowerBoundsNonempty, left_dmLowerCut]
  exact Order.isNormalCut_iff_exists_lowerBounds.mpr ⟨_, rfl⟩

/-- Helper identity: `dmLowerCut (U(D)) = dmClosureCut D`. -/
lemma dmLowerCut_upperBoundsNonempty (D : NonemptySet (T → α)) :
    dmLowerCut (NonemptySet.upperBoundsNonempty (D : Set (T → α))) = dmClosureCut D := by
  funext t
  apply DedekindCut.ext
  rw [left_dmLowerCut, coe_projEval_upperBoundsNonempty, left_dmClosureCut]

/-- Corollary `\label{cor:connect}` (i):
$\widehat{G}(L(C))(s) = LU(G(UL(C))(s)) = LU(G(C)(s))$. -/
theorem hatG_dmLowerCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) (s : T) :
    (hatG F (dmLowerCut C) s).left =
      lowerBounds (upperBounds (tenseG hA F
        (NonemptySet.upperBoundsNonempty (lowerBounds (C : Set (T → α)))) s : Set α)) ∧
    lowerBounds (upperBounds (tenseG hA F
        (NonemptySet.upperBoundsNonempty (lowerBounds (C : Set (T → α)))) s : Set α)) =
      lowerBounds (upperBounds (tenseG hA F C s : Set α)) := by
  have h1 :
      {x : α | Maximal (· ∈ (hatG F (dmLowerCut C) s).left) x} =
        (tenseG hA F
          (NonemptySet.upperBoundsNonempty (lowerBounds (C : Set (T → α)))) s : Set α) := by
    have h0 := (hatG_dmClosureCut hA F
      (NonemptySet.lowerBoundsNonempty (C : Set (T → α))) s).1
    rwa [dmClosureCut_lowerBoundsNonempty] at h0
  refine ⟨?_, ?_⟩
  · rw [← h1]
    have hright : (hatG F (dmLowerCut C) s).left = lowerBounds (hatG F (dmLowerCut C) s).right :=
      (hatG F (dmLowerCut C) s).lowerBounds_right.symm
    rw [hright, upperBounds_maximals_lowerBounds_of_bounded hA,
      (hatG F (dmLowerCut C) s).lowerBounds_right]
    exact (hatG F (dmLowerCut C) s).isNormalCut_left.symm
  · rw [← tenseG_upperBounds_lowerBounds hA F C]

/-- Corollary `\label{cor:connect}` (ii):
$\widehat{P}(LU(D))(s) = L(P(D)(s)) = L(P(LU(D))(s))$. -/
theorem hatP_dmClosureCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) (s : T) :
    (hatP F (dmClosureCut D) s).left =
      lowerBounds (tenseP hA F D s : Set α) ∧
    lowerBounds (tenseP hA F D s : Set α) =
      lowerBounds (tenseP hA F
        (NonemptySet.lowerBoundsNonempty (upperBounds (D : Set (T → α)))) s : Set α) := by
  have h1 :
      (hatP F (dmClosureCut D) s).left =
        lowerBounds (tenseP hA F
          (NonemptySet.lowerBoundsNonempty (upperBounds (D : Set (T → α)))) s : Set α) := by
    have h0 := (hatP_dmLowerCut hA F
      (NonemptySet.upperBoundsNonempty (D : Set (T → α))) s).1
    rwa [dmLowerCut_upperBoundsNonempty] at h0
  refine ⟨?_, ?_⟩
  · rw [h1, ← tenseP_lowerBounds_upperBounds hA F D]
  · rw [← tenseP_lowerBounds_upperBounds hA F D]

/-- Corollary `\label{cor:connect}` (iii):
$\widehat{H}(L(C))(s) = LU(H(UL(C))(s)) = LU(H(C)(s))$. -/
theorem hatH_dmLowerCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) (s : T) :
    (hatH F (dmLowerCut C) s).left =
      lowerBounds (upperBounds (tenseH hA F
        (NonemptySet.upperBoundsNonempty (lowerBounds (C : Set (T → α)))) s : Set α)) ∧
    lowerBounds (upperBounds (tenseH hA F
        (NonemptySet.upperBoundsNonempty (lowerBounds (C : Set (T → α)))) s : Set α)) =
      lowerBounds (upperBounds (tenseH hA F C s : Set α)) :=
  hatG_dmLowerCut hA F.dual C s

/-- Corollary `\label{cor:connect}` (iv):
$\widehat{F}(LU(D))(s) = L(F(D)(s)) = L(F(LU(D))(s))$. -/
theorem hatF_dmClosureCut (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) (s : T) :
    (hatF F (dmClosureCut D) s).left =
      lowerBounds (tenseF hA F D s : Set α) ∧
    lowerBounds (tenseF hA F D s : Set α) =
      lowerBounds (tenseF hA F
        (NonemptySet.lowerBoundsNonempty (upperBounds (D : Set (T → α)))) s : Set α) :=
  hatP_dmClosureCut hA F.dual D s

end ConnectTheorems

end DedekindMacNeilleOperators

/-! ### Section 5: Constructions of a Suitable Preference Relation -/

section InducedRelation

section Def51

variable {α T : Type*} [Preorder α]

/-- Definition 5.1: the binary relation $R^*$ on `T` induced by tense operators `P`, `F`, `H`, `G`,
where $s \mathrel{R^*} t$ holds iff
$H(B)(t) \le B(s) \le P(B)(t)$ and $G(B)(s) \le B(t) \le F(B)(s)$
for all $B \in \mathcal{P}_+(A^T)$. -/
def inducedRel (P F H G : NonemptySet (T → α) → T → NonemptySet α) : TimeFrame T where
  rel s t := ∀ B : NonemptySet (T → α),
    (∀ x ∈ H B t, ∀ p ∈ B, x ≤ p s) ∧
    (∀ p ∈ B, ∀ y ∈ P B t, p s ≤ y) ∧
    (∀ x ∈ G B s, ∀ p ∈ B, x ≤ p t) ∧
    (∀ p ∈ B, ∀ y ∈ F B s, p t ≤ y)

/-- Definitional unfolding of `inducedRel`. -/
lemma inducedRel_def (P F H G : NonemptySet (T → α) → T → NonemptySet α) :
    inducedRel P F H G =
      ⟨fun s t ↦ ∀ B : NonemptySet (T → α),
        (∀ x ∈ H B t, ∀ p ∈ B, x ≤ p s) ∧
        (∀ p ∈ B, ∀ y ∈ P B t, p s ≤ y) ∧
        (∀ x ∈ G B s, ∀ p ∈ B, x ≤ p t) ∧
        (∀ p ∈ B, ∀ y ∈ F B s, p t ≤ y)⟩ := rfl

/-- Characterization of `(inducedRel P F H G).rel s t`. -/
@[simp, grind =]
lemma inducedRel_rel (P F H G : NonemptySet (T → α) → T → NonemptySet α) (s t : T) :
    (inducedRel P F H G).rel s t ↔
      ∀ B : NonemptySet (T → α),
        (∀ x ∈ H B t, ∀ p ∈ B, x ≤ p s) ∧
        (∀ p ∈ B, ∀ y ∈ P B t, p s ≤ y) ∧
        (∀ x ∈ G B s, ∀ p ∈ B, x ≤ p t) ∧
        (∀ p ∈ B, ∀ y ∈ F B s, p t ≤ y) := Iff.rfl

/-- Condition `(T3)` on a quadruple of tense operators `(P, F, H, G)`:
$H(B) \le B \le P(B)$ and $G(B) \le B \le F(B)$ for all $B \in \mathcal{P}_+(A^T)$. -/
def IsT3Quadruple (P F H G : NonemptySet (T → α) → T → NonemptySet α) : Prop :=
  ∀ B : NonemptySet (T → α),
    (funRelAll (H B) (projEval B) ∧ funRelAll (projEval B) (P B)) ∧
    (funRelAll (G B) (projEval B) ∧ funRelAll (projEval B) (F B))

/-- Characterization of `IsT3Quadruple`. -/
@[simp, grind =]
lemma isT3Quadruple_iff (P F H G : NonemptySet (T → α) → T → NonemptySet α) :
    IsT3Quadruple P F H G ↔
      ∀ B : NonemptySet (T → α),
        (funRelAll (H B) (projEval B) ∧ funRelAll (projEval B) (P B)) ∧
        (funRelAll (G B) (projEval B) ∧ funRelAll (projEval B) (F B)) := Iff.rfl

end Def51

section Theorems4And5

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Theorem `\label{th4}`: when the induced relation $R^*$ is serial, the tense operators
$P^*, F^*, H^*, G^*$ induced by $(T, R^*)$ satisfy
$P^* \le_2 P$, $F^* \le_2 F$, $H \le_1 H^*$, and $G \le_1 G^*$. -/
theorem inducedRel_tense_bounds (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (hR : (inducedRel P F H G).IsSerial) (B : NonemptySet (T → α)) :
    funRelSmyth (tenseP hA (inducedRel P F H G) B) (P B) ∧
    funRelSmyth (tenseF hA (inducedRel P F H G) B) (F B) ∧
    funRelHoare (H B) (tenseH hA (inducedRel P F H G) B) ∧
    funRelHoare (G B) (tenseG hA (inducedRel P F H G) B) := by
  refine ⟨fun s y hy ↦ ?_, fun s y hy ↦ ?_, fun s x hx ↦ ?_, fun s x hx ↦ ?_⟩
  · obtain ⟨t₀, ht₀s⟩ := hR.1 s
    obtain ⟨p₀, hp₀⟩ := B.nonempty
    have hnonempty : (pastValues (inducedRel P F H G) B s).Nonempty :=
      ⟨p₀ t₀, p₀, hp₀, t₀, ht₀s, rfl⟩
    have hy_ub : y ∈ upperBounds (pastValues (inducedRel P F H G) B s) := by
      rintro _ ⟨p, hp, t, hts, rfl⟩
      exact (hts B).2.1 p hp y hy
    obtain ⟨x, hx, hxy⟩ := hA.1 _ hnonempty y hy_ub
    exact ⟨x, hx, hxy⟩
  · obtain ⟨t₀, hst₀⟩ := hR.2 s
    obtain ⟨p₀, hp₀⟩ := B.nonempty
    have hnonempty : (futureValues (inducedRel P F H G) B s).Nonempty :=
      ⟨p₀ t₀, p₀, hp₀, t₀, hst₀, rfl⟩
    have hy_ub : y ∈ upperBounds (futureValues (inducedRel P F H G) B s) := by
      rintro _ ⟨p, hp, t, hst, rfl⟩
      exact (hst B).2.2.2 p hp y hy
    obtain ⟨x, hx, hxy⟩ := hA.1 _ hnonempty y hy_ub
    exact ⟨x, hx, hxy⟩
  · obtain ⟨t₀, ht₀s⟩ := hR.1 s
    obtain ⟨p₀, hp₀⟩ := B.nonempty
    have hnonempty : (pastValues (inducedRel P F H G) B s).Nonempty :=
      ⟨p₀ t₀, p₀, hp₀, t₀, ht₀s, rfl⟩
    have hx_lb : x ∈ lowerBounds (pastValues (inducedRel P F H G) B s) := by
      rintro _ ⟨p, hp, t, hts, rfl⟩
      exact (hts B).1 x hx p hp
    obtain ⟨y, hy, hxy⟩ := hA.2 _ hnonempty x hx_lb
    exact ⟨y, hy, hxy⟩
  · obtain ⟨t₀, hst₀⟩ := hR.2 s
    obtain ⟨p₀, hp₀⟩ := B.nonempty
    have hnonempty : (futureValues (inducedRel P F H G) B s).Nonempty :=
      ⟨p₀ t₀, p₀, hp₀, t₀, hst₀, rfl⟩
    have hx_lb : x ∈ lowerBounds (futureValues (inducedRel P F H G) B s) := by
      rintro _ ⟨p, hp, t, hst, rfl⟩
      exact (hst B).2.2.1 x hx p hp
    obtain ⟨y, hy, hxy⟩ := hA.2 _ hnonempty x hx_lb
    exact ⟨y, hy, hxy⟩

/-- Corollary `\label{corth4}`: if `(P, F, H, G)` satisfies `(T3)`, then the induced relation $R^*$
is reflexive and $P^* \le_2 P$, $F^* \le_2 F$, $H \le_1 H^*$, and $G \le_1 G^*$. -/
theorem inducedRel_isReflexive_of_isT3Quadruple (hA : IsMLUBComplete α)
    {P F H G : NonemptySet (T → α) → T → NonemptySet α}
    (hT3 : IsT3Quadruple P F H G) :
    (inducedRel P F H G).IsReflexive ∧
      ∀ B : NonemptySet (T → α),
        funRelSmyth (tenseP hA (inducedRel P F H G) B) (P B) ∧
        funRelSmyth (tenseF hA (inducedRel P F H G) B) (F B) ∧
        funRelHoare (H B) (tenseH hA (inducedRel P F H G) B) ∧
        funRelHoare (G B) (tenseG hA (inducedRel P F H G) B) := by
  have hrefl : (inducedRel P F H G).IsReflexive := by
    intro s B
    obtain ⟨⟨hH, hP⟩, ⟨hG, hF⟩⟩ := hT3 B
    exact ⟨fun x hx p hp ↦ hH s x hx (p s) ⟨p, hp, rfl⟩,
      fun p hp y hy ↦ hP s (p s) ⟨p, hp, rfl⟩ y hy,
      fun x hx p hp ↦ hG s x hx (p s) ⟨p, hp, rfl⟩,
      fun p hp y hy ↦ hF s (p s) ⟨p, hp, rfl⟩ y hy⟩
  exact ⟨hrefl, inducedRel_tense_bounds hA P F H G hrefl.isSerial⟩

/-- Theorem `\label{th5}`: when `P`, `F`, `H`, `G` are induced by a serial time frame `(T, R)`,
we have $R \subseteq R^*$ and $P^* = P$, $F^* = F$, $H^* = H$, and $G^* = G$. -/
theorem inducedRel_of_timeFrame_eq (hA : IsMLUBComplete α) {F : TimeFrame T}
    (hF : F.IsSerial) :
    (∀ s t : T, F.rel s t →
      (inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)).rel s t) ∧
    tenseP hA (inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)) =
      tenseP hA F ∧
    tenseF hA (inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)) =
      tenseF hA F ∧
    tenseH hA (inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)) =
      tenseH hA F ∧
    tenseG hA (inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)) =
      tenseG hA F := by
  let Rstar := inducedRel (tenseP hA F) (tenseF hA F) (tenseH hA F) (tenseG hA F)
  have hsub : ∀ s t : T, F.rel s t → Rstar.rel s t := by
    intro s t hst B
    exact ⟨fun x hx p hp ↦ hx.1 ⟨p, hp, s, hst, rfl⟩,
      fun p hp y hy ↦ hy.1 ⟨p, hp, s, hst, rfl⟩,
      fun x hx p hp ↦ hx.1 ⟨p, hp, t, hst, rfl⟩,
      fun p hp y hy ↦ hy.1 ⟨p, hp, t, hst, rfl⟩⟩
  have hRstar : Rstar.IsSerial :=
    ⟨fun s ↦ let ⟨r, hrs⟩ := hF.1 s; ⟨r, hsub r s hrs⟩,
     fun s ↦ let ⟨t, hst⟩ := hF.2 s; ⟨t, hsub s t hst⟩⟩
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · funext B s
    apply SetLike.coe_injective
    refine IsAntichain.eq_of_equivSmyth (isAntichain_tenseP hA Rstar B s)
      (isAntichain_tenseP hA F B s)
      ⟨(inducedRel_tense_bounds hA _ _ _ _ hRstar B).1 s,
       relSmyth_minimalsUpperBounds_of_subset hA ?_⟩
    rintro y hy _ ⟨q, hq, t, hts, rfl⟩
    exact hy ⟨q, hq, t, hsub t s hts, rfl⟩
  · funext B s
    apply SetLike.coe_injective
    refine IsAntichain.eq_of_equivSmyth (isAntichain_tenseF hA Rstar B s)
      (isAntichain_tenseF hA F B s)
      ⟨(inducedRel_tense_bounds hA _ _ _ _ hRstar B).2.1 s,
       relSmyth_minimalsUpperBounds_of_subset hA ?_⟩
    rintro y hy _ ⟨q, hq, t, hst, rfl⟩
    exact hy ⟨q, hq, t, hsub s t hst, rfl⟩
  · funext B s
    apply SetLike.coe_injective
    refine IsAntichain.eq_of_equivHoare (isAntichain_tenseH hA Rstar B s)
      (isAntichain_tenseH hA F B s)
      ⟨relHoare_maximalsLowerBounds_of_subset hA ?_,
       (inducedRel_tense_bounds hA _ _ _ _ hRstar B).2.2.1 s⟩
    rintro x hx _ ⟨q, hq, t, hts, rfl⟩
    exact hx ⟨q, hq, t, hsub t s hts, rfl⟩
  · funext B s
    apply SetLike.coe_injective
    refine IsAntichain.eq_of_equivHoare (isAntichain_tenseG hA Rstar B s)
      (isAntichain_tenseG hA F B s)
      ⟨relHoare_maximalsLowerBounds_of_subset hA ?_,
       (inducedRel_tense_bounds hA _ _ _ _ hRstar B).2.2.2 s⟩
    rintro x hx _ ⟨q, hq, t, hst, rfl⟩
    exact hx ⟨q, hq, t, hsub s t hst, rfl⟩

end Theorems4And5

/-! ### Extended Time Frame Construction -/

section ExtendedTimeFrame

/-- Extended time set $\bar{T} := (T \times \{1\}) \cup T \cup (T \times \{2\})$ with past copies
`extPast t`, present instants `extNow t`, and future copies `extFuture t`. -/
abbrev ExtTime (T : Type*) := (T ⊕ T) ⊕ T

/-- Past-extended instant $(t, 1) \in \bar{T}$. -/
def extPast {T : Type*} (t : T) : ExtTime T := Sum.inl (Sum.inl t)

/-- Future-extended instant $(t, 2) \in \bar{T}$. -/
def extFuture {T : Type*} (t : T) : ExtTime T := Sum.inl (Sum.inr t)

/-- Original instant $t \in \bar{T}$. -/
def extNow {T : Type*} (t : T) : ExtTime T := Sum.inr t

@[simp, grind =]
lemma extPast_inj {T : Type*} {s t : T} : extPast s = extPast t ↔ s = t := by
  simp [extPast]

@[simp, grind =]
lemma extFuture_inj {T : Type*} {s t : T} : extFuture s = extFuture t ↔ s = t := by
  simp [extFuture]

@[simp, grind =]
lemma extNow_inj {T : Type*} {s t : T} : extNow s = extNow t ↔ s = t := by
  simp [extNow]

@[simp]
lemma extPast_ne_extFuture {T : Type*} (s t : T) : extPast s ≠ extFuture t := by
  simp [extPast, extFuture]

@[simp]
lemma extFuture_ne_extPast {T : Type*} (s t : T) : extFuture s ≠ extPast t := by
  simp [extPast, extFuture]

@[simp]
lemma extPast_ne_extNow {T : Type*} (s t : T) : extPast s ≠ extNow t := by
  simp [extPast, extNow]

@[simp]
lemma extNow_ne_extPast {T : Type*} (s t : T) : extNow s ≠ extPast t := by
  simp [extPast, extNow]

@[simp]
lemma extFuture_ne_extNow {T : Type*} (s t : T) : extFuture s ≠ extNow t := by
  simp [extFuture, extNow]

@[simp]
lemma extNow_ne_extFuture {T : Type*} (s t : T) : extNow s ≠ extFuture t := by
  simp [extFuture, extNow]

section ExtFrameDef

variable {α T : Type*} [Preorder α]

/-- Extended time frame $(\bar{T}, \bar{R})$ where
$\bar{R} := \{((t,1),t) \mid t \in T\} \cup R^* \cup \{(t,(t,2)) \mid t \in T\}$. -/
def extFrame (P F H G : NonemptySet (T → α) → T → NonemptySet α) :
    TimeFrame (ExtTime T) where
  rel u v :=
    (∃ t : T, u = extPast t ∧ v = extNow t) ∨
    (∃ s t : T, u = extNow s ∧ v = extNow t ∧ (inducedRel P F H G).rel s t) ∨
    (∃ t : T, u = extNow t ∧ v = extFuture t)

/-- Characterization of predecessors of `extNow s` in `extFrame`. -/
@[simp, grind =]
lemma extFrame_rel_extNow_iff (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (u : ExtTime T) (s : T) :
    (extFrame P F H G).rel u (extNow s) ↔
      u = extPast s ∨ ∃ t : T, u = extNow t ∧ (inducedRel P F H G).rel t s := by
  simp only [extFrame, extNow_inj, extNow_ne_extFuture, and_false, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro (⟨t, rfl, rfl⟩ | ⟨t, s', rfl, rfl, hts⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl, hts⟩
  · rintro (rfl | ⟨t, rfl, hts⟩)
    · exact Or.inl ⟨s, rfl, rfl⟩
    · exact Or.inr ⟨t, s, rfl, rfl, hts⟩

/-- Characterization of successors of `extNow s` in `extFrame`. -/
@[simp, grind =]
lemma extFrame_extNow_rel_iff (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (s : T) (v : ExtTime T) :
    (extFrame P F H G).rel (extNow s) v ↔
      (∃ t : T, v = extNow t ∧ (inducedRel P F H G).rel s t) ∨ v = extFuture s := by
  simp only [extFrame, extNow_ne_extPast, false_and, exists_false, false_or, extNow_inj]
  refine ⟨?_, ?_⟩
  · rintro (⟨s', t, rfl, rfl, hst⟩ | ⟨t, rfl, rfl⟩)
    · exact Or.inl ⟨t, rfl, hst⟩
    · exact Or.inr rfl
  · rintro (⟨t, rfl, hst⟩ | rfl)
    · exact Or.inl ⟨s, t, rfl, rfl, hst⟩
    · exact Or.inr ⟨s, rfl, rfl⟩

end ExtFrameDef

section ExtConstruction

variable {α T : Type*} [PartialOrder α] [BoundedOrder α]

/-- Extended proposition family $\bar{B} \in \mathcal{P}_+(A^{\bar{T}})$ where
$\bar{B}((t,1)) = \Max L(P(B)(t))$, $\bar{B}|_T = B$, and
$\bar{B}((t,2)) = \Max L(F(B)(t))$. -/
noncomputable def extBar (hA : IsMLUBComplete α)
    (P F : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) : NonemptySet (ExtTime T → α) where
  carrier := {q : ExtTime T → α |
    (∃ p ∈ B, ∀ t : T, q (extNow t) = p t) ∧
    (∀ t : T, q (extPast t) ∈ NonemptySet.maximalsLowerBounds hA (P B t)) ∧
    (∀ t : T, q (extFuture t) ∈ NonemptySet.maximalsLowerBounds hA (F B t))}
  nonempty' := by
    let q₀ : ExtTime T → α
      | Sum.inl (Sum.inl t) => (NonemptySet.maximalsLowerBounds hA (P B t)).nonempty.choose
      | Sum.inl (Sum.inr t) => (NonemptySet.maximalsLowerBounds hA (F B t)).nonempty.choose
      | Sum.inr t => B.nonempty.choose t
    exact ⟨q₀, ⟨⟨B.nonempty.choose, B.nonempty.choose_spec, fun _ ↦ rfl⟩,
      fun t ↦ (NonemptySet.maximalsLowerBounds hA (P B t)).nonempty.choose_spec,
      fun t ↦ (NonemptySet.maximalsLowerBounds hA (F B t)).nonempty.choose_spec⟩⟩

/-- Extended proposition family $\hat{B} \in \mathcal{P}_+(A^{\bar{T}})$ where
$\hat{B}((t,1)) = \Min U(H(B)(t))$, $\hat{B}|_T = B$, and
$\hat{B}((t,2)) = \Min U(G(B)(t))$. -/
noncomputable def extHat (hA : IsMLUBComplete α)
    (H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) : NonemptySet (ExtTime T → α) where
  carrier := {q : ExtTime T → α |
    (∃ p ∈ B, ∀ t : T, q (extNow t) = p t) ∧
    (∀ t : T, q (extPast t) ∈ NonemptySet.minimalsUpperBounds hA (H B t)) ∧
    (∀ t : T, q (extFuture t) ∈ NonemptySet.minimalsUpperBounds hA (G B t))}
  nonempty' := by
    let q₀ : ExtTime T → α
      | Sum.inl (Sum.inl t) => (NonemptySet.minimalsUpperBounds hA (H B t)).nonempty.choose
      | Sum.inl (Sum.inr t) => (NonemptySet.minimalsUpperBounds hA (G B t)).nonempty.choose
      | Sum.inr t => B.nonempty.choose t
    exact ⟨q₀, ⟨⟨B.nonempty.choose, B.nonempty.choose_spec, fun _ ↦ rfl⟩,
      fun t ↦ (NonemptySet.minimalsUpperBounds hA (H B t)).nonempty.choose_spec,
      fun t ↦ (NonemptySet.minimalsUpperBounds hA (G B t)).nonempty.choose_spec⟩⟩

/-- Membership in `extBar`. -/
@[simp, grind =]
lemma mem_extBar_iff (hA : IsMLUBComplete α)
    (P F : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (q : ExtTime T → α) :
    q ∈ extBar hA P F B ↔
      (∃ p ∈ B, ∀ t : T, q (extNow t) = p t) ∧
      (∀ t : T, q (extPast t) ∈ NonemptySet.maximalsLowerBounds hA (P B t)) ∧
      (∀ t : T, q (extFuture t) ∈ NonemptySet.maximalsLowerBounds hA (F B t)) := Iff.rfl

/-- Membership in `extHat`. -/
@[simp, grind =]
lemma mem_extHat_iff (hA : IsMLUBComplete α)
    (H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (q : ExtTime T → α) :
    q ∈ extHat hA H G B ↔
      (∃ p ∈ B, ∀ t : T, q (extNow t) = p t) ∧
      (∀ t : T, q (extPast t) ∈ NonemptySet.minimalsUpperBounds hA (H B t)) ∧
      (∀ t : T, q (extFuture t) ∈ NonemptySet.minimalsUpperBounds hA (G B t)) := Iff.rfl

/-- Evaluation of `extBar` at `extPast s` yields `Max L(P(B)(s))`. -/
lemma image_extPast_extBar (hA : IsMLUBComplete α)
    (P F : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (fun q : ExtTime T → α ↦ q (extPast s)) '' (extBar hA P F B : Set (ExtTime T → α)) =
      (NonemptySet.maximalsLowerBounds hA (P B s) : Set α) := by
  classical
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extBar_iff]
  refine ⟨by rintro ⟨q, ⟨_, hpast, _⟩, rfl⟩; exact hpast s, fun ha ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := (extBar hA P F B).nonempty
  rw [SetLike.mem_coe, mem_extBar_iff] at hq₀
  refine ⟨Function.update q₀ (extPast s) a, ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩, Function.update_self ..⟩
  · obtain ⟨p, hp, hnow⟩ := hq₀.1
    refine ⟨p, hp, fun t ↦ ?_⟩
    rw [Function.update_of_ne (extNow_ne_extPast t s), hnow t]
  · by_cases hts : t = s
    · subst hts
      simpa using ha
    · rw [Function.update_of_ne (extPast_inj.not.mpr hts)]
      exact hq₀.2.1 t
  · rw [Function.update_of_ne (extFuture_ne_extPast t s)]
    exact hq₀.2.2 t

/-- Evaluation of `extBar` at `extFuture s` yields `Max L(F(B)(s))`. -/
lemma image_extFuture_extBar (hA : IsMLUBComplete α)
    (P F : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (fun q : ExtTime T → α ↦ q (extFuture s)) '' (extBar hA P F B : Set (ExtTime T → α)) =
      (NonemptySet.maximalsLowerBounds hA (F B s) : Set α) := by
  classical
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extBar_iff]
  refine ⟨by rintro ⟨q, ⟨_, _, hfut⟩, rfl⟩; exact hfut s, fun ha ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := (extBar hA P F B).nonempty
  rw [SetLike.mem_coe, mem_extBar_iff] at hq₀
  refine ⟨Function.update q₀ (extFuture s) a, ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩,
    Function.update_self ..⟩
  · obtain ⟨p, hp, hnow⟩ := hq₀.1
    refine ⟨p, hp, fun t ↦ ?_⟩
    rw [Function.update_of_ne (extNow_ne_extFuture t s), hnow t]
  · rw [Function.update_of_ne (extPast_ne_extFuture t s)]
    exact hq₀.2.1 t
  · by_cases hts : t = s
    · subst hts
      simpa using ha
    · rw [Function.update_of_ne (extFuture_inj.not.mpr hts)]
      exact hq₀.2.2 t

/-- Evaluation of `extBar` at `extNow t` yields `projEval B t`. -/
lemma image_extNow_extBar (hA : IsMLUBComplete α)
    (P F : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (t : T) :
    (fun q : ExtTime T → α ↦ q (extNow t)) '' (extBar hA P F B : Set (ExtTime T → α)) =
      (projEval B t : Set α) := by
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extBar_iff, coe_projEval]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨⟨p, hp, hnow⟩, _, _⟩, rfl⟩
    exact ⟨p, hp, (hnow t).symm⟩
  · rintro ⟨p, hp, rfl⟩
    let q : ExtTime T → α
      | Sum.inl (Sum.inl u) => (NonemptySet.maximalsLowerBounds hA (P B u)).nonempty.choose
      | Sum.inl (Sum.inr u) => (NonemptySet.maximalsLowerBounds hA (F B u)).nonempty.choose
      | Sum.inr u => p u
    exact ⟨q, ⟨⟨p, hp, fun _ ↦ rfl⟩,
      fun u ↦ (NonemptySet.maximalsLowerBounds hA (P B u)).nonempty.choose_spec,
      fun u ↦ (NonemptySet.maximalsLowerBounds hA (F B u)).nonempty.choose_spec⟩, rfl⟩

/-- Evaluation of `extHat` at `extPast s` yields `Min U(H(B)(s))`. -/
lemma image_extPast_extHat (hA : IsMLUBComplete α)
    (H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (fun q : ExtTime T → α ↦ q (extPast s)) '' (extHat hA H G B : Set (ExtTime T → α)) =
      (NonemptySet.minimalsUpperBounds hA (H B s) : Set α) := by
  classical
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extHat_iff]
  refine ⟨by rintro ⟨q, ⟨_, hpast, _⟩, rfl⟩; exact hpast s, fun ha ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := (extHat hA H G B).nonempty
  rw [SetLike.mem_coe, mem_extHat_iff] at hq₀
  refine ⟨Function.update q₀ (extPast s) a, ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩, Function.update_self ..⟩
  · obtain ⟨p, hp, hnow⟩ := hq₀.1
    refine ⟨p, hp, fun t ↦ ?_⟩
    rw [Function.update_of_ne (extNow_ne_extPast t s), hnow t]
  · by_cases hts : t = s
    · subst hts
      simpa using ha
    · rw [Function.update_of_ne (extPast_inj.not.mpr hts)]
      exact hq₀.2.1 t
  · rw [Function.update_of_ne (extFuture_ne_extPast t s)]
    exact hq₀.2.2 t

/-- Evaluation of `extHat` at `extFuture s` yields `Min U(G(B)(s))`. -/
lemma image_extFuture_extHat (hA : IsMLUBComplete α)
    (H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (fun q : ExtTime T → α ↦ q (extFuture s)) '' (extHat hA H G B : Set (ExtTime T → α)) =
      (NonemptySet.minimalsUpperBounds hA (G B s) : Set α) := by
  classical
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extHat_iff]
  refine ⟨by rintro ⟨q, ⟨_, _, hfut⟩, rfl⟩; exact hfut s, fun ha ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := (extHat hA H G B).nonempty
  rw [SetLike.mem_coe, mem_extHat_iff] at hq₀
  refine ⟨Function.update q₀ (extFuture s) a, ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩,
    Function.update_self ..⟩
  · obtain ⟨p, hp, hnow⟩ := hq₀.1
    refine ⟨p, hp, fun t ↦ ?_⟩
    rw [Function.update_of_ne (extNow_ne_extFuture t s), hnow t]
  · rw [Function.update_of_ne (extPast_ne_extFuture t s)]
    exact hq₀.2.1 t
  · by_cases hts : t = s
    · subst hts
      simpa using ha
    · rw [Function.update_of_ne (extFuture_inj.not.mpr hts)]
      exact hq₀.2.2 t

/-- Evaluation of `extHat` at `extNow t` yields `projEval B t`. -/
lemma image_extNow_extHat (hA : IsMLUBComplete α)
    (H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (t : T) :
    (fun q : ExtTime T → α ↦ q (extNow t)) '' (extHat hA H G B : Set (ExtTime T → α)) =
      (projEval B t : Set α) := by
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_extHat_iff, coe_projEval]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨⟨p, hp, hnow⟩, _, _⟩, rfl⟩
    exact ⟨p, hp, (hnow t).symm⟩
  · rintro ⟨p, hp, rfl⟩
    let q : ExtTime T → α
      | Sum.inl (Sum.inl u) => (NonemptySet.minimalsUpperBounds hA (H B u)).nonempty.choose
      | Sum.inl (Sum.inr u) => (NonemptySet.minimalsUpperBounds hA (G B u)).nonempty.choose
      | Sum.inr u => p u
    exact ⟨q, ⟨⟨p, hp, fun _ ↦ rfl⟩,
      fun u ↦ (NonemptySet.minimalsUpperBounds hA (H B u)).nonempty.choose_spec,
      fun u ↦ (NonemptySet.minimalsUpperBounds hA (G B u)).nonempty.choose_spec⟩, rfl⟩

/-- Unconditional characterization of $\bar{P}(\bar{B})(s)$ on the extended time frame:
$\bar{P}(\bar{B})(s) = \Min U(L(P(B)(s)))$. -/
theorem extTenseP_eval (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseP hA (extFrame P F H G) (extBar hA P F B) (extNow s) : Set α) =
      {x : α | Minimal (· ∈ upperBounds (lowerBounds (P B s : Set α))) x} := by
  have hU :
      upperBounds (pastValues (extFrame P F H G) (extBar hA P F B) (extNow s)) =
        upperBounds (lowerBounds (P B s : Set α)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      have hu_max : u ∈ upperBounds (NonemptySet.maximalsLowerBounds hA (P B s) : Set α) := by
        rw [← image_extPast_extBar hA P F B s]
        rintro _ ⟨q, hq, rfl⟩
        exact hu ⟨q, hq, extPast s,
          (extFrame_rel_extNow_iff P F H G (extPast s) s).mpr (Or.inl rfl), rfl⟩
      rwa [NonemptySet.coe_maximalsLowerBounds,
        hA.upperBounds_maximals_lowerBounds (P B s).nonempty] at hu_max
    · rintro u hu _ ⟨q, hq, v, hvs, rfl⟩
      rw [extFrame_rel_extNow_iff] at hvs
      rcases hvs with rfl | ⟨t, rfl, hts⟩
      · have hq_past : q (extPast s) ∈ (NonemptySet.maximalsLowerBounds hA (P B s) : Set α) := by
          rw [← image_extPast_extBar hA P F B s]
          exact ⟨q, hq, rfl⟩
        exact hu hq_past.1
      · have hq_now : q (extNow t) ∈ (projEval B t : Set α) := by
          rw [← image_extNow_extBar hA P F B t]
          exact ⟨q, hq, rfl⟩
        obtain ⟨p, hp, hpt⟩ := hq_now
        rw [← hpt]
        exact hu fun y hy ↦ (hts B).2.1 p hp y hy
  simp only [coe_tenseP, hU]

/-- Unconditional characterization of $\bar{F}(\bar{B})(s)$ on the extended time frame:
$\bar{F}(\bar{B})(s) = \Min U(L(F(B)(s)))$. -/
theorem extTenseF_eval (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseF hA (extFrame P F H G) (extBar hA P F B) (extNow s) : Set α) =
      {x : α | Minimal (· ∈ upperBounds (lowerBounds (F B s : Set α))) x} := by
  have hU :
      upperBounds (futureValues (extFrame P F H G) (extBar hA P F B) (extNow s)) =
        upperBounds (lowerBounds (F B s : Set α)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      have hu_max : u ∈ upperBounds (NonemptySet.maximalsLowerBounds hA (F B s) : Set α) := by
        rw [← image_extFuture_extBar hA P F B s]
        rintro _ ⟨q, hq, rfl⟩
        exact hu ⟨q, hq, extFuture s,
          (extFrame_extNow_rel_iff P F H G s (extFuture s)).mpr (Or.inr rfl), rfl⟩
      rwa [NonemptySet.coe_maximalsLowerBounds,
        hA.upperBounds_maximals_lowerBounds (F B s).nonempty] at hu_max
    · rintro u hu _ ⟨q, hq, v, hsv, rfl⟩
      rw [extFrame_extNow_rel_iff] at hsv
      rcases hsv with ⟨t, rfl, hst⟩ | rfl
      · have hq_now : q (extNow t) ∈ (projEval B t : Set α) := by
          rw [← image_extNow_extBar hA P F B t]
          exact ⟨q, hq, rfl⟩
        obtain ⟨p, hp, hpt⟩ := hq_now
        rw [← hpt]
        exact hu fun y hy ↦ (hst B).2.2.2 p hp y hy
      · have hq_fut : q (extFuture s) ∈ (NonemptySet.maximalsLowerBounds hA (F B s) : Set α) := by
          rw [← image_extFuture_extBar hA P F B s]
          exact ⟨q, hq, rfl⟩
        exact hu hq_fut.1
  simp only [coe_tenseF, hU]

/-- Unconditional characterization of $\bar{H}(\hat{B})(s)$ on the extended time frame:
$\bar{H}(\hat{B})(s) = \Max L(U(H(B)(s)))$. -/
theorem extTenseH_eval (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseH hA (extFrame P F H G) (extHat hA H G B) (extNow s) : Set α) =
      {x : α | Maximal (· ∈ lowerBounds (upperBounds (H B s : Set α))) x} := by
  have hL :
      lowerBounds (pastValues (extFrame P F H G) (extHat hA H G B) (extNow s)) =
        lowerBounds (upperBounds (H B s : Set α)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro l hl
      have hl_min : l ∈ lowerBounds (NonemptySet.minimalsUpperBounds hA (H B s) : Set α) := by
        rw [← image_extPast_extHat hA H G B s]
        rintro _ ⟨q, hq, rfl⟩
        exact hl ⟨q, hq, extPast s,
          (extFrame_rel_extNow_iff P F H G (extPast s) s).mpr (Or.inl rfl), rfl⟩
      rwa [NonemptySet.coe_minimalsUpperBounds,
        hA.lowerBounds_minimals_upperBounds (H B s).nonempty] at hl_min
    · rintro l hl _ ⟨q, hq, v, hvs, rfl⟩
      rw [extFrame_rel_extNow_iff] at hvs
      rcases hvs with rfl | ⟨t, rfl, hts⟩
      · have hq_past : q (extPast s) ∈ (NonemptySet.minimalsUpperBounds hA (H B s) : Set α) := by
          rw [← image_extPast_extHat hA H G B s]
          exact ⟨q, hq, rfl⟩
        exact hl hq_past.1
      · have hq_now : q (extNow t) ∈ (projEval B t : Set α) := by
          rw [← image_extNow_extHat hA H G B t]
          exact ⟨q, hq, rfl⟩
        obtain ⟨p, hp, hpt⟩ := hq_now
        rw [← hpt]
        exact hl fun y hy ↦ (hts B).1 y hy p hp
  simp only [coe_tenseH, hL]

/-- Unconditional characterization of $\bar{G}(\hat{B})(s)$ on the extended time frame:
$\bar{G}(\hat{B})(s) = \Max L(U(G(B)(s)))$. -/
theorem extTenseG_eval (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T) :
    (tenseG hA (extFrame P F H G) (extHat hA H G B) (extNow s) : Set α) =
      {x : α | Maximal (· ∈ lowerBounds (upperBounds (G B s : Set α))) x} := by
  have hL :
      lowerBounds (futureValues (extFrame P F H G) (extHat hA H G B) (extNow s)) =
        lowerBounds (upperBounds (G B s : Set α)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro l hl
      have hl_min : l ∈ lowerBounds (NonemptySet.minimalsUpperBounds hA (G B s) : Set α) := by
        rw [← image_extFuture_extHat hA H G B s]
        rintro _ ⟨q, hq, rfl⟩
        exact hl ⟨q, hq, extFuture s,
          (extFrame_extNow_rel_iff P F H G s (extFuture s)).mpr (Or.inr rfl), rfl⟩
      rwa [NonemptySet.coe_minimalsUpperBounds,
        hA.lowerBounds_minimals_upperBounds (G B s).nonempty] at hl_min
    · rintro l hl _ ⟨q, hq, v, hsv, rfl⟩
      rw [extFrame_extNow_rel_iff] at hsv
      rcases hsv with ⟨t, rfl, hst⟩ | rfl
      · have hq_now : q (extNow t) ∈ (projEval B t : Set α) := by
          rw [← image_extNow_extHat hA H G B t]
          exact ⟨q, hq, rfl⟩
        obtain ⟨p, hp, hpt⟩ := hq_now
        rw [← hpt]
        exact hl fun y hy ↦ (hst B).2.2.1 y hy p hp
      · have hq_fut : q (extFuture s) ∈ (NonemptySet.minimalsUpperBounds hA (G B s) : Set α) := by
          rw [← image_extFuture_extHat hA H G B s]
          exact ⟨q, hq, rfl⟩
        exact hl hq_fut.1
  simp only [coe_tenseG, hL]

/-- Any set of minimal upper bounds $X = \Min U(S)$ automatically satisfies
$X = \Min U(L(X))$. -/
lemma minimalsUpperBounds_eq_minimals_upperBounds_lowerBounds (hA : IsMLUBComplete α) (S : Set α) :
    (NonemptySet.minimalsUpperBounds hA S : Set α) =
      {x : α | Minimal (· ∈ upperBounds (lowerBounds
        (NonemptySet.minimalsUpperBounds hA S : Set α))) x} := by
  rw [NonemptySet.coe_minimalsUpperBounds, lowerBounds_minimals_upperBounds_of_bounded hA S]
  have hU : upperBounds (lowerBounds (upperBounds S)) = upperBounds S :=
    Set.Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds _))
      (subset_upperBounds_lowerBounds _)
  rw [hU]

/-- Any set of maximal lower bounds $X = \Max L(S)$ automatically satisfies
$X = \Max L(U(X))$. -/
lemma maximalsLowerBounds_eq_maximals_lowerBounds_upperBounds (hA : IsMLUBComplete α) (S : Set α) :
    (NonemptySet.maximalsLowerBounds hA S : Set α) =
      {x : α | Maximal (· ∈ lowerBounds (upperBounds
        (NonemptySet.maximalsLowerBounds hA S : Set α))) x} := by
  rw [NonemptySet.coe_maximalsLowerBounds, upperBounds_maximals_lowerBounds_of_bounded hA S]
  have hL : lowerBounds (upperBounds (lowerBounds S)) = lowerBounds S :=
    Set.Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds _))
      (subset_lowerBounds_upperBounds _)
  rw [hL]

/-- Theorem `\label{othercons}` (sharp repaired form): when $P(B)(s) = \Min U(L(P(B)(s)))$
and analogously for $F, H, G$, the extended tense operators restrict on $T$ to
$\bar{P}(\bar{B})(s) = P(B)(s)$, $\bar{F}(\bar{B})(s) = F(B)(s)$,
$\bar{H}(\hat{B})(s) = H(B)(s)$, and $\bar{G}(\hat{B})(s) = G(B)(s)$. -/
theorem extFrame_tense_eq (hA : IsMLUBComplete α)
    (P F H G : NonemptySet (T → α) → T → NonemptySet α)
    (B : NonemptySet (T → α)) (s : T)
    (hP : (P B s : Set α) =
      {x : α | Minimal (· ∈ upperBounds (lowerBounds (P B s : Set α))) x})
    (hF : (F B s : Set α) =
      {x : α | Minimal (· ∈ upperBounds (lowerBounds (F B s : Set α))) x})
    (hH : (H B s : Set α) =
      {x : α | Maximal (· ∈ lowerBounds (upperBounds (H B s : Set α))) x})
    (hG : (G B s : Set α) =
      {x : α | Maximal (· ∈ lowerBounds (upperBounds (G B s : Set α))) x}) :
    tenseP hA (extFrame P F H G) (extBar hA P F B) (extNow s) = P B s ∧
    tenseF hA (extFrame P F H G) (extBar hA P F B) (extNow s) = F B s ∧
    tenseH hA (extFrame P F H G) (extHat hA H G B) (extNow s) = H B s ∧
    tenseG hA (extFrame P F H G) (extHat hA H G B) (extNow s) = G B s :=
  ⟨SetLike.coe_injective ((extTenseP_eval hA P F H G B s).trans hP.symm),
   SetLike.coe_injective ((extTenseF_eval hA P F H G B s).trans hF.symm),
   SetLike.coe_injective ((extTenseH_eval hA P F H G B s).trans hH.symm),
   SetLike.coe_injective ((extTenseG_eval hA P F H G B s).trans hG.symm)⟩

end ExtConstruction

end ExtendedTimeFrame

end InducedRelation

end Papers.arxiv_2406_20034
