module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The operator
   of relative complementation", arXiv:2409.12291, https://arxiv.org/abs/2409.12291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12291.Defs
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.Antichain
import Mathlib.Data.Set.Card

/-!
# Properties of the Relative Complementation Operator

This module formalizes Section 3 ("Properties of the operator $^{ab}$") of Chajda and Länger
(`arXiv:2409.12291`), establishing the antitone Galois connection properties of $A \mapsto A^{ab}$
on $[a, b]$, the complete lattice and complete ortholattice structure on $\mathrm{Cl}([a, b])$ for
$a < b$, basic properties of $x^{ab}$ including Dedekind's $\mathbf{N}_5$ antichain criterion
(Proposition 3.1) and the modular interval corollary (Corollary 3.2), fixed points of
$x \mapsto (x^{ab})^{ab}$ on finite intervals (Proposition 3.3), and order-theoretic relations
between $x^{ab}$ and lattice operations (Theorem 3.4).

## Main declarations

- `Papers.arxiv_2409_12291.subset_relComplSet_relComplSet`,
  `Papers.arxiv_2409_12291.relComplSet_anti`,
  `Papers.arxiv_2409_12291.relComplSet_relComplSet_relComplSet`,
  `Papers.arxiv_2409_12291.subset_relComplSet_iff`,
  `Papers.arxiv_2409_12291.nonempty_relComplSet_relComplSet`,
  `Papers.arxiv_2409_12291.isClosedInInterval_iff_exists_relComplSet`: antitone Galois
  connection and closure properties of $A \mapsto A^{ab}$.
- `Papers.arxiv_2409_12291.disjoint_relComplSet_self`,
  `Papers.arxiv_2409_12291.relComplSet_Icc_of_lt`,
  `Papers.arxiv_2409_12291.ClosedIntervalSet.ortho`: complete lattice and complete ortholattice
  structure on $\mathrm{Cl}([a, b])$ when $a < b$.
- `Papers.arxiv_2409_12291.mem_relComplElem_double`,
  `Papers.arxiv_2409_12291.relComplElem_triple`,
  `Papers.arxiv_2409_12291.forall_isAntichain_relComplElem_iff_no_pentagonN5`,
  `Papers.arxiv_2409_12291.ordConnected_relComplElem`,
  `Papers.arxiv_2409_12291.not_forall_relComplElem_double_eq_singleton_of_not_injOn`:
  Proposition 3.1 (i)–(iv).
- `Papers.arxiv_2409_12291.isAntichain_relComplElem_of_isModularLattice`,
  `Papers.arxiv_2409_12291.isAntichain_relComplSet_of_isModularLattice`,
  `Papers.arxiv_2409_12291.isAntichain_relComplElem_double_of_isModularLattice`: Corollary 3.2.
- `Papers.arxiv_2409_12291.exists_relComplElem_double_eq_singleton_of_finite`: Proposition 3.3.
- `Papers.arxiv_2409_12291.RelComplSetSupLeInf`,
  `Papers.arxiv_2409_12291.RelComplAntitoneLeOne`,
  `Papers.arxiv_2409_12291.RelComplSupLeInfSet`,
  `Papers.arxiv_2409_12291.RelComplSetSupSubsetInf`,
  `Papers.arxiv_2409_12291.RelComplSetInfSubsetSup`,
  `Papers.arxiv_2409_12291.RelComplSupEqOneInfSet`,
  `Papers.arxiv_2409_12291.relComplAntitoneLeOne_of_relComplSetSupLeInf`,
  `Papers.arxiv_2409_12291.relComplAntitoneLeOne_iff_relComplSupLeInfSet`,
  `Papers.arxiv_2409_12291.relComplSetSupLeInf_of_relComplSetSupSubsetInf`,
  `Papers.arxiv_2409_12291.relComplSupEqOneInfSet_of_subset`: Theorem 3.4.

## Source correspondence

From `main.tex` (`arXiv:2409.12291`), Section 3 ("Properties of the
operator $^{ab}$", lines 209–301):

- Galois connection & closure properties (lines 215–226): `subset_relComplSet_relComplSet`,
  `relComplSet_anti`, `relComplSet_relComplSet_relComplSet`, `subset_relComplSet_iff`,
  `nonempty_relComplSet_relComplSet`, `isClosedInInterval_iff_exists_relComplSet`.
- Complete ortholattice $\mathbf{Cl}([a, b])$ (lines 226–231): `disjoint_relComplSet_self`,
  `relComplSet_Icc_of_lt`, `CompleteLattice (ClosedIntervalSet a b)`,
  `ClosedIntervalSet.ortho`, `BoundedInvolutionLattice (ClosedIntervalSet a b)`.
- Proposition 3.1 (`\label{prop1}`, lines 235–253): `mem_relComplElem_double`,
  `relComplElem_triple`, `forall_isAntichain_relComplElem_iff_no_pentagonN5`,
  `ordConnected_relComplElem`, `not_forall_relComplElem_double_eq_singleton_of_not_injOn`.
- Corollary 3.2 (`\label{cor1}`, lines 257–259): `isAntichain_relComplElem_of_isModularLattice`,
  `isAntichain_relComplSet_of_isModularLattice`,
  `isAntichain_relComplElem_double_of_isModularLattice`.
- Proposition 3.3 (lines 263–269): `exists_relComplElem_double_eq_singleton_of_finite`.
- Theorem 3.4 (lines 275–300): `RelComplSetSupLeInf`, `RelComplAntitoneLeOne`,
  `RelComplSupLeInfSet`, `RelComplSetSupSubsetInf`, `RelComplSetInfSubsetSup`,
  `RelComplSupEqOneInfSet`, `relComplAntitoneLeOne_of_relComplSetSupLeInf`,
  `relComplAntitoneLeOne_iff_relComplSupLeInfSet`,
  `relComplSetSupLeInf_of_relComplSetSupSubsetInf`, `relComplSupEqOneInfSet_of_subset`.

## Formalization Notes

- In Corollary 3.2 (`\label{cor1}`, line 258), the text cites "Proposition 3.1 (iii)" when
  invoking the antichain property from Proposition 3.1 (ii).
-/

@[expose] public section

namespace Papers.arxiv_2409_12291

section GaloisConnection

variable {L : Type*} [Lattice L]

/-- Extensive property of double relative complementation: $A \subseteq (A^{ab})^{ab}$ for all
$A \subseteq [a, b]$. -/
theorem subset_relComplSet_relComplSet {a b : L} {A : Set L} (hA : A ⊆ Set.Icc a b) :
    A ⊆ relComplSet a b (relComplSet a b A) := by
  intro x hx
  rw [mem_relComplSet_iff]
  refine ⟨hA hx, fun y hy ↦ ?_⟩
  obtain ⟨_, hrel⟩ := mem_relComplSet_iff.mp hy
  obtain ⟨hxy_sup, hxy_inf⟩ := hrel x hx
  exact ⟨by rw [sup_comm]; exact hxy_sup, by rw [inf_comm]; exact hxy_inf⟩

/-- Antitonicity of relative complementation: $A \subseteq B \implies B^{ab} \subseteq A^{ab}$. -/
theorem relComplSet_anti (a b : L) {A B : Set L} (hAB : A ⊆ B) :
    relComplSet a b B ⊆ relComplSet a b A := by
  intro y hy
  rw [mem_relComplSet_iff] at hy ⊢
  exact ⟨hy.1, fun x hx ↦ hy.2 x (hAB hx)⟩

/-- Triple application of $^{ab}$ simplifies to a single application for $A \subseteq [a, b]$:
$((A^{ab})^{ab})^{ab} = A^{ab}$. -/
theorem relComplSet_relComplSet_relComplSet {a b : L} {A : Set L} (hA : A ⊆ Set.Icc a b) :
    relComplSet a b (relComplSet a b (relComplSet a b A)) = relComplSet a b A :=
  le_antisymm
    (relComplSet_anti a b (subset_relComplSet_relComplSet hA))
    (subset_relComplSet_relComplSet (relComplSet_subset_Icc a b A))

/-- Antitone Galois connection equivalence on subsets of $[a, b]$:
$A \subseteq B^{ab} \iff B \subseteq A^{ab}$. -/
theorem subset_relComplSet_iff {a b : L} {A B : Set L}
    (hA : A ⊆ Set.Icc a b) (hB : B ⊆ Set.Icc a b) :
    A ⊆ relComplSet a b B ↔ B ⊆ relComplSet a b A := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [mem_relComplSet_iff]
    refine ⟨hB hy, fun x hx ↦ ?_⟩
    obtain ⟨_, hrel⟩ := mem_relComplSet_iff.mp (h hx)
    obtain ⟨hyx_sup, hyx_inf⟩ := hrel y hy
    exact ⟨by rw [sup_comm]; exact hyx_sup, by rw [inf_comm]; exact hyx_inf⟩
  · rw [mem_relComplSet_iff]
    refine ⟨hA hx, fun y hy ↦ ?_⟩
    obtain ⟨_, hrel⟩ := mem_relComplSet_iff.mp (h hy)
    obtain ⟨hxy_sup, hxy_inf⟩ := hrel x hx
    exact ⟨by rw [sup_comm]; exact hxy_sup, by rw [inf_comm]; exact hxy_inf⟩

/-- If $A \subseteq [a, b]$ is nonempty, then $(A^{ab})^{ab}$ is nonempty. -/
theorem nonempty_relComplSet_relComplSet {a b : L} {A : Set L}
    (hA : A ⊆ Set.Icc a b) (hne : A.Nonempty) :
    (relComplSet a b (relComplSet a b A)).Nonempty :=
  hne.mono (subset_relComplSet_relComplSet hA)

/-- A subset $A \subseteq L$ is closed in $[a, b]$ if and only if $A = B^{ab}$ for some
$B \subseteq [a, b]$. -/
theorem isClosedInInterval_iff_exists_relComplSet {a b : L} {A : Set L} :
    IsClosedInInterval a b A ↔ ∃ B : Set L, B ⊆ Set.Icc a b ∧ relComplSet a b B = A := by
  rw [isClosedInInterval_def]
  refine ⟨fun ⟨_, hclosed⟩ ↦ ⟨relComplSet a b A, relComplSet_subset_Icc a b A, hclosed⟩, ?_⟩
  rintro ⟨B, hB, rfl⟩
  exact ⟨relComplSet_subset_Icc a b B, relComplSet_relComplSet_relComplSet hB⟩

end GaloisConnection

section CompleteOrtholattice

variable {L : Type*} [Lattice L]

/-- When $a < b$, $A^{ab}$ and $(A^{ab})^{ab}$ are disjoint for every $A \subseteq L$. -/
theorem disjoint_relComplSet_self {a b : L} (hab : a < b) (A : Set L) :
    Disjoint (relComplSet a b A) (relComplSet a b (relComplSet a b A)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, hrel⟩ := mem_relComplSet_iff.mp hx₂
  obtain ⟨hsup_eq, hinf_eq⟩ := hrel x hx₁
  rw [sup_idem] at hsup_eq
  rw [inf_idem] at hinf_eq
  exact hab.ne (hinf_eq.symm.trans hsup_eq)

/-- When $a < b$, the relative complement of the entire interval $[a, b]$ is empty:
$[a, b]^{ab} = \emptyset$. -/
theorem relComplSet_Icc_of_lt {a b : L} (hab : a < b) :
    relComplSet a b (Set.Icc a b) = ∅ := by
  have hdisj : Disjoint (Set.Icc a b) (relComplSet a b (Set.Icc a b)) := by
    simpa only [relComplSet_empty] using disjoint_relComplSet_self hab ∅
  exact (Set.inter_eq_right.mpr (relComplSet_subset_Icc a b (Set.Icc a b))).symm.trans
    (Set.disjoint_iff_inter_eq_empty.mp hdisj)

/-- Complete lattice structure on $\mathrm{Cl}([a, b])$, with $\bigwedge S = \bigcap_{A \in S} A$
and $\bigvee S = \left(\left(\bigcup_{A \in S} A\right)^{ab}\right)^{ab}$. -/
instance instCompleteLatticeClosedIntervalSet (a b : L) :
    CompleteLattice (ClosedIntervalSet a b) where
  __ := PartialOrder.lift (fun A : ClosedIntervalSet a b ↦ (A : Set L)) SetLike.coe_injective
  top :=
    { carrier := Set.Icc a b
      subset_Icc' := Set.Subset.rfl
      closed' := by
        rw [← relComplSet_empty a b]
        exact relComplSet_relComplSet_relComplSet (Set.empty_subset _) }
  bot :=
    { carrier := relComplSet a b (Set.Icc a b)
      subset_Icc' := relComplSet_subset_Icc a b (Set.Icc a b)
      closed' := relComplSet_relComplSet_relComplSet Set.Subset.rfl }
  le_top A := A.subset_Icc
  bot_le A := by
    calc relComplSet a b (Set.Icc a b)
        ⊆ relComplSet a b (relComplSet a b (A : Set L)) :=
          relComplSet_anti a b (relComplSet_subset_Icc a b (A : Set L))
      _ = (A : Set L) := A.relComplSet_relComplSet
  inf A B :=
    { carrier := (A : Set L) ∩ (B : Set L)
      subset_Icc' := Set.inter_subset_left.trans A.subset_Icc
      closed' := by
        refine le_antisymm ?_
          (subset_relComplSet_relComplSet (Set.inter_subset_left.trans A.subset_Icc))
        refine Set.subset_inter ?_ ?_
        · calc relComplSet a b (relComplSet a b ((A : Set L) ∩ (B : Set L)))
              ⊆ relComplSet a b (relComplSet a b (A : Set L)) :=
                relComplSet_anti a b (relComplSet_anti a b Set.inter_subset_left)
            _ = (A : Set L) := A.relComplSet_relComplSet
        · calc relComplSet a b (relComplSet a b ((A : Set L) ∩ (B : Set L)))
              ⊆ relComplSet a b (relComplSet a b (B : Set L)) :=
                relComplSet_anti a b (relComplSet_anti a b Set.inter_subset_right)
            _ = (B : Set L) := B.relComplSet_relComplSet }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hCA hCB := Set.subset_inter hCA hCB
  sup A B :=
    { carrier := relComplSet a b (relComplSet a b ((A : Set L) ∪ (B : Set L)))
      subset_Icc' := relComplSet_subset_Icc a b _
      closed' := congrArg (relComplSet a b)
        (relComplSet_relComplSet_relComplSet (Set.union_subset A.subset_Icc B.subset_Icc)) }
  le_sup_left A B :=
    Set.subset_union_left.trans
      (subset_relComplSet_relComplSet (Set.union_subset A.subset_Icc B.subset_Icc))
  le_sup_right A B :=
    Set.subset_union_right.trans
      (subset_relComplSet_relComplSet (Set.union_subset A.subset_Icc B.subset_Icc))
  sup_le _ _ C hAC hBC := by
    change relComplSet a b (relComplSet a b ((_ : Set L) ∪ (_ : Set L))) ⊆ (C : Set L)
    rw [← C.relComplSet_relComplSet]
    exact relComplSet_anti a b (relComplSet_anti a b (Set.union_subset hAC hBC))
  sInf S :=
    { carrier := (⋂ A ∈ S, (A : Set L)) ∩ Set.Icc a b
      subset_Icc' := Set.inter_subset_right
      closed' := by
        refine le_antisymm ?_ (subset_relComplSet_relComplSet Set.inter_subset_right)
        intro x hx
        refine ⟨Set.mem_iInter₂.mpr fun A hAS ↦ ?_, relComplSet_subset_Icc a b _ hx⟩
        have hsub : (⋂ B ∈ S, (B : Set L)) ∩ Set.Icc a b ⊆ (A : Set L) :=
          Set.inter_subset_left.trans (Set.biInter_subset_of_mem hAS)
        rw [← A.relComplSet_relComplSet]
        exact relComplSet_anti a b (relComplSet_anti a b hsub) hx }
  isGLB_sInf S :=
    ⟨fun _ hAS ↦ Set.inter_subset_left.trans (Set.biInter_subset_of_mem hAS),
     fun B hB ↦ Set.subset_inter (Set.subset_iInter₂ hB) B.subset_Icc⟩
  sSup S :=
    { carrier := relComplSet a b (relComplSet a b (⋃ A ∈ S, (A : Set L)))
      subset_Icc' := relComplSet_subset_Icc a b _
      closed' := congrArg (relComplSet a b) (relComplSet_relComplSet_relComplSet
        (Set.iUnion₂_subset fun (A : ClosedIntervalSet a b) (_ : A ∈ S) ↦ A.subset_Icc)) }
  isLUB_sSup S :=
    ⟨fun _ hAS ↦ (Set.subset_biUnion_of_mem hAS).trans (subset_relComplSet_relComplSet
        (Set.iUnion₂_subset fun (B : ClosedIntervalSet a b) (_ : B ∈ S) ↦ B.subset_Icc)),
     fun B hB ↦ by
       change relComplSet a b (relComplSet a b (⋃ A ∈ S, (A : Set L))) ⊆ (B : Set L)
       rw [← B.relComplSet_relComplSet]
       exact relComplSet_anti a b (relComplSet_anti a b (Set.iUnion₂_subset hB))⟩

/-- Order characterization on `ClosedIntervalSet a b`. -/
@[simp]
lemma closedIntervalSet_le_iff {a b : L} {A B : ClosedIntervalSet a b} :
    A ≤ B ↔ (A : Set L) ⊆ (B : Set L) := Iff.rfl

/-- Coercion of `⊤ : ClosedIntervalSet a b` to `Set L` is `Set.Icc a b`. -/
@[simp]
lemma ClosedIntervalSet.coe_top (a b : L) :
    ((⊤ : ClosedIntervalSet a b) : Set L) = Set.Icc a b := rfl

/-- Coercion of `⊥ : ClosedIntervalSet a b` to `Set L` is `relComplSet a b (Set.Icc a b)`. -/
@[simp]
lemma ClosedIntervalSet.coe_bot (a b : L) :
    ((⊥ : ClosedIntervalSet a b) : Set L) = relComplSet a b (Set.Icc a b) := rfl

/-- When $a < b$, the bottom element of `ClosedIntervalSet a b` is the empty set. -/
lemma ClosedIntervalSet.coe_bot_of_lt {a b : L} (hab : a < b) :
    ((⊥ : ClosedIntervalSet a b) : Set L) = ∅ :=
  relComplSet_Icc_of_lt hab

/-- Coercion of `A ⊓ B` in `ClosedIntervalSet a b` to `Set L`. -/
@[simp]
lemma ClosedIntervalSet.coe_inf {a b : L} (A B : ClosedIntervalSet a b) :
    ((A ⊓ B : ClosedIntervalSet a b) : Set L) = (A : Set L) ∩ (B : Set L) := rfl

/-- Coercion of `A ⊔ B` in `ClosedIntervalSet a b` to `Set L`. -/
@[simp]
lemma ClosedIntervalSet.coe_sup {a b : L} (A B : ClosedIntervalSet a b) :
    ((A ⊔ B : ClosedIntervalSet a b) : Set L) =
      relComplSet a b (relComplSet a b ((A : Set L) ∪ (B : Set L))) := rfl

/-- Coercion of `sSup S` in `ClosedIntervalSet a b` to `Set L`. -/
@[simp]
lemma ClosedIntervalSet.coe_sSup {a b : L} (S : Set (ClosedIntervalSet a b)) :
    ((sSup S : ClosedIntervalSet a b) : Set L) =
      relComplSet a b (relComplSet a b (⋃ A ∈ S, (A : Set L))) := rfl

/-- Coercion of `sInf S` in `ClosedIntervalSet a b` to `Set L` for a nonempty family `S`. -/
@[simp]
lemma ClosedIntervalSet.coe_sInf_of_nonempty {a b : L} {S : Set (ClosedIntervalSet a b)}
    (hS : S.Nonempty) :
    ((sInf S : ClosedIntervalSet a b) : Set L) = ⋂ A ∈ S, (A : Set L) := by
  obtain ⟨A, hAS⟩ := hS
  exact Set.inter_eq_left.mpr ((Set.biInter_subset_of_mem hAS).trans A.subset_Icc)

/-- Orthocomplementation $A \mapsto A^{ab}$ on $\mathrm{Cl}([a, b])$. -/
def ClosedIntervalSet.ortho {a b : L} (A : ClosedIntervalSet a b) : ClosedIntervalSet a b where
  carrier := relComplSet a b (A : Set L)
  subset_Icc' := relComplSet_subset_Icc a b (A : Set L)
  closed' := relComplSet_relComplSet_relComplSet A.subset_Icc

/-- Coercion of `ClosedIntervalSet.ortho A` to `Set L` is `relComplSet a b A`. -/
@[simp]
lemma ClosedIntervalSet.coe_ortho {a b : L} (A : ClosedIntervalSet a b) :
    ((ClosedIntervalSet.ortho A : ClosedIntervalSet a b) : Set L) =
      relComplSet a b (A : Set L) := rfl

/-- Double orthocomplementation on `ClosedIntervalSet a b` is the identity:
$(A^{ab})^{ab} = A$. -/
@[simp]
theorem ClosedIntervalSet.ortho_ortho {a b : L} (A : ClosedIntervalSet a b) :
    ClosedIntervalSet.ortho (ClosedIntervalSet.ortho A) = A :=
  SetLike.ext' A.relComplSet_relComplSet

/-- Orthocomplementation on `ClosedIntervalSet a b` is antitone. -/
theorem ClosedIntervalSet.antitone_ortho (a b : L) :
    Antitone (@ClosedIntervalSet.ortho L _ a b) :=
  fun _ _ hAB ↦ relComplSet_anti a b hAB

/-- When $a < b$, $A \wedge A^{ab} = \bot$ in $\mathrm{Cl}([a, b])$. -/
theorem ClosedIntervalSet.inf_ortho_eq_bot {a b : L} (hab : a < b) (A : ClosedIntervalSet a b) :
    A ⊓ ClosedIntervalSet.ortho A = ⊥ := by
  apply SetLike.ext'
  simp only [ClosedIntervalSet.coe_inf, ClosedIntervalSet.coe_ortho,
    ClosedIntervalSet.coe_bot_of_lt hab]
  have hdisj := disjoint_relComplSet_self hab (A : Set L)
  rw [A.relComplSet_relComplSet] at hdisj
  exact Set.disjoint_iff_inter_eq_empty.mp hdisj.symm

/-- When $a < b$, $A \vee A^{ab} = \top$ in $\mathrm{Cl}([a, b])$. -/
theorem ClosedIntervalSet.sup_ortho_eq_top {a b : L} (hab : a < b) (A : ClosedIntervalSet a b) :
    A ⊔ ClosedIntervalSet.ortho A = ⊤ := by
  apply SetLike.ext'
  simp only [ClosedIntervalSet.coe_sup, ClosedIntervalSet.coe_ortho, ClosedIntervalSet.coe_top]
  have hempty : relComplSet a b ((A : Set L) ∪ relComplSet a b (A : Set L)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hyIcc, hrel⟩ := mem_relComplSet_iff.mp hy
    have hy_in_ortho : y ∈ relComplSet a b (A : Set L) :=
      mem_relComplSet_iff.mpr ⟨hyIcc, fun x hx ↦ hrel x (Or.inl hx)⟩
    have hy_in_A : y ∈ (A : Set L) := by
      rw [← A.relComplSet_relComplSet]
      exact mem_relComplSet_iff.mpr ⟨hyIcc, fun x hx ↦ hrel x (Or.inr hx)⟩
    exact Set.disjoint_left.mp (disjoint_relComplSet_self hab (A : Set L)) hy_in_ortho
      (A.relComplSet_relComplSet.symm ▸ hy_in_A)
  rw [hempty, relComplSet_empty]

/-- Bounded involution lattice structure on $\mathrm{Cl}([a, b])$ with involution
$A \mapsto A^{ab}$. -/
instance instBoundedInvolutionLatticeClosedIntervalSet (a b : L) :
    BoundedInvolutionLattice (ClosedIntervalSet a b) where
  inv := ClosedIntervalSet.ortho
  inv_antitone _ _ h := ClosedIntervalSet.antitone_ortho a b h
  inv_inv := ClosedIntervalSet.ortho_ortho

end CompleteOrtholattice

section Proposition31

variable {L : Type*} [Lattice L]

/-- Proposition 3.1 (i), first part: for $c \in [a, b]$, $c \in (c^{ab})^{ab}$. -/
theorem mem_relComplElem_double {a b c : L} (hc : c ∈ Set.Icc a b) :
    c ∈ relComplSet a b (relComplElem a b c) := by
  rw [← relComplSet_singleton]
  exact subset_relComplSet_relComplSet (Set.singleton_subset_iff.mpr hc) (Set.mem_singleton c)

/-- Proposition 3.1 (i), second part: for $c \in [a, b]$, $((c^{ab})^{ab})^{ab} = c^{ab}$. -/
theorem relComplElem_triple {a b c : L} (hc : c ∈ Set.Icc a b) :
    relComplSet a b (relComplSet a b (relComplElem a b c)) = relComplElem a b c := by
  rw [← relComplSet_singleton]
  exact relComplSet_relComplSet_relComplSet (Set.singleton_subset_iff.mpr hc)

/-- Proposition 3.1 (ii): for $a < b$, $(x^{ab}, \le)$ is an antichain for every $x \in [a, b]$ if
and only if $[a, b]$ contains no sublattice isomorphic to $\mathbf{N}_5$ containing $a$ and
$b$. -/
theorem forall_isAntichain_relComplElem_iff_no_pentagonN5 {a b : L} (hab : a < b) :
    (∀ x ∈ Set.Icc a b, IsAntichain (· ≤ ·) (relComplElem a b x)) ↔
      ¬ ∃ S : Sublattice L, a ∈ S ∧ b ∈ S ∧ (S : Set L) ⊆ Set.Icc a b ∧
        Nonempty (S ≃o PentagonN5) := by
  have _ := hab
  constructor
  · intro hanti ⟨S, haS, hbS, hSIcc, ⟨e⟩⟩
    have he_bot : e ⟨a, haS⟩ = .bot := by
      have hle : e ⟨a, haS⟩ ≤ e (e.symm .bot) :=
        e.le_iff_le.mpr ((hSIcc (e.symm .bot).2).1)
      rw [e.apply_symm_apply] at hle
      exact le_bot_iff.mp hle
    have he_top : e ⟨b, hbS⟩ = .top := by
      have hle : e (e.symm .top) ≤ e ⟨b, hbS⟩ :=
        e.le_iff_le.mpr ((hSIcc (e.symm .top).2).2)
      rw [e.apply_symm_apply] at hle
      exact top_le_iff.mp hle
    let g : S := e.symm .a
    let h : S := e.symm .b
    let i : S := e.symm .c
    have hgh_lt : (g : L) < (h : L) := e.symm.lt_iff_lt.mpr PentagonN5.a_lt_b
    have hig_sup : (i : L) ⊔ (g : L) = b := by
      have h1 : i ⊔ g = ⟨b, hbS⟩ := e.injective <| by
        rw [e.map_sup, he_top, e.apply_symm_apply, e.apply_symm_apply]
        exact PentagonN5.c_sup_a
      exact congrArg Subtype.val h1
    have hig_inf : (i : L) ⊓ (g : L) = a := by
      have h1 : i ⊓ g = ⟨a, haS⟩ := e.injective <| by
        rw [e.map_inf, he_bot, e.apply_symm_apply, e.apply_symm_apply]
        exact PentagonN5.c_inf_a
      exact congrArg Subtype.val h1
    have hih_sup : (i : L) ⊔ (h : L) = b := by
      have h1 : i ⊔ h = ⟨b, hbS⟩ := e.injective <| by
        rw [e.map_sup, he_top, e.apply_symm_apply, e.apply_symm_apply]
        exact PentagonN5.c_sup_b
      exact congrArg Subtype.val h1
    have hih_inf : (i : L) ⊓ (h : L) = a := by
      have h1 : i ⊓ h = ⟨a, haS⟩ := e.injective <| by
        rw [e.map_inf, he_bot, e.apply_symm_apply, e.apply_symm_apply]
        exact PentagonN5.c_inf_b
      exact congrArg Subtype.val h1
    have hg_mem : (g : L) ∈ relComplElem a b (i : L) :=
      mem_relComplElem_iff.mpr ⟨hSIcc g.2, hig_sup, hig_inf⟩
    have hh_mem : (h : L) ∈ relComplElem a b (i : L) :=
      mem_relComplElem_iff.mpr ⟨hSIcc h.2, hih_sup, hih_inf⟩
    exact hanti (i : L) (hSIcc i.2) hg_mem hh_mem hgh_lt.ne hgh_lt.le
  · intro hno d hd
    by_contra hnot_anti
    simp only [IsAntichain, Set.Pairwise, Pi.compl_apply, compl_iff_not, not_forall,
      Classical.not_not] at hnot_anti
    obtain ⟨e, he, f, hf, hef_ne, hef_le⟩ := hnot_anti
    obtain ⟨heIcc, hde_sup, hde_inf⟩ := mem_relComplElem_iff.mp he
    obtain ⟨hfIcc, hdf_sup, hdf_inf⟩ := mem_relComplElem_iff.mp hf
    have hef_lt : e < f := lt_of_le_of_ne hef_le hef_ne
    have hfd_eq : f ⊓ d = a := by rw [inf_comm]; exact hdf_inf
    have hlower_eq : (f ⊓ d) ⊔ e = e := by
      rw [hfd_eq, sup_eq_right.mpr heIcc.1]
    have hupper_eq : f ⊓ (d ⊔ e) = f := by
      rw [hde_sup, inf_eq_left.mpr hfIcc.2]
    have hlt : (f ⊓ d) ⊔ e < f ⊓ (d ⊔ e) := by
      rwa [hlower_eq, hupper_eq]
    refine hno ⟨pentagonSublattice f d e hef_le hlt, ?_, ?_, ?_,
      ⟨pentagonSublatticeOrderIso f d e hef_le hlt⟩⟩
    · rw [← hfd_eq, ← pentagonBot_eq_inf hef_le]
      exact pentagonBot_mem_pentagonSublattice hef_le hlt
    · rw [← hde_sup, ← pentagonTop_eq_sup f d e]
      exact pentagonTop_mem_pentagonSublattice hef_le hlt
    · intro z hz
      rw [SetLike.mem_coe, mem_pentagonSublattice, pentagonBot_eq_inf hef_le, hfd_eq,
        pentagonTop_eq_sup f d e, hde_sup, pentagonLower_def, hlower_eq,
        pentagonUpper_def, hupper_eq] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [⟨le_rfl, heIcc.1.trans heIcc.2⟩, heIcc, hfIcc, hd, ⟨heIcc.1.trans heIcc.2, le_rfl⟩]

/-- Proposition 3.1 (iii): for every $c \in L$, $(c^{ab}, \le)$ is order-convex. -/
theorem ordConnected_relComplElem (a b c : L) :
    (relComplElem a b c).OrdConnected where
  out' d hd e he f hf := by
    obtain ⟨hdIcc, hcd_sup, hcd_inf⟩ := mem_relComplElem_iff.mp hd
    obtain ⟨heIcc, hce_sup, hce_inf⟩ := mem_relComplElem_iff.mp he
    rw [mem_relComplElem_iff]
    refine ⟨⟨hdIcc.1.trans hf.1, hf.2.trans heIcc.2⟩, ?_, ?_⟩
    · apply le_antisymm
      · exact sup_le (le_sup_left.trans_eq hcd_sup) (hf.2.trans heIcc.2)
      · exact hcd_sup ▸ sup_le_sup_left hf.1 c
    · apply le_antisymm
      · exact (inf_le_inf_left c hf.2).trans_eq hce_inf
      · exact le_inf (hcd_inf ▸ inf_le_left) (hdIcc.1.trans hf.1)

/-- Proposition 3.1 (iv): if $x \mapsto (x^{ab})^{ab}$ is not injective on $[a, b]$, then the
identity $(x^{ab})^{ab} \approx x$ fails on $[a, b]$. -/
theorem not_forall_relComplElem_double_eq_singleton_of_not_injOn {a b : L}
    (hninj : ¬ Set.InjOn (fun x ↦ relComplSet a b (relComplElem a b x)) (Set.Icc a b)) :
    ¬ ∀ x ∈ Set.Icc a b, relComplSet a b (relComplElem a b x) = {x} := by
  intro hall
  apply hninj
  intro c hc d hd heq
  dsimp only at heq
  rw [hall c hc, hall d hd, Set.singleton_eq_singleton_iff] at heq
  exact heq

end Proposition31

section Corollary32

variable {L : Type*} [Lattice L]

/-- Corollary 3.2, first part: if $[a, b]$ is modular, then $(c^{ab}, \le)$ is an antichain for
every $c \in [a, b]$. -/
theorem isAntichain_relComplElem_of_isModularLattice {a b : L}
    [IsModularLattice (Set.Icc a b)] {c : L} (hc : c ∈ Set.Icc a b) :
    IsAntichain (· ≤ ·) (relComplElem a b c) := by
  intro d hd e he hde_ne hde_le
  obtain ⟨hdIcc, hcd_sup, _⟩ := mem_relComplElem_iff.mp hd
  obtain ⟨heIcc, _, hce_inf⟩ := mem_relComplElem_iff.mp he
  let d' : Set.Icc a b := ⟨d, hdIcc⟩
  let e' : Set.Icc a b := ⟨e, heIcc⟩
  let c' : Set.Icc a b := ⟨c, hc⟩
  have hmod : (d' ⊔ c') ⊓ e' = d' ⊔ (c' ⊓ e') := sup_inf_assoc_of_le c' hde_le
  have hdc_sup : d' ⊔ c' = ⟨b, ⟨hc.1.trans hc.2, le_rfl⟩⟩ :=
    Subtype.ext (by rw [sup_comm]; exact hcd_sup)
  have hce'_inf : c' ⊓ e' = ⟨a, ⟨le_rfl, hc.1.trans hc.2⟩⟩ :=
    Subtype.ext hce_inf
  have heq : e' = d' := by
    have h1 : (⟨b, ⟨hc.1.trans hc.2, le_rfl⟩⟩ : Set.Icc a b) ⊓ e' = e' :=
      inf_eq_right.mpr heIcc.2
    have h2 : d' ⊔ (⟨a, ⟨le_rfl, hc.1.trans hc.2⟩⟩ : Set.Icc a b) = d' :=
      sup_eq_left.mpr hdIcc.1
    rw [hdc_sup, hce'_inf, h1, h2] at hmod
    exact hmod
  exact hde_ne (congrArg Subtype.val heq).symm

/-- Corollary 3.2, second part: if $[a, b]$ is modular and $A \subseteq [a, b]$ is nonempty, then
$(A^{ab}, \le)$ is an antichain. -/
theorem isAntichain_relComplSet_of_isModularLattice {a b : L}
    [IsModularLattice (Set.Icc a b)] {A : Set L} (hA : A ⊆ Set.Icc a b) (hne : A.Nonempty) :
    IsAntichain (· ≤ ·) (relComplSet a b A) := by
  obtain ⟨d, hd⟩ := hne
  have hsub : relComplSet a b A ⊆ relComplElem a b d := by
    rw [← relComplSet_singleton]
    exact relComplSet_anti a b (Set.singleton_subset_iff.mpr hd)
  exact (isAntichain_relComplElem_of_isModularLattice (hA hd)).subset hsub

/-- Corollary 3.2, third part: if $[a, b]$ is a complemented modular interval and $c \in [a, b]$,
then $((c^{ab})^{ab}, \le)$ is an antichain. -/
theorem isAntichain_relComplElem_double_of_isModularLattice {a b : L}
    [Fact (a ≤ b)] [ComplementedLattice (Set.Icc a b)] [IsModularLattice (Set.Icc a b)]
    {c : L} (hc : c ∈ Set.Icc a b) :
    IsAntichain (· ≤ ·) (relComplSet a b (relComplElem a b c)) := by
  obtain ⟨⟨d, hd⟩, hcompl⟩ := ComplementedLattice.exists_isCompl (⟨c, hc⟩ : Set.Icc a b)
  obtain ⟨hinf, hsup⟩ := Set.Icc.isCompl_iff.mp hcompl
  have hne : (relComplElem a b c).Nonempty := ⟨d, mem_relComplElem_iff.mpr ⟨hd, hsup, hinf⟩⟩
  exact isAntichain_relComplSet_of_isModularLattice (relComplElem_subset_Icc a b c) hne

end Corollary32

section Proposition33

variable {L : Type*} [Lattice L]

/-- Proposition 3.3: if $[a, b]$ is finite, $x \mapsto (x^{ab})^{ab}$ is injective on $[a, b]$,
and $c \in [a, b]$, then there exists $d \in (c^{ab})^{ab}$ with $(d^{ab})^{ab} = \{d\}$. -/
theorem exists_relComplElem_double_eq_singleton_of_finite {a b : L}
    (hfin : (Set.Icc a b).Finite)
    (hinj : Set.InjOn (fun x ↦ relComplSet a b (relComplElem a b x)) (Set.Icc a b))
    {c : L} (hc : c ∈ Set.Icc a b) :
    ∃ d ∈ relComplSet a b (relComplElem a b c),
      relComplSet a b (relComplElem a b d) = {d} := by
  suffices h : ∀ (n : ℕ) (x : L), x ∈ Set.Icc a b →
      (relComplSet a b (relComplElem a b x)).ncard = n →
      ∃ d ∈ relComplSet a b (relComplElem a b x),
        relComplSet a b (relComplElem a b d) = {d} from
    h _ c hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hcard
    by_cases hsing : relComplSet a b (relComplElem a b x) = {x}
    · exact ⟨x, mem_relComplElem_double hx, hsing⟩
    · have hsub_sing : ({x} : Set L) ⊆ relComplSet a b (relComplElem a b x) :=
        Set.singleton_subset_iff.mpr (mem_relComplElem_double hx)
      have hssub_sing : ({x} : Set L) ⊂ relComplSet a b (relComplElem a b x) :=
        hsub_sing.ssubset_of_ne (Ne.symm hsing)
      obtain ⟨y, hy_mem, hy_not_sing⟩ := Set.exists_of_ssubset hssub_sing
      have hy_ne : y ≠ x := Set.mem_singleton_iff.not.mp hy_not_sing
      have hy_Icc : y ∈ Set.Icc a b := relComplSet_subset_Icc a b _ hy_mem
      have hsub_y : relComplSet a b (relComplElem a b y) ⊆
          relComplSet a b (relComplElem a b x) := by
        have h1 : ({y} : Set L) ⊆ relComplSet a b (relComplElem a b x) :=
          Set.singleton_subset_iff.mpr hy_mem
        rw [subset_relComplSet_iff (Set.singleton_subset_iff.mpr hy_Icc)
          (relComplElem_subset_Icc a b x), relComplSet_singleton] at h1
        exact relComplSet_anti a b h1
      have hne_y : relComplSet a b (relComplElem a b y) ≠
          relComplSet a b (relComplElem a b x) :=
        fun heq ↦ hy_ne (hinj hy_Icc hx heq)
      have hssub_y : relComplSet a b (relComplElem a b y) ⊂
          relComplSet a b (relComplElem a b x) :=
        hsub_y.ssubset_of_ne hne_y
      have hlt_card : (relComplSet a b (relComplElem a b y)).ncard < n := by
        rw [← hcard]
        exact Set.ncard_lt_ncard hssub_y (hfin.subset (relComplSet_subset_Icc a b _))
      obtain ⟨d, hd_mem, hd_sing⟩ := ih _ hlt_card y hy_Icc rfl
      exact ⟨d, hsub_y hd_mem, hd_sing⟩

end Proposition33

section Theorem34

variable {L : Type*} [Lattice L]

/-- Condition (i) of Theorem 3.4: $x^{ab} \vee y^{ab} \le_1 (x \wedge y)^{ab}$ for all
$x, y \in [a, b]$. -/
def RelComplSetSupLeInf (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    setLeOne (setSup (relComplElem a b x) (relComplElem a b y)) (relComplElem a b (x ⊓ y))

/-- Definitional unfolding of `RelComplSetSupLeInf`. -/
lemma relComplSetSupLeInf_def (a b : L) :
    RelComplSetSupLeInf a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        setLeOne (setSup (relComplElem a b x) (relComplElem a b y))
          (relComplElem a b (x ⊓ y)) := Iff.rfl

/-- Condition (ii) of Theorem 3.4: for all $x, y \in [a, b]$, $x \le y$ implies
$y^{ab} \le_1 x^{ab}$. -/
def RelComplAntitoneLeOne (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
    setLeOne (relComplElem a b y) (relComplElem a b x)

/-- Definitional unfolding of `RelComplAntitoneLeOne`. -/
lemma relComplAntitoneLeOne_def (a b : L) :
    RelComplAntitoneLeOne a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        setLeOne (relComplElem a b y) (relComplElem a b x) := Iff.rfl

/-- Condition (iii) of Theorem 3.4: $(x \vee y)^{ab} \le_1 x^{ab} \wedge y^{ab}$ for all
$x, y \in [a, b]$. -/
def RelComplSupLeInfSet (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    setLeOne (relComplElem a b (x ⊔ y)) (setInf (relComplElem a b x) (relComplElem a b y))

/-- Definitional unfolding of `RelComplSupLeInfSet`. -/
lemma relComplSupLeInfSet_def (a b : L) :
    RelComplSupLeInfSet a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        setLeOne (relComplElem a b (x ⊔ y))
          (setInf (relComplElem a b x) (relComplElem a b y)) := Iff.rfl

/-- Condition (iv) of Theorem 3.4: $x^{ab} \vee y^{ab} \subseteq (x \wedge y)^{ab}$ for all
$x, y \in [a, b]$. -/
def RelComplSetSupSubsetInf (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    setSup (relComplElem a b x) (relComplElem a b y) ⊆ relComplElem a b (x ⊓ y)

/-- Definitional unfolding of `RelComplSetSupSubsetInf`. -/
lemma relComplSetSupSubsetInf_def (a b : L) :
    RelComplSetSupSubsetInf a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        setSup (relComplElem a b x) (relComplElem a b y) ⊆ relComplElem a b (x ⊓ y) := Iff.rfl

/-- Condition (v) of Theorem 3.4: $x^{ab} \wedge y^{ab} \subseteq (x \vee y)^{ab}$ for all
$x, y \in [a, b]$. -/
def RelComplSetInfSubsetSup (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    setInf (relComplElem a b x) (relComplElem a b y) ⊆ relComplElem a b (x ⊔ y)

/-- Definitional unfolding of `RelComplSetInfSubsetSup`. -/
lemma relComplSetInfSubsetSup_def (a b : L) :
    RelComplSetInfSubsetSup a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        setInf (relComplElem a b x) (relComplElem a b y) ⊆ relComplElem a b (x ⊔ y) := Iff.rfl

/-- Condition (vi) of Theorem 3.4: $(x \vee y)^{ab} =_1 x^{ab} \wedge y^{ab}$ for all
$x, y \in [a, b]$. -/
def RelComplSupEqOneInfSet (a b : L) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    setEqOne (relComplElem a b (x ⊔ y)) (setInf (relComplElem a b x) (relComplElem a b y))

/-- Definitional unfolding of `RelComplSupEqOneInfSet`. -/
lemma relComplSupEqOneInfSet_def (a b : L) :
    RelComplSupEqOneInfSet a b ↔
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        setEqOne (relComplElem a b (x ⊔ y))
          (setInf (relComplElem a b x) (relComplElem a b y)) := Iff.rfl

/-- Theorem 3.4, `(i) → (ii)`: when $[a, b]$ is complemented,
$x^{ab} \vee y^{ab} \le_1 (x \wedge y)^{ab}$ implies $x \le y \implies y^{ab} \le_1 x^{ab}$. -/
theorem relComplAntitoneLeOne_of_relComplSetSupLeInf {a b : L}
    [Fact (a ≤ b)] [ComplementedLattice (Set.Icc a b)]
    (h1 : RelComplSetSupLeInf a b) : RelComplAntitoneLeOne a b := by
  rw [relComplSetSupLeInf_def] at h1
  rw [relComplAntitoneLeOne_def]
  intro c hc d hd hcd w hw
  obtain ⟨⟨u, hu⟩, hcompl⟩ := ComplementedLattice.exists_isCompl (⟨c, hc⟩ : Set.Icc a b)
  obtain ⟨hinf, hsup⟩ := Set.Icc.isCompl_iff.mp hcompl
  have hu_mem : u ∈ relComplElem a b c := mem_relComplElem_iff.mpr ⟨hu, hsup, hinf⟩
  have huw_mem : u ⊔ w ∈ setSup (relComplElem a b c) (relComplElem a b d) :=
    mem_setSup_iff.mpr ⟨u, hu_mem, w, hw, rfl⟩
  obtain ⟨z, hz, huwz⟩ := h1 c hc d hd (u ⊔ w) huw_mem
  rw [inf_eq_left.mpr hcd] at hz
  exact ⟨z, hz, le_sup_right.trans huwz⟩

/-- Theorem 3.4, `(ii) ↔ (iii)`: antitonicity of $x \mapsto x^{ab}$ with respect to $\le_1$ is
equivalent to $(x \vee y)^{ab} \le_1 x^{ab} \wedge y^{ab}$ on $[a, b]$. -/
theorem relComplAntitoneLeOne_iff_relComplSupLeInfSet (a b : L) :
    RelComplAntitoneLeOne a b ↔ RelComplSupLeInfSet a b := by
  rw [relComplAntitoneLeOne_def, relComplSupLeInfSet_def]
  refine ⟨fun h2 c hc d hd w hw ↦ ?_, fun h3 c hc d hd hcd w hw ↦ ?_⟩
  · have hcd_Icc : c ⊔ d ∈ Set.Icc a b := ⟨hc.1.trans le_sup_left, sup_le hc.2 hd.2⟩
    obtain ⟨u, hu, hwu⟩ := h2 c hc (c ⊔ d) hcd_Icc le_sup_left w hw
    obtain ⟨v, hv, hwv⟩ := h2 d hd (c ⊔ d) hcd_Icc le_sup_right w hw
    exact ⟨u ⊓ v, mem_setInf_iff.mpr ⟨u, hu, v, hv, rfl⟩, le_inf hwu hwv⟩
  · have hsup_eq : c ⊔ d = d := sup_eq_right.mpr hcd
    have hw' : w ∈ relComplElem a b (c ⊔ d) := by rwa [hsup_eq]
    obtain ⟨z, hz, hwz⟩ := h3 c hc d hd w hw'
    obtain ⟨u, hu, _, _, rfl⟩ := mem_setInf_iff.mp hz
    exact ⟨u, hu, hwz.trans inf_le_left⟩

/-- Theorem 3.4, `(iv) → (i)`: $x^{ab} \vee y^{ab} \subseteq (x \wedge y)^{ab}$ implies
$x^{ab} \vee y^{ab} \le_1 (x \wedge y)^{ab}$. -/
theorem relComplSetSupLeInf_of_relComplSetSupSubsetInf {a b : L}
    (h4 : RelComplSetSupSubsetInf a b) : RelComplSetSupLeInf a b := by
  rw [relComplSetSupSubsetInf_def] at h4
  rw [relComplSetSupLeInf_def]
  exact fun x hx y hy ↦ setLeOne_of_subset (h4 x hx y hy)

/-- Theorem 3.4, `(iv) ∧ (v) → (vi)`: when $[a, b]$ is complemented,
$x^{ab} \vee y^{ab} \subseteq (x \wedge y)^{ab}$ and
$x^{ab} \wedge y^{ab} \subseteq (x \vee y)^{ab}$ imply
$(x \vee y)^{ab} =_1 x^{ab} \wedge y^{ab}$. -/
theorem relComplSupEqOneInfSet_of_subset {a b : L}
    [Fact (a ≤ b)] [ComplementedLattice (Set.Icc a b)]
    (h4 : RelComplSetSupSubsetInf a b) (h5 : RelComplSetInfSubsetSup a b) :
    RelComplSupEqOneInfSet a b := by
  have h3 : RelComplSupLeInfSet a b :=
    (relComplAntitoneLeOne_iff_relComplSupLeInfSet a b).mp
      (relComplAntitoneLeOne_of_relComplSetSupLeInf
        (relComplSetSupLeInf_of_relComplSetSupSubsetInf h4))
  rw [relComplSupLeInfSet_def] at h3
  rw [relComplSetInfSubsetSup_def] at h5
  rw [relComplSupEqOneInfSet_def]
  intro x hx y hy
  rw [setEqOne_def]
  exact ⟨h3 x hx y hy, setLeOne_of_subset (h5 x hx y hy)⟩

/-- Theorem 3.4 (combined statement): on a complemented interval $[a, b]$, `(i) → (ii)`,
`(ii) ↔ (iii)`, `(iv) → (i) ∧ (ii) ∧ (iii)`, and `(iv) ∧ (v) → (vi)`. -/
theorem theorem_3_4 {a b : L} [Fact (a ≤ b)] [ComplementedLattice (Set.Icc a b)] :
    (RelComplSetSupLeInf a b → RelComplAntitoneLeOne a b) ∧
    (RelComplAntitoneLeOne a b ↔ RelComplSupLeInfSet a b) ∧
    (RelComplSetSupSubsetInf a b →
      RelComplSetSupLeInf a b ∧ RelComplAntitoneLeOne a b ∧ RelComplSupLeInfSet a b) ∧
    (RelComplSetSupSubsetInf a b → RelComplSetInfSubsetSup a b → RelComplSupEqOneInfSet a b) := by
  refine ⟨relComplAntitoneLeOne_of_relComplSetSupLeInf,
    relComplAntitoneLeOne_iff_relComplSupLeInfSet a b, ?_, relComplSupEqOneInfSet_of_subset⟩
  intro h4
  have h1 := relComplSetSupLeInf_of_relComplSetSupSubsetInf h4
  have h2 := relComplAntitoneLeOne_of_relComplSetSupLeInf h1
  have h3 := (relComplAntitoneLeOne_iff_relComplSupLeInfSet a b).mp h2
  exact ⟨h1, h2, h3⟩

end Theorem34

end Papers.arxiv_2409_12291
