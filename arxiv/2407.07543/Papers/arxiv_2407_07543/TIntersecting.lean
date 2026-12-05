module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_07543.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $T$-Intersecting Families, Cores, Strict Cores, and Minimal Tight Cuts

This module formalizes the structural theory of $T$-intersecting set families, cores, strict cores,
and minimal tight cuts from Sections 1.1, 3, and Appendix B–C of Cohen, Kamma, and Niklanovits,
*"A New Approach for Approximating Directed Rooted Networks"* (`arXiv:2407.07543`).

## Main definitions

* `Papers.arxiv_2407_07543.minSetContaining`: for a $T$-intersecting family $\mathcal{G}$ and
  terminal $t \in T$, the unique inclusion-minimal set $C_t \in \mathcal{G}$ containing $t$
  (whenever one exists).
* `Papers.arxiv_2407_07543.revUnitNetwork`, `computeMinTightSet`: polynomial-time Edmonds–Karp
  computation of $C_t$ on `Fin n` via reversed unit-capacity flow networks (Claim `c:minCuts`).

## Main results

* `Papers.arxiv_2407_07543.tightFamily_isTIntersecting`: Proposition `p:tight` (`main.tex:292`).
* `Papers.arxiv_2407_07543.residualTightFamily_isTIntersecting`: hereditary $T$-intersection of
  $\mathcal{F}^F$ (`main.tex:388-397`).
* `Papers.arxiv_2407_07543.minimal_disjoint_or_subset`,
  `minimal_pairwise_terminal_disjoint`: Lemma `l:partition` (`main.tex:405`).
* `Papers.arxiv_2407_07543.card_minimal_union_le_half`: Lemma `l:half` (`main.tex:411`).
* `Papers.arxiv_2407_07543.IsTIntersecting.isCore_of_isStrictCore`, `isStrictCore_of_isCore`:
  strict cores refine cores (`main.tex:448`), and coincide with cores under zero terminal
  out-degree.
* `Papers.arxiv_2407_07543.card_strictCoreFamily_le`: Lemma `l:approxValue` (`main.tex:459`).
* `Papers.arxiv_2407_07543.IsTIntersecting.exists_unique_minSetContaining`,
  `exists_residualTight_containing_iff_minCut_eq`, `computeMinTightSet_spec`: Appendix C.3 Claims
  (`main.tex:676, 685`).
* `Papers.arxiv_2407_07543.IsTIntersecting.minimalElements_subset_image_minSet`,
  `IsTIntersecting.minSet_mem_minimalElements_iff_exists_strictCore`: Proposition `prop:minSets`
  (`main.tex:701`).
-/

public section

namespace Papers.arxiv_2407_07543

open Cslib.Algorithms.Lean.MaxFlow

section GeneralTIntersecting

variable {V : Type*} [DecidableEq V]

/-- **Hereditary closure of $T$-intersecting families under edge-uncovered restriction**
(`main.tex:388-397`): if $\mathcal{G}$ is $T$-intersecting, then the subfamily of sets not covered
by an edge set $F$ is again $T$-intersecting. -/
theorem IsTIntersecting.filter_uncovered {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) (F : Finset (V × V)) :
    IsTIntersecting T (𝒢.filter (fun X ↦ enteringEdges F X = ∅)) := by
  refine ⟨fun X hX ↦ h𝒢.nonempty_inter X (Finset.mem_filter.mp hX).1, fun X hX Y hY hne ↦ ?_⟩
  rw [Finset.mem_filter] at hX hY
  obtain ⟨hinter, hunion⟩ := h𝒢.closed X hX.1 Y hY.1 hne
  have hsub := card_enteringEdges_submodular F X Y
  rw [hX.2, hY.2, Finset.card_empty] at hsub
  have hu0 : (enteringEdges F (X ∪ Y)).card = 0 := by omega
  have hi0 : (enteringEdges F (X ∩ Y)).card = 0 := by omega
  exact ⟨Finset.mem_filter.mpr ⟨hinter, Finset.card_eq_zero.mp hi0⟩,
    Finset.mem_filter.mpr ⟨hunion, Finset.card_eq_zero.mp hu0⟩⟩

/-- **Lemma `l:partition`, Part 1** (`main.tex:405-407, 656-659`): for any $X \in \mathcal{G}$ and
any minimal element $C \in \mathcal{M}(\mathcal{G})$ of a $T$-intersecting family $\mathcal{G}$,
either $C \cap X \cap T = \emptyset$ or $C \subseteq X$. -/
theorem IsTIntersecting.minimal_disjoint_or_subset {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {X C : Finset V} (hX : X ∈ 𝒢) (hC : C ∈ minimalElements 𝒢) :
    (C ∩ X) ∩ T = ∅ ∨ C ⊆ X := by
  by_cases hne : ((C ∩ X) ∩ T).Nonempty
  · right
    rw [mem_minimalElements] at hC
    have hCX : C ∩ X ∈ 𝒢 := (h𝒢.closed C hC.1 X hX hne).1
    have heq : C ∩ X = C := hC.2 (C ∩ X) hCX Finset.inter_subset_left
    exact heq ▸ Finset.inter_subset_right
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- **Lemma `l:partition`, Part 2** (`main.tex:406-407`): distinct inclusion-minimal elements of a
$T$-intersecting family are terminal-disjoint ($C \cap D \cap T = \emptyset$). -/
theorem IsTIntersecting.minimal_pairwise_terminal_disjoint {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {C D : Finset V} (hC : C ∈ minimalElements 𝒢)
    (hD : D ∈ minimalElements 𝒢) (hCD : C ≠ D) : (C ∩ D) ∩ T = ∅ := by
  by_contra hne
  have hpos : ((C ∩ D) ∩ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hCsub : C ⊆ D :=
    (h𝒢.minimal_disjoint_or_subset (minimalElements_subset 𝒢 hD) hC).resolve_left hne
  have hDsub : D ⊆ C := by
    have hpos' : ((D ∩ C) ∩ T).Nonempty := by simpa [Finset.inter_comm] using hpos
    exact (h𝒢.minimal_disjoint_or_subset (minimalElements_subset 𝒢 hC) hD).resolve_left
      (Finset.nonempty_iff_ne_empty.mp hpos')
  exact hCD (Finset.Subset.antisymm hCsub hDsub)

/-- A $T$-intersecting family has at most $|T|$ inclusion-minimal elements (`main.tex:416`). -/
theorem IsTIntersecting.card_minimalElements_le {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) : (minimalElements 𝒢).card ≤ T.card := by
  by_cases hM : (minimalElements 𝒢).Nonempty
  · obtain ⟨C₀, hC₀⟩ := hM
    obtain ⟨t₀, ht₀⟩ := h𝒢.nonempty_inter C₀ (minimalElements_subset 𝒢 hC₀)
    have hpick : ∀ C ∈ minimalElements 𝒢, ∃ t ∈ T, t ∈ C := by
      intro C hC
      obtain ⟨t, ht⟩ := h𝒢.nonempty_inter C (minimalElements_subset 𝒢 hC)
      rw [Finset.mem_inter] at ht
      exact ⟨t, ht.2, ht.1⟩
    choose f hfT hfC using hpick
    let g : Finset V → V := fun C ↦ if h : C ∈ minimalElements 𝒢 then f C h else t₀
    have hcard : (minimalElements 𝒢).card = ((minimalElements 𝒢).image g).card := by
      symm
      refine Finset.card_image_of_injOn fun C hC D hD hEq ↦ ?_
      have hC' : C ∈ minimalElements 𝒢 := hC
      have hD' : D ∈ minimalElements 𝒢 := hD
      simp only [g, hC', hD', ↓reduceDIte] at hEq
      by_contra hne
      have hdisj := h𝒢.minimal_pairwise_terminal_disjoint hC' hD' hne
      have hmem : f C hC' ∈ (C ∩ D) ∩ T := by
        rw [Finset.mem_inter, Finset.mem_inter]
        exact ⟨⟨hfC C hC', hEq ▸ hfC D hD'⟩, hfT C hC'⟩
      rw [hdisj] at hmem
      exact Finset.notMem_empty _ hmem
    rw [hcard]
    refine Finset.card_le_card fun t ht ↦ ?_
    rcases Finset.mem_image.mp ht with ⟨C, hC, rfl⟩
    simp only [g, hC, ↓reduceDIte]
    exact hfT C hC
  · rw [Finset.not_nonempty_iff_eq_empty.mp hM, Finset.card_empty]
    exact Nat.zero_le _

/-- **Observation (`main.tex:448`)**: every strict $\mathcal{G}$-core of a $T$-intersecting family
is a $\mathcal{G}$-core. -/
theorem IsTIntersecting.isCore_of_isStrictCore {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {X : Finset V} (hX : IsStrictCore T 𝒢 X) : IsCore 𝒢 X := by
  rcases hX with ⟨hXmem, C, hC, hXT⟩
  have hCXne : ((C ∩ X) ∩ T).Nonempty := by
    obtain ⟨t, ht⟩ := h𝒢.nonempty_inter C (minimalElements_subset 𝒢 hC)
    rw [Finset.mem_inter] at ht
    have htX : t ∈ X ∩ T := hXT.symm ▸ Finset.mem_inter.mpr ht
    exact ⟨t, Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨ht.1, (Finset.mem_inter.mp htX).1⟩, ht.2⟩⟩
  have hCsub : C ⊆ X :=
    (h𝒢.minimal_disjoint_or_subset hXmem hC).resolve_left (Finset.nonempty_iff_ne_empty.mp hCXne)
  refine ⟨hXmem, C, ⟨hC, hCsub⟩, fun D ⟨hD, hDsub⟩ ↦ ?_⟩
  by_contra hDC
  have hdisj := h𝒢.minimal_pairwise_terminal_disjoint hD hC hDC
  obtain ⟨t, ht⟩ := h𝒢.nonempty_inter D (minimalElements_subset 𝒢 hD)
  rw [Finset.mem_inter] at ht
  have htC : t ∈ C ∩ T := hXT ▸ Finset.mem_inter.mpr ⟨hDsub ht.1, ht.2⟩
  have hmem : t ∈ (D ∩ C) ∩ T :=
    Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ht.1, (Finset.mem_inter.mp htC).1⟩, ht.2⟩
  rw [hdisj] at hmem
  exact Finset.notMem_empty _ hmem

/-- Every strict core belongs to `coreFamily 𝒢`. -/
theorem IsTIntersecting.strictCoreFamily_subset_coreFamily {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) : strictCoreFamily T 𝒢 ⊆ coreFamily 𝒢 := by
  intro X hX
  rw [mem_coreFamily_iff]
  exact h𝒢.isCore_of_isStrictCore (mem_strictCoreFamily_iff.mp hX)

/-- The canonical intersection of all sets in $\mathcal{G}$ containing $t$, representing $C_t$
(`main.tex:676-683`). -/
def minSetContaining (𝒢 : Finset (Finset V)) (t : V) : Finset V :=
  let R := 𝒢.filter (fun X ↦ t ∈ X)
  if h : R.Nonempty then R.inf' h id else ∅

/-- Finite intersection of a nonempty subfamily of sets containing $t \in T$ remains in a
$T$-intersecting family. -/
theorem IsTIntersecting.inf'_mem_of_forall_mem {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {t : V} (ht : t ∈ T) {R : Finset (Finset V)}
    (hRne : R.Nonempty) (hRsub : R ⊆ 𝒢) (hRt : ∀ X ∈ R, t ∈ X) :
    R.inf' hRne id ∈ 𝒢 ∧ t ∈ R.inf' hRne id := by
  induction hRne using Finset.Nonempty.cons_induction with
  | singleton A =>
    simp only [Finset.inf'_singleton, id_eq]
    exact ⟨hRsub (Finset.mem_singleton_self A), hRt A (Finset.mem_singleton_self A)⟩
  | cons A R hA hRne' ih =>
    rw [Finset.inf'_cons hRne']
    have hA𝒢 : A ∈ 𝒢 := hRsub (Finset.mem_cons_self A R)
    have hAt : t ∈ A := hRt A (Finset.mem_cons_self A R)
    obtain ⟨hR𝒢, hRmem⟩ := ih (fun X hX ↦ hRsub (Finset.mem_cons_of_mem hX))
      (fun X hX ↦ hRt X (Finset.mem_cons_of_mem hX))
    have hne : ((A ∩ R.inf' hRne' id) ∩ T).Nonempty :=
      ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hAt, hRmem⟩, ht⟩⟩
    exact ⟨(h𝒢.closed A hA𝒢 _ hR𝒢 hne).1, Finset.mem_inter.mpr ⟨hAt, hRmem⟩⟩

/-- **Appendix C.3 Unnumbered Claim (`main.tex:676-682`)**: for any $t \in T$ belonging to some
$X \in \mathcal{G}$, `minSetContaining 𝒢 t` is the unique inclusion-minimal element of $\mathcal{G}$
containing $t$, and it is contained in every $X \in \mathcal{G}$ with $t \in X$. -/
theorem IsTIntersecting.minSetContaining_spec {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {t : V} (ht : t ∈ T) (hex : ∃ X ∈ 𝒢, t ∈ X) :
    minSetContaining 𝒢 t ∈ 𝒢 ∧ t ∈ minSetContaining 𝒢 t ∧
      ∀ X ∈ 𝒢, t ∈ X → minSetContaining 𝒢 t ⊆ X := by
  unfold minSetContaining
  set R := 𝒢.filter (fun X ↦ t ∈ X)
  have hRne : R.Nonempty := by
    obtain ⟨X, hX, htX⟩ := hex
    exact ⟨X, Finset.mem_filter.mpr ⟨hX, htX⟩⟩
  simp only [hRne, ↓reduceDIte]
  obtain ⟨hmem, htmem⟩ := h𝒢.inf'_mem_of_forall_mem ht hRne (Finset.filter_subset _ _)
    (fun X hX ↦ (Finset.mem_filter.mp hX).2)
  refine ⟨hmem, htmem, fun X hX htX ↦ ?_⟩
  exact Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨hX, htX⟩)

/-- If `minSetContaining 𝒢 t ∈ 𝒢` for a $T$-intersecting family `𝒢`, then some set in `𝒢`
contains `t` (since otherwise `minSetContaining 𝒢 t = ∅ ∉ 𝒢`). -/
theorem IsTIntersecting.exists_mem_of_minSetContaining_mem {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {t : V} (hmem : minSetContaining 𝒢 t ∈ 𝒢) :
    ∃ X ∈ 𝒢, t ∈ X := by
  by_contra hno
  have hempty : minSetContaining 𝒢 t = ∅ := by
    unfold minSetContaining
    have hfilt : ¬ (𝒢.filter fun X ↦ t ∈ X).Nonempty := by
      rintro ⟨X, hX⟩
      rw [Finset.mem_filter] at hX
      exact hno ⟨X, hX.1, hX.2⟩
    simp [hfilt]
  rw [hempty] at hmem
  obtain ⟨s, hs⟩ := h𝒢.nonempty_inter ∅ hmem
  exact Finset.notMem_empty s (Finset.mem_inter.mp hs).1

/-- Uniqueness form of Appendix C.3 Claim (`main.tex:676-678`): if there exists $X \in \mathcal{G}$
with $t \in X$, then there is a unique inclusion-minimal set in $\{X \in \mathcal{G} : t \in X\}$.
-/
theorem IsTIntersecting.exists_unique_minSetContaining {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) {t : V} (ht : t ∈ T) (hex : ∃ X ∈ 𝒢, t ∈ X) :
    ∃! C, C ∈ 𝒢 ∧ t ∈ C ∧ ∀ X ∈ 𝒢, t ∈ X → X ⊆ C → X = C := by
  obtain ⟨hmem, htmem, hsub⟩ := h𝒢.minSetContaining_spec ht hex
  refine ⟨minSetContaining 𝒢 t, ⟨hmem, htmem, fun X hX htX hXC ↦
    Finset.Subset.antisymm hXC (hsub X hX htX)⟩, ?_⟩
  rintro D ⟨hD, htD, hDmin⟩
  exact (hDmin _ hmem htmem (hsub D hD htD)).symm

/-- **Proposition `prop:minSets`, Part 1 (`main.tex:701-707`)**: every inclusion-minimal element of
a $T$-intersecting family $\mathcal{G}$ has the form $C_t$ for some $t \in T$. -/
theorem IsTIntersecting.minimalElements_subset_image_minSet {T : Finset V} {𝒢 : Finset (Finset V)}
    (h𝒢 : IsTIntersecting T 𝒢) :
    minimalElements 𝒢 ⊆
      (T.filter (fun t ↦ ∃ X ∈ 𝒢, t ∈ X)).image (minSetContaining 𝒢) := by
  intro C hC
  obtain ⟨t, ht⟩ := h𝒢.nonempty_inter C (minimalElements_subset 𝒢 hC)
  rw [Finset.mem_inter] at ht
  have hex : ∃ X ∈ 𝒢, t ∈ X := ⟨C, minimalElements_subset 𝒢 hC, ht.1⟩
  obtain ⟨hmem, _, hsub⟩ := h𝒢.minSetContaining_spec ht.2 hex
  have heq : minSetContaining 𝒢 t = C :=
    (mem_minimalElements.mp hC).2 _ hmem (hsub C (minimalElements_subset 𝒢 hC) ht.1)
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht.2, hex⟩, heq⟩

/-- **Proposition `prop:minSets`, Part 2 (`main.tex:702-707`)**: for every $t \in T$ contained in
some set of $\mathcal{G}$, $C_t \in \mathcal{M}(\mathcal{G})$ if and only if there exists a strict
$\mathcal{G}$-core containing $t$. -/
theorem IsTIntersecting.minSet_mem_minimalElements_iff_exists_strictCore {T : Finset V}
    {𝒢 : Finset (Finset V)} (h𝒢 : IsTIntersecting T 𝒢) {t : V} (ht : t ∈ T)
    (hex : ∃ X ∈ 𝒢, t ∈ X) :
    minSetContaining 𝒢 t ∈ minimalElements 𝒢 ↔
      ∃ X, IsStrictCore T 𝒢 X ∧ t ∈ X := by
  obtain ⟨hCtmem, htCt, hCtsub⟩ := h𝒢.minSetContaining_spec ht hex
  constructor
  · intro hmin
    exact ⟨minSetContaining 𝒢 t, ⟨hCtmem, minSetContaining 𝒢 t, hmin, rfl⟩, htCt⟩
  · rintro ⟨X, ⟨_, C, hCmin, hXT⟩, htX⟩
    have htC : t ∈ C := (Finset.mem_inter.mp (hXT ▸ Finset.mem_inter.mpr ⟨htX, ht⟩)).1
    have hCtsubC : minSetContaining 𝒢 t ⊆ C :=
      hCtsub C (minimalElements_subset 𝒢 hCmin) htC
    have heq : minSetContaining 𝒢 t = C := (mem_minimalElements.mp hCmin).2 _ hCtmem hCtsubC
    exact heq ▸ hCmin

end GeneralTIntersecting

section PaperFamilies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition `p:tight` (`main.tex:292-294, 642-647`)**: if $E_\ell$ is $\ell$-outconnected
to $T$, then $\mathcal{U}_\ell$ is $T$-intersecting. -/
theorem tightFamily_isTIntersecting (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) :
    IsTIntersecting G.terminals (tightFamily G E_l l) := by
  have hcuts := ((isFeasibleKDST_iff_forall_cut G l E_l).mp
    (KDSTInstance.isOutconnected_iff.mp hEl)).2
  refine ⟨fun X hX ↦ (mem_targetFamily.mp (mem_tightFamily.mp hX).1).2, fun X hX Y hY hne ↦ ?_⟩
  rw [mem_tightFamily] at hX hY
  have hrX := (mem_targetFamily.mp hX.1).1
  have hrY := (mem_targetFamily.mp hY.1).1
  have hXY_inter_U : X ∩ Y ∈ targetFamily G :=
    mem_targetFamily.mpr ⟨fun h ↦ hrX (Finset.mem_of_mem_inter_left h), hne⟩
  have hXY_union_U : X ∪ Y ∈ targetFamily G := by
    refine mem_targetFamily.mpr ⟨fun h ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp h with hx | hy
      · exact hrX hx
      · exact hrY hy
    · obtain ⟨t, ht⟩ := hne
      rw [Finset.mem_inter, Finset.mem_inter] at ht
      exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_union_left Y ht.1.1, ht.2⟩⟩
  have hsub := card_enteringEdges_submodular E_l X Y
  have hge_u := hcuts (X ∪ Y) hXY_union_U
  have hge_i := hcuts (X ∩ Y) hXY_inter_U
  rw [hX.2, hY.2] at hsub
  have hu_eq : (enteringEdges E_l (X ∪ Y)).card = l := by omega
  have hi_eq : (enteringEdges E_l (X ∩ Y)).card = l := by omega
  exact ⟨mem_tightFamily.mpr ⟨hXY_inter_U, hi_eq⟩, mem_tightFamily.mpr ⟨hXY_union_U, hu_eq⟩⟩

/-- **Hereditary $T$-intersection of $\mathcal{F}^F$ (`main.tex:388-397`)**: for any edge set $F$,
$\mathcal{F}^F$ is $T$-intersecting. -/
theorem residualTightFamily_isTIntersecting (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) :
    IsTIntersecting G.terminals (residualTightFamily G E_l l F) := by
  rw [residualTightFamily_eq_filter]
  exact (tightFamily_isTIntersecting G hEl).filter_uncovered F

/-- **Lemma `l:partition` specialized to $\mathcal{F}^F$ (`main.tex:405-407`)**. -/
theorem minimal_disjoint_or_subset (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) {X C : Finset V}
    (hX : X ∈ residualTightFamily G E_l l F)
    (hC : C ∈ minimalElements (residualTightFamily G E_l l F)) :
    (C ∩ X) ∩ G.terminals = ∅ ∨ C ⊆ X :=
  (residualTightFamily_isTIntersecting G hEl F).minimal_disjoint_or_subset hX hC

/-- Distinct minimal elements of $\mathcal{F}^F$ are terminal-disjoint (`main.tex:406-407`). -/
theorem minimal_pairwise_terminal_disjoint (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) {C D : Finset V}
    (hC : C ∈ minimalElements (residualTightFamily G E_l l F))
    (hD : D ∈ minimalElements (residualTightFamily G E_l l F)) (hCD : C ≠ D) :
    (C ∩ D) ∩ G.terminals = ∅ :=
  (residualTightFamily_isTIntersecting G hEl F).minimal_pairwise_terminal_disjoint hC hD hCD

/-- **Lemma `l:half` (`main.tex:411-413, 662-670`)**: if $F'$ covers all $\mathcal{F}^F$-cores,
then $|\mathcal{M}(\mathcal{F}^{F \cup F'})| \le \frac{1}{2}|\mathcal{M}(\mathcal{F}^F)|$. -/
theorem card_minimal_union_le_half (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F F' : Finset (V × V))
    (hcov : CoversFamily F' (coreFamily (residualTightFamily G E_l l F))) :
    2 * (minimalElements (residualTightFamily G E_l l (F ∪ F'))).card ≤
      (minimalElements (residualTightFamily G E_l l F)).card := by
  set ℱ := residualTightFamily G E_l l F with hℱ_def
  set ℱ' := residualTightFamily G E_l l (F ∪ F') with hℱ'_def
  have h𝒢' : IsTIntersecting G.terminals ℱ' := residualTightFamily_isTIntersecting G hEl (F ∪ F')
  let 𝒳 : Finset V → Finset (Finset V) := fun C ↦ (minimalElements ℱ).filter (fun X ↦ X ⊆ C)
  have hge2 : ∀ C ∈ minimalElements ℱ', 2 ≤ (𝒳 C).card := by
    intro C hC
    have hCℱ' : C ∈ ℱ' := minimalElements_subset ℱ' hC
    have hCmem : C ∈ ℱ ∧ enteringEdges F' C = ∅ := by
      rw [hℱ'_def, residualTightFamily_union, ← hℱ_def, Finset.mem_filter] at hCℱ'
      exact hCℱ'
    obtain ⟨X₀, hX₀min, hX₀sub⟩ := exists_minimal_subset hCmem.1
    have hpos : 1 ≤ (𝒳 C).card :=
      Finset.card_pos.mpr ⟨X₀, Finset.mem_filter.mpr ⟨hX₀min, hX₀sub⟩⟩
    have hne1 : (𝒳 C).card ≠ 1 := by
      intro h1
      have hcore : C ∈ coreFamily ℱ :=
        mem_coreFamily_iff_card_minimal_eq_one.mpr ⟨hCmem.1, h1⟩
      exact (covers_iff_enteringEdges_ne_empty.mp (hcov.covers hcore)) hCmem.2
    omega
  have hdisj : Set.PairwiseDisjoint (minimalElements ℱ' : Set (Finset V)) 𝒳 := by
    intro C hC D hD hCD
    change Disjoint (𝒳 C) (𝒳 D)
    rw [Finset.disjoint_left]
    intro X hXC hXD
    rw [Finset.mem_filter] at hXC hXD
    have hXT : (X ∩ G.terminals).Nonempty :=
      (residualTightFamily_isTIntersecting G hEl F).nonempty_inter X
        (minimalElements_subset ℱ hXC.1)
    obtain ⟨t, ht⟩ := hXT
    rw [Finset.mem_inter] at ht
    have htCD : t ∈ (C ∩ D) ∩ G.terminals :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hXC.2 ht.1, hXD.2 ht.1⟩, ht.2⟩
    have hemp := h𝒢'.minimal_pairwise_terminal_disjoint hC hD hCD
    rw [hemp] at htCD
    exact Finset.notMem_empty _ htCD
  have hsub : (minimalElements ℱ').biUnion 𝒳 ⊆ minimalElements ℱ := by
    intro X hX
    rcases Finset.mem_biUnion.mp hX with ⟨C, _, hXC⟩
    exact (Finset.mem_filter.mp hXC).1
  calc 2 * (minimalElements ℱ').card
      = ∑ _C ∈ minimalElements ℱ', 2 := by simp [mul_comm]
    _ ≤ ∑ C ∈ minimalElements ℱ', (𝒳 C).card := Finset.sum_le_sum hge2
    _ = ((minimalElements ℱ').biUnion 𝒳).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (minimalElements ℱ).card := Finset.card_le_card hsub

/-- Real-valued statement of Lemma `l:half` (`main.tex:411-413`). -/
theorem card_minimal_union_le_half_real (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F F' : Finset (V × V))
    (hcov : CoversFamily F' (coreFamily (residualTightFamily G E_l l F))) :
    ((minimalElements (residualTightFamily G E_l l (F ∪ F'))).card : ℝ) ≤
      (1 / 2 : ℝ) * ((minimalElements (residualTightFamily G E_l l F)).card : ℝ) := by
  have h := card_minimal_union_le_half G hEl F F' hcov
  have hR : (2 : ℝ) * ((minimalElements (residualTightFamily G E_l l (F ∪ F'))).card : ℝ) ≤
      ((minimalElements (residualTightFamily G E_l l F)).card : ℝ) := by exact_mod_cast h
  linarith

/-- A finite family is empty if and only if its minimal-element subfamily is empty. -/
theorem residualTightFamily_eq_empty_iff_minimalElements_eq_empty (G : KDSTInstance V)
    (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    residualTightFamily G E_l l F = ∅ ↔
      minimalElements (residualTightFamily G E_l l F) = ∅ := by
  constructor
  · intro h
    rw [h]
    exact minimalElements_empty
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro X hX
    obtain ⟨C, hC, _⟩ := exists_minimal_subset hX
    rw [h] at hC
    exact Finset.notMem_empty _ hC

/-- Repeated integer halving reduces any quantity $\le m$ to $0$ within $\lfloor \log_2 m \rfloor
+ 1$ steps (`main.tex:416, 589`). -/
theorem halving_reaches_zero {a : ℕ → ℕ} {m : ℕ} (h0 : a 0 ≤ m)
    (hstep : ∀ j, 2 * a (j + 1) ≤ a j) : a (Nat.log 2 m + 1) = 0 := by
  have hpow : ∀ j, 2 ^ j * a j ≤ a 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc 2 ^ (j + 1) * a (j + 1)
          = 2 ^ j * (2 * a (j + 1)) := by ring
        _ ≤ 2 ^ j * a j := Nat.mul_le_mul_left _ (hstep j)
        _ ≤ a 0 := ih
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hbound := (hpow (Nat.log 2 m + 1)).trans h0
  by_contra hne
  have hpos : 1 ≤ a (Nat.log 2 m + 1) := Nat.pos_of_ne_zero hne
  have hge : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (Nat.log 2 m + 1) * a (Nat.log 2 m + 1) :=
    Nat.le_mul_of_pos_right _ hpos
  omega

/-- **Lemma `l:approxValue` (`main.tex:459-465`)**: the number of strict $\mathcal{F}^F$-cores is at
most $2^{|S|} \cdot |T|$. -/
theorem card_strictCoreFamily_le (G : KDSTInstance V) {E_l : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (F : Finset (V × V)) :
    (strictCoreFamily G.terminals (residualTightFamily G E_l l F)).card ≤
      2 ^ G.steinerNodes.card * G.terminals.card := by
  set ℱ := residualTightFamily G E_l l F
  have h𝒢 : IsTIntersecting G.terminals ℱ := residualTightFamily_isTIntersecting G hEl F
  set B := (minimalElements ℱ ×ˢ G.steinerNodes.powerset).image (fun p ↦ p.1 ∪ p.2)
  have hsub : strictCoreFamily G.terminals ℱ ⊆ B := by
    intro X hX
    rw [mem_strictCoreFamily_iff] at hX
    rcases hX with ⟨hXmem, C, hCmin, hXT⟩
    have hCsub : C ⊆ X := by
      have hCXne : ((C ∩ X) ∩ G.terminals).Nonempty := by
        obtain ⟨t, ht⟩ := h𝒢.nonempty_inter C (minimalElements_subset ℱ hCmin)
        rw [Finset.mem_inter] at ht
        have htX := hXT.symm ▸ Finset.mem_inter.mpr ht
        exact ⟨t, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨ht.1, (Finset.mem_inter.mp htX).1⟩, ht.2⟩⟩
      exact (h𝒢.minimal_disjoint_or_subset hXmem hCmin).resolve_left
        (Finset.nonempty_iff_ne_empty.mp hCXne)
    have hS : X \ C ⊆ G.steinerNodes := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      rw [mem_steinerNodes]
      have hr : G.root ∉ X :=
        (mem_targetFamily.mp (mem_tightFamily.mp (mem_residualTightFamily.mp hXmem).1).1).1
      refine ⟨fun hvr ↦ hr (hvr ▸ hv.1), fun hvT ↦ ?_⟩
      have hvC : v ∈ C ∩ G.terminals := hXT ▸ Finset.mem_inter.mpr ⟨hv.1, hvT⟩
      exact hv.2 (Finset.mem_inter.mp hvC).1
    refine Finset.mem_image.mpr ⟨(C, X \ C),
      Finset.mem_product.mpr ⟨hCmin, Finset.mem_powerset.mpr hS⟩, ?_⟩
    exact Finset.union_sdiff_of_subset hCsub
  calc (strictCoreFamily G.terminals ℱ).card
      ≤ B.card := Finset.card_le_card hsub
    _ ≤ (minimalElements ℱ ×ˢ G.steinerNodes.powerset).card := Finset.card_image_le
    _ = (minimalElements ℱ).card * 2 ^ G.steinerNodes.card := by
        rw [Finset.card_product, Finset.card_powerset]
    _ = 2 ^ G.steinerNodes.card * (minimalElements ℱ).card := mul_comm _ _
    _ ≤ 2 ^ G.steinerNodes.card * G.terminals.card :=
        Nat.mul_le_mul_left _ h𝒢.card_minimalElements_le

/-- Under `TerminalsZeroOutDeg`, restricting any $X \in \mathcal{F}^F$ to $X \setminus (T \setminus
\{t\})$ for any $t \in X \cap T$ yields a subset still in $\mathcal{F}^F$. -/
theorem sdiff_terminals_mem_residualTightFamily (G : KDSTInstance V)
    (hT : G.TerminalsZeroOutDeg) {E_l F : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    {X : Finset V} (hX : X ∈ residualTightFamily G E_l l F)
    {t : V} (htX : t ∈ X) (htT : t ∈ G.terminals) :
    X \ (G.terminals.erase t) ∈ residualTightFamily G E_l l F := by
  set Y := X \ (G.terminals.erase t)
  have hYsub : Y ⊆ X := Finset.sdiff_subset
  have htY : t ∈ Y := Finset.mem_sdiff.mpr ⟨htX, Finset.notMem_erase t G.terminals⟩
  have hXt := mem_residualTightFamily.mp hX
  have hXtight := mem_tightFamily.mp hXt.1
  have hXU := mem_targetFamily.mp hXtight.1
  have hYU : Y ∈ targetFamily G :=
    mem_targetFamily.mpr ⟨fun h ↦ hXU.1 (hYsub h), ⟨t, Finset.mem_inter.mpr ⟨htY, htT⟩⟩⟩
  have hsub_ent : ∀ H : Finset (V × V), H ⊆ G.edges →
      enteringEdges H Y ⊆ enteringEdges H X := by
    intro H hH e he
    rw [mem_enteringEdges] at he ⊢
    refine ⟨he.1, fun hx ↦ ?_, hYsub he.2.2⟩
    have hxT : e.1 ∉ G.terminals := hT.not_mem (hH he.1)
    apply he.2.1
    exact Finset.mem_sdiff.mpr ⟨hx, fun hmem ↦ hxT (Finset.mem_of_mem_erase hmem)⟩
  have hEl_le : (enteringEdges E_l Y).card ≤ l := by
    calc (enteringEdges E_l Y).card
        ≤ (enteringEdges E_l X).card := Finset.card_le_card (hsub_ent E_l hEl.subset_edges)
      _ = l := hXtight.2
  have hEl_ge : l ≤ (enteringEdges E_l Y).card :=
    ((isFeasibleKDST_iff_forall_cut G l E_l).mp (KDSTInstance.isOutconnected_iff.mp hEl)).2 Y hYU
  have hFY : enteringEdges F Y = ∅ := by
    have hsubF := hsub_ent F (hF.trans Finset.sdiff_subset)
    rw [hXt.2] at hsubF
    exact Finset.subset_empty.mp hsubF
  exact mem_residualTightFamily.mpr ⟨mem_tightFamily.mpr ⟨hYU, le_antisymm hEl_le hEl_ge⟩, hFY⟩

/-- Under `TerminalsZeroOutDeg`, every inclusion-minimal element $C \in \mathcal{M}(\mathcal{F}^F)$
contains a unique terminal. -/
theorem card_minimal_inter_terminals_eq_one (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    {C : Finset V} (hC : C ∈ minimalElements (residualTightFamily G E_l l F)) :
    (C ∩ G.terminals).card = 1 := by
  have hCmem := minimalElements_subset _ hC
  obtain ⟨t, ht⟩ := (residualTightFamily_isTIntersecting G hEl F).nonempty_inter C hCmem
  rw [Finset.mem_inter] at ht
  have hYmem := sdiff_terminals_mem_residualTightFamily G hT hEl hF hCmem ht.1 ht.2
  have hYeq : C \ (G.terminals.erase t) = C :=
    (mem_minimalElements.mp hC).2 _ hYmem Finset.sdiff_subset
  rw [Finset.card_eq_one]
  refine ⟨t, ?_⟩
  ext s
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hsC, hsT⟩
    by_contra hst
    have hsnot : s ∉ C \ (G.terminals.erase t) := by
      simp [Finset.mem_sdiff, Finset.mem_erase, hst, hsT]
    rw [hYeq] at hsnot
    exact hsnot hsC
  · rintro rfl
    exact ht

/-- Under `TerminalsZeroOutDeg`, every $\mathcal{F}^F$-core is already a strict
$\mathcal{F}^F$-core. -/
theorem isStrictCore_of_isCore (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    {X : Finset V} (hX : IsCore (residualTightFamily G E_l l F) X) :
    IsStrictCore G.terminals (residualTightFamily G E_l l F) X := by
  rcases hX with ⟨hXmem, C, ⟨hCmin, hCsub⟩, huniq⟩
  refine ⟨hXmem, C, hCmin, ?_⟩
  ext t
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨htX, htT⟩
    have hYmem := sdiff_terminals_mem_residualTightFamily G hT hEl hF hXmem htX htT
    obtain ⟨D, hDmin, hDsub⟩ := exists_minimal_subset hYmem
    have hDC : D = C := huniq D ⟨hDmin, hDsub.trans Finset.sdiff_subset⟩
    subst hDC
    obtain ⟨s, hs⟩ := (residualTightFamily_isTIntersecting G hEl F).nonempty_inter D
      (minimalElements_subset _ hDmin)
    rw [Finset.mem_inter] at hs
    have hsY := hDsub hs.1
    rw [Finset.mem_sdiff, Finset.mem_erase] at hsY
    have hst : s = t := by
      by_contra hne
      exact hsY.2 ⟨hne, hs.2⟩
    exact ⟨hst ▸ hs.1, htT⟩
  · rintro ⟨htC, htT⟩
    exact ⟨hCsub htC, htT⟩

/-- Under `TerminalsZeroOutDeg`, the families of $\mathcal{F}^F$-cores and strict
$\mathcal{F}^F$-cores coincide. -/
theorem coreFamily_eq_strictCoreFamily (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l) :
    coreFamily (residualTightFamily G E_l l F) =
      strictCoreFamily G.terminals (residualTightFamily G E_l l F) := by
  ext X
  rw [mem_coreFamily_iff, mem_strictCoreFamily_iff]
  exact ⟨isStrictCore_of_isCore G hT hEl hF,
    (residualTightFamily_isTIntersecting G hEl F).isCore_of_isStrictCore⟩

end PaperFamilies

section MinCutCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Claim `c:minCuts` (cut equivalence, `main.tex:685-687`)**: for every $t \in T$, there exists
a tight set $X \in \mathcal{F}^F$ containing $t$ if and only if the minimum $rt$-cut in
$(V, E_\ell \cup F)$ has capacity $\ell$. -/
theorem exists_residualTight_containing_iff_minCut_eq (G : KDSTInstance V)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    {t : V} (ht : t ∈ G.terminals) :
    (∃ X ∈ residualTightFamily G E_l l F, t ∈ X) ↔
      (∃ X : Finset V, G.root ∉ X ∧ t ∈ X ∧ (enteringEdges (E_l ∪ F) X).card = l) ∧
        (∀ X : Finset V, G.root ∉ X → t ∈ X → l ≤ (enteringEdges (E_l ∪ F) X).card) := by
  have hdisj : Disjoint E_l F := by
    rw [Finset.disjoint_right]
    intro e heF
    exact (Finset.mem_sdiff.mp (hF heF)).2
  have hEl_cuts := ((isFeasibleKDST_iff_forall_cut G l E_l).mp
    (KDSTInstance.isOutconnected_iff.mp hEl)).2
  have hge : ∀ X : Finset V, G.root ∉ X → t ∈ X → l ≤ (enteringEdges (E_l ∪ F) X).card := by
    intro X hrX htX
    rw [card_enteringEdges_union_of_disjoint hdisj]
    have hElX := hEl_cuts X (mem_targetFamily.mpr ⟨hrX, ⟨t, Finset.mem_inter.mpr ⟨htX, ht⟩⟩⟩)
    omega
  constructor
  · rintro ⟨X, hX, htX⟩
    rw [mem_residualTightFamily, mem_tightFamily, mem_targetFamily] at hX
    refine ⟨⟨X, hX.1.1.1, htX, ?_⟩, hge⟩
    rw [card_enteringEdges_union_of_disjoint hdisj, hX.1.2, hX.2, Finset.card_empty, Nat.add_zero]
  · rintro ⟨⟨X, hrX, htX, hcard⟩, _⟩
    rw [card_enteringEdges_union_of_disjoint hdisj] at hcard
    have hElX := hEl_cuts X (mem_targetFamily.mpr ⟨hrX, ⟨t, Finset.mem_inter.mpr ⟨htX, ht⟩⟩⟩)
    have hEl_eq : (enteringEdges E_l X).card = l := by omega
    have hF0 : (enteringEdges F X).card = 0 := by omega
    exact ⟨X, mem_residualTightFamily.mpr
      ⟨mem_tightFamily.mpr ⟨mem_targetFamily.mpr ⟨hrX, ⟨t, Finset.mem_inter.mpr ⟨htX, ht⟩⟩⟩,
        hEl_eq⟩, Finset.card_eq_zero.mp hF0⟩, htX⟩

/-- Reversed unit-capacity flow network on `Fin n` for an edge set `H`, with source `t` and sink
`r`. An `s`-`t` cut `X` in `revUnitNetwork H r t` is a sink-side `r`-`t` cut in `(V, H)` with
cut capacity equal to `|ϱ_H(X)|`. -/
@[expose] def revUnitNetwork {n : ℕ} (H : Finset (Fin n × Fin n)) (r t : Fin n) :
    Network (Fin n) where
  cap u v := if (v, u) ∈ H then 1 else 0
  s := t
  t := r

/-- Capacity projection of `revUnitNetwork`. -/
theorem revUnitNetwork_cap {n : ℕ} (H : Finset (Fin n × Fin n)) (r t u v : Fin n) :
    (revUnitNetwork H r t).cap u v = if (v, u) ∈ H then 1 else 0 := by
  rfl

/-- The cut capacity of `X` in `revUnitNetwork H r t` equals `|enteringEdges H X|`. -/
theorem cutCapacity_revUnitNetwork {n : ℕ} (H : Finset (Fin n × Fin n)) (r t : Fin n)
    (X : Finset (Fin n)) :
    (revUnitNetwork H r t).cutCapacity X = (enteringEdges H X).card := by
  unfold Network.cutCapacity revUnitNetwork
  simp only
  have h1 : ∀ u ∈ X, (∑ v ∈ Finset.univ \ X, if (v, u) ∈ H then 1 else 0) =
      ((Finset.univ \ X).filter (fun v ↦ (v, u) ∈ H)).card := by
    intro u _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1]
  have hcard : (enteringEdges H X).card =
      ∑ u ∈ X, ((Finset.univ \ X).filter (fun v ↦ (v, u) ∈ H)).card := by
    have hbi : enteringEdges H X =
        X.biUnion (fun u ↦
          ((Finset.univ \ X).filter (fun v ↦ (v, u) ∈ H)).image (fun v ↦ (v, u))) := by
      ext ⟨v, u⟩
      simp only [mem_enteringEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hvu, hvX, huX⟩
        exact ⟨u, huX, v, ⟨hvX, hvu⟩, rfl, rfl⟩
      · rintro ⟨u', hu'X, v', ⟨hv'X, hv'u'⟩, rfl, rfl⟩
        exact ⟨hv'u', hv'X, hu'X⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨v₂, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  exact hcard.symm

/-- For any maximum flow `f` in `N`, `f.reachableCut` is contained in every minimum `s`-`t` cut
of `N`. -/
theorem reachableCut_subset_of_isMinCut {n : ℕ} {N : Network (Fin n)} {f : N.Flow}
    (hf : f.IsMaxFlow) (hst : N.s ≠ N.t) {Y : Finset (Fin n)} (hY : N.IsMinCut Y) :
    f.reachableCut ⊆ Y := by
  have hno : ¬ ∃ p, f.IsAugmentingPath p :=
    (Network.Flow.isMaxFlow_iff_not_exists_augmentingPath f hst).mp hf
  have hrc_cut : N.IsCut f.reachableCut := Network.Flow.reachableCut_isCut f hno
  have hval_rc : f.value = (N.cutCapacity f.reachableCut : ℤ) :=
    Network.Flow.value_eq_cutCapacity_reachableCut f hno
  have hle_Y : N.cutCapacity Y ≤ N.cutCapacity f.reachableCut := hY.2 f.reachableCut hrc_cut
  have hle_val : f.value ≤ (N.cutCapacity Y : ℤ) := by
    rw [f.value_eq_netFlow_across_cut hY.1]
    have h1 : (∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (f u v : ℤ)) ≤ (N.cutCapacity Y : ℤ) := by
      unfold Network.cutCapacity
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      exact_mod_cast f.le_cap u v
    have h2 : 0 ≤ ∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (f v u : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    omega
  have hval_Y : f.value = (N.cutCapacity Y : ℤ) := by omega
  have hzero : ∀ u ∈ Y, ∀ v ∈ Finset.univ \ Y, f.resCap u v = 0 := by
    have hnet := f.value_eq_netFlow_across_cut hY.1
    rw [hval_Y] at hnet
    have hcap : (N.cutCapacity Y : ℤ) = ∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (N.cap u v : ℤ) := by
      unfold Network.cutCapacity
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Nat.cast_sum]
    have hsum :
        ∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, ((N.cap u v : ℤ) - (f u v : ℤ) + (f v u : ℤ)) =
          (∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (N.cap u v : ℤ)) -
            (∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (f u v : ℤ)) +
            (∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, (f v u : ℤ)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdiff :
        ∑ u ∈ Y, ∑ v ∈ Finset.univ \ Y, ((N.cap u v : ℤ) - (f u v : ℤ) + (f v u : ℤ)) = 0 := by
      omega
    have hnn : ∀ u ∈ Y, ∀ v ∈ Finset.univ \ Y,
        0 ≤ (N.cap u v : ℤ) - (f u v : ℤ) + (f v u : ℤ) := by
      intro u _ v _
      have hle := f.le_cap u v
      omega
    intro u hu v hv
    have hu0 :
        ∑ v' ∈ Finset.univ \ Y, ((N.cap u v' : ℤ) - (f u v' : ℤ) + (f v' u : ℤ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u' hu' ↦
        Finset.sum_nonneg (fun v' hv' ↦ hnn u' hu' v' hv'))).mp hdiff u hu
    have hv0 : (N.cap u v : ℤ) - (f u v : ℤ) + (f v u : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v' hv' ↦ hnn u hu v' hv')).mp hu0 v hv
    have hres := f.resCap_coe u v
    omega
  intro v hv
  have hreach : f.ResReachable N.s v := (f.mem_reachableCut_iff v).mp hv
  clear hv
  induction hreach with
  | refl => exact hY.1.1
  | @tail b c _ hstep ih =>
    by_contra hcY
    have h0 := hzero b ih c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcY⟩)
    omega

/-- Computable polynomial-time procedure (Claim `c:minCuts`, `main.tex:685-687`) computing $C_t$
via `edmondsKarpDense` on the reversed unit-capacity network of $(V, E_\ell \cup F)$. Returns
`some C_t` if a tight set containing $t$ exists, and `none` otherwise. -/
def computeMinTightSet {n : ℕ} (G : KDSTInstance (Fin n)) (E_l F : Finset (Fin n × Fin n))
    (l : ℕ) (t : Fin n) : Option (Finset (Fin n)) :=
  let out := edmondsKarpDense (revUnitNetwork (E_l ∪ F) G.root t)
  if out.flow.value = (l : ℤ) then some out.cut else none

/-- **Correctness and polynomial augmentation bound of `computeMinTightSet`** (Claim `c:minCuts`,
`main.tex:685-687`): `computeMinTightSet` decides in $\le n^3$ Edmonds–Karp augmentations whether
a tight set containing $t \in T$ exists, and when it does, returns the exact unique
inclusion-minimal tight set `minSetContaining (residualTightFamily G E_l l F) t`. -/
theorem computeMinTightSet_spec {n : ℕ} (G : KDSTInstance (Fin n))
    {E_l F : Finset (Fin n × Fin n)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hF : F ⊆ G.edges \ E_l) {t : Fin n} (ht : t ∈ G.terminals) :
    let out := edmondsKarpDense (revUnitNetwork (E_l ∪ F) G.root t)
    out.augmentations ≤ n * (revUnitNetwork (E_l ∪ F) G.root t).posArcs.card ∧
      ((∃ X ∈ residualTightFamily G E_l l F, t ∈ X) ↔
        computeMinTightSet G E_l F l t =
          some (minSetContaining (residualTightFamily G E_l l F) t)) ∧
      ((¬ ∃ X ∈ residualTightFamily G E_l l F, t ∈ X) ↔
        computeMinTightSet G E_l F l t = none) := by
  have htr : t ≠ G.root := fun h ↦ G.root_not_mem_terminals (h ▸ ht)
  have hEK := edmondsKarpDense_correct (N := revUnitNetwork (E_l ∪ F) G.root t) htr
  rcases hEK with ⟨hmax, hmincut, hval, hrc, _, haug⟩
  have hdisj : Disjoint E_l F := by
    rw [Finset.disjoint_right]
    intro e heF
    exact (Finset.mem_sdiff.mp (hF heF)).2
  have hEl_cuts := ((isFeasibleKDST_iff_forall_cut G l E_l).mp
    (KDSTInstance.isOutconnected_iff.mp hEl)).2
  set out := edmondsKarpDense (revUnitNetwork (E_l ∪ F) G.root t) with hout
  have hcut_ge : l ≤ (revUnitNetwork (E_l ∪ F) G.root t).cutCapacity out.cut := by
    rw [cutCapacity_revUnitNetwork, card_enteringEdges_union_of_disjoint hdisj]
    have hU : out.cut ∈ targetFamily G :=
      mem_targetFamily.mpr ⟨hmincut.1.2, ⟨t, Finset.mem_inter.mpr ⟨hmincut.1.1, ht⟩⟩⟩
    have := hEl_cuts out.cut hU
    omega
  have hiff_eq : (∃ X ∈ residualTightFamily G E_l l F, t ∈ X) ↔ out.flow.value = (l : ℤ) := by
    rw [exists_residualTight_containing_iff_minCut_eq G hEl hF ht]
    constructor
    · rintro ⟨⟨X, hrX, htX, hcardX⟩, _⟩
      have hXcut : (revUnitNetwork (E_l ∪ F) G.root t).IsCut X := ⟨htX, hrX⟩
      have hle := hmincut.2 X hXcut
      rw [cutCapacity_revUnitNetwork, cutCapacity_revUnitNetwork] at hle
      have hle' : (revUnitNetwork (E_l ∪ F) G.root t).cutCapacity out.cut ≤ l := by
        rw [cutCapacity_revUnitNetwork]
        omega
      have hcap_eq : (revUnitNetwork (E_l ∪ F) G.root t).cutCapacity out.cut = l := by omega
      rw [hval, hcap_eq]
    · intro hval_eq
      refine ⟨⟨out.cut, hmincut.1.2, hmincut.1.1, ?_⟩, ?_⟩
      · rw [← cutCapacity_revUnitNetwork (E_l ∪ F) G.root t out.cut]
        omega
      · intro X hrX htX
        rw [card_enteringEdges_union_of_disjoint hdisj]
        have := hEl_cuts X (mem_targetFamily.mpr ⟨hrX, ⟨t, Finset.mem_inter.mpr ⟨htX, ht⟩⟩⟩)
        omega
  refine ⟨haug, ?_, ?_⟩
  · constructor
    · intro hex
      have hveq : out.flow.value = (l : ℤ) := hiff_eq.mp hex
      unfold computeMinTightSet
      rw [← hout]
      simp only [hveq, ↓reduceIte, Option.some.injEq]
      have h𝒢 := residualTightFamily_isTIntersecting G hEl F
      obtain ⟨hCtmem, htCt, hCtsub⟩ := h𝒢.minSetContaining_spec ht hex
      have hCt_isMin : (revUnitNetwork (E_l ∪ F) G.root t).IsMinCut
          (minSetContaining (residualTightFamily G E_l l F) t) := by
        rw [mem_residualTightFamily, mem_tightFamily, mem_targetFamily] at hCtmem
        refine ⟨⟨htCt, hCtmem.1.1.1⟩, fun Y hY ↦ ?_⟩
        rw [cutCapacity_revUnitNetwork, cutCapacity_revUnitNetwork,
          card_enteringEdges_union_of_disjoint hdisj, hCtmem.1.2, hCtmem.2, Finset.card_empty,
          Nat.add_zero]
        have hU : Y ∈ targetFamily G :=
          mem_targetFamily.mpr ⟨hY.2, ⟨t, Finset.mem_inter.mpr ⟨hY.1, ht⟩⟩⟩
        rw [card_enteringEdges_union_of_disjoint hdisj]
        have := hEl_cuts Y hU
        omega
      have hsub1 : out.cut ⊆ minSetContaining (residualTightFamily G E_l l F) t :=
        hrc ▸ reachableCut_subset_of_isMinCut hmax htr hCt_isMin
      have hout_mem : out.cut ∈ residualTightFamily G E_l l F := by
        have hcap_l : (enteringEdges (E_l ∪ F) out.cut).card = l := by
          rw [← cutCapacity_revUnitNetwork (E_l ∪ F) G.root t out.cut]
          omega
        rw [card_enteringEdges_union_of_disjoint hdisj] at hcap_l
        have hU : out.cut ∈ targetFamily G :=
          mem_targetFamily.mpr ⟨hmincut.1.2, ⟨t, Finset.mem_inter.mpr ⟨hmincut.1.1, ht⟩⟩⟩
        have hEl_out := hEl_cuts out.cut hU
        have hEl_eq : (enteringEdges E_l out.cut).card = l := by omega
        have hF0 : (enteringEdges F out.cut).card = 0 := by omega
        exact mem_residualTightFamily.mpr
          ⟨mem_tightFamily.mpr ⟨hU, hEl_eq⟩, Finset.card_eq_zero.mp hF0⟩
      have hsub2 : minSetContaining (residualTightFamily G E_l l F) t ⊆ out.cut :=
        hCtsub out.cut hout_mem hmincut.1.1
      exact Finset.Subset.antisymm hsub1 hsub2
    · intro hsome
      unfold computeMinTightSet at hsome
      rw [← hout] at hsome
      by_contra hno
      have hne : out.flow.value ≠ (l : ℤ) := fun h ↦ hno (hiff_eq.mpr h)
      simp only [hne, ↓reduceIte, reduceCtorEq] at hsome
  · constructor
    · intro hno
      have hne : out.flow.value ≠ (l : ℤ) := fun h ↦ hno (hiff_eq.mpr h)
      unfold computeMinTightSet
      rw [← hout]
      simp only [hne, ↓reduceIte]
    · intro hnone hex
      have hveq : out.flow.value = (l : ℤ) := hiff_eq.mp hex
      unfold computeMinTightSet at hnone
      rw [← hout] at hnone
      simp only [hveq, ↓reduceIte, reduceCtorEq] at hnone

end MinCutCharacterization

end Papers.arxiv_2407_07543
