module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowCycle
public import PaperLib.Combinatorics.SetFamily.ForkFree
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for Boolean Sublattice Component Bounds

This module defines the shared combinatorial objects, extremal quantities, Lubell functions,
two-layer edge densities, diamond intervals, and upward/downward boundary operators for the
formalization of Galliano and Kang, *Largest component in Boolean sublattices* (`arXiv:2411.07985`).

## Main declarations

- `Papers.arxiv_2411_07985.compGraph`, `hasMaxComponentOrder`, `compFinset`, `IsDisconnected`:
  the comparability graph $G_{\mathcal{F}}$, component-order bounds, and disconnectedness.
- `Papers.arxiv_2411_07985.la`, `laMid`: the extremal thresholds $\mathrm{La}(n, t)$ and
  $\mathrm{La}(n, t, k)$.
- `Papers.arxiv_2411_07985.permMeetsCount`, `lubell`, `lubellStar`, `lubellStarMid`,
  `meetingPerms`, `exactMeetingPerms`, `avgLubell`: the Lubell function $\Lambda(n, \mathcal{F})$,
  its maximum $\Lambda^\star(n, t)$, and the restricted average
  $\overline{\Lambda}(n, \mathcal{F})$.
- `Papers.arxiv_2411_07985.IsSkipless`, `IsSkipOf`: skipless families in the Boolean lattice.
- `Papers.arxiv_2411_07985.bipartiteEdges`, `xiStar`, `xiStarLe`, `madStar`: two-layer
  comparable-pair density $\xi^\star_n$ (exact and bounded-order) and rainbow-cycle-free
  maximum average degree $\mathrm{D}^\star(t, \mathcal{O}^\star)$.
- `Papers.arxiv_2411_07985.diamondInterval`, `IsDiamond`, `MainConjecture`,
  `maxTwoLayerPairs`: diamond intervals, the main component-order conjecture, and Question 5.1.
- `Papers.arxiv_2411_07985.upClosure`, `downClosure`, `downLayer`, `fPlus`, `fMinus`:
  superset/subset closures and minimal/maximal excluded sets.

## Source correspondence

Corresponds to `condsperner.tex` (`arXiv:2411.07985`, 17 March 2025):
- Section 1 (`\label{main conjecture}`): `MainConjecture`, `la`.
- Subsection 1.1 (`\label{sub:prelim}`): `compGraph`, `IsDisconnected`.
- Subsection 2.1 (`\label{sub:lubell}`): `permMeetsCount`, `lubell`, `lubellStar`.
- Subsection 2.2 (`\label{sub:reduction}`): `IsSkipless`, `IsSkipOf`, `laMid`, `lubellStarMid`,
  `meetingPerms`, `exactMeetingPerms`, `avgLubell`, `bipartiteEdges`, `xiStar`, `xiStarLe`.
- Subsection 2.3 (`\label{sub:xistar}`, `\label{question 5.1}`): `maxTwoLayerPairs`, `madStar`.
- Subsection 3.1 (`\label{sub:BLYM}`): `diamondInterval`, `IsDiamond`.
- Section 4 (`\label{sec:connected}`): `upClosure`, `downClosure`, `downLayer`, `fPlus`, `fMinus`.

## Formalization notes

See `README.md#formalization-notes` for details on the exact-order vs bounded-order
definition of $\xi^\star_n$ (`xiStar` vs `xiStarLe`) and the index upper bound $n + 1$ in
`avgLubell` vs $n$ in `condsperner.tex`.
-/

public section

namespace Papers.arxiv_2411_07985

open Finset

/-! ### 1. Comparability Graph and Component Orders -/

section ComparabilityGraph

/-- The undirected comparability graph $G_{\mathcal{F}}$ on a family
$\mathcal{F} \subseteq 2^{[n]}$, in which distinct sets $X, Y \in \mathcal{F}$ are adjacent
if and only if $X \subseteq Y$ or $Y \subseteq X$. -/
abbrev compGraph {n : ℕ} (ℱ : Finset (Finset (Fin n))) : SimpleGraph ↥ℱ :=
  Order.comparabilityGraph ↥ℱ

/-- Adjacency in `compGraph ℱ` holds between distinct members iff one is a subset of the other. -/
theorem compGraph_adj_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {x y : ↥ℱ} :
    (compGraph ℱ).Adj x y ↔ x ≠ y ∧ (x.1 ⊆ y.1 ∨ y.1 ⊆ x.1) := by
  rw [Order.comparabilityGraph_adj]
  constructor
  · rintro (h | h)
    · exact ⟨h.ne, Or.inl h.le⟩
    · exact ⟨h.ne', Or.inr h.le⟩
  · rintro ⟨hne, h | h⟩
    · exact Or.inl (lt_of_le_of_ne (show x ≤ y from h) hne)
    · exact Or.inr (lt_of_le_of_ne (show y ≤ x from h) hne.symm)

/-- A family $\mathcal{F} \subseteq 2^{[n]}$ has maximum component order at most $t$ if every
connected component of $G_{\mathcal{F}}$ has cardinality at most $t$. -/
def hasMaxComponentOrder {n : ℕ} (ℱ : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  ∀ C : (compGraph ℱ).ConnectedComponent, Nat.card C.supp ≤ t

/-- Definitional expansion of `hasMaxComponentOrder`. -/
theorem hasMaxComponentOrder_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (t : ℕ) :
    hasMaxComponentOrder ℱ t =
      ∀ C : (compGraph ℱ).ConnectedComponent, Nat.card C.supp ≤ t := by
  rw [hasMaxComponentOrder]

/-- Characterization of `hasMaxComponentOrder`. -/
@[simp, grind =]
theorem hasMaxComponentOrder_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {t : ℕ} :
    hasMaxComponentOrder ℱ t ↔
      ∀ C : (compGraph ℱ).ConnectedComponent, Nat.card C.supp ≤ t := by
  rw [hasMaxComponentOrder]

/-- The finset of elements of `ℱ` belonging to a connected component `C` of `compGraph ℱ`. -/
noncomputable def compFinset {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (C : (compGraph ℱ).ConnectedComponent) : Finset (Finset (Fin n)) :=
  let _ := Classical.decEq (compGraph ℱ).ConnectedComponent
  ℱ.filter fun F ↦ ∃ hF : F ∈ ℱ, (compGraph ℱ).connectedComponentMk ⟨F, hF⟩ = C

/-- Definitional expansion of `compFinset`. -/
theorem compFinset_def {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (C : (compGraph ℱ).ConnectedComponent) :
    compFinset ℱ C =
      let _ := Classical.decEq (compGraph ℱ).ConnectedComponent
      ℱ.filter fun F ↦ ∃ hF : F ∈ ℱ, (compGraph ℱ).connectedComponentMk ⟨F, hF⟩ = C := by
  rw [compFinset]

/-- Membership characterization for `compFinset`. -/
@[simp, grind =]
theorem mem_compFinset_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {C : (compGraph ℱ).ConnectedComponent} {F : Finset (Fin n)} :
    F ∈ compFinset ℱ C ↔ ∃ hF : F ∈ ℱ, (compGraph ℱ).connectedComponentMk ⟨F, hF⟩ = C := by
  classical
  rw [compFinset_def]
  simp only [mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hF, hC⟩ ↦ ⟨hF, hF, hC⟩⟩

/-- Every `compFinset ℱ C` is a subset of `ℱ`. -/
theorem compFinset_subset {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (C : (compGraph ℱ).ConnectedComponent) : compFinset ℱ C ⊆ ℱ := fun _ hF ↦
  (mem_compFinset_iff.mp hF).1

/-- Every `compFinset ℱ C` is nonempty. -/
theorem compFinset_nonempty {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (C : (compGraph ℱ).ConnectedComponent) : (compFinset ℱ C).Nonempty := by
  obtain ⟨⟨F, hF⟩, hmk⟩ := C.exists_rep
  exact ⟨F, mem_compFinset_iff.mpr ⟨hF, hmk⟩⟩

/-- Distinct connected components induce disjoint `compFinset`s. -/
theorem compFinset_disjoint {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    {C₁ C₂ : (compGraph ℱ).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compFinset ℱ C₁) (compFinset ℱ C₂) := by
  rw [disjoint_left]
  intro F h₁ h₂
  obtain ⟨_, hc₁⟩ := mem_compFinset_iff.mp h₁
  obtain ⟨_, hc₂⟩ := mem_compFinset_iff.mp h₂
  exact hne (hc₁.symm.trans hc₂)

/-- The cardinality of `compFinset ℱ C` equals `Nat.card C.supp`. -/
theorem card_compFinset_eq_natCard_supp {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (C : (compGraph ℱ).ConnectedComponent) :
    (compFinset ℱ C).card = Nat.card C.supp := by
  classical
  let e : ↥(compFinset ℱ C) ≃ C.supp :=
    { toFun := fun ⟨F, hF⟩ ↦ ⟨⟨F, (mem_compFinset_iff.mp hF).1⟩, (mem_compFinset_iff.mp hF).2⟩
      invFun := fun ⟨⟨F, hF⟩, hC⟩ ↦ ⟨F, mem_compFinset_iff.mpr ⟨hF, hC⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard

/-- `hasMaxComponentOrder ℱ t` holds iff every `compFinset ℱ C` has card at most `t`. -/
theorem hasMaxComponentOrder_iff_card_compFinset {n : ℕ} {ℱ : Finset (Finset (Fin n))} {t : ℕ} :
    hasMaxComponentOrder ℱ t ↔
      ∀ C : (compGraph ℱ).ConnectedComponent, (compFinset ℱ C).card ≤ t := by
  simp [card_compFinset_eq_natCard_supp]

/-- `hasMaxComponentOrder` holds for the empty family for any `t`. -/
theorem hasMaxComponentOrder_empty (n t : ℕ) :
    hasMaxComponentOrder (∅ : Finset (Finset (Fin n))) t := by
  rw [hasMaxComponentOrder_def]
  intro C
  obtain ⟨⟨F, hF⟩, _⟩ := C.exists_rep
  exact absurd hF (Finset.notMem_empty F)

/-- `hasMaxComponentOrder` is downward closed under inclusion of families. -/
theorem hasMaxComponentOrder_mono {n t : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (hsub : ℱ₁ ⊆ ℱ₂) (h₂ : hasMaxComponentOrder ℱ₂ t) : hasMaxComponentOrder ℱ₁ t := by
  rw [hasMaxComponentOrder_iff_card_compFinset] at h₂ ⊢
  intro C₁
  obtain ⟨F₀, hF₀⟩ := compFinset_nonempty ℱ₁ C₁
  have hF₀₁ : F₀ ∈ ℱ₁ := compFinset_subset ℱ₁ C₁ hF₀
  let C₂ := (compGraph ℱ₂).connectedComponentMk ⟨F₀, hsub hF₀₁⟩
  let φ : compGraph ℱ₁ →g compGraph ℱ₂ :=
    { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
      map_rel' := fun {a b} hadj ↦ compGraph_adj_iff.mpr
        ⟨fun heq ↦ (compGraph_adj_iff.mp hadj).1 (Subtype.ext (Subtype.mk.inj heq)),
         (compGraph_adj_iff.mp hadj).2⟩ }
  have hC₁_sub : compFinset ℱ₁ C₁ ⊆ compFinset ℱ₂ C₂ := by
    intro F hF
    obtain ⟨hF₁, hc₁⟩ := mem_compFinset_iff.mp hF
    obtain ⟨_, hc₀⟩ := mem_compFinset_iff.mp hF₀
    have hreach₁ : (compGraph ℱ₁).Reachable ⟨F, hF₁⟩ ⟨F₀, hF₀₁⟩ :=
      SimpleGraph.ConnectedComponent.exact (hc₁.trans hc₀.symm)
    exact mem_compFinset_iff.mpr
      ⟨hsub hF₁, SimpleGraph.ConnectedComponent.sound (hreach₁.map φ)⟩
  exact (Finset.card_le_card hC₁_sub).trans (h₂ C₂)

/-- A family $\mathcal{F} \subseteq 2^{[n]}$ has disconnected comparability graph $G_{\mathcal{F}}$
if $G_{\mathcal{F}}$ is not preconnected. -/
def IsDisconnected {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ¬ (compGraph ℱ).Preconnected

/-- Definitional expansion of `IsDisconnected`. -/
theorem isDisconnected_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsDisconnected ℱ = ¬ (compGraph ℱ).Preconnected := by
  rw [IsDisconnected]

/-- `IsDisconnected ℱ` iff there exist two members of `ℱ` not reachable from each other in
`compGraph ℱ`. -/
@[simp, grind =]
theorem isDisconnected_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsDisconnected ℱ ↔ ∃ x y : ↥ℱ, ¬ (compGraph ℱ).Reachable x y := by
  simp [isDisconnected_def, SimpleGraph.Preconnected]

end ComparabilityGraph

/-! ### 2. Extremal Functions `La(n, t)` and `La(n, t, k)` -/

section ExtremalLa

/-- The extremal number $\mathrm{La}(n, t)$: maximum cardinality of a family
$\mathcal{F} \subseteq 2^{[n]}$ whose comparability graph $G_{\mathcal{F}}$ has all connected
components of order at most $t$. -/
noncomputable def la (n t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ ℱ.card = m}

/-- Definitional expansion of `la`. -/
theorem la_def (n t : ℕ) :
    la n t =
      sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ ℱ.card = m} := by
  rw [la]

private lemma bddAbove_la_set (n t : ℕ) :
    BddAbove {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ ℱ.card = m} :=
  ⟨2 ^ n, fun _ ⟨ℱ, _, hcard⟩ ↦ hcard ▸ (ℱ.card_le_univ.trans_eq (by simp))⟩

private lemma nonempty_la_set (n t : ℕ) :
    {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ ℱ.card = m}.Nonempty :=
  ⟨0, ∅, hasMaxComponentOrder_empty n t, rfl⟩

/-- Attainment of `la n t`. -/
theorem exists_hasMaxComponentOrder_card_eq_la (n t : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ ℱ.card = la n t := by
  rw [la_def]
  exact Nat.sSup_mem (nonempty_la_set n t) (bddAbove_la_set n t)

/-- Any family with component order at most `t` has cardinality at most `la n t`. -/
theorem card_le_la {n t : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : hasMaxComponentOrder ℱ t) : ℱ.card ≤ la n t := by
  rw [la_def]
  exact le_csSup (bddAbove_la_set n t) ⟨ℱ, hℱ, rfl⟩

/-- Universal upper bound principle for `la n t`. -/
theorem la_le {n t m : ℕ}
    (h : ∀ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t → ℱ.card ≤ m) :
    la n t ≤ m := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_hasMaxComponentOrder_card_eq_la n t
  exact hcard ▸ h ℱ hℱ

/-- Monotonicity of `la n t` in `t`. -/
theorem la_mono_right (n : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : la n t₁ ≤ la n t₂ :=
  la_le fun _ hℱ ↦ card_le_la fun C ↦ (hℱ C).trans ht

/-- The layer-restricted extremal number $\mathrm{La}(n, t, k)$: maximum cardinality of a family
$\mathcal{F} \subseteq 2^{[n]}$ with component order at most $t$ and $k \le |F| \le n - k$ for
every $F \in \mathcal{F}$. -/
noncomputable def laMid (n t k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)),
    hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = m}

/-- Definitional expansion of `laMid`. -/
theorem laMid_def (n t k : ℕ) :
    laMid n t k = sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)),
      hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = m} := by
  rw [laMid]

private lemma bddAbove_laMid_set (n t k : ℕ) :
    BddAbove {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)),
      hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = m} :=
  ⟨2 ^ n, fun _ ⟨ℱ, _, _, hcard⟩ ↦ hcard ▸ (ℱ.card_le_univ.trans_eq (by simp))⟩

private lemma nonempty_laMid_set (n t k : ℕ) :
    {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)),
      hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = m}.Nonempty :=
  ⟨0, ∅, hasMaxComponentOrder_empty n t, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩

/-- Attainment of `laMid n t k`. -/
theorem exists_hasMaxComponentOrder_card_eq_laMid (n t k : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧
        ℱ.card = laMid n t k := by
  rw [laMid_def]
  exact Nat.sSup_mem (nonempty_laMid_set n t k) (bddAbove_laMid_set n t k)

/-- Upper bound for any layer-restricted family with bounded component order. -/
theorem card_le_laMid {n t k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : hasMaxComponentOrder ℱ t) (hmid : ∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) :
    ℱ.card ≤ laMid n t k := by
  rw [laMid_def]
  exact le_csSup (bddAbove_laMid_set n t k) ⟨ℱ, hℱ, hmid, rfl⟩

/-- Universal upper bound principle for `laMid n t k`. -/
theorem laMid_le {n t k m : ℕ}
    (h : ∀ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t →
      (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) → ℱ.card ≤ m) :
    laMid n t k ≤ m := by
  obtain ⟨ℱ, hℱ, hmid, hcard⟩ := exists_hasMaxComponentOrder_card_eq_laMid n t k
  exact hcard ▸ h ℱ hℱ hmid

/-- Splitting `la n t` by `laMid n t k` and the excluded outer layers. -/
theorem la_le_laMid_add_outer (n t k : ℕ) :
    la n t ≤ laMid n t k +
      ((Finset.univ : Finset (Finset (Fin n))).filter
        fun X ↦ X.card < k ∨ n - k < X.card).card := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_hasMaxComponentOrder_card_eq_la n t
  let ℱmid := ℱ.filter fun X ↦ k ≤ X.card ∧ X.card ≤ n - k
  let ℱout := ℱ.filter fun X ↦ ¬ (k ≤ X.card ∧ X.card ≤ n - k)
  have hunion : ℱmid ∪ ℱout = ℱ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint ℱmid ℱout := Finset.disjoint_filter_filter_not _ _ _
  have hmid_le : ℱmid.card ≤ laMid n t k :=
    card_le_laMid (hasMaxComponentOrder_mono (Finset.filter_subset _ _) hℱ)
      fun F hF ↦ (Finset.mem_filter.mp hF).2
  have hout_sub : ℱout ⊆ (Finset.univ : Finset (Finset (Fin n))).filter
      fun X ↦ X.card < k ∨ n - k < X.card := by
    intro X hX
    have hnot := (Finset.mem_filter.mp hX).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ X, ?_⟩
    omega
  calc la n t = ℱ.card := hcard.symm
    _ = ℱmid.card + ℱout.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
    _ ≤ laMid n t k + _ := Nat.add_le_add hmid_le (Finset.card_le_card hout_sub)

end ExtremalLa

/-! ### 3. Lubell Functions and Permutation Meeting Counts -/

section Lubell

/-- Number of times a permutation `σ : Equiv.Perm (Fin n)` meets `ℱ`, i.e., the number of sets
`F ∈ ℱ` occurring on the maximal chain `Finset.permChain σ`. -/
def permMeetsCount {n : ℕ} (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (ℱ.filter (· ∈ Finset.permChain σ)).card

/-- Definitional expansion of `permMeetsCount`. -/
theorem permMeetsCount_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) :
    permMeetsCount ℱ σ = (ℱ.filter (· ∈ Finset.permChain σ)).card := by
  rw [permMeetsCount]

@[simp, grind =]
theorem permMeetsCount_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMeetsCount (∅ : Finset (Finset (Fin n))) σ = 0 := by
  simp [permMeetsCount_def]

@[simp, grind =]
theorem permMeetsCount_singleton {n : ℕ} (F : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    permMeetsCount ({F} : Finset (Finset (Fin n))) σ =
      if F ∈ Finset.permChain σ then 1 else 0 := by
  rw [permMeetsCount_def, Finset.filter_singleton]
  split_ifs <;> simp

/-- `permMeetsCount` is additive over disjoint unions of families. -/
theorem permMeetsCount_union_of_disjoint {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (hdisj : Disjoint ℱ₁ ℱ₂) (σ : Equiv.Perm (Fin n)) :
    permMeetsCount (ℱ₁ ∪ ℱ₂) σ = permMeetsCount ℱ₁ σ + permMeetsCount ℱ₂ σ := by
  rw [permMeetsCount_def, permMeetsCount_def, permMeetsCount_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

/-- `permMeetsCount` is always at most `n + 1`. -/
theorem permMeetsCount_le_succ {n : ℕ} (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) :
    permMeetsCount ℱ σ ≤ n + 1 := by
  rw [permMeetsCount_def]
  have hsub : ℱ.filter (· ∈ Finset.permChain σ) ⊆ Finset.permChain σ := fun _ hx ↦
    (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_permChain σ)

/-- The Lubell function $\Lambda(n, \mathcal{F}) = \frac{1}{n!} \sum_{\sigma \in S_n} T(\sigma)$.
-/
noncomputable def lubell (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (permMeetsCount ℱ σ : ℝ)) / (n.factorial : ℝ)

/-- Definitional expansion of `lubell`. -/
theorem lubell_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    lubell n ℱ = (∑ σ : Equiv.Perm (Fin n), (permMeetsCount ℱ σ : ℝ)) / (n.factorial : ℝ) := by
  rw [lubell]

@[simp, grind =]
theorem lubell_empty (n : ℕ) : lubell n (∅ : Finset (Finset (Fin n))) = 0 := by
  simp [lubell_def]

/-- `lubell n ℱ` is always nonnegative. -/
theorem lubell_nonneg (n : ℕ) (ℱ : Finset (Finset (Fin n))) : 0 ≤ lubell n ℱ := by
  rw [lubell_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The maximum Lubell value $\Lambda^\star(n, t)$ over families with component order at most $t$.
-/
noncomputable def lubellStar (n t : ℕ) : ℝ :=
  sSup (lubell n '' {ℱ : Finset (Finset (Fin n)) | hasMaxComponentOrder ℱ t})

/-- Definitional expansion of `lubellStar`. -/
theorem lubellStar_def (n t : ℕ) :
    lubellStar n t =
      sSup (lubell n '' {ℱ : Finset (Finset (Fin n)) | hasMaxComponentOrder ℱ t}) := by
  rw [lubellStar]

private lemma finite_lubell_image (n : ℕ) (P : Finset (Finset (Fin n)) → Prop) :
    (lubell n '' {ℱ | P ℱ}).Finite :=
  Set.Finite.image _ (Set.toFinite _)

/-- Attainment of `lubellStar n t`. -/
theorem exists_hasMaxComponentOrder_lubell_eq_lubellStar (n t : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ t ∧ lubell n ℱ = lubellStar n t := by
  classical
  let S : Set ℝ := lubell n '' {ℱ : Finset (Finset (Fin n)) | hasMaxComponentOrder ℱ t}
  have hfin : S.Finite := finite_lubell_image n _
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr
    ⟨lubell n ∅, ∅, hasMaxComponentOrder_empty n t, rfl⟩
  obtain ⟨r, hr, hmax⟩ := hfin.toFinset.exists_max_image id hne
  have hrS : r ∈ S := hfin.mem_toFinset.mp hr
  have hsSup : sSup S = r := le_antisymm
    (csSup_le ⟨r, hrS⟩ fun x hx ↦ hmax x (hfin.mem_toFinset.mpr hx))
    (le_csSup hfin.bddAbove hrS)
  obtain ⟨ℱ, hℱ, hℱeq⟩ := hrS
  exact ⟨ℱ, hℱ, by rw [lubellStar_def, hsSup, hℱeq]⟩

/-- Every family with component order at most `t` has Lubell value at most `lubellStar n t`. -/
theorem lubell_le_lubellStar {n t : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : hasMaxComponentOrder ℱ t) : lubell n ℱ ≤ lubellStar n t := by
  rw [lubellStar_def]
  exact le_csSup (finite_lubell_image n _).bddAbove ⟨ℱ, hℱ, rfl⟩

/-- The layer-restricted maximum Lubell value $\Lambda^\star(n, t, k)$. -/
noncomputable def lubellStarMid (n t k : ℕ) : ℝ :=
  sSup (lubell n '' {ℱ : Finset (Finset (Fin n)) |
    hasMaxComponentOrder ℱ t ∧ ∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k})

/-- Definitional expansion of `lubellStarMid`. -/
theorem lubellStarMid_def (n t k : ℕ) :
    lubellStarMid n t k = sSup (lubell n '' {ℱ : Finset (Finset (Fin n)) |
      hasMaxComponentOrder ℱ t ∧ ∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k}) := by
  rw [lubellStarMid]

/-- Attainment of `lubellStarMid n t k`. -/
theorem exists_hasMaxComponentOrder_lubell_eq_lubellStarMid (n t k : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      hasMaxComponentOrder ℱ t ∧ (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧
        lubell n ℱ = lubellStarMid n t k := by
  classical
  let S : Set ℝ := lubell n '' {ℱ : Finset (Finset (Fin n)) |
    hasMaxComponentOrder ℱ t ∧ ∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k}
  have hfin : S.Finite := finite_lubell_image n _
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr
    ⟨lubell n ∅, ∅, ⟨hasMaxComponentOrder_empty n t, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
      rfl⟩
  obtain ⟨r, hr, hmax⟩ := hfin.toFinset.exists_max_image id hne
  have hrS : r ∈ S := hfin.mem_toFinset.mp hr
  have hsSup : sSup S = r := le_antisymm
    (csSup_le ⟨r, hrS⟩ fun x hx ↦ hmax x (hfin.mem_toFinset.mpr hx))
    (le_csSup hfin.bddAbove hrS)
  obtain ⟨ℱ, hℱ, hℱeq⟩ := hrS
  exact ⟨ℱ, hℱ.1, hℱ.2, by rw [lubellStarMid_def, hsSup, hℱeq]⟩

/-- Upper bound for `lubell n ℱ` in terms of `lubellStarMid`. -/
theorem lubell_le_lubellStarMid {n t k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : hasMaxComponentOrder ℱ t) (hmid : ∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) :
    lubell n ℱ ≤ lubellStarMid n t k := by
  rw [lubellStarMid_def]
  exact le_csSup (finite_lubell_image n _).bddAbove ⟨ℱ, ⟨hℱ, hmid⟩, rfl⟩

/-- The set $S(\mathcal{F})$ of permutations meeting $\mathcal{F}$ at least once. -/
def meetingPerms {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ 1 ≤ permMeetsCount ℱ σ

/-- Definitional expansion of `meetingPerms`. -/
theorem meetingPerms_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    meetingPerms ℱ = Finset.univ.filter fun σ ↦ 1 ≤ permMeetsCount ℱ σ := by
  rw [meetingPerms]

@[simp, grind =]
theorem mem_meetingPerms_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)} :
    σ ∈ meetingPerms ℱ ↔ ∃ F ∈ ℱ, F ∈ Finset.permChain σ := by
  simp [meetingPerms_def, permMeetsCount_def, Finset.Nonempty]

@[simp, grind =]
theorem meetingPerms_empty (n : ℕ) :
    meetingPerms (∅ : Finset (Finset (Fin n))) = ∅ := by
  ext σ; simp

/-- The set $S_i(\mathcal{F})$ of permutations meeting $\mathcal{F}$ exactly $i$ times. -/
def exactMeetingPerms {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ permMeetsCount ℱ σ = i

/-- Definitional expansion of `exactMeetingPerms`. -/
theorem exactMeetingPerms_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i : ℕ) :
    exactMeetingPerms ℱ i = Finset.univ.filter fun σ ↦ permMeetsCount ℱ σ = i := by
  rw [exactMeetingPerms]

@[simp, grind =]
theorem mem_exactMeetingPerms_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {i : ℕ}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ exactMeetingPerms ℱ i ↔ permMeetsCount ℱ σ = i := by
  simp [exactMeetingPerms_def]

/-- The restricted average $\overline{\Lambda}(n, \mathcal{F})$ of the number of times a
permutation $\sigma \in S(\mathcal{F})$ meets $\mathcal{F}$. -/
noncomputable def avgLubell (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  (∑ σ ∈ meetingPerms ℱ, (permMeetsCount ℱ σ : ℝ)) / ((meetingPerms ℱ).card : ℝ)

/-- Definitional expansion of `avgLubell`. -/
theorem avgLubell_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    avgLubell n ℱ =
      (∑ σ ∈ meetingPerms ℱ, (permMeetsCount ℱ σ : ℝ)) / ((meetingPerms ℱ).card : ℝ) := by
  rw [avgLubell]

@[simp, grind =]
theorem avgLubell_empty (n : ℕ) : avgLubell n (∅ : Finset (Finset (Fin n))) = 0 := by
  simp [avgLubell_def]

/-- `avgLubell n ℱ` is nonnegative. -/
theorem avgLubell_nonneg (n : ℕ) (ℱ : Finset (Finset (Fin n))) : 0 ≤ avgLubell n ℱ := by
  rw [avgLubell_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Lubell

/-! ### 4. Skipless Families -/

section Skipless

/-- A set $Y \in 2^{[n]}$ is a *skip* of $\mathcal{F}$ if $Y \notin \mathcal{F}$ and there exist
$X, Z \in \mathcal{F}$ with $X \subseteq Y \subseteq Z$. -/
def IsSkipOf {n : ℕ} (ℱ : Finset (Finset (Fin n))) (Y : Finset (Fin n)) : Prop :=
  Y ∉ ℱ ∧ ∃ X ∈ ℱ, ∃ Z ∈ ℱ, X ⊆ Y ∧ Y ⊆ Z

/-- Definitional expansion of `IsSkipOf`. -/
theorem isSkipOf_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :
    IsSkipOf ℱ Y = (Y ∉ ℱ ∧ ∃ X ∈ ℱ, ∃ Z ∈ ℱ, X ⊆ Y ∧ Y ⊆ Z) := by
  rw [IsSkipOf]

@[simp, grind =]
theorem isSkipOf_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {Y : Finset (Fin n)} :
    IsSkipOf ℱ Y ↔ Y ∉ ℱ ∧ ∃ X ∈ ℱ, ∃ Z ∈ ℱ, X ⊆ Y ∧ Y ⊆ Z := by
  rw [isSkipOf_def]

/-- A family $\mathcal{F} \subseteq 2^{[n]}$ is *skipless* if whenever $X, Z \in \mathcal{F}$
satisfy $X \subseteq Y \subseteq Z$, we have $Y \in \mathcal{F}$. -/
def IsSkipless {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃X Y Z : Finset (Fin n)⦄, X ∈ ℱ → Z ∈ ℱ → X ⊆ Y → Y ⊆ Z → Y ∈ ℱ

/-- Definitional expansion of `IsSkipless`. -/
theorem isSkipless_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsSkipless ℱ = ∀ ⦃X Y Z : Finset (Fin n)⦄, X ∈ ℱ → Z ∈ ℱ → X ⊆ Y → Y ⊆ Z → Y ∈ ℱ := by
  rw [IsSkipless]

/-- `IsSkipless ℱ` holds iff `ℱ` admits no skips. -/
theorem isSkipless_iff_not_exists_isSkipOf {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsSkipless ℱ ↔ ¬ ∃ Y : Finset (Fin n), IsSkipOf ℱ Y := by
  rw [isSkipless_def]
  constructor
  · rintro h ⟨Y, hYn, X, hX, Z, hZ, hXY, hYZ⟩
    exact hYn (h hX hZ hXY hYZ)
  · intro h X Y Z hX hZ hXY hYZ
    by_contra hYn
    exact h ⟨Y, hYn, X, hX, Z, hZ, hXY, hYZ⟩

end Skipless

/-! ### 5. Two-Layer Edge Density and Rainbow-Cycle-Free Average Degree -/

section TwoLayerAndRainbow

/-- The number of comparable pairs $\xi(\mathcal{A}, \mathcal{B})$ between a lower-layer family
$\mathcal{A}$ and an upper-layer family $\mathcal{B}$. -/
def bipartiteEdges {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : ℕ :=
  ((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⊆ p.2).card

/-- Definitional expansion of `bipartiteEdges`. -/
theorem bipartiteEdges_def {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    bipartiteEdges 𝒜 ℬ = ((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⊆ p.2).card := by
  rw [bipartiteEdges]

/-- Exact-order two-layer average degree $\xi^\star_n(m)$ over pairs $(\mathcal{A}, \mathcal{B})$
on two consecutive layers with $|\mathcal{A}| + |\mathcal{B}| = m$ (returning `0` when $m = 0$ or
no such pair exists). -/
noncomputable def xiStar (n m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
    k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
      𝒜.card + ℬ.card = m ∧ 0 < m ∧ r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (m : ℝ)}

/-- Definitional expansion of `xiStar`. -/
theorem xiStar_def (n m : ℕ) :
    xiStar n m = sSup {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
      k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
        𝒜.card + ℬ.card = m ∧ 0 < m ∧ r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (m : ℝ)} := by
  rw [xiStar]

/-- Bounded-order two-layer average degree $\xi^\star_{n, \le}(t)$ over pairs
$(\mathcal{A}, \mathcal{B})$ on two consecutive layers with $1 \le |\mathcal{A}| + |\mathcal{B}|
\le t$. -/
noncomputable def xiStarLe (n t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
    k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
      1 ≤ 𝒜.card + ℬ.card ∧ 𝒜.card + ℬ.card ≤ t ∧
      r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((𝒜.card + ℬ.card : ℕ) : ℝ)}

/-- Definitional expansion of `xiStarLe`. -/
theorem xiStarLe_def (n t : ℕ) :
    xiStarLe n t = sSup {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
      k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
        1 ≤ 𝒜.card + ℬ.card ∧ 𝒜.card + ℬ.card ≤ t ∧
        r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((𝒜.card + ℬ.card : ℕ) : ℝ)} := by
  rw [xiStarLe]

/-- The maximum average degree $\mathrm{D}^\star(t, \mathcal{O}^\star)$ over all simple graphs
of order $t$ admitting a proper edge coloring with no rainbow cycles. -/
noncomputable def madStar (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (G : SimpleGraph (Fin t)) (c : G.EdgeLabeling (Fin (t * t))),
    G.IsProperEdgeColoring c ∧ ¬ PaperLib.SimpleGraph.HasRainbowCycle G c ∧
      r = (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ)}

/-- Definitional expansion of `madStar`. -/
theorem madStar_def (t : ℕ) :
    madStar t = sSup {r : ℝ | ∃ (G : SimpleGraph (Fin t)) (c : G.EdgeLabeling (Fin (t * t))),
      G.IsProperEdgeColoring c ∧ ¬ PaperLib.SimpleGraph.HasRainbowCycle G c ∧
        r = (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ)} := by
  rw [madStar]

end TwoLayerAndRainbow

/-! ### 6. Diamonds, Main Conjecture, and Question 5.1 -/

section ExactObjects

/-- The Boolean interval $\{X \in 2^{[n]} : A \subseteq X \subseteq B\}$ spanned by $A$ and $B$.
-/
def diamondInterval {n : ℕ} (A B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X ↦ A ⊆ X ∧ X ⊆ B

/-- Definitional expansion of `diamondInterval`. -/
theorem diamondInterval_def {n : ℕ} (A B : Finset (Fin n)) :
    diamondInterval A B = Finset.univ.filter fun X ↦ A ⊆ X ∧ X ⊆ B := by
  rw [diamondInterval]

@[simp, grind =]
theorem mem_diamondInterval_iff {n : ℕ} {A B X : Finset (Fin n)} :
    X ∈ diamondInterval A B ↔ A ⊆ X ∧ X ⊆ B := by
  simp [diamondInterval_def]

/-- A family $\mathcal{F}' \subseteq 2^{[n]}$ is a *diamond* if it is a `diamondInterval A B`
for some $A \subseteq B \subseteq [n]$. -/
def IsDiamond {n : ℕ} (ℱ' : Finset (Finset (Fin n))) : Prop :=
  ∃ A B : Finset (Fin n), A ⊆ B ∧ ℱ' = diamondInterval A B

/-- Definitional expansion of `IsDiamond`. -/
theorem isDiamond_def {n : ℕ} (ℱ' : Finset (Finset (Fin n))) :
    IsDiamond ℱ' = ∃ A B : Finset (Fin n), A ⊆ B ∧ ℱ' = diamondInterval A B := by
  rw [IsDiamond]

@[simp, grind =]
theorem isDiamond_iff {n : ℕ} {ℱ' : Finset (Finset (Fin n))} :
    IsDiamond ℱ' ↔ ∃ A B : Finset (Fin n), A ⊆ B ∧ ℱ' = diamondInterval A B := by
  rw [isDiamond_def]

/-- **Main Conjecture** (`condsperner.tex`, Conjecture `\ref{main conjecture}`): for integers
$0 \le k \le n$ with $k = 0$, $k = 1$, or $k \equiv n \pmod 2$, every family
$\mathcal{F} \subseteq 2^{[n]}$ whose comparability graph $G_{\mathcal{F}}$ has components of
order at most $2^k$ satisfies $|\mathcal{F}| \le 2^k \binom{n - k}{\lfloor (n - k) / 2 \rfloor}$.
-/
def MainConjecture : Prop :=
  ∀ (k n : ℕ), k ≤ n → (k = 0 ∨ k = 1 ∨ k % 2 = n % 2) →
    ∀ ℱ : Finset (Finset (Fin n)), hasMaxComponentOrder ℱ (2 ^ k) →
      ℱ.card ≤ 2 ^ k * (n - k).choose ((n - k) / 2)

/-- Maximum number of comparable pairs between $\mathcal{A} \subseteq \binom{[n]}{k_1}$ of size
$a$ and $\mathcal{B} \subseteq \binom{[n]}{k_2}$ of size $b$ (for Question 5.1 of
Alon–Das–Glebov–Sudakov 2015). -/
noncomputable def maxTwoLayerPairs (n k₁ k₂ a b : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (𝒜 ℬ : Finset (Finset (Fin n))),
    𝒜 ⊆ Finset.univ.powersetCard k₁ ∧ ℬ ⊆ Finset.univ.powersetCard k₂ ∧
      𝒜.card = a ∧ ℬ.card = b ∧ bipartiteEdges 𝒜 ℬ = m}

/-- Definitional expansion of `maxTwoLayerPairs`. -/
theorem maxTwoLayerPairs_def (n k₁ k₂ a b : ℕ) :
    maxTwoLayerPairs n k₁ k₂ a b = sSup {m : ℕ | ∃ (𝒜 ℬ : Finset (Finset (Fin n))),
      𝒜 ⊆ Finset.univ.powersetCard k₁ ∧ ℬ ⊆ Finset.univ.powersetCard k₂ ∧
        𝒜.card = a ∧ ℬ.card = b ∧ bipartiteEdges 𝒜 ℬ = m} := by
  rw [maxTwoLayerPairs]

end ExactObjects

/-! ### 7. Superset/Subset Closures and Boundary Families (`fPlus`, `fMinus`) -/

section ConnectedClosures

/-- The upward closure $\partial^+(\mathcal{A}) = \{X \in 2^{[n]} : \exists A \in \mathcal{A},\,
A \subseteq X\}$. -/
def upClosure {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X ↦ ∃ A ∈ 𝒜, A ⊆ X

/-- Definitional expansion of `upClosure`. -/
theorem upClosure_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    upClosure 𝒜 = Finset.univ.filter fun X ↦ ∃ A ∈ 𝒜, A ⊆ X := by
  rw [upClosure]

@[simp, grind =]
theorem mem_upClosure_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ upClosure 𝒜 ↔ ∃ A ∈ 𝒜, A ⊆ X := by
  simp [upClosure_def]

/-- The downward closure $\partial^-(\mathcal{A}) = \{X \in 2^{[n]} : \exists A \in \mathcal{A},\,
X \subseteq A\}$. -/
def downClosure {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X ↦ ∃ A ∈ 𝒜, X ⊆ A

/-- Definitional expansion of `downClosure`. -/
theorem downClosure_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    downClosure 𝒜 = Finset.univ.filter fun X ↦ ∃ A ∈ 𝒜, X ⊆ A := by
  rw [downClosure]

@[simp, grind =]
theorem mem_downClosure_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ downClosure 𝒜 ↔ ∃ A ∈ 𝒜, X ⊆ A := by
  simp [downClosure_def]

/-- The immediate lower shadow $\partial(F)$ consisting of all $(|F| - 1)$-element subsets of
$F$. -/
def downLayer {n : ℕ} (F : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.powersetCard (F.card - 1)

/-- Definitional expansion of `downLayer`. -/
theorem downLayer_def {n : ℕ} (F : Finset (Fin n)) :
    downLayer F = F.powersetCard (F.card - 1) := by
  rw [downLayer]

@[simp, grind =]
theorem mem_downLayer_iff {n : ℕ} {F F' : Finset (Fin n)} :
    F' ∈ downLayer F ↔ F' ⊆ F ∧ F'.card = F.card - 1 := by
  simp [downLayer_def]

/-- The inclusion-minimal family $\mathcal{F}^+$ of sets outside
$\partial^-(\mathcal{A}) \cup \partial^-(\mathcal{B})$. -/
def fPlus {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun F ↦
    F ∉ downClosure 𝒜 ∪ downClosure ℬ ∧
      ∀ F' : Finset (Fin n), F' ⊂ F → F' ∈ downClosure 𝒜 ∪ downClosure ℬ

/-- Definitional expansion of `fPlus`. -/
theorem fPlus_def {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    fPlus 𝒜 ℬ = Finset.univ.filter fun F ↦
      F ∉ downClosure 𝒜 ∪ downClosure ℬ ∧
        ∀ F' : Finset (Fin n), F' ⊂ F → F' ∈ downClosure 𝒜 ∪ downClosure ℬ := by
  rw [fPlus]

@[simp, grind =]
theorem mem_fPlus_iff {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ fPlus 𝒜 ℬ ↔
      F ∉ downClosure 𝒜 ∪ downClosure ℬ ∧
        ∀ F' : Finset (Fin n), F' ⊂ F → F' ∈ downClosure 𝒜 ∪ downClosure ℬ := by
  simp [fPlus_def]

/-- The inclusion-maximal family $\mathcal{F}^-$ of sets outside
$\partial^+(\mathcal{A}) \cup \partial^+(\mathcal{B})$. -/
def fMinus {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun F ↦
    F ∉ upClosure 𝒜 ∪ upClosure ℬ ∧
      ∀ F' : Finset (Fin n), F ⊂ F' → F' ∈ upClosure 𝒜 ∪ upClosure ℬ

/-- Definitional expansion of `fMinus`. -/
theorem fMinus_def {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    fMinus 𝒜 ℬ = Finset.univ.filter fun F ↦
      F ∉ upClosure 𝒜 ∪ upClosure ℬ ∧
        ∀ F' : Finset (Fin n), F ⊂ F' → F' ∈ upClosure 𝒜 ∪ upClosure ℬ := by
  rw [fMinus]

@[simp, grind =]
theorem mem_fMinus_iff {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ fMinus 𝒜 ℬ ↔
      F ∉ upClosure 𝒜 ∪ upClosure ℬ ∧
        ∀ F' : Finset (Fin n), F ⊂ F' → F' ∈ upClosure 𝒜 ∪ upClosure ℬ := by
  simp [fMinus_def]

end ConnectedClosures

end Papers.arxiv_2411_07985
