module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.Constructible

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Non-Constructible Greechie Diagrams and Three-Block `Π` Models

Formalizes Section 10 up to the simplified three-block model (`\label{f:Pi}`, lines 642–785) of
Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*
(`arXiv:2401.11253v1`); closed-form quadratic elimination continues in `PiTwoQuadratic.lean`:

1. **Smallest non-constructible Greechie OML** (`piHypergraph`):
   `IsLinearGreechieOML` and `¬ IsConstructible piHypergraph` via
   `not_isConstructible_of_three_edges`.
2. **Vertex-count and edge-count minimality**: every `IsLinearGreechieOMP` (hence every
   `IsLinearGreechieOML`) with `V(H).ncard ≤ 6` is constructible, establishing minimality of
   `piHypergraph` in both `E(H).ncard = 3` and `V(H).ncard = 7`.
3. **Three-block `Π`-shaped diagrams & simplified model** (`piTwoHypergraph` `\label{f:Pi2}`,
   `simplifiedPiHypergraph` `\label{f:simplified}`): Greechie OML verification, positive state
   existence, unique MLE existence under positive counts, and simplified probability conditions.

## Formalization Notes

None for positive outcome frequencies `0 < n x` on all `x ∈ V`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section PiHypergraphAndNonConstructibility

private lemma isAcyclic_of_three_edges_disjoint {α : Type*} {H : Hypergraph α}
    {A₁ A₂ A₃ : Set α} (hE : E(H) = {A₁, A₂, A₃}) (hlin : H.IsLinear)
    (h13 : Disjoint A₁ A₃) : H.IsAcyclic := by
  classical
  intro u w hw
  have h3 : 3 ≤ w.length :=
    Hypergraph.le_egirth.mp (Hypergraph.three_le_egirth_iff_isLinear.mpr hlin) u w hw
  have hsub : w.edges.toFinset ⊆ ({A₁, A₂, A₃} : Finset (Set α)) := fun e he ↦ by
    have heE : e ∈ E(H) := w.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he)
    rw [hE] at heE; simpa [Finset.mem_insert, Finset.mem_singleton] using heE
  have hle : w.length ≤ 3 := calc
    w.length = w.edges.length := w.length_edges.symm
    _ = w.edges.toFinset.card := (List.toFinset_card_of_nodup hw.2.2).symm
    _ ≤ ({A₁, A₂, A₃} : Finset (Set α)).card := Finset.card_le_card hsub
    _ ≤ 3 := (Finset.card_insert_le _ _).trans <| by
      have : ({A₂, A₃} : Finset (Set α)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
  have hlen : w.length = 3 := Nat.le_antisymm hle h3
  rcases w with _ | ⟨e₁, he₁, hu₁, hv₁, _,
      _ | ⟨e₂, he₂, hv₂, hz₂, _, _ | ⟨e₃, he₃, hz₃, hu₃, _, _ | _⟩⟩⟩ <;> simp at hlen
  have hed := hw.2.2
  simp only [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_nil, List.nodup_cons,
    List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hed
  obtain ⟨⟨h12, h13'⟩, h23, -⟩ := hed
  rw [hE] at he₁ he₂ he₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂ he₃
  have hbad : ∀ {B C : Set α}, B = A₁ → C = A₃ → ∀ x, x ∈ B → x ∈ C → False :=
    fun hB hC x hxB hxC ↦ Set.disjoint_left.mp h13 (hB ▸ hxB) (hC ▸ hxC)
  rcases he₁ with h1 | h1 | h1 <;> rcases he₂ with h2 | h2 | h2 <;>
    rcases he₃ with h3 | h3 | h3 <;>
    first
    | exact absurd (h1.trans h2.symm) h12
    | exact absurd (h1.trans h3.symm) h13'
    | exact absurd (h2.trans h3.symm) h23
    | exact hbad h1 h2 _ hv₁ hv₂ | exact hbad h2 h1 _ hv₂ hv₁
    | exact hbad h2 h3 _ hz₂ hz₃ | exact hbad h3 h2 _ hz₃ hz₂
    | exact hbad h1 h3 _ hu₁ hu₃ | exact hbad h3 h1 _ hu₃ hu₁

/-- The seven-vertex, three-block linear Greechie diagram from Fig. 3 (`\label{f:Pi}`, line 645):
vertex set `Fin 7` and operations `{{0, 1, 2}, {2, 3, 4}, {4, 5, 6}}`. -/
def piHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `piHypergraph`. -/
lemma piHypergraph_def :
    V(piHypergraph) = Set.univ ∧ E(piHypergraph) = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}} :=
  ⟨rfl, rfl⟩

@[simp, grind =] theorem piHypergraph_vertexSet : V(piHypergraph) = Set.univ := by rfl
@[simp, grind =] theorem piHypergraph_edgeSet :
    E(piHypergraph) = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}} := by rfl

/-- `piHypergraph` has `7` vertices (`V(piHypergraph).ncard = 7`). -/
theorem piHypergraph_vertexSet_ncard : V(piHypergraph).ncard = 7 := by
  simp [piHypergraph_vertexSet]

/-- `piHypergraph` has `3` operations (`E(piHypergraph).ncard = 3`). -/
theorem piHypergraph_edgeSet_ncard : E(piHypergraph).ncard = 3 := by
  have ne12 : ({0, 1, 2} : Set (Fin 7)) ≠ {2, 3, 4} := fun h ↦ by
    simpa using congrArg ((0 : Fin 7) ∈ ·) h
  have ne13 : ({0, 1, 2} : Set (Fin 7)) ≠ {4, 5, 6} := fun h ↦ by
    simpa using congrArg ((0 : Fin 7) ∈ ·) h
  have ne23 : ({2, 3, 4} : Set (Fin 7)) ≠ {4, 5, 6} := fun h ↦ by
    simpa using congrArg ((2 : Fin 7) ∈ ·) h
  rw [piHypergraph_edgeSet, Set.ncard_insert_of_notMem (by simp [ne12, ne13]), Set.ncard_pair ne23]

/-- `piHypergraph` is a finite non-empty outcome hypergraph. -/
theorem isOutcomeHypergraph_piHypergraph : IsOutcomeHypergraph piHypergraph := by
  rw [isOutcomeHypergraph_iff, piHypergraph_vertexSet, piHypergraph_edgeSet]
  refine ⟨Set.toFinite _, Set.univ_nonempty, ?_, ?_⟩
  · rintro B (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨4, by simp⟩
  · ext x; simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    fin_cases x <;> [exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩; exact ⟨{2, 3, 4}, Or.inr (Or.inl rfl), by simp⟩;
      exact ⟨{2, 3, 4}, Or.inr (Or.inl rfl), by simp⟩;
      exact ⟨{4, 5, 6}, Or.inr (Or.inr rfl), by simp⟩;
      exact ⟨{4, 5, 6}, Or.inr (Or.inr rfl), by simp⟩]

/-- `piHypergraph` satisfies `IsLinearGreechieOML` (`egirth = ⊤`). -/
theorem isLinearGreechieOML_piHypergraph : IsLinearGreechieOML piHypergraph := by
  have he12 : ({0, 1, 2} : Set (Fin 7)) ∩ {2, 3, 4} ⊆ {2} := fun x _ ↦ by fin_cases x <;> simp_all
  have he23 : ({2, 3, 4} : Set (Fin 7)) ∩ {4, 5, 6} ⊆ {4} := fun x _ ↦ by fin_cases x <;> simp_all
  have hd13 : Disjoint ({0, 1, 2} : Set (Fin 7)) {4, 5, 6} :=
    Set.disjoint_left.mpr fun x _ ↦ by fin_cases x <;> simp_all
  have hlin : piHypergraph.IsLinear := by
    rw [Hypergraph.isLinear_def]; intro e₁ he₁ e₂ he₂ hne u hu v hv
    rw [piHypergraph_edgeSet] at he₁ he₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> first
      | exact (hne rfl).elim
      | exact (Set.disjoint_left.mp hd13 hu.1 hu.2).elim
      | exact (Set.disjoint_left.mp hd13 hu.2 hu.1).elim
      | exact (Set.mem_singleton_iff.mp (he12 hu)).trans (Set.mem_singleton_iff.mp (he12 hv)).symm
      | exact (Set.mem_singleton_iff.mp (he12 hu.symm)).trans
          (Set.mem_singleton_iff.mp (he12 hv.symm)).symm
      | exact (Set.mem_singleton_iff.mp (he23 hu)).trans (Set.mem_singleton_iff.mp (he23 hv)).symm
      | exact (Set.mem_singleton_iff.mp (he23 hu.symm)).trans
          (Set.mem_singleton_iff.mp (he23 hv.symm)).symm
  have hg1 : HasBlockDiffTwo piHypergraph := by
    rw [hasBlockDiffTwo_iff]; intro B₁ hB₁ B₂ hB₂ hne
    rw [piHypergraph_edgeSet] at hB₁ hB₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB₁ hB₂
    have hdiff : ∀ {s t : Set (Fin 7)} (x y : Fin 7), x ∈ s → x ∉ t → y ∈ s → y ∉ t →
        x ≠ y → 2 ≤ (s \ t).ncard := fun x y _ _ _ _ hxy ↦ (Set.ncard_pair hxy).symm.trans_le <|
      Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩) (Set.toFinite _)
    rcases hB₁ with rfl | rfl | rfl <;> rcases hB₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hdiff 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hdiff 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hdiff 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (hne rfl).elim
    · exact hdiff 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hdiff 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hdiff 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (hne rfl).elim
  rw [isLinearGreechieOML_iff]
  exact ⟨isOutcomeHypergraph_piHypergraph, hlin, hg1,
    (Hypergraph.egirth_eq_top_iff_isAcyclic.mpr
      (isAcyclic_of_three_edges_disjoint piHypergraph_edgeSet hlin hd13)) ▸ le_top⟩

/-- **Three-edge non-constructibility criterion**: any hypergraph `H` with `3` hyperedges,
empty total edge intersection `⋂₀ E(H) = ∅`, and edge-set connectedness cannot be constructible. -/
theorem not_isConstructible_of_three_edges {α : Type*} {H : Hypergraph α}
    (h3 : E(H).ncard = 3) (hinter : ⋂₀ E(H) = ∅)
    (hconn : ∀ S ⊆ E(H), S.Nonempty → (E(H) \ S).Nonempty →
      ¬ Disjoint (⋃₀ S) (⋃₀ (E(H) \ S))) : ¬ IsConstructible H := by
  classical
  intro hc; revert h3 hinter hconn
  induction hc with
  | classical _ _ =>
    intro h3 _ _; rw [classicalHypergraph_edgeSet, Set.ncard_singleton] at h3; omega
  | @horizontalSum k hk F hdisj hF ih =>
    intro h3 hinter hconn
    by_cases hk1 : k = 1
    · have hi0 : ∀ i : Fin k, i = ⟨0, hk⟩ := fun _ ↦ Fin.ext (by omega)
      have heq : Papers.arxiv_2401_11253.horizontalSum Finset.univ F = F ⟨0, hk⟩ := by
        ext x <;> simp only [horizontalSum_vertexSet, horizontalSum_edgeSet, Finset.mem_univ,
          Set.iUnion_true, Set.mem_iUnion] <;>
          exact ⟨fun ⟨i, hi⟩ ↦ by rwa [hi0 i] at hi, fun hx ↦ ⟨⟨0, hk⟩, hx⟩⟩
      rw [heq] at h3 hinter hconn; exact ih ⟨0, hk⟩ h3 hinter hconn
    · have hk2 : 2 ≤ k := by omega
      let i₀ : Fin k := ⟨0, hk⟩; let i₁ : Fin k := ⟨1, hk2⟩
      have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
      have hOut : ∀ i, IsOutcomeHypergraph (F i) := fun i ↦ (hF i).isOutcomeHypergraph
      let G := Papers.arxiv_2401_11253.horizontalSum Finset.univ F
      have hmem : ∀ i B, B ∈ E(F i) → B ∈ E(G) := fun i B hB ↦ by
        dsimp [G]; rw [horizontalSum_edgeSet]; exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hB⟩
      obtain ⟨B₁, hB₁⟩ := (hOut i₁).edgeSet_nonempty
      have hB₁_notS : B₁ ∉ E(F i₀) := fun hB₁S ↦ by
        obtain ⟨x, hx⟩ := (hOut i₁).nonempty_of_mem_edgeSet hB₁
        exact Set.disjoint_left.mp (hdisj hi_ne)
          ((F i₀).mem_vertexSet_of_mem_edgeSet hB₁S hx) ((F i₁).mem_vertexSet_of_mem_edgeSet hB₁ hx)
      apply hconn E(F i₀) (hmem i₀) (hOut i₀).edgeSet_nonempty ⟨B₁, hmem i₁ B₁ hB₁, hB₁_notS⟩
      rw [Set.disjoint_left]; rintro x ⟨B, hBS, hxB⟩ ⟨C, ⟨hCG, hCnS⟩, hxC⟩
      rw [horizontalSum_edgeSet] at hCG
      rcases Set.mem_iUnion₂.mp hCG with ⟨j, _, hCj⟩
      exact Set.disjoint_left.mp (hdisj (Ne.symm fun hj : j = i₀ ↦ hCnS (hj ▸ hCj)))
        ((F i₀).mem_vertexSet_of_mem_edgeSet hBS hxB) ((F j).mem_vertexSet_of_mem_edgeSet hCj hxC)
  | @directProd k hk F hdisj hF ih =>
    intro h3 hinter hconn
    by_cases hk1 : k = 1
    · have hi0 : ∀ i : Fin k, i = ⟨0, hk⟩ := fun _ ↦ Fin.ext (by omega)
      have heq : Papers.arxiv_2401_11253.directProd Finset.univ F = F ⟨0, hk⟩ := by
        ext x
        · simp only [directProd_vertexSet, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
          exact ⟨fun ⟨i, hi⟩ ↦ by rwa [hi0 i] at hi, fun hx ↦ ⟨⟨0, hk⟩, hx⟩⟩
        · simp only [mem_directProd_edgeSet_iff, Finset.mem_univ, Set.iUnion_true, true_imp_iff]
          exact ⟨fun ⟨C, hC, hCx⟩ ↦ by
            have hU : (⋃ i : Fin k, C i) = C ⟨0, hk⟩ := by
              ext y; simp only [Set.mem_iUnion]
              exact ⟨fun ⟨i, hy⟩ ↦ by rwa [hi0 i] at hy, fun hy ↦ ⟨⟨0, hk⟩, hy⟩⟩
            rw [hCx, hU]; exact hC ⟨0, hk⟩,
            fun hx ↦ ⟨fun _ ↦ x, fun i ↦ by rwa [hi0 i], by
              have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk; ext y; simp⟩⟩
      rw [heq] at h3 hinter hconn; exact ih ⟨0, hk⟩ h3 hinter hconn
    · have hk2 : 2 ≤ k := by omega
      have hOut : ∀ i, IsOutcomeHypergraph (F i) := fun i ↦ (hF i).isOutcomeHypergraph
      let G := Papers.arxiv_2401_11253.directProd Finset.univ F
      by_cases hex1 : ∃ i₀ : Fin k, E(F i₀).ncard = 1
      · obtain ⟨i₀, hi₀⟩ := hex1
        obtain ⟨D, hED⟩ := Set.ncard_eq_one.mp hi₀
        obtain ⟨x, hxD⟩ := (hOut i₀).nonempty_of_mem_edgeSet
          (hED.symm ▸ (Set.mem_singleton D : D ∈ ({D} : Set (Set α))))
        have hx0 : x ∈ ⋂₀ E(G) := fun B hBG ↦ by
          dsimp [G] at hBG; rw [mem_directProd_edgeSet_iff] at hBG
          rcases hBG with ⟨C, hC, rfl⟩
          have hCi₀ : C i₀ = D := Set.mem_singleton_iff.mp (hED ▸ hC i₀ (Finset.mem_univ _))
          exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ _, hCi₀ ▸ hxD⟩
        rw [hinter] at hx0; exact hx0
      · push Not at hex1
        have h2 : ∀ i : Fin k, 1 < E(F i).ncard := fun i ↦ by
          have := (Set.ncard_pos (hOut i).edgeSet_finite).mpr (hOut i).edgeSet_nonempty
          have := hex1 i; omega
        let i₀ : Fin k := ⟨0, hk⟩; let i₁ : Fin k := ⟨1, hk2⟩
        have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
        obtain ⟨e₀, he₀, e₀', he₀', hne₀⟩ := (Set.one_lt_ncard (hOut i₀).edgeSet_finite).mp (h2 i₀)
        obtain ⟨e₁, he₁, e₁', he₁', hne₁⟩ := (Set.one_lt_ncard (hOut i₁).edgeSet_finite).mp (h2 i₁)
        let base : Fin k → Set α := fun j ↦ ((hOut j).edgeSet_nonempty).choose
        have hbase : ∀ j, base j ∈ E(F j) := fun j ↦ ((hOut j).edgeSet_nonempty).choose_spec
        let C : Bool → Bool → Fin k → Set α := fun a b j ↦
          if j = i₀ then (if a then e₀' else e₀)
          else if j = i₁ then (if b then e₁' else e₁) else base j
        let U : Bool → Bool → Set α := fun a b ↦ ⋃ j : Fin k, C a b j
        have hU_mem : ∀ a b, U a b ∈ E(G) := fun a b ↦ by
          dsimp [G]; rw [mem_directProd_edgeSet_iff]
          refine ⟨C a b, fun j _ ↦ ?_, by simp [U]⟩
          by_cases h0 : j = i₀
          · subst h0; cases a <;> simp [C, he₀, he₀']
          · by_cases h1 : j = i₁
            · subst h1; cases b <;> simp [C, h0, he₁, he₁']
            · simp [C, h0, h1, hbase j]
        have hU_inter : ∀ a b j, U a b ∩ V(F j) = C a b j := fun a b j ↦ by
          have hC_sub : ∀ j', C a b j' ⊆ V(F j') := fun j' ↦ by
            by_cases h0 : j' = i₀
            · subst h0; cases a <;> simp [C, (F _).subset_vertexSet_of_mem_edgeSet he₀,
                (F _).subset_vertexSet_of_mem_edgeSet he₀']
            · by_cases h1 : j' = i₁
              · subst h1; cases b <;> simp [C, h0, (F _).subset_vertexSet_of_mem_edgeSet he₁,
                  (F _).subset_vertexSet_of_mem_edgeSet he₁']
              · simp [C, h0, h1, (F j').subset_vertexSet_of_mem_edgeSet (hbase j')]
          ext x; simp only [U, Set.mem_inter_iff, Set.mem_iUnion]
          refine ⟨fun ⟨⟨j', hxj'⟩, hxj⟩ ↦ ?_, fun hx ↦ ⟨⟨j, hx⟩, hC_sub j hx⟩⟩
          by_cases hjj' : j' = j
          · exact hjj' ▸ hxj'
          · exact (Set.disjoint_left.mp (hdisj hjj') (hC_sub j' hxj') hxj).elim
        have hU_inj : ∀ a₁ b₁ a₂ b₂, U a₁ b₁ = U a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ :=
          fun a₁ b₁ a₂ b₂ heq ↦ by
          have h0 : C a₁ b₁ i₀ = C a₂ b₂ i₀ := by rw [← hU_inter, ← hU_inter, heq]
          have h1 : C a₁ b₁ i₁ = C a₂ b₂ i₁ := by rw [← hU_inter, ← hU_inter, heq]
          simp only [C, ↓reduceIte, hi_ne.symm] at h0 h1
          exact ⟨by cases a₁ <;> cases a₂ <;> simp_all, by cases b₁ <;> cases b₂ <;> simp_all⟩
        let T : Set (Set α) := {U false false, U false true, U true false, U true true}
        have hT_card : T.ncard = 4 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
            Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · intro h; obtain ⟨_, hb⟩ := hU_inj true false true true h; exact Bool.false_ne_true hb
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rintro (h | h) <;> obtain ⟨ha, _⟩ := hU_inj false true _ _ h <;>
              exact Bool.false_ne_true ha
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rintro (h | h | h) <;> obtain ⟨ha, hb⟩ := hU_inj false false _ _ h <;>
              first | exact Bool.false_ne_true ha | exact Bool.false_ne_true hb
        have hGfin : E(G).Finite :=
          have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
          (isOutcomeHypergraph_directProd Finset.univ_nonempty fun i _ ↦ hOut i).edgeSet_finite
        have hle := Set.ncard_le_ncard
          (by rintro B (rfl | rfl | rfl | rfl) <;> exact hU_mem _ _ : T ⊆ E(G)) hGfin
        have h43 : 4 ≤ 3 := hT_card ▸ h3 ▸ hle; norm_num at h43

/-- **Main non-constructibility theorem** (Section 10, line 645):
the seven-vertex linear Greechie OML `piHypergraph` is not constructible. -/
theorem not_isConstructible_piHypergraph : ¬ IsConstructible piHypergraph := by
  refine not_isConstructible_of_three_edges piHypergraph_edgeSet_ncard ?_ ?_
  · ext x; simp only [Set.mem_sInter, piHypergraph_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases x <;> [exact ⟨{4, 5, 6}, Or.inr (Or.inr rfl), by simp⟩;
      exact ⟨{4, 5, 6}, Or.inr (Or.inr rfl), by simp⟩;
      exact ⟨{4, 5, 6}, Or.inr (Or.inr rfl), by simp⟩; exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩; exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1, 2}, Or.inl rfl, by simp⟩]
  · intro S hSE hSne hdiffne
    rw [Set.not_disjoint_iff]
    obtain ⟨A, hAS⟩ := hSne; obtain ⟨B, hBE, hBnS⟩ := hdiffne
    have hAE := hSE hAS
    rw [piHypergraph_edgeSet] at hAE hBE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hAE hBE
    by_cases hmid : ({2, 3, 4} : Set (Fin 7)) ∈ S
    · rcases hBE with rfl | rfl | rfl
      · exact ⟨2, ⟨{2, 3, 4}, hmid, by simp⟩, ⟨{0, 1, 2}, ⟨Or.inl rfl, hBnS⟩, by simp⟩⟩
      · exact (hBnS hmid).elim
      · exact ⟨4, ⟨{2, 3, 4}, hmid, by simp⟩,
          ⟨{4, 5, 6}, ⟨Or.inr (Or.inr rfl), hBnS⟩, by simp⟩⟩
    · have hmid_diff : ({2, 3, 4} : Set (Fin 7)) ∈ E(piHypergraph) \ S :=
        ⟨by rw [piHypergraph_edgeSet]; exact Or.inr (Or.inl rfl), hmid⟩
      rcases hAE with rfl | rfl | rfl
      · exact ⟨2, ⟨{0, 1, 2}, hAS, by simp⟩, ⟨{2, 3, 4}, hmid_diff, by simp⟩⟩
      · exact (hmid hAS).elim
      · exact ⟨4, ⟨{4, 5, 6}, hAS, by simp⟩, ⟨{2, 3, 4}, hmid_diff, by simp⟩⟩

end PiHypergraphAndNonConstructibility

section Minimality

private lemma two_edges_of_intersecting_ncard_le_six {α : Type*} {H : Hypergraph α}
    (hH : IsLinearGreechieOMP H) (hle : V(H).ncard ≤ 6)
    {B₁ B₂ : Set α} (hB₁ : B₁ ∈ E(H)) (hB₂ : B₂ ∈ E(H)) (hne : B₁ ≠ B₂)
    (hinter : (B₁ ∩ B₂).Nonempty) : E(H) = {B₁, B₂} := by
  have hOut := hH.isOutcomeHypergraph
  have hlin := hH.isLinear; have hg1 := hH.hasBlockDiffTwo
  rw [Hypergraph.isLinear_def] at hlin; rw [hasBlockDiffTwo_iff] at hg1
  have hVfin := hOut.vertexSet_finite
  obtain ⟨y, hyB₁, hyB₂⟩ := hinter
  have hU_eq : B₁ ∪ B₂ = (B₁ \ B₂) ∪ insert y (B₂ \ B₁) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
    refine ⟨?_, fun h ↦ by rcases h with ⟨hx1, _⟩ | rfl | ⟨hx2, _⟩ <;> tauto⟩
    rintro (hx1 | hx2)
    · by_cases hx2 : x ∈ B₂
      · exact Or.inr (Or.inl (hlin hB₁ hB₂ hne ⟨hx1, hx2⟩ ⟨hyB₁, hyB₂⟩))
      · exact Or.inl ⟨hx1, hx2⟩
    · by_cases hx1 : x ∈ B₁
      · exact Or.inr (Or.inl (hlin hB₁ hB₂ hne ⟨hx1, hx2⟩ ⟨hyB₁, hyB₂⟩))
      · exact Or.inr (Or.inr ⟨hx2, hx1⟩)
  have h5 : 5 ≤ (B₁ ∪ B₂).ncard := by
    rw [hU_eq, Set.ncard_union_eq
        (Set.disjoint_left.mpr fun _ (hx : _ ∈ B₁ \ B₂) h ↦ (Set.mem_insert_iff.mp h).elim
          (fun e ↦ hx.2 (e ▸ hyB₂)) fun (h' : _ ∈ B₂ \ B₁) ↦ h'.2 hx.1)
        ((hOut.finite_of_mem_edgeSet hB₁).subset Set.sdiff_subset)
        (((hOut.finite_of_mem_edgeSet hB₂).subset Set.sdiff_subset).insert y),
      Set.ncard_insert_of_notMem (fun h : y ∈ B₂ \ B₁ ↦ h.2 hyB₁)
        ((hOut.finite_of_mem_edgeSet hB₂).subset Set.sdiff_subset)]
    have := hg1 hB₁ hB₂ hne; have := hg1 hB₂ hB₁ hne.symm; omega
  have hrem_le : (V(H) \ (B₁ ∪ B₂)).ncard ≤ 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset
      (H.subset_vertexSet_of_mem_edgeSet hB₁) (H.subset_vertexSet_of_mem_edgeSet hB₂)) hVfin; omega
  have hcontra : ∀ S : Set α, S ⊆ V(H) \ (B₁ ∪ B₂) → 2 ≤ S.ncard → False := fun S hsub h2 ↦ by
    have := Set.ncard_le_ncard hsub (hVfin.subset Set.sdiff_subset); omega
  ext B₃; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hB₃ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  by_contra hnot; push Not at hnot; obtain ⟨hne1, hne2⟩ := hnot
  by_cases hd2 : Disjoint B₃ B₂
  · exact hcontra (B₃ \ B₁) (fun x ⟨hx3, hx1⟩ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet hB₃ hx3,
      fun hxU ↦ hxU.elim hx1 (Set.disjoint_left.mp hd2 hx3)⟩) (hg1 hB₃ hB₁ hne1)
  · by_cases hd1 : Disjoint B₃ B₁
    · exact hcontra (B₃ \ B₂) (fun x ⟨hx3, hx2⟩ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet hB₃ hx3,
        fun hxU ↦ hxU.elim (Set.disjoint_left.mp hd1 hx3) hx2⟩) (hg1 hB₃ hB₂ hne2)
    · by_cases hy3 : y ∈ B₃
      · exact hcontra (B₃ \ B₁) (fun x ⟨hx3, hx1⟩ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet hB₃ hx3,
          fun hxU ↦ hxU.elim hx1 fun hx2 ↦
            hx1 (hlin hB₃ hB₂ hne2 ⟨hx3, hx2⟩ ⟨hy3, hyB₂⟩ ▸ hyB₁)⟩) (hg1 hB₃ hB₁ hne1)
      · obtain ⟨y₁, hy₁B₃, hy₁B₁⟩ := Set.not_disjoint_iff.mp hd1
        obtain ⟨y₂, hy₂B₃, hy₂B₂⟩ := Set.not_disjoint_iff.mp hd2
        have hy_y₁ : y ≠ y₁ := fun h ↦ hy3 (h ▸ hy₁B₃)
        have hy_y₂ : y ≠ y₂ := fun h ↦ hy3 (h ▸ hy₂B₃)
        have hy₁_y₂ : y₁ ≠ y₂ := fun h ↦
          hy_y₁ (hlin hB₁ hB₂ hne ⟨hy₁B₁, h ▸ hy₂B₂⟩ ⟨hyB₁, hyB₂⟩).symm
        let w : H.Walk y y := .cons B₁ hB₁ hyB₁ hy₁B₁ hy_y₁
          (.cons B₃ hB₃ hy₁B₃ hy₂B₃ hy₁_y₂ (.cons B₂ hB₂ hy₂B₂ hyB₂ hy_y₂.symm
            (.nil (H.mem_vertexSet_of_mem_edgeSet hB₁ hyB₁))))
        have h4 := Hypergraph.le_egirth.mp hH.four_le_egirth y w
          ⟨by simp [w], by simp [w, hy₁_y₂, hy_y₁.symm, hy_y₂.symm],
           by simp [w, hne, hne1.symm, hne2]⟩
        simp [w] at h4

private lemma isConstructible_of_pairwiseDisjoint {α : Type*} {H : Hypergraph α}
    (hH : IsOutcomeHypergraph H) (hdisj : E(H).PairwiseDisjoint id) : IsConstructible H := by
  classical
  have hEfin := hH.edgeSet_finite
  have heq : H = Papers.arxiv_2401_11253.horizontalSum hEfin.toFinset
      (fun B ↦ classicalHypergraph B) := by
    ext B
    · simp only [horizontalSum_vertexSet, Set.mem_iUnion, Set.Finite.mem_toFinset,
        classicalHypergraph_vertexSet, ← hH.sUnion_edgeSet, Set.mem_sUnion, exists_prop]
    · simp only [horizontalSum_edgeSet, Set.mem_iUnion, Set.Finite.mem_toFinset,
        classicalHypergraph_edgeSet, Set.mem_singleton_iff]
      exact ⟨fun hB ↦ ⟨B, hB, rfl⟩, fun ⟨C, hC, hCB⟩ ↦ hCB ▸ hC⟩
  rw [heq]
  exact IsConstructible.of_horizontalSum (hEfin.toFinset_nonempty.mpr hH.edgeSet_nonempty)
    (fun B ↦ classicalHypergraph B)
    (fun B₁ hB₁ B₂ hB₂ hne ↦ by
      dsimp only [Function.onFun]; rw [classicalHypergraph_vertexSet, classicalHypergraph_vertexSet]
      exact hdisj (hEfin.mem_toFinset.mp hB₁) (hEfin.mem_toFinset.mp hB₂) hne)
    fun B hB ↦ IsConstructible.classical
      (hH.finite_of_mem_edgeSet (hEfin.mem_toFinset.mp hB))
      (hH.nonempty_of_mem_edgeSet (hEfin.mem_toFinset.mp hB))

/-- **Vertex-count minimality of `piHypergraph` for linear Greechie OMPs** (Section 10, line 645):
every linear Greechie orthomodular poset diagram on at most `6` vertices is constructible. -/
theorem isConstructible_of_isLinearGreechieOMP_of_vertexSet_ncard_le_six {α : Type*}
    {H : Hypergraph α} (hH : IsLinearGreechieOMP H) (hle : V(H).ncard ≤ 6) :
    IsConstructible H := by
  by_cases hdisj : E(H).PairwiseDisjoint id
  · exact isConstructible_of_pairwiseDisjoint hH.isOutcomeHypergraph hdisj
  · simp only [Set.PairwiseDisjoint, Set.Pairwise, not_forall] at hdisj
    rcases hdisj with ⟨B₁, hB₁, B₂, hB₂, hne, hndisj⟩
    have hE := two_edges_of_intersecting_ncard_le_six hH hle hB₁ hB₂ hne
      (Set.not_disjoint_iff.mp hndisj)
    exact isConstructible_of_isLinear_hasBlockDiffTwo_of_edgeSet_ncard_eq_two
      hH.isOutcomeHypergraph hH.isLinear hH.hasBlockDiffTwo (by rw [hE, Set.ncard_pair hne])

/-- **Vertex-count minimality of `piHypergraph` for linear Greechie OMLs** (Section 10, line 645):
every linear Greechie orthomodular lattice diagram on at most `6` vertices is constructible;
together with `isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two`, `piHypergraph` is
minimal in both edge count (`3`) and vertex count (`7`). -/
theorem isConstructible_of_isLinearGreechieOML_of_vertexSet_ncard_le_six {α : Type*}
    {H : Hypergraph α} (hH : IsLinearGreechieOML H) (hle : V(H).ncard ≤ 6) :
    IsConstructible H :=
  isConstructible_of_isLinearGreechieOMP_of_vertexSet_ncard_le_six hH.isLinearGreechieOMP hle

end Minimality

section PiTwoAndSimplified

/-- The general three-block `Π`-shaped Greechie hypergraph (Section 10 `\label{f:Pi2}`,
lines 672–678) with blocks `A₁, A₂, A₃` and vertex set `A₁ ∪ A₂ ∪ A₃`. -/
def piTwoHypergraph {α : Type*} (A₁ A₂ A₃ : Set α) : Hypergraph α where
  vertexSet := A₁ ∪ A₂ ∪ A₃
  edgeSet := {A₁, A₂, A₃}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro B (rfl | rfl | rfl)
    · exact Set.subset_union_left.trans Set.subset_union_left
    · exact Set.subset_union_right.trans Set.subset_union_left
    · exact Set.subset_union_right

/-- Definitional unfolding of `piTwoHypergraph`. -/
lemma piTwoHypergraph_def {α : Type*} (A₁ A₂ A₃ : Set α) :
    V(piTwoHypergraph A₁ A₂ A₃) = A₁ ∪ A₂ ∪ A₃ ∧
      E(piTwoHypergraph A₁ A₂ A₃) = {A₁, A₂, A₃} := ⟨rfl, rfl⟩

@[simp, grind =] theorem piTwoHypergraph_vertexSet {α : Type*} (A₁ A₂ A₃ : Set α) :
    V(piTwoHypergraph A₁ A₂ A₃) = A₁ ∪ A₂ ∪ A₃ := by rfl
@[simp, grind =] theorem piTwoHypergraph_edgeSet {α : Type*} (A₁ A₂ A₃ : Set α) :
    E(piTwoHypergraph A₁ A₂ A₃) = {A₁, A₂, A₃} := by rfl

section PiTwoHelpers

variable {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α}

/-- Membership in `A₁` implies membership in `V(piTwoHypergraph A₁ A₂ A₃)`. -/
lemma mem_piTwo_V_of_mem_A₁ {x : α} (h : x ∈ A₁) : x ∈ V(piTwoHypergraph A₁ A₂ A₃) :=
  Or.inl (Or.inl h)
/-- Membership in `A₂` implies membership in `V(piTwoHypergraph A₁ A₂ A₃)`. -/
lemma mem_piTwo_V_of_mem_A₂ {x : α} (h : x ∈ A₂) : x ∈ V(piTwoHypergraph A₁ A₂ A₃) :=
  Or.inl (Or.inr h)
/-- Membership in `A₃` implies membership in `V(piTwoHypergraph A₁ A₂ A₃)`. -/
lemma mem_piTwo_V_of_mem_A₃ {x : α} (h : x ∈ A₃) : x ∈ V(piTwoHypergraph A₁ A₂ A₃) :=
  Or.inr h

/-- Shared outcome `y₁` lies in both `A₁` and `A₂`. -/
lemma piTwo_y₁_mem (h12 : A₁ ∩ A₂ = {y₁}) : y₁ ∈ A₁ ∧ y₁ ∈ A₂ :=
  (h12 ▸ Set.mem_singleton y₁ : y₁ ∈ A₁ ∩ A₂)

/-- Shared outcome `y₂` lies in both `A₂` and `A₃`. -/
lemma piTwo_y₂_mem (h23 : A₂ ∩ A₃ = {y₂}) : y₂ ∈ A₂ ∧ y₂ ∈ A₃ :=
  (h23 ▸ Set.mem_singleton y₂ : y₂ ∈ A₂ ∩ A₃)

/-- Distinctness `y₁ ≠ y₂` from `Disjoint A₁ A₃`. -/
lemma piTwo_y₁_ne_y₂ (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂})
    (h13 : Disjoint A₁ A₃) : y₁ ≠ y₂ := fun heq ↦
  Set.disjoint_left.mp h13 (piTwo_y₁_mem h12).1 (heq ▸ (piTwo_y₂_mem h23).2)

private lemma piTwo_disjoint_B₁_A₂ (h12 : A₁ ∩ A₂ = {y₁}) : Disjoint (A₁ \ {y₁}) A₂ :=
  Set.disjoint_left.mpr fun _ ⟨hx1, hxy⟩ hx2 ↦ hxy (Set.mem_singleton_iff.mp (h12 ▸ ⟨hx1, hx2⟩))

private lemma piTwo_disjoint_B₃_A₂ (h23 : A₂ ∩ A₃ = {y₂}) : Disjoint (A₃ \ {y₂}) A₂ :=
  Set.disjoint_left.mpr fun _ ⟨hx3, hxy⟩ hx2 ↦ hxy (Set.mem_singleton_iff.mp (h23 ▸ ⟨hx2, hx3⟩))

private lemma sum_toFinset_sdiff_singleton {S : Set α} (hS : S.Finite) {y : α} (hy : y ∈ S)
    (f : α → ℝ) :
    ∑ x ∈ hS.toFinset, f x =
      (∑ x ∈ (hS.subset (Set.sdiff_subset : S \ {y} ⊆ S)).toFinset, f x) + f y := by
  classical
  have hEq : hS.toFinset = insert y (hS.subset (Set.sdiff_subset : S \ {y} ⊆ S)).toFinset := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ by by_cases h : x = y <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩],
      fun h ↦ h.elim (fun hx ↦ hx ▸ hy) fun hx ↦ hx.1⟩
  rw [hEq, Finset.sum_insert (by simp)]; ring

/-- Decomposition of a finite sum over `A₁` into `A₁ \ {y₁}` and `y₁`. -/
lemma piTwo_sum_A₁ (h1 : A₁.Finite) (h12 : A₁ ∩ A₂ = {y₁}) (f : α → ℝ) :
    ∑ x ∈ h1.toFinset, f x =
      (∑ x ∈ (h1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)).toFinset, f x) + f y₁ :=
  sum_toFinset_sdiff_singleton h1 (piTwo_y₁_mem h12).1 f

/-- Decomposition of a finite sum over `A₃` into `A₃ \ {y₂}` and `y₂`. -/
lemma piTwo_sum_A₃ (h3 : A₃.Finite) (h23 : A₂ ∩ A₃ = {y₂}) (f : α → ℝ) :
    ∑ x ∈ h3.toFinset, f x =
      (∑ x ∈ (h3.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)).toFinset, f x) + f y₂ :=
  sum_toFinset_sdiff_singleton h3 (piTwo_y₂_mem h23).2 f

/-- Decomposition of a finite sum over `A₂` into `A₂ \ {y₁, y₂}`, `y₁`, and `y₂`. -/
lemma piTwo_sum_A₂ (h2 : A₂.Finite) (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂})
    (h13 : Disjoint A₁ A₃) (f : α → ℝ) :
    ∑ x ∈ h2.toFinset, f x =
      (∑ x ∈ (h2.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)).toFinset, f x) + f y₁ + f y₂ := by
  classical
  have h1' := sum_toFinset_sdiff_singleton h2 (piTwo_y₁_mem h12).2 f
  have h2' := sum_toFinset_sdiff_singleton (h2.subset (Set.sdiff_subset : A₂ \ {y₁} ⊆ A₂))
    ⟨(piTwo_y₂_mem h23).1, (piTwo_y₁_ne_y₂ h12 h23 h13).symm⟩ f
  have hEq : ((h2.subset (Set.sdiff_subset : A₂ \ {y₁} ⊆ A₂)).subset
      (Set.sdiff_subset : (A₂ \ {y₁}) \ {y₂} ⊆ A₂ \ {y₁})).toFinset =
      (h2.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)).toFinset := by
    ext x; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]; tauto
  rw [h1', h2', hEq]; ring

/-- Decomposition of a sum over `V(piTwoHypergraph A₁ A₂ A₃)` across five disjoint parts. -/
lemma piTwo_sum_V (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃) (f : α → ℝ) :
    ∑ x ∈ ((hfin.1.union hfin.2.1).union hfin.2.2).toFinset, f x =
      (∑ x ∈ (hfin.1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)).toFinset, f x) + f y₁ +
        (∑ x ∈ (hfin.2.1.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)).toFinset, f x) + f y₂ +
        (∑ x ∈ (hfin.2.2.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)).toFinset, f x) := by
  classical
  have hB₁f := hfin.1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)
  have hB₃f := hfin.2.2.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)
  have hV_fin : ((hfin.1.union hfin.2.1).union hfin.2.2).toFinset =
      hB₁f.toFinset ∪ (hfin.2.1.toFinset ∪ hB₃f.toFinset) := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨?_, by rintro (⟨h, _⟩ | h | ⟨h, _⟩) <;> tauto⟩
    rintro ((h | h) | h)
    · by_cases hx : x = y₁
      · exact Or.inr (Or.inl (hx ▸ (piTwo_y₁_mem h12).2))
      · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (Or.inl h)
    · by_cases hx : x = y₂
      · exact Or.inr (Or.inl (hx ▸ (piTwo_y₂_mem h23).1))
      · exact Or.inr (Or.inr ⟨h, hx⟩)
  have hd1 : Disjoint hB₁f.toFinset (hfin.2.1.toFinset ∪ hB₃f.toFinset) := by
    rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    rintro (hx2 | hx3)
    · exact Set.disjoint_left.mp (piTwo_disjoint_B₁_A₂ h12) (hB₁f.mem_toFinset.mp hx) hx2
    · exact Set.disjoint_left.mp (h13.mono Set.sdiff_subset Set.sdiff_subset)
        (hB₁f.mem_toFinset.mp hx) hx3
  have hd2 : Disjoint hfin.2.1.toFinset hB₃f.toFinset := Finset.disjoint_left.mpr fun x hx2 hx3 ↦
    Set.disjoint_left.mp (piTwo_disjoint_B₃_A₂ h23)
      (hB₃f.mem_toFinset.mp hx3) (hfin.2.1.mem_toFinset.mp hx2)
  rw [hV_fin, Finset.sum_union hd1, Finset.sum_union hd2, piTwo_sum_A₂ hfin.2.1 h12 h23 h13]; ring

/-- Characterization of `IsProb (piTwoHypergraph A₁ A₂ A₃) p` from non-negativity and block sums. -/
lemma isProb_piTwoHypergraph_of_sums (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    {p : α → ℝ} (hnn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 ≤ p x)
    (hs1 : ∑ x ∈ hfin.1.toFinset, p x = 1) (hs2 : ∑ x ∈ hfin.2.1.toFinset, p x = 1)
    (hs3 : ∑ x ∈ hfin.2.2.toFinset, p x = 1) :
    IsProb (piTwoHypergraph A₁ A₂ A₃) p := by
  have step : ∀ {S : Set α} (hS : S.Finite), ∀ x ∈ S, ∑ y ∈ hS.toFinset, p y = 1 →
      (∀ y ∈ S, 0 ≤ p y) → p x ≤ 1 := fun hS x hxS hsum hSnn ↦
    hsum ▸ Finset.single_le_sum (fun y hy ↦ hSnn y (hS.mem_toFinset.mp hy))
      (hS.mem_toFinset.mpr hxS)
  rw [isProb_iff]
  refine ⟨fun x hx ↦ ⟨hnn x hx, ?_⟩, fun B hB ↦ ?_⟩
  · rw [piTwoHypergraph_vertexSet] at hx
    rcases hx with (hx1 | hx2) | hx3
    · exact step hfin.1 _ hx1 hs1 fun y hy ↦ hnn y (mem_piTwo_V_of_mem_A₁ hy)
    · exact step hfin.2.1 _ hx2 hs2 fun y hy ↦ hnn y (mem_piTwo_V_of_mem_A₂ hy)
    · exact step hfin.2.2 _ hx3 hs3 fun y hy ↦ hnn y (mem_piTwo_V_of_mem_A₃ hy)
  · rw [piTwoHypergraph_edgeSet] at hB
    rcases hB with rfl | rfl | rfl <;> first
      | rwa [finsum_mem_eq_finite_toFinset_sum _ hfin.1]
      | rwa [finsum_mem_eq_finite_toFinset_sum _ hfin.2.1]
      | rwa [finsum_mem_eq_finite_toFinset_sum _ hfin.2.2]

end PiTwoHelpers

/-- `piTwoHypergraph A₁ A₂ A₃` is a finite non-empty outcome hypergraph under the three-block
`Π`-shape hypotheses. -/
theorem isOutcomeHypergraph_piTwoHypergraph {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α}
    (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) : IsOutcomeHypergraph (piTwoHypergraph A₁ A₂ A₃) := by
  rw [isOutcomeHypergraph_iff, piTwoHypergraph_vertexSet, piTwoHypergraph_edgeSet]
  refine ⟨(hfin.1.union hfin.2.1).union hfin.2.2,
    ⟨y₁, Or.inl (Or.inl (piTwo_y₁_mem h12).1)⟩, ?_, ?_⟩
  · rintro B (rfl | rfl | rfl) <;> first
      | exact ⟨y₁, (piTwo_y₁_mem h12).1⟩ | exact ⟨y₁, (piTwo_y₁_mem h12).2⟩
      | exact ⟨y₂, (piTwo_y₂_mem h23).2⟩
  · ext x; simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    exact ⟨fun ⟨_, hB, hx⟩ ↦ by rcases hB with rfl | rfl | rfl <;> tauto,
      fun h ↦ by rcases h with (hx | hx) | hx <;>
        [exact ⟨A₁, Or.inl rfl, hx⟩; exact ⟨A₂, Or.inr (Or.inl rfl), hx⟩;
         exact ⟨A₃, Or.inr (Or.inr rfl), hx⟩]⟩

/-- `piTwoHypergraph A₁ A₂ A₃` satisfies `IsLinearGreechieOML` when both end-blocks have at least
two non-shared outcomes (`2 ≤ (A₁ \ {y₁}).ncard` and `2 ≤ (A₃ \ {y₂}).ncard`). -/
theorem isLinearGreechieOML_piTwoHypergraph {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α}
    (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hc1 : 2 ≤ (A₁ \ {y₁}).ncard) (hc3 : 2 ≤ (A₃ \ {y₂}).ncard) :
    IsLinearGreechieOML (piTwoHypergraph A₁ A₂ A₃) := by
  have hOut := isOutcomeHypergraph_piTwoHypergraph hfin h12 h23
  have hlin : (piTwoHypergraph A₁ A₂ A₃).IsLinear := by
    rw [Hypergraph.isLinear_def]; intro e₁ he₁ e₂ he₂ hne u hu v hv
    rw [piTwoHypergraph_edgeSet] at he₁ he₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    have hsing : ∀ {S : Set α} {y : α}, S = {y} → ∀ a b, a ∈ S → b ∈ S → a = b :=
      fun h _ _ ha hb ↦ by rw [h, Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> first
      | exact (hne rfl).elim | exact (Set.disjoint_left.mp h13 hu.1 hu.2).elim
      | exact (Set.disjoint_left.mp h13 hu.2 hu.1).elim
      | exact hsing h12 u v hu hv | exact hsing h12 u v hu.symm hv.symm
      | exact hsing h23 u v hu hv | exact hsing h23 u v hu.symm hv.symm
  have hg1 : HasBlockDiffTwo (piTwoHypergraph A₁ A₂ A₃) := by
    rw [hasBlockDiffTwo_iff]; intro E₁ hE₁ E₂ hE₂ hne
    rw [piTwoHypergraph_edgeSet] at hE₁ hE₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE₁ hE₂
    have hc2_pos := (Set.ncard_pos (hfin.2.1.subset Set.sdiff_subset)).mpr hB.2.1
    have h12_sub : A₁ \ {y₁} ⊆ A₁ \ A₂ := fun x ⟨hx1, hxy⟩ ↦
      ⟨hx1, fun hx2 ↦ hxy (Set.mem_singleton_iff.mp (h12 ▸ ⟨hx1, hx2⟩))⟩
    have h32_sub : A₃ \ {y₂} ⊆ A₃ \ A₂ := fun x ⟨hx3, hxy⟩ ↦
      ⟨hx3, fun hx2 ↦ hxy (Set.mem_singleton_iff.mp (h23 ▸ ⟨hx2, hx3⟩))⟩
    have h21_sub : insert y₂ (A₂ \ {y₁, y₂}) ⊆ A₂ \ A₁ := by
      rintro x (rfl | ⟨hx2, hxy⟩)
      · exact ⟨(piTwo_y₂_mem h23).1, Set.disjoint_right.mp h13 (piTwo_y₂_mem h23).2⟩
      · exact ⟨hx2, fun hx1 ↦ hxy (Or.inl (Set.mem_singleton_iff.mp (h12 ▸ ⟨hx1, hx2⟩)))⟩
    have h23_sub : insert y₁ (A₂ \ {y₁, y₂}) ⊆ A₂ \ A₃ := by
      rintro x (rfl | ⟨hx2, hxy⟩)
      · exact ⟨(piTwo_y₁_mem h12).2, Set.disjoint_left.mp h13 (piTwo_y₁_mem h12).1⟩
      · exact ⟨hx2, fun hx3 ↦ hxy (Or.inr (Set.mem_singleton_iff.mp (h23 ▸ ⟨hx2, hx3⟩)))⟩
    have hc21 : 2 ≤ (A₂ \ A₁).ncard := by
      have hle := Set.ncard_le_ncard h21_sub (hfin.2.1.subset Set.sdiff_subset)
      rw [Set.ncard_insert_of_notMem (fun h : y₂ ∈ A₂ \ {y₁, y₂} ↦ h.2 (Or.inr rfl))
        (hfin.2.1.subset Set.sdiff_subset)] at hle; omega
    have hc23 : 2 ≤ (A₂ \ A₃).ncard := by
      have hle := Set.ncard_le_ncard h23_sub (hfin.2.1.subset Set.sdiff_subset)
      rw [Set.ncard_insert_of_notMem (fun h : y₁ ∈ A₂ \ {y₁, y₂} ↦ h.2 (Or.inl rfl))
        (hfin.2.1.subset Set.sdiff_subset)] at hle; omega
    rcases hE₁ with h1 | h1 | h1 <;> rcases hE₂ with h2 | h2 | h2 <;>
      try (exact (hne (h1.trans h2.symm)).elim)
    · rw [h1, h2]; exact hc1.trans (Set.ncard_le_ncard h12_sub (hfin.1.subset Set.sdiff_subset))
    · rw [h1, h2, h13.sdiff_eq_left]; exact (Set.ncard_le_ncard Set.sdiff_subset hfin.1).trans' hc1
    · rw [h1, h2]; exact hc21
    · rw [h1, h2]; exact hc23
    · rw [h1, h2, h13.symm.sdiff_eq_left]
      exact (Set.ncard_le_ncard Set.sdiff_subset hfin.2.2).trans' hc3
    · rw [h1, h2]; exact hc3.trans (Set.ncard_le_ncard h32_sub (hfin.2.2.subset Set.sdiff_subset))
  rw [isLinearGreechieOML_iff]
  exact ⟨hOut, hlin, hg1, (Hypergraph.egirth_eq_top_iff_isAcyclic.mpr
    (isAcyclic_of_three_edges_disjoint (piTwoHypergraph_edgeSet A₁ A₂ A₃) hlin h13)) ▸ le_top⟩

/-- Every `Π`-shaped three-block hypergraph `piTwoHypergraph A₁ A₂ A₃` admits a strictly
positive probability assignment (`p y₁ = p y₂ = 1/3`, uniform `2/3` on `B₁`, `1/3` on `B₂`,
`2/3` on `B₃`). -/
theorem exists_pos_isProb_piTwoHypergraph {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α}
    (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty) :
    ∃ p : α → ℝ, IsProb (piTwoHypergraph A₁ A₂ A₃) p ∧
      ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < p x := by
  classical
  let B₁ := A₁ \ {y₁}; let B₂ := A₂ \ {y₁, y₂}; let B₃ := A₃ \ {y₂}
  have hB₁f := hfin.1.subset (Set.sdiff_subset : B₁ ⊆ A₁)
  have hB₂f := hfin.2.1.subset (Set.sdiff_subset : B₂ ⊆ A₂)
  have hB₃f := hfin.2.2.subset (Set.sdiff_subset : B₃ ⊆ A₃)
  have hc1_pos : (0 : ℝ) < B₁.ncard := by exact_mod_cast (Set.ncard_pos hB₁f).mpr hB.1
  have hc2_pos : (0 : ℝ) < B₂.ncard := by exact_mod_cast (Set.ncard_pos hB₂f).mpr hB.2.1
  have hc3_pos : (0 : ℝ) < B₃.ncard := by exact_mod_cast (Set.ncard_pos hB₃f).mpr hB.2.2
  let p : α → ℝ := fun x ↦
    if x = y₁ then (1 : ℝ) / 3 else if x = y₂ then (1 : ℝ) / 3
    else if x ∈ B₁ then (2 / 3 : ℝ) / B₁.ncard
    else if x ∈ B₂ then (1 / 3 : ℝ) / B₂.ncard else if x ∈ B₃ then (2 / 3 : ℝ) / B₃.ncard else 0
  have hne := piTwo_y₁_ne_y₂ h12 h23 h13
  have hp_y₁ : p y₁ = 1 / 3 := by simp [p]
  have hp_y₂ : p y₂ = 1 / 3 := by simp [p, hne.symm]
  have hp_B₁ : ∀ x ∈ B₁, p x = (2 / 3 : ℝ) / B₁.ncard := fun x hx ↦ by
    have h1 : x ≠ y₁ := Set.mem_singleton_iff.not.mp hx.2
    have h2 : x ≠ y₂ := fun h ↦ Set.disjoint_right.mp h13 (piTwo_y₂_mem h23).2 (h ▸ hx.1)
    simp [p, h1, h2, hx]
  have hp_B₂ : ∀ x ∈ B₂, p x = (1 / 3 : ℝ) / B₂.ncard := fun x hx ↦ by
    have h1 : x ≠ y₁ := fun h ↦ hx.2 (Or.inl h)
    have h2 : x ≠ y₂ := fun h ↦ hx.2 (Or.inr h)
    have hn1 : x ∉ B₁ := fun h ↦ Set.disjoint_left.mp (piTwo_disjoint_B₁_A₂ h12) h hx.1
    simp [p, h1, h2, hn1, hx]
  have hp_B₃ : ∀ x ∈ B₃, p x = (2 / 3 : ℝ) / B₃.ncard := fun x hx ↦ by
    have h1 : x ≠ y₁ := fun h ↦ Set.disjoint_left.mp h13 (piTwo_y₁_mem h12).1 (h ▸ hx.1)
    have h2 : x ≠ y₂ := Set.mem_singleton_iff.not.mp hx.2
    have hn1 : x ∉ B₁ := fun h ↦
      Set.disjoint_left.mp (h13.mono Set.sdiff_subset Set.sdiff_subset) h hx
    have hn2 : x ∉ B₂ := fun h ↦ Set.disjoint_left.mp (piTwo_disjoint_B₃_A₂ h23) hx h.1
    simp [p, h1, h2, hn1, hn2, hx]
  have hp_pos : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < p x := fun x hx ↦ by
    by_cases h1 : x = y₁
    · rw [h1, hp_y₁]; positivity
    · by_cases h2 : x = y₂
      · rw [h2, hp_y₂]; positivity
      · rw [piTwoHypergraph_vertexSet] at hx
        rcases hx with (hx1 | hx2) | hx3
        · rw [hp_B₁ x ⟨hx1, h1⟩]; positivity
        · rw [hp_B₂ x ⟨hx2, fun h ↦ h.elim h1 h2⟩]; positivity
        · rw [hp_B₃ x ⟨hx3, h2⟩]; positivity
  have hsum_unif : ∀ (S : Set α) (hS : S.Finite) {c : ℝ}, (0 : ℝ) < S.ncard →
      (∀ x ∈ S, p x = c / S.ncard) → ∑ x ∈ hS.toFinset, p x = c := fun S hS {_} hc hval ↦ by
    rw [Finset.sum_congr rfl fun x hx ↦ hval x (hS.mem_toFinset.mp hx),
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    exact mul_div_cancel₀ _ hc.ne'
  refine ⟨p, isProb_piTwoHypergraph_of_sums hfin (fun x hx ↦ (hp_pos x hx).le) ?_ ?_ ?_, hp_pos⟩
  · rw [piTwo_sum_A₁ hfin.1 h12, hsum_unif _ hB₁f hc1_pos hp_B₁, hp_y₁]; norm_num
  · rw [piTwo_sum_A₂ hfin.2.1 h12 h23 h13, hsum_unif _ hB₂f hc2_pos hp_B₂, hp_y₁, hp_y₂]; norm_num
  · rw [piTwo_sum_A₃ hfin.2.2 h23, hsum_unif _ hB₃f hc3_pos hp_B₃, hp_y₂]; norm_num

/-- **Existence and uniqueness of MLE on `piTwoHypergraph`**: under positive sample frequencies
`0 < n x` for all `x ∈ V(piTwoHypergraph A₁ A₂ A₃)`, there exists a unique bundled probability
state `s : ProbState (piTwoHypergraph A₁ A₂ A₃)` that is an MLE for `n`. -/
theorem existsUnique_probState_isMLE_piTwoHypergraph {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α}
    (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    {n : α → ℕ} (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    ∃! s : ProbState (piTwoHypergraph A₁ A₂ A₃), s.IsMLE n :=
  existsUnique_probState_isMLE_of_forall_pos
    (isOutcomeHypergraph_piTwoHypergraph hfin h12 h23).vertexSet_finite hn
    (exists_pos_isProb_piTwoHypergraph hfin h12 h23 h13 hB)

/-- The five-vertex simplified `Π` hypergraph from Fig. 5 (`\label{f:simplified}`, lines 745–785),
encoding the macro-outcomes `(b₁, y₁, b₂, y₂, b₃)` as `Fin 5` with operations
`{{0, 1}, {1, 2, 3}, {3, 4}}`. -/
def simplifiedPiHypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2, 3}, {3, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `simplifiedPiHypergraph`. -/
lemma simplifiedPiHypergraph_def :
    V(simplifiedPiHypergraph) = Set.univ ∧
      E(simplifiedPiHypergraph) = {{0, 1}, {1, 2, 3}, {3, 4}} := ⟨rfl, rfl⟩

@[simp, grind =] theorem simplifiedPiHypergraph_vertexSet :
    V(simplifiedPiHypergraph) = Set.univ := by rfl
@[simp, grind =] theorem simplifiedPiHypergraph_edgeSet :
    E(simplifiedPiHypergraph) = {{0, 1}, {1, 2, 3}, {3, 4}} := by rfl

/-- Characterization of `IsProb` on `simplifiedPiHypergraph` (Section 10, lines 781–785). -/
theorem isProb_simplifiedPiHypergraph_iff {p : Fin 5 → ℝ} :
    IsProb simplifiedPiHypergraph p ↔ (∀ i : Fin 5, 0 ≤ p i) ∧
      p 0 + p 1 = 1 ∧ p 1 + p 2 + p 3 = 1 ∧ p 3 + p 4 = 1 := by
  have hf1 : ({0, 1} : Set (Fin 5)).Finite := Set.toFinite _
  have hf2 : ({1, 2, 3} : Set (Fin 5)).Finite := Set.toFinite _
  have hf3 : ({3, 4} : Set (Fin 5)).Finite := Set.toFinite _
  have hs1 : (∑ x ∈ hf1.toFinset, p x) = p 0 + p 1 := by
    rw [show hf1.toFinset = {0, 1} from by ext x; fin_cases x <;> simp, Finset.sum_pair (by decide)]
  have hs2 : (∑ x ∈ hf2.toFinset, p x) = p 1 + p 2 + p 3 := by
    rw [show hf2.toFinset = {1, 2, 3} from by ext x; fin_cases x <;> simp,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  have hs3 : (∑ x ∈ hf3.toFinset, p x) = p 3 + p 4 := by
    rw [show hf3.toFinset = {3, 4} from by ext x; fin_cases x <;> simp, Finset.sum_pair (by decide)]
  rw [isProb_iff, simplifiedPiHypergraph_vertexSet, simplifiedPiHypergraph_edgeSet]
  refine ⟨fun ⟨hIcc, hE⟩ ↦ ⟨fun i ↦ (hIcc i (Set.mem_univ i)).1, ?_, ?_, ?_⟩,
    fun ⟨hnn, h01, h123, h34⟩ ↦ ⟨fun i _ ↦ ⟨hnn i, by
      fin_cases i <;> dsimp <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]⟩, ?_⟩⟩
  · have h := hE {0, 1} (Or.inl rfl); rwa [finsum_mem_eq_finite_toFinset_sum _ hf1, hs1] at h
  · have h := hE {1, 2, 3} (Or.inr (Or.inl rfl))
    rwa [finsum_mem_eq_finite_toFinset_sum _ hf2, hs2] at h
  · have h := hE {3, 4} (Or.inr (Or.inr rfl))
    rwa [finsum_mem_eq_finite_toFinset_sum _ hf3, hs3] at h
  · rintro B (rfl | rfl | rfl) <;> first
      | rw [finsum_mem_eq_finite_toFinset_sum _ hf1, hs1, h01]
      | rw [finsum_mem_eq_finite_toFinset_sum _ hf2, hs2, h123]
      | rw [finsum_mem_eq_finite_toFinset_sum _ hf3, hs3, h34]

/-- Total probability mass $p(S) = \sum_{x \in S} p(x)$ on an outcome subset `S : Set α`
(Section 10, line 736). -/
noncomputable def subsetProb {α : Type*} (S : Set α) (p : α → ℝ) : ℝ := ∑ᶠ x ∈ S, p x

/-- Definitional unfolding of `subsetProb`. -/
lemma subsetProb_def {α : Type*} (S : Set α) (p : α → ℝ) :
    subsetProb S p = ∑ᶠ x ∈ S, p x := by rfl

@[simp, grind =] theorem subsetProb_eq_sum_toFinset {α : Type*} {S : Set α} (hS : S.Finite)
    (p : α → ℝ) : subsetProb S p = ∑ x ∈ hS.toFinset, p x := by
  rw [subsetProb_def, finsum_mem_eq_finite_toFinset_sum p hS]

/-- Every probability assignment on `piTwoHypergraph A₁ A₂ A₃` induces a valid probability
assignment on `simplifiedPiHypergraph` via `![subsetProb B₁ p, p y₁, subsetProb B₂ p, p y₂,
subsetProb B₃ p]`. -/
theorem isProb_simplifiedPiHypergraph_of_isProb_piTwoHypergraph {α : Type*} {A₁ A₂ A₃ : Set α}
    {y₁ y₂ : α} (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃) {p : α → ℝ}
    (hp : IsProb (piTwoHypergraph A₁ A₂ A₃) p) :
    IsProb simplifiedPiHypergraph
      ![subsetProb (A₁ \ {y₁}) p, p y₁, subsetProb (A₂ \ {y₁, y₂}) p, p y₂,
        subsetProb (A₃ \ {y₂}) p] := by
  rw [isProb_simplifiedPiHypergraph_iff]
  have hB₁f := hfin.1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)
  have hB₂f := hfin.2.1.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)
  have hB₃f := hfin.2.2.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)
  have h1 := hp.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inl rfl) hfin.1
  have h2 :=
    hp.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inr (Or.inl rfl)) hfin.2.1
  have h3 :=
    hp.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inr (Or.inr rfl)) hfin.2.2
  rw [piTwo_sum_A₁ hfin.1 h12, ← subsetProb_eq_sum_toFinset hB₁f] at h1
  rw [piTwo_sum_A₂ hfin.2.1 h12 h23 h13, ← subsetProb_eq_sum_toFinset hB₂f] at h2
  rw [piTwo_sum_A₃ hfin.2.2 h23, ← subsetProb_eq_sum_toFinset hB₃f] at h3
  have hnn : ∀ {S : Set α} (hS : S.Finite), S ⊆ V(piTwoHypergraph A₁ A₂ A₃) → 0 ≤ subsetProb S p :=
    fun hS hSV ↦ by
      rw [subsetProb_eq_sum_toFinset hS]
      exact Finset.sum_nonneg fun x hx ↦ hp.nonneg (hSV (hS.mem_toFinset.mp hx))
  refine ⟨fun i ↦ ?_, by dsimp; linarith [h1], by dsimp; linarith [h2], by dsimp; linarith [h3]⟩
  fin_cases i <;> dsimp
  · exact hnn hB₁f fun _ hx ↦ mem_piTwo_V_of_mem_A₁ hx.1
  · exact hp.nonneg (mem_piTwo_V_of_mem_A₁ (piTwo_y₁_mem h12).1)
  · exact hnn hB₂f fun _ hx ↦ mem_piTwo_V_of_mem_A₂ hx.1
  · exact hp.nonneg (mem_piTwo_V_of_mem_A₃ (piTwo_y₂_mem h23).2)
  · exact hnn hB₃f fun _ hx ↦ mem_piTwo_V_of_mem_A₃ hx.1

end PiTwoAndSimplified


end Papers.arxiv_2401_11253
