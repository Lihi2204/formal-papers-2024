module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2411_04560.LowerOrientableBasics
public import Papers.arxiv_2411_04560.LowerOrientableF2

/-!
# Lower Orientable Total Domination Characterization and Non-Vacuity Witnesses

This module completes the characterization of connected graphs with lower orientable total
domination number $\dom_t(G) = |V(G)| - 1$ (Result `r:char`, Section 1 of Blázsik and Nagy,
`arXiv:2411.04560v1`) and provides concrete non-vacuity witnesses for the headline theorems, under
standard Lean axioms:

1. **$\mathcal{F}_3$ reduction**: `inFamilyF3_lower_eq_card_sub_one_cases`.
2. **Result `r:char`**: `lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected` and
   `InClassC.lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected`.
3. **Concrete non-vacuity witnesses**: `pawGraph4` ($\mathcal{F} \subseteq \mathcal{F}_1$),
   `bowtieGraph5` ($\mathcal{F}_3 \setminus (\mathcal{F}_1 \cup \mathcal{F}_2)$), and
   `pawDisjointTriangle7` (disconnected graph in $\mathcal{C}$ with $\DOM_t = 6$).

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`),
  Section 1 (Result `r:char`, lines 69–71).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Reduction for Family $\mathcal{F}_3$ -/

section FamilyF3Reduction

private lemma path_adj_of_isF1Spine {V : Type*} {R : SimpleGraph V} {k : ℕ}
    {t : Fin (k + 1) ↪ V} (hpath : ∀ i : Fin k, R.Adj (t i.castSucc) (t i.succ))
    {i j : Fin (k + 1)} (hij : j.1 = i.1 + 1) : R.Adj (t i) (t j) := by
  have hi : i.1 < k := by have := j.2; omega
  have h1 : (⟨i.1, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
  have h2 : (⟨i.1, hi⟩ : Fin k).succ = j := Fin.ext (by simp [hij])
  rw [← h1, ← h2]; exact hpath ⟨i.1, hi⟩

private lemma inFamilyF_structure {V : Type*} {R : SimpleGraph V}
    {k : ℕ} {t : Fin (k + 1) ↪ V} (hsp : IsF1Spine R k t)
    (hdeg_last : vertexDegree R (t (Fin.last k)) = 2)
    (hemp : IsEmpty {x : V | x ∉ Set.range t}) :
    3 ≤ k ∧ Function.Surjective t ∧
    ∃ a : Fin (k + 1), 1 ≤ a.1 ∧ a.1 + 2 ≤ k ∧
      ∀ i j : Fin (k + 1), R.Adj (t i) (t j) ↔
        (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) ∨
        (i = a ∧ j = Fin.last k) ∨ (i = Fin.last k ∧ j = a) := by
  classical
  obtain ⟨hk, hdeg0, _, hpath, hedges, _⟩ := isF1Spine_iff.mp hsp
  have hsurj : Function.Surjective t := fun v ↦ by by_contra hv; exact hemp.false ⟨v, hv⟩
  let pred : Fin (k + 1) := ⟨k - 1, by omega⟩
  have hadj_pred : R.Adj (t (Fin.last k)) (t pred) :=
    (path_adj_of_isF1Spine hpath (by simp [pred]; omega)).symm
  have hdiff1 : (R.neighborSet (t (Fin.last k)) \ {t pred}).ncard = 1 := by
    have hnc := Set.ncard_sdiff_singleton_of_mem
      (s := R.neighborSet (t (Fin.last k))) hadj_pred
    rw [← vertexDegree_def, hdeg_last] at hnc; omega
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hdiff1
  obtain ⟨a, rfl⟩ := hsurj u
  have ha_mem : t a ∈ R.neighborSet (t (Fin.last k)) \ {t pred} := hu_eq ▸ Set.mem_singleton _
  have hadj_last_a : R.Adj (t (Fin.last k)) (t a) := ha_mem.1
  have ha_ne_pred : a ≠ pred := fun h ↦ ha_mem.2 (congrArg t h)
  have ha_ne_last : a ≠ Fin.last k := fun h ↦ R.loopless.irrefl _ (h ▸ hadj_last_a)
  have ha_ne_zero : a ≠ 0 := fun ha0 ↦ by
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (by rw [← vertexDegree_def, hdeg0])
    have hy1 : t ⟨1, by omega⟩ ∈ R.neighborSet (t 0) := path_adj_of_isF1Spine hpath (by simp)
    have hyl : t (Fin.last k) ∈ R.neighborSet (t 0) := (ha0 ▸ hadj_last_a).symm
    rw [hy, Set.mem_singleton_iff] at hy1 hyl
    have hk1 : k = 1 := congrArg Fin.val (t.injective (hyl.trans hy1.symm))
    exact ha_ne_pred (Fin.ext (by simp [ha0, pred, hk1]))
  have ha_ge1 : 1 ≤ a.1 := Nat.pos_of_ne_zero fun h ↦ ha_ne_zero (Fin.ext h)
  have ha_le : a.1 + 2 ≤ k := by
    have : a.1 ≠ k := fun h ↦ ha_ne_last (Fin.ext h)
    have : a.1 ≠ k - 1 := fun h ↦ ha_ne_pred (Fin.ext h)
    have := a.2; omega
  have hns_last : R.neighborSet (t (Fin.last k)) = {t pred, t a} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ if hxp : x = t pred then Or.inl hxp else Or.inr ?_,
      fun h ↦ h.elim (· ▸ hadj_pred) (· ▸ hadj_last_a)⟩
    have hm : x ∈ R.neighborSet (t (Fin.last k)) \ {t pred} := ⟨hx, hxp⟩
    rwa [hu_eq, Set.mem_singleton_iff] at hm
  refine ⟨by omega, hsurj, a, ha_ge1, ha_le, fun i j ↦ ⟨fun hij ↦ ?_, fun hor ↦ ?_⟩⟩
  · rcases hedges (t i) ⟨i, rfl⟩ (t j) hij with h1 | h2 | ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hi : i = Fin.last k := t.injective h1
      have hm : t j ∈ R.neighborSet (t (Fin.last k)) := h1 ▸ hij
      rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.elim (fun hjp ↦ Or.inl (Or.inr (by
        have hj := congrArg Fin.val (t.injective hjp); simp only [pred] at hj; simp [hi]; omega)))
        (fun hja ↦ Or.inr (Or.inr ⟨hi, t.injective hja⟩))
    · have hj : j = Fin.last k := t.injective h2
      have hm : t i ∈ R.neighborSet (t (Fin.last k)) := h2 ▸ hij.symm
      rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.elim (fun hip ↦ Or.inl (Or.inl (by
        have hi := congrArg Fin.val (t.injective hip); simp only [pred] at hi; simp [hj]; omega)))
        (fun hia ↦ Or.inr (Or.inl ⟨t.injective hia, hj⟩))
    · exact Or.inl (Or.inl (by
        have h1' := congrArg Fin.val (t.injective h1); have h2' := congrArg Fin.val (t.injective h2)
        simp only [Fin.val_castSucc] at h1'; simp only [Fin.val_succ] at h2'; omega))
    · exact Or.inl (Or.inr (by
        have h1' := congrArg Fin.val (t.injective h1); have h2' := congrArg Fin.val (t.injective h2)
        simp only [Fin.val_succ] at h1'; simp only [Fin.val_castSucc] at h2'; omega))
  · rcases hor with (h1 | h2) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [path_adj_of_isF1Spine hpath h1, (path_adj_of_isF1Spine hpath h2).symm,
      hadj_last_a.symm, hadj_last_a]

private lemma inFamilyF_unique_deg_one {V : Type*} [Finite V] {R : SimpleGraph V}
    {k : ℕ} {t : Fin (k + 1) ↪ V} (hsp : IsF1Spine R k t)
    (hsurj : Function.Surjective t) {v : V} (hv : vertexDegree R v = 1) : v = t 0 := by
  classical
  obtain ⟨hk, _, hdeg_last, hpath, _, _⟩ := isF1Spine_iff.mp hsp
  obtain ⟨i, rfl⟩ := hsurj v
  by_contra hne
  have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hne (congrArg t (Fin.ext h))
  by_cases hik : i.1 = k
  · rw [show i = Fin.last k from Fin.ext hik] at hv; omega
  · have hlt : i.1 < k := by have := i.2; omega
    have hsub : ({t ⟨i.1 - 1, by omega⟩, t ⟨i.1 + 1, by omega⟩} : Set V) ⊆ R.neighborSet (t i) := by
      rintro x (rfl | rfl)
      exacts [(path_adj_of_isF1Spine hpath (by simp; omega)).symm,
        path_adj_of_isF1Spine hpath (by simp)]
    have hne12 : t ⟨i.1 - 1, by omega⟩ ≠ t ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (t.injective h); simp at this
    have hge2 : 2 ≤ vertexDegree R (t i) := by
      rw [vertexDegree_def, ← Set.ncard_pair hne12]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

private lemma digraph_isOrientationOf_of_fin_rel {V : Type*} {G' : SimpleGraph V} {k : ℕ}
    (e : Fin (k + 1) ≃ V) (rel : Fin (k + 1) → Fin (k + 1) → Prop)
    (hasym : ∀ i j, rel i j → rel j i → False)
    (hiff : ∀ i j, (rel i j ∨ rel j i) ↔ G'.Adj (e i) (e j)) :
    (Digraph.mk fun u v ↦ rel (e.symm u) (e.symm v)).IsOrientationOf G' := by
  refine ⟨fun u v huv hvu ↦ hasym _ _ huv hvu, ?_⟩
  ext u v; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
  have hu : e (e.symm u) = u := e.apply_symm_apply u
  have hv : e (e.symm v) = v := e.apply_symm_apply v
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨h.ne, (hiff _ _).mpr (by simpa [hu, hv] using h)⟩⟩
  simpa [hu, hv] using (hiff (e.symm u) (e.symm v)).mp h

private lemma f3_case_a_ge_two_false {V : Type*} [Fintype V] {G R : SimpleGraph V}
    (hRG : R ≤ G) (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1)
    {k : ℕ} (hk3 : 3 ≤ k) (e : Fin (k + 1) ≃ V)
    {a b : Fin (k + 1)} (ha2 : 2 ≤ a.1) (ha_le : a.1 + 2 ≤ k) (hb2 : 2 ≤ b.1)
    (hR_adj : ∀ i j : Fin (k + 1), R.Adj (e i) (e j) ↔
      (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) ∨
      (i = a ∧ j = Fin.last k) ∨ (i = Fin.last k ∧ j = a))
    (hG_0b : G.Adj (e 0) (e b)) : False := by
  classical
  let G' : SimpleGraph V := R ⊔ SimpleGraph.fromEdgeSet {s(e 0, e b)}
  have hG'_le : G' ≤ G := sup_le hRG fun u v huv ↦ by
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huv
    exact huv.1.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hG_0b) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hG_0b.symm)
  have hG'_adj : ∀ i j : Fin (k + 1), G'.Adj (e i) (e j) ↔
      (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) ∨
      (i = a ∧ j = Fin.last k) ∨ (i = Fin.last k ∧ j = a) ∨
      (i = 0 ∧ j = b) ∨ (i = b ∧ j = 0) := fun i j ↦ by
    simp only [G', SimpleGraph.sup_adj, hR_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, e.injective.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro ((h | h | h) | ⟨h1, _⟩)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h1))]
    · rintro (h | h | h | h)
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)), Or.inl (Or.inr (Or.inr h)),
        Or.inr ⟨h, fun heq ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            have hval := congrArg Fin.val heq <;> simp only [Fin.val_zero] at hval <;> omega⟩]
  have hfinish : ∀ (rel : Fin (k + 1) → Fin (k + 1) → Prop) (x₀ y₀ : Fin (k + 1)), x₀ ≠ y₀ →
      (∀ i j, rel i j → rel j i → False) →
      (∀ i j, (rel i j ∨ rel j i) ↔ G'.Adj (e i) (e j)) →
      (∀ j : Fin (k + 1), ∃ i : Fin (k + 1), i ≠ x₀ ∧ i ≠ y₀ ∧ rel i j) → False := by
    intro rel x₀ y₀ hxy hasym hiff hdom
    let D : Digraph V := { Adj := fun u v ↦ rel (e.symm u) (e.symm v) }
    have hDor : D.IsOrientationOf G' := digraph_isOrientationOf_of_fin_rel e rel hasym hiff
    have hxyV : e x₀ ≠ e y₀ := fun h ↦ hxy (e.injective h)
    have htds : IsTotalDominatingSet D ((Finset.univ.erase (e x₀)).erase (e y₀)) :=
      isTotalDominatingSet_iff.mpr fun v ↦ by
        obtain ⟨j, rfl⟩ := e.surjective v
        obtain ⟨i, hix, hiy, hrij⟩ := hdom j
        refine ⟨e i, Finset.mem_erase.mpr ⟨fun h ↦ hiy (e.injective h),
          Finset.mem_erase.mpr ⟨fun h ↦ hix (e.injective h), Finset.mem_univ _⟩⟩, ?_⟩
        change rel (e.symm (e i)) (e.symm (e j)); rwa [e.symm_apply_apply, e.symm_apply_apply]
    have hDval : IsValidOrientation G' D := isValidOrientation_iff.mpr ⟨hDor, htds.one_le_inDegree⟩
    have hcard_ge2 : 2 ≤ Fintype.card V := by
      have hle := Finset.card_le_card (Finset.subset_univ ({e x₀, e y₀} : Finset V))
      rw [Finset.card_pair hxyV, Finset.card_univ] at hle; exact hle
    have hS_card : ((Finset.univ.erase (e x₀)).erase (e y₀)).card = Fintype.card V - 2 := by
      have hy : e y₀ ∈ Finset.univ.erase (e x₀) :=
        Finset.mem_erase.mpr ⟨hxyV.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]; omega
    have h1 := lowerOrientableTotalDomNumber_le_of_le hG'_le (inClassC_iff.mpr ⟨D, hDval⟩)
    have h2 := lowerOrientableTotalDomNumber_le_totalDominationNumber hDval
    have h3 := totalDominationNumber_le_of_isTotalDominatingSet htds
    omega
  by_cases hab : a.1 ≤ b.1
  · let rel : Fin (k + 1) → Fin (k + 1) → Prop := fun i j ↦
      (i.1 = 0 ∧ j.1 = 1) ∨ (1 ≤ j.1 ∧ j.1 < a.1 ∧ i.1 = j.1 + 1) ∨
      (a.1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (i = Fin.last k ∧ j = a) ∨ (i = b ∧ j = 0)
    refine hfinish rel 0 ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))
      (fun i j h1 h2 ↦ ?_) (fun i j ↦ ?_) (fun j ↦ ?_)
    · rcases h1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at * <;> omega
    · rw [hG'_adj]; simp only [rel, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · by_cases hj0 : j.1 = 0
      · exact ⟨b, Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega),
          Fin.ne_of_val_ne (by change b.1 ≠ 1; omega),
          Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Fin.ext hj0⟩)))⟩
      · by_cases hja : j.1 < a.1
        · exact ⟨⟨j.1 + 1, by have := a.2; omega⟩,
            Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega),
            Fin.ne_of_val_ne (by change j.1 + 1 ≠ 1; omega), Or.inr (Or.inl ⟨by omega, hja, rfl⟩)⟩
        · by_cases hjeq : j.1 = a.1
          · exact ⟨Fin.last k, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega),
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Fin.ext hjeq⟩)))⟩
          · exact ⟨⟨j.1 - 1, by have := j.2; omega⟩,
              Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega),
              Fin.ne_of_val_ne (by change j.1 - 1 ≠ 1; omega),
              Or.inr (Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩))⟩
  · have hba : b.1 < a.1 := by omega
    let rel : Fin (k + 1) → Fin (k + 1) → Prop := fun i j ↦
      (j.1 < k ∧ j.1 = i.1 + 1) ∨ (i = Fin.last k ∧ j.1 = k - 1) ∨
      (i = a ∧ j = Fin.last k) ∨ (i = b ∧ j = 0)
    refine hfinish rel ⟨k - 1, by omega⟩ (Fin.last k)
      (Fin.ne_of_val_ne (by simp; omega)) (fun i j h1 h2 ↦ ?_) (fun i j ↦ ?_) (fun j ↦ ?_)
    · rcases h1 with ⟨_, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at * <;> omega
    · rw [hG'_adj]; have := i.2; have := j.2
      simp only [rel, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · by_cases hj0 : j.1 = 0
      · exact ⟨b, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega),
          Or.inr (Or.inr (Or.inr ⟨rfl, Fin.ext hj0⟩))⟩
      · by_cases hjk : j.1 < k
        · exact ⟨⟨j.1 - 1, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
            Fin.ne_of_val_ne (by simp; omega), Or.inl ⟨hjk, by simp; omega⟩⟩
        · exact ⟨a, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega),
            Or.inr (Or.inr (Or.inl ⟨rfl, Fin.ext (by have := j.2; simp; omega)⟩))⟩

/-- Every graph $G \in \mathcal{F}_3$ whose lower orientable total domination number equals
$|V(G)| - 1$ is isomorphic to $K_4$, $K_{2,3}$, or the diamond graph $K_4 - e$. -/
theorem inFamilyF3_lower_eq_card_sub_one_cases
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hF3 : InFamilyF3 G) (hlow : lowerOrientableTotalDomNumber G = Fintype.card V - 1) :
    Nonempty (G ≃g completeGraph (Fin 4)) ∨
    Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
    Nonempty (G ≃g SimpleGraph.diamondGraph) := by
  classical
  obtain ⟨hconn, R, k, w, hRF1, hsp, hRG, hdiff, hadded⟩ := inFamilyF3_iff.mp hF3
  have : Nonempty V := hconn.nonempty
  have hlow_ge3 := three_le_lowerOrientableTotalDomNumber hF3.inClassC
  have hlow_le_R := lowerOrientableTotalDomNumber_le_of_le hRG hRF1.inClassC
  have hRconn : R.Connected := (inFamilyF1_iff.mp hRF1).1
  by_cases hdeg3 : 3 ≤ vertexDegree R (w (Fin.last k))
  · have := lowerOrientableTotalDomNumber_le_card_sub_two_of_isF1Spine_deg_ge_three hRconn hsp hdeg3
    omega
  · have hdeg2 : vertexDegree R (w (Fin.last k)) = 2 := by
      have := (isF1Spine_iff.mp hsp).2.2.1; omega
    obtain ⟨_, k', t, ht_sp, ht_deg_last, ht_empty⟩ :=
      inFamilyF_iff.mp (InFamilyF.of_isF1Spine_deg_two hRconn hsp hdeg2)
    obtain ⟨hk'3, ht_surj, a, ha1, ha_le, hR_adj⟩ :=
      inFamilyF_structure ht_sp ht_deg_last ht_empty
    have hw0_eq : w 0 = t 0 :=
      inFamilyF_unique_deg_one ht_sp ht_surj (isF1Spine_iff.mp hsp).2.1
    obtain ⟨x₀, hx₀_nR, hx₀_G⟩ : ({v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rcases hadded with h1 | ⟨h2, _⟩ <;> omega)
    rw [hw0_eq] at hx₀_nR hx₀_G
    by_cases ha_eq1 : a.1 = 1
    · have hF2 : InFamilyF2 G := by
        refine inFamilyF2_iff.mpr ⟨hconn, t 0, ?_, ⟨⟨t ⟨1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val (t.injective h); simp at this⟩⟩, ?_⟩
        · have hadj01 : R.Adj (t 0) (t ⟨1, by omega⟩) :=
            (hR_adj 0 ⟨1, by omega⟩).mpr (Or.inl (Or.inl (by simp)))
          have hne_x : t ⟨1, by omega⟩ ≠ x₀ := fun h ↦ hx₀_nR (h ▸ hadj01)
          have hsub : ({t ⟨1, by omega⟩, x₀} : Set V) ⊆ G.neighborSet (t 0) := by
            rintro z (rfl | rfl); exacts [hRG hadj01, hx₀_G]
          rw [vertexDegree_def, ← Set.ncard_pair hne_x]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        · refine isDisjointUnionOfCycles_iff.mpr fun v ↦ ?_
          obtain ⟨i, hi_eq⟩ := ht_surj v.1
          have hi_ne0 : i.1 ≠ 0 := fun h ↦ v.2 (hi_eq.symm.trans (congrArg t (Fin.ext h)))
          have hind : ∀ u₁ u₂ : {x : V | x ≠ t 0},
              (G.induce {x : V | x ≠ t 0}).Adj u₁ u₂ ↔ R.Adj u₁.1 u₂.1 := fun u₁ u₂ ↦
            ⟨fun h ↦ by
              by_contra hnR
              rcases hdiff u₁.1 u₂.1 h hnR with h1 | h2
              exacts [u₁.2 (h1.trans hw0_eq), u₂.2 (h2.trans hw0_eq)], fun h ↦ hRG h⟩
          let mk : ∀ j : Fin (k' + 1), 0 < j.1 → {x : V | x ≠ t 0} := fun j hj ↦
            ⟨t j, fun h ↦ by
              have := congrArg Fin.val (t.injective h); simp only [Fin.val_zero] at this; omega⟩
          have hdeg_pair : ∀ (p q : Fin (k' + 1)) (hp : 0 < p.1) (hq : 0 < q.1), p ≠ q →
              (∀ j : Fin (k' + 1), 0 < j.1 → (R.Adj (t i) (t j) ↔ j = p ∨ j = q)) →
              vertexDegree (G.induce {x : V | x ≠ t 0}) v = 2 := by
            intro p q hp hq hpq hiff
            have hset : (G.induce {x : V | x ≠ t 0}).neighborSet v = {mk p hp, mk q hq} := by
              ext z; obtain ⟨j, hj_eq⟩ := ht_surj z.1
              have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦
                z.2 (hj_eq.symm.trans (congrArg t (Fin.ext h)))
              simp only [SimpleGraph.mem_neighborSet, hind, ← hi_eq, ← hj_eq, hiff j hj0,
                Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, mk, t.injective.eq_iff]
            rw [vertexDegree_def, hset,
              Set.ncard_pair fun h ↦ hpq (t.injective (congrArg Subtype.val h))]
          by_cases hi1 : i.1 = 1
          · refine hdeg_pair ⟨2, by omega⟩ (Fin.last k') (by simp) (by simp; omega)
              (Fin.ne_of_val_ne (by simp; omega)) fun j hj0 ↦ ?_
            simp only [hR_adj, Fin.ext_iff, Fin.val_last, ha_eq1]; omega
          · by_cases hik : i.1 = k'
            · refine hdeg_pair ⟨k' - 1, by omega⟩ ⟨1, by omega⟩ (by simp; omega) (by simp)
                (Fin.ne_of_val_ne (by simp; omega)) fun j hj0 ↦ ?_
              simp only [hR_adj, Fin.ext_iff, Fin.val_last, ha_eq1]; omega
            · refine hdeg_pair ⟨i.1 - 1, by omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩
                (by simp; omega) (by simp) (Fin.ne_of_val_ne (by simp)) fun j hj0 ↦ ?_
              simp only [hR_adj, Fin.ext_iff, Fin.val_last, ha_eq1]; have := i.2; omega
      exact inFamilyF2_lower_eq_card_sub_one_cases hF2 hlow
    · let e : Fin (k' + 1) ≃ V := Equiv.ofBijective t ⟨t.injective, ht_surj⟩
      obtain ⟨b, hb_eq⟩ := e.surjective x₀
      have hb2 : 2 ≤ b.1 := by
        have hb0 : b ≠ 0 := fun h ↦ G.loopless.irrefl _ ((hb_eq.symm.trans (congrArg e h)) ▸ hx₀_G)
        have hb1 : b.1 ≠ 1 :=
          fun h ↦ hx₀_nR (hb_eq ▸ (hR_adj 0 b).mpr (Or.inl (Or.inl (by simp [h]))))
        have : b.1 ≠ 0 := fun h ↦ hb0 (Fin.ext h); omega
      exact False.elim (f3_case_a_ge_two_false hRG hlow hk'3 e (by omega) ha_le hb2
        hR_adj (hb_eq ▸ hx₀_G))

end FamilyF3Reduction

/-! ### 2. Result `r:char`: Connected Characterization of $\dom_t(G) = |V(G)| - 1$ -/

section ResultRChar

/-- **Result `r:char` (Section 1)**: a connected finite simple graph `G` belongs to $\mathcal{C}$
and satisfies $\dom_t(G) = |V(G)| - 1$ if and only if $G \in \mathcal{F}$ or $G$ is isomorphic
to $K_4$, $K_{2,3}$, or the diamond graph $K_4 - e$. -/
theorem lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    (InClassC G ∧ lowerOrientableTotalDomNumber G = Fintype.card V - 1) ↔
      (InFamilyF G ∨ Nonempty (G ≃g completeGraph (Fin 4)) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
        Nonempty (G ≃g SimpleGraph.diamondGraph)) := by
  have : Nonempty V := hconn.nonempty
  constructor
  · rintro ⟨hG, hlow⟩
    have hup := hG.upperOrientableTotalDomNumber_eq_card_sub_one_of_lower hlow
    rcases (upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected hconn).mp ⟨hG, hup⟩ with
      hF1 | hF2 | hF3
    · obtain ⟨_, k, w, hsp⟩ := inFamilyF1_iff.mp hF1
      by_cases hdeg3 : 3 ≤ vertexDegree G (w (Fin.last k))
      · have := lowerOrientableTotalDomNumber_le_card_sub_two_of_isF1Spine_deg_ge_three
          hconn hsp hdeg3
        have := three_le_lowerOrientableTotalDomNumber hG; omega
      · have hdeg2 : vertexDegree G (w (Fin.last k)) = 2 := by
          have := (isF1Spine_iff.mp hsp).2.2.1; omega
        exact Or.inl (InFamilyF.of_isF1Spine_deg_two hconn hsp hdeg2)
    · exact Or.inr (inFamilyF2_lower_eq_card_sub_one_cases hF2 hlow)
    · exact Or.inr (inFamilyF3_lower_eq_card_sub_one_cases hF3 hlow)
  · rintro (hF | h | h | h)
    · exact ⟨hF.inFamilyF1.inClassC, hF.lowerOrientableTotalDomNumber_eq_card_sub_one⟩
    · obtain ⟨e⟩ := h
      exact ⟨InClassC.of_iso e.symm completeGraph_fin4_inFamilyF2.inClassC, by
        rw [lowerOrientableTotalDomNumber_eq_of_iso e,
          completeGraph_fin4_lowerOrientableTotalDomNumber, Fintype.card_congr e.toEquiv]; decide⟩
    · obtain ⟨e⟩ := h
      exact ⟨InClassC.of_iso e.symm completeBipartiteGraph_fin2_fin3_inFamilyF2.inClassC, by
        rw [lowerOrientableTotalDomNumber_eq_of_iso e,
          completeBipartiteGraph_fin2_fin3_lowerOrientableTotalDomNumber,
          Fintype.card_congr e.toEquiv]; decide⟩
    · obtain ⟨e⟩ := h
      exact ⟨InClassC.of_iso e.symm diamondGraph_inFamilyF2.inClassC, by
        rw [lowerOrientableTotalDomNumber_eq_of_iso e,
          diamondGraph_lowerOrientableTotalDomNumber, Fintype.card_congr e.toEquiv]; decide⟩

/-- **Result `r:char` (with `InClassC G` explicit)**: for a connected finite simple graph
$G \in \mathcal{C}$, $\dom_t(G) = |V(G)| - 1$ if and only if $G \in \mathcal{F}$ or $G$ is
isomorphic to $K_4$, $K_{2,3}$, or the diamond graph $K_4 - e$. -/
theorem InClassC.lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : InClassC G) (hconn : G.Connected) :
    lowerOrientableTotalDomNumber G = Fintype.card V - 1 ↔
      (InFamilyF G ∨ Nonempty (G ≃g completeGraph (Fin 4)) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∨
        Nonempty (G ≃g SimpleGraph.diamondGraph)) := by
  rw [← Papers.arxiv_2411_04560.lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected hconn]
  exact ⟨fun h ↦ ⟨hG, h⟩, And.right⟩

end ResultRChar

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The paw graph on `Fin 4`: a triangle `{1, 2, 3}` with a pendant edge `0 - 1`. -/
def pawGraph4 : SimpleGraph (Fin 4) :=
  (completeGraph (Fin 4)).deleteEdges {s(0, 2), s(0, 3)}

/-- Definitional unfolding of `pawGraph4`. -/
lemma pawGraph4_def :
    pawGraph4 = (completeGraph (Fin 4)).deleteEdges {s(0, 2), s(0, 3)} := by rfl

@[simp, grind =]
theorem pawGraph4_adj {u v : Fin 4} :
    pawGraph4.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 2) ∧ s(u, v) ≠ s(0, 3) := by simp [pawGraph4]

/-- The paw graph is connected. -/
theorem pawGraph4_connected : pawGraph4.Connected := Connected.mk fun x y ↦ by
  have h1 : ∀ z : Fin 4, pawGraph4.Reachable 1 z := fun z ↦ by
    fin_cases z
    exacts [(pawGraph4_adj.mpr (by decide)).reachable, Reachable.refl 1,
      (pawGraph4_adj.mpr (by decide)).reachable, (pawGraph4_adj.mpr (by decide)).reachable]
  exact (h1 x).symm.trans (h1 y)

/-- The paw graph belongs to family $\mathcal{F}$. -/
theorem pawGraph4_inFamilyF : InFamilyF pawGraph4 := by
  have hdeg0 : vertexDegree pawGraph4 0 = 1 := by
    rw [vertexDegree_def, show pawGraph4.neighborSet 0 = {1} by ext x; fin_cases x <;> simp,
      Set.ncard_singleton]
  have hdeg3 : vertexDegree pawGraph4 3 = 2 := by
    rw [vertexDegree_def, show pawGraph4.neighborSet 3 = {1, 2} by ext x; fin_cases x <;> simp,
      Set.ncard_pair (by decide)]
  refine inFamilyF_iff.mpr ⟨pawGraph4_connected, 3, Function.Embedding.refl (Fin 4), ?_, hdeg3, ?_⟩
  · refine isF1Spine_iff.mpr ⟨by omega, hdeg0, by simpa using hdeg3.symm.le, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> exact pawGraph4_adj.mpr (by decide)
    · intro u _ v huv
      by_cases hu3 : u = 3
      · exact Or.inl hu3
      · by_cases hv3 : v = 3
        · exact Or.inr (Or.inl hv3)
        · by_cases h01 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
          · exact Or.inr (Or.inr ⟨0, h01⟩)
          · exact Or.inr (Or.inr ⟨1, by fin_cases u <;> fin_cases v <;> simp_all [pawGraph4_adj]⟩)
    · exact isDisjointUnionOfCycles_iff.mpr fun z ↦ False.elim (z.2 ⟨z.1, rfl⟩)
  · exact ⟨fun z ↦ z.2 ⟨z.1, rfl⟩⟩

/-- The paw graph belongs to family $\mathcal{F}_1$. -/
theorem pawGraph4_inFamilyF1 : InFamilyF1 pawGraph4 := pawGraph4_inFamilyF.inFamilyF1

/-- The paw graph belongs to class $\mathcal{C}$. -/
theorem pawGraph4_inClassC : InClassC pawGraph4 := pawGraph4_inFamilyF1.inClassC

/-- $\dom_t(\mathrm{paw}) = 3$. -/
theorem pawGraph4_lowerOrientableTotalDomNumber : lowerOrientableTotalDomNumber pawGraph4 = 3 :=
  pawGraph4_inFamilyF.lowerOrientableTotalDomNumber_eq_card_sub_one

/-- $\DOM_t(\mathrm{paw}) = 3$. -/
theorem pawGraph4_upperOrientableTotalDomNumber : upperOrientableTotalDomNumber pawGraph4 = 3 :=
  pawGraph4_inFamilyF1.upperOrientableTotalDomNumber_eq_card_sub_one

/-- The bowtie graph on `Fin 5`: two triangles `{0, 1, 2}` and `{0, 3, 4}` sharing vertex `0`. -/
def bowtieGraph5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(3, 4), s(0, 4)}

/-- Definitional unfolding of `bowtieGraph5`. -/
lemma bowtieGraph5_def :
    bowtieGraph5 =
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(3, 4), s(0, 4)} := by rfl

@[simp, grind =]
theorem bowtieGraph5_adj {u v : Fin 5} :
    bowtieGraph5.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 4) := by
  simp only [bowtieGraph5, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun huv ↦ by subst huv; fin_cases u <;> simp at h⟩⟩

/-- The bowtie graph is connected. -/
theorem bowtieGraph5_connected : bowtieGraph5.Connected := Connected.mk fun x y ↦ by
  have h0 : ∀ z : Fin 5, bowtieGraph5.Reachable 0 z := fun z ↦ by
    fin_cases z
    exacts [Reachable.refl 0, (bowtieGraph5_adj.mpr (by decide)).reachable,
      (bowtieGraph5_adj.mpr (by decide)).reachable, (bowtieGraph5_adj.mpr (by decide)).reachable,
      (bowtieGraph5_adj.mpr (by decide)).reachable]
  exact (h0 x).symm.trans (h0 y)

/-- The bowtie graph belongs to family $\mathcal{F}_3$. -/
theorem bowtieGraph5_inFamilyF3 : InFamilyF3 bowtieGraph5 := by
  let R : SimpleGraph (Fin 5) := bowtieGraph5.deleteEdges {s(0, 1)}
  let w : Fin 5 ↪ Fin 5 := ⟨![1, 2, 0, 3, 4], by decide⟩
  have hR_adj : ∀ u v : Fin 5, R.Adj u v ↔
      s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(0, 4) := fun u v ↦ by
    simp only [R, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, bowtieGraph5_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hR_conn : R.Connected := Connected.mk fun x y ↦ by
    have h02 : R.Adj 0 2 := (hR_adj 0 2).mpr (by decide)
    have h0 : ∀ z : Fin 5, R.Reachable 0 z := fun z ↦ by
      fin_cases z
      exacts [Reachable.refl 0, h02.reachable.trans ((hR_adj 2 1).mpr (by decide)).reachable,
        h02.reachable, ((hR_adj 0 3).mpr (by decide)).reachable,
        ((hR_adj 0 4).mpr (by decide)).reachable]
    exact (h0 x).symm.trans (h0 y)
  have hsp : IsF1Spine R 4 w := by
    refine isF1Spine_iff.mpr ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vertexDegree_def, show R.neighborSet (w 0) =
      {2} by ext x; fin_cases x <;> simp [w, hR_adj],
        Set.ncard_singleton]
    · rw [vertexDegree_def,
        show R.neighborSet (w (Fin.last 4)) = {0, 3} by ext x; fin_cases x <;> simp [w, hR_adj],
        Set.ncard_pair (by decide)]
    · intro i; rw [hR_adj]; fin_cases i <;> dsimp only [w] <;> decide
    · intro u _ v huv
      rcases (hR_adj u v).mp huv with h | h | h | h | h <;> rw [Sym2.eq_iff] at h
      · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨0, Or.inl ⟨h1, h2⟩⟩))
          (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨0, Or.inr ⟨h1, h2⟩⟩))
      · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨1, Or.inr ⟨h1, h2⟩⟩))
          (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨1, Or.inl ⟨h1, h2⟩⟩))
      · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨2, Or.inl ⟨h1, h2⟩⟩))
          (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨2, Or.inr ⟨h1, h2⟩⟩))
      · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨3, Or.inl ⟨h1, h2⟩⟩))
          (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨3, Or.inr ⟨h1, h2⟩⟩))
      · exact h.elim (fun ⟨_, h2⟩ ↦ Or.inr (Or.inl h2)) (fun ⟨h1, _⟩ ↦ Or.inl h1)
    · refine isDisjointUnionOfCycles_iff.mpr fun ⟨z, hz⟩ ↦ False.elim (hz ?_)
      fin_cases z; exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  refine inFamilyF3_iff.mpr ⟨bowtieGraph5_connected, R, 4, w,
    inFamilyF1_iff.mpr ⟨hR_conn, 4, w, hsp⟩, hsp, SimpleGraph.deleteEdges_le _, ?_, Or.inl ?_⟩
  · intro u v huv hnR
    have heq : s(u, v) = s(0, 1) := by
      by_contra hne; exact hnR (SimpleGraph.deleteEdges_adj.mpr ⟨huv, hne⟩)
    rw [Sym2.eq_iff] at heq; exact heq.elim (fun ⟨_, h2⟩ ↦ Or.inr h2) (fun ⟨h1, _⟩ ↦ Or.inl h1)
  · rw [show {v : Fin 5 | ¬ R.Adj (w 0) v ∧ bowtieGraph5.Adj (w 0) v} = {0} by
      ext x; fin_cases x <;> simp [w, hR_adj], Set.ncard_singleton]

/-- The bowtie graph does not belong to $\mathcal{F}_1$ (every vertex has degree at least $2$). -/
theorem bowtieGraph5_not_inFamilyF1 : ¬ InFamilyF1 bowtieGraph5 := fun hF1 ↦ by
  obtain ⟨_, _, w, hsp⟩ := inFamilyF1_iff.mp hF1
  have hdeg1 : vertexDegree bowtieGraph5 (w 0) = 1 := (isF1Spine_iff.mp hsp).2.1
  have hpair : ∀ v a b : Fin 5, a ≠ b → bowtieGraph5.Adj v a → bowtieGraph5.Adj v b →
      2 ≤ vertexDegree bowtieGraph5 v := fun v a b hab ha hb ↦ by
    rw [vertexDegree_def, ← Set.ncard_pair hab]
    exact Set.ncard_le_ncard (by rintro x (rfl | rfl); exacts [ha, hb]) (Set.toFinite _)
  have hge2 : 2 ≤ vertexDegree bowtieGraph5 (w 0) := by
    generalize w 0 = v; fin_cases v
    · exact hpair 0 1 2 (by decide) (by simp) (by simp)
    · exact hpair 1 0 2 (by decide) (by simp) (by simp)
    · exact hpair 2 0 1 (by decide) (by simp) (by simp)
    · exact hpair 3 0 4 (by decide) (by simp) (by simp)
    · exact hpair 4 0 3 (by decide) (by simp) (by simp)
  omega

/-- The bowtie graph does not belong to $\mathcal{F}_2$ (deleting any vertex leaves a vertex of
degree $1$). -/
theorem bowtieGraph5_not_inFamilyF2 : ¬ InFamilyF2 bowtieGraph5 := fun hF2 ↦ by
  obtain ⟨_, s, _, _, hcyc⟩ := inFamilyF2_iff.mp hF2
  rw [isDisjointUnionOfCycles_iff] at hcyc
  have hdeg1 : ∀ (v u : Fin 5) (hv : v ≠ s) (hu : u ≠ s),
      (∀ x : Fin 5, x ≠ s → (bowtieGraph5.Adj v x ↔ x = u)) → False := fun v u hv hu hiff ↦ by
    have hset : (bowtieGraph5.induce {x : Fin 5 | x ≠ s}).neighborSet ⟨v, hv⟩ = {⟨u, hu⟩} := by
      ext ⟨x, hx⟩; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
        Set.mem_singleton_iff, Subtype.ext_iff]; exact hiff x hx
    have h2 := hcyc ⟨v, hv⟩; rw [vertexDegree_def, hset, Set.ncard_singleton] at h2; omega
  fin_cases s
  · exact hdeg1 1 2 (by decide) (by decide) (by intro x; fin_cases x <;> simp)
  · exact hdeg1 2 0 (by decide) (by decide) (by intro x; fin_cases x <;> simp)
  · exact hdeg1 1 0 (by decide) (by decide) (by intro x; fin_cases x <;> simp)
  · exact hdeg1 4 0 (by decide) (by decide) (by intro x; fin_cases x <;> simp)
  · exact hdeg1 3 0 (by decide) (by decide) (by intro x; fin_cases x <;> simp)

/-- The bowtie graph belongs to class $\mathcal{C}$. -/
theorem bowtieGraph5_inClassC : InClassC bowtieGraph5 := bowtieGraph5_inFamilyF3.inClassC

/-- $\DOM_t(\mathrm{bowtie}) = 4$. -/
theorem bowtieGraph5_upperOrientableTotalDomNumber :
    upperOrientableTotalDomNumber bowtieGraph5 = 4 :=
  bowtieGraph5_inFamilyF3.upperOrientableTotalDomNumber_eq_card_sub_one

/-- $\dom_t(\mathrm{bowtie}) = 3$. -/
theorem bowtieGraph5_lowerOrientableTotalDomNumber :
    lowerOrientableTotalDomNumber bowtieGraph5 = 3 := by
  apply le_antisymm _ (three_le_lowerOrientableTotalDomNumber bowtieGraph5_inClassC)
  let D : Digraph (Fin 5) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 3 ∧ v = 4) }
  have hDor : D.IsOrientationOf bowtieGraph5 :=
    ⟨fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> simp [D] at huv hvu, by
      ext u v; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D, bowtieGraph5_adj]
      fin_cases u <;> fin_cases v <;> decide⟩
  let S : Finset (Fin 5) := {0, 1, 2}
  have htds : IsTotalDominatingSet D S := isTotalDominatingSet_iff.mpr fun v ↦ by
    fin_cases v
    exacts [⟨2, by simp [S], by simp [D]⟩, ⟨0, by simp [S], by simp [D]⟩,
      ⟨1, by simp [S], by simp [D]⟩, ⟨0, by simp [S], by simp [D]⟩, ⟨0, by simp [S], by simp [D]⟩]
  have hDval : IsValidOrientation bowtieGraph5 D :=
    isValidOrientation_iff.mpr ⟨hDor, htds.one_le_inDegree⟩
  exact (lowerOrientableTotalDomNumber_le_totalDominationNumber hDval).trans
    ((totalDominationNumber_le_of_isTotalDominatingSet htds).trans_eq (by decide))

/-- Disjoint union of the paw graph (`Fin 4`) and a triangle $K_3$ (`Fin 3`), serving as a
disconnected non-vacuity witness for Theorem `t:main`. -/
def pawDisjointTriangle7 : SimpleGraph (Fin 4 ⊕ Fin 3) :=
  SimpleGraph.sum pawGraph4 (completeGraph (Fin 3))

/-- Definitional unfolding of `pawDisjointTriangle7`. -/
lemma pawDisjointTriangle7_def :
    pawDisjointTriangle7 = SimpleGraph.sum pawGraph4 (completeGraph (Fin 3)) := by rfl

@[simp, grind =]
theorem pawDisjointTriangle7_adj {x y : Fin 4 ⊕ Fin 3} :
    pawDisjointTriangle7.Adj x y ↔
      (∃ u v : Fin 4, x = Sum.inl u ∧ y = Sum.inl v ∧ pawGraph4.Adj u v) ∨
      (∃ u v : Fin 3, x = Sum.inr u ∧ y = Sum.inr v ∧ u ≠ v) := by
  rcases x with u | u <;> rcases y with v | v <;> simp [pawDisjointTriangle7]

private lemma pawDisjointTriangle7_walk_isLeft {x y : Fin 4 ⊕ Fin 3}
    (p : pawDisjointTriangle7.Walk x y) : x.isLeft = y.isLeft := by
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rcases pawDisjointTriangle7_adj.mp hadj with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ <;>
      simpa using ih

/-- `pawDisjointTriangle7` is disconnected. -/
theorem pawDisjointTriangle7_not_connected : ¬ pawDisjointTriangle7.Connected := fun hconn ↦ by
  obtain ⟨p⟩ := hconn (Sum.inl 0) (Sum.inr 0)
  have h := pawDisjointTriangle7_walk_isLeft p; simp at h

private lemma completeGraph_fin3_isDisjointUnionOfCycles :
    IsDisjointUnionOfCycles (completeGraph (Fin 3)) :=
  isDisjointUnionOfCycles_iff.mpr fun v ↦ by
    have hsub : ∀ v a b : Fin 3, a ≠ b → (completeGraph (Fin 3)).neighborSet v = {a, b} →
        vertexDegree (completeGraph (Fin 3)) v = 2 := fun v a b hab hset ↦ by
      rw [vertexDegree_def, hset, Set.ncard_pair hab]
    fin_cases v
    exacts [hsub 0 1 2 (by decide) (by ext x; fin_cases x <;> simp),
      hsub 1 0 2 (by decide) (by ext x; fin_cases x <;> simp),
      hsub 2 0 1 (by decide) (by ext x; fin_cases x <;> simp)]

/-- `pawDisjointTriangle7` belongs to class $\mathcal{C}$. -/
theorem pawDisjointTriangle7_inClassC : InClassC pawDisjointTriangle7 := by
  obtain ⟨D₁, hD₁⟩ := inClassC_iff.mp pawGraph4_inClassC
  obtain ⟨D₂, hD₂⟩ := inClassC_iff.mp completeGraph_fin3_isDisjointUnionOfCycles.inClassC
  obtain ⟨hD₁_or, hD₁_in⟩ := isValidOrientation_iff.mp hD₁
  obtain ⟨hD₂_or, hD₂_in⟩ := isValidOrientation_iff.mp hD₂
  let D : Digraph (Fin 4 ⊕ Fin 3) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u, Sum.inl v => D₁.Adj u v
        | Sum.inr u, Sum.inr v => D₂.Adj u v
        | _, _ => False }
  refine inClassC_iff.mpr ⟨D, isValidOrientation_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro (u | u) (v | v) huv hvu
    exacts [hD₁_or.1 huv hvu, huv.elim, huv.elim, hD₂_or.1 huv hvu]
  · ext x y; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, pawDisjointTriangle7_def]
    rcases x with u | u <;> rcases y with v | v <;> simp only [D, SimpleGraph.sum_adj]
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim hD₁_or.adj_of_adj fun h' ↦ (hD₁_or.adj_of_adj h').symm,
        fun h ↦ ⟨fun he ↦ h.ne (Sum.inl.inj he), hD₁_or.adj_or_adj_of_adj h⟩⟩
    · simp
    · simp
    · exact ⟨fun ⟨_, h⟩ ↦ h.elim hD₂_or.adj_of_adj fun h' ↦ (hD₂_or.adj_of_adj h').symm,
        fun h ↦ ⟨fun he ↦ h.ne (Sum.inr.inj he), hD₂_or.adj_or_adj_of_adj h⟩⟩
  · rintro (v | v)
    · obtain ⟨u, huv⟩ := D₁.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD₁_in v))
      exact Nat.succ_le_of_lt (D.inDegree_pos_iff.mpr ⟨Sum.inl u, huv⟩)
    · obtain ⟨u, huv⟩ := D₂.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD₂_in v))
      exact Nat.succ_le_of_lt (D.inDegree_pos_iff.mpr ⟨Sum.inr u, huv⟩)

/-- $\DOM_t(\mathrm{paw} \sqcup K_3) = 6$. -/
theorem pawDisjointTriangle7_upperOrientableTotalDomNumber :
    upperOrientableTotalDomNumber pawDisjointTriangle7 = 6 := by
  classical
  let G := pawDisjointTriangle7
  let cL : G.ConnectedComponent := G.connectedComponentMk (Sum.inl 0)
  let cR : G.ConnectedComponent := G.connectedComponentMk (Sum.inr 0)
  have hmemL : ∀ u : Fin 4, Sum.inl u ∈ cL.supp := fun u ↦ by
    obtain ⟨p⟩ := pawGraph4_connected u 0
    exact ConnectedComponent.sound
      ⟨p.map (SimpleGraph.Embedding.sumInl (H := completeGraph (Fin 3))).toHom⟩
  have hmemR : ∀ u : Fin 3, Sum.inr u ∈ cR.supp := fun u ↦ by
    have hreach : (completeGraph (Fin 3)).Reachable u 0 := by
      by_cases h : u = 0
      · subst h; exact Reachable.refl 0
      · exact (show (completeGraph (Fin 3)).Adj u 0 from h).reachable
    obtain ⟨p⟩ := hreach
    exact ConnectedComponent.sound ⟨p.map (SimpleGraph.Embedding.sumInr (G := pawGraph4)).toHom⟩
  have hne_LR : cL ≠ cR := fun h ↦ by
    obtain ⟨p⟩ := ConnectedComponent.exact h
    have := pawDisjointTriangle7_walk_isLeft p; simp at this
  have hcomp_eq : ∀ c : G.ConnectedComponent, c = cL ∨ c = cR := fun c ↦ by
    obtain ⟨u | u, rfl⟩ := c.exists_rep; exacts [Or.inl (hmemL u), Or.inr (hmemR u)]
  have hcL_eq : ∀ x : cL, ∃ u : Fin 4, x.1 = Sum.inl u := fun x ↦ by
    rcases hx : x.1 with u | u
    · exact ⟨u, rfl⟩
    · exact (hne_LR ((hx ▸ x.2 : G.connectedComponentMk (Sum.inr u) = cL).symm.trans
        (hmemR u))).elim
  have hcR_eq : ∀ x : cR, ∃ u : Fin 3, x.1 = Sum.inr u := fun x ↦ by
    rcases hx : x.1 with u | u
    · exact (hne_LR ((hmemL u).symm.trans
        (hx ▸ x.2 : G.connectedComponentMk (Sum.inl u) = cR))).elim
    · exact ⟨u, rfl⟩
  let eL : pawGraph4 ≃g cL.toSimpleGraph :=
    { toFun := fun u ↦ ⟨Sum.inl u, hmemL u⟩, invFun := fun x ↦ Classical.choose (hcL_eq x)
      left_inv := fun u ↦ (Sum.inl.inj (Classical.choose_spec (hcL_eq ⟨Sum.inl u, hmemL u⟩))).symm
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hcL_eq x)).symm
      map_rel_iff' := by intro u v; simp [G, SimpleGraph.ConnectedComponent.toSimpleGraph] }
  let eR : completeGraph (Fin 3) ≃g cR.toSimpleGraph :=
    { toFun := fun u ↦ ⟨Sum.inr u, hmemR u⟩, invFun := fun x ↦ Classical.choose (hcR_eq x)
      left_inv := fun u ↦ (Sum.inr.inj (Classical.choose_spec (hcR_eq ⟨Sum.inr u, hmemR u⟩))).symm
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hcR_eq x)).symm
      map_rel_iff' := by intro u v; simp [G, SimpleGraph.ConnectedComponent.toSimpleGraph] }
  let _inst : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite c
  have hcL_up : upperOrientableTotalDomNumber cL.toSimpleGraph = Fintype.card cL - 1 := by
    rw [← upperOrientableTotalDomNumber_eq_of_iso eL, pawGraph4_upperOrientableTotalDomNumber,
      ← Fintype.card_congr eL.toEquiv]; decide
  have hcR_cyc : IsDisjointUnionOfCycles cR.toSimpleGraph :=
    isDisjointUnionOfCycles_iff.mpr fun x ↦ by
      have himg : cR.toSimpleGraph.neighborSet x =
          eR '' (completeGraph (Fin 3)).neighborSet (eR.symm x) := by
        ext y; refine ⟨fun hy ↦ ⟨eR.symm y, eR.symm.map_rel_iff.mpr hy, eR.apply_symm_apply y⟩,
          fun ⟨z, hz, hzy⟩ ↦ hzy ▸ eR.apply_symm_apply x ▸ eR.map_rel_iff.mpr hz⟩
      rw [vertexDegree_def, himg, Set.ncard_image_of_injective _ eR.injective, ← vertexDegree_def]
      exact isDisjointUnionOfCycles_iff.mp completeGraph_fin3_isDisjointUnionOfCycles (eR.symm x)
  rw [← show Fintype.card (Fin 4 ⊕ Fin 3) - 1 = 6 by decide,
    upperOrientableTotalDomNumber_eq_card_sub_one_iff_components pawDisjointTriangle7_inClassC]
  refine ⟨cL, ⟨hcL_up, fun c hc ↦ (hcomp_eq c).elim (fun h ↦ (hc h).elim) (· ▸ hcR_cyc)⟩,
    fun c₁ ⟨hc₁_up, _⟩ ↦ (hcomp_eq c₁).elim id fun h ↦ ?_⟩
  subst h; have := hcR_cyc.upperOrientableTotalDomNumber_eq_card
  have : Fintype.card cR = 3 := by rw [← Fintype.card_congr eR.toEquiv]; decide
  omega

/-- Unconditional non-degenerate disconnected witness for Theorem `t:main`. -/
theorem pawDisjointTriangle7_witness :
    InClassC pawDisjointTriangle7 ∧ ¬ pawDisjointTriangle7.Connected ∧
    upperOrientableTotalDomNumber pawDisjointTriangle7 = 6 :=
  ⟨pawDisjointTriangle7_inClassC, pawDisjointTriangle7_not_connected,
    pawDisjointTriangle7_upperOrientableTotalDomNumber⟩

end NonVacuityWitnesses

end Papers.arxiv_2411_04560
