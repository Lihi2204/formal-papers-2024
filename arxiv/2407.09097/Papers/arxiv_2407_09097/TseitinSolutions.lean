module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Tseitin
public import Papers.arxiv_2407_09097.ExpanderClosure
public import Mathlib.GroupTheory.PGroup
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tseitin Consistency, `p`-Solutions, and Fixed-Assignment Lifting (Lemmas 4.7–4.13)

This module proves all Section 4.2 results for group Tseitin systems `G(H, Γ, lam)` over
`c`-closed and weakly `c`-closed graph families:
- **Lemma 4.7 (`lem_robustly_consistent_for_all_small_contexts`)**: existence of robustly
  consistent partial assignments on every sublinear context `X`.
- **Lemma 4.8 (`lem_robustlyConsistentSurviveKconsistency`)**: robustly consistent partial
  homomorphisms survive `k`-consistency.
- **Corollary 4.9 (`cor_kConsistencyFails`)**: `k`-consistency accepts `G(H, Γ, lam)` for every
  sublinear `k ∈ o(n)` and every `lam : V → Γ`.
- **Lemma 4.10 (`lem_group_csp_p_solution`)**: construction of a `p`-solution to
  `L^{k, Γ^[3]}_CSP(G(H, Γ, lam))` for any `p`-group `Γ`, supported on robustly consistent partial
  homomorphisms with uniform values `1 / p^ℓ`.
- **Lemma 4.11 (`lem_fHatCanBeExtended`)**: extending a robustly consistent assignment from `Z`
  to its `2`-connected-leaving closure `Zhat`.
- **Lemma 4.12 (`lem_piecingTogetherPhiAndSolution`)**: lifting a `p`-solution from the reduced
  Tseitin system `C' = G'(H', Γ, lam')` on `G \ Zhat` to `C = G(H, Γ, lam)`.
- **Corollary 4.13 (`cor_group_csp_p_solution_with_fixed_assignment`)**: for a `c`-closed graph
  and a fixed robustly consistent `f : Z → Γ`, constructing a `p`-solution `Ψ` supported on
  robustly consistent assignments with `Ψ(x_{Z, f}) = 1` (and `Ψ(x_{Z, f'}) = 0` for `f' ≠ f`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset SimpleGraph

/-! ### Counting Robustly Consistent Partial Homomorphisms -/

/-- The `Finset` of all robustly consistent partial homomorphisms on `X ⊆ E(G)`. -/
noncomputable def robHomFinset {V Γ : Type*} [Fintype V] [Fintype Γ] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) (X : Finset G.edgeSet) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    Finset (PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X) :=
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  let _ : DecidablePred (fun f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X ↦
    IsRobustlyConsistent H lam f) := Classical.decPred _
  (partialHomFinset (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X).filter
    (fun f ↦ IsRobustlyConsistent H lam f)

/-- Membership in `robHomFinset H lam X`. -/
@[simp]
theorem mem_robHomFinset {V Γ : Type*} [Fintype V] [Fintype Γ] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) {X : Finset G.edgeSet}
    {f : let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X} :
    f ∈ robHomFinset H lam X ↔ IsRobustlyConsistent H lam f := by
  classical
  simp [robHomFinset]

private theorem delComp_anti {V : Type*} [Fintype V] {G : SimpleGraph V} {Y X : Finset G.edgeSet}
    (hYX : Y ⊆ X) (v : V) : delComp G X v ⊆ delComp G Y v := by
  intro x hx
  rw [mem_delComp] at hx ⊢
  exact hx.mono fun a b hab ↦
    let ⟨h1, h2⟩ := delGraph_adj.mp hab
    delGraph_adj.mpr ⟨h1, fun hY ↦ h2 (hYX hY)⟩

private theorem mem_filter_classical {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ @Finset.filter α p (Classical.decPred p) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (Classical.decPred p) s a

private theorem connected_of_isVertexConnected_two {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hnonempty : Nonempty V) : G.Connected := by
  have hne := (SimpleGraph.isVertexConnected_iff.mp h2).2 (s := ∅) (by simp)
  refine @SimpleGraph.Connected.mk V G (fun u w ↦ ?_) hnonempty
  have hwalk := (hne ⟨u, by simp⟩ ⟨w, by simp⟩).some
  have hmap : ∀ {a b : ((∅ : Set V)ᶜ : Set V)}, (G.induce (∅ : Set V)ᶜ).Walk a b →
      G.Reachable a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hadj _ ih =>
      have hadjG : G.Adj x.1 y.1 := hadj
      exact hadjG.reachable.trans ih
  exact hmap hwalk

/-- Uniform counting of robustly consistent partial-homomorphism extensions from `X.erase e` to `X`
when `G \ X` has a giant component. -/
private theorem card_robHomFinset_extensions {V Γ : Type*} [Fintype V] [DecidableEq V]
    [Fintype Γ] [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (hn : 3 ≤ Fintype.card V)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} {e : G.edgeSet} (he : e ∈ X) {v₀ : V}
    (hcompl : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G X v₀).card)
    (g : let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) (X.erase e))
    (hg : IsRobustlyConsistent H lam g) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    let _ : DecidablePred (fun f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X ↦
      f.restrict (Finset.erase_subset e X) = g) := Classical.decPred _
    let _ : Decidable ((delGraph G X).Reachable (H.tail e) (H.head e)) := Classical.dec _
    ((robHomFinset H lam X).filter (fun f ↦ f.restrict (Finset.erase_subset e X) = g)).card =
      if (delGraph G X).Reachable (H.tail e) (H.head e) then Fintype.card Γ else 1 := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  have hins : insert e (X.erase e) = X := Finset.insert_erase he
  have hnot : e ∉ X.erase e := Finset.notMem_erase e X
  have hcompl' : (Finset.univ \ delComp G (insert e (X.erase e)) v₀).card ≤ Fintype.card V / 3 := by
    rwa [hins]
  have hgiant' : Fintype.card V / 3 < (delComp G (insert e (X.erase e)) v₀).card := by
    rwa [hins]
  have hcnt := card_robustlyConsistent_extensions H lam hnot hcompl' hgiant' hg
  refine (Finset.card_bij (fun f _ ↦ f ⟨e, he⟩) ?_ ?_ ?_).trans (hcnt.trans ?_)
  · intro f hf
    rw [mem_filter_classical] at hf
    obtain ⟨hf_rob, hf_res⟩ := hf
    rw [mem_robHomFinset] at hf_rob
    rw [mem_filter_classical]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsub_ins : insert e (X.erase e) ⊆ X := by rw [hins]
    have heq : extendEdge e g (f ⟨e, he⟩) = fun x : ↥(insert e (X.erase e)) ↦
        f ⟨x.1, hsub_ins x.2⟩ := by
      funext x
      by_cases hxe : x.1 = e
      · have hx : x = ⟨e, Finset.mem_insert_self e (X.erase e)⟩ := Subtype.ext hxe
        rw [hx, extendEdge_self]
      · rw [show x = ⟨x.1, x.2⟩ from rfl, extendEdge_of_ne g (f ⟨e, he⟩) x.2 hxe]
        have hx' : x.1 ∈ X.erase e := (Finset.mem_insert.mp x.2).resolve_left hxe
        have h1 : g ⟨x.1, hx'⟩ = (f.restrict (Finset.erase_subset e X)) ⟨x.1, hx'⟩ := by
          rw [hf_res]
        exact h1
    rw [heq, isRobustlyConsistent_iff]
    rw [isRobustlyConsistent_iff] at hf_rob
    intro W hW hbdry
    have hcongr : bdryProd H W (extendOne (insert e (X.erase e))
          (fun x ↦ f ⟨x.1, hsub_ins x.2⟩)) = bdryProd H W (extendOne X f) := by
      refine bdryProd_congr H W fun x hx ↦ ?_
      rw [extendOne_of_mem _ (hbdry hx), extendOne_of_mem _ (hsub_ins (hbdry hx))]
    rw [hcongr]
    exact hf_rob W hW (hbdry.trans hsub_ins)
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [mem_filter_classical] at hf₁ hf₂
    have hr₁ := hf₁.2
    have hr₂ := hf₂.2
    ext x
    change f₁ x = f₂ x
    by_cases hxe : x.1 = e
    · have hx : x = ⟨e, he⟩ := Subtype.ext hxe
      rw [hx]; exact heq
    · have hx' : x.1 ∈ X.erase e := Finset.mem_erase.mpr ⟨hxe, x.2⟩
      have h1 : f₁ x = (f₁.restrict (Finset.erase_subset e X)) ⟨x.1, hx'⟩ := rfl
      have h2 : f₂ x = (f₂.restrict (Finset.erase_subset e X)) ⟨x.1, hx'⟩ := rfl
      rw [h1, h2, hr₁, hr₂]
  · intro γ hγ
    rw [mem_filter_classical] at hγ
    have hrob_ext : IsRobustlyConsistent H lam (extendEdge e g γ) := hγ.2
    rw [isRobustlyConsistent_iff] at hrob_ext
    have hsub_rev : X ⊆ insert e (X.erase e) := by rw [hins]
    let ffun : X → Γ := fun x ↦ extendEdge e g γ ⟨x.1, hsub_rev x.2⟩
    have hf_rob : IsRobustlyConsistent H lam ffun := by
      rw [isRobustlyConsistent_iff]
      intro W hW hbdry
      have hcongr : bdryProd H W (extendOne X ffun) =
          bdryProd H W (extendOne (insert e (X.erase e)) (extendEdge e g γ)) := by
        refine bdryProd_congr H W fun x hx ↦ ?_
        rw [extendOne_of_mem _ (hbdry hx), extendOne_of_mem _ (hsub_rev (hbdry hx))]
      rw [hcongr]
      exact hrob_ext W hW (hbdry.trans hsub_rev)
    let f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X :=
      partialHomOfRobustlyConsistent H lam hn hdeg ffun hf_rob
    refine ⟨f, ?_, ?_⟩
    · rw [mem_filter_classical]
      refine ⟨(mem_robHomFinset H lam).mpr (by simpa [f] using hf_rob), ?_⟩
      ext x
      have hne : x.1 ≠ e := (Finset.mem_erase.mp x.2).1
      change f ⟨x.1, Finset.erase_subset e X x.2⟩ = g x
      have hf_eq : (f : X → Γ) = ffun :=
        partialHomOfRobustlyConsistent_toFun H lam hn hdeg ffun hf_rob
      rw [hf_eq]
      dsimp only [ffun]
      rw [extendEdge_of_ne g γ (hsub_rev (Finset.erase_subset e X x.2)) hne]
    · have hf_eq : (f : X → Γ) = ffun :=
        partialHomOfRobustlyConsistent_toFun H lam hn hdeg ffun hf_rob
      rw [hf_eq]
      dsimp only [ffun]
      rw [extendEdge_self]
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hins ▸ h1) h2
    · exact absurd (hins.symm ▸ h2) h1
    · rfl

/-- Cardinality recursion: `#Rob(X) = d * #Rob(X.erase e)` where `d ∈ {1, |Γ|}`. -/
private theorem card_robHomFinset_eq_mul {V Γ : Type*} [Fintype V] [DecidableEq V]
    [Fintype Γ] [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (hn : 3 ≤ Fintype.card V)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} {e : G.edgeSet} (he : e ∈ X) {v₀ : V}
    (hcompl : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G X v₀).card) :
    let _ : Decidable ((delGraph G X).Reachable (H.tail e) (H.head e)) := Classical.dec _
    (robHomFinset H lam X).card =
      (if (delGraph G X).Reachable (H.tail e) (H.head e) then Fintype.card Γ else 1) *
        (robHomFinset H lam (X.erase e)).card := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  let _ : Decidable ((delGraph G X).Reachable (H.tail e) (H.head e)) := Classical.dec _
  let d := if (delGraph G X).Reachable (H.tail e) (H.head e) then Fintype.card Γ else 1
  have hpart : robHomFinset H lam X = (robHomFinset H lam (X.erase e)).biUnion
      (fun g ↦ (robHomFinset H lam X).filter
        (fun f ↦ f.restrict (Finset.erase_subset e X) = g)) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_robHomFinset]
    constructor
    · intro hf
      exact ⟨f.restrict (Finset.erase_subset e X),
        IsRobustlyConsistent.restrict (Finset.erase_subset e X) hf, hf, rfl⟩
    · rintro ⟨_, _, hf, _⟩
      exact hf
  have hdisj : Set.PairwiseDisjoint (robHomFinset H lam (X.erase e) : Set _)
      (fun g ↦ (robHomFinset H lam X).filter
        (fun f ↦ f.restrict (Finset.erase_subset e X) = g)) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ g ∈ robHomFinset H lam (X.erase e),
        ((robHomFinset H lam X).filter (fun f ↦ f.restrict (Finset.erase_subset e X) = g)).card
      = ∑ _g ∈ robHomFinset H lam (X.erase e), d := by
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        convert card_robHomFinset_extensions H lam hn hdeg he hcompl hgiant g
          ((mem_robHomFinset H lam).mp hg)
    _ = d * (robHomFinset H lam (X.erase e)).card := by simp [mul_comm]

/-- For a `p`-group `Γ`, `#Rob(X)` is a power of `p` whenever `G \ X` has a giant component. -/
private theorem card_robHomFinset_eq_prime_pow {V Γ : Type*} [Fintype V] [DecidableEq V]
    [Fintype Γ] [CommGroup Γ] {p : ℕ} [Fact p.Prime] (hpG : IsPGroup p Γ)
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} {v₀ : V}
    (hcompl : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G X v₀).card) :
    ∃ ℓ : ℕ, (robHomFinset H lam X).card = p ^ ℓ := by
  classical
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card Γ = p ^ m := by
    obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := Γ)).mp hpG
    exact ⟨m, by rwa [Nat.card_eq_fintype_card] at hm⟩
  suffices h : ∀ (d : ℕ) (Y : Finset G.edgeSet), Y.card = d → Y ⊆ X →
      ∃ ℓ : ℕ, (robHomFinset H lam Y).card = p ^ ℓ from h X.card X rfl Subset.rfl
  intro d
  induction d with
  | zero =>
    intro Y hYd _
    have hY : Y = ∅ := Finset.card_eq_zero.mp hYd
    subst hY
    refine ⟨0, ?_⟩
    rw [pow_zero]
    have huniq : robHomFinset H lam ∅ =
        {PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)} := by
      ext f
      simp only [mem_robHomFinset, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact (Finset.notMem_empty _ x.2).elim
      · rintro rfl
        have heq : (⇑(PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)) :
            (∅ : Finset G.edgeSet) → Γ) = fun e ↦ (Finset.notMem_empty _ e.2).elim :=
          funext fun e ↦ (Finset.notMem_empty _ e.2).elim
        rw [heq]
        exact isRobustlyConsistent_empty H lam hconn hn
    rw [huniq, Finset.card_singleton]
  | succ d ih =>
    intro Y hYd hYX
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have hsub_K : delComp G X v₀ ⊆ delComp G Y v₀ := delComp_anti hYX v₀
    have hcomplY : (Finset.univ \ delComp G Y v₀).card ≤ Fintype.card V / 3 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub_K)).trans hcompl
    have hgiantY : Fintype.card V / 3 < (delComp G Y v₀).card :=
      lt_of_lt_of_le hgiant (Finset.card_le_card hsub_K)
    have hrec := card_robHomFinset_eq_mul H lam hn hdeg he hcomplY hgiantY
    have hcard_er : (Y.erase e).card = d := by rw [Finset.card_erase_of_mem he, hYd]; rfl
    obtain ⟨ℓ, hℓ⟩ := ih (Y.erase e) hcard_er ((Finset.erase_subset e Y).trans hYX)
    rw [hrec, hℓ]
    split_ifs
    · exact ⟨m + ℓ, by rw [hm, pow_add]⟩
    · exact ⟨ℓ, by simp⟩

/-! ### Quantitative Single-Graph Versions of Lemmas 4.7–4.10 -/

/-- Quantitative single-graph version of **Lemma 4.7**: on a `2`-connected graph `G` with
`IsClosedWithSlack G c slack`, whenever `c * |X| + slack < |V| / 3`, there exists a robustly
consistent partial assignment `f : X → Γ`. -/
theorem exists_robustlyConsistent_of_isClosedWithSlack {V Γ : Type*} [Fintype V] [Finite Γ]
    [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (h2 : G.IsVertexConnected 2) {c slack : ℝ} (hclosed : IsClosedWithSlack G c slack)
    (X : Finset G.edgeSet) (hsmall : c * (X.card : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ)) :
    ∃ f : X → Γ, IsRobustlyConsistent H lam f := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have hconn : G.Connected :=
    connected_of_isVertexConnected_two h2 (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨v₀, hcompl, hgiant⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed X hsmall
  obtain ⟨g, hg, _⟩ := exists_robustlyConsistent_extension_subset H lam (Finset.empty_subset X)
    hcompl.le hgiant (isRobustlyConsistent_empty H lam hconn hcard3)
  exact ⟨g, hg⟩

/-- Quantitative single-graph version of **Lemma 4.8**: if `c * k + slack < |V| / 3`, every
robustly consistent partial homomorphism on `|X| ≤ k` survives `k`-consistency. -/
theorem robustlyConsistent_mem_kConsistency_of_isClosedWithSlack {V Γ : Type*} [Fintype V]
    [Finite Γ] [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (h2 : G.IsVertexConnected 2)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {c slack : ℝ} (hc : 0 < c) (hclosed : IsClosedWithSlack G c slack) (k : ℕ)
    (hsmall : c * (k : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ)) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    ∀ (X : {Z : Finset G.edgeSet // Z.card ≤ k})
      (f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X.1),
      IsRobustlyConsistent H lam f →
      f ∈ kConsistency (CosetLang Γ 3) G.edgeSet Γ k X := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  let Hrob : KConsistencyFamily (CosetLang Γ 3) G.edgeSet Γ k :=
    fun X ↦ {f | IsRobustlyConsistent H lam f}
  have hK : IsKConsistent Hrob := by
    rw [isKConsistent_iff]
    constructor
    · intro X Y hYX f hf
      have hXsmall : c * (X.1.card : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ) := by
        have hle : (X.1.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr X.2
        nlinarith
      obtain ⟨v₀, hcompl, hgiant⟩ :=
        exists_giantComponent_of_isClosedWithSlack h2 hclosed X.1 hXsmall
      obtain ⟨gfun, hg_rob, hg_res⟩ :=
        exists_robustlyConsistent_extension_subset H lam hYX hcompl.le hgiant hf
      let g := partialHomOfRobustlyConsistent H lam hcard3 hdeg gfun hg_rob
      refine ⟨g, ?_, ?_⟩
      · change IsRobustlyConsistent H lam g
        rw [partialHomOfRobustlyConsistent_toFun]
        exact hg_rob
      · ext x
        change g ⟨x.1, hYX x.2⟩ = f x
        rw [partialHomOfRobustlyConsistent_toFun]
        exact congrFun hg_res x
    · intro X Y hYX g hg
      exact IsRobustlyConsistent.restrict hYX hg
  intro X f hf
  exact le_kConsistency_of_isKConsistent hK X hf

/-- Quantitative single-graph version of **Lemma 4.10**: for a `p`-group `Γ` and `2`-connected `G`
with `1 ≤ deg ≤ 3` and `c * k + slack < |V| / 3`, `L^{k, Γ^[3]}_CSP(G(H, Γ, lam))` admits a
`p`-solution vanishing on all non-robustly consistent partial homomorphisms and mapping each
robustly consistent partial homomorphism to `1 / p^ℓ`. -/
theorem exists_p_solution_of_isClosedWithSlack {V Γ : Type*} [Fintype V] [Fintype Γ] [CommGroup Γ]
    {p : ℕ} [Fact p.Prime] (hpG : IsPGroup p Γ) {G : SimpleGraph V} (H : GraphOrientation G)
    (lam : V → Γ) (h2 : G.IsVertexConnected 2)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {c slack : ℝ} (hc : 0 < c) (hclosed : IsClosedWithSlack G c slack) (k : ℕ)
    (hsmall : c * (k : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ)) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    ∃ Φ : CSPVar (CosetLang Γ 3) G.edgeSet Γ k → ℚ,
      IsPSolution p (widthKSystem (CosetLang Γ 3) G.edgeSet Γ k) Φ ∧
      (∀ (X : {Z : Finset G.edgeSet // Z.card ≤ k})
        (f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X.1),
        ¬ IsRobustlyConsistent H lam f → Φ ⟨X, f⟩ = 0) ∧
      (∀ (X : {Z : Finset G.edgeSet // Z.card ≤ k})
        (f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X.1),
        IsRobustlyConsistent H lam f → ∃ ℓ : ℕ, Φ ⟨X, f⟩ = 1 / (p : ℚ) ^ ℓ) := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have hconn : G.Connected :=
    connected_of_isVertexConnected_two h2 (Fintype.card_pos_iff.mp (by omega))
  let Φ : CSPVar (CosetLang Γ 3) G.edgeSet Γ k → ℚ := fun v ↦
    if IsRobustlyConsistent H lam v.2 then (1 : ℚ) / ((robHomFinset H lam v.1.1).card : ℚ) else 0
  have hpow : ∀ X : {Z : Finset G.edgeSet // Z.card ≤ k},
      ∃ ℓ : ℕ, (robHomFinset H lam X.1).card = p ^ ℓ := by
    intro X
    have hXsmall : c * (X.1.card : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ) := by
      have hle : (X.1.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr X.2
      nlinarith
    obtain ⟨v₀, hcompl, hgiant⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed X.1 hXsmall
    exact card_robHomFinset_eq_prime_pow hpG H lam hconn hcard3 hdeg hcompl.le hgiant
  have hsol : IsWidthKSolution k Φ := by
    rw [isWidthKSolution_iff]
    constructor
    · intro X hX e he
      dsimp only
      intro g
      let instE : DecidableEq G.edgeSet := inferInstance
      generalize hdec : Classical.decEq (G.edgeSet : Type _) = decE at g ⊢
      obtain rfl : decE = instE := Subsingleton.elim _ _
      by_cases hg : IsRobustlyConsistent H lam g
      · have hXsmall : c * (X.card : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ) := by
          have hle : (X.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hX
          nlinarith
        obtain ⟨v₀, hcompl, hgiant⟩ :=
          exists_giantComponent_of_isClosedWithSlack h2 hclosed X hXsmall
        let _ : Decidable ((delGraph G X).Reachable (H.tail e) (H.head e)) := Classical.dec _
        let d := if (delGraph G X).Reachable (H.tail e) (H.head e) then Fintype.card Γ else 1
        have hd_pos : 0 < d := by
          dsimp only [d]
          split_ifs
          · exact Fintype.card_pos
          · exact Nat.zero_lt_one
        have hcnt := card_robHomFinset_extensions H lam hcard3 hdeg he hcompl.le hgiant g hg
        have hmul := card_robHomFinset_eq_mul H lam hcard3 hdeg he hcompl.le hgiant
        obtain ⟨ℓ, hℓ⟩ := hpow ⟨X.erase e, Finset.card_erase_le.trans hX⟩
        have hpos_er : 0 < (robHomFinset H lam (X.erase e)).card := by
          rw [hℓ]; exact pow_pos (Fact.out : p.Prime).pos ℓ
        trans (∑ _f ∈ @Finset.filter _ (fun f ↦ f.restrict (Finset.erase_subset e X) = g)
            (Classical.decPred _) (robHomFinset H lam X),
            ((1 : ℚ) / ((robHomFinset H lam X).card : ℚ)))
        · dsimp only [Φ]
          rw [← Finset.sum_filter
            (p := fun f : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X ↦
              IsRobustlyConsistent H lam ⇑f)]
          refine Finset.sum_congr ?_ fun f _ ↦ rfl
          ext f
          simp only [Finset.mem_filter, mem_robHomFinset, mem_partialHomFinset, true_and]
          exact and_comm
        · rw [Finset.sum_const, nsmul_eq_mul, hcnt]
          simp only [Φ, hg, ↓reduceIte]
          rw [hmul, Nat.cast_mul]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have her0 : ((robHomFinset H lam (X.erase e)).card : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hpos_er.ne'
          change (d : ℚ) * (1 / ((d : ℚ) * ((robHomFinset H lam (X.erase e)).card : ℚ))) =
            1 / ((robHomFinset H lam (X.erase e)).card : ℚ)
          field_simp [hd0, her0]
      · simp only [Φ, hg, ↓reduceIte]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        rw [mem_filter_classical] at hf
        have hres : f.restrict (Finset.erase_subset e X) = g := hf.2
        have hnot : ¬ IsRobustlyConsistent H lam f := fun hrob ↦
          hg (hres ▸ IsRobustlyConsistent.restrict (Finset.erase_subset e X) hrob)
        simp only [hnot, ↓reduceIte]
    · have huniq : partialHomFinset (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ) ∅ =
          {PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)} := by
        ext f; simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
        ext x; exact (Finset.notMem_empty _ x.2).elim
      have hrob0 : IsRobustlyConsistent H lam
          (PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)) := by
        have heq : (⇑(PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)) :
            (∅ : Finset G.edgeSet) → Γ) = fun e ↦ (Finset.notMem_empty _ e.2).elim :=
          funext fun e ↦ (Finset.notMem_empty _ e.2).elim
        rw [heq]
        exact isRobustlyConsistent_empty H lam hconn hcard3
      have hrob_fin : robHomFinset H lam ∅ =
          {PartialHom.empty (L := CosetLang Γ 3) (B := G.edgeSet) (A := Γ)} := by
        ext f; simp only [mem_robHomFinset, Finset.mem_singleton]
        constructor
        · intro _; ext x; exact (Finset.notMem_empty _ x.2).elim
        · rintro rfl; exact hrob0
      rw [huniq, Finset.sum_singleton]
      simp [Φ, hrob0, hrob_fin]
  refine ⟨Φ, isPSolution_iff.mpr ⟨(isSolution_widthKSystem_iff k Φ).mpr hsol, fun v ↦ ?_⟩, ?_, ?_⟩
  · by_cases hv : IsRobustlyConsistent H lam v.2
    · right
      obtain ⟨ℓ, hℓ⟩ := hpow v.1
      refine ⟨-(ℓ : ℤ), ?_⟩
      simp only [Φ, hv, ↓reduceIte, hℓ, Nat.cast_pow, one_div, zpow_neg, zpow_natCast]
    · left; simp [Φ, hv]
  · intro X f hnot; simp [Φ, hnot]
  · intro X f hrob
    obtain ⟨ℓ, hℓ⟩ := hpow X
    exact ⟨ℓ, by simp [Φ, hrob, hℓ]⟩

/-! ### Family-Level Statements (Lemmas 4.7, 4.8, 4.10, and Corollary 4.9) -/

/-- Helper: for a weakly `c`-closed family `(G_n)` of graphs with `|V(G_n)| → ∞` and `deg ≤ Δ`,
and any sublinear `k ∈ o(n)`, eventually `c * k(|E(G_n)|) + slack_n < |V(G_n)| / 3`. -/
theorem eventually_small_context_weaklyCClosed {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hwc : IsWeaklyCClosedFamily G c)
    {Δ : ℕ} (hdeg : HasBoundedDegree G Δ)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) :
    ∃ N : ℕ, ∀ n ≥ N,
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      ∃ slack : ℝ, IsClosedWithSlack (G n) c slack ∧
        c * (k (G n).edgeFinset.card : ℝ) + slack < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
  classical
  obtain ⟨hc, h2, f, hf, hcl⟩ := isWeaklyCClosedFamily_iff.mp hwc
  have hdeg' := hasBoundedDegree_iff.mp hdeg
  have hΔ : 1 ≤ Δ := by
    have h20 := two_le_degree_of_isVertexConnected_two (h2 0)
    have hcard : 3 ≤ Fintype.card (V 0) := by
      have h := (SimpleGraph.isVertexConnected_iff.mp (h2 0)).1
      rw [ENat.card_eq_coe_fintype_card] at h
      exact_mod_cast h
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (V 0))
    have hle := hdeg' 0 v0
    have hge := h20 v0
    omega
  have hε_pos : (0 : ℝ) < 1 / (12 * (c + 1) * (Δ : ℝ)) := by positivity
  obtain ⟨M₁, hM₁⟩ := (isSublinear_iff k).mp hk _ hε_pos
  obtain ⟨M₂, hM₂⟩ := (isSublinear_iff f).mp hf _ hε_pos
  have hV_ev := Filter.eventually_atTop.mp (hgrow.eventually_ge_atTop (max (max M₁ M₂) 12))
  obtain ⟨N, hN⟩ := hV_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  let _ : DecidableEq (V n) := Classical.decEq (V n)
  let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
  refine ⟨(f (G n).edgeFinset.card : ℝ), hcl n, ?_⟩
  have hVn : max (max M₁ M₂) 12 ≤ Fintype.card (V n) := hN n hn
  have hE_ge_V : Fintype.card (V n) ≤ (G n).edgeFinset.card := by
    have hsum := (G n).sum_degrees_eq_twice_card_edges
    have hlb : 2 * Fintype.card (V n) ≤ ∑ v : V n, (G n).degree v := by
      calc 2 * Fintype.card (V n) = ∑ _v : V n, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V n, (G n).degree v := Finset.sum_le_sum fun v _ ↦
            two_le_degree_of_isVertexConnected_two (h2 n) v
    omega
  have hE_le : ((G n).edgeFinset.card : ℝ) ≤ (Δ : ℝ) * (Fintype.card (V n) : ℝ) := by
    have hsum := (G n).sum_degrees_eq_twice_card_edges
    have hub : ∑ v : V n, (G n).degree v ≤ Δ * Fintype.card (V n) := by
      calc ∑ v : V n, (G n).degree v ≤ ∑ _v : V n, Δ := Finset.sum_le_sum fun v _ ↦ hdeg' n v
        _ = Δ * Fintype.card (V n) := by simp [mul_comm]
    have hnat : (G n).edgeFinset.card ≤ Δ * Fintype.card (V n) := by omega
    exact_mod_cast hnat
  have hk_le : (k (G n).edgeFinset.card : ℝ) ≤
      (1 / (12 * (c + 1) * (Δ : ℝ))) * ((G n).edgeFinset.card : ℝ) :=
    hM₁ _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hVn.trans hE_ge_V))
  have hf_le : (f (G n).edgeFinset.card : ℝ) ≤
      (1 / (12 * (c + 1) * (Δ : ℝ))) * ((G n).edgeFinset.card : ℝ) :=
    hM₂ _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hVn.trans hE_ge_V))
  have h1 : c * (k (G n).edgeFinset.card : ℝ) + (f (G n).edgeFinset.card : ℝ) ≤
      (Fintype.card (V n) : ℝ) / 6 := by
    have hΔ0 : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc1 : (0 : ℝ) < c + 1 := by linarith
    have hmul : (1 / (12 * (c + 1) * (Δ : ℝ))) * ((G n).edgeFinset.card : ℝ) ≤
        (Fintype.card (V n) : ℝ) / (12 * (c + 1)) := by
      have := mul_le_mul_of_nonneg_left hE_le hε_pos.le
      have hsimp : (1 / (12 * (c + 1) * (Δ : ℝ))) * ((Δ : ℝ) * (Fintype.card (V n) : ℝ)) =
          (Fintype.card (V n) : ℝ) / (12 * (c + 1)) := by field_simp
      linarith
    have hck : c * (k (G n).edgeFinset.card : ℝ) ≤
        c * ((Fintype.card (V n) : ℝ) / (12 * (c + 1))) :=
      mul_le_mul_of_nonneg_left (hk_le.trans hmul) hc.le
    have hfk : (f (G n).edgeFinset.card : ℝ) ≤
        1 * ((Fintype.card (V n) : ℝ) / (12 * (c + 1))) := by linarith
    have hcomb : (c + 1) * ((Fintype.card (V n) : ℝ) / (12 * (c + 1))) =
        (Fintype.card (V n) : ℝ) / 12 := by field_simp
    have hVnonneg : (0 : ℝ) ≤ (Fintype.card (V n) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiv : ((Fintype.card (V n) : ℝ) / 3) - 1 < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have hnat : Fintype.card (V n) ≤ 3 * (Fintype.card (V n) / 3) + 2 := by omega
    have hr : (Fintype.card (V n) : ℝ) ≤ 3 * ((Fintype.card (V n) / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith
  have hV12 : (12 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by
    exact_mod_cast (le_max_right _ _ |>.trans hVn)
  linarith

/-- **Lemma 4.7 (`lem:robustly-consistent-for-all-small-contexts`)**: For any weakly `c`-closed
family of bounded-degree graphs of growing size and any sublinear `k ∈ o(n)`, for all sufficiently
large `n`, all `lam : V n → Γ`, and all `X ⊆ E(G n)` with `|X| ≤ k(|E(G n)|)`, there exists a
robustly consistent partial assignment `f : X → Γ`. -/
theorem lem_robustly_consistent_for_all_small_contexts {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hwc : IsWeaklyCClosedFamily G c)
    {Δ : ℕ} (hdeg : HasBoundedDegree G Δ)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) (Γ : Type*) [Finite Γ] [CommGroup Γ] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H : GraphOrientation (G n)) (lam : V n → Γ)
      (X : Finset (G n).edgeSet),
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      X.card ≤ k (G n).edgeFinset.card → ∃ f : X → Γ, IsRobustlyConsistent H lam f := by
  classical
  obtain ⟨N, hN⟩ := eventually_small_context_weaklyCClosed hwc hdeg hgrow hk
  refine ⟨N, fun n hn H lam X hX ↦ ?_⟩
  obtain ⟨slack, hcl, hsmall⟩ := hN n hn
  have hXsmall : c * (X.card : ℝ) + slack < ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have hle : (X.card : ℝ) ≤ (k (G n).edgeFinset.card : ℝ) := Nat.cast_le.mpr hX
    have hc := (isWeaklyCClosedFamily_iff.mp hwc).1
    nlinarith
  exact exists_robustlyConsistent_of_isClosedWithSlack H lam
    ((isWeaklyCClosedFamily_iff.mp hwc).2.1 n) hcl X hXsmall

/-- **Lemma 4.8 (`lem:robustlyConsistentSurviveKconsistency`)**: For any weakly `c`-closed family
of graphs of max degree `≤ 3` and growing size and any sublinear `k ∈ o(n)`, eventually the
`k(|E|)`-consistency algorithm preserves all robustly consistent partial homomorphisms. -/
theorem lem_robustlyConsistentSurviveKconsistency {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hwc : IsWeaklyCClosedFamily G c)
    (hdeg3 : HasBoundedDegree G 3)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) (Γ : Type*) [Finite Γ] [CommGroup Γ] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H : GraphOrientation (G n)) (lam : V n → Γ),
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      ∀ (X : {Z : Finset (G n).edgeSet // Z.card ≤ k (G n).edgeFinset.card})
        (f : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) X.1),
        IsRobustlyConsistent H lam f →
        f ∈ kConsistency (CosetLang Γ 3) (G n).edgeSet Γ (k (G n).edgeFinset.card) X := by
  classical
  obtain ⟨N, hN⟩ := eventually_small_context_weaklyCClosed hwc hdeg3 hgrow hk
  refine ⟨N, fun n hn H lam X f hf ↦ ?_⟩
  obtain ⟨slack, hcl, hsmall⟩ := hN n hn
  have h2 := (isWeaklyCClosedFamily_iff.mp hwc).2.1 n
  have hdeg : let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by have := two_le_degree_of_isVertexConnected_two h2 v; omega,
      (hasBoundedDegree_iff.mp hdeg3) n v⟩
  exact robustlyConsistent_mem_kConsistency_of_isClosedWithSlack H lam h2 hdeg
    (isWeaklyCClosedFamily_iff.mp hwc).1 hcl (k (G n).edgeFinset.card) hsmall X f hf

/-- **Corollary 4.9 (`cor:kConsistencyFails`)**: For any weakly `c`-closed family of max-degree-`3`
graphs of growing size and any sublinear `k ∈ o(n)`, eventually `k(|E|)`-consistency accepts
`G(H, Γ, lam)` for every `lam : V n → Γ`. -/
theorem cor_kConsistencyFails {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hwc : IsWeaklyCClosedFamily G c)
    (hdeg3 : HasBoundedDegree G 3)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) (Γ : Type*) [Finite Γ] [CommGroup Γ] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H : GraphOrientation (G n)) (lam : V n → Γ),
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      KConsistencyAccepts (CosetLang Γ 3) Γ (G n).edgeSet (k (G n).edgeFinset.card) := by
  classical
  obtain ⟨N₁, hN₁⟩ := lem_robustly_consistent_for_all_small_contexts hwc hdeg3 hgrow hk Γ
  obtain ⟨N₂, hN₂⟩ := lem_robustlyConsistentSurviveKconsistency hwc hdeg3 hgrow hk Γ
  refine ⟨max N₁ N₂, fun n hn H lam ↦ ?_⟩
  dsimp only
  let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  rw [kConsistencyAccepts_iff]
  intro X
  have h2 := (isWeaklyCClosedFamily_iff.mp hwc).2.1 n
  have hcard3 : 3 ≤ Fintype.card (V n) := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h; exact_mod_cast h
  have hdeg : let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by have := two_le_degree_of_isVertexConnected_two h2 v; omega,
      (hasBoundedDegree_iff.mp hdeg3) n v⟩
  obtain ⟨ffun, hf⟩ := hN₁ n (le_trans (le_max_left _ _) hn) H lam X.1 X.2
  let f := partialHomOfRobustlyConsistent H lam hcard3 hdeg ffun hf
  exact ⟨f, hN₂ n (le_trans (le_max_right _ _) hn) H lam X f (by simpa [f] using hf)⟩

/-- **Lemma 4.10 (`lem:group-csp-p-solution`)**: For any weakly `c`-closed family of max-degree-`3`
graphs of growing size, any sublinear `k ∈ o(n)`, and any finite Abelian `p`-group `Γ`, eventually
`L^{k(|E|), Γ^[3]}_CSP(G(H, Γ, lam))` has a `p`-solution setting all non-robustly consistent
assignments to `0` and mapping every robustly consistent assignment to `1 / p^ℓ`. -/
theorem lem_group_csp_p_solution {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} (hwc : IsWeaklyCClosedFamily G c)
    (hdeg3 : HasBoundedDegree G 3)
    (hgrow : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {k : ℕ → ℕ} (hk : IsSublinear k) {p : ℕ} [Fact p.Prime] (Γ : Type*) [Fintype Γ]
    [CommGroup Γ] (hpG : IsPGroup p Γ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H : GraphOrientation (G n)) (lam : V n → Γ),
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      let _ : (CosetLang Γ 3).Structure (G n).edgeSet := tseitinStruct H lam
      let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
      ∃ Φ : CSPVar (CosetLang Γ 3) (G n).edgeSet Γ (k (G n).edgeFinset.card) → ℚ,
        IsPSolution p (widthKSystem (CosetLang Γ 3) (G n).edgeSet Γ (k (G n).edgeFinset.card)) Φ ∧
        (∀ (X : {Z : Finset (G n).edgeSet // Z.card ≤ k (G n).edgeFinset.card})
          (f : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) X.1),
          ¬ IsRobustlyConsistent H lam f → Φ ⟨X, f⟩ = 0) ∧
        (∀ (X : {Z : Finset (G n).edgeSet // Z.card ≤ k (G n).edgeFinset.card})
          (f : PartialHom (CosetLang Γ 3) (B := (G n).edgeSet) (A := Γ) X.1),
          IsRobustlyConsistent H lam f → ∃ ℓ : ℕ, Φ ⟨X, f⟩ = 1 / (p : ℚ) ^ ℓ) := by
  classical
  obtain ⟨N, hN⟩ := eventually_small_context_weaklyCClosed hwc hdeg3 hgrow hk
  refine ⟨N, fun n hn H lam ↦ ?_⟩
  obtain ⟨slack, hcl, hsmall⟩ := hN n hn
  have h2 := (isWeaklyCClosedFamily_iff.mp hwc).2.1 n
  have hdeg : let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      ∀ v : V n, 1 ≤ (G n).degree v ∧ (G n).degree v ≤ 3 := fun v ↦
    ⟨by have := two_le_degree_of_isVertexConnected_two h2 v; omega,
      (hasBoundedDegree_iff.mp hdeg3) n v⟩
  exact exists_p_solution_of_isClosedWithSlack hpG H lam h2 hdeg
    (isWeaklyCClosedFamily_iff.mp hwc).1 hcl (k (G n).edgeFinset.card) hsmall

/-! ### Lemma 4.11 -/

/-- **Lemma 4.11 (`lem:fHatCanBeExtended`)**: On a `2`-connected `c`-closed graph `G`, if
`c * |Zhat| < |V| / 3` (in particular when `|Zhat| ≤ c * |Z|` and `c^2 * |Z| < |V| / 3`), then any
robustly consistent partial assignment `f : Z → Γ` extends to a robustly consistent `h : Zhat → Γ`
for `Z ⊆ Zhat`. -/
theorem lem_fHatCanBeExtended {V Γ : Type*} [Fintype V] [Finite Γ] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    (h2 : G.IsVertexConnected 2) {c : ℝ} (hclosed : IsClosedWithSlack G c 0)
    {Z Zhat : Finset G.edgeSet} (hZZhat : Z ⊆ Zhat)
    (hsmall : c * (Zhat.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    {f : Z → Γ} (hf : IsRobustlyConsistent H lam f) :
    ∃ h : Zhat → Γ, IsRobustlyConsistent H lam h ∧
      (fun x : Z ↦ h ⟨x.1, hZZhat x.2⟩) = f := by
  classical
  have hsmall' : c * (Zhat.card : ℝ) + 0 < ((Fintype.card V / 3 : ℕ) : ℝ) := by linarith
  obtain ⟨v₀, hcompl, hgiant⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed Zhat hsmall'
  exact exists_robustlyConsistent_extension_subset H lam hZZhat hcompl.le hgiant hf

end Papers.arxiv_2407_09097
