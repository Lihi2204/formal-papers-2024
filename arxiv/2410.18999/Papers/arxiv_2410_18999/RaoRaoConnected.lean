module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18999.RaoRaoSwitches

/-!
# Rao–Rao Connected $k$-Factor Characterization and Theorem 4 (`arXiv:2410.18999v1`)

This module proves the two core structural theorems of Ramachandra Rao and S. Bhaskar Rao (1972)
cited and used in Mukhopadhyay, John, and Sarweh (`arXiv:2410.18999v1`):

1. **Theorem 4 (`rao_rao_two_component_domination`, Section 3.1, lines 358–361)**: If `G` realizes
   `d`, `F` is a $k$-factor of `G` ($k \ge 2$) consisting of two bicoherent (bridgeless) connected
   components `C₁` and `C₂`, and `d` has no connected $k$-factor (`¬ HasConnectedKFactor d k`),
   then either $C_1 \to C_2$ or $C_2 \to C_1$ (`ComponentDominates`).
2. **Rao–Rao Equation (2) Sufficiency (`hasConnectedKFactor_of_satisfiesRaoInequalities`,
   Section 2, lines 113–118)**: Every antitone $k$-factorable degree sequence `d : Fin n → ℕ` with
   `0 < n` and `2 ≤ k` that satisfies the Rao–Rao inequalities (`SatisfiesRaoInequalities d`)
   admits a connected $k$-factor (`HasConnectedKFactor d k`).
3. **Boundary sharpness at $k = 1$ (`not_hasConnectedKFactor_one_fin4`)**: for $k = 1$,
   `![2, 2, 2, 2]` is $1$-factorable and satisfies Equation (2) yet admits no connected $1$-factor.
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Minimum-Component $k$-Factors and Pairwise Domination -/

/-- A pair `(G, F)` minimizes `Nat.card F.ConnectedComponent` among all realizations `G'` of `d`
equipped with a $k$-factor `F'`. -/
private def MinCompKFactor {n : ℕ} (d : Fin n → ℕ) (k : ℕ)
    (G F : SimpleGraph (Fin n)) : Prop :=
  IsRealization G d ∧ G.IsKFactor F k ∧
    ∀ G' F' : SimpleGraph (Fin n), IsRealization G' d → G'.IsKFactor F' k →
      Nat.card F.ConnectedComponent ≤ Nat.card F'.ConnectedComponent

private lemma adj_xor_of_minComp {n k : ℕ} {d : Fin n → ℕ} {G F : SimpleGraph (Fin n)}
    (hmin : MinCompKFactor d k G F) {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : F.Adj u₁ v₁) (h2 : F.Adj u₂ v₂)
    (hnb : ¬ F.IsBridge s(u₁, v₁)) (hsep : ¬ F.Reachable u₁ u₂) :
    (G.Adj u₁ u₂ ↔ ¬ G.Adj v₁ v₂) := by
  classical
  rcases hmin with ⟨hG, hFk, hle⟩
  obtain ⟨hFG, hFreg⟩ := isKFactor_iff_isRegularOfDegree.mp hFk
  have hu1u2 : u₁ ≠ u₂ := fun h ↦ hsep (h ▸ Reachable.refl u₁)
  have hu1v2 : u₁ ≠ v₂ := fun h ↦ hsep (h ▸ h2.symm.reachable)
  have hv1u2 : v₁ ≠ u₂ := fun h ↦ hsep (h ▸ h1.reachable)
  have hv1v2 : v₁ ≠ v₂ := fun h ↦ hsep (h1.reachable.trans (h ▸ h2.symm.reachable))
  have hnf1 : ¬ F.Adj u₁ u₂ := fun h ↦ hsep h.reachable
  have hnf2 : ¬ F.Adj v₁ v₂ :=
    fun h ↦ hsep ((h1.reachable.trans h.reachable).trans h2.symm.reachable)
  have hF'reg : (F.edgeSwitch u₁ v₁ u₂ v₂).IsRegularOfDegree k := fun x ↦ by
    rw [F.degree_edgeSwitch hu1u2 hu1v2 hv1u2 hv1v2 h1 h2 hnf1 hnf2 x]
    exact hFreg x
  have hlt := natCard_connectedComponent_edgeSwitch_lt F h1 h2 hnb hsep
  constructor
  · intro h12 hvv
    have hF'le : F.edgeSwitch u₁ v₁ u₂ v₂ ≤ G := by
      intro a b hab
      rw [F.edgeSwitch_adj hu1u2 hv1v2] at hab
      rcases hab with ⟨hFab, _, _⟩ | h | h
      · exact hFG hFab
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h12
        · exact h12.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvv
        · exact hvv.symm
    have hbound := hle G (F.edgeSwitch u₁ v₁ u₂ v₂) hG
      (isKFactor_iff_isRegularOfDegree.mpr ⟨hF'le, hF'reg⟩)
    omega
  · intro hnot
    by_contra h12
    have hG'real : IsRealization (G.edgeSwitch u₁ v₁ u₂ v₂) d := fun x ↦ by
      rw [G.ncard_neighborSet_edgeSwitch hu1u2 hu1v2 hv1u2 hv1v2 (hFG h1) (hFG h2) h12 hnot x]
      exact hG x
    have hF'le : F.edgeSwitch u₁ v₁ u₂ v₂ ≤ G.edgeSwitch u₁ v₁ u₂ v₂ := by
      intro a b hab
      rw [F.edgeSwitch_adj hu1u2 hv1v2] at hab
      rw [G.edgeSwitch_adj hu1u2 hv1v2]
      rcases hab with ⟨hFab, hA, hB⟩ | h | h
      · exact Or.inl ⟨hFG hFab, hA, hB⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hbound := hle (G.edgeSwitch u₁ v₁ u₂ v₂) (F.edgeSwitch u₁ v₁ u₂ v₂) hG'real
      (isKFactor_iff_isRegularOfDegree.mpr ⟨hF'le, hF'reg⟩)
    omega

private lemma two_by_two_dichotomy {n k : ℕ} {d : Fin n → ℕ} {G F : SimpleGraph (Fin n)}
    (hmin : MinCompKFactor d k G F) {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : F.Adj u₁ v₁) (h2 : F.Adj u₂ v₂)
    (hnb : ¬ F.IsBridge s(u₁, v₁)) (hsep : ¬ F.Reachable u₁ u₂) :
    (G.Adj u₁ u₂ ∧ G.Adj u₁ v₂ ∧ ¬ G.Adj v₁ u₂ ∧ ¬ G.Adj v₁ v₂) ∨
    (¬ G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ v₂ ∧ G.Adj v₁ u₂ ∧ G.Adj v₁ v₂) ∨
    (G.Adj u₁ u₂ ∧ G.Adj v₁ u₂ ∧ ¬ G.Adj u₁ v₂ ∧ ¬ G.Adj v₁ v₂) ∨
    (¬ G.Adj u₁ u₂ ∧ ¬ G.Adj v₁ u₂ ∧ G.Adj u₁ v₂ ∧ G.Adj v₁ v₂) := by
  have hA := adj_xor_of_minComp hmin h1 h2 hnb hsep
  have hsep' : ¬ F.Reachable u₁ v₂ := fun h ↦ hsep (h.trans h2.symm.reachable)
  have hB := adj_xor_of_minComp hmin h1 h2.symm hnb hsep'
  by_cases h11 : G.Adj u₁ u₂ <;> by_cases h12 : G.Adj u₁ v₂ <;> tauto

private lemma block_bipartite_of_rowSplit {n k : ℕ} {d : Fin n → ℕ} {G F : SimpleGraph (Fin n)}
    (hmin : MinCompKFactor d k G F) (hk : 2 ≤ k)
    {c₁ c₂ : F.ConnectedComponent} (hcne : c₁ ≠ c₂)
    {B₁ : Finset (Fin n)} (hB₁sub : B₁ ⊆ compFinset F c₁)
    (hB₁bico : IsBicoherentOn F B₁)
    (hB₁conn : ∀ u ∈ B₁, ∀ v ∈ B₁, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ B₁)
    {u₁ v₁ u₂ : Fin n} (hu₁ : u₁ ∈ B₁) (hv₁ : v₁ ∈ B₁) (h1 : F.Adj u₁ v₁)
    (hu₂ : u₂ ∈ compFinset F c₂)
    (hrow : G.Adj u₁ u₂ ∧ ¬ G.Adj v₁ u₂) :
    ∃ A₁ A₂ : Finset (Fin n),
      Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = B₁ ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, ¬ F.Adj x y) ∧ (∀ x ∈ A₂, ∀ y ∈ A₂, ¬ F.Adj x y) ∧
      (∀ x ∈ A₁, ∀ y ∈ compFinset F c₂, ¬ G.Adj x y) ∧
      (∀ x ∈ A₂, ∀ y ∈ compFinset F c₂, G.Adj x y) := by
  classical
  set C₂ := compFinset F c₂
  set A₂ := B₁.filter (fun x ↦ ∀ y ∈ C₂, G.Adj x y)
  set A₁ := B₁.filter (fun x ↦ ∀ y ∈ C₂, ¬ G.Adj x y)
  have hsep_any : ∀ x ∈ B₁, ∀ y ∈ C₂, ¬ F.Reachable x y := fun x hx y hy hr ↦
    hcne ((mem_compFinset.mp (hB₁sub hx)).symm.trans
      ((ConnectedComponent.eq.mpr hr).trans (mem_compFinset.mp hy)))
  have hFreg : F.IsRegularOfDegree k := (isKFactor_iff_isRegularOfDegree.mp hmin.2.1).2
  have hC₂_edge : ∀ y ∈ C₂, ∃ z ∈ C₂, F.Adj y z := fun y hy ↦ by
    have hpos : 0 < #(F.neighborFinset y) := by rw [F.card_neighborFinset_eq_degree, hFreg y]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hyz : F.Adj y z := (F.mem_neighborFinset y z).mp hz
    exact ⟨z, adj_mem_compFinset hy hyz, hyz⟩
  have hu₁v₁_all : ∀ y ∈ C₂, G.Adj u₁ y ∧ ¬ G.Adj v₁ y := by
    intro y hy
    obtain ⟨p, hp⟩ := exists_walk_in_compFinset hu₂ hy
    have hstep : ∀ {a b : Fin n} (q : F.Walk a b), (∀ z ∈ q.support, z ∈ C₂) →
        (G.Adj u₁ a ∧ ¬ G.Adj v₁ a) → (G.Adj u₁ b ∧ ¬ G.Adj v₁ b) := by
      intro a b q hq ha
      induction q with
      | nil => exact ha
      | @cons a w b haw _ ih =>
        have haw_dich := two_by_two_dichotomy hmin h1 haw (hB₁bico u₁ hu₁ v₁ hv₁ h1)
          (hsep_any u₁ hu₁ a (hq a (SimpleGraph.Walk.start_mem_support _)))
        exact ih (fun z hz ↦ hq z (List.mem_cons_of_mem a hz)) (by tauto)
    exact hstep p hp hrow
  have hflip : ∀ x ∈ B₁, ∀ y ∈ B₁, F.Adj x y →
      ((∀ w ∈ C₂, G.Adj x w) → (∀ w ∈ C₂, ¬ G.Adj y w)) ∧
      ((∀ w ∈ C₂, ¬ G.Adj x w) → (∀ w ∈ C₂, G.Adj y w)) := by
    intro x hx y hy hxy
    refine ⟨fun hxall w hw ↦ ?_, fun hxnone w hw ↦ ?_⟩
    · obtain ⟨z, hz, hwz⟩ := hC₂_edge w hw
      have hdich := two_by_two_dichotomy hmin hxy hwz (hB₁bico x hx y hy hxy) (hsep_any x hx w hw)
      have := hxall w hw; have := hxall z hz; tauto
    · obtain ⟨z, hz, hwz⟩ := hC₂_edge w hw
      have hdich := two_by_two_dichotomy hmin hxy hwz (hB₁bico x hx y hy hxy) (hsep_any x hx w hw)
      have := hxnone w hw; have := hxnone z hz; tauto
  have hcover : ∀ x ∈ B₁, x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx
    obtain ⟨p, hp⟩ := hB₁conn u₁ hu₁ x hx
    have hwalk : ∀ {a b : Fin n} (q : F.Walk a b), (∀ z ∈ q.support, z ∈ B₁) →
        (a ∈ A₁ ∨ a ∈ A₂) → (b ∈ A₁ ∨ b ∈ A₂) := by
      intro a b q hq ha
      induction q with
      | nil => exact ha
      | @cons a w b haw _ ih =>
        have haB : a ∈ B₁ := hq a (SimpleGraph.Walk.start_mem_support _)
        have hwB : w ∈ B₁ := hq w (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _))
        have hfl := hflip a haB w hwB haw
        have hw_or : w ∈ A₁ ∨ w ∈ A₂ := by
          rcases ha with ha1 | ha2
          · exact Or.inr (mem_filter.mpr ⟨hwB, hfl.2 (mem_filter.mp ha1).2⟩)
          · exact Or.inl (mem_filter.mpr ⟨hwB, hfl.1 (mem_filter.mp ha2).2⟩)
        exact ih (fun z hz ↦ hq z (List.mem_cons_of_mem a hz)) hw_or
    exact hwalk p hp (Or.inr (mem_filter.mpr ⟨hu₁, fun y hy ↦ (hu₁v₁_all y hy).1⟩))
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_filter.mp hx1).2 u₂ hu₂ ((mem_filter.mp hx2).2 u₂ hu₂)
  have hunion : A₁ ∪ A₂ = B₁ := by
    ext x; simp only [mem_union]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ (mem_filter.mp h1).1) (fun h2 ↦ (mem_filter.mp h2).1),
      hcover x⟩
  refine ⟨A₁, A₂, hdisj, hunion, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_,
    fun x hx ↦ (mem_filter.mp hx).2, fun x hx ↦ (mem_filter.mp hx).2⟩
  · exact (mem_filter.mp hy).2 u₂ hu₂
      ((hflip x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy).2 (mem_filter.mp hx).2 u₂ hu₂)
  · exact (hflip x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy).1
      (mem_filter.mp hx).2 u₂ hu₂ ((mem_filter.mp hy).2 u₂ hu₂)

private lemma componentDominates_of_bipartite_split {n k : ℕ} {d : Fin n → ℕ}
    {G F : SimpleGraph (Fin n)} (hmin : MinCompKFactor d k G F) (hk : 2 ≤ k)
    {c₁ c₂ : F.ConnectedComponent} (hcne : c₁ ≠ c₂)
    (hC₁bico : IsBicoherentOn F (compFinset F c₁))
    {u₂ v₂ : Fin n} (hu₂ : u₂ ∈ compFinset F c₂) (hv₂ : v₂ ∈ compFinset F c₂) (h2 : F.Adj u₂ v₂)
    {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = compFinset F c₁)
    (hA₁_F : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ F.Adj x y) (hA₂_F : ∀ x ∈ A₂, ∀ y ∈ A₂, ¬ F.Adj x y)
    (hA₁_C₂ : ∀ x ∈ A₁, ∀ y ∈ compFinset F c₂, ¬ G.Adj x y)
    (hA₂_C₂ : ∀ x ∈ A₂, ∀ y ∈ compFinset F c₂, G.Adj x y) :
    ComponentDominates G (compFinset F c₁) (compFinset F c₂) := by
  classical
  rcases hmin with ⟨hG, hFk, hle⟩
  obtain ⟨hFG, hFreg⟩ := isKFactor_iff_isRegularOfDegree.mp hFk
  have hsep : ∀ x ∈ compFinset F c₁, ∀ y ∈ compFinset F c₂, ¬ F.Reachable x y :=
    fun x hx y hy hr ↦ hcne ((mem_compFinset.mp hx).symm.trans
      ((ConnectedComponent.eq.mpr hr).trans (mem_compFinset.mp hy)))
  have hA₁_nb : ∀ x ∈ A₁, F.neighborFinset x ⊆ A₂ := fun x hx w hw ↦ by
    have hxw : F.Adj x w := (F.mem_neighborFinset x w).mp hw
    have hwC : w ∈ compFinset F c₁ := adj_mem_compFinset (hunion ▸ mem_union_left _ hx) hxw
    exact (mem_union.mp (hunion.symm ▸ hwC)).resolve_left fun hw1 ↦ hA₁_F x hx w hw1 hxw
  have hA₂_nb : ∀ x ∈ A₂, F.neighborFinset x ⊆ A₁ := fun x hx w hw ↦ by
    have hxw : F.Adj x w := (F.mem_neighborFinset x w).mp hw
    have hwC : w ∈ compFinset F c₁ := adj_mem_compFinset (hunion ▸ mem_union_right _ hx) hxw
    exact (mem_union.mp (hunion.symm ▸ hwC)).resolve_right fun hw2 ↦ hA₂_F x hx w hw2 hxw
  have hcard_eq : #A₁ = #A₂ := by
    have hsum1 : ∑ x ∈ A₁, #(F.neighborFinset x ∩ A₂) = #A₁ * k := by
      calc ∑ x ∈ A₁, #(F.neighborFinset x ∩ A₂) = ∑ _x ∈ A₁, k := sum_congr rfl fun x hx ↦ by
            rw [inter_eq_left.mpr (hA₁_nb x hx), F.card_neighborFinset_eq_degree, hFreg x]
        _ = #A₁ * k := by rw [sum_const, smul_eq_mul]
    have hsum2 : ∑ y ∈ A₂, #(F.neighborFinset y ∩ A₁) = #A₂ * k := by
      calc ∑ y ∈ A₂, #(F.neighborFinset y ∩ A₁) = ∑ _y ∈ A₂, k := sum_congr rfl fun y hy ↦ by
            rw [inter_eq_left.mpr (hA₂_nb y hy), F.card_neighborFinset_eq_degree, hFreg y]
        _ = #A₂ * k := by rw [sum_const, smul_eq_mul]
    have hswap : ∑ x ∈ A₁, #(F.neighborFinset x ∩ A₂) = ∑ y ∈ A₂, #(F.neighborFinset y ∩ A₁) := by
      have hci : ∀ (A S : Finset (Fin n)), #(A ∩ S) = ∑ w ∈ S, if w ∈ A then 1 else 0 := by
        intro A S; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      simp_rw [hci (F.neighborFinset _)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [mem_neighborFinset, F.adj_comm]
    exact Nat.eq_of_mul_eq_mul_right (by omega) (hsum1.symm.trans (hswap.trans hsum2))
  have hneA₁ : A₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA₂emp : A₂ = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_eq, hemp, card_empty])
    rcases compFinset_nonempty F c₁ with ⟨w, hw⟩
    rw [← hunion, hemp, hA₂emp] at hw
    simp at hw
  have hneA₂ : A₂.Nonempty := Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr hneA₁)
  have hA₁_indep : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ G.Adj x y := by
    intro x hx y hy hGxy
    have hpos : 0 < #(F.neighborFinset x) := by rw [F.card_neighborFinset_eq_degree, hFreg x]; omega
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hpos
    have hxa : F.Adj x a := (F.mem_neighborFinset x a).mp ha_mem
    have haA₂ : a ∈ A₂ := hA₁_nb x hx ha_mem
    have hxC₁ : x ∈ compFinset F c₁ := hunion ▸ mem_union_left _ hx
    have hyC₁ : y ∈ compFinset F c₁ := hunion ▸ mem_union_left _ hy
    have haC₁ : a ∈ compFinset F c₁ := hunion ▸ mem_union_right _ haA₂
    have hxu2 : x ≠ u₂ := fun h ↦ hsep x hxC₁ u₂ hu₂ (h ▸ Reachable.refl _)
    have hxv2 : x ≠ v₂ := fun h ↦ hsep x hxC₁ v₂ hv₂ (h ▸ Reachable.refl _)
    have hyu2 : y ≠ u₂ := fun h ↦ hsep y hyC₁ u₂ hu₂ (h ▸ Reachable.refl _)
    have hyv2 : y ≠ v₂ := fun h ↦ hsep y hyC₁ v₂ hv₂ (h ▸ Reachable.refl _)
    have hau2 : a ≠ u₂ := fun h ↦ hsep a haC₁ u₂ hu₂ (h ▸ Reachable.refl _)
    have hav2 : a ≠ v₂ := fun h ↦ hsep a haC₁ v₂ hv₂ (h ▸ Reachable.refl _)
    have hG'real : IsRealization (G.edgeSwitch x y u₂ v₂) d := fun w ↦ by
      rw [G.ncard_neighborSet_edgeSwitch hxu2 hxv2 hyu2 hyv2 hGxy (hFG h2)
        (hA₁_C₂ x hx u₂ hu₂) (hA₁_C₂ y hy v₂ hv₂) w]
      exact hG w
    have hF'reg : (F.edgeSwitch x a u₂ v₂).IsRegularOfDegree k := fun w ↦ by
      rw [F.degree_edgeSwitch hxu2 hxv2 hau2 hav2 hxa h2
        (fun h ↦ hsep x hxC₁ u₂ hu₂ h.reachable) (fun h ↦ hsep a haC₁ v₂ hv₂ h.reachable) w]
      exact hFreg w
    have hF'le : F.edgeSwitch x a u₂ v₂ ≤ G.edgeSwitch x y u₂ v₂ := by
      intro p q hpq
      rw [F.edgeSwitch_adj hxu2 hav2] at hpq
      rw [G.edgeSwitch_adj hxu2 hyv2]
      rcases hpq with ⟨hFpq, _, hne2⟩ | h | h
      · refine Or.inl ⟨hFG hFpq, fun hxy_eq ↦ ?_, hne2⟩
        rcases Sym2.eq_iff.mp hxy_eq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact hA₁_F x hx y hy (hp ▸ hq ▸ hFpq)
        · exact hA₁_F y hy x hx (hp ▸ hq ▸ hFpq)
      · exact Or.inr (Or.inl h)
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact hp ▸ hq ▸ hA₂_C₂ a haA₂ v₂ hv₂
          · exact hp ▸ hq ▸ (hA₂_C₂ a haA₂ v₂ hv₂).symm
        · rw [h]; intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha', _⟩ | ⟨_, hv'⟩
          · exact Finset.disjoint_left.mp hdisj hx (ha' ▸ haA₂)
          · exact hxv2 hv'.symm
        · rw [h]; intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha', _⟩ | ⟨ha', _⟩
          · exact hau2 ha'
          · exact hav2 ha'
    have hlt := natCard_connectedComponent_edgeSwitch_lt F hxa h2
      (hC₁bico x hxC₁ a haC₁ hxa) (hsep x hxC₁ u₂ hu₂)
    have hbound := hle (G.edgeSwitch x y u₂ v₂) (F.edgeSwitch x a u₂ v₂) hG'real
      (isKFactor_iff_isRegularOfDegree.mpr ⟨hF'le, hF'reg⟩)
    omega
  have hA₂_clique : ∀ a ∈ A₂, ∀ b ∈ A₂, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hnGab
    have hpos : 0 < #(F.neighborFinset a) := by rw [F.card_neighborFinset_eq_degree, hFreg a]; omega
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hpos
    have hax : F.Adj a x := (F.mem_neighborFinset a x).mp hx_mem
    have hxA₁ : x ∈ A₁ := hA₂_nb a ha hx_mem
    have haC₁ : a ∈ compFinset F c₁ := hunion ▸ mem_union_right _ ha
    have hbC₁ : b ∈ compFinset F c₁ := hunion ▸ mem_union_right _ hb
    have hxC₁ : x ∈ compFinset F c₁ := hunion ▸ mem_union_left _ hxA₁
    have hau2 : a ≠ u₂ := fun h ↦ hsep a haC₁ u₂ hu₂ (h ▸ Reachable.refl _)
    have hav2 : a ≠ v₂ := fun h ↦ hsep a haC₁ v₂ hv₂ (h ▸ Reachable.refl _)
    have hxu2 : x ≠ u₂ := fun h ↦ hsep x hxC₁ u₂ hu₂ (h ▸ Reachable.refl _)
    have hxv2 : x ≠ v₂ := fun h ↦ hsep x hxC₁ v₂ hv₂ (h ▸ Reachable.refl _)
    have hxb : x ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hxA₁ (h ▸ hb)
    have hG'real : IsRealization (G.edgeSwitch a x b v₂) d := fun w ↦ by
      rw [G.ncard_neighborSet_edgeSwitch hab hav2 hxb hxv2 (hFG hax) (hA₂_C₂ b hb v₂ hv₂)
        hnGab (hA₁_C₂ x hxA₁ v₂ hv₂) w]
      exact hG w
    have hF'reg : (F.edgeSwitch a x u₂ v₂).IsRegularOfDegree k := fun w ↦ by
      rw [F.degree_edgeSwitch hau2 hav2 hxu2 hxv2 hax h2
        (fun h ↦ hsep a haC₁ u₂ hu₂ h.reachable) (fun h ↦ hsep x hxC₁ v₂ hv₂ h.reachable) w]
      exact hFreg w
    have hF'le : F.edgeSwitch a x u₂ v₂ ≤ G.edgeSwitch a x b v₂ := by
      intro p q hpq
      rw [F.edgeSwitch_adj hau2 hxv2] at hpq
      rw [G.edgeSwitch_adj hab hxv2]
      rcases hpq with ⟨hFpq, hne1, _⟩ | h | h
      · refine Or.inl ⟨hFG hFpq, hne1, fun hbv2 ↦ ?_⟩
        rcases Sym2.eq_iff.mp hbv2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact hsep b hbC₁ v₂ hv₂ (hp ▸ hq ▸ hFpq.reachable)
        · exact hsep b hbC₁ v₂ hv₂ (hp ▸ hq ▸ hFpq.symm.reachable)
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact hp ▸ hq ▸ hA₂_C₂ a ha u₂ hu₂
          · exact hp ▸ hq ▸ (hA₂_C₂ a ha u₂ hu₂).symm
        · rw [h]; intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, hu'⟩ | ⟨_, hu'⟩
          · exact hxu2 hu'.symm
          · exact hau2 hu'.symm
        · rw [h]; intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha', _⟩ | ⟨_, hu'⟩
          · exact hab ha'
          · exact hsep b hbC₁ u₂ hu₂ (hu' ▸ Reachable.refl _)
      · exact Or.inr (Or.inr h)
    have hlt := natCard_connectedComponent_edgeSwitch_lt F hax h2
      (hC₁bico a haC₁ x hxC₁ hax) (hsep a haC₁ u₂ hu₂)
    have hbound := hle (G.edgeSwitch a x b v₂) (F.edgeSwitch a x u₂ v₂) hG'real
      (isKFactor_iff_isRegularOfDegree.mpr ⟨hF'le, hF'reg⟩)
    omega
  exact ⟨A₁, A₂, hneA₁, hneA₂, hdisj, hunion.symm, hcard_eq,
    hA₁_indep, hA₁_C₂, hA₂_clique, hA₂_C₂⟩

private lemma exists_nonbridge_edge_in_comp {n k : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (hk : 2 ≤ k) (hreg : F.IsRegularOfDegree k) (c : F.ConnectedComponent) :
    ∃ u ∈ compFinset F c, ∃ v ∈ compFinset F c, F.Adj u v ∧ ¬ F.IsBridge s(u, v) := by
  by_cases hbr : ∃ x ∈ compFinset F c, ∃ y ∈ compFinset F c, F.Adj x y ∧ F.IsBridge s(x, y)
  · obtain ⟨B, hBsub, _, hBbico, _, ⟨u, hu, v, hv, huv⟩, _⟩ :=
      exists_nonbipartite_bridgeless_block_of_bridge hk hreg c hbr
    exact ⟨u, hBsub hu, v, hBsub hv, huv, hBbico u hu v hv huv⟩
  · push Not at hbr
    obtain ⟨u, hu⟩ := compFinset_nonempty F c
    have hpos : 0 < #(F.neighborFinset u) := by rw [F.card_neighborFinset_eq_degree, hreg u]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have huv : F.Adj u v := (F.mem_neighborFinset u v).mp hv
    have hvC : v ∈ compFinset F c := adj_mem_compFinset hu huv
    exact ⟨u, hu, v, hvC, huv, hbr u hu v hvC huv⟩

private lemma pairwise_domination_of_minComp {n k : ℕ} {d : Fin n → ℕ}
    {G F : SimpleGraph (Fin n)} (hmin : MinCompKFactor d k G F) (hk : 2 ≤ k)
    {c₁ c₂ : F.ConnectedComponent} (hcne : c₁ ≠ c₂) :
    (ComponentDominates G (compFinset F c₁) (compFinset F c₂) ∧
        IsBicoherentOn F (compFinset F c₁)) ∨
      (ComponentDominates G (compFinset F c₂) (compFinset F c₁) ∧
        IsBicoherentOn F (compFinset F c₂)) := by
  classical
  have hFreg : F.IsRegularOfDegree k := (isKFactor_iff_isRegularOfDegree.mp hmin.2.1).2
  have hblock : ∀ c : F.ConnectedComponent,
      ∃ B : Finset (Fin n), B ⊆ compFinset F c ∧ IsBicoherentOn F B ∧
        (∀ u ∈ B, ∀ v ∈ B, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ B) ∧
        (∃ u ∈ B, ∃ v ∈ B, F.Adj u v) ∧
        ((B = compFinset F c) ∨
          ¬ ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = B ∧
            (∀ u ∈ P, ∀ v ∈ P, ¬ F.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ F.Adj u v)) := by
    intro c
    by_cases hbr : ∃ x ∈ compFinset F c, ∃ y ∈ compFinset F c, F.Adj x y ∧ F.IsBridge s(x, y)
    · obtain ⟨B, hBsub, _, hBbico, hBconn, hedge, hnotbip⟩ :=
        exists_nonbipartite_bridgeless_block_of_bridge hk hFreg c hbr
      exact ⟨B, hBsub, hBbico, hBconn, hedge, Or.inr hnotbip⟩
    · push Not at hbr
      obtain ⟨u, hu, v, hv, huv, _⟩ := exists_nonbridge_edge_in_comp hk hFreg c
      exact ⟨compFinset F c, Subset.rfl, hbr, fun _ ha _ hb ↦ exists_walk_in_compFinset ha hb,
        ⟨u, hu, v, hv, huv⟩, Or.inl rfl⟩
  obtain ⟨B₁, hB₁sub, hB₁bico, hB₁conn, ⟨u₁, hu₁, v₁, hv₁, h1⟩, hB₁case⟩ := hblock c₁
  obtain ⟨B₂, hB₂sub, hB₂bico, hB₂conn, ⟨u₂, hu₂, v₂, hv₂, h2⟩, hB₂case⟩ := hblock c₂
  have hnb1 : ¬ F.IsBridge s(u₁, v₁) := hB₁bico u₁ hu₁ v₁ hv₁ h1
  have hsep12 : ¬ F.Reachable u₁ u₂ := fun hr ↦
    hcne ((mem_compFinset.mp (hB₁sub hu₁)).symm.trans
      ((ConnectedComponent.eq.mpr hr).trans (mem_compFinset.mp (hB₂sub hu₂))))
  have hclose : ∀ {cA cB : F.ConnectedComponent} (hAB : cA ≠ cB)
      {BA : Finset (Fin n)} (hBAsub : BA ⊆ compFinset F cA) (hBAbico : IsBicoherentOn F BA)
      (hBAconn : ∀ u ∈ BA, ∀ v ∈ BA, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ BA)
      (hBAcase : BA = compFinset F cA ∨ ¬ ∃ P Q : Finset (Fin n), Disjoint P Q ∧ P ∪ Q = BA ∧
        (∀ u ∈ P, ∀ v ∈ P, ¬ F.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ F.Adj u v))
      {a₁ b₁ a₂ b₂ : Fin n} (ha₁ : a₁ ∈ BA) (hb₁ : b₁ ∈ BA) (hA : F.Adj a₁ b₁)
      (ha₂ : a₂ ∈ compFinset F cB) (hb₂ : b₂ ∈ compFinset F cB) (hB : F.Adj a₂ b₂)
      (hrow : G.Adj a₁ a₂ ∧ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂ ∧ ¬ G.Adj b₁ b₂),
      ComponentDominates G (compFinset F cA) (compFinset F cB) ∧
        IsBicoherentOn F (compFinset F cA) := by
    intro cA cB hAB BA hBAsub hBAbico hBAconn hBAcase a₁ b₁ a₂ b₂ ha₁ hb₁ hA ha₂ hb₂ hB hrow
    obtain ⟨A₁, A₂, hdisj, hunion, h1F, h2F, h1C, h2C⟩ :=
      block_bipartite_of_rowSplit hmin hk hAB hBAsub hBAbico hBAconn
        ha₁ hb₁ hA ha₂ ⟨hrow.1, hrow.2.2.1⟩
    rcases hBAcase with rfl | hnotbip
    · exact ⟨componentDominates_of_bipartite_split hmin hk hAB hBAbico ha₂ hb₂ hB
        hdisj hunion h1F h2F h1C h2C, hBAbico⟩
    · exact (hnotbip ⟨A₁, A₂, hdisj, hunion, h1F, h2F⟩).elim
  rcases two_by_two_dichotomy hmin h1 h2 hnb1 hsep12 with h | h | h | h
  · exact Or.inl (hclose hcne hB₁sub hB₁bico hB₁conn hB₁case hu₁ hv₁ h1
      (hB₂sub hu₂) (hB₂sub hv₂) h2 h)
  · exact Or.inl (hclose hcne hB₁sub hB₁bico hB₁conn hB₁case hv₁ hu₁ h1.symm
      (hB₂sub hu₂) (hB₂sub hv₂) h2 ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
  · exact Or.inr (hclose hcne.symm hB₂sub hB₂bico hB₂conn hB₂case hu₂ hv₂ h2
      (hB₁sub hu₁) (hB₁sub hv₁) h1
      ⟨h.1.symm, h.2.1.symm, fun h' ↦ h.2.2.1 h'.symm, fun h' ↦ h.2.2.2 h'.symm⟩)
  · exact Or.inr (hclose hcne.symm hB₂sub hB₂bico hB₂conn hB₂case hv₂ hu₂ h2.symm
      (hB₁sub hu₁) (hB₁sub hv₁) h1
      ⟨h.2.2.1.symm, h.2.2.2.symm, fun h' ↦ h.1 h'.symm, fun h' ↦ h.2.1 h'.symm⟩)

/-! ### 2. Theorem 4: Rao–Rao Two-Component Domination Theorem (Section 3.1, lines 358–361) -/

/-- **Theorem 4 (`arXiv:2410.18999v1`, Section 3.1, lines 358–361 — Rao & Rao 1972)**:
Let `G` be a graph realizing `d` with a $k$-factor `F` ($k \ge 2$) consisting of two bicoherent
connected components `C₁` and `C₂`. If the degree sequence `d` is not connected $k$-factorable
(`¬ HasConnectedKFactor d k`), then either $C_1 \to C_2$ or $C_2 \to C_1$. -/
theorem rao_rao_two_component_domination {n k : ℕ} {G F : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    {C₁ C₂ : Finset (Fin n)} (hk : 2 ≤ k) (hG : IsRealization G d)
    (hF : IsTwoComponentKFactor G F k C₁ C₂)
    (hb1 : IsBicoherentOn F C₁) (hb2 : IsBicoherentOn F C₂)
    (hnot : ¬ HasConnectedKFactor d k) :
    ComponentDominates G C₁ C₂ ∨ ComponentDominates G C₂ C₁ := by
  classical
  rcases hF with ⟨hFk, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hdisj, hunion, hnoedge, hconn1, hconn2⟩
  have hclosed1 : ∀ x ∈ C₁, ∀ y, F.Adj x y → y ∈ C₁ := fun x hx y hxy ↦
    (mem_union.mp (hunion.symm ▸ mem_univ y)).resolve_right fun hy2 ↦ hnoedge x hx y hy2 hxy
  have hwalk_stay : ∀ {a b : Fin n} (p : F.Walk a b), a ∈ C₁ → b ∈ C₁ := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hclosed1 x ha y hxy)
  have hsep : ¬ F.Reachable u₁ u₂ := fun ⟨p⟩ ↦
    Finset.disjoint_left.mp hdisj (hwalk_stay p hu₁) hu₂
  let c₁ := F.connectedComponentMk u₁
  let c₂ := F.connectedComponentMk u₂
  have hcne : c₁ ≠ c₂ := fun h ↦ hsep (ConnectedComponent.exact h)
  have hC₁eq : compFinset F c₁ = C₁ := by
    ext x; rw [mem_compFinset]
    exact ⟨fun hx ↦ let ⟨p⟩ := ConnectedComponent.exact hx.symm; hwalk_stay p hu₁,
      fun hx ↦ let ⟨p, _⟩ := hconn1 x hx u₁ hu₁; ConnectedComponent.eq.mpr ⟨p⟩⟩
  have hC₂eq : compFinset F c₂ = C₂ := by
    ext x; rw [mem_compFinset]
    refine ⟨fun hx ↦ ?_, fun hx ↦ let ⟨p, _⟩ := hconn2 x hx u₂ hu₂; ConnectedComponent.eq.mpr ⟨p⟩⟩
    by_contra hx2
    have hx1 : x ∈ C₁ := (mem_union.mp (hunion.symm ▸ mem_univ x)).resolve_right hx2
    obtain ⟨p⟩ := ConnectedComponent.exact hx
    exact Finset.disjoint_left.mp hdisj (hwalk_stay p hx1) hu₂
  have hcardF : Nat.card F.ConnectedComponent = 2 := by
    let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hset : (univ : Finset F.ConnectedComponent) = {c₁, c₂} := by
      ext c; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      obtain ⟨w, hw⟩ := c.exists_rep; rw [← hw]
      rcases mem_union.mp (hunion.symm ▸ mem_univ w) with hw1 | hw2
      · exact Or.inl (mem_compFinset.mp (hC₁eq.symm ▸ hw1))
      · exact Or.inr (mem_compFinset.mp (hC₂eq.symm ▸ hw2))
    rw [← card_univ, hset, card_pair hcne]
  have hmin : MinCompKFactor d k G F := by
    refine ⟨hG, hFk, fun G' F' hG' hF' ↦ ?_⟩
    let _ : Fintype F'.ConnectedComponent := Fintype.ofFinite _
    have hnotconn : ¬ F'.Connected := fun hc ↦ hnot ⟨G', F', hG', hF', hc⟩
    have hne : Nonempty (Fin n) := ⟨u₁⟩
    by_contra hlt
    rw [hcardF, Nat.card_eq_fintype_card] at hlt
    have hsub : Subsingleton F'.ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hnotconn { preconnected := fun a b ↦ ConnectedComponent.exact (Subsingleton.elim _ _) }
  have hFreg : F.IsRegularOfDegree k := (isKFactor_iff_isRegularOfDegree.mp hFk).2
  have hpos1 : 0 < #(F.neighborFinset u₁) := by
    rw [F.card_neighborFinset_eq_degree, hFreg u₁]; omega
  obtain ⟨v₁, hv₁_m⟩ := Finset.card_pos.mp hpos1
  have h1 : F.Adj u₁ v₁ := (F.mem_neighborFinset u₁ v₁).mp hv₁_m
  have hv₁ : v₁ ∈ C₁ := hclosed1 u₁ hu₁ v₁ h1
  have hpos2 : 0 < #(F.neighborFinset u₂) := by
    rw [F.card_neighborFinset_eq_degree, hFreg u₂]; omega
  obtain ⟨v₂, hv₂_m⟩ := Finset.card_pos.mp hpos2
  have h2 : F.Adj u₂ v₂ := (F.mem_neighborFinset u₂ v₂).mp hv₂_m
  have hv₂ : v₂ ∈ C₂ := (mem_union.mp (hunion.symm ▸ mem_univ v₂)).resolve_left fun hv₂1 ↦
    hnoedge v₂ hv₂1 u₂ hu₂ h2.symm
  have hnb1 : ¬ F.IsBridge s(u₁, v₁) := hb1 u₁ hu₁ v₁ hv₁ h1
  have hb1' : IsBicoherentOn F (compFinset F c₁) := hC₁eq.symm ▸ hb1
  have hb2' : IsBicoherentOn F (compFinset F c₂) := hC₂eq.symm ▸ hb2
  rw [← hC₁eq, ← hC₂eq]
  rcases two_by_two_dichotomy hmin h1 h2 hnb1 hsep with h | h | h | h
  · obtain ⟨A₁, A₂, h1', h2', h3', h4', h5', h6'⟩ :=
      block_bipartite_of_rowSplit hmin hk hcne Subset.rfl hb1'
        (fun _ ha _ hb ↦ exists_walk_in_compFinset ha hb)
        (hC₁eq.symm ▸ hu₁) (hC₁eq.symm ▸ hv₁) h1 (hC₂eq.symm ▸ hu₂) ⟨h.1, h.2.2.1⟩
    exact Or.inl (componentDominates_of_bipartite_split hmin hk hcne hb1'
      (hC₂eq.symm ▸ hu₂) (hC₂eq.symm ▸ hv₂) h2 h1' h2' h3' h4' h5' h6')
  · obtain ⟨A₁, A₂, h1', h2', h3', h4', h5', h6'⟩ :=
      block_bipartite_of_rowSplit hmin hk hcne Subset.rfl hb1'
        (fun _ ha _ hb ↦ exists_walk_in_compFinset ha hb)
        (hC₁eq.symm ▸ hv₁) (hC₁eq.symm ▸ hu₁) h1.symm (hC₂eq.symm ▸ hu₂) ⟨h.2.2.1, h.1⟩
    exact Or.inl (componentDominates_of_bipartite_split hmin hk hcne hb1'
      (hC₂eq.symm ▸ hu₂) (hC₂eq.symm ▸ hv₂) h2 h1' h2' h3' h4' h5' h6')
  · obtain ⟨A₁, A₂, h1', h2', h3', h4', h5', h6'⟩ :=
      block_bipartite_of_rowSplit hmin hk hcne.symm Subset.rfl hb2'
        (fun _ ha _ hb ↦ exists_walk_in_compFinset ha hb)
        (hC₂eq.symm ▸ hu₂) (hC₂eq.symm ▸ hv₂) h2 (hC₁eq.symm ▸ hu₁)
        ⟨h.1.symm, fun h' ↦ h.2.2.1 h'.symm⟩
    exact Or.inr (componentDominates_of_bipartite_split hmin hk hcne.symm hb2'
      (hC₁eq.symm ▸ hu₁) (hC₁eq.symm ▸ hv₁) h1 h1' h2' h3' h4' h5' h6')
  · obtain ⟨A₁, A₂, h1', h2', h3', h4', h5', h6'⟩ :=
      block_bipartite_of_rowSplit hmin hk hcne.symm Subset.rfl hb2'
        (fun _ ha _ hb ↦ exists_walk_in_compFinset ha hb)
        (hC₂eq.symm ▸ hv₂) (hC₂eq.symm ▸ hu₂) h2.symm (hC₁eq.symm ▸ hu₁)
        ⟨h.2.2.1.symm, fun h' ↦ h.1 h'.symm⟩
    exact Or.inr (componentDominates_of_bipartite_split hmin hk hcne.symm hb2'
      (hC₁eq.symm ▸ hu₁) (hC₁eq.symm ▸ hv₁) h1 h1' h2' h3' h4' h5' h6')

/-! ### 3. Tournament Source and Sufficiency of Equation (2) (Rao & Rao 1972) -/

private lemma componentDominates_asymm {n : ℕ} {G : SimpleGraph (Fin n)} {C₁ C₂ : Finset (Fin n)}
    (h12 : ComponentDominates G C₁ C₂) (h21 : ComponentDominates G C₂ C₁) : False := by
  rcases h12 with ⟨_, A₂, _, ⟨a, ha⟩, _, hC₁, _, _, _, _, hA₂C₂⟩
  rcases h21 with ⟨B₁, _, ⟨b, hb⟩, _, _, hC₂, _, _, hB₁C₁, _, _⟩
  exact hB₁C₁ b hb a (hC₁ ▸ mem_union_right _ ha) (hA₂C₂ a ha b (hC₂ ▸ mem_union_left _ hb)).symm

private lemma no_domination_three_cycle {n k : ℕ} {d : Fin n → ℕ} {G F : SimpleGraph (Fin n)}
    (hmin : MinCompKFactor d k G F) (hk : 2 ≤ k)
    {c₁ c₂ c₃ : F.ConnectedComponent} (h12ne : c₁ ≠ c₂) (h23ne : c₂ ≠ c₃) (h31ne : c₃ ≠ c₁)
    (hd12 : ComponentDominates G (compFinset F c₁) (compFinset F c₂))
    (hb1 : IsBicoherentOn F (compFinset F c₁))
    (hd23 : ComponentDominates G (compFinset F c₂) (compFinset F c₃))
    (hb2 : IsBicoherentOn F (compFinset F c₂))
    (hd31 : ComponentDominates G (compFinset F c₃) (compFinset F c₁))
    (hb3 : IsBicoherentOn F (compFinset F c₃)) : False := by
  classical
  have hFreg : F.IsRegularOfDegree k := (isKFactor_iff_isRegularOfDegree.mp hmin.2.1).2
  have hFG : F ≤ G := (isKFactor_iff_isRegularOfDegree.mp hmin.2.1).1
  have hpick : ∀ {cA cB : F.ConnectedComponent},
      ComponentDominates G (compFinset F cA) (compFinset F cB) →
      ∃ u v : Fin n, u ∈ compFinset F cA ∧ v ∈ compFinset F cA ∧ F.Adj u v ∧
        ∀ w ∈ compFinset F cB, G.Adj v w := by
    intro cA cB hd
    rcases hd with ⟨A₁, A₂, ⟨u, hu⟩, _, _, hCA, _, hA₁ind, _, _, hA₂B⟩
    have hpos : 0 < #(F.neighborFinset u) := by rw [F.card_neighborFinset_eq_degree, hFreg u]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have huv : F.Adj u v := (F.mem_neighborFinset u v).mp hv
    have huC : u ∈ compFinset F cA := hCA ▸ mem_union_left _ hu
    have hvC : v ∈ compFinset F cA := adj_mem_compFinset huC huv
    have hvA₂ : v ∈ A₂ := (mem_union.mp (hCA ▸ hvC)).resolve_left fun hv1 ↦
      hA₁ind u hu v hv1 (hFG huv)
    exact ⟨u, v, huC, hvC, huv, fun w hw ↦ hA₂B v hvA₂ w hw⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, h1, hg1⟩ := hpick hd12
  obtain ⟨u₂, v₂, hu₂, hv₂, h2, hg2⟩ := hpick hd23
  obtain ⟨u₃, v₃, hu₃, hv₃, h3, hg3⟩ := hpick hd31
  have hsep : ∀ {cA cB : F.ConnectedComponent} {a b : Fin n},
      cA ≠ cB → a ∈ compFinset F cA → b ∈ compFinset F cB → ¬ F.Reachable a b :=
    fun hne ha hb hr ↦ hne ((mem_compFinset.mp ha).symm.trans
      ((ConnectedComponent.eq.mpr hr).trans (mem_compFinset.mp hb)))
  obtain ⟨hFk', hlt⟩ := isKFactor_and_natCard_lt_threeSwitch hmin.2.1 h1 h2 h3
    (hb1 u₁ hu₁ v₁ hv₁ h1) (hb2 u₂ hu₂ v₂ hv₂ h2) (hb3 u₃ hu₃ v₃ hv₃ h3)
    (hsep h12ne hu₁ hu₂) (hsep h23ne hu₂ hu₃) (hsep h31ne hu₃ hu₁)
    (hg1 u₂ hu₂) (hg2 u₃ hu₃) (hg3 u₁ hu₁)
  have hbound := hmin.2.2 G _ hmin.1 hFk'
  omega

private lemma sum_le_prefix_and_suffix_le_sum {n : ℕ} {d : Fin n → ℕ} (hant : Antitone d)
    (S : Finset (Fin n)) :
    (∑ i ∈ S, d i ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < #S), d i) ∧
    (∑ i ∈ univ.filter (fun i : Fin n ↦ n - #S ≤ i.val), d i ≤ ∑ i ∈ S, d i) := by
  let s := #S
  have hs : s ≤ n := by simpa [s] using Finset.card_le_univ S
  let e : Fin s ≃o S := S.orderIsoOfFin rfl
  have he_ge : ∀ m (hm : m < s), m ≤ (e ⟨m, hm⟩).1.val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hlt : (e ⟨m, by omega⟩).1 < (e ⟨m + 1, hm⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have : (e ⟨m, by omega⟩).1.val < (e ⟨m + 1, hm⟩).1.val := hlt
      omega
  have he_le : ∀ m (hm : m < s), (e ⟨m, hm⟩).1.val ≤ n - s + m := by
    have hdown : ∀ t (ht : t < s), (e ⟨s - 1 - t, by omega⟩).1.val ≤ n - 1 - t := by
      intro t
      induction t with
      | zero =>
        intro ht; have := (e ⟨s - 1 - 0, by omega⟩).1.isLt; omega
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hlt : (e ⟨s - 1 - (t + 1), by omega⟩).1 < (e ⟨s - 1 - t, by omega⟩).1 :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have : (e ⟨s - 1 - (t + 1), by omega⟩).1.val < (e ⟨s - 1 - t, by omega⟩).1.val := hlt
        omega
    intro m hm
    have h1 := hdown (s - 1 - m) (by omega)
    have hidx : (⟨s - 1 - (s - 1 - m), by omega⟩ : Fin s) = ⟨m, hm⟩ := by ext; dsimp; omega
    rw [hidx] at h1
    omega
  have hsumS : ∑ i ∈ S, d i = ∑ j : Fin s, d (e j).1 := by
    rw [← Finset.sum_attach S d]
    exact (Fintype.sum_equiv e.toEquiv (fun j : Fin s ↦ d (e j).1) (fun x : S ↦ d x.1)
      (fun _ ↦ rfl)).symm
  have hpref : ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s), d i =
      ∑ j : Fin s, d ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩ :=
    (Finset.sum_bij (fun (j : Fin s) _ ↦ (⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩ : Fin n))
      (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; exact this))
      (fun i hi ↦ ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsuff : ∑ i ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), d i =
      ∑ j : Fin s, d ⟨n - s + j.val, by omega⟩ :=
    (Finset.sum_bij (fun (j : Fin s) _ ↦ (⟨n - s + j.val, by omega⟩ : Fin n))
      (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun i hi ↦ ⟨⟨i.val - (n - s), by have := (mem_filter.mp hi).2; omega⟩, mem_univ _,
        by ext; dsimp; have := (mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsumS, hpref, hsuff]
  exact ⟨sum_le_sum fun j _ ↦ hant (Fin.mk_le_mk.mpr (he_ge j.val j.isLt)),
    sum_le_sum fun j _ ↦ hant (Fin.mk_le_mk.mpr (he_le j.val j.isLt))⟩

/-- In a $k$-regular graph `F`, if a component `C₁` is partitioned into disjoint equal-sized sets
`A₁, A₂` with `A₁` independent in `F`, then `A₂` is also independent in `F`. -/
private lemma indep_right_of_indep_left_regular {n k : ℕ} {F : SimpleGraph (Fin n)}
    [DecidableRel F.Adj] (hreg : F.IsRegularOfDegree k)
    {c₁ : F.ConnectedComponent} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) (hC₁ : compFinset F c₁ = A₁ ∪ A₂) (hcard : #A₁ = #A₂)
    (hA₁F : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ F.Adj x y) :
    ∀ x ∈ A₂, ∀ y ∈ A₂, ¬ F.Adj x y := by
  intro x hx y hy hxy
  have hnb1 : ∀ a ∈ A₁, F.neighborFinset a ⊆ A₂ := fun a ha w hw ↦ by
    have haw := (F.mem_neighborFinset a w).mp hw
    have hwC := adj_mem_compFinset (hC₁ ▸ mem_union_left _ ha) haw
    exact (mem_union.mp (hC₁ ▸ hwC)).resolve_left fun hw1 ↦ hA₁F a ha w hw1 haw
  have hsum1 : ∑ a ∈ A₁, #(F.neighborFinset a ∩ A₂) = #A₁ * k := by
    calc ∑ a ∈ A₁, #(F.neighborFinset a ∩ A₂) = ∑ _a ∈ A₁, k := sum_congr rfl fun a ha ↦ by
          rw [inter_eq_left.mpr (hnb1 a ha), F.card_neighborFinset_eq_degree, hreg a]
      _ = #A₁ * k := by rw [sum_const, smul_eq_mul]
  have hswap : ∑ a ∈ A₁, #(F.neighborFinset a ∩ A₂) = ∑ b ∈ A₂, #(F.neighborFinset b ∩ A₁) := by
    have hci : ∀ (X Y : Finset (Fin n)), #(X ∩ Y) = ∑ w ∈ Y, if w ∈ X then 1 else 0 := by
      intro X Y; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    simp_rw [hci (F.neighborFinset _)]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [mem_neighborFinset, F.adj_comm]
  have hle_b : ∀ b ∈ A₂, #(F.neighborFinset b ∩ A₁) ≤ k := fun b _ ↦ by
    calc #(F.neighborFinset b ∩ A₁) ≤ #(F.neighborFinset b) := card_le_card inter_subset_left
      _ = k := by rw [F.card_neighborFinset_eq_degree, hreg b]
  have hlt_x : #(F.neighborFinset x ∩ A₁) < k := by
    have hsub : F.neighborFinset x ∩ A₁ ⊆ (F.neighborFinset x).erase y := fun w hw ↦
      mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ (mem_inter.mp hw).2) hy,
        (mem_inter.mp hw).1⟩
    have := Finset.card_le_card hsub
    rw [card_erase_of_mem ((F.mem_neighborFinset x y).mpr hxy),
      F.card_neighborFinset_eq_degree, hreg x] at this
    have hkpos : 0 < k := by
      have hpos : 0 < #(F.neighborFinset x) :=
        Finset.card_pos.mpr ⟨y, (F.mem_neighborFinset x y).mpr hxy⟩
      rw [F.card_neighborFinset_eq_degree, hreg x] at hpos; exact hpos
    omega
  have hsum_lt : ∑ b ∈ A₂, #(F.neighborFinset b ∩ A₁) < ∑ _b ∈ A₂, k :=
    Finset.sum_lt_sum hle_b ⟨x, hx, hlt_x⟩
  rw [sum_const, smul_eq_mul, ← hcard, ← hsum1, hswap] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Sufficiency of the Rao–Rao Inequalities (`arXiv:2410.18999v1`, Section 2, lines 113–118 —
Ramachandra Rao & S. Bhaskar Rao 1972)**:
If `d : Fin n → ℕ` (`0 < n`) is nonincreasing (`Antitone d`), `2 ≤ k`, `d` is $k$-factorable
(`IsKFactorableSequence d k`), and `d` satisfies all Rao–Rao inequalities
(`SatisfiesRaoInequalities d`), then `d` admits a connected $k$-factor
(`HasConnectedKFactor d k`). -/
theorem hasConnectedKFactor_of_satisfiesRaoInequalities {n k : ℕ} {d : Fin n → ℕ}
    (hn : 0 < n) (hant : Antitone d) (hk : 2 ≤ k)
    (hfac : IsKFactorableSequence d k) (hrao : SatisfiesRaoInequalities d) :
    HasConnectedKFactor d k := by
  classical
  let S : Finset (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    univ.filter (fun p ↦ IsRealization p.1 d ∧ p.1.IsKFactor p.2 k)
  have hSne : S.Nonempty := by
    rcases hfac with ⟨G₀, F₀, hG₀, hF₀⟩
    exact ⟨(G₀, F₀), mem_filter.mpr ⟨mem_univ _, hG₀, hF₀⟩⟩
  obtain ⟨⟨G, F⟩, hGF_mem, hGF_min⟩ :=
    Finset.exists_min_image S (fun p ↦ Nat.card p.2.ConnectedComponent) hSne
  obtain ⟨hG, hFk⟩ := (mem_filter.mp hGF_mem).2
  have hmin : MinCompKFactor d k G F :=
    ⟨hG, hFk, fun G' F' hG' hF' ↦ hGF_min (G', F') (mem_filter.mpr ⟨mem_univ _, hG', hF'⟩)⟩
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  by_cases hcard1 : Nat.card F.ConnectedComponent ≤ 1
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Nat.card_eq_fintype_card] at hcard1
    have hsub : Subsingleton F.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcard1
    exact ⟨G, F, hG, hFk,
      { preconnected := fun a b ↦ ConnectedComponent.exact (Subsingleton.elim _ _) }⟩
  · exfalso
    have hcard2 : 2 ≤ Fintype.card F.ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card]; omega
    let outDeg : F.ConnectedComponent → ℕ := fun c ↦
      #(univ.filter (fun c' ↦ c ≠ c' ∧ ComponentDominates G (compFinset F c) (compFinset F c')))
    have hcomp_ne : (univ : Finset F.ConnectedComponent).Nonempty :=
      ⟨F.connectedComponentMk ⟨0, hn⟩, mem_univ _⟩
    obtain ⟨c₁, _, hc₁_max⟩ := Finset.exists_max_image univ outDeg hcomp_ne
    have hc₁_dom : ∀ c : F.ConnectedComponent, c ≠ c₁ →
        ComponentDominates G (compFinset F c₁) (compFinset F c) := by
      intro c hcne
      by_contra hnot
      have hdom_c_c1 := (pairwise_domination_of_minComp hmin hk hcne).resolve_right
        fun h ↦ hnot h.1
      have hsub : univ.filter (fun c' ↦ c₁ ≠ c' ∧
            ComponentDominates G (compFinset F c₁) (compFinset F c')) ⊂
          univ.filter (fun c' ↦ c ≠ c' ∧
            ComponentDominates G (compFinset F c) (compFinset F c')) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c' hc' ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨h1', hd1'⟩ := (mem_filter.mp hc').2
          have hcc' : c ≠ c' := fun h ↦ componentDominates_asymm (h ▸ hd1') hdom_c_c1.1
          have hb1 : IsBicoherentOn F (compFinset F c₁) :=
            ((pairwise_domination_of_minComp hmin hk h1').resolve_right
              (fun h ↦ componentDominates_asymm hd1' h.1)).2
          have hd_cc' : ComponentDominates G (compFinset F c) (compFinset F c') := by
            rcases pairwise_domination_of_minComp hmin hk hcc' with h | h
            · exact h.1
            · exact (no_domination_three_cycle hmin hk hcne h1' hcc'.symm
                hdom_c_c1.1 hdom_c_c1.2 hd1' hb1 h.1 h.2).elim
          exact mem_filter.mpr ⟨mem_univ _, hcc', hd_cc'⟩
        · have hc₁_in : c₁ ∈ univ.filter (fun c' ↦ c ≠ c' ∧
              ComponentDominates G (compFinset F c) (compFinset F c')) :=
            mem_filter.mpr ⟨mem_univ _, hcne, hdom_c_c1.1⟩
          rw [← heq] at hc₁_in
          exact (mem_filter.mp hc₁_in).2.1 rfl
      have hlt : outDeg c₁ < outDeg c := Finset.card_lt_card hsub
      exact Nat.not_le_of_lt hlt (hc₁_max c (mem_univ c))
    have hex_other : ∃ c₀ : F.ConnectedComponent, c₀ ≠ c₁ := by
      have hpos : 0 < #(univ.erase c₁) := by
        rw [card_erase_of_mem (mem_univ c₁), card_univ]; omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos
      exact ⟨c₀, (mem_erase.mp hc₀).1⟩
    obtain ⟨c₀, hc₀ne⟩ := hex_other
    obtain ⟨A₁, A₂, hneA₁, _, hdisjA, hC₁eq, hcardA, hA₁ind, _, hA₂cliq, _⟩ := hc₁_dom c₀ hc₀ne
    have hFreg : F.IsRegularOfDegree k := (isKFactor_iff_isRegularOfDegree.mp hFk).2
    have hFG : F ≤ G := (isKFactor_iff_isRegularOfDegree.mp hFk).1
    have hs_ge : 2 ≤ #A₂ := by
      obtain ⟨x, hx⟩ := hneA₁
      have hsub : F.neighborFinset x ⊆ A₂ := fun w hw ↦ by
        have hxw := (F.mem_neighborFinset x w).mp hw
        have hwC := adj_mem_compFinset (hC₁eq ▸ mem_union_left _ hx) hxw
        exact (mem_union.mp (hC₁eq ▸ hwC)).resolve_left fun hw1 ↦ hA₁ind x hx w hw1 (hFG hxw)
      have := Finset.card_le_card hsub
      rw [F.card_neighborFinset_eq_degree, hFreg x] at this
      omega
    have hA₁_F : ∀ x ∈ A₁, ∀ y ∈ A₁, ¬ F.Adj x y := fun x hx y hy h ↦ hA₁ind x hx y hy (hFG h)
    have hA₂_F : ∀ x ∈ A₂, ∀ y ∈ A₂, ¬ F.Adj x y :=
      indep_right_of_indep_left_regular hFreg hdisjA hC₁eq hcardA hA₁_F
    have hA₁_ext : ∀ u ∈ A₁, ∀ v ∈ (compFinset F c₁)ᶜ, ¬ G.Adj u v := by
      intro u hu v hv
      have hvc : F.connectedComponentMk v ≠ c₁ := fun h ↦ (mem_compl.mp hv) (mem_compFinset.mpr h)
      obtain ⟨B₁, B₂, _, _, hdisjB, hC₁eq', hcardB, hB₁ind, hB₁ext, _, _⟩ :=
        hc₁_dom (F.connectedComponentMk v) hvc
      have hB₁_F : ∀ x ∈ B₁, ∀ y ∈ B₁, ¬ F.Adj x y := fun x hx y hy h ↦ hB₁ind x hx y hy (hFG h)
      have hB₂_F : ∀ x ∈ B₂, ∀ y ∈ B₂, ¬ F.Adj x y :=
        indep_right_of_indep_left_regular hFreg hdisjB hC₁eq' hcardB hB₁_F
      have huB₁ : u ∈ B₁ := by
        by_contra hnuB₁
        have hswap_walk : ∀ {a b : Fin n} (p : F.Walk a b),
            (∀ z ∈ p.support, z ∈ compFinset F c₁) → (a ∈ A₁ ↔ a ∈ B₂) → (b ∈ A₁ ↔ b ∈ B₂) := by
          intro a b p hp ha
          induction p with
          | nil => exact ha
          | @cons x y z hxy _ ih =>
            have hxC := hp x (SimpleGraph.Walk.start_mem_support _)
            have hyC := hp y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support _))
            have hstep : y ∈ A₁ ↔ y ∈ B₂ := by
              have hxA := mem_union.mp (hC₁eq ▸ hxC)
              have hyA := mem_union.mp (hC₁eq ▸ hyC)
              have hxB := mem_union.mp (hC₁eq' ▸ hxC)
              have hyB := mem_union.mp (hC₁eq' ▸ hyC)
              constructor
              · intro hy1
                have hx2 := hxA.resolve_left fun hx1 ↦ hA₁_F x hx1 y hy1 hxy
                have hxB1 := hxB.resolve_right fun hxB2 ↦
                  Finset.disjoint_right.mp hdisjA hx2 (ha.mpr hxB2)
                exact hyB.resolve_left fun hyB1 ↦ hB₁_F x hxB1 y hyB1 hxy
              · intro hyB2
                have hxB1 := hxB.resolve_right fun hxB2 ↦ hB₂_F x hxB2 y hyB2 hxy
                have hx2 := hxA.resolve_left fun hx1 ↦
                  Finset.disjoint_left.mp hdisjB hxB1 (ha.mp hx1)
                exact hyA.resolve_right fun hy2 ↦ hA₂_F x hx2 y hy2 hxy
            exact ih (fun z hz ↦ hp z (List.mem_cons_of_mem x hz)) hstep
        have huB₂ : u ∈ B₂ :=
          (mem_union.mp (hC₁eq' ▸ hC₁eq ▸ mem_union_left _ hu)).resolve_left hnuB₁
        have hA₂_sub_B₁ : A₂ ⊆ B₁ := fun x hx ↦ by
          obtain ⟨p, hp⟩ := exists_walk_in_compFinset (hC₁eq ▸ mem_union_left _ hu)
            (hC₁eq ▸ mem_union_right _ hx)
          have hx_iff := hswap_walk p hp (iff_of_true hu huB₂)
          exact (mem_union.mp (hC₁eq' ▸ hC₁eq ▸ mem_union_right _ hx)).resolve_right fun hxB₂ ↦
            Finset.disjoint_right.mp hdisjA hx (hx_iff.mpr hxB₂)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #A₂)
        exact hB₁ind a (hA₂_sub_B₁ ha) b (hA₂_sub_B₁ hb) (hA₂cliq a ha b hb hab)
      exact hB₁ext u huB₁ v (mem_compFinset.mpr rfl)
    have hA₂_ext : ∀ u ∈ A₂, ∀ v ∈ (compFinset F c₁)ᶜ, G.Adj u v := by
      intro u hu v hv
      have hvc : F.connectedComponentMk v ≠ c₁ := fun h ↦ (mem_compl.mp hv) (mem_compFinset.mpr h)
      obtain ⟨B₁, B₂, _, _, hdisjB, hC₁eq', hcardB, _, _, _, hB₂ext⟩ :=
        hc₁_dom (F.connectedComponentMk v) hvc
      have huB₂ : u ∈ B₂ := by
        by_contra hnuB₂
        have huB₁ : u ∈ B₁ :=
          (mem_union.mp (hC₁eq' ▸ hC₁eq ▸ mem_union_right _ hu)).resolve_right hnuB₂
        have hA₁_sub_B₁ : A₁ ⊆ B₁ := fun a ha ↦
          (mem_union.mp (hC₁eq' ▸ hC₁eq ▸ mem_union_left _ ha)).resolve_right fun haB₂ ↦
            hA₁_ext a ha v hv (hB₂ext a haB₂ v (mem_compFinset.mpr rfl))
        have hle_c := Finset.card_le_card (insert_subset huB₁ hA₁_sub_B₁)
        rw [card_insert_of_notMem (Finset.disjoint_right.mp hdisjA hu)] at hle_c
        have h1 : #(compFinset F c₁) = #A₁ + #A₂ := by rw [hC₁eq, card_union_of_disjoint hdisjA]
        have h2 : #(compFinset F c₁) = #B₁ + #B₂ := by rw [hC₁eq', card_union_of_disjoint hdisjB]
        omega
      exact hB₂ext u huB₂ v (mem_compFinset.mpr rfl)
    let s := #A₁
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hneA₁
    have hcardC₁ : #(compFinset F c₁) = 2 * s := by
      rw [hC₁eq, card_union_of_disjoint hdisjA, ← hcardA]; omega
    have h2s : 2 * s < n := by
      obtain ⟨v, hv⟩ := compFinset_nonempty F c₀
      have hv_not : v ∉ compFinset F c₁ := fun h ↦
        hc₀ne ((mem_compFinset.mp hv).symm.trans (mem_compFinset.mp h))
      have hss : compFinset F c₁ ⊂ univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ hv_not (by rw [h]; exact mem_univ v)
      have hlt := Finset.card_lt_card hss
      rw [card_univ, Fintype.card_fin, hcardC₁] at hlt
      exact hlt
    have hdeg := (isRealization_iff_degree G d).mp hG
    have hsum_eq : ∑ u ∈ A₂, d u = s * (n - s - 1) + ∑ w ∈ A₁, d w := by
      have hsplit : ∀ u ∈ A₂, d u = #(G.neighborFinset u \ A₁) + #(G.neighborFinset u ∩ A₁) :=
        fun u _ ↦ by rw [← hdeg u, ← G.card_neighborFinset_eq_degree, card_sdiff_add_card_inter]
      have hsdiff : ∀ u ∈ A₂, #(G.neighborFinset u \ A₁) = n - s - 1 := fun u hu ↦ by
        have heq : G.neighborFinset u \ A₁ = (insert u A₁)ᶜ := by
          ext v
          simp only [mem_sdiff, mem_neighborFinset, mem_compl, mem_insert, not_or]
          refine ⟨fun ⟨huv, hv1⟩ ↦ ⟨huv.ne.symm, hv1⟩, fun ⟨hvu, hv1⟩ ↦ ⟨?_, hv1⟩⟩
          by_cases hvC : v ∈ compFinset F c₁
          · exact hA₂cliq u hu v ((mem_union.mp (hC₁eq ▸ hvC)).resolve_left hv1) (Ne.symm hvu)
          · exact hA₂_ext u hu v (mem_compl.mpr hvC)
        rw [heq, card_compl, Fintype.card_fin,
          card_insert_of_notMem (Finset.disjoint_right.mp hdisjA hu)]
        omega
      have hinter : ∀ w ∈ A₁, #(G.neighborFinset w ∩ A₂) = d w := fun w hw ↦ by
        rw [← hdeg w, ← G.card_neighborFinset_eq_degree]
        refine congrArg Finset.card (inter_eq_left.mpr fun v hv ↦ ?_)
        have hwv := (G.mem_neighborFinset w v).mp hv
        by_cases hvC : v ∈ compFinset F c₁
        · exact (mem_union.mp (hC₁eq ▸ hvC)).resolve_left fun hv1 ↦ hA₁ind w hw v hv1 hwv
        · exact (hA₁_ext w hw v (mem_compl.mpr hvC) hwv).elim
      have hswap : ∑ u ∈ A₂, #(G.neighborFinset u ∩ A₁) = ∑ w ∈ A₁, #(G.neighborFinset w ∩ A₂) := by
        have hci : ∀ (X Y : Finset (Fin n)), #(X ∩ Y) = ∑ z ∈ Y, if z ∈ X then 1 else 0 := by
          intro X Y; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
        simp_rw [hci (G.neighborFinset _)]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
          simp [mem_neighborFinset, G.adj_comm]
      rw [sum_congr rfl hsplit, sum_add_distrib, sum_congr rfl hsdiff, sum_const, smul_eq_mul,
        ← hcardA, hswap, sum_congr rfl hinter]
    have hA₂_le := (sum_le_prefix_and_suffix_le_sum hant A₂).1
    have hA₁_ge := (sum_le_prefix_and_suffix_le_sum hant A₁).2
    rw [← hcardA] at hA₂_le
    have hrao_s := hrao s hs1 h2s
    rw [raoInequalityAt_def] at hrao_s
    dsimp only [s] at hrao_s hsum_eq
    omega

/-! ### 4. Boundary Sharpness at $k = 1$ -/

private def fin4CycleGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 2 && v == 3) || (u == 3 && v == 2) || (u == 3 && v == 0) || (u == 0 && v == 3)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelFin4CycleGraph : DecidableRel fin4CycleGraph.Adj :=
  fun u v ↦ by dsimp [fin4CycleGraph]; infer_instance

private def fin4MatchingGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelFin4MatchingGraph : DecidableRel fin4MatchingGraph.Adj :=
  fun u v ↦ by dsimp [fin4MatchingGraph]; infer_instance

/-- **Boundary sharpness at $k = 1$**: for `k = 1`, the 4-vertex sequence `![2, 2, 2, 2]` is
$1$-factorable and satisfies all Rao–Rao inequalities (Equation 2), yet admits no connected
$1$-factor, showing that the Rao–Rao hypothesis `2 ≤ k` is sharp. -/
theorem not_hasConnectedKFactor_one_fin4 :
    Antitone (![2, 2, 2, 2] : Fin 4 → ℕ) ∧
      IsKFactorableSequence (![2, 2, 2, 2] : Fin 4 → ℕ) 1 ∧
      SatisfiesRaoInequalities (![2, 2, 2, 2] : Fin 4 → ℕ) ∧
      ¬ HasConnectedKFactor (![2, 2, 2, 2] : Fin 4 → ℕ) 1 := by
  have hant : Antitone (![2, 2, 2, 2] : Fin 4 → ℕ) :=
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide
  have hfac : IsKFactorableSequence (![2, 2, 2, 2] : Fin 4 → ℕ) 1 := by
    refine ⟨fin4CycleGraph, fin4MatchingGraph, ?_, ?_⟩
    · rw [isRealization_iff_degree]; decide
    · rw [isKFactor_iff_isRegularOfDegree]
      exact ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide,
        fun u ↦ by fin_cases u <;> decide⟩
  have hrao : SatisfiesRaoInequalities (![2, 2, 2, 2] : Fin 4 → ℕ) := by
    intro s hs1 hs2
    have : s = 1 := by omega
    subst this
    rw [raoInequalityAt_def]; decide
  have hno : ¬ HasConnectedKFactor (![2, 2, 2, 2] : Fin 4 → ℕ) 1 := by
    rintro ⟨_, F', _, hFk', hconn⟩
    classical
    have hreg : F'.IsRegularOfDegree 1 := (isKFactor_iff_isRegularOfDegree.mp hFk').2
    have hpos : 0 < #(F'.neighborFinset 0) := by
      rw [F'.card_neighborFinset_eq_degree, hreg 0]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have h0v : F'.Adj 0 v := (F'.mem_neighborFinset 0 v).mp hv
    have hnb0 : F'.neighborFinset 0 = {v} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [F'.card_neighborFinset_eq_degree, hreg 0])
        rw [hx, mem_singleton] at hv hw
        exact hw.trans hv.symm⟩
    have hnbv : F'.neighborFinset v = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(F'.mem_neighborFinset v 0).mpr h0v.symm, fun w hw ↦ by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [F'.card_neighborFinset_eq_degree, hreg v])
        have h0m : 0 ∈ F'.neighborFinset v := (F'.mem_neighborFinset v 0).mpr h0v.symm
        rw [hx, mem_singleton] at h0m hw
        exact hw.trans h0m.symm⟩
    have hclosed : ∀ x ∈ ({0, v} : Finset (Fin 4)), ∀ y, F'.Adj x y →
        y ∈ ({0, v} : Finset (Fin 4)) := by
      intro x hx y hxy
      rcases mem_insert.mp hx with rfl | hxv
      · have hy := (F'.mem_neighborFinset 0 y).mpr hxy
        rw [hnb0, mem_singleton] at hy
        exact mem_insert_of_mem (mem_singleton.mpr hy)
      · rw [mem_singleton.mp hxv] at hxy
        have hy := (F'.mem_neighborFinset v y).mpr hxy
        rw [hnbv, mem_singleton] at hy
        exact mem_insert.mpr (Or.inl hy)
    have hlt : #({0, v} : Finset (Fin 4)) < #(univ : Finset (Fin 4)) := by
      have h1 : #({0, v} : Finset (Fin 4)) ≤ 2 := Finset.card_le_two
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨p⟩ := hconn.preconnected 0 w
    have hstay : ∀ {a b : Fin 4} (q : F'.Walk a b),
        a ∈ ({0, v} : Finset (Fin 4)) → b ∈ ({0, v} : Finset (Fin 4)) := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih (hclosed x ha y hxy)
    exact hw (hstay p (mem_insert_self 0 {v}))
  exact ⟨hant, hfac, hrao, hno⟩

end Papers.arxiv_2410_18999
