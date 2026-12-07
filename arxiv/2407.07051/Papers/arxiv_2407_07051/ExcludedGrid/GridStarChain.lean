module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridCrossing
public import Papers.arxiv_2407_07051.ExcludedGrid.GridStitch

/-!
# Excluded Grid Theorem Helper: `GridStarChain`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

namespace GridComb

open scoped Finset

variable {V : Type*}

/-! ### Section 1: Connectedness, pigeonhole, and complete-to-grid minor helpers -/

section Helpers

lemma connected_induce_singleton {G : SimpleGraph V} (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
  have hxy : x = y := Subtype.ext (by
    rw [Set.mem_singleton_iff.mp x.2, Set.mem_singleton_iff.mp y.2])
  rw [hxy]

lemma connected_induce_segment {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (G.induce {x : V | ∃ idx, a ≤ idx ∧ idx ≤ b ∧ p.getVert idx = x}).Connected := by
  let S : Set V := {x : V | ∃ idx, a ≤ idx ∧ idx ≤ b ∧ p.getVert idx = x}
  have hmem (t : ℕ) (ht1 : a ≤ t) (ht2 : t ≤ b) : p.getVert t ∈ S := ⟨t, ht1, ht2, rfl⟩
  have hreach (t : ℕ) (ht1 : a ≤ t) (ht2 : t ≤ b) :
      (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩ ⟨p.getVert t, hmem t ht1 ht2⟩ := by
    induction t with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact Reachable.refl _
    | succ t ih =>
        by_cases hta : a ≤ t
        · have hadj : G.Adj (p.getVert t) (p.getVert (t + 1)) := p.adj_getVert_succ (by omega)
          have hadjS : (G.induce S).Adj ⟨p.getVert t, hmem t hta (by omega)⟩
              ⟨p.getVert (t + 1), hmem (t + 1) ht1 ht2⟩ := hadj
          exact (ih hta (by omega)).trans hadjS.reachable
        · have ha : a = t + 1 := by omega
          subst ha; exact Reachable.refl _
  refine (connected_iff _).mpr ⟨fun ⟨x, tx, htx1, htx2, hx⟩ ⟨y, ty, hty1, hty2, hy⟩ ↦ ?_,
    ⟨⟨p.getVert a, hmem a le_rfl hab⟩⟩⟩
  have rx : (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩
      ⟨x, tx, htx1, htx2, hx⟩ := by
    convert hreach tx htx1 htx2 using 1; exact Subtype.ext hx.symm
  have ry : (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩
      ⟨y, ty, hty1, hty2, hy⟩ := by
    convert hreach ty hty1 hty2 using 1; exact Subtype.ext hy.symm
  exact rx.symm.trans ry

lemma connected_induce_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (G.induce {x : V | x ∈ p.support}).Connected := by
  have heq : {x : V | x ∈ p.support} =
      {x : V | ∃ idx, 0 ≤ idx ∧ idx ≤ p.length ∧ p.getVert idx = x} := by
    ext x
    change x ∈ p.support ↔ ∃ idx, 0 ≤ idx ∧ idx ≤ p.length ∧ p.getVert idx = x
    constructor
    · intro hx
      obtain ⟨idx, rfl, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      exact ⟨idx, Nat.zero_le _, hle, rfl⟩
    · rintro ⟨idx, -, hle, rfl⟩
      exact Walk.mem_support_iff_exists_getVert.mpr ⟨idx, rfl, hle⟩
  rw [heq]
  exact connected_induce_segment p (Nat.zero_le _) le_rfl

lemma connected_induce_union_of_inter_nonempty {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    (hint : (S₁ ∩ S₂).Nonempty) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  obtain ⟨w, hw₁, hw₂⟩ := hint
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun x ↦ ⟨x.1, Or.inl x.2⟩, map_rel' := fun h ↦ h }
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun x ↦ ⟨x.1, Or.inr x.2⟩, map_rel' := fun h ↦ h }
  have htoW (x : ↥(S₁ ∪ S₂)) : (G.induce (S₁ ∪ S₂)).Reachable ⟨w, Or.inl hw₁⟩ x := by
    rcases x with ⟨v, hv₁ | hv₂⟩
    · exact (h₁.preconnected ⟨w, hw₁⟩ ⟨v, hv₁⟩).map ι₁
    · exact (h₂.preconnected ⟨w, hw₂⟩ ⟨v, hv₂⟩).map ι₂
  exact (connected_iff _).mpr ⟨fun x y ↦ (htoW x).symm.trans (htoW y), ⟨⟨w, Or.inl hw₁⟩⟩⟩

lemma connected_induce_union_of_adj {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {x y : V} (hx : x ∈ S₁) (hy : y ∈ S₂) (hadj : G.Adj x y) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inl z.2⟩, map_rel' := fun h ↦ h }
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inr z.2⟩, map_rel' := fun h ↦ h }
  have hadjU : (G.induce (S₁ ∪ S₂)).Adj ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ := hadj
  have htoX (z : ↥(S₁ ∪ S₂)) : (G.induce (S₁ ∪ S₂)).Reachable ⟨x, Or.inl hx⟩ z := by
    rcases z with ⟨v, hv₁ | hv₂⟩
    · exact (h₁.preconnected ⟨x, hx⟩ ⟨v, hv₁⟩).map ι₁
    · exact hadjU.reachable.trans ((h₂.preconnected ⟨y, hy⟩ ⟨v, hv₂⟩).map ι₂)
  exact (connected_iff _).mpr ⟨fun a b ↦ (htoX a).symm.trans (htoX b), ⟨⟨x, Or.inl hx⟩⟩⟩

lemma connected_induce_union_finset {ι : Type*} {G : SimpleGraph V}
    {S₀ : Set V} (h₀ : (G.induce S₀).Connected) (s : Finset ι) (K : ι → Set V)
    (hK : ∀ i ∈ s, (G.induce (K i)).Connected)
    (hadj : ∀ i ∈ s, ∃ x ∈ S₀, ∃ y ∈ K i, G.Adj x y) :
    (G.induce (S₀ ∪ ⋃ i ∈ s, K i)).Connected := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : S₀ ∪ ⋃ i ∈ (∅ : Finset ι), K i = S₀ := by ext v; simp
      rw [heq]
      exact h₀
  | @insert a s ha ih =>
      have hsub := ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hadj i (Finset.mem_insert_of_mem hi))
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj a (Finset.mem_insert_self a s)
      have heq : S₀ ∪ ⋃ i ∈ insert a s, K i = (S₀ ∪ ⋃ i ∈ s, K i) ∪ K a := by
        ext v
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro (h | ⟨i, rfl | hi, hv⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr hv
          · exact Or.inl (Or.inr ⟨i, hi, hv⟩)
        · rintro ((h | ⟨i, hi, hv⟩) | hv)
          · exact Or.inl h
          · exact Or.inr ⟨i, Or.inr hi, hv⟩
          · exact Or.inr ⟨a, Or.inl rfl, hv⟩
      rw [heq]
      exact connected_induce_union_of_adj hsub (hK a (Finset.mem_insert_self a s))
        (Or.inl hx) hy hxy

lemma connected_induce_biUnion_chain {G : SimpleGraph V} {n : ℕ}
    (B : Fin (n + 1) → Set V) (hconn : ∀ i, (G.induce (B i)).Connected)
    (hadj : ∀ (i : Fin (n + 1)) (hi : i.1 + 1 < n + 1),
      ∃ x ∈ B i, ∃ y ∈ B ⟨i.1 + 1, hi⟩, G.Adj x y) :
    (G.induce (⋃ i : Fin (n + 1), B i)).Connected := by
  induction n with
  | zero =>
      have heq : (⋃ i : Fin 1, B i) = B 0 := by
        ext v
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi, fun h ↦ ⟨0, h⟩⟩
      rw [heq]
      exact hconn 0
  | succ n ih =>
      have hpref := ih (fun i ↦ B i.castSucc) (fun i ↦ hconn i.castSucc) (fun i hi ↦ by
        obtain ⟨x, hx, y, hy, hxy⟩ := hadj i.castSucc (by dsimp only [Fin.val_castSucc]; omega)
        exact ⟨x, hx, y, hy, hxy⟩)
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj ⟨n, by omega⟩ (by dsimp only; omega)
      have heq : (⋃ i : Fin (n + 2), B i) = (⋃ i : Fin (n + 1), B i.castSucc) ∪ B (Fin.last _) := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlt : i.1 < n + 1
          · exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
          · have hlast : i = Fin.last (n + 1) := Fin.ext (by
              have := i.isLt; dsimp only [Fin.val_last]; omega)
            exact Or.inr (hlast ▸ hi)
        · rintro (⟨i, hi⟩ | hi)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last (n + 1), hi⟩
      rw [heq]
      have hlast_eq : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
        Fin.ext rfl
      refine connected_induce_union_of_adj hpref (hconn (Fin.last (n + 1)))
        (Set.mem_iUnion.mpr ⟨Fin.last n, hx⟩) (hlast_eq ▸ hy) hxy

lemma getVert_inj_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hgi : p.support[i]'hi' = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have hgj : p.support[j]'hj' = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  have hfin : (⟨i, hi'⟩ : Fin p.support.length) = ⟨j, hj'⟩ :=
    (List.nodup_iff_injective_getElem.mp hp.support_nodup) (by
      change p.support[i]'hi' = p.support[j]'hj'
      rw [hgi, hgj, heq])
  exact congrArg Fin.val hfin

lemma exists_fiber_card_gt {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β} {M : ℕ}
    (hmaps : ∀ x ∈ s, f x ∈ t) (hlt : #t * M < #s) :
    ∃ y ∈ t, M < #(s.filter fun x ↦ f x = y) := by
  by_contra hall
  push Not at hall
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := t) hmaps
  have hle : ∑ y ∈ t, #(s.filter fun x ↦ f x = y) ≤ ∑ _y ∈ t, M :=
    Finset.sum_le_sum fun y hy ↦ hall y hy
  simp only [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Any `r × r` rectangular grid is a minor of the complete graph `K_t` whenever `r * r ≤ t`. -/
theorem isMinor_rectGridGraph_completeGraph {r t : ℕ} (hrt : r * r ≤ t) :
    IsMinor (squareGridGraph r) (completeGraph (Fin t)) := by
  let idx : Fin r × Fin r → Fin t := fun p ↦
    ⟨p.1.1 * r + p.2.1, by
      have h1 : p.1.1 * r + p.2.1 < (p.1.1 + 1) * r := by
        have := p.2.isLt; nlinarith
      have h2 : (p.1.1 + 1) * r ≤ r * r := Nat.mul_le_mul_right r p.1.isLt
      omega⟩
  have hidx_inj : Function.Injective idx := by
    intro p q heq
    have hval : p.1.1 * r + p.2.1 = q.1.1 * r + q.2.1 := congrArg Fin.val heq
    have hp1 : p.1.1 = q.1.1 := by
      have hp2 := p.2.isLt
      have hq2 := q.2.isLt
      rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq1 | hgt
      · have : (p.1.1 + 1) * r ≤ q.1.1 * r := Nat.mul_le_mul_right r hlt
        nlinarith
      · exact heq1
      · have : (q.1.1 + 1) * r ≤ p.1.1 * r := Nat.mul_le_mul_right r hgt
        nlinarith
    have hp2 : p.2.1 = q.2.1 := by nlinarith
    exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
  refine (isMinor_iff _ _).mpr ⟨fun p ↦ {idx p}, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p; exact ⟨idx p, Set.mem_singleton _⟩
  · intro p; exact connected_induce_singleton (idx p)
  · intro p q hne; exact Set.disjoint_singleton.mpr (hidx_inj.ne hne)
  · intro p q hadj
    exact ⟨idx p, Set.mem_singleton _, idx q, Set.mem_singleton _,
      hidx_inj.ne (SimpleGraph.ne_of_adj _ hadj)⟩

/-- `t` pairwise vertex-disjoint walks together with `t * t` pairwise disjoint connected star sets
each disjoint from and adjacent to all `t` walks yield a `K_t` minor. -/
theorem isMinor_completeGraph_of_disjointStars {H : SimpleGraph V} {t : ℕ}
    {s tEnd : Fin t → V} (P : ∀ i : Fin t, H.Walk (s i) (tEnd i))
    (K : Fin (t * t) → Finset V)
    (hP_disj : Pairwise fun i₁ i₂ ↦ (P i₁).support.Disjoint (P i₂).support)
    (hK_disj : Pairwise fun m₁ m₂ ↦ Disjoint (K m₁) (K m₂))
    (hK_conn : ∀ m, (H.induce (K m : Set V)).Connected)
    (hKP_disj : ∀ m i, ∀ v ∈ K m, v ∉ (P i).support)
    (hKP_adj : ∀ m i, ∃ u ∈ K m, ∃ v ∈ (P i).support, H.Adj u v) :
    IsMinor (completeGraph (Fin t)) H := by
  classical
  let pairIdx : Fin t → Fin t → Fin (t * t) := fun i j ↦
    ⟨i.1 * t + j.1, by
      have h1 : i.1 * t + j.1 < (i.1 + 1) * t := by
        have := j.isLt; nlinarith
      have h2 : (i.1 + 1) * t ≤ t * t := Nat.mul_le_mul_right t i.isLt
      omega⟩
  have hpair_fst : ∀ {i₁ j₁ i₂ j₂ : Fin t}, pairIdx i₁ j₁ = pairIdx i₂ j₂ → i₁ = i₂ := by
    intro i₁ j₁ i₂ j₂ heq
    have hval : i₁.1 * t + j₁.1 = i₂.1 * t + j₂.1 := congrArg Fin.val heq
    apply Fin.ext
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq1 | hgt
    · have : (i₁.1 + 1) * t ≤ i₂.1 * t := Nat.mul_le_mul_right t hlt
      nlinarith
    · exact heq1
    · have : (i₂.1 + 1) * t ≤ i₁.1 * t := Nat.mul_le_mul_right t hgt
      nlinarith
  let Branch : Fin t → Set V := fun i ↦
    {v : V | v ∈ (P i).support} ∪ ⋃ j ∈ (Finset.univ : Finset (Fin t)), (K (pairIdx i j) : Set V)
  refine (isMinor_iff _ _).mpr ⟨Branch, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact ⟨s i, Or.inl (P i).start_mem_support⟩
  · intro i
    refine connected_induce_union_finset (connected_induce_support (P i))
      Finset.univ (fun j ↦ (K (pairIdx i j) : Set V)) (fun j _ ↦ hK_conn (pairIdx i j))
      (fun j _ ↦ ?_)
    obtain ⟨u, hu, v, hv, hadj⟩ := hKP_adj (pairIdx i j) i
    exact ⟨v, hv, u, hu, hadj.symm⟩
  · intro i₁ i₂ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases hv₁ with hp₁ | hk₁ <;> rcases hv₂ with hp₂ | hk₂
    · exact List.disjoint_left.mp (hP_disj hne) hp₁ hp₂
    · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Finset.mem_coe] at hk₂
      obtain ⟨j₂, hj₂⟩ := hk₂
      exact hKP_disj (pairIdx i₂ j₂) i₁ v hj₂ hp₁
    · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Finset.mem_coe] at hk₁
      obtain ⟨j₁, hj₁⟩ := hk₁
      exact hKP_disj (pairIdx i₁ j₁) i₂ v hj₁ hp₂
    · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Finset.mem_coe] at hk₁ hk₂
      obtain ⟨j₁, hj₁⟩ := hk₁
      obtain ⟨j₂, hj₂⟩ := hk₂
      have hmp : pairIdx i₁ j₁ ≠ pairIdx i₂ j₂ := fun h ↦ hne (hpair_fst h)
      exact Finset.disjoint_left.mp (hK_disj hmp) hj₁ hj₂
  · intro i₁ i₂ hadj
    obtain ⟨u, hu, v, hv, hxy⟩ := hKP_adj (pairIdx i₁ i₂) i₂
    refine ⟨u, Or.inr ?_, v, Or.inl hv, hxy⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Finset.mem_coe]
    exact ⟨i₂, hu⟩

end Helpers

/-! ### Section 2: BFS Parent Tree Infrastructure -/

section BFSTree

variable {Q : Type*}

private lemma bfs_exists_walk {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ q : Q) :
    ∃ d : ℕ, ∃ w : Gc.Walk r₀ q, w.length = d := by
  obtain ⟨w⟩ := hGc.preconnected r₀ q
  exact ⟨w.length, w, rfl⟩

private noncomputable def bfsDist {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ q : Q) : ℕ :=
  @Nat.find _ (Classical.decPred _) (bfs_exists_walk hGc r₀ q)

private lemma bfsDist_spec {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ q : Q) :
    ∃ w : Gc.Walk r₀ q, w.length = bfsDist hGc r₀ q :=
  @Nat.find_spec _ (Classical.decPred _) (bfs_exists_walk hGc r₀ q)

private lemma bfsDist_le {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ q : Q}
    (w : Gc.Walk r₀ q) : bfsDist hGc r₀ q ≤ w.length :=
  @Nat.find_min' _ (Classical.decPred _) (bfs_exists_walk hGc r₀ q) w.length ⟨w, rfl⟩

private lemma bfsDist_zero_iff {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ q : Q} :
    bfsDist hGc r₀ q = 0 ↔ q = r₀ := by
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := bfsDist_spec hGc r₀ q
    rw [h0] at hw
    exact (Walk.eq_of_length_eq_zero hw).symm
  · rintro rfl
    have hle := bfsDist_le hGc (Walk.nil (G := Gc) (u := q))
    simpa only [Walk.length_nil, Nat.le_zero] using hle

private lemma bfsDist_lt_card [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ q : Q) :
    bfsDist hGc r₀ q < Fintype.card Q := by
  classical
  obtain ⟨w, -⟩ := bfsDist_spec hGc r₀ q
  let p := w.toPath
  have hlen_le : bfsDist hGc r₀ q ≤ p.1.length := bfsDist_le hGc p.1
  have hsupp_len : p.1.support.length = p.1.length + 1 := Walk.length_support p.1
  have hcard_le : p.1.support.length ≤ Fintype.card Q := by
    have h1 := List.toFinset_card_of_nodup p.2.support_nodup
    have h2 := Finset.card_le_univ p.1.support.toFinset
    omega
  omega

private lemma bfs_exists_parent {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ q : Q} (hq : q ≠ r₀) :
    ∃ p : Q, Gc.Adj p q ∧ bfsDist hGc r₀ p + 1 = bfsDist hGc r₀ q := by
  obtain ⟨w, hw⟩ := bfsDist_spec hGc r₀ q
  have hpos : 0 < w.length := by
    have hne0 : bfsDist hGc r₀ q ≠ 0 := fun h ↦ hq ((bfsDist_zero_iff hGc).mp h)
    omega
  cases hrev : w.reverse with
  | nil =>
      have : w.reverse.length = 0 := by rw [hrev]; rfl
      rw [Walk.length_reverse] at this
      omega
  | @cons _ p _ hqp rest =>
      have hlen_rev : w.reverse.length = rest.length + 1 := by rw [hrev]; rfl
      rw [Walk.length_reverse] at hlen_rev
      have hdp_le : bfsDist hGc r₀ p ≤ rest.length := by
        have := bfsDist_le hGc rest.reverse
        rwa [Walk.length_reverse] at this
      obtain ⟨wp, hwp⟩ := bfsDist_spec hGc r₀ p
      have hdq_le : bfsDist hGc r₀ q ≤ bfsDist hGc r₀ p + 1 := by
        have := bfsDist_le hGc (wp.append (Walk.cons hqp.symm Walk.nil))
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hwp] at this
        omega
      exact ⟨p, hqp.symm, by omega⟩

private noncomputable def bfsParent {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ q : Q) : Q :=
  @dite _ (q = r₀) (Classical.propDecidable _) (fun _ ↦ r₀)
    (fun hq ↦ (bfs_exists_parent hGc hq).choose)

private lemma bfsParent_adj {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ q : Q} (hq : q ≠ r₀) :
    Gc.Adj (bfsParent hGc r₀ q) q := by
  unfold bfsParent
  simp only [hq, ↓reduceDIte]
  exact (bfs_exists_parent hGc hq).choose_spec.1

private lemma bfsDist_parent {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ q : Q} (hq : q ≠ r₀) :
    bfsDist hGc r₀ (bfsParent hGc r₀ q) + 1 = bfsDist hGc r₀ q := by
  unfold bfsParent
  simp only [hq, ↓reduceDIte]
  exact (bfs_exists_parent hGc hq).choose_spec.2

private lemma bfsIter_dist {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ : Q) :
    ∀ (m : ℕ) (q : Q), m ≤ bfsDist hGc r₀ q →
      bfsDist hGc r₀ ((bfsParent hGc r₀)^[m] q) + m = bfsDist hGc r₀ q := by
  intro m
  induction m with
  | zero => intro q _; simp
  | succ m ih =>
      intro q hm
      have hm1 := ih q (by omega)
      have hne : (bfsParent hGc r₀)^[m] q ≠ r₀ := fun h ↦ by
        have := (bfsDist_zero_iff hGc).mpr h; omega
      have hp := bfsDist_parent hGc hne
      rw [Function.iterate_succ_apply']
      omega

private noncomputable def bfsChildren [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    (r₀ u : Q) : Finset Q :=
  @Finset.filter Q (fun c ↦ c ≠ r₀ ∧ bfsParent hGc r₀ c = u) (Classical.decPred _) Finset.univ

private lemma mem_bfsChildren [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ u c : Q} :
    c ∈ bfsChildren hGc r₀ u ↔ c ≠ r₀ ∧ bfsParent hGc r₀ c = u := by
  unfold bfsChildren
  simpa only [Finset.mem_univ, true_and] using
    (@Finset.mem_filter Q (fun c ↦ c ≠ r₀ ∧ bfsParent hGc r₀ c = u)
      (Classical.decPred _) Finset.univ c)

private noncomputable def bfsSubtree [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    (r₀ u : Q) : Finset Q :=
  @Finset.filter Q (fun v ↦ ∃ m ≤ bfsDist hGc r₀ v, (bfsParent hGc r₀)^[m] v = u)
    (Classical.decPred _) Finset.univ

private lemma mem_bfsSubtree [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected) {r₀ u v : Q} :
    v ∈ bfsSubtree hGc r₀ u ↔ ∃ m ≤ bfsDist hGc r₀ v, (bfsParent hGc r₀)^[m] v = u := by
  unfold bfsSubtree
  simpa only [Finset.mem_univ, true_and] using
    (@Finset.mem_filter Q (fun v ↦ ∃ m ≤ bfsDist hGc r₀ v, (bfsParent hGc r₀)^[m] v = u)
      (Classical.decPred _) Finset.univ v)

private lemma mem_bfsSubtree_self [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ u : Q) :
    u ∈ bfsSubtree hGc r₀ u :=
  (mem_bfsSubtree hGc).mpr ⟨0, Nat.zero_le _, rfl⟩

private lemma bfsSubtree_root [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected) (r₀ : Q) :
    bfsSubtree hGc r₀ r₀ = Finset.univ := by
  ext v
  simp only [mem_bfsSubtree hGc, Finset.mem_univ, iff_true]
  refine ⟨bfsDist hGc r₀ v, le_rfl, (bfsDist_zero_iff hGc).mp ?_⟩
  have := bfsIter_dist hGc r₀ (bfsDist hGc r₀ v) v le_rfl
  omega

private lemma bfsDist_le_of_mem_bfsSubtree [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} (hv : v ∈ bfsSubtree hGc r₀ u) :
    bfsDist hGc r₀ u ≤ bfsDist hGc r₀ v := by
  obtain ⟨m, hm, heq⟩ := (mem_bfsSubtree hGc).mp hv
  have := bfsIter_dist hGc r₀ m v hm
  rw [heq] at this
  omega

private lemma bfsIter_eq_of_mem_bfsSubtree [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} (hv : v ∈ bfsSubtree hGc r₀ u) :
    (bfsParent hGc r₀)^[bfsDist hGc r₀ v - bfsDist hGc r₀ u] v = u := by
  obtain ⟨m, hm, heq⟩ := (mem_bfsSubtree hGc).mp hv
  have h1 := bfsIter_dist hGc r₀ m v hm
  rw [heq] at h1
  have hmeq : m = bfsDist hGc r₀ v - bfsDist hGc r₀ u := by omega
  rwa [← hmeq]

private lemma bfsSubtree_sub [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} (hvu : v ∈ bfsSubtree hGc r₀ u) :
    bfsSubtree hGc r₀ v ⊆ bfsSubtree hGc r₀ u := by
  intro w hwv
  obtain ⟨m₁, hm₁, heq₁⟩ := (mem_bfsSubtree hGc).mp hwv
  obtain ⟨m₂, hm₂, heq₂⟩ := (mem_bfsSubtree hGc).mp hvu
  have h1 := bfsIter_dist hGc r₀ m₁ w hm₁
  rw [heq₁] at h1
  refine (mem_bfsSubtree hGc).mpr ⟨m₂ + m₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, heq₁, heq₂]

private lemma bfsChild_dist [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u c : Q} (hc : c ∈ bfsChildren hGc r₀ u) :
    bfsDist hGc r₀ c = bfsDist hGc r₀ u + 1 := by
  obtain ⟨hc_ne, hpc⟩ := (mem_bfsChildren hGc).mp hc
  have := bfsDist_parent hGc hc_ne
  rw [hpc] at this
  omega

private lemma mem_bfsSubtree_iff [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} :
    v ∈ bfsSubtree hGc r₀ u ↔ v = u ∨ ∃ c ∈ bfsChildren hGc r₀ u, v ∈ bfsSubtree hGc r₀ c := by
  constructor
  · intro hv
    obtain ⟨m, hm, heq⟩ := (mem_bfsSubtree hGc).mp hv
    cases m with
    | zero => exact Or.inl heq
    | succ m' =>
        right
        have hm' : m' + 1 ≤ bfsDist hGc r₀ v := hm
        let c := (bfsParent hGc r₀)^[m'] v
        have h1 : bfsDist hGc r₀ c + m' = bfsDist hGc r₀ v := bfsIter_dist hGc r₀ m' v (by omega)
        have hc_ne : c ≠ r₀ := fun h ↦ by
          have := (bfsDist_zero_iff hGc).mpr h; omega
        have hpc : bfsParent hGc r₀ c = u := by
          simpa only [c, Function.iterate_succ_apply'] using heq
        exact ⟨c, (mem_bfsChildren hGc).mpr ⟨hc_ne, hpc⟩,
          (mem_bfsSubtree hGc).mpr ⟨m', by omega, rfl⟩⟩
  · rintro (hvu | ⟨c, hc, hvc⟩)
    · rw [hvu]; exact mem_bfsSubtree_self hGc r₀ u
    · obtain ⟨hc_ne, hpc⟩ := (mem_bfsChildren hGc).mp hc
      have hcu : c ∈ bfsSubtree hGc r₀ u :=
        (mem_bfsSubtree hGc).mpr ⟨1, by have := bfsDist_parent hGc hc_ne; omega,
          by simpa only [Function.iterate_one] using hpc⟩
      exact bfsSubtree_sub hGc hcu hvc

private lemma bfsChildren_disj [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u c₁ c₂ : Q} (hc₁ : c₁ ∈ bfsChildren hGc r₀ u) (hc₂ : c₂ ∈ bfsChildren hGc r₀ u)
    (hne : c₁ ≠ c₂) : Disjoint (bfsSubtree hGc r₀ c₁) (bfsSubtree hGc r₀ c₂) := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  have hd1 := bfsChild_dist hGc hc₁
  have hd2 := bfsChild_dist hGc hc₂
  have he1 := bfsIter_eq_of_mem_bfsSubtree hGc hv1
  have he2 := bfsIter_eq_of_mem_bfsSubtree hGc hv2
  rw [hd1] at he1; rw [hd2] at he2
  exact hne (he1.symm.trans he2)

private lemma not_mem_bfsChild_subtree [Fintype Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u c : Q} (hc : c ∈ bfsChildren hGc r₀ u) : u ∉ bfsSubtree hGc r₀ c := by
  intro hu
  have h1 := bfsDist_le_of_mem_bfsSubtree hGc hu
  have h2 := bfsChild_dist hGc hc
  omega

private noncomputable def bfsTreeSeg [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    (r₀ u v : Q) : Finset Q :=
  (Finset.range (bfsDist hGc r₀ v - bfsDist hGc r₀ u + 1)).image fun m ↦ (bfsParent hGc r₀)^[m] v

private lemma mem_bfsTreeSeg_right [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} : v ∈ bfsTreeSeg hGc r₀ u v :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

private lemma mem_bfsTreeSeg_left [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) {r₀ u v : Q} (hv : v ∈ bfsSubtree hGc r₀ u) :
    u ∈ bfsTreeSeg hGc r₀ u v :=
  Finset.mem_image.mpr ⟨bfsDist hGc r₀ v - bfsDist hGc r₀ u, Finset.mem_range.mpr (by omega),
    bfsIter_eq_of_mem_bfsSubtree hGc hv⟩

private lemma bfsTreeSeg_sub [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} (hv : v ∈ bfsSubtree hGc r₀ u) :
    bfsTreeSeg hGc r₀ u v ⊆ bfsSubtree hGc r₀ u := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hm
  have hdv := bfsDist_le_of_mem_bfsSubtree hGc hv
  have hiter := bfsIter_dist hGc r₀ m v (by omega)
  have hdu := bfsIter_eq_of_mem_bfsSubtree hGc hv
  refine (mem_bfsSubtree hGc).mpr ⟨bfsDist hGc r₀ v - bfsDist hGc r₀ u - m, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  have hsum : bfsDist hGc r₀ v - bfsDist hGc r₀ u - m + m = bfsDist hGc r₀ v - bfsDist hGc r₀ u :=
    by omega
  rw [hsum, hdu]

private lemma bfsTreeSeg_dist_le [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) {r₀ u v x : Q} (hv : v ∈ bfsSubtree hGc r₀ u)
    (hx : x ∈ bfsTreeSeg hGc r₀ u v) : bfsDist hGc r₀ x ≤ bfsDist hGc r₀ v := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hm
  have hdv := bfsDist_le_of_mem_bfsSubtree hGc hv
  have := bfsIter_dist hGc r₀ m v (by omega)
  omega

private lemma bfsTreeSeg_conn [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u v : Q} (hv : v ∈ bfsSubtree hGc r₀ u) :
    (Gc.induce (bfsTreeSeg hGc r₀ u v : Set Q)).Connected := by
  have hdv := bfsDist_le_of_mem_bfsSubtree hGc hv
  have haux : ∀ n : ℕ, n ≤ bfsDist hGc r₀ v →
      (Gc.induce (((Finset.range (n + 1)).image fun m ↦ (bfsParent hGc r₀)^[m] v : Finset Q) :
        Set Q)).Connected := by
    intro n
    induction n with
    | zero =>
        intro _
        have heq : (((Finset.range 1).image fun m ↦ (bfsParent hGc r₀)^[m] v : Finset Q) :
            Set Q) = {v} := by ext x; simp
        rw [heq]
        exact connected_induce_singleton v
    | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hiter := bfsIter_dist hGc r₀ n v (by omega)
        have hne : (bfsParent hGc r₀)^[n] v ≠ r₀ := fun h ↦ by
          have := (bfsDist_zero_iff hGc).mpr h; omega
        have hadj : Gc.Adj ((bfsParent hGc r₀)^[n + 1] v) ((bfsParent hGc r₀)^[n] v) := by
          rw [Function.iterate_succ_apply']
          exact bfsParent_adj hGc hne
        have heq : (((Finset.range (n + 2)).image fun m ↦ (bfsParent hGc r₀)^[m] v : Finset Q) :
            Set Q) =
            (((Finset.range (n + 1)).image fun m ↦ (bfsParent hGc r₀)^[m] v : Finset Q) : Set Q) ∪
            {(bfsParent hGc r₀)^[n + 1] v} := by
          ext x
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_union,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨m, hm, rfl⟩
            by_cases hm' : m < n + 1
            · exact Or.inl ⟨m, hm', rfl⟩
            · have heqm : m = n + 1 := by omega
              exact Or.inr (heqm ▸ rfl)
          · rintro (⟨m, hm, rfl⟩ | rfl)
            · exact ⟨m, by omega, rfl⟩
            · exact ⟨n + 1, by omega, rfl⟩
        rw [heq]
        exact connected_induce_union_of_adj hprev (connected_induce_singleton _)
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
          (Set.mem_singleton _) hadj.symm
  exact haux (bfsDist hGc r₀ v - bfsDist hGc r₀ u) (by omega)

private lemma bfsTreeSeg_step [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    {r₀ u c v : Q} (hc : c ∈ bfsChildren hGc r₀ u) (hvc : v ∈ bfsSubtree hGc r₀ c) :
    bfsTreeSeg hGc r₀ u v = insert u (bfsTreeSeg hGc r₀ c v) := by
  have hdc := bfsChild_dist hGc hc
  have hdv := bfsDist_le_of_mem_bfsSubtree hGc hvc
  have hvu : v ∈ bfsSubtree hGc r₀ u := (mem_bfsSubtree_iff hGc).mpr (Or.inr ⟨c, hc, hvc⟩)
  have hdiff : bfsDist hGc r₀ v - bfsDist hGc r₀ u = (bfsDist hGc r₀ v - bfsDist hGc r₀ c) + 1 :=
    by omega
  unfold bfsTreeSeg
  rw [hdiff, Finset.range_add_one, Finset.image_insert, ← hdiff,
    bfsIter_eq_of_mem_bfsSubtree hGc hvu]

private noncomputable def bfsWt [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) (r₀ : Q) (U : Finset Q) (u : Q) : ℕ :=
  #(bfsSubtree hGc r₀ u ∩ U)

private noncomputable def bfsHeavy [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) (r₀ : Q) (U : Finset Q) (u : Q) : Finset Q :=
  (bfsChildren hGc r₀ u).filter fun c ↦ 0 < bfsWt hGc r₀ U c

private lemma bfsWt_eq [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q} (hGc : Gc.Connected)
    (r₀ : Q) (U : Finset Q) (u : Q) :
    bfsWt hGc r₀ U u = (if u ∈ U then 1 else 0) +
      ∑ c ∈ bfsHeavy hGc r₀ U u, bfsWt hGc r₀ U c := by
  have hsub_eq : bfsSubtree hGc r₀ u =
      insert u ((bfsChildren hGc r₀ u).biUnion (bfsSubtree hGc r₀)) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    exact mem_bfsSubtree_iff hGc
  have hinter_eq : bfsSubtree hGc r₀ u ∩ U =
      ({u} ∩ U) ∪ (bfsChildren hGc r₀ u).biUnion (fun c ↦ bfsSubtree hGc r₀ c ∩ U) := by
    ext v
    simp only [hsub_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_singleton]
    tauto
  have hdisj_u : Disjoint ({u} ∩ U)
      ((bfsChildren hGc r₀ u).biUnion (fun c ↦ bfsSubtree hGc r₀ c ∩ U)) := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    have hv_eq : v = u := Finset.mem_singleton.mp (Finset.mem_inter.mp hv1).1
    subst hv_eq
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv2
    exact not_mem_bfsChild_subtree hGc hc (Finset.mem_inter.mp hvc).1
  have hpw_inter :
      ((bfsChildren hGc r₀ u : Set Q).PairwiseDisjoint fun c ↦ bfsSubtree hGc r₀ c ∩ U) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦
      (bfsChildren_disj hGc hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard_u : #({u} ∩ U) = if u ∈ U then 1 else 0 := by
    split_ifs with hu
    · have : ({u} ∩ U : Finset Q) = {u} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hu⟩⟩
      rw [this, Finset.card_singleton]
    · have : ({u} ∩ U : Finset Q) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩; exact hu hx
      rw [this, Finset.card_empty]
  have hsum_heavy : ∑ c ∈ bfsChildren hGc r₀ u, bfsWt hGc r₀ U c =
      ∑ c ∈ bfsHeavy hGc r₀ U u, bfsWt hGc r₀ U c := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot_h ↦ ?_
    have hle0 : ¬ 0 < bfsWt hGc r₀ U c := fun hpos ↦ hnot_h (Finset.mem_filter.mpr ⟨hc, hpos⟩)
    omega
  unfold bfsWt
  rw [hinter_eq, Finset.card_union_of_disjoint hdisj_u, hcard_u,
    Finset.card_biUnion hpw_inter]
  exact congrArg ((if u ∈ U then 1 else 0) + ·) hsum_heavy

private lemma bfs_exists_first_marked [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) {r₀ : Q} {U : Finset Q} {u : Q} (hpos : 0 < bfsWt hGc r₀ U u) :
    ∃ (z : Q) (S : Finset Q),
      z ∈ U ∧ u ∈ S ∧ S ⊆ bfsSubtree hGc r₀ u ∧
      (Gc.induce (S : Set Q)).Connected ∧
      z ∈ S ∧ (∀ y ∈ U, y ∈ S → y = z) := by
  have hne : (bfsSubtree hGc r₀ u ∩ U).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (bfsSubtree hGc r₀ u ∩ U) (bfsDist hGc r₀) hne
  have hzu : z ∈ bfsSubtree hGc r₀ u := (Finset.mem_inter.mp hz).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz).2
  refine ⟨z, bfsTreeSeg hGc r₀ u z, hzU, mem_bfsTreeSeg_left hGc hzu,
    bfsTreeSeg_sub hGc hzu, bfsTreeSeg_conn hGc hzu, mem_bfsTreeSeg_right hGc, fun y hyU hyS ↦ ?_⟩
  obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hyS
  rw [Finset.mem_range] at hm
  have hdu := bfsDist_le_of_mem_bfsSubtree hGc hzu
  have hiter := bfsIter_dist hGc r₀ m z (by omega)
  have hge : bfsDist hGc r₀ z ≤ bfsDist hGc r₀ y :=
    hmin y (Finset.mem_inter.mpr ⟨bfsTreeSeg_sub hGc hzu hyS, hyU⟩)
  rw [← heq] at hge
  have hm0 : m = 0 := by omega
  rw [hm0, Function.iterate_zero_apply] at heq
  exact heq.symm

private lemma bfs_exists_star_arm [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) {r₀ : Q} {U : Finset Q} {v c : Q}
    (hc : c ∈ bfsHeavy hGc r₀ U v) :
    ∃ (z : Q) (S : Finset Q),
      z ∈ U ∧ S ⊆ bfsSubtree hGc r₀ c ∧ Disjoint S U ∧
      (Gc.induce ((insert v S : Finset Q) : Set Q)).Connected ∧
      (∃ x ∈ insert v S, Gc.Adj x z) ∧ z ∈ bfsSubtree hGc r₀ c := by
  have hc_ch : c ∈ bfsChildren hGc r₀ v := (Finset.mem_filter.mp hc).1
  have hc_pos : 0 < bfsWt hGc r₀ U c := (Finset.mem_filter.mp hc).2
  have hne : (bfsSubtree hGc r₀ c ∩ U).Nonempty := Finset.card_pos.mp hc_pos
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (bfsSubtree hGc r₀ c ∩ U) (bfsDist hGc r₀) hne
  have hzc : z ∈ bfsSubtree hGc r₀ c := (Finset.mem_inter.mp hz).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz).2
  obtain ⟨hc_ne, hpc⟩ := (mem_bfsChildren hGc).mp hc_ch
  have hvc_adj : Gc.Adj v c := hpc ▸ bfsParent_adj hGc hc_ne
  by_cases hceq : z = c
  · refine ⟨z, ∅, hzU, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_, ?_, hzc⟩
    · have heq : ((insert v (∅ : Finset Q) : Finset Q) : Set Q) = {v} := by ext x; simp
      rw [heq]
      exact connected_induce_singleton (G := Gc) v
    · exact ⟨v, Finset.mem_insert_self _ _, hceq.symm ▸ hvc_adj⟩
  · have hlt : bfsDist hGc r₀ c < bfsDist hGc r₀ z := by
      have hle := bfsDist_le_of_mem_bfsSubtree hGc hzc
      by_contra hnot
      have hdeq : bfsDist hGc r₀ z = bfsDist hGc r₀ c := by omega
      have heq := bfsIter_eq_of_mem_bfsSubtree hGc hzc
      rw [hdeq, Nat.sub_self, Function.iterate_zero_apply] at heq
      exact hceq heq
    have hne_r0 : z ≠ r₀ := fun h ↦ by
      have := (bfsDist_zero_iff hGc).mpr h; omega
    have hdp := bfsDist_parent hGc hne_r0
    let p := bfsParent hGc r₀ z
    have hdp' : bfsDist hGc r₀ p + 1 = bfsDist hGc r₀ z := hdp
    have hp_sub : p ∈ bfsSubtree hGc r₀ c := by
      refine (mem_bfsSubtree hGc).mpr ⟨bfsDist hGc r₀ p - bfsDist hGc r₀ c, by omega, ?_⟩
      have h1 : (bfsDist hGc r₀ p - bfsDist hGc r₀ c) + 1 =
          bfsDist hGc r₀ z - bfsDist hGc r₀ c := by omega
      have h2 := bfsIter_eq_of_mem_bfsSubtree hGc hzc
      rw [← h1, Function.iterate_add_apply, Function.iterate_one] at h2
      exact h2
    let S := bfsTreeSeg hGc r₀ c p
    have hS_sub : S ⊆ bfsSubtree hGc r₀ c := bfsTreeSeg_sub hGc hp_sub
    have hS_disj : Disjoint S U := by
      refine Finset.disjoint_left.mpr fun x hxS hxU ↦ ?_
      have hdx : bfsDist hGc r₀ x ≤ bfsDist hGc r₀ p := bfsTreeSeg_dist_le hGc hp_sub hxS
      have hge := hmin x (Finset.mem_inter.mpr ⟨hS_sub hxS, hxU⟩)
      omega
    have hins_eq : ((insert v S : Finset Q) : Set Q) = {v} ∪ (S : Set Q) := by ext x; simp
    have hins_conn : (Gc.induce ((insert v S : Finset Q) : Set Q)).Connected := by
      rw [hins_eq]
      exact connected_induce_union_of_adj (connected_induce_singleton v)
        (bfsTreeSeg_conn hGc hp_sub) (Set.mem_singleton v)
        (Finset.mem_coe.mpr (mem_bfsTreeSeg_left hGc hp_sub)) hvc_adj
    refine ⟨z, S, hzU, hS_sub, hS_disj, hins_conn,
      ⟨p, Finset.mem_insert_of_mem (mem_bfsTreeSeg_right hGc), bfsParent_adj hGc hne_r0⟩, hzc⟩

private lemma bfs_exists_branching_descendant [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) (r₀ : Q) (U : Finset Q) :
    ∀ u : Q, 1 ≤ bfsWt hGc r₀ U u →
      ∃ v ∈ bfsSubtree hGc r₀ u,
        bfsWt hGc r₀ U v = bfsWt hGc r₀ U u ∧
        (∀ x ∈ bfsTreeSeg hGc r₀ u v, x ≠ v → x ∉ U) ∧
        (v ∈ U ∨ 2 ≤ #(bfsHeavy hGc r₀ U v)) := by
  have haux : ∀ M : ℕ, ∀ u : Q, Fintype.card Q - bfsDist hGc r₀ u ≤ M → 1 ≤ bfsWt hGc r₀ U u →
      ∃ v ∈ bfsSubtree hGc r₀ u,
        bfsWt hGc r₀ U v = bfsWt hGc r₀ U u ∧
        (∀ x ∈ bfsTreeSeg hGc r₀ u v, x ≠ v → x ∉ U) ∧
        (v ∈ U ∨ 2 ≤ #(bfsHeavy hGc r₀ U v)) := by
    intro M
    induction M with
    | zero =>
        intro u hM _
        have := bfsDist_lt_card hGc r₀ u
        omega
    | succ M ih =>
        intro u hM hwt
        by_cases hstop : u ∈ U ∨ 2 ≤ #(bfsHeavy hGc r₀ U u)
        · refine ⟨u, mem_bfsSubtree_self hGc r₀ u, rfl, fun x hx hne ↦ ?_, hstop⟩
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
          rw [Nat.sub_self, Finset.mem_range] at hm
          have hm0 : m = 0 := by omega
          subst hm0
          exact (hne rfl).elim
        · push Not at hstop
          obtain ⟨huU, hlt2⟩ := hstop
          have hweq := bfsWt_eq hGc r₀ U u
          simp only [huU, ↓reduceIte, zero_add] at hweq
          have hne_hc : (bfsHeavy hGc r₀ U u).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hweq
            omega
          have hcard1 : #(bfsHeavy hGc r₀ U u) = 1 := by
            have := Finset.card_pos.mpr hne_hc; omega
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
          have hc_mem : c ∈ bfsHeavy hGc r₀ U u := hc_eq ▸ Finset.mem_singleton_self c
          have hc_ch : c ∈ bfsChildren hGc r₀ u := (Finset.mem_filter.mp hc_mem).1
          have hwtc : bfsWt hGc r₀ U c = bfsWt hGc r₀ U u := by
            rw [hc_eq, Finset.sum_singleton] at hweq
            exact hweq.symm
          have hdc := bfsChild_dist hGc hc_ch
          have hltc := bfsDist_lt_card hGc r₀ c
          obtain ⟨v, hvc, hwtv, hseg, hbr⟩ := ih c (by omega) (by omega)
          have hvu : v ∈ bfsSubtree hGc r₀ u :=
            (mem_bfsSubtree_iff hGc).mpr (Or.inr ⟨c, hc_ch, hvc⟩)
          refine ⟨v, hvu, hwtv.trans hwtc, fun x hx hne ↦ ?_, hbr⟩
          rw [bfsTreeSeg_step hGc hc_ch hvc] at hx
          rcases Finset.mem_insert.mp hx with rfl | hxc
          · exact huU
          · exact hseg x hxc hne
  exact fun u hwt ↦ haux (Fintype.card Q) u (Nat.sub_le _ _) hwt

private lemma bfs_heavy_or_chain_ind [Fintype Q] [DecidableEq Q] {Gc : SimpleGraph Q}
    (hGc : Gc.Connected) (r₀ : Q) (U : Finset Q) {t : ℕ} (ht : 2 ≤ t) :
    ∀ (k' : ℕ) (hk' : 1 ≤ k'), ∀ u : Q, t ^ k' < bfsWt hGc r₀ U u →
      (∃ v : Q, t ≤ #(bfsHeavy hGc r₀ U v)) ∨
      (∃ (z : Fin k' → Q) (Cq : Fin k' → Finset Q),
        (∀ m, z m ∈ U) ∧
        Function.Injective z ∧
        (Pairwise fun m₁ m₂ : Fin k' ↦ Disjoint (Cq m₁) (Cq m₂)) ∧
        (∀ m, Cq m ⊆ bfsSubtree hGc r₀ u) ∧
        (u ∈ Cq ⟨0, by omega⟩) ∧
        (∀ m, (Gc.induce (Cq m : Set Q)).Connected) ∧
        (∀ m, z m ∈ Cq m) ∧
        (∀ m, ∀ y ∈ U, y ∈ Cq m → y = z m) ∧
        (∀ (m : Fin k') (hm : m.1 + 1 < k'),
          ∃ x ∈ Cq m, ∃ y ∈ Cq ⟨m.1 + 1, hm⟩, Gc.Adj x y)) := by
  intro k'
  induction k' with
  | zero => intro h; omega
  | succ k' ih =>
      intro _ u hwt
      by_cases hk0 : k' = 0
      · subst hk0
        right
        have hpos : 0 < bfsWt hGc r₀ U u := lt_of_le_of_lt (Nat.zero_le _) hwt
        obtain ⟨z, S, hzU, huS, hSsub, hSconn, hzS, huniq⟩ :=
          bfs_exists_first_marked hGc hpos
        refine ⟨fun _ ↦ z, fun _ ↦ S, fun _ ↦ hzU,
          fun m₁ m₂ _ ↦ Fin.ext (by omega),
          fun m₁ m₂ hne ↦ (hne (Fin.ext (by omega))).elim,
          fun _ ↦ hSsub, huS, fun _ ↦ hSconn, fun _ ↦ hzS,
          fun _ y hyU hyS ↦ huniq y hyU hyS, fun m hm ↦ by omega⟩
      · have hk1 : 1 ≤ k' := by omega
        have hwt_pos : 1 ≤ bfsWt hGc r₀ U u := by
          have : 1 ≤ t ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
          omega
        obtain ⟨v, hvu, hwtv, hseg_avoid, hv_br⟩ :=
          bfs_exists_branching_descendant hGc r₀ U u hwt_pos
        by_cases hheavy : t ≤ #(bfsHeavy hGc r₀ U v)
        · exact Or.inl ⟨v, hheavy⟩
        · push Not at hheavy
          have hex_c1 : ∃ c₁ ∈ bfsHeavy hGc r₀ U v, t ^ k' < bfsWt hGc r₀ U c₁ := by
            by_contra hall
            push Not at hall
            have hweq := bfsWt_eq hGc r₀ U v
            have hsum_le : ∑ c ∈ bfsHeavy hGc r₀ U v, bfsWt hGc r₀ U c ≤
                #(bfsHeavy hGc r₀ U v) * t ^ k' := by
              calc ∑ c ∈ bfsHeavy hGc r₀ U v, bfsWt hGc r₀ U c
                  ≤ ∑ _c ∈ bfsHeavy hGc r₀ U v, t ^ k' := Finset.sum_le_sum hall
                _ = #(bfsHeavy hGc r₀ U v) * t ^ k' := by simp
            have hcard_le : #(bfsHeavy hGc r₀ U v) ≤ t - 1 := by omega
            have hmul_le : #(bfsHeavy hGc r₀ U v) * t ^ k' ≤ (t - 1) * t ^ k' :=
              Nat.mul_le_mul_right _ hcard_le
            have hpow : t ^ (k' + 1) = (t - 1) * t ^ k' + t ^ k' := by
              rw [pow_succ']
              cases t with
              | zero => omega
              | succ t' => simp [add_mul]
            have hpow_ge : 2 ≤ t ^ k' := by
              calc 2 ≤ t := ht
                _ = t ^ 1 := (pow_one t).symm
                _ ≤ t ^ k' := Nat.pow_le_pow_right (by omega) hk1
            have hite : (if v ∈ U then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
          obtain ⟨c₁, hc₁_h, hwtc₁⟩ := hex_c1
          have hc₁_ch : c₁ ∈ bfsChildren hGc r₀ v := (Finset.mem_filter.mp hc₁_h).1
          have hvc₁_adj : Gc.Adj v c₁ := by
            obtain ⟨hc₁_ne, hpc₁⟩ := (mem_bfsChildren hGc).mp hc₁_ch
            exact hpc₁ ▸ bfsParent_adj hGc hc₁_ne
          rcases ih hk1 c₁ hwtc₁ with hstar | ⟨z', Cq', hz'U, hz'_inj, hCq'_disj, hCq'_sub,
              hc₁_mem, hCq'_conn, hCq'_in, hCq'_uniq, hCq'_adj⟩
          · exact Or.inl hstar
          · right
            have hC0_ex : ∃ (z₀ : Q) (C₀ : Finset Q),
                z₀ ∈ U ∧ u ∈ C₀ ∧ v ∈ C₀ ∧ C₀ ⊆ bfsSubtree hGc r₀ u ∧
                Disjoint C₀ (bfsSubtree hGc r₀ c₁) ∧
                (Gc.induce (C₀ : Set Q)).Connected ∧
                z₀ ∈ C₀ ∧ (∀ y ∈ U, y ∈ C₀ → y = z₀) := by
              have hseg_disj_c1 : Disjoint (bfsTreeSeg hGc r₀ u v) (bfsSubtree hGc r₀ c₁) := by
                refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
                have h1 := bfsTreeSeg_dist_le hGc hvu hx1
                have h2 := bfsDist_le_of_mem_bfsSubtree hGc hx2
                have h3 := bfsChild_dist hGc hc₁_ch
                omega
              by_cases hvU : v ∈ U
              · refine ⟨v, bfsTreeSeg hGc r₀ u v, hvU, mem_bfsTreeSeg_left hGc hvu,
                  mem_bfsTreeSeg_right hGc, bfsTreeSeg_sub hGc hvu, hseg_disj_c1,
                  bfsTreeSeg_conn hGc hvu, mem_bfsTreeSeg_right hGc, fun y hyU hy ↦ ?_⟩
                by_contra hne
                exact hseg_avoid y hy hne hyU
              · have hv2 : 2 ≤ #(bfsHeavy hGc r₀ U v) := by
                  rcases hv_br with h | h
                  · exact (hvU h).elim
                  · exact h
                have hex_c2 : ∃ c₂ ∈ bfsHeavy hGc r₀ U v, c₂ ≠ c₁ := by
                  have hne_sdiff : ((bfsHeavy hGc r₀ U v).erase c₁).Nonempty := by
                    have := Finset.card_erase_of_mem hc₁_h
                    exact Finset.card_pos.mp (by omega)
                  obtain ⟨c₂, hc₂⟩ := hne_sdiff
                  exact ⟨c₂, Finset.mem_of_mem_erase hc₂, Finset.ne_of_mem_erase hc₂⟩
                obtain ⟨c₂, hc₂_h, hc₂_ne⟩ := hex_c2
                have hc₂_ch : c₂ ∈ bfsChildren hGc r₀ v := (Finset.mem_filter.mp hc₂_h).1
                have hvc₂_adj : Gc.Adj v c₂ := by
                  obtain ⟨hne2, hp2⟩ := (mem_bfsChildren hGc).mp hc₂_ch
                  exact hp2 ▸ bfsParent_adj hGc hne2
                obtain ⟨z₀, S₂, hz₀U, hc₂_S₂, hS₂_sub, hS₂_conn, hz₀_S₂, hS₂_uniq⟩ :=
                  bfs_exists_first_marked hGc (Finset.mem_filter.mp hc₂_h).2
                have hS₂_u : S₂ ⊆ bfsSubtree hGc r₀ u :=
                  (hS₂_sub.trans (bfsSubtree_sub hGc ((mem_bfsSubtree_iff hGc).mpr
                    (Or.inr ⟨c₂, hc₂_ch, mem_bfsSubtree_self hGc r₀ c₂⟩)))).trans
                    (bfsSubtree_sub hGc hvu)
                have hS₂_disj_c1 : Disjoint S₂ (bfsSubtree hGc r₀ c₁) :=
                  (bfsChildren_disj hGc hc₂_ch hc₁_ch hc₂_ne).mono_left hS₂_sub
                have hC0_conn : (Gc.induce ((bfsTreeSeg hGc r₀ u v ∪ S₂ : Finset Q) :
                    Set Q)).Connected := by
                  rw [Finset.coe_union]
                  exact connected_induce_union_of_adj (bfsTreeSeg_conn hGc hvu) hS₂_conn
                    (Finset.mem_coe.mpr (mem_bfsTreeSeg_right hGc))
                    (Finset.mem_coe.mpr hc₂_S₂) hvc₂_adj
                refine ⟨z₀, bfsTreeSeg hGc r₀ u v ∪ S₂, hz₀U,
                  Finset.mem_union_left _ (mem_bfsTreeSeg_left hGc hvu),
                  Finset.mem_union_left _ (mem_bfsTreeSeg_right hGc),
                  Finset.union_subset (bfsTreeSeg_sub hGc hvu) hS₂_u,
                  Finset.disjoint_union_left.mpr ⟨hseg_disj_c1, hS₂_disj_c1⟩,
                  hC0_conn, Finset.mem_union_right _ hz₀_S₂, fun y hyU hy ↦ ?_⟩
                rcases Finset.mem_union.mp hy with hy1 | hy2
                · by_cases hyqv : y = v
                  · exact (hvU (hyqv ▸ hyU)).elim
                  · exact (hseg_avoid y hy1 hyqv hyU).elim
                · exact hS₂_uniq y hyU hy2
            obtain ⟨z₀, C₀, hz₀U, huC₀, hvC₀, hC₀_sub, hC₀_disj, hC₀_conn, hz₀_C₀, hC₀_uniq⟩ :=
              hC0_ex
            have hsc₁_u : bfsSubtree hGc r₀ c₁ ⊆ bfsSubtree hGc r₀ u :=
              (bfsSubtree_sub hGc ((mem_bfsSubtree_iff hGc).mpr
                (Or.inr ⟨c₁, hc₁_ch, mem_bfsSubtree_self hGc r₀ c₁⟩))).trans
                (bfsSubtree_sub hGc hvu)
            let z : Fin (k' + 1) → Q := fun m ↦
              if hm : m.1 = 0 then z₀ else z' ⟨m.1 - 1, by omega⟩
            let Cq : Fin (k' + 1) → Finset Q := fun m ↦
              if hm : m.1 = 0 then C₀ else Cq' ⟨m.1 - 1, by omega⟩
            refine ⟨z, Cq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro m; dsimp only [z]; split_ifs; exacts [hz₀U, hz'U _]
            · intro m₁ m₂ heq
              dsimp only [z] at heq
              by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
              · exact Fin.ext (by omega)
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact (Finset.disjoint_left.mp hC₀_disj hz₀_C₀
                  (hCq'_sub _ (heq ▸ hCq'_in _))).elim
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact (Finset.disjoint_left.mp hC₀_disj hz₀_C₀
                  (hCq'_sub _ (heq.symm ▸ hCq'_in _))).elim
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hsub := hz'_inj heq
                exact Fin.ext (by have := congrArg Fin.val hsub; dsimp only at this; omega)
            · intro m₁ m₂ hne
              dsimp only [Cq]
              by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
              · exact (hne (Fin.ext (by omega))).elim
              · simp only [h1, h2, ↓reduceDIte]; exact hC₀_disj.mono_right (hCq'_sub _)
              · simp only [h1, h2, ↓reduceDIte]; exact (hC₀_disj.mono_right (hCq'_sub _)).symm
              · simp only [h1, h2, ↓reduceDIte]
                exact hCq'_disj (fun h ↦ hne (Fin.ext (by
                  have := congrArg Fin.val h; dsimp only at this; omega)))
            · intro m; dsimp only [Cq]; split_ifs
              · exact hC₀_sub
              · exact (hCq'_sub _).trans hsc₁_u
            · simpa only [Cq, ↓reduceDIte] using huC₀
            · intro m
              dsimp only [Cq]
              by_cases hm : m.1 = 0
              · rw [dite_eq_left hm]; exact hC₀_conn
              · rw [dite_eq_right hm]; exact hCq'_conn _
            · intro m; dsimp only [z, Cq]; split_ifs; exacts [hz₀_C₀, hCq'_in _]
            · intro m y hyU hy
              dsimp only [z, Cq] at hy ⊢
              split_ifs with hm
              · simp only [hm, ↓reduceDIte] at hy; exact hC₀_uniq y hyU hy
              · simp only [hm, ↓reduceDIte] at hy; exact hCq'_uniq _ y hyU hy
            · intro m hm
              dsimp only [Cq]
              by_cases h0 : m.1 = 0
              · simp only [h0, ↓reduceDIte]
                have h01 : ¬ (0 + 1 = 0) := by omega
                simp only [h01, ↓reduceDIte]
                exact ⟨v, hvC₀, c₁, hc₁_mem, hvc₁_adj⟩
              · have h1 : ¬ (m.1 + 1 = 0) := by omega
                simp only [h0, h1, ↓reduceDIte]
                obtain ⟨x, hx, y, hy, hxy⟩ :=
                  hCq'_adj ⟨m.1 - 1, by omega⟩ (by dsimp only; omega)
                have hidx : (⟨m.1 - 1 + 1, by omega⟩ : Fin k') = ⟨m.1 + 1 - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                exact ⟨x, hx, y, hidx ▸ hy, hxy⟩

end BFSTree

/-! ### Section 3: Star-or-Chain Dichotomy in a Connected Graph -/

section StarOrChain

/-- **Star-or-Chain Dichotomy**: in any finite connected graph `G` containing `R > t ^ k` pairwise
disjoint nonempty connected vertex subsets `I i` (`2 ≤ t`, `1 ≤ k`), there exists either:
* a connected `t`-star `K` disjoint from and adjacent to `t` distinct subsets `I (a s)`, or
* a `k`-chain of pairwise disjoint connected subsets `B m` containing `I (b m)`, disjoint from all
  `I i'` (`i' ≠ b m`), with consecutive blocks `B m` and `B (m + 1)` adjacent in `G`. -/
theorem exists_star_or_chain_in_connected_graph {W : Type*} [Finite W]
    {G : SimpleGraph W} (hG : G.Connected)
    {R t k : ℕ} (I : Fin R → Finset W)
    (hI_ne : ∀ i, (I i).Nonempty)
    (hI_conn : ∀ i, (G.induce (I i : Set W)).Connected)
    (hI_disj : Pairwise fun i₁ i₂ ↦ Disjoint (I i₁) (I i₂))
    (ht : 2 ≤ t) (hk : 1 ≤ k) (hR : t ^ k < R) :
    (∃ (a : Fin t → Fin R) (K : Finset W),
      Function.Injective a ∧
      K.Nonempty ∧
      (G.induce (K : Set W)).Connected ∧
      (∀ s : Fin t, Disjoint K (I (a s))) ∧
      (∀ s : Fin t, ∃ u ∈ K, ∃ v ∈ I (a s), G.Adj u v)) ∨
    (∃ (b : Fin k → Fin R) (B : Fin k → Finset W),
      Function.Injective b ∧
      (Pairwise fun m₁ m₂ : Fin k ↦ Disjoint (B m₁) (B m₂)) ∧
      (∀ m : Fin k, (G.induce (B m : Set W)).Connected) ∧
      (∀ m : Fin k, I (b m) ⊆ B m) ∧
      (∀ m : Fin k, ∀ i' : Fin R, i' ≠ b m → Disjoint (B m) (I i')) ∧
      (∀ (m : Fin k) (hm : m.1 + 1 < k),
        ∃ u ∈ B m, ∃ v ∈ B ⟨m.1 + 1, hm⟩, G.Adj u v)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hR
  let QVert := Fin R ⊕ {w : W // ∀ i : Fin R, w ∉ I i}
  let proj : W → QVert := fun w ↦
    if h : ∃ i : Fin R, w ∈ I i then Sum.inl h.choose
    else Sum.inr ⟨w, fun i hi ↦ h ⟨i, hi⟩⟩
  let fiber : QVert → Finset W := fun q ↦
    match q with
    | Sum.inl i => I i
    | Sum.inr y => {y.1}
  have hmem_fiber_iff : ∀ {w : W} {q : QVert}, w ∈ fiber q ↔ proj w = q := by
    intro w q
    cases q with
    | inl i =>
        dsimp only [fiber, proj]
        constructor
        · intro hw
          have hex : ∃ j : Fin R, w ∈ I j := ⟨i, hw⟩
          simp only [hex, ↓reduceDIte]
          congr 1
          by_contra hne
          exact Finset.disjoint_left.mp (hI_disj hne) hex.choose_spec hw
        · intro heq
          by_cases hex : ∃ j : Fin R, w ∈ I j
          · simp only [hex, ↓reduceDIte] at heq
            exact (Sum.inl.inj heq) ▸ hex.choose_spec
          · simp only [hex, ↓reduceDIte] at heq
            exact (Sum.inr_ne_inl heq).elim
    | inr y =>
        dsimp only [fiber, proj]
        rw [Finset.mem_singleton]
        constructor
        · intro hw; subst hw
          have hno : ¬ ∃ j : Fin R, y.1 ∈ I j := fun ⟨j, hj⟩ ↦ y.2 j hj
          simp only [hno, ↓reduceDIte]
        · intro heq
          by_cases hex : ∃ j : Fin R, w ∈ I j
          · simp only [hex, ↓reduceDIte] at heq
            exact (Sum.inl_ne_inr heq).elim
          · simp only [hex, ↓reduceDIte] at heq
            exact congrArg Subtype.val (Sum.inr.inj heq)
  have hfiber_ne : ∀ q : QVert, (fiber q).Nonempty := fun q ↦ by
    cases q with
    | inl i => exact hI_ne i
    | inr y => exact Finset.singleton_nonempty y.1
  have hfiber_conn : ∀ q : QVert, (G.induce (fiber q : Set W)).Connected := fun q ↦ by
    cases q with
    | inl i => exact hI_conn i
    | inr y =>
        change (G.induce (({y.1} : Finset W) : Set W)).Connected
        rw [Finset.coe_singleton]
        exact connected_induce_singleton y.1
  let uncontract : Finset QVert → Finset W := fun S ↦ S.biUnion fiber
  have hmem_uncontract : ∀ {S : Finset QVert} {w : W}, w ∈ uncontract S ↔ proj w ∈ S := by
    intro S w
    simp only [uncontract, Finset.mem_biUnion]
    exact ⟨fun ⟨q, hqS, hwf⟩ ↦ (hmem_fiber_iff.mp hwf) ▸ hqS,
      fun hpS ↦ ⟨proj w, hpS, hmem_fiber_iff.mpr rfl⟩⟩
  have huncontract_disj : ∀ {S₁ S₂ : Finset QVert},
      Disjoint S₁ S₂ → Disjoint (uncontract S₁) (uncontract S₂) := fun hd ↦
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      Finset.disjoint_left.mp hd (hmem_uncontract.mp hw1) (hmem_uncontract.mp hw2)
  let Gc : SimpleGraph QVert :=
    { Adj := fun q₁ q₂ ↦ q₁ ≠ q₂ ∧ ∃ u ∈ fiber q₁, ∃ v ∈ fiber q₂, G.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hGc_conn : Gc.Connected := by
    have hwalk : ∀ {a b : W}, G.Walk a b → Gc.Reachable (proj a) (proj b) := by
      intro a b p
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
          by_cases hpeq : proj a = proj b
          · rwa [hpeq]
          · have hadj : Gc.Adj (proj a) (proj b) :=
              ⟨hpeq, a, hmem_fiber_iff.mpr rfl, b, hmem_fiber_iff.mpr rfl, hab⟩
            exact hadj.reachable.trans ih
    refine (connected_iff _).mpr ⟨fun q₁ q₂ ↦ ?_, ⟨Sum.inl ⟨0, hR_pos⟩⟩⟩
    obtain ⟨u, hu⟩ := hfiber_ne q₁
    obtain ⟨v, hv⟩ := hfiber_ne q₂
    obtain ⟨p⟩ := hG.preconnected u v
    have hp := hwalk p
    rwa [hmem_fiber_iff.mp hu, hmem_fiber_iff.mp hv] at hp
  have huncontract_conn : ∀ {S : Finset QVert},
      (Gc.induce (S : Set QVert)).Connected →
      (G.induce (uncontract S : Set W)).Connected := by
    intro S hSconn
    obtain ⟨⟨q₀, hq₀⟩⟩ := hSconn.nonempty
    obtain ⟨w₀, hw₀⟩ := hfiber_ne q₀
    have hw₀U : w₀ ∈ uncontract S := hmem_uncontract.mpr ((hmem_fiber_iff.mp hw₀).symm ▸ hq₀)
    have hreach_fiber : ∀ {q : QVert} (hq : q ∈ S) {x y : W}
        (hx : x ∈ fiber q) (hy : y ∈ fiber q),
        (G.induce (uncontract S : Set W)).Reachable
          ⟨x, hmem_uncontract.mpr ((hmem_fiber_iff.mp hx).symm ▸ hq)⟩
          ⟨y, hmem_uncontract.mpr ((hmem_fiber_iff.mp hy).symm ▸ hq)⟩ := by
      intro q hq x y hx hy
      let ι : G.induce (fiber q : Set W) →g G.induce (uncontract S : Set W) :=
        { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hq, z.2⟩)⟩
          map_rel' := fun h ↦ h }
      exact ((hfiber_conn q).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map ι
    refine (connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨w₀, hw₀U⟩⟩⟩
    obtain ⟨p⟩ := hSconn.preconnected
      ⟨proj u, hmem_uncontract.mp hu⟩ ⟨proj v, hmem_uncontract.mp hv⟩
    have hwalk : ∀ {a b : ↥(S : Set QVert)} (w : (Gc.induce (S : Set QVert)).Walk a b),
        ∀ {x y : W} (hx : x ∈ fiber a.1) (hy : y ∈ fiber b.1),
        (G.induce (uncontract S : Set W)).Reachable
          ⟨x, hmem_uncontract.mpr ((hmem_fiber_iff.mp hx).symm ▸ a.2)⟩
          ⟨y, hmem_uncontract.mpr ((hmem_fiber_iff.mp hy).symm ▸ b.2)⟩ := by
      intro a b w
      induction w with
      | @nil a => intro x y hx hy; exact hreach_fiber a.2 hx hy
      | @cons a b c hab _ ih =>
          intro x y hx hy
          obtain ⟨-, u₁, hu₁, v₁, hv₁, huv⟩ := hab
          have h1 := hreach_fiber a.2 hx hu₁
          have h2 : (G.induce (uncontract S : Set W)).Adj
              ⟨u₁, hmem_uncontract.mpr ((hmem_fiber_iff.mp hu₁).symm ▸ a.2)⟩
              ⟨v₁, hmem_uncontract.mpr ((hmem_fiber_iff.mp hv₁).symm ▸ b.2)⟩ := huv
          exact (h1.trans h2.reachable).trans (ih hv₁ hy)
    exact hwalk p (hmem_fiber_iff.mpr rfl) (hmem_fiber_iff.mpr rfl)
  let r₀ : QVert := Sum.inl ⟨0, hR_pos⟩
  let U : Finset QVert := Finset.univ.image Sum.inl
  have hwt_r0 : bfsWt hGc_conn r₀ U r₀ = R := by
    unfold bfsWt
    rw [bfsSubtree_root hGc_conn r₀, Finset.univ_inter,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  rcases bfs_heavy_or_chain_ind hGc_conn r₀ U ht k hk r₀ (hwt_r0.symm ▸ hR) with
      ⟨v, htv⟩ | ⟨z, Cq, hzU, hz_inj, hCq_disj, -, -, hCq_conn, hCq_in, hCq_uniq, hCq_adj⟩
  · -- Build a `t`-star from `t` heavy children of `v`.
    left
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq htv
    let eT : T ≃ Fin t := T.equivFinOfCardEq hTcard
    let cOf : Fin t → QVert := fun s ↦ (eT.symm s).1
    have hcOf_inj : Function.Injective cOf := Subtype.val_injective.comp eT.symm.injective
    have hc_heavy : ∀ s : Fin t, cOf s ∈ bfsHeavy hGc_conn r₀ U v :=
      fun s ↦ hTsub (eT.symm s).2
    choose zArm arm hzArm_U harm_sub harm_disj harm_conn harm_adj harm_mem using
      fun s : Fin t ↦ bfs_exists_star_arm hGc_conn (hc_heavy s)
    have ha_ex : ∀ s : Fin t, ∃ i : Fin R, Sum.inl i = zArm s := fun s ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hzArm_U s)
      exact ⟨i, hi⟩
    choose a ha using ha_ex
    have ha_inj : Function.Injective a := by
      intro s₁ s₂ heq
      by_contra hne
      have hd := bfsChildren_disj hGc_conn
        (Finset.mem_filter.mp (hc_heavy s₁)).1 (Finset.mem_filter.mp (hc_heavy s₂)).1
        (hcOf_inj.ne hne)
      have hz_eq : zArm s₁ = zArm s₂ := (ha s₁).symm.trans (congrArg Sum.inl heq |>.trans (ha s₂))
      exact Finset.disjoint_left.mp hd (harm_mem s₁) (hz_eq ▸ harm_mem s₂)
    let Kc : Finset QVert := insert v (Finset.univ.biUnion arm)
    have hKc_conn : (Gc.induce (Kc : Set QVert)).Connected := by
      have haux : ∀ s : Finset (Fin t),
          (Gc.induce ((insert v (s.biUnion arm) : Finset QVert) : Set QVert)).Connected := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            have heq : ((insert v ((∅ : Finset (Fin t)).biUnion arm) : Finset QVert) :
                Set QVert) = {v} := by ext x; simp
            rw [heq]
            exact connected_induce_singleton (G := Gc) v
        | @insert s₀ s hs ih =>
            have heq : ((insert v ((insert s₀ s).biUnion arm) : Finset QVert) : Set QVert) =
                ((insert v (s.biUnion arm) : Finset QVert) : Set QVert) ∪
                ((insert v (arm s₀) : Finset QVert) : Set QVert) := by
              ext x
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
                Finset.mem_biUnion, Finset.mem_insert, Set.mem_union]
              constructor
              · rintro (rfl | ⟨a, rfl | ha, hxa⟩)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr (Or.inr hxa)
                · exact Or.inl (Or.inr ⟨a, ha, hxa⟩)
              · rintro ((rfl | ⟨a, ha, hxa⟩) | rfl | hxa)
                · exact Or.inl rfl
                · exact Or.inr ⟨a, Or.inr ha, hxa⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨s₀, Or.inl rfl, hxa⟩
            rw [heq]
            exact connected_induce_union_of_inter_nonempty ih (harm_conn s₀)
              ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
                Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      exact haux Finset.univ
    refine ⟨a, uncontract Kc, ha_inj, ?_, huncontract_conn hKc_conn, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hfiber_ne v
      exact ⟨w, hmem_uncontract.mpr ((hmem_fiber_iff.mp hw).symm ▸ Finset.mem_insert_self _ _)⟩
    · intro s
      refine Finset.disjoint_left.mpr fun w hwK hwI ↦ ?_
      have hpw : proj w = zArm s :=
        (hmem_fiber_iff (q := Sum.inl (a s)) |>.mp hwI).trans (ha s)
      have hmem : zArm s ∈ Kc := hpw ▸ hmem_uncontract.mp hwK
      rcases Finset.mem_insert.mp hmem with hveq | hbi
      · have h1 := bfsDist_le_of_mem_bfsSubtree hGc_conn (harm_mem s)
        have h2 := bfsChild_dist hGc_conn (Finset.mem_filter.mp (hc_heavy s)).1
        rw [hveq] at h1
        omega
      · obtain ⟨s', -, hs'⟩ := Finset.mem_biUnion.mp hbi
        exact Finset.disjoint_left.mp (harm_disj s') hs' (hzArm_U s)
    · intro s
      obtain ⟨x, hx, hadj⟩ := harm_adj s
      have hxKc : x ∈ Kc := by
        rcases Finset.mem_insert.mp hx with rfl | hxarm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hxarm⟩)
      obtain ⟨-, u, hu, w, hw, huv⟩ := hadj
      rw [← ha s] at hw
      exact ⟨u, hmem_uncontract.mpr ((hmem_fiber_iff.mp hu).symm ▸ hxKc), w, hw, huv⟩
  · -- Uncontract the `k`-chain in `Gc` into `G`.
    right
    have hb_ex : ∀ m : Fin k, ∃ i : Fin R, Sum.inl i = z m := fun m ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hzU m)
      exact ⟨i, hi⟩
    choose b hb using hb_ex
    refine ⟨b, fun m ↦ uncontract (Cq m),
      fun m₁ m₂ h ↦ hz_inj ((hb m₁).symm.trans ((congrArg Sum.inl h).trans (hb m₂))),
      fun m₁ m₂ hne ↦ huncontract_disj (hCq_disj hne),
      fun m ↦ huncontract_conn (hCq_conn m),
      fun m w hw ↦ hmem_uncontract.mpr
        (((hmem_fiber_iff (q := Sum.inl (b m)) |>.mp hw).trans (hb m)).symm ▸ hCq_in m),
      fun m i' hne ↦ Finset.disjoint_left.mpr fun w hwB hwI ↦ by
        have hmem_i' : Sum.inl i' ∈ Cq m :=
          (hmem_fiber_iff (q := Sum.inl i') |>.mp hwI) ▸ hmem_uncontract.mp hwB
        have heq := hCq_uniq m (Sum.inl i')
          (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩) hmem_i'
        exact hne (Sum.inl.inj (heq.trans (hb m).symm)),
      fun m hm ↦ ?_⟩
    obtain ⟨x, hx, y, hy, -, u, hu, v, hv, huv⟩ := hCq_adj m hm
    exact ⟨u, hmem_uncontract.mpr ((hmem_fiber_iff.mp hu).symm ▸ hx),
      v, hmem_uncontract.mpr ((hmem_fiber_iff.mp hv).symm ▸ hy), huv⟩

end StarOrChain

end GridComb

end Papers.arxiv_2407_07051.ExcludedGrid
