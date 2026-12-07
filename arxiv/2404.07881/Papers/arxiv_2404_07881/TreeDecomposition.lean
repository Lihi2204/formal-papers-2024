module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.AsymptoticNormality

/-!
# Branch Decomposition of Rooted Trees

Provides the branch decomposition on unlabeled rooted trees needed for the Hermite classification
(`lem:Ztau-hermite`):

- Quotient-level grafting `graftOneBranchFamily` and `graftOneBranchMultiset`.
- Branch decomposition `RootedTree.branches : RootedTree → Multiset OneBranchTree` and bijectivity
  (`graftOneBranchMultiset_branches`, `branches_graftOneBranchMultiset`).
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Multiset and Subgraph Helpers -/

theorem edgesIn_map_equiv {V W : Type*}
    (e : V ≃ W) {S : Finset V} {T : Finset W} (hST : ∀ v, v ∈ S ↔ e v ∈ T)
    (M : Multiset (Sym2 V)) :
    (edgesIn S M).map (Sym2.map e) = edgesIn T (M.map (Sym2.map e)) := by
  classical
  ext y
  have hy : y = Sym2.map e (y.map e.symm) := by
    induction y using Sym2.ind with | _ a b => simp
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  rw [Multiset.count_map_eq_count' _ _ hinj]
  by_cases hS : ∀ v ∈ y.map e.symm, v ∈ S
  · have hT : ∀ w ∈ Sym2.map e (y.map e.symm), w ∈ T := fun w hw ↦ by
      obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
      exact (hST v).mp (hS v hv)
    rw [count_edgesIn_of_mem hS, count_edgesIn_of_mem hT, Multiset.count_map_eq_count' _ _ hinj]
  · have hnotT : ¬ ∀ w ∈ Sym2.map e (y.map e.symm), w ∈ T := by
      intro hT
      exact hS fun v hv ↦ (hST v).mpr (hT (e v) (sym2_mem_map_of_mem hv))
    have hc1 : (edgesIn S M).count (y.map e.symm) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ hS (mem_edgesIn_iff.mp hm).2
    have hc2 : (edgesIn T (M.map (Sym2.map e))).count (Sym2.map e (y.map e.symm)) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ hnotT (mem_edgesIn_iff.mp hm).2
    rw [hc1, hc2]

theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (g : α → β)
    (f : ι → Multiset α) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Multiset.map_add, ih, Finset.sum_insert hi]

theorem multiset_count_finset_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

/-! ### Section 2: Branch Decomposition of Rooted Trees -/

section TreeForestDecomp

private theorem vectorDiagram_graftFamily_reindex {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {α : Fin k₁ → VectorDiagram} {β : Fin k₂ → VectorDiagram}
    (h : ∀ r : Fin k₁, VectorDiagram.Iso (α r) (β (e r))) :
    Nonempty (VectorDiagram.Iso (VectorDiagram.graftFamily α) (VectorDiagram.graftFamily β)) := by
  classical
  let eA : (Σ r : Fin k₁, Fin (α r).numNonRoot) ≃ Fin (∑ r : Fin k₁, (α r).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let eB : (Σ r : Fin k₂, Fin (β r).numNonRoot) ≃ Fin (∑ r : Fin k₂, (β r).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have h0_inv : ∀ r : Fin k₁, (h r).toEquiv.symm 0 = 0 := fun r ↦
    (h r).toEquiv.symm_apply_eq.mpr (h r).map_root.symm
  let fNR (r : Fin k₁) (u : Fin (α r).numNonRoot) : Fin (β (e r)).numNonRoot :=
    ((h r).toEquiv u.succ).pred (fun hz ↦
      Fin.succ_ne_zero u ((h r).toEquiv.injective (hz.trans (h r).map_root.symm)))
  let gNR (r : Fin k₁) (v : Fin (β (e r)).numNonRoot) : Fin (α r).numNonRoot :=
    ((h r).toEquiv.symm v.succ).pred (fun hz ↦
      Fin.succ_ne_zero v ((h r).toEquiv.symm.injective (hz.trans (h0_inv r).symm)))
  have hfNR_succ : ∀ r u, (fNR r u).succ = (h r).toEquiv u.succ := fun _ _ ↦ Fin.succ_pred _ _
  have hgNR_succ : ∀ r v, (gNR r v).succ = (h r).toEquiv.symm v.succ := fun _ _ ↦ Fin.succ_pred _ _
  let eFib : (Σ r : Fin k₁, Fin (α r).numNonRoot) ≃ (Σ r : Fin k₁, Fin (β (e r)).numNonRoot) :=
    { toFun := fun ⟨r, u⟩ ↦ ⟨r, fNR r u⟩
      invFun := fun ⟨r, v⟩ ↦ ⟨r, gNR r v⟩
      left_inv := fun ⟨r, u⟩ ↦ by
        ext
        · rfl
        · refine heq_of_eq (Fin.succ_inj.mp ?_)
          rw [hgNR_succ, hfNR_succ, (h r).toEquiv.symm_apply_apply]
      right_inv := fun ⟨r, v⟩ ↦ by
        ext
        · rfl
        · refine heq_of_eq (Fin.succ_inj.mp ?_)
          rw [hfNR_succ, hgNR_succ, (h r).toEquiv.apply_symm_apply] }
  let eIdx : (Σ r : Fin k₁, Fin (β (e r)).numNonRoot) ≃ (Σ s : Fin k₂, Fin (β s).numNonRoot) :=
    { toFun := fun ⟨r, v⟩ ↦ ⟨e r, v⟩
      invFun := fun ⟨s, v⟩ ↦ ⟨e.symm s, cast (by simp) v⟩
      left_inv := fun ⟨r, v⟩ ↦ by ext <;> simp
      right_inv := fun ⟨s, v⟩ ↦ by ext <;> simp }
  have heIdx_mk : ∀ (r : Fin k₁) (v : Fin (β (e r)).numNonRoot),
      eIdx ⟨r, v⟩ = ⟨e r, v⟩ := fun _ _ ↦ rfl
  let eSig : (Σ r : Fin k₁, Fin (α r).numNonRoot) ≃ (Σ s : Fin k₂, Fin (β s).numNonRoot) :=
    eFib.trans eIdx
  let eTot : Fin ((∑ r : Fin k₁, (α r).numNonRoot) + 1) ≃
      Fin ((∑ s : Fin k₂, (β s).numNonRoot) + 1) :=
    { toFun := Fin.cases 0 (fun x ↦ (eB (eSig (eA.symm x))).succ)
      invFun := Fin.cases 0 (fun y ↦ (eA (eSig.symm (eB.symm y))).succ)
      left_inv := Fin.cases (by simp) (fun x ↦ by simp)
      right_inv := Fin.cases (by simp) (fun y ↦ by simp) }
  have hcomp : ∀ (r : Fin k₁) (u : Fin ((α r).numNonRoot + 1)),
      eTot (graftFamilyIncl α r u) = graftFamilyIncl β (e r) ((h r).toEquiv u) := by
    intro r u
    refine Fin.cases ?_ (fun u' ↦ ?_) u
    · simp [graftFamilyIncl_zero, eTot, (h r).map_root]
    · rw [← hfNR_succ r u']
      change (eB (eSig (eA.symm (eA ⟨r, u'⟩)))).succ = (eB ⟨e r, fNR r u'⟩).succ
      rw [eA.symm_apply_apply]
      rfl
  refine ⟨{
    toEquiv := eTot
    map_root := rfl
    map_edges1 := by
      dsimp only [VectorDiagram.graftFamily_edges1]
      rw [multiset_map_finset_sum]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Fintype.sum_equiv e _ (fun s ↦ (β s).edges1.map (Sym2.map (graftFamilyIncl β s)))
          (fun _ ↦ rfl))
      rw [← (h r).map_edges1, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ u v =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp r u, hcomp r v]
    map_edges2 := by
      dsimp only [VectorDiagram.graftFamily_edges2]
      rw [multiset_map_finset_sum]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Fintype.sum_equiv e _ (fun s ↦ (β s).edges2.map (Sym2.map (graftFamilyIncl β s)))
          (fun _ ↦ rfl))
      rw [← (h r).map_edges2, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ u v =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp r u, hcomp r v] }⟩

private theorem graftFamily_oneBranchTrees_isTree {k : ℕ} (a : Fin k → VectorDiagram)
    (ha : ∀ r, (a r).IsOneBranchTree) :
    (VectorDiagram.graftFamily a).IsTree := by
  classical
  let G := VectorDiagram.graftFamily a
  have hp : G.IsProper := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [G, VectorDiagram.graftFamily_edges2]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [(ha r).1.1.1, Multiset.map_zero]
    · dsimp only [G, VectorDiagram.graftFamily_edges1]
      have hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
          ∀ e ∈ (a r₁).edges1.map (Sym2.map (graftFamilyIncl a r₁)),
            e ∉ (a r₂).edges1.map (Sym2.map (graftFamilyIncl a r₂)) := by
        intro r₁ r₂ hne e he₁ he₂
        obtain ⟨e₁, he₁_mem, rfl⟩ := Multiset.mem_map.mp he₁
        obtain ⟨e₂, _, heq⟩ := Multiset.mem_map.mp he₂
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hnz₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
          by_contra h
          push Not at h
          have hd : s(x₁, y₁).IsDiag := by rw [h.1, h.2]; exact Sym2.mk_isDiag_iff.mpr rfl
          exact (ha r₁).1.1.2.2 _ he₁_mem hd
        have hinc_ne : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ (u : Fin ((a r₁).numNonRoot + 1))
            (v : Fin ((a r₂).numNonRoot + 1)), u ≠ 0 →
            graftFamilyIncl a r₁ u ≠ graftFamilyIncl a r₂ v := by
          intro r₁ r₂ hr u v hu hEq
          obtain ⟨u', rfl⟩ := Fin.exists_succ_eq.mpr hu
          rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
          · exact Fin.succ_ne_zero _ hEq
          · have hsig := Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
              |>.injective (Fin.succ_inj.mp hEq)
            exact hr (congrArg Sigma.fst hsig)
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases hnz₁ with hnz | hnz
        · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hinc_ne r₁ r₂ hne x₁ x₂ hnz h1.symm
          · exact hinc_ne r₁ r₂ hne x₁ y₂ hnz h2.symm
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hinc_ne r₁ r₂ hne y₁ y₂ hnz h2.symm
          · exact hinc_ne r₁ r₂ hne y₁ x₂ hnz h1.symm
      suffices hs : ∀ s : Finset (Fin k),
          (∑ r ∈ s, (a r).edges1.map (Sym2.map (graftFamilyIncl a r))).Nodup from hs Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih =>
        rw [Finset.sum_insert hr, Multiset.nodup_add]
        refine ⟨(multiset_nodup_map_iff (Sym2.map.injective (graftFamilyIncl a r).injective) _).mpr
            (ha r).1.1.2.1, ih,
              fun m hm₁ hm₂ ↦ le_bot_iff.mpr (Multiset.eq_zero_iff_forall_notMem.mpr
            fun e he ↦ ?_)⟩
        have h1 := Multiset.mem_of_le hm₁ he
        have h2 := Multiset.mem_of_le hm₂ he
        obtain ⟨r', hr', he₂'⟩ := Multiset.mem_sum.mp h2
        exact hdisj r r' (fun h ↦ hr (h ▸ hr')) e h1 he₂'
    · intro e he hdiag
      dsimp only [G, VectorDiagram.graftFamily_edges1] at he
      obtain ⟨r, _, he'⟩ := Multiset.mem_sum.mp he
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he'
      exact (ha r).1.1.2.2 e₀ he₀ ((sym2_isDiag_map_iff (graftFamilyIncl a r).injective).mp hdiag)
  have hconn : G.IsConnected := by
    have hreach0 : ∀ v : Fin (G.numNonRoot + 1), G.underlyingGraph.Reachable 0 v := by
      intro v
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · exact SimpleGraph.Reachable.refl 0
      · let eV : (Σ j : Fin k, Fin (a j).numNonRoot) ≃ Fin (∑ j : Fin k, (a j).numNonRoot) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
        let p := eV.symm v'
        have hv_eq : v'.succ = graftFamilyIncl a p.1 p.2.succ := by
          change v'.succ = (eV ⟨p.1, p.2⟩).succ
          simp [p]
        rw [hv_eq]
        obtain ⟨q⟩ := (ha p.1).1.2.connected 0 p.2.succ
        let hom : (a p.1).underlyingGraph →g G.underlyingGraph :=
          { toFun := graftFamilyIncl a p.1
            map_rel' := by
              intro x y hxy
              refine ⟨fun hEq ↦ hxy.1 ((graftFamilyIncl a p.1).injective hEq), ?_⟩
              have he1 : s(x, y) ∈ (a p.1).edges1 := by
                rcases Multiset.mem_add.mp hxy.2 with h | h
                · exact h
                · rw [(ha p.1).1.1.1] at h; exact False.elim (Multiset.notMem_zero _ h)
              refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr ⟨p.1, Finset.mem_univ _,
                ?_⟩))
              exact Multiset.mem_map_of_mem _ he1 }
        exact ⟨(q.map hom).copy (graftFamilyIncl_zero a p.1) rfl⟩
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach0 x).symm.trans (hreach0 y)
  have hcardE : G.edges1.card = G.numNonRoot := by
    dsimp only [G, VectorDiagram.graftFamily_edges1, VectorDiagram.graftFamily_numNonRoot]
    have hs : ∀ s : Finset (Fin k),
        (∑ r ∈ s, (a r).edges1.map (Sym2.map (graftFamilyIncl a r))).card =
          ∑ r ∈ s, ((a r).edges1.map (Sym2.map (graftFamilyIncl a r))).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, Multiset.card_add, ih]
    rw [hs Finset.univ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Multiset.card_map]
    exact (ha r).1.edges1_card
  have hcardE_graph : Nat.card G.underlyingGraph.edgeSet = G.numNonRoot := by
    have hedg_eq : G.edges1.toFinset = G.underlyingGraph.edgeSet.toFinset := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Multiset.mem_toFinset, Set.mem_toFinset, SimpleGraph.mem_edgeSet]
      constructor
      · intro he
        refine ⟨fun huv ↦ hp.2.2 s(u, v) he
          (by rw [huv]; exact Sym2.mk_isDiag_iff.mpr rfl), Multiset.mem_add.mpr (Or.inl he)⟩
      · intro ⟨_, he⟩
        rcases Multiset.mem_add.mp he with h | h
        · exact h
        · rw [hp.1] at h; exact False.elim (Multiset.notMem_zero _ h)
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← hedg_eq,
      Multiset.toFinset_card_of_nodup hp.2.1, hcardE]
  refine ⟨hp, (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩⟩
  rw [hcardE_graph, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma list_perm_exists_equiv {α : Type*} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ π : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₁.get i = L₂.get (π i) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨{ toFun := Fin.cases 0 (fun i ↦ (π i).succ)
              invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
              left_inv := Fin.cases rfl (fun i ↦ by simp)
              right_inv := Fin.cases rfl (fun j ↦ by simp) }, ?_⟩
    intro i
    refine Fin.cases rfl (fun j ↦ hπ j) i
  | @swap x y l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i ↦ ?_⟩
    rcases i with ⟨n, hn⟩
    rcases n with _ | _ | n
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : (⟨n + 2, hn⟩ : Fin (l.length + 2)) ≠ ⟨0, by simp⟩ := by simp [Fin.ext_iff]
      have h1 : (⟨n + 2, hn⟩ : Fin (l.length + 2)) ≠ ⟨1, by simp⟩ := by simp [Fin.ext_iff]
      change (y :: x :: l).get ⟨n + 2, hn⟩ = (x :: y :: l).get (Equiv.swap _ _ _)
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁
    obtain ⟨π₂, h₂⟩ := ih₂
    exact ⟨π₁.trans π₂, fun i ↦ (h₁ i).trans (h₂ (π₁ i))⟩

/-- Graft a finite family of one-branch trees into a rooted tree. -/
def graftOneBranchFamily {k : ℕ} (σ : Fin k → OneBranchTree) : RootedTree :=
  let a : Fin k → VectorDiagram := fun r ↦ Quotient.out (σ r).1
  have ha : ∀ r, (a r).IsOneBranchTree := fun r ↦ by
    have h := (σ r).2
    rwa [← Quotient.out_eq (σ r).1] at h
  ⟨FourierDiagram.mk (VectorDiagram.graftFamily a),
    graftFamily_oneBranchTrees_isTree a ha⟩

/-- Graft a multiset of one-branch trees into a rooted tree. -/
@[expose] def graftOneBranchMultiset (M : Multiset OneBranchTree) : RootedTree :=
  Quot.liftOn M
    (fun L : List OneBranchTree ↦ graftOneBranchFamily (fun p : Fin L.length ↦ L.get p))
    (fun L₁ L₂ (hp : L₁.Perm L₂) ↦ by
      obtain ⟨π, hπ⟩ := list_perm_exists_equiv hp
      refine Subtype.ext (Quotient.sound ?_)
      let a₁ : Fin L₁.length → VectorDiagram := fun p ↦ Quotient.out (L₁.get p).1
      let a₂ : Fin L₂.length → VectorDiagram := fun p ↦ Quotient.out (L₂.get p).1
      refine vectorDiagram_graftFamily_reindex π fun p ↦ ?_
      have hq : L₁.get p = L₂.get (π p) := hπ p
      have heq : Quotient.mk VectorDiagram.isoSetoid (a₁ p) =
          Quotient.mk VectorDiagram.isoSetoid (a₂ (π p)) := by
        dsimp only [a₁, a₂]
        rw [Quotient.out_eq, Quotient.out_eq, hq]
      exact Classical.choice (Quotient.exact heq))

theorem graftOneBranchMultiset_coe (L : List OneBranchTree) :
    graftOneBranchMultiset (L : Multiset OneBranchTree) =
      graftOneBranchFamily (fun p : Fin L.length ↦ L.get p) := by
  dsimp only [graftOneBranchMultiset]
  rfl

theorem graftOneBranchFamily_val {k : ℕ} (σ : Fin k → OneBranchTree) :
    (graftOneBranchFamily σ).1 =
      FourierDiagram.mk (VectorDiagram.graftFamily (fun r ↦ Quotient.out (σ r).1)) := by
  dsimp only [graftOneBranchFamily]

private theorem vectorDiagram_isTree_edges1_iff {a : VectorDiagram} (ha : a.IsTree)
    {u v : Fin (a.numNonRoot + 1)} :
    a.underlyingGraph.Adj u v ↔ s(u, v) ∈ a.edges1 := by
  constructor
  · intro ⟨_, h⟩
    rcases Multiset.mem_add.mp h with h1 | h2
    · exact h1
    · rw [ha.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
  · intro h
    refine ⟨fun huv ↦ ha.1.2.2 s(u, v) h (by rw [huv]; exact Sym2.mk_isDiag_iff.mpr rfl),
      Multiset.mem_add.mpr (Or.inl h)⟩

private def branchVerts (a : VectorDiagram) (u₀ : Fin a.numNonRoot) : Finset (Fin a.numNonRoot) :=
  @Finset.filter _
    (fun v ↦ Relation.ReflTransGen
      (fun x y : Fin a.numNonRoot ↦ a.underlyingGraph.Adj x.succ y.succ) u₀ v)
    (Classical.decPred _) Finset.univ

private lemma mem_branchVerts_iff {a : VectorDiagram} {u₀ v : Fin a.numNonRoot} :
    v ∈ branchVerts a u₀ ↔
      Relation.ReflTransGen (fun x y : Fin a.numNonRoot ↦ a.underlyingGraph.Adj x.succ y.succ)
        u₀ v := by
  classical
  dsimp only [branchVerts]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))

private lemma mem_branchVerts_self (a : VectorDiagram) (u₀ : Fin a.numNonRoot) :
    u₀ ∈ branchVerts a u₀ :=
  mem_branchVerts_iff.mpr Relation.ReflTransGen.refl

private lemma branchVerts_adj_closed {a : VectorDiagram} {u₀ x y : Fin a.numNonRoot}
    (hx : x ∈ branchVerts a u₀) (hxy : a.underlyingGraph.Adj x.succ y.succ) :
    y ∈ branchVerts a u₀ :=
  mem_branchVerts_iff.mpr (Relation.ReflTransGen.tail (mem_branchVerts_iff.mp hx) hxy)

private lemma branchVerts_walk_of_mem {a : VectorDiagram} (u₀ v : Fin a.numNonRoot)
    (hv : v ∈ branchVerts a u₀) :
    ∃ q : a.underlyingGraph.Walk u₀.succ v.succ, 0 ∉ q.support := by
  have hr := mem_branchVerts_iff.mp hv
  clear hv
  induction hr with
  | refl =>
    exact ⟨SimpleGraph.Walk.nil, by simp [Ne.symm (Fin.succ_ne_zero u₀)]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q.concat hbc, fun hmem ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hq h
    · exact Fin.succ_ne_zero c h.symm

private lemma branchVerts_eq_iff_disjoint {a : VectorDiagram} (ha : a.IsTree)
    {u₁ u₂ : Fin a.numNonRoot} (h1 : a.underlyingGraph.Adj 0 u₁.succ)
    (h2 : a.underlyingGraph.Adj 0 u₂.succ) {v : Fin a.numNonRoot}
    (hv1 : v ∈ branchVerts a u₁) (hv2 : v ∈ branchVerts a u₂) : u₁ = u₂ := by
  obtain ⟨q₁, hq1⟩ := branchVerts_walk_of_mem u₁ v hv1
  obtain ⟨q₂, hq2⟩ := branchVerts_walk_of_mem u₂ v hv2
  have h1_path : (SimpleGraph.Walk.cons h1 q₁.toPath.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons q₁.toPath.2
      (fun hm ↦ hq1 (q₁.support_toPath_subset_support hm))
  have h2_path : (SimpleGraph.Walk.cons h2 q₂.toPath.1).IsPath :=
    SimpleGraph.Walk.IsPath.cons q₂.toPath.2
      (fun hm ↦ hq2 (q₂.support_toPath_subset_support hm))
  have heq : (⟨SimpleGraph.Walk.cons h1 q₁.toPath.1, h1_path⟩ : a.underlyingGraph.Path 0 v.succ) =
      ⟨SimpleGraph.Walk.cons h2 q₂.toPath.1, h2_path⟩ :=
    (ha.2.isAcyclic.subsingleton_path 0 v.succ).elim _ _
  have hsup := congrArg (fun p : a.underlyingGraph.Path 0 v.succ ↦ p.1.support.tail.head?) heq
  simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hsup
  have hhd : ∀ {x y : Fin (a.numNonRoot + 1)} (w : a.underlyingGraph.Walk x y),
      w.support.head? = some x := fun w ↦ by cases w <;> rfl
  rw [hhd, hhd, Option.some.injEq] at hsup
  exact Fin.succ_inj.mp hsup

private lemma branchVerts_no_other_rootAdj {a : VectorDiagram} (ha : a.IsTree)
    {u₀ v : Fin a.numNonRoot} (h0 : a.underlyingGraph.Adj 0 u₀.succ)
    (hv : v ∈ branchVerts a u₀) (h0v : a.underlyingGraph.Adj 0 v.succ) : v = u₀ :=
  (branchVerts_eq_iff_disjoint ha h0v h0 (mem_branchVerts_self a v) hv)

private lemma exists_rootNeighbor_branchVerts {a : VectorDiagram} (ha : a.IsTree)
    (v : Fin a.numNonRoot) :
    ∃ u₀ : Fin a.numNonRoot, a.underlyingGraph.Adj 0 u₀.succ ∧ v ∈ branchVerts a u₀ := by
  obtain ⟨p, hp⟩ := ha.2.connected.exists_isPath 0 v.succ
  match p with
  | .cons (v := w) h0w q =>
    obtain ⟨u₀, rfl⟩ := Fin.exists_succ_eq.mpr h0w.ne.symm
    have h0q : 0 ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    refine ⟨u₀, h0w, mem_branchVerts_iff.mpr ?_⟩
    have hwalk : ∀ {x y : Fin (a.numNonRoot + 1)} (w' : a.underlyingGraph.Walk x y),
        0 ∉ w'.support → ∀ (a₁ a₂ : Fin a.numNonRoot), x = a₁.succ → y = a₂.succ →
        Relation.ReflTransGen (fun r s : Fin a.numNonRoot ↦ a.underlyingGraph.Adj r.succ s.succ)
          a₁ a₂ := by
      intro x y w' hnw a₁ a₂ hx hy
      induction w' generalizing a₁ with
      | nil =>
        rw [hx] at hy
        exact (Fin.succ_inj.mp hy) ▸ Relation.ReflTransGen.refl
      | @cons x z y hadj tail ih =>
        have hz0 : z ≠ 0 := fun hz ↦ hnw (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          right; subst hz; exact SimpleGraph.Walk.start_mem_support tail)
        obtain ⟨az, rfl⟩ := Fin.exists_succ_eq.mpr hz0
        have hnt : 0 ∉ tail.support := fun hm ↦ hnw (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hm)
        have hstep : Relation.ReflTransGen
            (fun r s : Fin a.numNonRoot ↦ a.underlyingGraph.Adj r.succ s.succ) a₁ az :=
          Relation.ReflTransGen.single (hx ▸ hadj)
        exact hstep.trans (ih hnt az rfl hy)
    exact hwalk q h0q u₀ v rfl rfl

private def branchSubdiagram (a : VectorDiagram) (ha : a.IsTree) (u₀ : Fin a.numNonRoot)
    (_hu₀ : a.underlyingGraph.Adj 0 u₀.succ) : VectorDiagram :=
  let B := branchVerts a u₀
  let S : Finset (Fin (a.numNonRoot + 1)) :=
    insert 0 (B.map ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)
  let eB : { x : Fin a.numNonRoot // x ∈ B } ≃ Fin B.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let mapV : Fin (a.numNonRoot + 1) → Fin (B.card + 1) :=
    Fin.cases 0 (fun x ↦ if hx : x ∈ B then (eB ⟨x, hx⟩).succ else 0)
  { numNonRoot := B.card
    edges1 := (edgesIn S a.edges1).map (Sym2.map mapV)
    edges2 := 0
    no_isolated_nonroot := by
      intro y hy
      obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hy
      obtain ⟨⟨x, hxB⟩, hxy'⟩ := eB.surjective y'
      have hmapx : mapV x.succ = y'.succ := by
        dsimp only [mapV]; simp only [Fin.cases_succ, hxB, ↓reduceDIte, hxy']
      obtain ⟨e, he, hxe⟩ := a.no_isolated_nonroot x.succ (Fin.succ_ne_zero x)
      have he1 : e ∈ a.edges1 := by
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact h1
        · rw [ha.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
      have hallS : ∀ z ∈ e, z ∈ S := by
        induction e using Sym2.ind with | _ c d =>
        have hcd : a.underlyingGraph.Adj c d := (vectorDiagram_isTree_edges1_iff ha).mpr he1
        intro z hz
        rcases Sym2.mem_iff.mp hxe with hxc | hxd
        · have hcx : c = x.succ := hxc.symm
          rcases Sym2.mem_iff.mp hz with hzc | hzd
          · rw [hzc, hcx]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxB, rfl⟩)
          · rw [hzd]
            rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d', rfl⟩
            · exact Finset.mem_insert_self 0 _
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨d', branchVerts_adj_closed hxB (hcx ▸ hcd), rfl⟩)
        · have hdx : d = x.succ := hxd.symm
          rcases Sym2.mem_iff.mp hz with hzc | hzd
          · rw [hzc]
            rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
            · exact Finset.mem_insert_self 0 _
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨c', branchVerts_adj_closed hxB (hdx ▸ hcd.symm), rfl⟩)
          · rw [hzd, hdx]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxB, rfl⟩)
      refine ⟨e.map mapV, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
        (mem_edgesIn_iff.mpr ⟨he1, hallS⟩))), Sym2.mem_map.mpr ⟨x.succ, hxe, hmapx⟩⟩ }

private lemma branchSubdiagram_isOneBranchTree (a : VectorDiagram) (ha : a.IsTree)
    (u₀ : Fin a.numNonRoot) (hu₀ : a.underlyingGraph.Adj 0 u₀.succ) :
    (branchSubdiagram a ha u₀ hu₀).IsOneBranchTree := by
  classical
  let B := branchVerts a u₀
  let S : Finset (Fin (a.numNonRoot + 1)) :=
    insert 0 (B.map ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)
  let eB : { x : Fin a.numNonRoot // x ∈ B } ≃ Fin B.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let mapV : Fin (a.numNonRoot + 1) → Fin (B.card + 1) :=
    Fin.cases 0 (fun x ↦ if hx : x ∈ B then (eB ⟨x, hx⟩).succ else 0)
  let invV : Fin (B.card + 1) → Fin (a.numNonRoot + 1) :=
    Fin.cases 0 (fun y ↦ (eB.symm y).1.succ)
  have hmap_inv : ∀ y : Fin (B.card + 1), mapV (invV y) = y := fun y ↦ by
    refine Fin.cases rfl (fun y' ↦ ?_) y
    dsimp only [invV, mapV]
    simp only [Fin.cases_succ, (eB.symm y').2, ↓reduceDIte, Subtype.coe_eta, eB.apply_symm_apply]
  have hinv_map : ∀ v ∈ S, invV (mapV v) = v := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · rfl
    · obtain ⟨x, hxB, rfl⟩ := Finset.mem_map.mp hv'
      dsimp only [mapV, invV]
      simp only [Function.Embedding.coeFn_mk, Fin.cases_succ, hxB, ↓reduceDIte,
        eB.symm_apply_apply]
  have hinv_inj : Function.Injective invV := by
    intro y₁ y₂ h
    have := congrArg mapV h
    rwa [hmap_inv, hmap_inv] at this
  have hmap_inj_S : ∀ x ∈ S, ∀ y ∈ S, mapV x = mapV y → x = y := by
    intro x hx y hy h
    have := congrArg invV h
    rwa [hinv_map x hx, hinv_map y hy] at this
  let sub := branchSubdiagram a ha u₀ hu₀
  have hp : sub.IsProper := by
    refine ⟨rfl, ?_, ?_⟩
    · have hinj_e : ∀ e₁ ∈ edgesIn S a.edges1, ∀ e₂ ∈ edgesIn S a.edges1,
          e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ hEq
        have hS1 := (mem_edgesIn_iff.mp he₁).2
        have hS2 := (mem_edgesIn_iff.mp he₂).2
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hmap_inj_S x₁ (hS1 _ (Sym2.mem_mk_left _ _)) x₂ (hS2 _ (Sym2.mem_mk_left _ _)) h1,
            hmap_inj_S y₁ (hS1 _ (Sym2.mem_mk_right _ _)) y₂ (hS2 _ (Sym2.mem_mk_right _ _)) h2]
        · rw [hmap_inj_S x₁ (hS1 _ (Sym2.mem_mk_left _ _)) y₂ (hS2 _ (Sym2.mem_mk_right _ _)) h1,
            hmap_inj_S y₁ (hS1 _ (Sym2.mem_mk_right _ _)) x₂ (hS2 _ (Sym2.mem_mk_left _ _)) h2,
            Sym2.eq_swap]
      dsimp only [sub, branchSubdiagram]
      have hnd : (edgesIn S a.edges1).Nodup := by
        simp only [edgesIn_eq]
        convert ha.1.2.1.filter _
      exact hnd.map_on fun x hx y hy ↦ hinj_e x hx y hy
    · intro e he hdiag
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
      obtain ⟨he₀1, he₀S⟩ := mem_edgesIn_iff.mp he₀
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk] at hdiag
      have hxy := hmap_inj_S x (he₀S _ (Sym2.mem_mk_left _ _))
        y (he₀S _ (Sym2.mem_mk_right _ _)) (Sym2.mk_isDiag_iff.mp hdiag)
      exact ha.1.2.2 s(x, y) he₀1 (by rw [hxy]; exact Sym2.mk_isDiag_iff.mpr rfl)
  let hhom : sub.underlyingGraph →g a.underlyingGraph :=
    { toFun := invV
      map_rel' := by
        intro y₁ y₂ hy
        have h1 : s(y₁, y₂) ∈ sub.edges1 := by
          rcases Multiset.mem_add.mp hy.2 with h | h
          · exact h
          · rw [hp.1] at h; exact False.elim (Multiset.notMem_zero _ h)
        obtain ⟨e₀, he₀, heq⟩ := Multiset.mem_map.mp h1
        obtain ⟨he₀1, he₀S⟩ := mem_edgesIn_iff.mp he₀
        have he_inv : (s(y₁, y₂) : Sym2 (Fin (B.card + 1))).map invV = e₀ := by
          change (s(y₁, y₂) : Sym2 (Fin (sub.numNonRoot + 1))).map invV = e₀
          rw [← heq, Sym2.map_map]
          induction e₀ using Sym2.ind with | _ x z =>
          simp only [Sym2.map_mk, Function.comp_apply]
          rw [hinv_map x (he₀S _ (Sym2.mem_mk_left _ _)),
            hinv_map z (he₀S _ (Sym2.mem_mk_right _ _))]
        change s(invV y₁, invV y₂) = e₀ at he_inv
        refine ⟨fun hEq ↦ hy.1 (hinv_inj hEq), Multiset.mem_add.mpr (Or.inl ?_)⟩
        rw [he_inv]; exact he₀1 }
  have hadj_map : ∀ x z, x ∈ S → z ∈ S → a.underlyingGraph.Adj x z →
      sub.underlyingGraph.Adj (mapV x) (mapV z) := by
    intro x z hx hz hxz
    refine ⟨fun hEq ↦ hxz.1 (hmap_inj_S x hx z hz hEq), Multiset.mem_add.mpr (Or.inl ?_)⟩
    have he1 := (vectorDiagram_isTree_edges1_iff ha).mp hxz
    have hall : ∀ w ∈ s(x, z), w ∈ S := fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    exact Multiset.mem_map_of_mem _ (mem_edgesIn_iff.mpr ⟨he1, hall⟩)
  have hconn : sub.IsConnected := by
    have hreach0 : ∀ y : Fin (B.card + 1), sub.underlyingGraph.Reachable 0 y := by
      intro y
      refine Fin.cases (SimpleGraph.Reachable.refl 0) (fun y' ↦ ?_) y
      let x := (eB.symm y').1
      have hxB : x ∈ B := (eB.symm y').2
      have hx0 : 0 ∈ S := Finset.mem_insert_self 0 _
      have hu₀S : u₀.succ ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, mem_branchVerts_self a u₀, rfl⟩)
      have h0u : sub.underlyingGraph.Adj 0 (mapV u₀.succ) := hadj_map 0 u₀.succ hx0 hu₀S hu₀
      have hrt := mem_branchVerts_iff.mp hxB
      have hreach_u : ∀ z : Fin a.numNonRoot,
          Relation.ReflTransGen (fun r s : Fin a.numNonRoot ↦ a.underlyingGraph.Adj r.succ s.succ)
            u₀ z →
          ∀ hz : z ∈ B, sub.underlyingGraph.Reachable (mapV u₀.succ) (mapV z.succ) := by
        intro z hrt' hz
        induction hrt' with
        | refl => exact SimpleGraph.Reachable.refl _
        | @tail b c hbc hadj_bc ih =>
          have hbB : b ∈ B := mem_branchVerts_iff.mpr hbc
          have hbS : b.succ ∈ S := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hbB, rfl⟩)
          have hcS : c.succ ∈ S := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨c, hz, rfl⟩)
          exact (ih hbB).trans (hadj_map b.succ c.succ hbS hcS hadj_bc).reachable
      have hmapx : mapV x.succ = y'.succ := by
        dsimp only [mapV]
        simp only [Fin.cases_succ, hxB, ↓reduceDIte]
        change (eB (eB.symm y')).succ = y'.succ
        rw [eB.apply_symm_apply]
      rw [← hmapx]
      exact h0u.reachable.trans (hreach_u x hrt hxB)
    exact SimpleGraph.Connected.mk fun y₁ y₂ ↦ (hreach0 y₁).symm.trans (hreach0 y₂)
  have hacyc : sub.underlyingGraph.IsAcyclic := fun _ c hc ↦
    ha.2.isAcyclic (c.map hhom) (hc.map (f := hhom) fun x y h ↦ by
      have h' : invV x = invV y := h
      exact hinv_inj h')
  have hdeg : sub.underlyingGraph.degree 0 = 1 := by
    have h0S : (0 : Fin (a.numNonRoot + 1)) ∈ S := Finset.mem_insert_self 0 _
    have hu₀S : u₀.succ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u₀, mem_branchVerts_self a u₀, rfl⟩)
    have h0u : sub.underlyingGraph.Adj 0 (mapV u₀.succ) := hadj_map 0 u₀.succ h0S hu₀S hu₀
    have huniq : ∀ y : Fin (B.card + 1), sub.underlyingGraph.Adj 0 y ↔
      y = mapV u₀.succ := by
      intro y
      constructor
      · intro hy
        have hinv : a.underlyingGraph.Adj 0 (invV y) := by
          change a.underlyingGraph.Adj (invV 0) (invV y)
          exact hhom.map_rel hy
        have hy0 : y ≠ 0 := hy.ne.symm
        obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hy0
        have heB := (eB.symm y').2
        have hv_eq : (eB.symm y').1 = u₀ := branchVerts_no_other_rootAdj ha hu₀ heB hinv
        have hy'_eq : y' = eB ⟨u₀, mem_branchVerts_self a u₀⟩ := by
          apply eB.symm.injective
          rw [eB.symm_apply_apply]
          exact Subtype.ext hv_eq
        rw [hy'_eq]
        dsimp only [mapV]
        have hu₀B : u₀ ∈ B := mem_branchVerts_self a u₀
        simp only [Fin.cases_succ, hu₀B, ↓reduceDIte]
      · rintro rfl; exact h0u
    let m0 : Fin (sub.numNonRoot + 1) := mapV u₀.succ
    have hset : sub.underlyingGraph.neighborFinset 0 = {m0} :=
      Finset.ext fun y ↦ (SimpleGraph.mem_neighborFinset _ _ _).trans
        ((huniq y).trans Finset.mem_singleton.symm)
    rw [SimpleGraph.degree, hset]
    exact Finset.card_singleton m0
  exact ⟨⟨hp, ⟨hconn, hacyc⟩⟩, hdeg⟩

private def branchMultiset (a : VectorDiagram) (ha : a.IsTree) : Multiset OneBranchTree :=
  (a.underlyingGraph.neighborFinset 0).attach.val.map fun ⟨v, hv⟩ ↦
    let hv0 : v ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).ne.symm
    let u₀ : Fin a.numNonRoot := v.pred hv0
    have hu₀ : a.underlyingGraph.Adj 0 u₀.succ := by
      simpa [u₀] using (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    ⟨FourierDiagram.mk (branchSubdiagram a ha u₀ hu₀),
      branchSubdiagram_isOneBranchTree a ha u₀ hu₀⟩

private lemma branchSubdiagram_iso_of_iso {a b : VectorDiagram} (ha : a.IsTree) (hb : b.IsTree)
    (f : VectorDiagram.Iso a b) {u₀ : Fin a.numNonRoot} (hu₀ : a.underlyingGraph.Adj 0 u₀.succ)
    {v₀ : Fin b.numNonRoot} (hv₀ : b.underlyingGraph.Adj 0 v₀.succ)
    (huv : f.toEquiv u₀.succ = v₀.succ) :
    Nonempty (VectorDiagram.Iso (branchSubdiagram a ha u₀ hu₀) (branchSubdiagram b hb v₀ hv₀)) := by
  classical
  let giso := f.toSimpleGraphIso
  have hB_map : ∀ x : Fin a.numNonRoot, x ∈ branchVerts a u₀ →
      ∃ y : Fin b.numNonRoot, f.toEquiv x.succ = y.succ ∧ y ∈ branchVerts b v₀ := by
    intro x hx
    have hx0 : f.toEquiv x.succ ≠ 0 := fun h ↦
      Fin.succ_ne_zero x (f.toEquiv.injective (h.trans f.map_root.symm))
    obtain ⟨y, hy⟩ := Fin.exists_succ_eq.mpr hx0
    refine ⟨y, hy.symm, mem_branchVerts_iff.mpr ?_⟩
    have hr := mem_branchVerts_iff.mp hx
    have hrt : ∀ z : Fin a.numNonRoot,
        Relation.ReflTransGen (fun r s : Fin a.numNonRoot ↦ a.underlyingGraph.Adj r.succ s.succ)
          u₀ z →
        ∀ w : Fin b.numNonRoot, f.toEquiv z.succ = w.succ →
        Relation.ReflTransGen (fun r s : Fin b.numNonRoot ↦ b.underlyingGraph.Adj r.succ s.succ)
          v₀ w := by
      intro z hrz
      induction hrz with
      | refl =>
        intro w hw
        have : v₀ = w := Fin.succ_inj.mp (huv.symm.trans hw)
        exact this ▸ Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro w hw
        have hc0 : f.toEquiv c.succ ≠ 0 := fun h ↦
          Fin.succ_ne_zero c (f.toEquiv.injective (h.trans f.map_root.symm))
        obtain ⟨wc, hwc⟩ := Fin.exists_succ_eq.mpr hc0
        have hadj_bc : b.underlyingGraph.Adj wc.succ w.succ := by
          rw [hwc, ← hw]
          exact giso.map_rel_iff.mpr hcd
        exact Relation.ReflTransGen.tail (ih wc hwc.symm) hadj_bc
    exact hrt x hr y hy.symm
  let BA := branchVerts a u₀
  let BB := branchVerts b v₀
  let eA : { x : Fin a.numNonRoot // x ∈ BA } ≃ Fin BA.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe BA)
  let eB : { y : Fin b.numNonRoot // y ∈ BB } ≃ Fin BB.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe BB)
  have hB_symm : ∀ y : Fin b.numNonRoot, y ∈ BB →
      ∃ x : Fin a.numNonRoot, f.toEquiv.symm y.succ = x.succ ∧ x ∈ BA := by
    intro y hy
    have hy0 : f.toEquiv.symm y.succ ≠ 0 := fun h ↦
      Fin.succ_ne_zero y (f.toEquiv.symm.injective (h.trans
        (f.toEquiv.symm_apply_eq.mpr f.map_root.symm).symm))
    obtain ⟨x, hx⟩ := Fin.exists_succ_eq.mpr hy0
    refine ⟨x, hx.symm, mem_branchVerts_iff.mpr ?_⟩
    have hr := mem_branchVerts_iff.mp hy
    have huv_symm : f.toEquiv.symm v₀.succ = u₀.succ :=
      f.toEquiv.symm_apply_eq.mpr huv.symm
    have hrt : ∀ z : Fin b.numNonRoot,
        Relation.ReflTransGen (fun r s : Fin b.numNonRoot ↦ b.underlyingGraph.Adj r.succ s.succ)
          v₀ z →
        ∀ w : Fin a.numNonRoot, f.toEquiv.symm z.succ = w.succ →
        Relation.ReflTransGen (fun r s : Fin a.numNonRoot ↦ a.underlyingGraph.Adj r.succ s.succ)
          u₀ w := by
      intro z hrz
      induction hrz with
      | refl =>
        intro w hw
        have : u₀ = w := Fin.succ_inj.mp (huv_symm.symm.trans hw)
        exact this ▸ Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro w hw
        have hc0 : f.toEquiv.symm c.succ ≠ 0 := fun h ↦
          Fin.succ_ne_zero c (f.toEquiv.symm.injective (h.trans
            (f.toEquiv.symm_apply_eq.mpr f.map_root.symm).symm))
        obtain ⟨wc, hwc⟩ := Fin.exists_succ_eq.mpr hc0
        have hadj_ac : a.underlyingGraph.Adj wc.succ w.succ := by
          rw [hwc, ← hw]
          exact giso.symm.map_rel_iff.mpr hcd
        exact Relation.ReflTransGen.tail (ih wc hwc.symm) hadj_ac
    exact hrt y hr x hx.symm
  let eSub : { x : Fin a.numNonRoot // x ∈ BA } ≃ { y : Fin b.numNonRoot // y ∈ BB } :=
    { toFun := fun x ↦ ⟨(hB_map x.1 x.2).choose, (hB_map x.1 x.2).choose_spec.2⟩
      invFun := fun y ↦ ⟨(hB_symm y.1 y.2).choose, (hB_symm y.1 y.2).choose_spec.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have h1 := (hB_map x hx).choose_spec.1
        have h2 := (hB_symm _ (hB_map x hx).choose_spec.2).choose_spec.1
        have hs : (hB_symm _ (hB_map x hx).choose_spec.2).choose.succ = x.succ := by
          rw [← h2, ← h1, f.toEquiv.symm_apply_apply]
        exact Fin.succ_inj.mp hs)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
        have h1 := (hB_symm y hy).choose_spec.1
        have h2 := (hB_map _ (hB_symm y hy).choose_spec.2).choose_spec.1
        have hs : (hB_map _ (hB_symm y hy).choose_spec.2).choose.succ = y.succ := by
          rw [← h2, ← h1, f.toEquiv.apply_symm_apply]
        exact Fin.succ_inj.mp hs) }
  let eTot : Fin (BA.card + 1) ≃ Fin (BB.card + 1) :=
    { toFun := Fin.cases 0 (fun y ↦ (eB (eSub (eA.symm y))).succ)
      invFun := Fin.cases 0 (fun z ↦ (eA (eSub.symm (eB.symm z))).succ)
      left_inv := Fin.cases rfl (fun y ↦ by simp)
      right_inv := Fin.cases rfl (fun z ↦ by simp) }
  let SA : Finset (Fin (a.numNonRoot + 1)) :=
    insert 0 (BA.map ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)
  let SB : Finset (Fin (b.numNonRoot + 1)) :=
    insert 0 (BB.map ⟨Fin.succ, Fin.succ_injective b.numNonRoot⟩)
  let mapA : Fin (a.numNonRoot + 1) → Fin (BA.card + 1) :=
    Fin.cases 0 (fun x ↦ if hx : x ∈ BA then (eA ⟨x, hx⟩).succ else 0)
  let mapB : Fin (b.numNonRoot + 1) → Fin (BB.card + 1) :=
    Fin.cases 0 (fun y ↦ if hy : y ∈ BB then (eB ⟨y, hy⟩).succ else 0)
  have hf_memS : ∀ v, v ∈ SA ↔ f.toEquiv v ∈ SB := by
    intro v
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨x, rfl⟩
    · simp [SA, SB, f.map_root]
    · constructor
      · intro hv
        have hx : x ∈ BA := by
          rcases Finset.mem_insert.mp hv with h | h
          · exact False.elim (Fin.succ_ne_zero _ h)
          · obtain ⟨x', hx', hx_eq⟩ := Finset.mem_map.mp h
            exact (Fin.succ_inj.mp hx_eq) ▸ hx'
        obtain ⟨y, hy_eq, hyB⟩ := hB_map x hx
        rw [hy_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hyB, rfl⟩)
      · intro hfv
        have hfx0 : f.toEquiv x.succ ≠ 0 := fun h ↦
          Fin.succ_ne_zero x (f.toEquiv.injective (h.trans f.map_root.symm))
        obtain ⟨y, hy_eq⟩ := Fin.exists_succ_eq.mpr hfx0
        rw [← hy_eq] at hfv
        have hyB : y ∈ BB := by
          rcases Finset.mem_insert.mp hfv with h | h
          · exact False.elim (Fin.succ_ne_zero _ h)
          · obtain ⟨y', hy', hy_eq'⟩ := Finset.mem_map.mp h
            exact (Fin.succ_inj.mp hy_eq') ▸ hy'
        obtain ⟨x', hx'_eq, hx'A⟩ := hB_symm y hyB
        have hxx' : x = x' := Fin.succ_inj.mp (by
          rw [← hx'_eq, hy_eq, f.toEquiv.symm_apply_apply])
        rw [hxx']
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x', hx'A, rfl⟩)
  have hcomp : ∀ v ∈ SA, eTot (mapA v) = mapB (f.toEquiv v) := by
    intro v hv
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨x, rfl⟩
    · simp [mapA, mapB, eTot, f.map_root]
    · have hx : x ∈ BA := by
        rcases Finset.mem_insert.mp hv with h | h
        · exact False.elim (Fin.succ_ne_zero _ h)
        · obtain ⟨x', hx', hx_eq⟩ := Finset.mem_map.mp h
          exact (Fin.succ_inj.mp hx_eq) ▸ hx'
      obtain ⟨y, hy_eq, hyB⟩ := hB_map x hx
      dsimp only [mapA]
      rw [Fin.cases_succ]
      simp only [hx, ↓reduceDIte]
      change (eB (eSub (eA.symm (eA ⟨x, hx⟩)))).succ = mapB (f.toEquiv x.succ)
      rw [eA.symm_apply_apply, hy_eq]
      dsimp only [mapB]
      rw [Fin.cases_succ]
      have hyB' : y ∈ BB := hyB
      simp only [hyB', ↓reduceDIte, Fin.succ_inj]
      congr 1
      refine Subtype.ext ?_
      have hspec := (hB_map x hx).choose_spec.1
      exact Fin.succ_inj.mp (hspec.symm.trans hy_eq)
  have hedges_in : (edgesIn SA a.edges1).map (Sym2.map f.toEquiv) = edgesIn SB b.edges1 := by
    rw [← f.map_edges1]
    exact edgesIn_map_equiv f.toEquiv hf_memS a.edges1
  refine ⟨{
    toEquiv := eTot
    map_root := rfl
    map_edges1 := by
      dsimp only [branchSubdiagram]
      rw [← hedges_in, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun e he ↦ ?_
      have heS := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ x y =>
      change s(eTot (mapA x), eTot (mapA y)) = s(mapB (f.toEquiv x), mapB (f.toEquiv y))
      rw [hcomp x (heS x (Sym2.mem_mk_left _ _)), hcomp y (heS y (Sym2.mem_mk_right _ _))]
    map_edges2 := rfl }⟩

private lemma branchMultiset_eq_of_iso {a b : VectorDiagram} (ha : a.IsTree) (hb : b.IsTree)
    (f : VectorDiagram.Iso a b) :
    branchMultiset a ha = branchMultiset b hb := by
  classical
  let giso := f.toSimpleGraphIso
  let φ : a.underlyingGraph.neighborFinset 0 → b.underlyingGraph.neighborFinset 0 :=
    fun ⟨v, hv⟩ ↦ ⟨f.toEquiv v, by
      rw [SimpleGraph.mem_neighborFinset, ← f.map_root]
      exact giso.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro ⟨v₁, _⟩ ⟨v₂, _⟩ h
      exact Subtype.ext (f.toEquiv.injective (congrArg Subtype.val h))
    · intro ⟨w, hw⟩
      refine ⟨⟨f.toEquiv.symm w, ?_⟩, Subtype.ext (f.toEquiv.apply_symm_apply w)⟩
      rw [SimpleGraph.mem_neighborFinset]
      have hw' : b.underlyingGraph.Adj (f.toEquiv 0) (f.toEquiv (f.toEquiv.symm w)) := by
        simpa [f.map_root] using (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact giso.map_rel_iff.mp hw'
  let e : a.underlyingGraph.neighborFinset 0 ≃ b.underlyingGraph.neighborFinset 0 :=
    Equiv.ofBijective φ hbij
  dsimp only [branchMultiset]
  have hnodup_A : (a.underlyingGraph.neighborFinset 0).attach.val.Nodup :=
    Multiset.nodup_attach.mpr (a.underlyingGraph.neighborFinset 0).nodup
  have hnodup_B : (b.underlyingGraph.neighborFinset 0).attach.val.Nodup :=
    Multiset.nodup_attach.mpr (b.underlyingGraph.neighborFinset 0).nodup
  have heq_attach : (b.underlyingGraph.neighborFinset 0).attach.val =
      ((a.underlyingGraph.neighborFinset 0).attach.val).map e := by
    refine (Multiset.Nodup.ext hnodup_B (hnodup_A.map e.injective)).mpr fun y ↦ ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_attach, true_and]
    exact ⟨fun _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩, fun _ ↦ trivial⟩
  rw [heq_attach, Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
  dsimp only [Function.comp_apply]
  refine Subtype.ext (Quotient.sound ?_)
  let hv0 : v ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).ne.symm
  let hw0 : (e ⟨v, hv⟩).1 ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (e ⟨v, hv⟩).2).ne.symm
  refine branchSubdiagram_iso_of_iso ha hb f _ _ ?_
  change f.toEquiv ((v.pred hv0).succ) = ((f.toEquiv v).pred hw0).succ
  simp only [Fin.succ_pred]

/-- Decompose a rooted tree $\tau \in \mathcal{T}$ into its multiset of one-branch trees
$\sigma \in \mathcal{S}$ meeting at the root. -/
def RootedTree.branches (τ : RootedTree) : Multiset OneBranchTree :=
  let a := Quotient.out τ.1
  have ha : a.IsTree := by
    have h := τ.2
    rwa [← Quotient.out_eq τ.1] at h
  branchMultiset a ha

private theorem RootedTree.branches_mk (a : VectorDiagram) (ha : a.IsTree) :
    RootedTree.branches ⟨FourierDiagram.mk a, ha⟩ = branchMultiset a ha := by
  dsimp only [RootedTree.branches]
  have ⟨f⟩ := Quotient.exact (Quotient.out_eq (FourierDiagram.mk a))
  exact branchMultiset_eq_of_iso _ ha f

theorem graftOneBranchMultiset_branches (τ : RootedTree) :
    graftOneBranchMultiset τ.branches = τ := by
  classical
  rcases τ with ⟨α, hα⟩
  induction α using Quotient.ind with
  | _ a =>
    have ha_tree : a.IsTree := hα
    change graftOneBranchMultiset (RootedTree.branches ⟨FourierDiagram.mk a, ha_tree⟩) =
      ⟨FourierDiagram.mk a, ha_tree⟩
    rw [RootedTree.branches_mk a ha_tree]
    dsimp only [branchMultiset]
    let L : List (a.underlyingGraph.neighborFinset 0) :=
      (a.underlyingGraph.neighborFinset 0).attach.val.toList
    have hL : (L : Multiset (a.underlyingGraph.neighborFinset 0)) =
        (a.underlyingGraph.neighborFinset 0).attach.val :=
      Multiset.coe_toList _
    have hL_nodup : L.Nodup := by
      have hnd : ((a.underlyingGraph.neighborFinset 0).attach.val :
          Multiset (a.underlyingGraph.neighborFinset 0)).Nodup :=
        Multiset.nodup_attach.mpr (a.underlyingGraph.neighborFinset 0).nodup
      rwa [← hL, Multiset.coe_nodup] at hnd
    have hL_mem : ∀ x : a.underlyingGraph.neighborFinset 0, x ∈ L := by
      intro x
      rw [← Multiset.mem_coe, hL]
      exact Finset.mem_attach (a.underlyingGraph.neighborFinset 0) x
    rw [← hL, Multiset.map_coe, graftOneBranchMultiset_coe]
    refine Subtype.ext (Quotient.sound ?_)
    let aSub : Fin L.length → VectorDiagram := fun p ↦
      let v := (L.get p).1
      let hv := (L.get p).2
      let hv0 : v ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).ne.symm
      branchSubdiagram a ha_tree (v.pred hv0)
        (by rw [Fin.succ_pred]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    let fMap : a.underlyingGraph.neighborFinset 0 → OneBranchTree := fun x ↦
      let hv0 : x.1 ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp x.2).ne.symm
      ⟨FourierDiagram.mk (branchSubdiagram a ha_tree (x.1.pred hv0)
        (by rw [Fin.succ_pred]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp x.2)),
        branchSubdiagram_isOneBranchTree a ha_tree _ _⟩
    let eLen : Fin (L.map fMap).length ≃ Fin L.length :=
      { toFun := Fin.cast (List.length_map fMap)
        invFun := Fin.cast (List.length_map fMap).symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hiso_fam : VectorDiagram.Iso (VectorDiagram.graftFamily (fun p ↦
        Quotient.out ((L.map fMap).get p).1)) (VectorDiagram.graftFamily aSub) := by
      refine Classical.choice (vectorDiagram_graftFamily_reindex eLen fun p ↦ ?_)
      have hp_eq : ((L.map fMap).get p).1 = FourierDiagram.mk (aSub (eLen p)) := by
        simp only [List.get_eq_getElem, List.getElem_map, eLen, fMap, aSub]
        rfl
      have hq : Quotient.mk VectorDiagram.isoSetoid (Quotient.out ((L.map fMap).get p).1) =
          Quotient.mk VectorDiagram.isoSetoid (aSub (eLen p)) := by
        rw [Quotient.out_eq, hp_eq]
        rfl
      exact Classical.choice (Quotient.exact hq)
    suffices hmain : Nonempty (VectorDiagram.Iso (VectorDiagram.graftFamily aSub) a) from
      ⟨hiso_fam.trans (Classical.choice hmain)⟩
    let u₀Of (p : Fin L.length) : Fin a.numNonRoot :=
      (L.get p).1.pred ((SimpleGraph.mem_neighborFinset _ _ _).mp (L.get p).2).ne.symm
    have hu₀_adj : ∀ p, a.underlyingGraph.Adj 0 (u₀Of p).succ := fun p ↦ by
      rw [Fin.succ_pred]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (L.get p).2
    have hu₀_inj : Function.Injective u₀Of := fun p₁ p₂ h ↦ by
      have hv : (L.get p₁).1 = (L.get p₂).1 := by
        have := congrArg Fin.succ h
        simpa [u₀Of] using this
      exact hL_nodup.get_inj_iff.mp (Subtype.ext hv)
    have hpart_v : ∀ x : Fin a.numNonRoot, ∃! p : Fin L.length, x ∈ branchVerts a (u₀Of p) := by
      intro x
      obtain ⟨u, hu_adj, hxu⟩ := exists_rootNeighbor_branchVerts ha_tree x
      have hu_mem : u.succ ∈ a.underlyingGraph.neighborFinset 0 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hu_adj
      obtain ⟨p, hp⟩ := List.mem_iff_get.mp (hL_mem ⟨u.succ, hu_mem⟩)
      have hup : u₀Of p = u := Fin.succ_inj.mp (by
        have := congrArg Subtype.val hp; simpa [u₀Of] using this)
      have hxp : x ∈ branchVerts a (u₀Of p) := hup ▸ hxu
      refine ⟨p, hxp, fun q hxq ↦ hu₀_inj ?_⟩
      exact branchVerts_eq_iff_disjoint ha_tree (hu₀_adj q) (hu₀_adj p) hxq hxp
    let eB (p : Fin L.length) :
        { x : Fin a.numNonRoot // x ∈ branchVerts a (u₀Of p) } ≃
          Fin (branchVerts a (u₀Of p)).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let eSig : (Σ p : Fin L.length, Fin (aSub p).numNonRoot) ≃ Fin a.numNonRoot :=
      Equiv.ofBijective
        (fun ⟨p, y⟩ ↦ ((eB p).symm y).1)
        (by
          refine ⟨?_, ?_⟩
          · rintro ⟨p₁, y₁⟩ ⟨p₂, y₂⟩ hEq
            dsimp only at hEq
            have hx1 := ((eB p₁).symm y₁).2
            have hx2 := ((eB p₂).symm y₂).2
            have hp : p₁ = p₂ :=
              (hpart_v ((eB p₁).symm y₁).1).unique hx1 (hEq ▸ hx2)
            subst hp
            exact Sigma.ext rfl (heq_of_eq ((eB p₁).symm.injective (Subtype.ext hEq)))
          · intro x
            obtain ⟨p, hxp, _⟩ := hpart_v x
            exact ⟨⟨p, eB p ⟨x, hxp⟩⟩, by simp⟩)
    let eVert : (Σ p : Fin L.length, Fin (aSub p).numNonRoot) ≃
        Fin (∑ p : Fin L.length, (aSub p).numNonRoot) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eTot : Fin ((VectorDiagram.graftFamily aSub).numNonRoot + 1) ≃ Fin (a.numNonRoot + 1) :=
      { toFun := Fin.cases 0 (fun v ↦ (eSig (eVert.symm v)).succ)
        invFun := Fin.cases 0 (fun x ↦ (eVert (eSig.symm x)).succ)
        left_inv := Fin.cases rfl (fun v ↦ by simp)
        right_inv := Fin.cases rfl (fun x ↦ by simp) }
    have hcomp : ∀ (p : Fin L.length) (v : Fin (a.numNonRoot + 1)),
        v ∈ insert 0 ((branchVerts a (u₀Of p)).map ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩) →
        eTot (graftFamilyIncl aSub p (Fin.cases 0
          (fun x ↦ if hx : x ∈ branchVerts a (u₀Of p) then
            (eB p ⟨x, hx⟩).succ else 0) v)) = v := by
      intro p v hv
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨x, rfl⟩
      · rfl
      · have hx : x ∈ branchVerts a (u₀Of p) := by
          rcases Finset.mem_insert.mp hv with h | h
          · exact False.elim (Fin.succ_ne_zero _ h)
          · obtain ⟨x', hx', hx_eq⟩ := Finset.mem_map.mp h
            exact (Fin.succ_inj.mp hx_eq) ▸ hx'
        simp only [Fin.cases_succ, hx, ↓reduceDIte]
        change (eSig (eVert.symm (eVert ⟨p, eB p ⟨x, hx⟩⟩))).succ = x.succ
        rw [eVert.symm_apply_apply]
        change ((eB p).symm (eB p ⟨x, hx⟩)).1.succ = x.succ
        simp
    have he1_part : ∀ e ∈ a.edges1, ∃! p : Fin L.length,
        ∀ v ∈ e, v ∈ insert 0 ((branchVerts a (u₀Of p)).map
          ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩) := by
      intro e he
      induction e using Sym2.ind with | _ c d =>
      have hcd : a.underlyingGraph.Adj c d := (vectorDiagram_isTree_edges1_iff ha_tree).mpr he
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d', rfl⟩
        · exact False.elim (hcd.ne rfl)
        · have hd_mem : d'.succ ∈ a.underlyingGraph.neighborFinset 0 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hcd
          obtain ⟨p, hp⟩ := List.mem_iff_get.mp (hL_mem ⟨d'.succ, hd_mem⟩)
          have hdp : u₀Of p = d' := Fin.succ_inj.mp (by
            have := congrArg Subtype.val hp; simpa [u₀Of] using this)
          refine ⟨p, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
          · rcases Sym2.mem_iff.mp hv with hv0 | hvd
            · rw [hv0]; exact Finset.mem_insert_self 0 _
            · rw [hvd]
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨d', hdp ▸ mem_branchVerts_self a d', rfl⟩)
          · have hqd := hq d'.succ (Sym2.mem_mk_right _ _)
            rcases Finset.mem_insert.mp hqd with h | h
            · exact False.elim (Fin.succ_ne_zero _ h)
            · obtain ⟨z, hzB, hz_eq⟩ := Finset.mem_map.mp h
              have hdz : d' ∈ branchVerts a (u₀Of q) := (Fin.succ_inj.mp hz_eq) ▸ hzB
              exact hu₀_inj
                (hdp.trans (branchVerts_no_other_rootAdj ha_tree (hu₀_adj q) hdz hcd)).symm
      · obtain ⟨p, hcp, hcp_uniq⟩ := hpart_v c'
        refine ⟨p, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
        · rcases Sym2.mem_iff.mp hv with hvc | hvd
          · rw [hvc]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨c', hcp, rfl⟩)
          · rw [hvd]
            rcases Fin.eq_zero_or_eq_succ d with rfl | ⟨d', rfl⟩
            · exact Finset.mem_insert_self 0 _
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨d', branchVerts_adj_closed hcp hcd, rfl⟩)
        · have hqc := hq c'.succ (Sym2.mem_mk_left _ _)
          rcases Finset.mem_insert.mp hqc with h | h
          · exact False.elim (Fin.succ_ne_zero _ h)
          · obtain ⟨z, hzB, hz_eq⟩ := Finset.mem_map.mp h
            exact hcp_uniq q ((Fin.succ_inj.mp hz_eq) ▸ hzB)
    refine ⟨{
      toEquiv := eTot
      map_root := rfl
      map_edges1 := by
        change (∑ p : Fin L.length, (aSub p).edges1.map (Sym2.map (graftFamilyIncl aSub p))).map
          (Sym2.map eTot) = a.edges1
        rw [multiset_map_finset_sum]
        have hstep : ∀ p : Fin L.length,
            ((aSub p).edges1.map (Sym2.map (graftFamilyIncl aSub p))).map (Sym2.map eTot) =
            edgesIn (insert 0 ((branchVerts a (u₀Of p)).map
              ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)) a.edges1 := by
          intro p
          dsimp only [aSub, branchSubdiagram]
          rw [Multiset.map_map, Multiset.map_map]
          have hid : ∀ e ∈ edgesIn (insert 0 ((branchVerts a (u₀Of p)).map
              ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)) a.edges1,
              (Sym2.map eTot ∘ (Sym2.map (graftFamilyIncl aSub p) ∘
                Sym2.map (Fin.cases 0 (fun x ↦ if hx : x ∈ branchVerts a (u₀Of p) then
                  (eB p ⟨x, hx⟩).succ else 0)))) e = e := by
            intro e he
            have heS := (mem_edgesIn_iff.mp he).2
            induction e using Sym2.ind with | _ x y =>
            simp only [Function.comp_apply, Sym2.map_mk]
            rw [hcomp p x (heS x (Sym2.mem_mk_left _ _)),
              hcomp p y (heS y (Sym2.mem_mk_right _ _))]
          exact (Multiset.map_congr rfl hid).trans (Multiset.map_id' _)
        rw [Finset.sum_congr rfl fun p _ ↦ hstep p]
        clear hstep hcomp eTot eVert eSig
        ext e
        rw [multiset_count_finset_sum]
        by_cases he : e ∈ a.edges1
        · obtain ⟨p₀, hp₀, hp₀_uniq⟩ := he1_part e he
          rw [Finset.sum_eq_single p₀]
          · rw [count_edgesIn_of_mem hp₀]
          · intro q _ hqp
            exact Multiset.count_eq_zero.mpr fun hm ↦
              hqp (hp₀_uniq q (mem_edgesIn_iff.mp hm).2)
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · have hz : ∀ p : Fin L.length,
              (edgesIn (insert 0 ((branchVerts a (u₀Of p)).map
                ⟨Fin.succ, Fin.succ_injective a.numNonRoot⟩)) a.edges1).count e = 0 := fun p ↦
            Multiset.count_eq_zero.mpr fun hm ↦ he (mem_edgesIn_iff.mp hm).1
          rw [Finset.sum_eq_zero fun p _ ↦ hz p, Multiset.count_eq_zero.mpr he]
      map_edges2 := by
        dsimp only [VectorDiagram.graftFamily_edges2, aSub, branchSubdiagram]
        simp [ha_tree.1.1] }⟩

theorem branches_graftOneBranchMultiset (M : Multiset OneBranchTree) :
    (graftOneBranchMultiset M).branches = M := by
  classical
  induction M using Quot.ind with
  | _ L =>
  change (graftOneBranchMultiset (L : Multiset OneBranchTree)).branches = L
  rw [graftOneBranchMultiset_coe]
  dsimp only [graftOneBranchFamily]
  let a : Fin L.length → VectorDiagram := fun p ↦ Quotient.out (L.get p).1
  have ha : ∀ p, (a p).IsOneBranchTree := fun p ↦ by
    have h := (L.get p).2
    rwa [← Quotient.out_eq (L.get p).1] at h
  let G := VectorDiagram.graftFamily a
  have hG : G.IsTree := graftFamily_oneBranchTrees_isTree a ha
  rw [RootedTree.branches_mk G hG]
  let hu₀ : ∀ p : Fin L.length,
      { u : Fin (a p).numNonRoot // (a p).underlyingGraph.Adj 0 u.succ } := fun p ↦
    ⟨(oneBranchTree_unique_rootNeighbor (ha p)).choose,
      (oneBranchTree_unique_rootNeighbor (ha p)).choose_spec.1⟩
  have hadj_G : ∀ p : Fin L.length,
      G.underlyingGraph.Adj 0 (graftFamilyIncl a p (hu₀ p).1.succ) := fun p ↦ by
    have h1 : (a p).underlyingGraph.Adj 0 (hu₀ p).1.succ := (hu₀ p).2
    have he1 : s(0, (hu₀ p).1.succ) ∈ (a p).edges1 :=
      (vectorDiagram_isTree_edges1_iff (ha p).1).mp h1
    refine ⟨(Fin.succ_ne_zero _).symm, Multiset.mem_add.mpr (Or.inl ?_)⟩
    refine Multiset.mem_sum.mpr ⟨p, Finset.mem_univ _, ?_⟩
    exact Multiset.mem_map.mpr ⟨s(0, (hu₀ p).1.succ), he1, rfl⟩
  let fNbr : Fin L.length → G.underlyingGraph.neighborFinset 0 := fun p ↦
    ⟨graftFamilyIncl a p (hu₀ p).1.succ,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj_G p)⟩
  have hbij : Function.Bijective fNbr := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hEq
      have hv : graftFamilyIncl a p₁ (hu₀ p₁).1.succ = graftFamilyIncl a p₂ (hu₀ p₂).1.succ :=
        congrArg Subtype.val hEq
      let eVert : (Σ j : Fin L.length, Fin (a j).numNonRoot) ≃
          Fin (∑ j : Fin L.length, (a j).numNonRoot) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
      exact congrArg Sigma.fst (eVert.injective (Fin.succ_inj.mp hv))
    · intro ⟨w, hw⟩
      have hadj : G.underlyingGraph.Adj 0 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have he1 : s(0, w) ∈ G.edges1 := (vectorDiagram_isTree_edges1_iff hG).mp hadj
      dsimp only [G, VectorDiagram.graftFamily_edges1] at he1
      obtain ⟨p, _, he_p⟩ := Multiset.mem_sum.mp he1
      obtain ⟨e, he, he_eq⟩ := Multiset.mem_map.mp he_p
      induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨hx0, hyw⟩ | ⟨hxw, hy0⟩
      · have hx : x = 0 :=
          (graftFamilyIncl a p).injective (hx0.trans (graftFamilyIncl_zero a p).symm)
        subst hx
        have hy_ne : y ≠ 0 := fun h ↦
          hadj.ne (by rw [← hyw, h, graftFamilyIncl_zero] : (0 : Fin (G.numNonRoot + 1)) = w)
        obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hy_ne
        have hy_adj : (a p).underlyingGraph.Adj 0 y'.succ :=
          (vectorDiagram_isTree_edges1_iff (ha p).1).mpr he
        have hy_eq : y'.succ = (hu₀ p).1.succ := by
          dsimp only [hu₀]
          exact congrArg Fin.succ
            ((oneBranchTree_unique_rootNeighbor (ha p)).choose_spec.2 y' hy_adj)
        refine ⟨p, Subtype.ext ?_⟩
        change graftFamilyIncl a p (hu₀ p).1.succ = w
        rw [← hy_eq, hyw]
      · have hy : y = 0 :=
          (graftFamilyIncl a p).injective (hy0.trans (graftFamilyIncl_zero a p).symm)
        subst hy
        have hx_ne : x ≠ 0 := fun h ↦
          hadj.ne (by rw [← hxw, h, graftFamilyIncl_zero] : (0 : Fin (G.numNonRoot + 1)) = w)
        obtain ⟨x', rfl⟩ := Fin.exists_succ_eq.mpr hx_ne
        have hx_adj : (a p).underlyingGraph.Adj x'.succ 0 :=
          (vectorDiagram_isTree_edges1_iff (ha p).1).mpr he
        have hx_eq : x'.succ = (hu₀ p).1.succ := by
          dsimp only [hu₀]
          exact congrArg Fin.succ
            ((oneBranchTree_unique_rootNeighbor (ha p)).choose_spec.2 x' hx_adj.symm)
        refine ⟨p, Subtype.ext ?_⟩
        change graftFamilyIncl a p (hu₀ p).1.succ = w
        rw [← hx_eq, hxw]
  let eNbr : Fin L.length ≃ G.underlyingGraph.neighborFinset 0 := Equiv.ofBijective fNbr hbij
  have hattach_eq : (G.underlyingGraph.neighborFinset 0).attach.val =
      (Multiset.ofList (List.finRange L.length)).map eNbr := by
    refine (Multiset.Nodup.ext
      (Multiset.nodup_attach.mpr (G.underlyingGraph.neighborFinset 0).nodup)
      ((Multiset.coe_nodup.mpr (List.nodup_finRange L.length)).map eNbr.injective)).mpr fun x ↦ ?_
    simp only [Multiset.mem_map, Multiset.mem_coe, List.mem_finRange, true_and, Finset.mem_val]
    exact ⟨fun _ ↦ ⟨eNbr.symm x, eNbr.apply_symm_apply x⟩,
      fun _ ↦ Finset.mem_attach (G.underlyingGraph.neighborFinset 0) x⟩
  dsimp only [branchMultiset]
  rw [hattach_eq, Multiset.map_map]
  have hL_eq : (L : Multiset OneBranchTree) =
      (Multiset.ofList (List.finRange L.length)).map (fun p ↦ L.get p) := by
    have hlist : L = (List.finRange L.length).map (fun p ↦ L.get p) :=
      List.ext_get (by simp) fun i _ _ ↦ by simp
    conv_lhs => rw [hlist]
    exact (Multiset.map_coe _ _).symm
  rw [hL_eq]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  refine Subtype.ext ?_
  let v_p := (eNbr p).1
  have hv0 : v_p ≠ 0 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (eNbr p).2).ne.symm
  let w₀ := v_p.pred hv0
  have hw₀ : G.underlyingGraph.Adj 0 w₀.succ := by
    simpa [w₀] using (SimpleGraph.mem_neighborFinset _ _ _).mp (eNbr p).2
  have hsub_iso : Nonempty (VectorDiagram.Iso (a p) (branchSubdiagram G hG w₀ hw₀)) := by
    let eVert : (Σ j : Fin L.length, Fin (a j).numNonRoot) ≃
        Fin (∑ j : Fin L.length, (a j).numNonRoot) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    have hw₀_eq : w₀.succ = graftFamilyIncl a p (hu₀ p).1.succ := by simp [w₀, v_p, eNbr, fNbr]
    have hverts_eq : ∀ z : Fin G.numNonRoot,
        z ∈ branchVerts G w₀ ↔ ∃ x : Fin (a p).numNonRoot, z.succ = graftFamilyIncl a p x.succ := by
      intro z
      constructor
      · intro hz
        obtain ⟨q, hq⟩ := branchVerts_walk_of_mem w₀ z hz
        have hreach_z : ∀ {c d : Fin (G.numNonRoot + 1)} (w : G.underlyingGraph.Walk c d),
            0 ∉ w.support → (∃ x : Fin (a p).numNonRoot, c = graftFamilyIncl a p x.succ) →
            ∃ y : Fin (a p).numNonRoot, d = graftFamilyIncl a p y.succ := by
          intro c d w
          induction w with
          | nil => intro _ h; exact h
          | @cons c e d hadj tail ih =>
            intro hnw ⟨xc, hxc⟩
            have he0 : e ≠ 0 := fun h0 ↦ hnw (by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
              right; subst h0; exact SimpleGraph.Walk.start_mem_support tail)
            obtain ⟨e', rfl⟩ := Fin.exists_succ_eq.mpr he0
            have hnt : 0 ∉ tail.support := fun hm ↦ hnw (by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hm)
            have he1 : s(c, e'.succ) ∈ G.edges1 := (vectorDiagram_isTree_edges1_iff hG).mp hadj
            dsimp only [G, VectorDiagram.graftFamily_edges1] at he1
            obtain ⟨r, _, her⟩ := Multiset.mem_sum.mp he1
            obtain ⟨ed, _, hed⟩ := Multiset.mem_map.mp her
            induction ed using Sym2.ind with | _ a₁ b₁ =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hed
            have hnz : ∀ {r : Fin L.length} {u : Fin (a p).numNonRoot}
                {v : Fin ((a r).numNonRoot + 1)},
                graftFamilyIncl a p u.succ = graftFamilyIncl a r v → r = p := by
              intro r u v hEq
              rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
              · exact False.elim (Fin.succ_ne_zero _ hEq)
              · exact (congrArg Sigma.fst (eVert.injective (Fin.succ_inj.mp hEq))).symm
            have hce_range : ∃ ye : Fin (a p).numNonRoot,
                e'.succ = graftFamilyIncl a p ye.succ := by
              rcases hed with ⟨hc1, he1'⟩ | ⟨he1', hc1⟩
              · rw [hxc] at hc1
                have hr := hnz hc1.symm; subst hr
                have hb0 : b₁ ≠ 0 := fun hb ↦ Fin.succ_ne_zero e' (by
                  rw [← he1', hb, graftFamilyIncl_zero])
                obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
                exact ⟨b', he1'.symm⟩
              · rw [hxc] at hc1
                have hr := hnz hc1.symm; subst hr
                have ha0 : a₁ ≠ 0 := fun ha' ↦ Fin.succ_ne_zero e' (by
                  rw [← he1', ha', graftFamilyIncl_zero])
                obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha0
                exact ⟨a', he1'.symm⟩
            exact ih hnt hce_range
        exact hreach_z q hq ⟨(hu₀ p).1, hw₀_eq⟩
      · rintro ⟨x, hx⟩
        refine mem_branchVerts_iff.mpr ?_
        have hrt_a := oneBranchTree_nonRoot_connected (ha p) (hu₀ p).1 x
        have hrt_G : ∀ r s : Fin (a p).numNonRoot,
            Relation.ReflTransGen (fun u v : Fin (a p).numNonRoot ↦
              (a p).underlyingGraph.Adj u.succ v.succ) r s →
            ∀ (rz sz : Fin G.numNonRoot), rz.succ = graftFamilyIncl a p r.succ →
              sz.succ = graftFamilyIncl a p s.succ →
            Relation.ReflTransGen (fun u v : Fin G.numNonRoot ↦
              G.underlyingGraph.Adj u.succ v.succ) rz sz := by
          intro r s h
          induction h with
          | refl =>
            intro rz sz hrz hsz
            exact ((Fin.succ_inj.mp (hrz.trans hsz.symm)) ▸ Relation.ReflTransGen.refl)
          | @tail b c _ hbc ih =>
            intro rz sz hrz hsz
            have hbz0 : graftFamilyIncl a p b.succ ≠ 0 := by
              change (eVert ⟨p, b⟩).succ ≠ 0; exact Fin.succ_ne_zero _
            obtain ⟨bz, hbz⟩ := Fin.exists_succ_eq.mpr hbz0
            have hadj_bc : G.underlyingGraph.Adj bz.succ sz.succ := by
              rw [hbz, hsz]
              have he1 : s(b.succ, c.succ) ∈ (a p).edges1 :=
                (vectorDiagram_isTree_edges1_iff (ha p).1).mp hbc
              refine ⟨fun hEq ↦ hbc.ne ((graftFamilyIncl a p).injective hEq),
                Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr ⟨p, Finset.mem_univ _, ?_⟩))⟩
              exact Multiset.mem_map.mpr ⟨s(b.succ, c.succ), he1, rfl⟩
            exact Relation.ReflTransGen.tail (ih rz bz hrz hbz) hadj_bc
        exact hrt_G (hu₀ p).1 x hrt_a w₀ z hw₀_eq hx
    let B := branchVerts G w₀
    let eB : { z : Fin G.numNonRoot // z ∈ B } ≃ Fin B.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe B)
    let fB (x : Fin (a p).numNonRoot) : Fin B.card :=
      eB ⟨eVert ⟨p, x⟩, (hverts_eq _).mpr ⟨x, rfl⟩⟩
    let gB (y : Fin B.card) : Fin (a p).numNonRoot :=
      ((hverts_eq (eB.symm y).1).mp (eB.symm y).2).choose
    have hgB_spec : ∀ y : Fin B.card,
        (eB.symm y).1.succ = graftFamilyIncl a p (gB y).succ := fun y ↦
      ((hverts_eq (eB.symm y).1).mp (eB.symm y).2).choose_spec
    have hfg : ∀ x, gB (fB x) = x := fun x ↦ by
      have h1 := hgB_spec (fB x)
      simp only [fB, eB.symm_apply_apply] at h1
      exact Fin.succ_inj.mp ((graftFamilyIncl a p).injective h1.symm)
    have hgf : ∀ y, fB (gB y) = y := fun y ↦ by
      have h1 := hgB_spec y
      have h2 : eVert ⟨p, gB y⟩ = (eB.symm y).1 := Fin.succ_inj.mp h1.symm
      dsimp only [fB]
      rw [show (⟨eVert ⟨p, gB y⟩, (hverts_eq _).mpr ⟨gB y, rfl⟩⟩ :
          { z : Fin G.numNonRoot // z ∈ B }) = eB.symm y from Subtype.ext h2,
        eB.apply_symm_apply]
    let eTot : Fin ((a p).numNonRoot + 1) ≃ Fin (B.card + 1) :=
      { toFun := Fin.cases 0 (fun x ↦ (fB x).succ)
        invFun := Fin.cases 0 (fun y ↦ (gB y).succ)
        left_inv := Fin.cases rfl (fun x ↦ by simp [hfg])
        right_inv := Fin.cases rfl (fun y ↦ by simp [hgf]) }
    let S : Finset (Fin (G.numNonRoot + 1)) :=
      insert 0 (B.map ⟨Fin.succ, Fin.succ_injective G.numNonRoot⟩)
    let mapV : Fin (G.numNonRoot + 1) → Fin (B.card + 1) :=
      Fin.cases 0 (fun z ↦ if hz : z ∈ B then (eB ⟨z, hz⟩).succ else 0)
    have hcomp_v : ∀ u : Fin ((a p).numNonRoot + 1),
        mapV (graftFamilyIncl a p u) = eTot u := by
      refine Fin.cases rfl (fun x ↦ ?_)
      change mapV ((eVert ⟨p, x⟩).succ) = (fB x).succ
      dsimp only [mapV]
      have hx : eVert ⟨p, x⟩ ∈ B := (hverts_eq _).mpr ⟨x, rfl⟩
      simp only [Fin.cases_succ, hx, ↓reduceDIte]
      rfl
    have hin_S : ∀ u : Fin ((a p).numNonRoot + 1), graftFamilyIncl a p u ∈ S := by
      refine Fin.cases (Finset.mem_insert_self 0 _) (fun x ↦ ?_)
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨eVert ⟨p, x⟩, (hverts_eq _).mpr ⟨x, rfl⟩, rfl⟩)
    have hedges_eq : (a p).edges1.map (Sym2.map (graftFamilyIncl a p)) = edgesIn S G.edges1 := by
      ext e
      by_cases he : ∃ e₀ ∈ (a p).edges1, e₀.map (graftFamilyIncl a p) = e
      · obtain ⟨e₀, he₀, rfl⟩ := he
        have hallS : ∀ v ∈ e₀.map (graftFamilyIncl a p), v ∈ S := fun v hv ↦ by
          obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv; exact hin_S u
        rw [count_edgesIn_of_mem hallS]
        have heG : e₀.map (graftFamilyIncl a p) ∈ G.edges1 :=
          Multiset.mem_sum.mpr ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he₀⟩
        have hndA : ((a p).edges1.map (Sym2.map (graftFamilyIncl a p))).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (graftFamilyIncl a p).injective) _).mpr
            (ha p).1.1.2.1
        rw [(Multiset.nodup_iff_count_eq_one.mp hndA) _ (Multiset.mem_map_of_mem _ he₀),
          (Multiset.nodup_iff_count_eq_one.mp hG.1.2.1) _ heG]
      · push Not at he
        have hcL : ((a p).edges1.map (Sym2.map (graftFamilyIncl a p))).count e = 0 :=
          Multiset.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨e₀, he₀, hEq⟩ := Multiset.mem_map.mp hm; exact he e₀ he₀ hEq
        have hcR : (edgesIn S G.edges1).count e = 0 := by
          refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
          obtain ⟨heG, heS⟩ := mem_edgesIn_iff.mp hm
          dsimp only [G, VectorDiagram.graftFamily_edges1] at heG
          obtain ⟨q, _, hq⟩ := Multiset.mem_sum.mp heG
          obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hq
          induction e₀ using Sym2.ind with | _ x y =>
          have hnz : x ≠ 0 ∨ y ≠ 0 := by
            by_contra h; push Not at h
            exact (ha q).1.1.2.2 s(x, y) he₀ (by rw [h.1, h.2]; exact Sym2.mk_isDiag_iff.mpr rfl)
          have hqp : q = p := by
            rcases hnz with hnz | hnz
            · obtain ⟨x', rfl⟩ := Fin.exists_succ_eq.mpr hnz
              have hmx := heS _ (sym2_mem_map_of_mem (Sym2.mem_mk_left _ _))
              rcases Finset.mem_insert.mp hmx with h0 | hB
              · exact False.elim (Fin.succ_ne_zero _ h0)
              · obtain ⟨z, hzB, hz_eq⟩ := Finset.mem_map.mp hB
                obtain ⟨z', hz'⟩ := (hverts_eq z).mp hzB
                exact congrArg Sigma.fst (eVert.injective
                  (Fin.succ_inj.mp (hz_eq.symm.trans hz')))
            · obtain ⟨y', rfl⟩ := Fin.exists_succ_eq.mpr hnz
              have hmy := heS _ (sym2_mem_map_of_mem (Sym2.mem_mk_right _ _))
              rcases Finset.mem_insert.mp hmy with h0 | hB
              · exact False.elim (Fin.succ_ne_zero _ h0)
              · obtain ⟨z, hzB, hz_eq⟩ := Finset.mem_map.mp hB
                obtain ⟨z', hz'⟩ := (hverts_eq z).mp hzB
                exact congrArg Sigma.fst (eVert.injective
                  (Fin.succ_inj.mp (hz_eq.symm.trans hz')))
          subst hqp; exact he s(x, y) he₀ rfl
        rw [hcL, hcR]
    refine ⟨{
      toEquiv := eTot
      map_root := rfl
      map_edges1 := by
        change (a p).edges1.map (Sym2.map eTot) = (edgesIn S G.edges1).map (Sym2.map mapV)
        rw [← hedges_eq, Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp_v]
      map_edges2 := by simp [branchSubdiagram, (ha p).1.1.1] }⟩
  exact (Quotient.sound hsub_iso).symm.trans (Quotient.out_eq (L.get p).1)

end TreeForestDecomp

end Papers.arxiv_2404_07881
