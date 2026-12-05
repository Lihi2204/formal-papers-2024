module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2404_07881.CavityBPAMP

/-!
# Montanari's Iterative AMP Algorithm in the Asymptotic Space

Formalizes Section `sec:montanari` (`app-montanari-algo.tex`) of Jones and Pesenti, *"Fourier
Analysis of Iterative Algorithms"* (`arXiv:2404.07881`):

- **Section 1**: Graph-theoretic rooted tree depth (`VectorDiagram.depth`, `FourierDiagram.depth`,
  `RootedTree.depth`, `OneBranchTree.depth`), proving invariance under diagram isomorphism,
  `(extendRootEquiv τ).depth = τ.depth + 1`, and `τ.depth = τ.branches.toFinset.sup depth`.
- **Section 2**: Disjoint-variable factorization of `E_Omega` (`E_Omega_mul_of_disjoint_vars`)
  and depth-support characterization in the Hermite tree basis `omegaExpand`.
- **Section 3**: Montanari's iterative AMP (`iterativeAMP_f`, `iterativeAMP_U`, `iterativeAMP_W`,
  `iterativeAMP_X`, `iterativeAMP_x`), Claim `lem:wt-depths` (`iterativeAMP_depths`), independence
  / martingale properties, and the exact asymptotic objective formula
  $\frac{1}{n}\langle x_T, A x_T \rangle \simeq_\infty 2 \sum_{t=2}^T \mathbb{E}[U_t]
  \mathbb{E}[W_t^2]$ (`iterativeAMP_objective` and `iterativeAMP_objective_approxOTildeHalf`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Tree Depth -/

/-- The depth of a vector diagram: the maximum graph distance from the root `0` in its underlying
simple graph. -/
@[expose] def VectorDiagram.depth (α : VectorDiagram) : ℕ :=
  Finset.univ.sup fun v : Fin (α.numNonRoot + 1) ↦ α.underlyingGraph.dist 0 v

private def vectorDiagram_iso_toSimpleGraphIso {α β : VectorDiagram} (e : α.Iso β) :
    α.underlyingGraph ≃g β.underlyingGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (e.toEquiv u ≠ e.toEquiv v ∧ s(e.toEquiv u, e.toEquiv v) ∈ β.allEdges) ↔
      (u ≠ v ∧ s(u, v) ∈ α.allEdges)
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨fun h ↦ hne (congrArg e.toEquiv h), ?_⟩
      have hall : β.allEdges = α.allEdges.map (Sym2.map e.toEquiv) := by
        dsimp only [VectorDiagram.allEdges_eq]
        rw [Multiset.map_add, e.map_edges1, e.map_edges2]
      rw [hall, Multiset.mem_map] at hmem
      obtain ⟨ed, hed, heq⟩ := hmem
      have hinj : Function.Injective (Sym2.map e.toEquiv) := Sym2.map.injective e.toEquiv.injective
      have hed_eq : ed = s(u, v) := hinj (heq.trans (Sym2.map_mk e.toEquiv u v).symm)
      rwa [← hed_eq]
    · rintro ⟨hne, hmem⟩
      refine ⟨fun h ↦ hne (e.toEquiv.injective h), ?_⟩
      have hall : β.allEdges = α.allEdges.map (Sym2.map e.toEquiv) := by
        dsimp only [VectorDiagram.allEdges_eq]
        rw [Multiset.map_add, e.map_edges1, e.map_edges2]
      rw [hall, Multiset.mem_map]
      exact ⟨s(u, v), hmem, Sym2.map_mk e.toEquiv u v⟩

theorem VectorDiagram.depth_eq_of_iso {α β : VectorDiagram} (e : α.Iso β) :
    α.depth = β.depth := by
  let gIso := vectorDiagram_iso_toSimpleGraphIso e
  have hdist : ∀ v : Fin (α.numNonRoot + 1),
      β.underlyingGraph.dist 0 (e.toEquiv v) = α.underlyingGraph.dist 0 v := by
    intro v
    rw [← e.map_root]
    exact gIso.dist_eq 0 v
  dsimp only [VectorDiagram.depth]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [← hdist v]
    exact Finset.le_sup (f := fun w ↦ β.underlyingGraph.dist 0 w) (Finset.mem_univ (e.toEquiv v))
  · refine Finset.sup_le fun w _ ↦ ?_
    have hw : w = e.toEquiv (e.toEquiv.symm w) := (e.toEquiv.apply_symm_apply w).symm
    rw [hw, hdist (e.toEquiv.symm w)]
    exact Finset.le_sup (f := fun v ↦ α.underlyingGraph.dist 0 v)
      (Finset.mem_univ (e.toEquiv.symm w))

/-- Depth of an isomorphism class of vector diagrams (`FourierDiagram`). -/
@[expose] def FourierDiagram.depth (α : FourierDiagram) : ℕ :=
  Quotient.liftOn α VectorDiagram.depth (fun _ _ ⟨e⟩ ↦ VectorDiagram.depth_eq_of_iso e)

/-- Depth of a rooted tree $\tau \in \mathcal{T}$. -/
@[expose] def RootedTree.depth (τ : RootedTree) : ℕ := τ.1.depth

/-- Depth of a one-branch rooted tree $\sigma \in \mathcal{S}$. -/
@[expose] def OneBranchTree.depth (σ : OneBranchTree) : ℕ := σ.1.depth

@[simp] theorem OneBranchTree.depth_toRootedTree (σ : OneBranchTree) :
    σ.toRootedTree.depth = σ.depth := rfl

@[simp] theorem RootedTree.depth_singleton : RootedTree.singleton.depth = 0 := by
  change VectorDiagram.singleton.depth = 0
  dsimp only [VectorDiagram.depth]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ ?_)
  have hv : v = 0 := Fin.ext (by
    have hlt := v.isLt
    simp only [VectorDiagram.singleton_numNonRoot, Nat.zero_add] at hlt ⊢; omega)
  rw [hv, SimpleGraph.dist_self]

private theorem extendRoot_underlyingGraph_adj_zero_iff (a : VectorDiagram)
    (v : Fin (a.numNonRoot + 2)) :
    a.extendRoot.underlyingGraph.Adj 0 v ↔ v = (0 : Fin (a.numNonRoot + 1)).succ := by
  constructor
  · rintro ⟨hne, hmem⟩
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.extendRoot_edges1,
      VectorDiagram.extendRoot_edges2] at hmem
    rw [Multiset.cons_add, Multiset.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1.symm (Fin.succ_ne_zero _)
    · rw [Multiset.mem_add] at hmem'
      rcases hmem' with hm | hm <;>
      · obtain ⟨e, _, heq⟩ := Multiset.mem_map.mp hm
        induction e using Sym2.ind with | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (Fin.succ_ne_zero _)
        · exact absurd h2 (Fin.succ_ne_zero _)
  · rintro rfl
    refine ⟨(Fin.succ_ne_zero _).symm, ?_⟩
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.extendRoot_edges1,
      VectorDiagram.extendRoot_edges2]
    rw [Multiset.cons_add]
    exact Multiset.mem_cons_self _ _

private theorem extendRoot_underlyingGraph_adj_succ_iff (a : VectorDiagram)
    (u v : Fin (a.numNonRoot + 1)) :
    a.extendRoot.underlyingGraph.Adj u.succ v.succ ↔ a.underlyingGraph.Adj u v := by
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h ↦ hne (congrArg Fin.succ h), ?_⟩
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.extendRoot_edges1,
      VectorDiagram.extendRoot_edges2] at hmem
    rw [Multiset.cons_add, Multiset.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (Fin.succ_ne_zero _)
      · exact absurd h2 (Fin.succ_ne_zero _)
    · dsimp only [VectorDiagram.allEdges_eq]
      rw [Multiset.mem_add] at hmem' ⊢
      rcases hmem' with hm | hm
      · left
        obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
        have he_eq : e = s(u, v) :=
          Sym2.map.injective (Fin.succ_injective _)
            (heq.trans (Sym2.map_mk Fin.succ u v).symm)
        rwa [← he_eq]
      · right
        obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
        have he_eq : e = s(u, v) :=
          Sym2.map.injective (Fin.succ_injective _)
            (heq.trans (Sym2.map_mk Fin.succ u v).symm)
        rwa [← he_eq]
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h ↦ hne (Fin.succ_inj.mp h), ?_⟩
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.extendRoot_edges1,
      VectorDiagram.extendRoot_edges2]
    rw [Multiset.cons_add]
    refine Multiset.mem_cons_of_mem ?_
    dsimp only [VectorDiagram.allEdges_eq] at hmem
    rw [Multiset.mem_add] at hmem ⊢
    rcases hmem with hm | hm
    · left; exact Multiset.mem_map.mpr ⟨s(u, v), hm, Sym2.map_mk Fin.succ u v⟩
    · right; exact Multiset.mem_map.mpr ⟨s(u, v), hm, Sym2.map_mk Fin.succ u v⟩

private theorem walk_no_zero_lift {a : VectorDiagram} :
    ∀ {u v : Fin (a.numNonRoot + 1)}
      (p : a.extendRoot.underlyingGraph.Walk u.succ v.succ),
      (0 : Fin (a.numNonRoot + 2)) ∉ p.support →
      ∃ q : a.underlyingGraph.Walk u v, q.length = p.length := by
  intro u v p
  generalize hu : u.succ = x at p
  generalize hv : v.succ = y at p
  induction p generalizing u v with
  | nil =>
    intro _
    have huv : u = v := Fin.succ_inj.mp (hu.trans hv.symm)
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x z y hxz p' ih =>
    intro h0
    subst hu
    have hz0 : z ≠ 0 := by
      intro hz
      subst hz
      exact h0 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
    obtain ⟨w, rfl⟩ := Fin.exists_succ_eq.mpr hz0
    have hadj : a.underlyingGraph.Adj u w :=
      (extendRoot_underlyingGraph_adj_succ_iff a u w).mp hxz
    have h0' : (0 : Fin (a.numNonRoot + 2)) ∉ p'.support := fun hm ↦
      h0 (List.mem_cons_of_mem _ hm)
    obtain ⟨q', hq'⟩ := ih rfl hv h0'
    exact ⟨SimpleGraph.Walk.cons hadj q', by simp [hq']⟩

private theorem extendRoot_dist_succ (a : VectorDiagram) (hconn : a.underlyingGraph.Connected)
    (v : Fin (a.numNonRoot + 1)) :
    a.extendRoot.underlyingGraph.dist 0 v.succ = a.underlyingGraph.dist 0 v + 1 := by
  let G := a.underlyingGraph
  let G' := a.extendRoot.underlyingGraph
  let hhom : G →g G' :=
    { toFun := Fin.succ
      map_rel' := fun hadj ↦ (extendRoot_underlyingGraph_adj_succ_iff a _ _).mpr hadj }
  have hle : G'.dist 0 v.succ ≤ G.dist 0 v + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 v
    have h01 : G'.Adj 0 (0 : Fin (a.numNonRoot + 1)).succ :=
      (extendRoot_underlyingGraph_adj_zero_iff a _).mpr rfl
    let p' : G'.Walk 0 v.succ := SimpleGraph.Walk.cons h01 (p.map hhom)
    calc G'.dist 0 v.succ ≤ p'.length := SimpleGraph.dist_le p'
      _ = p.length + 1 := by
          simp only [p', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map]
      _ = G.dist 0 v + 1 := by rw [hp]
  have hge : G.dist 0 v + 1 ≤ G'.dist 0 v.succ := by
    have hreach : G'.Reachable 0 v.succ := by
      obtain ⟨p⟩ := hconn 0 v
      exact ⟨SimpleGraph.Walk.cons
        ((extendRoot_underlyingGraph_adj_zero_iff a _).mpr rfl) (p.map hhom)⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hstep : ∀ {w y : Fin (a.numNonRoot + 2)} (r : G'.Walk w y),
        y = v.succ → 0 ∈ r.support → G.dist 0 v + 1 ≤ r.length := by
      intro w y r
      induction r with
      | nil =>
        intro hy h0
        subst hy
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h0
        exact absurd h0.symm (Fin.succ_ne_zero v)
      | @cons x z y hxz r' ih =>
        intro hy h0
        by_cases h0' : (0 : Fin (a.numNonRoot + 2)) ∈ r'.support
        · have := ih hy h0'
          simp only [SimpleGraph.Walk.length_cons]
          omega
        · have hx0 : x = 0 := by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h0
            exact (h0.resolve_right h0').symm
          subst hx0
          have hz1 : z = (0 : Fin (a.numNonRoot + 1)).succ :=
            (extendRoot_underlyingGraph_adj_zero_iff a z).mp hxz
          subst hz1
          subst hy
          obtain ⟨q, hq⟩ := walk_no_zero_lift r' h0'
          have hdist : G.dist 0 v ≤ q.length := SimpleGraph.dist_le q
          simp only [SimpleGraph.Walk.length_cons]
          omega
    rw [← hp]
    exact hstep p rfl (SimpleGraph.Walk.start_mem_support p)
  exact le_antisymm hle hge

theorem OneBranchTree.depth_extendRootEquiv (τ : RootedTree) :
    (extendRootEquiv τ).depth = τ.depth + 1 := by
  rcases τ with ⟨α, hα⟩
  induction α using Quotient.ind with
  | _ a =>
    have ha : a.IsTree := hα
    have h1 : (extendRootEquiv ⟨FourierDiagram.mk a, ha⟩).1 = FourierDiagram.mk a.extendRoot := by
      rw [extendRootEquiv_val]; rfl
    change (extendRootEquiv ⟨FourierDiagram.mk a, ha⟩).1.depth = a.depth + 1
    rw [h1]
    change a.extendRoot.depth = a.depth + 1
    dsimp only [VectorDiagram.depth]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun v _ ↦ ?_
      refine Fin.cases ?_ (fun u ↦ ?_) v
      · simp
      · rw [extendRoot_dist_succ a ha.2.1 u]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun w ↦ a.underlyingGraph.dist 0 w) (Finset.mem_univ u)) 1
    · have hle : Finset.univ.sup (fun u : Fin (a.numNonRoot + 1) ↦
            a.underlyingGraph.dist 0 u) + 1 ≤
          Finset.univ.sup (fun v : Fin (a.numNonRoot + 2) ↦
            a.extendRoot.underlyingGraph.dist 0 v) := by
        have hne : (Finset.univ : Finset (Fin (a.numNonRoot + 1))).Nonempty :=
          ⟨0, Finset.mem_univ 0⟩
        obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup _ hne (fun u ↦ a.underlyingGraph.dist 0 u)
        rw [hu, ← extendRoot_dist_succ a ha.2.1 u]
        exact Finset.le_sup (f := fun v ↦ a.extendRoot.underlyingGraph.dist 0 v)
          (Finset.mem_univ u.succ)
      exact hle

theorem OneBranchTree.depth_pos (σ : OneBranchTree) : 1 ≤ σ.depth := by
  have h := OneBranchTree.depth_extendRootEquiv (extendRootEquiv.symm σ)
  rw [Equiv.apply_symm_apply] at h
  omega

private theorem graftFamilyIncl_inj_nonroot {k : ℕ} (a : Fin k → VectorDiagram)
    {r₁ r₂ : Fin k} {u : Fin ((a r₁).numNonRoot + 1)} {v : Fin ((a r₂).numNonRoot + 1)}
    (hu : u ≠ 0) (heq : graftFamilyIncl a r₁ u = graftFamilyIncl a r₂ v) :
    r₁ = r₂ ∧ HEq u v := by
  obtain ⟨u', rfl⟩ := Fin.exists_succ_eq.mpr hu
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
  · exfalso
    rw [graftFamilyIncl_zero] at heq
    exact Fin.succ_ne_zero _ heq
  · have hsig := (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).injective
      (Fin.succ_inj.mp heq)
    have hr : r₁ = r₂ := congrArg Sigma.fst hsig
    subst hr
    have huv : u' = v' := eq_of_heq (Sigma.mk.inj hsig).2
    subst huv
    exact ⟨rfl, HEq.rfl⟩

private theorem graftFamily_adj_iff {k : ℕ} (a : Fin k → VectorDiagram)
    (r : Fin k) (u v : Fin ((a r).numNonRoot + 1)) :
    (VectorDiagram.graftFamily a).underlyingGraph.Adj
      (graftFamilyIncl a r u) (graftFamilyIncl a r v) ↔ (a r).underlyingGraph.Adj u v := by
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h ↦ hne (congrArg (graftFamilyIncl a r) h), ?_⟩
    have hunz : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (by rw [h.1, h.2])
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.graftFamily_edges1,
      VectorDiagram.graftFamily_edges2] at hmem ⊢
    rw [Multiset.mem_add] at hmem ⊢
    have hmem_sum : ∀ {f : Fin k → Multiset (Sym2 (Fin ((∑ j, (a j).numNonRoot) + 1)))}
        (hf : s(graftFamilyIncl a r u, graftFamilyIncl a r v) ∈ ∑ j : Fin k, f j),
        ∃ j : Fin k, s(graftFamilyIncl a r u, graftFamilyIncl a r v) ∈ f j := by
      intro f hf
      have hlist : ∀ (s : Finset (Fin k)),
          s(graftFamilyIncl a r u, graftFamilyIncl a r v) ∈ ∑ j ∈ s, f j →
          ∃ j ∈ s, s(graftFamilyIncl a r u, graftFamilyIncl a r v) ∈ f j := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Multiset.mem_add]
          rintro (hm | hm)
          · exact ⟨x, Finset.mem_insert_self _ _, hm⟩
          · obtain ⟨j, hj, hmj⟩ := ih hm
            exact ⟨j, Finset.mem_insert_of_mem hj, hmj⟩
      obtain ⟨j, _, hmj⟩ := hlist Finset.univ hf
      exact ⟨j, hmj⟩
    have hmatch : ∀ (j : Fin k) (E : Multiset (Sym2 (Fin ((a j).numNonRoot + 1))))
        (hm : s(graftFamilyIncl a r u, graftFamilyIncl a r v) ∈
          E.map (Sym2.map (graftFamilyIncl a j))),
        r = j ∧ ∃ e ∈ E, Sym2.map (graftFamilyIncl a j) e =
          s(graftFamilyIncl a r u, graftFamilyIncl a r v) := by
      intro j E hm
      obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hm
      induction e using Sym2.ind with | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      have hrj : r = j := by
        rcases hunz with hu0 | hv0
        · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (graftFamilyIncl_inj_nonroot a hu0 h1.symm).1
          · exact (graftFamilyIncl_inj_nonroot a hu0 h2.symm).1
        · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (graftFamilyIncl_inj_nonroot a hv0 h2.symm).1
          · exact (graftFamilyIncl_inj_nonroot a hv0 h1.symm).1
      exact ⟨hrj, s(x, y), he, by rw [Sym2.map_mk, Sym2.eq_iff]; exact heq⟩
    rcases hmem with hm | hm
    · left
      obtain ⟨j, hmj⟩ := hmem_sum hm
      obtain ⟨hrj, e, he, heq⟩ := hmatch j (a j).edges1 hmj
      subst hrj
      have hinj : Function.Injective (graftFamilyIncl a r) := by
        intro x y hxy
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
          · rfl
          · exfalso; rw [graftFamilyIncl_zero] at hxy; exact Fin.succ_ne_zero _ hxy.symm
        · exact eq_of_heq (graftFamilyIncl_inj_nonroot a (Fin.succ_ne_zero x') hxy).2
      have he_eq : e = s(u, v) :=
        Sym2.map.injective hinj (heq.trans (Sym2.map_mk (graftFamilyIncl a r) u v).symm)
      rwa [← he_eq]
    · right
      obtain ⟨j, hmj⟩ := hmem_sum hm
      obtain ⟨hrj, e, he, heq⟩ := hmatch j (a j).edges2 hmj
      subst hrj
      have hinj : Function.Injective (graftFamilyIncl a r) := by
        intro x y hxy
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
          · rfl
          · exfalso; rw [graftFamilyIncl_zero] at hxy; exact Fin.succ_ne_zero _ hxy.symm
        · exact eq_of_heq (graftFamilyIncl_inj_nonroot a (Fin.succ_ne_zero x') hxy).2
      have he_eq : e = s(u, v) :=
        Sym2.map.injective hinj (heq.trans (Sym2.map_mk (graftFamilyIncl a r) u v).symm)
      rwa [← he_eq]
  · rintro ⟨hne, hmem⟩
    have hinj : Function.Injective (graftFamilyIncl a r) := by
      intro x y hxy
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
        · rfl
        · exfalso; rw [graftFamilyIncl_zero] at hxy; exact Fin.succ_ne_zero _ hxy.symm
      · exact eq_of_heq (graftFamilyIncl_inj_nonroot a (Fin.succ_ne_zero x') hxy).2
    refine ⟨fun h ↦ hne (hinj h), ?_⟩
    dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.graftFamily_edges1,
      VectorDiagram.graftFamily_edges2] at hmem ⊢
    rw [Multiset.mem_add] at hmem ⊢
    have hmem_finset_sum : ∀ {ι α : Type} {s : Finset ι} {f : ι → Multiset α} {i : ι} {x : α},
        i ∈ s → x ∈ f i → x ∈ ∑ j ∈ s, f j := by
      intro ι α s f i x hi hx
      classical
      rw [← Finset.add_sum_erase s f hi, Multiset.mem_add]
      exact Or.inl hx
    rcases hmem with hm | hm
    · left
      exact hmem_finset_sum (Finset.mem_univ r)
        (Multiset.mem_map.mpr ⟨s(u, v), hm, Sym2.map_mk (graftFamilyIncl a r) u v⟩)
    · right
      exact hmem_finset_sum (Finset.mem_univ r)
        (Multiset.mem_map.mpr ⟨s(u, v), hm, Sym2.map_mk (graftFamilyIncl a r) u v⟩)

private theorem graftFamily_adj_same_branch {k : ℕ} (a : Fin k → VectorDiagram)
    {r₁ r₂ : Fin k} {u : Fin ((a r₁).numNonRoot + 1)} {v : Fin ((a r₂).numNonRoot + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hadj : (VectorDiagram.graftFamily a).underlyingGraph.Adj
      (graftFamilyIncl a r₁ u) (graftFamilyIncl a r₂ v)) : r₁ = r₂ := by
  have hmem := hadj.2
  dsimp only [VectorDiagram.allEdges_eq, VectorDiagram.graftFamily_edges1,
    VectorDiagram.graftFamily_edges2] at hmem
  have hmem_sum : ∀ {f : Fin k → Multiset (Sym2 (Fin ((∑ j, (a j).numNonRoot) + 1)))}
      (hf : s(graftFamilyIncl a r₁ u, graftFamilyIncl a r₂ v) ∈ ∑ j : Fin k, f j),
      ∃ j : Fin k, s(graftFamilyIncl a r₁ u, graftFamilyIncl a r₂ v) ∈ f j := by
    intro f hf
    have hlist : ∀ (s : Finset (Fin k)),
        s(graftFamilyIncl a r₁ u, graftFamilyIncl a r₂ v) ∈ ∑ j ∈ s, f j →
        ∃ j ∈ s, s(graftFamilyIncl a r₁ u, graftFamilyIncl a r₂ v) ∈ f j := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Multiset.mem_add]
        rintro (hm | hm)
        · exact ⟨x, Finset.mem_insert_self _ _, hm⟩
        · obtain ⟨j, hj, hmj⟩ := ih hm
          exact ⟨j, Finset.mem_insert_of_mem hj, hmj⟩
    obtain ⟨j, _, hmj⟩ := hlist Finset.univ hf
    exact ⟨j, hmj⟩
  have hfrom : ∀ (j : Fin k) (E : Multiset (Sym2 (Fin ((a j).numNonRoot + 1)))),
      s(graftFamilyIncl a r₁ u, graftFamilyIncl a r₂ v) ∈
        E.map (Sym2.map (graftFamilyIncl a j)) → r₁ = r₂ := by
    intro j E hm
    obtain ⟨e, _, heq⟩ := Multiset.mem_map.mp hm
    induction e using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr1 := (graftFamilyIncl_inj_nonroot a hu h1.symm).1
      have hr2 := (graftFamilyIncl_inj_nonroot a hv h2.symm).1
      exact hr1.trans hr2.symm
    · have hr1 := (graftFamilyIncl_inj_nonroot a hu h2.symm).1
      have hr2 := (graftFamilyIncl_inj_nonroot a hv h1.symm).1
      exact hr1.trans hr2.symm
  rcases Multiset.mem_add.mp hmem with hm | hm
  · obtain ⟨j, hmj⟩ := hmem_sum hm; exact hfrom j (a j).edges1 hmj
  · obtain ⟨j, hmj⟩ := hmem_sum hm; exact hfrom j (a j).edges2 hmj

private theorem graftFamily_surj_nonroot {k : ℕ} (a : Fin k → VectorDiagram)
    (w : Fin ((∑ j, (a j).numNonRoot) + 1)) (hw : w ≠ 0) :
    ∃ (r : Fin k) (u : Fin ((a r).numNonRoot + 1)), u ≠ 0 ∧ graftFamilyIncl a r u = w := by
  obtain ⟨w', rfl⟩ := Fin.exists_succ_eq.mpr hw
  let e := Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma] :
    Fintype.card (Σ j : Fin k, Fin (a j).numNonRoot) = ∑ j : Fin k, (a j).numNonRoot)
  rcases h : e.symm w' with ⟨r, u'⟩
  refine ⟨r, u'.succ, Fin.succ_ne_zero u', ?_⟩
  change (e ⟨r, u'⟩).succ = w'.succ
  rw [← h, e.apply_symm_apply]

private theorem graftFamily_walk_no_zero_lift {k : ℕ} (a : Fin k → VectorDiagram)
    (r : Fin k) :
    ∀ {u v : Fin ((a r).numNonRoot + 1)} (_ : u ≠ 0) (_ : v ≠ 0)
      (p : (VectorDiagram.graftFamily a).underlyingGraph.Walk
        (graftFamilyIncl a r u) (graftFamilyIncl a r v)),
      (0 : Fin ((∑ j, (a j).numNonRoot) + 1)) ∉ p.support →
      ∃ q : (a r).underlyingGraph.Walk u v, q.length = p.length := by
  intro u v hu hv p
  generalize hx : graftFamilyIncl a r u = x at p
  generalize hy : graftFamilyIncl a r v = y at p
  induction p generalizing u v with
  | nil =>
    intro _
    have huv : u = v := eq_of_heq (graftFamilyIncl_inj_nonroot a hu (hx.trans hy.symm)).2
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x z y hxz p' ih =>
    intro h0
    subst hx
    have hz0 : z ≠ 0 := fun hz ↦ by
      subst hz
      exact h0 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
    obtain ⟨r', w, hw, rfl⟩ := graftFamily_surj_nonroot a z hz0
    have hr' : r = r' := graftFamily_adj_same_branch a hu hw hxz
    subst hr'
    have hadj : (a r).underlyingGraph.Adj u w := (graftFamily_adj_iff a r u w).mp hxz
    have h0' : (0 : Fin ((∑ j, (a j).numNonRoot) + 1)) ∉ p'.support := fun hm ↦
      h0 (List.mem_cons_of_mem _ hm)
    obtain ⟨q', hq'⟩ := ih hw hv rfl hy h0'
    exact ⟨SimpleGraph.Walk.cons hadj q', by simp [hq']⟩

private theorem graftFamily_dist_incl {k : ℕ} (a : Fin k → VectorDiagram)
    (ha : ∀ r, (a r).underlyingGraph.Connected)
    (r : Fin k) (v : Fin ((a r).numNonRoot + 1)) :
    (VectorDiagram.graftFamily a).underlyingGraph.dist 0 (graftFamilyIncl a r v) =
      (a r).underlyingGraph.dist 0 v := by
  let G := (a r).underlyingGraph
  let G' := (VectorDiagram.graftFamily a).underlyingGraph
  let hhom : G →g G' :=
    { toFun := graftFamilyIncl a r
      map_rel' := fun hadj ↦ (graftFamily_adj_iff a r _ _).mpr hadj }
  have hle : G'.dist 0 (graftFamilyIncl a r v) ≤ G.dist 0 v := by
    obtain ⟨p, hp⟩ := (ha r).exists_walk_length_eq_dist 0 v
    have h0 : graftFamilyIncl a r 0 = 0 := graftFamilyIncl_zero a r
    rw [← h0, ← hp]
    have hdist : G'.dist (graftFamilyIncl a r 0) (graftFamilyIncl a r v) ≤
        (p.map hhom).length := SimpleGraph.dist_le (p.map hhom)
    simpa using hdist
  have hge : G.dist 0 v ≤ G'.dist 0 (graftFamilyIncl a r v) := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hreach : G'.Reachable 0 (graftFamilyIncl a r v) := by
        obtain ⟨p⟩ := ha r 0 v
        rw [← graftFamilyIncl_zero a r]
        exact ⟨p.map hhom⟩
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hstep : ∀ {w y : Fin ((∑ j, (a j).numNonRoot) + 1)}
          (q : G'.Walk w y),
          y = graftFamilyIncl a r v → 0 ∈ q.support → G.dist 0 v ≤ q.length := by
        intro w y q
        induction q with
        | nil =>
          intro hy h0
          subst hy
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h0
          obtain ⟨v', rfl⟩ := Fin.exists_succ_eq.mpr hv0
          exact absurd h0.symm (Fin.succ_ne_zero _)
        | @cons x z y hxz q' ih =>
          intro hy h0
          by_cases h0' : (0 : Fin ((∑ j, (a j).numNonRoot) + 1)) ∈ q'.support
          · have := ih hy h0'; simp only [SimpleGraph.Walk.length_cons]; omega
          · have hx0 : x = 0 := by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h0
              exact (h0.resolve_right h0').symm
            subst hx0
            subst hy
            have hz0 : z ≠ 0 := hxz.ne.symm
            obtain ⟨r', u, hu, rfl⟩ := graftFamily_surj_nonroot a z hz0
            have hrr' : r' = r := by
              have hlast : ∀ {a1 a2 : Fin ((∑ j, (a j).numNonRoot) + 1)}
                  (wlk : G'.Walk a1 a2), (0 : Fin ((∑ j, (a j).numNonRoot) + 1)) ∉ wlk.support →
                  ∀ {s1 s2 : Fin k} {u1 : Fin ((a s1).numNonRoot + 1)}
                    {u2 : Fin ((a s2).numNonRoot + 1)},
                    u1 ≠ 0 → u2 ≠ 0 →
                    a1 = graftFamilyIncl a s1 u1 → a2 = graftFamilyIncl a s2 u2 → s1 = s2 := by
                intro a1 a2 wlk
                induction wlk with
                | nil =>
                  intro _ s1 s2 u1 u2 hu1 _ h1 h2
                  exact (graftFamilyIncl_inj_nonroot a hu1 (h1.symm.trans h2)).1
                | @cons b1 b2 b3 hb wlk' ihw =>
                  intro hb0 s1 s2 u1 u2 hu1 hu2 h1 h2
                  subst h1
                  have hb20 : b2 ≠ 0 := fun hz ↦ by
                    subst hz
                    exact hb0 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wlk'))
                  obtain ⟨s', u', hu', rfl⟩ := graftFamily_surj_nonroot a b2 hb20
                  have hs1 : s1 = s' := graftFamily_adj_same_branch a hu1 hu' hb
                  have hs2 : s' = s2 := ihw (fun hm ↦ hb0 (List.mem_cons_of_mem _ hm))
                    hu' hu2 rfl h2
                  exact hs1.trans hs2
              exact hlast q' h0' hu hv0 rfl rfl
            cases hrr'
            have hadj0 : G.Adj 0 u := by
              rw [← graftFamilyIncl_zero a r] at hxz
              exact (graftFamily_adj_iff a r 0 u).mp hxz
            obtain ⟨q1, hq1⟩ := graftFamily_walk_no_zero_lift a r hu hv0 q' h0'
            have hdist : G.dist 0 v ≤ (SimpleGraph.Walk.cons hadj0 q1).length :=
              SimpleGraph.dist_le _
            simp only [SimpleGraph.Walk.length_cons, hq1] at hdist ⊢
            exact hdist
      rw [← hp]
      exact hstep p rfl (SimpleGraph.Walk.start_mem_support p)
  exact le_antisymm hle hge

/-- **Branch characterization of tree depth**: the depth of a rooted tree $\tau \in \mathcal{T}$ is
the supremum of the depths of its one-branch subtrees $\sigma \in \tau.\mathrm{branches}$. -/
theorem RootedTree.depth_eq_sup_branches (τ : RootedTree) :
    τ.depth = τ.branches.toFinset.sup OneBranchTree.depth := by
  classical
  have hg := graftOneBranchMultiset_branches τ
  let L : List OneBranchTree := τ.branches.toList
  have hL : (L : Multiset OneBranchTree) = τ.branches := Multiset.coe_toList _
  conv_lhs => rw [← hg, ← hL, graftOneBranchMultiset_coe]
  rw [← hL]
  let a : Fin L.length → VectorDiagram := fun r ↦ Quotient.out (L.get r).1
  have ha : ∀ r, (a r).IsTree := fun r ↦ by
    have h := (L.get r).isTree
    change (Quotient.out (L.get r).1).IsTree
    rwa [← Quotient.out_eq (L.get r).1] at h
  have ha_depth : ∀ r, (a r).depth = (L.get r).depth := fun r ↦ by
    change FourierDiagram.depth (FourierDiagram.mk (Quotient.out (L.get r).1)) = (L.get r).1.depth
    rw [show FourierDiagram.mk (Quotient.out (L.get r).1) = (L.get r).1 from Quotient.out_eq _]
  have hgf_depth : (graftOneBranchFamily fun p ↦ L.get p).depth =
      (VectorDiagram.graftFamily a).depth := by
    rw [RootedTree.depth, graftOneBranchFamily_val]
    rfl
  rw [hgf_depth]
  refine le_antisymm ?_ ?_
  · dsimp only [VectorDiagram.depth]
    refine Finset.sup_le fun w _ ↦ ?_
    by_cases hw0 : w = 0
    · subst hw0; simp
    · obtain ⟨r, u, _, rfl⟩ := graftFamily_surj_nonroot a w hw0
      rw [graftFamily_dist_incl a (fun j ↦ (ha j).2.1) r u]
      have h1 : (a r).underlyingGraph.dist 0 u ≤ (a r).depth :=
        Finset.le_sup (f := fun v ↦ (a r).underlyingGraph.dist 0 v) (Finset.mem_univ u)
      rw [ha_depth r] at h1
      have hmem : L.get r ∈ (L : Multiset OneBranchTree).toFinset :=
        Multiset.mem_toFinset.mpr (Multiset.mem_coe.mpr (List.get_mem L r))
      exact h1.trans (Finset.le_sup (f := OneBranchTree.depth) hmem)
  · refine Finset.sup_le fun σ hσ ↦ ?_
    have hσL : σ ∈ L := Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hσ)
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hσL
    rw [← ha_depth r]
    dsimp only [VectorDiagram.depth]
    refine Finset.sup_le fun u _ ↦ ?_
    rw [← graftFamily_dist_incl a (fun j ↦ (ha j).2.1) r u]
    exact Finset.le_sup (f := fun w ↦ (VectorDiagram.graftFamily a).underlyingGraph.dist 0 w)
      (Finset.mem_univ (graftFamilyIncl a r u))

/-! ### Section 2: Disjoint-Variable Factorization and Depth Support in `OmegaSpace` -/

/-- If two elements $X, Y \in \Omega$ depend on disjoint sets of independent Gaussian coordinates
`OneBranchTree`, then $\mathbb{E}_\Omega[X Y] = \mathbb{E}_\Omega[X] \mathbb{E}_\Omega[Y]$. -/
theorem E_Omega_mul_of_disjoint_vars (X Y : OmegaSpace)
    (hdisj : Disjoint X.vars Y.vars) :
    E_Omega (X * Y) = E_Omega X * E_Omega Y := by
  classical
  have hmono : ∀ (d₁ d₂ : OneBranchTree →₀ ℕ) (c₁ c₂ : ℝ),
      Disjoint d₁.support d₂.support →
      E_Omega (MvPolynomial.monomial d₁ c₁ * MvPolynomial.monomial d₂ c₂) =
        E_Omega (MvPolynomial.monomial d₁ c₁) * E_Omega (MvPolynomial.monomial d₂ c₂) := by
    intro d₁ d₂ c₁ c₂ hd
    rw [MvPolynomial.monomial_mul_monomial, E_Omega_monomial, E_Omega_monomial, E_Omega_monomial]
    have hsupp : (d₁ + d₂).support = d₁.support ∪ d₂.support := by
      ext σ
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
      omega
    rw [hsupp, Finset.prod_union hd]
    have hp1 : (∏ σ ∈ d₁.support, ∫ z : ℝ, z ^ (d₁ + d₂) σ ∂gaussianReal 0 (σ.1.autCard : ℝ≥0)) =
        ∏ σ ∈ d₁.support, ∫ z : ℝ, z ^ d₁ σ ∂gaussianReal 0 (σ.1.autCard : ℝ≥0) := by
      refine Finset.prod_congr rfl fun σ hσ ↦ ?_
      have h2 : σ ∉ d₂.support := Finset.disjoint_left.mp hd hσ
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp h2, add_zero]
    have hp2 : (∏ σ ∈ d₂.support, ∫ z : ℝ, z ^ (d₁ + d₂) σ ∂gaussianReal 0 (σ.1.autCard : ℝ≥0)) =
        ∏ σ ∈ d₂.support, ∫ z : ℝ, z ^ d₂ σ ∂gaussianReal 0 (σ.1.autCard : ℝ≥0) := by
      refine Finset.prod_congr rfl fun σ hσ ↦ ?_
      have h1 : σ ∉ d₁.support := Finset.disjoint_right.mp hd hσ
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp h1, zero_add]
    rw [hp1, hp2]
    ring
  conv_lhs => rw [X.as_sum, Y.as_sum]
  conv_rhs => rw [X.as_sum, Y.as_sum]
  rw [Finset.sum_mul, E_Omega_sum, E_Omega_sum, E_Omega_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, E_Omega_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd : Disjoint d₁.support d₂.support := by
    refine Finset.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ ?_
    have hv₁ : σ ∈ X.vars := (MvPolynomial.mem_vars_iff_mem_support σ).mpr ⟨d₁, hd₁, hσ₁⟩
    have hv₂ : σ ∈ Y.vars := (MvPolynomial.mem_vars_iff_mem_support σ).mpr ⟨d₂, hd₂, hσ₂⟩
    exact Finset.disjoint_left.mp hdisj hv₁ hv₂
  exact hmono d₁ d₂ (X.coeff d₁) (Y.coeff d₂) hd

/-- Single-coordinate expectation of a positive-degree Hermite polynomial vanishes:
$\mathbb{E}_\Omega[H_k(X_\sigma; |\mathrm{Aut}(\sigma)|)] = 0$ for $k \ge 1$. -/
private theorem E_Omega_aeval_genHermitePoly_eq_zero (σ : OneBranchTree) {k : ℕ} (hk : 1 ≤ k) :
    E_Omega (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
      (genHermitePoly k (σ.1.autCard : ℝ))) = 0 := by
  classical
  let M : Multiset OneBranchTree := Multiset.replicate k σ
  let τ : RootedTree := graftOneBranchMultiset M
  have hbr : τ.branches = M := branches_graftOneBranchMultiset M
  have htoFinset : M.toFinset = {σ} := by
    ext x
    simp only [M, Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by omega, hx⟩⟩
  have hcount : M.count σ = k := Multiset.count_replicate_self σ k
  have hZ : ZInf τ = Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
      (genHermitePoly k (σ.1.autCard : ℝ)) := by
    dsimp only [ZInf_eq]
    rw [hbr, htoFinset, Finset.prod_singleton, hcount]
  have hne : τ ≠ RootedTree.singleton := by
    intro h
    have hbr0 := congrArg RootedTree.branches h
    rw [hbr, RootedTree.branches_singleton] at hbr0
    have hcard := congrArg Multiset.card hbr0
    simp only [M, Multiset.card_replicate, Multiset.card_zero] at hcard
    omega
  rw [← hZ]
  exact E_Omega_ZInf_eq_zero_of_ne_singleton τ hne

/-- If a rooted tree $\tau$ has a branch $\sigma_0$ not appearing in $X.\mathrm{vars}$, then
$\mathrm{omegaCoeff}\, X\, \tau = 0$. -/
theorem omegaCoeff_eq_zero_of_branch_not_mem_vars (X : OmegaSpace) (τ : RootedTree)
    (σ₀ : OneBranchTree) (hσ₀ : σ₀ ∈ τ.branches)
    (hnot : σ₀ ∉ X.vars) :
    omegaCoeff X τ = 0 := by
  classical
  let k : ℕ := τ.branches.count σ₀
  have hk : 1 ≤ k := Multiset.count_pos.mpr hσ₀
  let H : OmegaSpace := Polynomial.aeval (MvPolynomial.X σ₀ : OmegaSpace)
    (genHermitePoly k (σ₀.1.autCard : ℝ))
  let R : OmegaSpace := ∏ σ ∈ τ.branches.toFinset.erase σ₀,
    Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
      (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))
  have hZ_split : ZInf τ = H * R := by
    dsimp only [ZInf_eq, H, R, k]
    exact (Finset.mul_prod_erase τ.branches.toFinset _ (Multiset.mem_toFinset.mpr hσ₀)).symm
  have hR_not : σ₀ ∉ R.vars := by
    intro hmem
    have hsub : R.vars ⊆ (τ.branches.toFinset.erase σ₀).biUnion (fun σ ↦
        (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
          (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))).vars) := by
      dsimp only [R]
      induction (τ.branches.toFinset.erase σ₀) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.biUnion_insert]
        exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)
    obtain ⟨σ, hσ_er, hσ_mem⟩ := Finset.mem_biUnion.mp (hsub hmem)
    have hσ_sub : (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
        (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))).vars ⊆ {σ} := by
      let p := genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)
      intro v hv
      have hpeq : Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) p =
          p.sum fun d c ↦ MvPolynomial.C c * (MvPolynomial.X σ : OmegaSpace) ^ d := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        rfl
      rw [hpeq] at hv
      have hvs := MvPolynomial.vars_sum_subset _ _ hv
      obtain ⟨d, _, hvd⟩ := Finset.mem_biUnion.mp hvs
      have hvm := MvPolynomial.vars_mul _ _ hvd
      rcases Finset.mem_union.mp hvm with hvc | hvx
      · exact absurd hvc (by simp)
      · exact Finset.mem_singleton.mpr (by
          have := MvPolynomial.vars_pow (MvPolynomial.X σ : OmegaSpace) d hvx
          simpa using this)
    have heq : σ₀ = σ := Finset.mem_singleton.mp (hσ_sub hσ_mem)
    exact (Finset.mem_erase.mp hσ_er).1 heq.symm
  have hdisj : Disjoint (X * R).vars H.vars := by
    refine Finset.disjoint_right.mpr fun v hv hXR ↦ ?_
    have hv_eq : v = σ₀ := by
      have hv_sub : H.vars ⊆ {σ₀} := by
        let p := genHermitePoly k (σ₀.1.autCard : ℝ)
        have hpeq : H =
            p.sum fun d c ↦ MvPolynomial.C c * (MvPolynomial.X σ₀ : OmegaSpace) ^ d := by
          dsimp only [H, p]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
          rfl
        intro w hw
        rw [hpeq] at hw
        obtain ⟨d, _, hwd⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hw)
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwd) with hwc | hwx
        · exact absurd hwc (by simp)
        · exact Finset.mem_singleton.mpr (by
            have := MvPolynomial.vars_pow (MvPolynomial.X σ₀ : OmegaSpace) d hwx
            simpa using this)
      exact Finset.mem_singleton.mp (hv_sub hv)
    subst hv_eq
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul X R hXR) with hX | hR
    · exact hnot hX
    · exact hR_not hR
  simp only [omegaCoeff_eq]
  have hprod : X * ZInf τ = (X * R) * H := by rw [hZ_split]; ring
  rw [hprod, E_Omega_mul_of_disjoint_vars (X * R) H hdisj,
    E_Omega_aeval_genHermitePoly_eq_zero σ₀ hk, mul_zero, zero_div]

/-- If every coordinate $\sigma \in X.\mathrm{vars}$ has $\sigma.\mathrm{depth} \le d$, then every
rooted tree $\tau$ in `(omegaExpand X).support` has $\tau.\mathrm{depth} \le d$. -/
theorem omegaExpand_depth_le_of_vars {X : OmegaSpace} {d : ℕ}
    (hX : ∀ σ ∈ X.vars, σ.depth ≤ d) :
    ∀ τ ∈ (omegaExpand X).support, τ.depth ≤ d := by
  classical
  intro τ hτ
  rw [RootedTree.depth_eq_sup_branches]
  refine Finset.sup_le fun σ hσ ↦ ?_
  by_contra hgt
  push Not at hgt
  have hnot : σ ∉ X.vars := fun hm ↦ by have := hX σ hm; omega
  have h0 : omegaCoeff X τ = 0 :=
    omegaCoeff_eq_zero_of_branch_not_mem_vars X τ σ (Multiset.mem_toFinset.mp hσ) hnot
  exact (Finsupp.mem_support_iff.mp hτ) (by simpa [omegaExpand_apply] using h0)

/-- Variables of `MvPolynomial.aeval g p` lie in the union of `(g r).vars`. -/
private theorem vars_aeval_subset {ι : Type*} [Fintype ι]
    (g : ι → OmegaSpace) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.aeval g p).vars ⊆ Finset.univ.biUnion fun r : ι ↦ (g r).vars := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb =>
    rw [map_add]
    exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ha hb)
  | mul_X a r ha =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ha ?_)
    exact Finset.subset_biUnion_of_mem (fun j : ι ↦ (g j).vars) (Finset.mem_univ r)

/-! ### Section 3: Montanari's Iterative AMP (`sec:montanari`, `lem:wt-depths`) -/

/-- The AMP nonlinearity family $f_t(w_0, \dots, w_t)$ for Montanari's iterative AMP (`eq:iamp`):
$f_0(w_0) = 1$ (so $W_1 = (U_0 W_0)^+ = 1^+$), and
$f_{t+1}(w_0, \dots, w_{t+1}) = w_{t+1} \cdot u_{t+1}(w_0, \dots, w_t)$. -/
@[expose] noncomputable def iterativeAMP_f
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) : ∀ t : ℕ, MvPolynomial (Fin (t + 1)) ℝ
  | 0 => 1
  | t + 1 => MvPolynomial.X (Fin.last (t + 1)) * MvPolynomial.rename Fin.castSucc (u (t + 1))

/-- The asymptotic Gaussian iterates $W_t \in \Omega$ of iterative AMP: $W_0 = 1$,
$W_{t+1} = (U_t W_t)^+$. -/
@[expose] noncomputable def iterativeAMP_W
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (t : ℕ) : OmegaSpace :=
  ampState (iterativeAMP_f u) t

/-- The asymptotic predictable scaling coefficients $U_t \in \Omega$:
$U_0 = 1$ and $U_t = u_t(W_0, \dots, W_{t-1})$ for $t \ge 1$. -/
@[expose] noncomputable def iterativeAMP_U
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) : ℕ → OmegaSpace
  | 0 => 1
  | t + 1 => MvPolynomial.aeval (fun r : Fin (t + 1) ↦ iterativeAMP_W u r.1) (u (t + 1))

/-- The asymptotic iterative AMP trajectory $X_T = \sum_{s=1}^T U_s W_s \in \Omega$. -/
@[expose] noncomputable def iterativeAMP_X
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) : OmegaSpace :=
  ∑ s ∈ Finset.Icc 1 T, iterativeAMP_U u s * iterativeAMP_W u s

/-- The finite-$n$ iterative AMP candidate output
$x_T = \sum_{s=1}^T f_s(w^0, \dots, w^s) = \sum_{s=1}^T u_s(w^0, \dots, w^{s-1}) \odot w^s$. -/
@[expose] noncomputable def iterativeAMP_x
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ s ∈ Finset.Icc 1 T,
    MvPolynomial.aeval (fun r : Fin (s + 1) ↦ ampW (iterativeAMP_f u) r.1 n A i)
      (iterativeAMP_f u s)

@[simp] theorem iterativeAMP_W_zero (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) :
    iterativeAMP_W u 0 = 1 :=
  ampState_zero _

theorem bpMsgState_iterativeAMP_eq (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (t : ℕ) :
    bpMsgState (iterativeAMP_f u) t = iterativeAMP_U u t * iterativeAMP_W u t := by
  cases t with
  | zero =>
    simp [bpMsgState_eq, iterativeAMP_f, iterativeAMP_U, iterativeAMP_W]
  | succ t =>
    dsimp only [bpMsgState_eq, iterativeAMP_f, iterativeAMP_U, iterativeAMP_W]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    simp only [Fin.val_last, Function.comp_def, Fin.val_castSucc]
    ring

theorem iterativeAMP_W_succ (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (t : ℕ) :
    iterativeAMP_W u (t + 1) = plusOp (iterativeAMP_U u t * iterativeAMP_W u t) := by
  rw [iterativeAMP_W, ampState_succ, bpMsgState_iterativeAMP_eq]

/-- **Claim `lem:wt-depths`** (`app-montanari-algo.tex`): for every $t \ge 1$,
1. Every coordinate $\sigma \in (U_t).\mathrm{vars}$ has $\sigma.\mathrm{depth} \le t - 1$, and
   every rooted tree $\tau$ in `(omegaExpand (U_t)).support` has $\tau.\mathrm{depth} \le t - 1$;
2. $W_t$ lies in the linear span of one-branch trees $\sigma \in \mathcal{S}$ of depth **exact**
   $t$ (in particular, every $\sigma \in (W_t).\mathrm{vars}$ has $\sigma.\mathrm{depth} = t$). -/
theorem iterativeAMP_depths (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) :
    ∀ t : ℕ, 1 ≤ t →
      (∀ σ ∈ (iterativeAMP_U u t).vars, σ.depth ≤ t - 1) ∧
      (∀ τ ∈ (omegaExpand (iterativeAMP_U u t)).support, τ.depth ≤ t - 1) ∧
      ∃ S : Finset OneBranchTree, ∃ c : OneBranchTree → ℝ,
        (∀ σ ∈ S, σ.depth = t) ∧
        iterativeAMP_W u t = ∑ σ ∈ S, c σ • MvPolynomial.X σ := by
  classical
  have hmain : ∀ t : ℕ,
      (∀ σ ∈ (iterativeAMP_W u t).vars, σ.depth = t) ∧
      (1 ≤ t →
        (∀ σ ∈ (iterativeAMP_U u t).vars, σ.depth ≤ t - 1) ∧
        (∀ τ ∈ (omegaExpand (iterativeAMP_U u t)).support, τ.depth ≤ t - 1) ∧
        ∃ S : Finset OneBranchTree, ∃ c : OneBranchTree → ℝ,
          (∀ σ ∈ S, σ.depth = t) ∧
          iterativeAMP_W u t = ∑ σ ∈ S, c σ • MvPolynomial.X σ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨fun σ hσ ↦ ?_, fun h ↦ by omega⟩
        rw [iterativeAMP_W_zero] at hσ
        exact absurd hσ (by simp)
      | succ k =>
        have hU_vars : ∀ σ ∈ (iterativeAMP_U u (k + 1)).vars, σ.depth ≤ k := by
          intro σ hσ
          dsimp only [iterativeAMP_U] at hσ
          obtain ⟨r, _, hσr⟩ := Finset.mem_biUnion.mp (vars_aeval_subset _ (u (k + 1)) hσ)
          have hr_eq := (ih r.1 r.isLt).1 σ hσr
          omega
        have hU_supp : ∀ τ ∈ (omegaExpand (iterativeAMP_U u (k + 1))).support, τ.depth ≤ k :=
          omegaExpand_depth_le_of_vars hU_vars
        have hW_span : ∃ S : Finset OneBranchTree, ∃ c : OneBranchTree → ℝ,
            (∀ σ ∈ S, σ.depth = k + 1) ∧
            iterativeAMP_W u (k + 1) = ∑ σ ∈ S, c σ • MvPolynomial.X σ := by
          cases k with
          | zero =>
            rw [iterativeAMP_W_succ, iterativeAMP_U, iterativeAMP_W_zero, mul_one,
              ← ZInf_singleton, plusOp_ZInf]
            refine ⟨{extendRootEquiv RootedTree.singleton}, fun _ ↦ 1, ?_, by simp⟩
            intro σ hσ
            rw [Finset.mem_singleton.mp hσ, OneBranchTree.depth_extendRootEquiv,
              RootedTree.depth_singleton]
          | succ m =>
            have hm_pos : 1 ≤ m + 1 := by omega
            obtain ⟨hUm_vars, _, Sm, cm, hSm_depth, hWm_eq⟩ := (ih (m + 1) (by omega)).2 hm_pos
            -- Every tree in omegaExpand (U_{m+1} * W_{m+1}) has depth exactly m + 1
            have hUW_depth : ∀ τ ∈ (omegaExpand (iterativeAMP_U u (m + 1) *
                iterativeAMP_W u (m + 1))).support, τ.depth = m + 1 := by
              intro τ hτ
              have hle : τ.depth ≤ m + 1 := by
                refine omegaExpand_depth_le_of_vars (d := m + 1) (fun σ hσ ↦ ?_) τ hτ
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hσ) with h1 | h2
                · have := hUm_vars σ h1; omega
                · have := (ih (m + 1) (by omega)).1 σ h2; omega
              have hge : m + 1 ≤ τ.depth := by
                by_contra hlt
                push Not at hlt
                -- Every σ ∈ Sm has depth m + 1 > τ.depth, so σ ∉ (U_{m+1} * ZInf τ).vars
                have hzero : E_Omega (iterativeAMP_U u (m + 1) * iterativeAMP_W u (m + 1) *
                    ZInf τ) = 0 := by
                  rw [hWm_eq, Finset.mul_sum, Finset.sum_mul, E_Omega_sum]
                  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
                  have hσ_depth : σ.depth = m + 1 := hSm_depth σ hσ
                  have hrearr : iterativeAMP_U u (m + 1) * (cm σ • MvPolynomial.X σ) * ZInf τ =
                      cm σ • ((iterativeAMP_U u (m + 1) * ZInf τ) * MvPolynomial.X σ) := by
                    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
                  rw [hrearr, E_Omega_smul]
                  have hdisj : Disjoint (iterativeAMP_U u (m + 1) * ZInf τ).vars
                      (MvPolynomial.X σ : OmegaSpace).vars := by
                    refine Finset.disjoint_right.mpr fun v hv hUZ ↦ ?_
                    have hv_eq : v = σ := by simpa using hv
                    rw [hv_eq] at hUZ
                    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hUZ) with hU | hZ
                    · have := hUm_vars σ hU; omega
                    · have hbr : σ ∈ τ.branches.toFinset := ZInf_vars_subset τ hZ
                      have hle_τ : σ.depth ≤ τ.depth := by
                        rw [RootedTree.depth_eq_sup_branches]
                        exact Finset.le_sup (f := OneBranchTree.depth) hbr
                      omega
                  rw [E_Omega_mul_of_disjoint_vars _ _ hdisj]
                  have hEX : E_Omega (MvPolynomial.X σ : OmegaSpace) = 0 := by
                    rw [← ZInf_oneBranch σ]
                    refine E_Omega_ZInf_eq_zero_of_ne_singleton σ.toRootedTree fun h ↦ ?_
                    have hd := congrArg RootedTree.depth h
                    rw [OneBranchTree.depth_toRootedTree, RootedTree.depth_singleton] at hd
                    have := σ.depth_pos; omega
                  rw [hEX, mul_zero, mul_zero]
                have hcoeff0 : omegaCoeff (iterativeAMP_U u (m + 1) *
                    iterativeAMP_W u (m + 1)) τ = 0 := by
                  simp only [omegaCoeff_eq]; rw [hzero, zero_div]
                exact (Finsupp.mem_support_iff.mp hτ) (by simpa [omegaExpand_apply] using hcoeff0)
              omega
            let supp := (omegaExpand (iterativeAMP_U u (m + 1) *
              iterativeAMP_W u (m + 1))).support
            refine ⟨supp.image extendRootEquiv,
              fun σ ↦ omegaExpand (iterativeAMP_U u (m + 1) * iterativeAMP_W u (m + 1))
                (extendRootEquiv.symm σ), ?_, ?_⟩
            · intro σ hσ
              obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ
              rw [OneBranchTree.depth_extendRootEquiv, hUW_depth τ hτ]
            · rw [Finset.sum_image (fun _ _ _ _ h ↦ extendRootEquiv.injective h),
                iterativeAMP_W_succ]
              conv_lhs =>
                rw [← sum_omegaExpand_smul_ZInf
                  (iterativeAMP_U u (m + 1) * iterativeAMP_W u (m + 1))]
              rw [Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [map_smul, plusOp_ZInf]
              dsimp only
              rw [Equiv.symm_apply_apply]
        have hW_vars : ∀ σ ∈ (iterativeAMP_W u (k + 1)).vars, σ.depth = k + 1 := by
          obtain ⟨S, c, hS_depth, hW_eq⟩ := hW_span
          intro σ hσ
          rw [hW_eq] at hσ
          obtain ⟨σ', hσ'S, hσ_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hσ)
          rw [MvPolynomial.smul_eq_C_mul] at hσ_mem
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hσ_mem) with hC | hX
          · exact absurd hC (by simp)
          · have heq : σ = σ' := by simpa using hX
            subst heq
            exact hS_depth σ hσ'S
        exact ⟨hW_vars, fun _ ↦ ⟨hU_vars, hU_supp, hW_span⟩⟩
  exact fun t ht ↦ (hmain t).2 ht

/-- For every $t \ge 1$, every variable $\sigma \in (W_t).\mathrm{vars}$ has
$\sigma.\mathrm{depth} = t$. -/
theorem iterativeAMP_W_vars_depth (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ σ ∈ (iterativeAMP_W u t).vars, σ.depth = t := by
  classical
  obtain ⟨_, _, S, c, hS_depth, hW_eq⟩ := iterativeAMP_depths u t ht
  intro σ hσ
  rw [hW_eq] at hσ
  obtain ⟨σ', hσ'S, hσ_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hσ)
  rw [MvPolynomial.smul_eq_C_mul] at hσ_mem
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hσ_mem) with hC | hX
  · exact absurd hC (by simp)
  · have heq : σ = σ' := by simpa using hX
    subst heq
    exact hS_depth σ hσ'S

/-- **Asymptotic independence of the Gaussian iterates $W_1, W_2, \dots$**:
for $1 \le s < t$, $W_s$ and $W_t$ depend on disjoint sets of independent Gaussian coordinates
(of depths $s$ and $t$ respectively), and in particular $\mathbb{E}_\Omega[W_s W_t] = 0$. -/
theorem iterativeAMP_W_disjoint_vars (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hne : s ≠ t) :
    Disjoint (iterativeAMP_W u s).vars (iterativeAMP_W u t).vars := by
  classical
  refine Finset.disjoint_left.mpr fun σ hσs hσt ↦ ?_
  have h1 := iterativeAMP_W_vars_depth u hs σ hσs
  have h2 := iterativeAMP_W_vars_depth u ht σ hσt
  omega

/-- Each Gaussian iterate $W_t$ ($t \ge 1$) has mean zero: $\mathbb{E}_\Omega[W_t] = 0$. -/
theorem E_Omega_iterativeAMP_W (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) {t : ℕ} (ht : 1 ≤ t) :
    E_Omega (iterativeAMP_W u t) = 0 := by
  obtain ⟨_, _, S, c, _, hW_eq⟩ := iterativeAMP_depths u t ht
  rw [hW_eq, E_Omega_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [E_Omega_smul, ← ZInf_oneBranch σ]
  have hne : σ.toRootedTree ≠ RootedTree.singleton := fun h ↦ by
    have hd := congrArg RootedTree.depth h
    rw [OneBranchTree.depth_toRootedTree, RootedTree.depth_singleton] at hd
    have := σ.depth_pos; omega
  rw [E_Omega_ZInf_eq_zero_of_ne_singleton _ hne, mul_zero]

/-- **Martingale property of iterative AMP**: for any polynomial $g(W_0, \dots, W_{s-1})$ of prior
iterates ($s \ge 1$), $\mathbb{E}_\Omega[U_s W_s \cdot g(W_0, \dots, W_{s-1})] = 0$. -/
theorem iterativeAMP_martingale_orthog (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ)
    {s : ℕ} (hs : 1 ≤ s) (g : MvPolynomial (Fin s) ℝ) :
    E_Omega (iterativeAMP_U u s * iterativeAMP_W u s *
      MvPolynomial.aeval (fun r : Fin s ↦ iterativeAMP_W u r.1) g) = 0 := by
  classical
  let G := MvPolynomial.aeval (fun r : Fin s ↦ iterativeAMP_W u r.1) g
  have hG_vars : ∀ σ ∈ G.vars, σ.depth ≤ s - 1 := by
    intro σ hσ
    obtain ⟨r, _, hσr⟩ := Finset.mem_biUnion.mp (vars_aeval_subset _ g hσ)
    by_cases hr0 : r.1 = 0
    · rw [hr0, iterativeAMP_W_zero] at hσr; exact absurd hσr (by simp)
    · have := iterativeAMP_W_vars_depth u (by omega) σ hσr; omega
  have hU_vars := (iterativeAMP_depths u s hs).1
  have hdisj : Disjoint (iterativeAMP_U u s * G).vars (iterativeAMP_W u s).vars := by
    refine Finset.disjoint_left.mpr fun σ hUG hW ↦ ?_
    have hWd := iterativeAMP_W_vars_depth u hs σ hW
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hUG) with hU | hG
    · have := hU_vars σ hU; omega
    · have := hG_vars σ hG; omega
  have hrearr : iterativeAMP_U u s * iterativeAMP_W u s * G =
      (iterativeAMP_U u s * G) * iterativeAMP_W u s := by ring
  rw [hrearr, E_Omega_mul_of_disjoint_vars _ _ hdisj, E_Omega_iterativeAMP_W u hs, mul_zero]

/-- Exact asymptotic objective identity in `OmegaSpace`:
$\mathbb{E}_\Omega[X_T (X_T^+ + X_T^-)] = 2 \sum_{t=2}^T \mathbb{E}_\Omega[U_t]
\mathbb{E}_\Omega[W_t^2]$ (`app-montanari-algo.tex`, Section `sec:montanari`). -/
theorem iterativeAMP_objective_omega (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) :
    E_Omega (iterativeAMP_X u T * (plusOp (iterativeAMP_X u T) + minusOp (iterativeAMP_X u T))) =
      2 * ∑ t ∈ Finset.Icc 2 T,
        E_Omega (iterativeAMP_U u t) * E_Omega (iterativeAMP_W u t ^ 2) := by
  classical
  have h1 : E_Omega (iterativeAMP_X u T *
        (plusOp (iterativeAMP_X u T) + minusOp (iterativeAMP_X u T))) =
      2 * E_Omega (iterativeAMP_X u T * plusOp (iterativeAMP_X u T)) := by
    rw [mul_add, E_Omega_add, ← E_Omega_plusOp_mul, mul_comm (plusOp (iterativeAMP_X u T))]; ring
  rw [h1]
  congr 1
  dsimp only [iterativeAMP_X]
  rw [map_sum, Finset.sum_mul, E_Omega_sum]
  have hterm : ∀ s ∈ Finset.Icc 1 T,
      E_Omega (iterativeAMP_U u s * iterativeAMP_W u s *
        ∑ t ∈ Finset.Icc 1 T, plusOp (iterativeAMP_U u t * iterativeAMP_W u t)) =
      if 2 ≤ s then E_Omega (iterativeAMP_U u s) * E_Omega (iterativeAMP_W u s ^ 2) else 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsT : s ≤ T := (Finset.mem_Icc.mp hs).2
    rw [Finset.mul_sum, E_Omega_sum]
    have hpair : ∀ t ∈ Finset.Icc 1 T,
        E_Omega (iterativeAMP_U u s * iterativeAMP_W u s *
          plusOp (iterativeAMP_U u t * iterativeAMP_W u t)) =
        if s = t + 1 then E_Omega (iterativeAMP_U u s) * E_Omega (iterativeAMP_W u s ^ 2)
        else 0 := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [← iterativeAMP_W_succ u t]
      by_cases heq : s = t + 1
      · rw [ite_eq_left heq, ← heq, mul_assoc, ← sq]
        have hdisj : Disjoint (iterativeAMP_U u s).vars (iterativeAMP_W u s ^ 2).vars := by
          refine Finset.disjoint_left.mpr fun σ hU hW2 ↦ ?_
          have hW : σ ∈ (iterativeAMP_W u s).vars := MvPolynomial.vars_pow _ _ hW2
          have h1 := (iterativeAMP_depths u s hs1).1 σ hU
          have h2 := iterativeAMP_W_vars_depth u hs1 σ hW
          omega
        exact E_Omega_mul_of_disjoint_vars _ _ hdisj
      · rw [ite_eq_right heq]
        by_cases hlt : s < t + 1
        · have hdisj : Disjoint (iterativeAMP_U u s * iterativeAMP_W u s).vars
              (iterativeAMP_W u (t + 1)).vars := by
            refine Finset.disjoint_left.mpr fun σ hUW hWt ↦ ?_
            have hWt_d := iterativeAMP_W_vars_depth u (by omega) σ hWt
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hUW) with hU | hW
            · have := (iterativeAMP_depths u s hs1).1 σ hU; omega
            · have := iterativeAMP_W_vars_depth u hs1 σ hW; omega
          rw [E_Omega_mul_of_disjoint_vars _ _ hdisj,
            E_Omega_iterativeAMP_W u (by omega), mul_zero]
        · have hgt : t + 1 < s := by omega
          have hdisj : Disjoint (iterativeAMP_U u s * iterativeAMP_W u (t + 1)).vars
              (iterativeAMP_W u s).vars := by
            refine Finset.disjoint_left.mpr fun σ hUWt hWs ↦ ?_
            have hWs_d := iterativeAMP_W_vars_depth u hs1 σ hWs
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hUWt) with hU | hWt
            · have := (iterativeAMP_depths u s hs1).1 σ hU; omega
            · have := iterativeAMP_W_vars_depth u (by omega) σ hWt; omega
          have hrearr : iterativeAMP_U u s * iterativeAMP_W u s * iterativeAMP_W u (t + 1) =
              (iterativeAMP_U u s * iterativeAMP_W u (t + 1)) * iterativeAMP_W u s := by ring
          rw [hrearr, E_Omega_mul_of_disjoint_vars _ _ hdisj,
            E_Omega_iterativeAMP_W u hs1, mul_zero]
    rw [Finset.sum_congr rfl hpair]
    by_cases hs2 : 2 ≤ s
    · rw [ite_eq_left hs2]
      have hmem : s - 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (s - 1)]
      · rw [ite_eq_left (by omega)]
      · intro t _ hne; rw [ite_eq_right (by omega)]
      · intro h; exact absurd hmem h
    · rw [ite_eq_right hs2]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- The finite-$n$ iterative AMP iterate $x_T$ has asymptotic state $X_T$. -/
theorem iterativeAMP_x_hasAsymptoticState
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) :
    HasAsymptoticState (iterativeAMP_x u T) (iterativeAMP_X u T) := by
  dsimp only [iterativeAMP_x, iterativeAMP_X]
  refine hasAsymptoticState_sum (Finset.Icc 1 T) fun s _ ↦ ?_
  rw [← bpMsgState_iterativeAMP_eq u s]
  exact hasAsymptoticState_mvPolynomial (fun r ↦ amp_state_evolution (iterativeAMP_f u) r.1)
    (iterativeAMP_f u s)

/-- **Asymptotic objective of Montanari's iterative AMP (`app-montanari-algo.tex`)**:
$\frac{1}{n} \langle x_T, A x_T \rangle \simeq_\infty
2 \sum_{t=2}^T \mathbb{E}_\Omega[U_t] \mathbb{E}_\Omega[W_t^2]$. -/
theorem iterativeAMP_objective
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        iterativeAMP_x u T n A i * ∑ j : Fin n, A i j * iterativeAMP_x u T n A j)
      (fun _ _ ↦ 2 * ∑ t ∈ Finset.Icc 2 T,
        E_Omega (iterativeAMP_U u t) * E_Omega (iterativeAMP_W u t ^ 2)) := by
  have hx := iterativeAMP_x_hasAsymptoticState u T
  have hAx := hasAsymptoticState_matMul hx
  let pair : Fin 2 → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ := fun r ↦
    if r = 0 then iterativeAMP_x u T
    else fun n A i ↦ ∑ j : Fin n, A i j * iterativeAMP_x u T n A j
  let pairState : Fin 2 → OmegaSpace := fun r ↦
    if r = 0 then iterativeAMP_X u T
    else plusOp (iterativeAMP_X u T) + minusOp (iterativeAMP_X u T)
  have hpair : ∀ r : Fin 2, HasAsymptoticState (pair r) (pairState r) := fun r ↦ by
    dsimp only [pair, pairState]
    split_ifs
    · exact hx
    · exact hAx
  let prodPoly : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hmul := hasAsymptoticState_mvPolynomial hpair prodPoly
  have hL : (fun n A i ↦ MvPolynomial.aeval (fun r : Fin 2 ↦ pair r n A i) prodPoly) =
      fun n A i ↦ iterativeAMP_x u T n A i * ∑ j : Fin n, A i j * iterativeAMP_x u T n A j := by
    funext n A i; simp [prodPoly, pair]
  have hR : MvPolynomial.aeval pairState prodPoly =
      iterativeAMP_X u T * (plusOp (iterativeAMP_X u T) + minusOp (iterativeAMP_X u T)) := by
    simp [prodPoly, pairState]
  rw [hL, hR] at hmul
  have hemp := empiricalExpectation_eqInf hmul
  rwa [iterativeAMP_objective_omega u T] at hemp

/-- Probabilistic $\widetilde{O}(n^{-1/2})$ convergence of the iterative AMP objective
$\frac{1}{n} \langle x_T, A x_T \rangle$ to
$2 \sum_{t=2}^T \mathbb{E}_\Omega[U_t] \mathbb{E}_\Omega[W_t^2]$ under any Wigner sequence. -/
theorem iterativeAMP_objective_approxOTildeHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (u : ∀ t : ℕ, MvPolynomial (Fin t) ℝ) (T : ℕ) :
    ScalarApproxOTildeHalf P
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        iterativeAMP_x u T n (A n ω) i * ∑ j : Fin n, (A n ω) i j * iterativeAMP_x u T n (A n ω) j)
      (fun _ _ ↦ 2 * ∑ t ∈ Finset.Icc 2 T,
        E_Omega (iterativeAMP_U u t) * E_Omega (iterativeAMP_W u t ^ 2)) :=
  scalarDiagramEqInf_approxOTildeHalf hA (iterativeAMP_objective u T)

end Papers.arxiv_2404_07881

end
