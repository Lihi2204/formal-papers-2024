module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.GriffithsHurstSherman
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_14307.KRegularTrees

/-!
# Tree-Ball Graph Isomorphisms, Observable Transfers, and Correlation-Inequality Remarks

Isomorphisms between tree-like vertex/edge balls in $\mathbf{k}$-regular graphs and the concrete
finite $\mathbf{k}$-regular trees $T_a(\mathbf{k}, t)$ and $T_{a, b}(\mathbf{k}, t)$, together
with the resulting free and $\pm\infty$-pinned magnetization and two-point correlation transfers,
as well as the Appendix B correlation-inequality remarks (GKS/FKG partial derivatives, GKS proof of
depth monotonicity on $T_a^{(b)}(s)$, and GHS proof of magnetization concavity in boundary fields).

## Main declarations
- Tree-ball isomorphisms and observable transfers (Section 4):
  `k_ne_zero_of_isKRegularGraph_adj`, `exists_iso_kRegTree_ballGraph`,
  `ballGraph_free_magnetization_of_isTree`, `ballGraph_pinned_magnetization_plus_of_isTree`,
  `ballGraph_pinned_magnetization_minus_of_isTree`, `exists_iso_kRegEdgeTree_edgeBallGraph`,
  `edgeBallGraph_free_twoPointCorr_of_isTree`, `edgeBallGraph_pinned_twoPointCorr_plus_of_isTree`.
- Appendix B GKS/FKG partial derivatives (Remark `GKS_rem`, Remark `FKG_field`): `symPairMatrix`,
  `gks_deriv_magnetization_field`, `gks_deriv_magnetization_coupling`,
  `gks_deriv_twoPointCorr_field`, `gks_deriv_twoPointCorr_coupling`,
  `fkg_deriv_magnetization_field`.
- Appendix B GKS depth monotonicity and GHS concavity (Remarks `remark_proof_GKS` and
  `remark_concavity_GHS`): `kRegSubtree_free_magnetization_mono_depth`,
  `kRegSubtree_pinned_plus_magnetization_anti_depth`,
  `kRegSubtree_magnetization_concaveOn_boundary_via_ghs`,
  `kRegSubtree_magnetization_secondDeriv_nonpos_via_ghs`.

## Source correspondence
In `Draft2.tex` (`arXiv:2403.14307v1`):
- Section 4 (`Draft2.tex:1107-1195`): Remark at line 1107, edge-ball tree isomorphism at lines
  1160–1165, and magnetization/two-point correlation transfers for `GKS_ball`,
  `eq: two point correlation ball`, and `FKG_ball`.
- Section 3.2–3.3 & Appendix B (`Draft2.tex:771-774`, `828-831`, `1667-1764`): Remarks `GKS_rem`,
  `FKG_field`, `remark_proof_GKS`, and `remark_concavity_GHS`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### 1. Unified Tree-Subtree Isomorphism and Ball Metric Identities -/

section TreeBallIsomorphisms

private lemma isTree_child_subtree_props' {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {r w u x : W} (hu : u ∈ treeChildren T r w)
    (hx : x ∈ treeSubtreeVerts T r u) :
    x ∈ treeSubtreeVerts T r w ∧ x ≠ w ∧ T.dist w x = 1 + T.dist u x := by
  obtain ⟨hadj, hdu⟩ := mem_treeChildren.mp hu
  have hdx := mem_treeSubtreeVerts.mp hx
  have h1 : T.dist r x ≤ T.dist r w + T.dist w x := hT.connected.dist_triangle
  have h2 : T.dist w x ≤ T.dist w u + T.dist u x := hT.connected.dist_triangle
  have hwu : T.dist w u = 1 := T.dist_eq_one_iff_adj.mpr hadj
  have hwx : T.dist w x = 1 + T.dist u x := by omega
  exact ⟨mem_treeSubtreeVerts.mpr (by omega),
    fun h ↦ by subst h; rw [T.dist_self] at hwx; omega, hwx⟩

private lemma isTree_unique_parent {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r u x y : W) (hux : T.Adj u x) (huy : T.Adj u y)
    (hdx : T.dist r x + 1 = T.dist r u) (hdy : T.dist r y + 1 = T.dist r u) : x = y := by
  classical
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist r u
  have hsnd : ∀ z, T.Adj u z → T.dist r z + 1 = T.dist r u → p.reverse.snd = z := by
    intro z huz hdz
    obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist r z
    have hu_not : u ∉ q.support := fun hm ↦ by
      have hlen_le := Walk.length_takeUntil_le_length q hm
      have hd_le := T.dist_le (q.takeUntil u hm)
      omega
    have hpeq : p = q.concat huz.symm :=
      (hT.existsUnique_path r u).unique hp (hq.concat hu_not huz.symm)
    rw [hpeq, Walk.reverse_concat]; simp [Walk.snd]
  exact (hsnd x hux hdx).symm.trans (hsnd y huy hdy)

private lemma treeChildren_eq_erase_parent {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) {r y u : W}
    (hu : u ∈ treeChildren T r y) :
    treeChildren T r u = (Finset.univ.filter fun z ↦ T.Adj u z).erase y := by
  obtain ⟨hyu, hdu⟩ := mem_treeChildren.mp hu
  ext z; simp only [mem_treeChildren, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨huz, hdz⟩ ↦ ⟨fun hzy ↦ by subst hzy; omega, huz⟩, fun ⟨hzy, huz⟩ ↦ ⟨huz, ?_⟩⟩
  rcases isTree_dist_adj_cases hT r huz with h1 | h2
  · exact h1
  · exact absurd (isTree_unique_parent hT r u z y huz hyu.symm h2.symm hdu.symm) hzy

private lemma treeChildren_filter_cls_card_of_parent {n : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (cls : W → Fin n) {r y u : W}
    (hu : u ∈ treeChildren T r y) (c : Fin n) :
    ((treeChildren T r u).filter fun z ↦ cls z = c).card =
      (Finset.univ.filter fun z ↦ cls z = c ∧ T.Adj u z).card - if cls y = c then 1 else 0 := by
  classical
  have hhyu : T.Adj u y := (mem_treeChildren.mp hu).1.symm
  rw [treeChildren_eq_erase_parent hT hu]
  have hfilt : ((Finset.univ.filter fun z ↦ T.Adj u z).erase y).filter (fun z ↦ cls z = c) =
      (Finset.univ.filter fun z ↦ cls z = c ∧ T.Adj u z).erase y := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  rw [hfilt]
  by_cases hcy : cls y = c
  · rw [ite_eq_left hcy, Finset.card_erase_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy, hhyu⟩)]
  · rw [ite_eq_right hcy, Nat.sub_zero, Finset.erase_eq_of_notMem
      (fun hm ↦ hcy (Finset.mem_filter.mp hm).2.1)]

private lemma mem_treeSubtreeVerts_of_child {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {r w y z : W} (hy : y ∈ treeSubtreeVerts T r w) (hz : z ∈ treeChildren T r y) :
    z ∈ treeSubtreeVerts T r w := by
  have hpy := mem_treeSubtreeVerts.mp hy
  have hdz := (mem_treeChildren.mp hz).2
  have hyz : T.dist y z = 1 := T.dist_eq_one_iff_adj.mpr (mem_treeChildren.mp hz).1
  have htri1 : T.dist w z ≤ T.dist w y + T.dist y z := hT.connected.dist_triangle
  have htri2 : T.dist r z ≤ T.dist r w + T.dist w z := hT.connected.dist_triangle
  exact mem_treeSubtreeVerts.mpr (by omega)

private lemma exists_iso_kRegTreeVert_subtree {n : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (cls : W → Fin n) (k : Matrix (Fin n) (Fin n) ℕ) (r : W) :
    ∀ (s : ℕ) (w : W) (a : Fin n) (p : Option (Fin n)),
      cls w = a →
      (∀ x ∈ treeSubtreeVerts T r w, T.dist w x ≤ s) →
      (0 < s → ∀ c : Fin n,
        ((treeChildren T r w).filter fun u ↦ cls u = c).card =
          k a c - if p = some c then 1 else 0) →
      (∀ y ∈ treeSubtreeVerts T r w, ∀ u ∈ treeChildren T r y, T.dist w u < s →
        ∀ c : Fin n, ((treeChildren T r u).filter fun z ↦ cls z = c).card =
          k (cls u) c - if cls y = c then 1 else 0) →
      ∃ e : kRegTreeVertGraph k s a p ≃g T.induce (treeSubtreeVerts T r w : Set W),
        e .root = ⟨w, self_mem_treeSubtreeVerts T r w⟩ ∧
        (∀ v, cls (e v).1 = kRegVertCls v) ∧
        (∀ v, T.dist w (e v).1 = kRegVertDepth v)
  | 0, w, a, p, ha, hdepth, _, _ => by
      have hunique : ∀ x : treeSubtreeVerts T r w, x = ⟨w, self_mem_treeSubtreeVerts T r w⟩ := by
        intro ⟨x, hx⟩
        have hd0 : T.dist w x = 0 := Nat.le_zero.mp (hdepth x hx)
        exact Subtype.ext (hT.connected.dist_eq_zero_iff.mp hd0).symm
      let toFun : KRegTreeVert k 0 a p → treeSubtreeVerts T r w :=
        fun _ ↦ ⟨w, self_mem_treeSubtreeVerts T r w⟩
      let eqv : KRegTreeVert k 0 a p ≃ treeSubtreeVerts T r w :=
        { toFun := toFun
          invFun := fun _ ↦ .root
          left_inv := fun v ↦ by cases v; rfl
          right_inv := fun x ↦ (hunique x).symm }
      let iso : kRegTreeVertGraph k 0 a p ≃g T.induce (treeSubtreeVerts T r w : Set W) :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro u v; cases u; cases v
            exact ⟨fun h ↦ absurd h (T.loopless.irrefl w), fun h ↦ by cases h⟩ }
      exact ⟨iso, rfl, fun v ↦ by cases v; exact ha, fun v ↦ by cases v; exact T.dist_self⟩
  | s + 1, w, a, p, ha, hdepth, hroot, hdesc => by
      classical
      have hcard : ∀ c : Fin n,
          Fintype.card ((treeChildren T r w).filter fun u ↦ cls u = c) =
            k a c - if p = some c then 1 else 0 := fun c ↦ by
        rw [Fintype.card_coe]; exact hroot (Nat.succ_pos s) c
      let φ : ∀ c : Fin n,
          Fin (k a c - if p = some c then 1 else 0) ≃
            ((treeChildren T r w).filter fun u ↦ cls u = c) :=
        fun c ↦ (Fintype.equivFinOfCardEq (hcard c)).symm
      have hφ_mem : ∀ c idx, (φ c idx).1 ∈ treeChildren T r w :=
        fun c idx ↦ (Finset.mem_filter.mp (φ c idx).2).1
      have hφ_cls : ∀ c idx, cls (φ c idx).1 = c :=
        fun c idx ↦ (Finset.mem_filter.mp (φ c idx).2).2
      have hsub : ∀ c idx, ∃ e : kRegSubtreeGraph k s c a ≃g
          T.induce (treeSubtreeVerts T r (φ c idx).1 : Set W),
          e .root = ⟨(φ c idx).1, self_mem_treeSubtreeVerts T r _⟩ ∧
          (∀ x, cls (e x).1 = kRegVertCls x) ∧
          (∀ x, T.dist (φ c idx).1 (e x).1 = kRegVertDepth x) := by
        intro c idx
        let u := (φ c idx).1
        have hu : u ∈ treeChildren T r w := hφ_mem c idx
        have hdu : T.dist w u = 1 := T.dist_eq_one_iff_adj.mpr (mem_treeChildren.mp hu).1
        refine exists_iso_kRegTreeVert_subtree hT cls k r s u c (some a) (hφ_cls c idx)
          (fun x hx ↦ by
            have hp := isTree_child_subtree_props' hT hu hx
            have hle := hdepth x hp.1; omega)
          (fun hs c' ↦ by
            have h1 := hdesc w (self_mem_treeSubtreeVerts T r w) u hu (by omega) c'
            simpa [u, hφ_cls c idx, ha] using h1)
          (fun y hy z hz hlt c' ↦ by
            have hpy := isTree_child_subtree_props' hT hu hy
            have hpz := isTree_child_subtree_props' hT hu
              (mem_treeSubtreeVerts_of_child hT hy hz)
            exact hdesc y hpy.1 z hz (by omega) c')
      choose eSub heRoot heCls heDist using hsub
      let toFun : KRegTreeVert k (s + 1) a p → treeSubtreeVerts T r w
        | .root => ⟨w, self_mem_treeSubtreeVerts T r w⟩
        | .child c idx sub =>
            ⟨(eSub c idx sub).1,
              (isTree_child_subtree_props' hT (hφ_mem c idx) (eSub c idx sub).2).1⟩
      have hφ_eq_of_mem : ∀ c₁ idx₁ c₂ idx₂ (x : W),
          x ∈ treeSubtreeVerts T r (φ c₁ idx₁).1 → x ∈ treeSubtreeVerts T r (φ c₂ idx₂).1 →
          (φ c₁ idx₁).1 = (φ c₂ idx₂).1 := by
        intro c₁ idx₁ c₂ idx₂ x h1 h2
        by_contra hne
        exact Finset.disjoint_left.mp
          (treeSubtreeVerts_children_disjoint hT (hφ_mem c₁ idx₁) (hφ_mem c₂ idx₂) hne) h1 h2
      have hinj : Function.Injective toFun := by
        intro v₁ v₂ hEq
        cases v₁ with
        | root =>
          cases v₂ with
          | root => rfl
          | child c₂ idx₂ sub₂ =>
            have hne := (isTree_child_subtree_props' hT (hφ_mem c₂ idx₂) (eSub c₂ idx₂ sub₂).2).2.1
            exact absurd (Subtype.mk.inj hEq).symm hne
        | child c₁ idx₁ sub₁ =>
          cases v₂ with
          | root =>
            have hne := (isTree_child_subtree_props' hT (hφ_mem c₁ idx₁) (eSub c₁ idx₁ sub₁).2).2.1
            exact absurd (Subtype.mk.inj hEq) hne
          | child c₂ idx₂ sub₂ =>
            have hval : (eSub c₁ idx₁ sub₁).1 = (eSub c₂ idx₂ sub₂).1 := Subtype.mk.inj hEq
            have hu_eq : (φ c₁ idx₁).1 = (φ c₂ idx₂).1 :=
              hφ_eq_of_mem c₁ idx₁ c₂ idx₂ _ (eSub c₁ idx₁ sub₁).2 (hval ▸ (eSub c₂ idx₂ sub₂).2)
            have hc_eq : c₁ = c₂ :=
              (hφ_cls c₁ idx₁).symm.trans ((congrArg cls hu_eq).trans (hφ_cls c₂ idx₂))
            subst hc_eq
            have hidx_eq : idx₁ = idx₂ := (φ c₁).injective (Subtype.ext hu_eq)
            subst hidx_eq
            have hsub_eq : sub₁ = sub₂ := (eSub c₁ idx₁).injective (Subtype.ext hval)
            subst hsub_eq; rfl
      have hsurj : Function.Surjective toFun := by
        intro ⟨x, hx⟩
        have hmem := treeSubtreeVerts_eq_insert_biUnion hT r w ▸ hx
        rcases Finset.mem_insert.mp hmem with rfl | hbi
        · exact ⟨.root, rfl⟩
        · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hbi
          let c := cls u
          have hu_filt : u ∈ (treeChildren T r w).filter fun z ↦ cls z = c :=
            Finset.mem_filter.mpr ⟨hu, rfl⟩
          let idx := (φ c).symm ⟨u, hu_filt⟩
          have hφu : (φ c idx).1 = u := congrArg Subtype.val ((φ c).apply_symm_apply ⟨u, hu_filt⟩)
          have hx' : x ∈ treeSubtreeVerts T r (φ c idx).1 := hφu.symm ▸ hxu
          obtain ⟨sub, hsub⟩ := (eSub c idx).surjective ⟨x, hx'⟩
          exact ⟨.child c idx sub, Subtype.ext (by
            change (eSub c idx sub).1 = x; exact congrArg Subtype.val hsub)⟩
      let eqv : KRegTreeVert k (s + 1) a p ≃ treeSubtreeVerts T r w :=
        Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      have hadj_rc : ∀ c idx (sub : SubtreeVert k s c a),
          T.Adj w (eSub c idx sub).1 ↔ sub = .root := by
        intro c idx sub
        refine ⟨fun hadj ↦ ?_, fun hsub ↦ ?_⟩
        · have hch : (eSub c idx sub).1 ∈ treeChildren T r w :=
            (treeSubtreeVerts_adj_root_iff
              (isTree_child_subtree_props' hT (hφ_mem c idx) (eSub c idx sub).2).1).mp hadj
          have heq : (eSub c idx sub).1 = (φ c idx).1 := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (treeSubtreeVerts_children_disjoint hT hch (hφ_mem c idx) hne)
              (self_mem_treeSubtreeVerts T r _) (eSub c idx sub).2
          exact (eSub c idx).injective
            (Subtype.ext (heq.trans (congrArg Subtype.val (heRoot c idx)).symm))
        · subst hsub
          rw [heRoot c idx]
          exact (mem_treeChildren.mp (hφ_mem c idx)).1
      let iso : kRegTreeVertGraph k (s + 1) a p ≃g T.induce (treeSubtreeVerts T r w : Set W) :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro v₁ v₂
            change T.Adj (toFun v₁).1 (toFun v₂).1 ↔ KRegTreeVertAdj v₁ v₂
            cases v₁ with
            | root =>
              cases v₂ with
              | root => exact ⟨fun h ↦ absurd h (T.loopless.irrefl w), fun h ↦ by cases h⟩
              | child c idx sub =>
                change T.Adj w (eSub c idx sub).1 ↔ _
                rw [hadj_rc c idx sub]
                exact ⟨fun h ↦ by subst h; exact .root_child, fun h ↦ by cases h; rfl⟩
            | child c₁ idx₁ sub₁ =>
              cases v₂ with
              | root =>
                change T.Adj (eSub c₁ idx₁ sub₁).1 w ↔ _
                rw [T.adj_comm, hadj_rc c₁ idx₁ sub₁]
                exact ⟨fun h ↦ by subst h; exact .child_root, fun h ↦ by cases h; rfl⟩
              | child c₂ idx₂ sub₂ =>
                by_cases hu : (φ c₁ idx₁).1 = (φ c₂ idx₂).1
                · have hc_eq : c₁ = c₂ :=
                    (hφ_cls c₁ idx₁).symm.trans ((congrArg cls hu).trans (hφ_cls c₂ idx₂))
                  subst hc_eq
                  have hidx_eq : idx₁ = idx₂ := (φ c₁).injective (Subtype.ext hu)
                  subst hidx_eq
                  change (T.induce _).Adj (eSub c₁ idx₁ sub₁) (eSub c₁ idx₁ sub₂) ↔ _
                  rw [(eSub c₁ idx₁).map_rel_iff]
                  exact ⟨fun h ↦ .child_step h, fun h ↦ by cases h with | child_step h' => exact h'⟩
                · refine ⟨fun hadj ↦ absurd hadj (treeSubtreeVerts_not_adj_between_children hT
                    (hφ_mem c₁ idx₁) (hφ_mem c₂ idx₂) hu (eSub c₁ idx₁ sub₁).2
                    (eSub c₂ idx₂ sub₂).2), fun hadj ↦ ?_⟩
                  cases hadj with | child_step _ => exact absurd rfl hu }
      refine ⟨iso, rfl, fun v ↦ ?_, fun v ↦ ?_⟩
      · cases v with
        | root => exact ha
        | child c idx sub => exact heCls c idx sub
      · cases v with
        | root => exact T.dist_self
        | child c idx sub =>
          have hp := isTree_child_subtree_props' hT (hφ_mem c idx) (eSub c idx sub).2
          change T.dist w (eSub c idx sub).1 = kRegVertDepth sub + 1
          rw [hp.2.2, heDist c idx sub]; omega

private lemma walk_mem_ballVerts_of_length_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {i v : V} {t : ℕ} (p : G.Walk i v) (hp : p.length ≤ t) :
    ∀ u ∈ p.support, u ∈ ballVerts G i t := by
  classical
  intro u hu
  rw [mem_ballVerts]
  exact le_trans (G.edist_le (p.takeUntil u hu))
    (Nat.cast_le.mpr (le_trans (Walk.length_takeUntil_le_length p hu) hp))

private lemma ballGraph_dist_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) (t : ℕ)
    (v : ballVerts G i t) :
    ((ballGraph G i t).dist ⟨i, self_mem_ballVerts G i t⟩ v : ℕ∞) = G.edist i v.1 := by
  have hle_t : G.edist i v.1 ≤ t := mem_ballVerts.mp v.2
  have hne_top : G.edist i v.1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle_t
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  have hplen : p.length ≤ t := Nat.cast_le.mp (hp ▸ hle_t)
  let pB : (ballGraph G i t).Walk ⟨i, self_mem_ballVerts G i t⟩ v :=
    p.induce (ballVerts G i t : Set V) (walk_mem_ballVerts_of_length_le p hplen)
  have hpB_len : pB.length = p.length :=
    (Walk.length_map (SimpleGraph.Embedding.induce (ballVerts G i t : Set V)).toHom pB).symm.trans
      (congrArg Walk.length (Walk.map_induce p (walk_mem_ballVerts_of_length_le p hplen)))
  have hupper : ((ballGraph G i t).dist ⟨i, self_mem_ballVerts G i t⟩ v : ℕ∞) ≤ G.edist i v.1 := by
    rw [← hp]; exact Nat.cast_le.mpr (((ballGraph G i t).dist_le pB).trans_eq hpB_len)
  obtain ⟨q, hq⟩ :=
    (ballGraph_connected G i t).exists_walk_length_eq_dist ⟨i, self_mem_ballVerts G i t⟩ v
  let incl : ballGraph G i t →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hlower : G.edist i v.1 ≤ ((ballGraph G i t).dist ⟨i, self_mem_ballVerts G i t⟩ v : ℕ∞) := by
    rw [← hq, ← Walk.length_map incl q]; exact G.edist_le (q.map incl)
  exact le_antisymm hupper hlower

private lemma edgeBallGraph_min_dist_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) (t : ℕ) (v : edgeBallVerts G i j t) :
    ((min ((edgeBallGraph G i j t).dist ⟨i, left_mem_edgeBallVerts G i j t⟩ v)
          ((edgeBallGraph G i j t).dist ⟨j, right_mem_edgeBallVerts G i j t⟩ v) : ℕ) : ℕ∞) =
      min (G.edist i v.1) (G.edist j v.1) := by
  let T := edgeBallGraph G i j t
  let iT : edgeBallVerts G i j t := ⟨i, left_mem_edgeBallVerts G i j t⟩
  let jT : edgeBallVerts G i j t := ⟨j, right_mem_edgeBallVerts G i j t⟩
  let incl : T →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hconn := edgeBallGraph_connected hadj t
  have hlo : ∀ w : edgeBallVerts G i j t, G.edist w.1 v.1 ≤ (T.dist w v : ℕ∞) := fun w ↦ by
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w v
    rw [← hq, ← Walk.length_map incl q]; exact G.edist_le (q.map incl)
  have hcoe_min : ∀ a b : ℕ, ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [h]
  have hlower :
      min (G.edist i v.1) (G.edist j v.1) ≤ ((min (T.dist iT v) (T.dist jT v) : ℕ) : ℕ∞) := by
    rw [hcoe_min]; exact min_le_min (hlo iT) (hlo jT)
  have hupper :
      ((min (T.dist iT v) (T.dist jT v) : ℕ) : ℕ∞) ≤ min (G.edist i v.1) (G.edist j v.1) := by
    rw [hcoe_min]
    have hmin_le : min (G.edist i v.1) (G.edist j v.1) ≤ t := by
      rcases mem_edgeBallVerts.mp v.2 with hi | hj
      · exact (min_le_left _ _).trans hi
      · exact (min_le_right _ _).trans hj
    rcases le_total (G.edist i v.1) (G.edist j v.1) with hij | hji
    · rw [min_eq_left hij] at hmin_le ⊢
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hmin_le)
      have hplen : p.length ≤ t := Nat.cast_le.mp (hp ▸ hmin_le)
      have hsupp : ∀ u ∈ p.support, u ∈ (edgeBallVerts G i j t : Set V) := fun u hu ↦
        mem_edgeBallVerts.mpr
          (Or.inl (mem_ballVerts.mp (walk_mem_ballVerts_of_length_le p hplen u hu)))
      let pE : T.Walk iT v := p.induce (edgeBallVerts G i j t : Set V) hsupp
      have hpE_len : pE.length = p.length :=
        (Walk.length_map (SimpleGraph.Embedding.induce _).toHom pE).symm.trans
          (congrArg Walk.length (Walk.map_induce p hsupp))
      exact (min_le_left _ _).trans (by
        rw [← hp]; exact Nat.cast_le.mpr ((T.dist_le pE).trans_eq hpE_len))
    · rw [min_eq_right hji] at hmin_le ⊢
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hmin_le)
      have hplen : p.length ≤ t := Nat.cast_le.mp (hp ▸ hmin_le)
      have hsupp : ∀ u ∈ p.support, u ∈ (edgeBallVerts G i j t : Set V) := fun u hu ↦
        mem_edgeBallVerts.mpr
          (Or.inr (mem_ballVerts.mp (walk_mem_ballVerts_of_length_le p hplen u hu)))
      let pE : T.Walk jT v := p.induce (edgeBallVerts G i j t : Set V) hsupp
      have hpE_len : pE.length = p.length :=
        (Walk.length_map (SimpleGraph.Embedding.induce _).toHom pE).symm.trans
          (congrArg Walk.length (Walk.map_induce p hsupp))
      exact (min_le_right _ _).trans (by
        rw [← hp]; exact Nat.cast_le.mpr ((T.dist_le pE).trans_eq hpE_len))
  exact le_antisymm hupper hlower

/-- In a $\mathbf{k}$-regular graph, any edge `{i, j}` witnesses
$k_{\mathrm{cls}(i), \mathrm{cls}(j)} \neq 0$. -/
theorem k_ne_zero_of_isKRegularGraph_adj {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {N : ℕ} {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    {i j : VertexSet α N} (hadj : G.Adj i j) : k i.1 j.1 ≠ 0 := by
  classical
  rw [← isKRegularGraph_iff_card.mp hG i j.1]
  exact Finset.card_ne_zero.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hadj⟩⟩

private lemma induce_neighbor_cls_card {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {N : ℕ} {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj]
    (hG : IsKRegularGraph k α N G) (S : Finset (VertexSet α N)) (u : S)
    (hclosed : ∀ w : VertexSet α N, G.Adj u.1 w → w ∈ S) (c : Fin n) :
    (Finset.univ.filter fun z : S ↦ z.1.1 = c ∧ (G.induce (S : Set _)).Adj u z).card =
      k u.1.1 c := by
  rw [← isKRegularGraph_iff_card.mp hG u.1 c]
  refine Finset.card_bij (fun z _ ↦ z.1)
    (fun z hz ↦ by
      obtain ⟨_, hc, hadj⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hadj⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ by
      obtain ⟨_, hc, hadj⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, hclosed w hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hadj⟩, rfl⟩)

/-- **Vertex-ball tree isomorphism** (`Draft2.tex` Remark at line 1107): if the closed ball
`ballGraph G i t` in a $\mathbf{k}$-regular graph `G` is a tree, then it is isomorphic to the
concrete $\mathbf{k}$-regular tree `kRegTreeGraph k t i.1` via an isomorphism preserving the root,
vertex classes, and distance-`t` boundary. -/
theorem exists_iso_kRegTree_ballGraph {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {N : ℕ} {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    (i : VertexSet α N) (t : ℕ) (hTree : (ballGraph G i t).IsTree) :
    ∃ e : kRegTreeGraph k t i.1 ≃g ballGraph G i t,
      e .root = ⟨i, self_mem_ballVerts G i t⟩ ∧
      (∀ v, (e v).1.1 = rootTreeCls v) ∧
      (∀ v, e v ∈ ballBoundary G i t ↔ v ∈ rootTreeBoundary k t i.1) := by
  classical
  let T := ballGraph G i t
  let r : ballVerts G i t := ⟨i, self_mem_ballVerts G i t⟩
  let cls : ballVerts G i t → Fin n := fun v ↦ v.1.1
  have hdist_le : ∀ x : ballVerts G i t, T.dist r x ≤ t := fun x ↦ by
    have h1 := mem_ballVerts.mp x.2
    rw [← ballGraph_dist_eq G i t x] at h1; exact Nat.cast_le.mp h1
  have hnotB : ∀ x : ballVerts G i t, T.dist r x < t → x ∉ ballBoundary G i t := fun x hlt hm ↦ by
    have h1 := mem_ballBoundary.mp hm
    rw [← ballGraph_dist_eq G i t x] at h1
    have h2 : T.dist r x = t := Nat.cast_injective h1
    omega
  obtain ⟨e₁, heRoot, heCls, heDist⟩ :=
    exists_iso_kRegTreeVert_subtree hTree cls k r t r i.1 none rfl
    (fun x _ ↦ hdist_le x)
    (fun ht c ↦ by
      have hch : treeChildren T r r = Finset.univ.filter fun z ↦ T.Adj r z := by
        ext z
        simp only [mem_treeChildren, Finset.mem_filter, Finset.mem_univ, true_and, T.dist_self,
          zero_add]
        exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, T.dist_eq_one_iff_adj.mpr hadj⟩⟩
      rw [hch]
      have hfilt : ((Finset.univ.filter fun z ↦ T.Adj r z).filter fun z ↦ cls z = c) =
          Finset.univ.filter fun z ↦ cls z = c ∧ T.Adj r z := by ext z; simp [and_comm]
      rw [hfilt, show (if (none : Option (Fin n)) = some c then 1 else 0) = 0 from by simp,
        Nat.sub_zero]
      exact induce_neighbor_cls_card hG (ballVerts G i t) r
        (fun w hw ↦ mem_ballVerts_of_adj_of_not_mem_ballBoundary
          (hnotB r (by rw [T.dist_self]; exact ht)) hw) c)
    (fun y _ u hu hlt c ↦ by
      rw [treeChildren_filter_cls_card_of_parent hTree cls hu c]
      congr 1
      exact induce_neighbor_cls_card hG (ballVerts G i t) u
        (fun w hw ↦ mem_ballVerts_of_adj_of_not_mem_ballBoundary (hnotB u hlt) hw) c)
  have huniv : treeSubtreeVerts T r r = Finset.univ := treeSubtreeVerts_self_eq_univ T r
  let e₂ : T.induce (treeSubtreeVerts T r r : Set _) ≃g T :=
    { toEquiv := Equiv.subtypeUnivEquiv fun x ↦ huniv.symm ▸ Finset.mem_univ x
      map_rel_iff' := Iff.rfl }
  refine ⟨e₁.trans e₂, ?_, fun v ↦ heCls v, fun v ↦ ?_⟩
  · change (e₁ .root).1 = r; rw [heRoot]
  · change (e₁ v).1 ∈ ballBoundary G i t ↔ v ∈ rootTreeBoundary k t i.1
    rw [mem_ballBoundary, mem_kRegVertBoundary, ← ballGraph_dist_eq G i t (e₁ v).1, heDist v]
    exact Nat.cast_inj

/-- Free-BC magnetization transfer from a tree-like vertex ball `ballGraph G i t` to the
$\mathbf{k}$-regular tree `kRegTreeGraph k t i.1` (`1 ≤ t`, `Draft2.tex:1120–1125`). -/
theorem ballGraph_free_magnetization_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    (i : VertexSet α N) {t : ℕ} (ht : 1 ≤ t) (hTree : (ballGraph G i t).IsTree) :
    graphMagnetization (Sigma.fst ∘ Subtype.val) (ballGraph G i t) β h
        ⟨i, self_mem_ballVerts G i t⟩ =
      rootMagnetization k β h (bpIterReal k β h 0 (t - 1)) i.1 := by
  obtain ⟨e, heRoot, heCls, _⟩ := exists_iso_kRegTree_ballGraph hG i t hTree
  rw [← heRoot, ← graphMagnetization_iso e heCls β h .root]
  exact kRegTree_free_magnetization k hsym β hβsym h ht i.1

/-- Plus (`+∞`) pinned magnetization transfer from a tree-like vertex ball `ballGraph G i t` to
`kRegTreeGraph k t i.1` (`2 ≤ t`, `Draft2.tex:1120–1125`). -/
theorem ballGraph_pinned_magnetization_plus_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    (i : VertexSet α N) {t : ℕ} (ht : 2 ≤ t) (hTree : (ballGraph G i t).IsTree) :
    isingPinnedExpect (graphCouplingMatrix (Sigma.fst ∘ Subtype.val) (ballGraph G i t) β)
        (fun v ↦ h v.1.1) (ballBoundary G i t) true
        (isingSpinProd {⟨i, self_mem_ballVerts G i t⟩}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) i.1 := by
  obtain ⟨e, heRoot, heCls, heB⟩ := exists_iso_kRegTree_ballGraph hG i t hTree
  rw [← kRegTree_pinned_magnetization_plus k hsym β hβsym h ht i.1]
  exact (isingPinnedExpect_graph_iso e heCls β h (fun v ↦ (heB v).symm) true
    (fun σ ↦ by simp [heRoot])).symm

/-- Minus (`-∞`) pinned magnetization transfer from a tree-like vertex ball `ballGraph G i t` to
`kRegTreeGraph k t i.1` (`2 ≤ t`, `Draft2.tex:1184–1188`). -/
theorem ballGraph_pinned_magnetization_minus_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    (i : VertexSet α N) {t : ℕ} (ht : 2 ≤ t) (hTree : (ballGraph G i t).IsTree) :
    isingPinnedExpect (graphCouplingMatrix (Sigma.fst ∘ Subtype.val) (ballGraph G i t) β)
        (fun v ↦ h v.1.1) (ballBoundary G i t) false
        (isingSpinProd {⟨i, self_mem_ballVerts G i t⟩}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊥) (t - 1)) i.1 := by
  obtain ⟨e, heRoot, heCls, heB⟩ := exists_iso_kRegTree_ballGraph hG i t hTree
  rw [← kRegTree_pinned_magnetization_minus k hsym β hβsym h ht i.1]
  exact (isingPinnedExpect_graph_iso e heCls β h (fun v ↦ (heB v).symm) false
    (fun σ ↦ by simp [heRoot])).symm

private lemma edgeBall_half_iso {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    {i j : VertexSet α N} (hadj : G.Adj i j) (t : ℕ)
    (hTree : (edgeBallGraph G i j t).IsTree) :
    let T := edgeBallGraph G i j t
    let iT : edgeBallVerts G i j t := ⟨i, left_mem_edgeBallVerts G i j t⟩
    let jT : edgeBallVerts G i j t := ⟨j, right_mem_edgeBallVerts G i j t⟩
    ∃ e : kRegSubtreeGraph k t i.1 j.1 ≃g T.induce (treeSubtreeVerts T jT iT : Set _),
      e .root = ⟨iT, self_mem_treeSubtreeVerts T jT iT⟩ ∧
      (∀ v, (e v).1.1.1 = subtreeCls v) ∧
      (∀ v, T.dist iT (e v).1 = subtreeDepth v) := by
  classical
  let T := edgeBallGraph G i j t
  let iT : edgeBallVerts G i j t := ⟨i, left_mem_edgeBallVerts G i j t⟩
  let jT : edgeBallVerts G i j t := ⟨j, right_mem_edgeBallVerts G i j t⟩
  let cls : edgeBallVerts G i j t → Fin n := fun v ↦ v.1.1
  have hadjT : T.Adj iT jT := hadj
  have hL_eq : treeSplitLeft T iT jT = treeSubtreeVerts T jT iT :=
    treeSplitLeft_eq_treeSubtreeVerts hTree hadjT
  have hmin_eq : ∀ x ∈ treeSubtreeVerts T jT iT,
      min (T.dist iT x) (T.dist jT x) = T.dist iT x := fun x hx ↦
    min_eq_left (mem_treeSplitLeft.mp (hL_eq.symm ▸ hx)).le
  have hdist_le : ∀ x ∈ treeSubtreeVerts T jT iT, T.dist iT x ≤ t := fun x hx ↦ by
    have h1 : min (G.edist i x.1) (G.edist j x.1) ≤ t := by
      rcases mem_edgeBallVerts.mp x.2 with hi | hj
      · exact (min_le_left _ _).trans hi
      · exact (min_le_right _ _).trans hj
    rw [← edgeBallGraph_min_dist_eq hadj t x, hmin_eq x hx] at h1
    exact Nat.cast_le.mp h1
  have hnotB : ∀ x ∈ treeSubtreeVerts T jT iT, T.dist iT x < t → x ∉ edgeBallBoundary G i j t :=
    fun x hx hlt hm ↦ by
      have h1 := mem_edgeBallBoundary.mp hm
      rw [← edgeBallGraph_min_dist_eq hadj t x, hmin_eq x hx] at h1
      have h2 : T.dist iT x = t := Nat.cast_injective h1
      omega
  have hiT_ch : iT ∈ treeChildren T jT jT :=
    mem_treeChildren.mpr ⟨hadjT.symm, by
      rw [T.dist_self, zero_add]; exact T.dist_eq_one_iff_adj.mpr hadjT.symm⟩
  exact exists_iso_kRegTreeVert_subtree hTree cls k jT t iT i.1 (some j.1) rfl hdist_le
    (fun ht c ↦ by
      rw [treeChildren_filter_cls_card_of_parent hTree cls hiT_ch c]
      simp only [cls, Option.some.injEq]
      congr 1
      exact induce_neighbor_cls_card hG (edgeBallVerts G i j t) iT
        (fun w hw ↦ mem_edgeBallVerts_of_adj_of_not_mem_edgeBallBoundary
          (hnotB iT (self_mem_treeSubtreeVerts T jT iT) (by rw [T.dist_self]; exact ht)) hw) c)
    (fun y hy u hu hlt c ↦ by
      rw [treeChildren_filter_cls_card_of_parent hTree cls hu c]
      congr 1
      have hu_sub : u ∈ treeSubtreeVerts T jT iT := mem_treeSubtreeVerts_of_child hTree hy hu
      exact induce_neighbor_cls_card hG (edgeBallVerts G i j t) u
        (fun w hw ↦ mem_edgeBallVerts_of_adj_of_not_mem_edgeBallBoundary (hnotB u hu_sub hlt) hw) c)

/-- **Edge-ball tree isomorphism** (`Draft2.tex:1160–1165`): if the closed edge ball
`edgeBallGraph G i j t` around an edge `G.Adj i j` in a $\mathbf{k}$-regular graph `G` is a tree,
then it is isomorphic to `kRegEdgeTreeGraph k t i.1 j.1` preserving both root endpoints, vertex
classes, and the distance-`t` boundary. -/
theorem exists_iso_kRegEdgeTree_edgeBallGraph {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    {i j : VertexSet α N} (hadj : G.Adj i j) (t : ℕ)
    (hTree : (edgeBallGraph G i j t).IsTree) :
    ∃ e : kRegEdgeTreeGraph k t i.1 j.1 ≃g edgeBallGraph G i j t,
      e (.inl .root) = ⟨i, left_mem_edgeBallVerts G i j t⟩ ∧
      e (.inr .root) = ⟨j, right_mem_edgeBallVerts G i j t⟩ ∧
      (∀ v, (e v).1.1 = edgeTreeCls v) ∧
      (∀ v, e v ∈ edgeBallBoundary G i j t ↔ v ∈ edgeTreeBoundary k t i.1 j.1) := by
  classical
  let T := edgeBallGraph G i j t
  let iT : edgeBallVerts G i j t := ⟨i, left_mem_edgeBallVerts G i j t⟩
  let jT : edgeBallVerts G i j t := ⟨j, right_mem_edgeBallVerts G i j t⟩
  have hadjT : T.Adj iT jT := hadj
  obtain ⟨eL, hLroot, hLcls, hLdist⟩ := edgeBall_half_iso hG hadj t hTree
  have hswapV : edgeBallVerts G j i t = edgeBallVerts G i j t := by
    ext v; simp [mem_edgeBallVerts, or_comm]
  let eSwap : edgeBallGraph G j i t ≃g T :=
    { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [hswapV]
      map_rel_iff' := Iff.rfl }
  have hTreeJI : (edgeBallGraph G j i t).IsTree := by
    refine ⟨(edgeBallGraph_connected hadj.symm t), fun v c hc ↦
      hTree.isAcyclic (c.map eSwap.toHom) (hc.map eSwap.injective)⟩
  obtain ⟨eR₀, hR₀root, hR₀cls, hR₀dist⟩ := edgeBall_half_iso hG hadj.symm t hTreeJI
  have hSubL : treeSubtreeVerts T jT iT = treeSplitLeft T iT jT :=
    (treeSplitLeft_eq_treeSubtreeVerts hTree hadjT).symm
  have hSubR : treeSubtreeVerts T iT jT = treeSplitRight T iT jT :=
    (treeSplitLeft_eq_treeSubtreeVerts hTree hadjT.symm).symm
  have eR_mem : ∀ y : SubtreeVert k t j.1 i.1,
      eSwap (eR₀ y).1 ∈ treeSubtreeVerts T iT jT := fun y ↦ by
    have hmem := mem_treeSubtreeVerts.mp (eR₀ y).2
    have hi : iT = eSwap ⟨i, right_mem_edgeBallVerts G j i t⟩ := rfl
    have hj : jT = eSwap ⟨j, left_mem_edgeBallVerts G j i t⟩ := rfl
    rw [mem_treeSubtreeVerts, hi, hj, eSwap.dist_eq, eSwap.dist_eq, eSwap.dist_eq]
    exact hmem
  let toFun : EdgeTreeVert k t i.1 j.1 → edgeBallVerts G i j t :=
    Sum.elim (fun x ↦ (eL x).1) (fun y ↦ eSwap (eR₀ y).1)
  have hinj : Function.Injective toFun := by
    intro u v hEq
    rcases u with x | x <;> rcases v with y | y
    · exact congrArg Sum.inl (eL.injective (Subtype.ext hEq))
    · exfalso
      change (eL x).1 = eSwap (eR₀ y).1 at hEq
      have h1 : (eL x).1 ∈ treeSplitLeft T iT jT := by rw [← hSubL]; exact (eL x).2
      have h2 : (eL x).1 ∈ treeSplitRight T iT jT := by rw [← hSubR, hEq]; exact eR_mem y
      exact Finset.disjoint_left.mp (treeSplitLeft_disjoint_right T iT jT) h1 h2
    · exfalso
      change eSwap (eR₀ x).1 = (eL y).1 at hEq
      have h1 : (eL y).1 ∈ treeSplitLeft T iT jT := by rw [← hSubL]; exact (eL y).2
      have h2 : (eL y).1 ∈ treeSplitRight T iT jT := by rw [← hSubR, ← hEq]; exact eR_mem x
      exact Finset.disjoint_left.mp (treeSplitLeft_disjoint_right T iT jT) h1 h2
    · exact congrArg Sum.inr (eR₀.injective (Subtype.ext (eSwap.injective hEq)))
  have hsurj : Function.Surjective toFun := by
    intro v
    rcases mem_treeSplitLeft_or_right hTree hadjT v with hL | hR
    · obtain ⟨x, hx⟩ := eL.surjective ⟨v, hSubL.symm ▸ hL⟩
      exact ⟨.inl x, congrArg Subtype.val hx⟩
    · have hvJI : eSwap.symm v ∈ treeSubtreeVerts (edgeBallGraph G j i t)
          ⟨i, right_mem_edgeBallVerts G j i t⟩ ⟨j, left_mem_edgeBallVerts G j i t⟩ := by
        rw [mem_treeSubtreeVerts, ← eSwap.dist_eq, ← eSwap.dist_eq, ← eSwap.dist_eq,
          eSwap.apply_symm_apply]
        exact mem_treeSubtreeVerts.mp (by change v ∈ treeSubtreeVerts T iT jT; rw [hSubR]; exact hR)
      obtain ⟨y, hy⟩ := eR₀.surjective ⟨eSwap.symm v, hvJI⟩
      exact ⟨.inr y, by
        change eSwap (eR₀ y).1 = v
        rw [congrArg Subtype.val hy, eSwap.apply_symm_apply]⟩
  have hRroot : eSwap (eR₀ .root).1 = jT := by
    rw [congrArg Subtype.val hR₀root]; rfl
  have hRdist : ∀ y, T.dist jT (eSwap (eR₀ y).1) = subtreeDepth y := fun y ↦ by
    have h1 := hR₀dist y
    have h2 : eSwap ⟨j, left_mem_edgeBallVerts G j i t⟩ = jT := rfl
    rw [← h2, eSwap.dist_eq]; exact h1
  let iso : kRegEdgeTreeGraph k t i.1 j.1 ≃g T :=
    { toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      map_rel_iff' := by
        intro u v
        change T.Adj (toFun u) (toFun v) ↔ KRegEdgeTreeAdj u v
        rcases u with x | x <;> rcases v with y | y
        · change (T.induce _).Adj (eL x) (eL y) ↔ _
          rw [eL.map_rel_iff]
          exact ⟨fun h ↦ .left_step h, fun h ↦ by cases h with | left_step h' => exact h'⟩
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨hx, hy⟩ := treeSplit_unique_edge hTree hadjT
              (by rw [← hSubL]; exact (eL x).2) (by rw [← hSubR]; exact eR_mem y) h
            have hx' : x = .root :=
              eL.injective (Subtype.ext (hx.trans (congrArg Subtype.val hLroot).symm))
            have hy' : y = .root :=
              eR₀.injective (Subtype.ext (eSwap.injective (hy.trans hRroot.symm)))
            subst hx'; subst hy'; exact .left_right
          · cases h with
            | left_right => change T.Adj (eL .root).1 (eSwap (eR₀ .root).1)
                            rw [congrArg Subtype.val hLroot, hRroot]; exact hadjT
        · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨hy, hx⟩ := treeSplit_unique_edge hTree hadjT
              (by rw [← hSubL]; exact (eL y).2) (by rw [← hSubR]; exact eR_mem x) h.symm
            have hx' : x = .root :=
              eR₀.injective (Subtype.ext (eSwap.injective (hx.trans hRroot.symm)))
            have hy' : y = .root :=
              eL.injective (Subtype.ext (hy.trans (congrArg Subtype.val hLroot).symm))
            subst hx'; subst hy'; exact .right_left
          · cases h with
            | right_left => change T.Adj (eSwap (eR₀ .root).1) (eL .root).1
                            rw [congrArg Subtype.val hLroot, hRroot]; exact hadjT.symm
        · change T.Adj (eSwap (eR₀ x).1) (eSwap (eR₀ y).1) ↔ _
          rw [eSwap.map_rel_iff]
          change ((edgeBallGraph G j i t).induce _).Adj (eR₀ x) (eR₀ y) ↔ _
          rw [eR₀.map_rel_iff]
          exact ⟨fun h ↦ .right_step h, fun h ↦ by cases h with | right_step h' => exact h'⟩ }
  refine ⟨iso, ?_, ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · change (eL .root).1 = iT; exact congrArg Subtype.val hLroot
  · change eSwap (eR₀ .root).1 = jT; exact hRroot
  · rcases v with x | y
    · exact hLcls x
    · exact hR₀cls y
  · rw [mem_edgeBallBoundary, mem_edgeTreeBoundary]
    rcases v with x | y
    · change min (G.edist i (eL x).1.1) (G.edist j (eL x).1.1) = t ↔ subtreeDepth x = t
      have hxL : (eL x).1 ∈ treeSplitLeft T iT jT := by rw [← hSubL]; exact (eL x).2
      rw [← edgeBallGraph_min_dist_eq hadj t (eL x).1,
        min_eq_left (mem_treeSplitLeft.mp hxL).le, hLdist x]
      exact Nat.cast_inj
    · change min (G.edist i (eSwap (eR₀ y).1).1) (G.edist j (eSwap (eR₀ y).1).1) = t ↔
        subtreeDepth y = t
      have hyR : eSwap (eR₀ y).1 ∈ treeSplitRight T iT jT := by rw [← hSubR]; exact eR_mem y
      rw [← edgeBallGraph_min_dist_eq hadj t (eSwap (eR₀ y).1),
        min_eq_right (mem_treeSplitRight.mp hyR).le, hRdist y]
      exact Nat.cast_inj

/-- Free-BC two-point correlation transfer from a tree-like edge ball `edgeBallGraph G i j t` to
`kRegEdgeTreeGraph k t i.1 j.1` (`Draft2.tex:1160–1170`). -/
theorem edgeBallGraph_free_twoPointCorr_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    {i j : VertexSet α N} (hadj : G.Adj i j) (t : ℕ)
    (hTree : (edgeBallGraph G i j t).IsTree) :
    graphTwoPointCorr (Sigma.fst ∘ Subtype.val) (edgeBallGraph G i j t) β h
        ⟨i, left_mem_edgeBallVerts G i j t⟩ ⟨j, right_mem_edgeBallVerts G i j t⟩ =
      edgeCorrelationLimit k β (bpIterReal k β h 0 t) i.1 j.1
        (k_ne_zero_of_isKRegularGraph_adj hG hadj)
        (k_ne_zero_of_isKRegularGraph_adj hG hadj.symm) := by
  obtain ⟨e, heL, heR, heCls, _⟩ := exists_iso_kRegEdgeTree_edgeBallGraph hG hadj t hTree
  rw [← heL, ← heR, ← graphTwoPointCorr_iso e heCls β h (.inl .root) (.inr .root)]
  exact kRegEdgeTree_free_twoPointCorr k hsym β hβsym h t
    (k_ne_zero_of_isKRegularGraph_adj hG hadj) (k_ne_zero_of_isKRegularGraph_adj hG hadj.symm)

/-- Plus (`+∞`) pinned two-point correlation transfer from a tree-like edge ball
`edgeBallGraph G i j t` to `kRegEdgeTreeGraph k t i.1 j.1` (`1 ≤ t`, `Draft2.tex:1160–1170`). -/
theorem edgeBallGraph_pinned_twoPointCorr_plus_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    {i j : VertexSet α N} (hadj : G.Adj i j) {t : ℕ} (ht : 1 ≤ t)
    (hTree : (edgeBallGraph G i j t).IsTree) :
    isingPinnedExpect (graphCouplingMatrix (Sigma.fst ∘ Subtype.val) (edgeBallGraph G i j t) β)
        (fun v ↦ h v.1.1) (edgeBallBoundary G i j t) true
        (fun σ ↦ isingSpin (σ ⟨i, left_mem_edgeBallVerts G i j t⟩) *
          isingSpin (σ ⟨j, right_mem_edgeBallVerts G i j t⟩)) =
      edgeCorrelationLimit k β (bpIterReal k β h (fun _ ↦ ⊤) t) i.1 j.1
        (k_ne_zero_of_isKRegularGraph_adj hG hadj)
        (k_ne_zero_of_isKRegularGraph_adj hG hadj.symm) := by
  obtain ⟨e, heL, heR, heCls, heB⟩ := exists_iso_kRegEdgeTree_edgeBallGraph hG hadj t hTree
  rw [← kRegEdgeTree_pinned_twoPointCorr_plus k hsym β hβsym h ht
    (k_ne_zero_of_isKRegularGraph_adj hG hadj) (k_ne_zero_of_isKRegularGraph_adj hG hadj.symm)]
  exact (isingPinnedExpect_graph_iso e heCls β h (fun v ↦ (heB v).symm) true
    (fun σ ↦ by simp [heL, heR])).symm

end TreeBallIsomorphisms

/-! ### 2. Appendix B Correlation-Inequality Remarks -/

section AppendixBRemarks

/-- Symmetric pair indicator matrix $E_{jk}$ with entry `1` at `(j, k)` and `(k, j)` and `0`
elsewhere, used for partial derivatives with respect to a pair coupling $\beta_{jk}$. -/
def symPairMatrix {V : Type*} [DecidableEq V] (j k : V) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if (x = j ∧ y = k) ∨ (x = k ∧ y = j) then 1 else 0

private lemma hasDerivAt_isingExpect_tilt {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (J' : ℝ → Matrix V V ℝ) (h' : ℝ → V → ℝ)
    (A f : (V → Bool) → ℝ)
    (hW : ∀ t σ, isingBoltzmannWeight β (J' t) (h' t) σ =
      isingBoltzmannWeight β J h σ * Real.exp (t * A σ)) :
    HasDerivAt (fun t : ℝ ↦ isingExpect β (J' t) (h' t) f)
      (isingExpect β J h (fun σ ↦ f σ * A σ) -
        isingExpect β J h f * isingExpect β J h A) 0 := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hfun : (fun t : ℝ ↦ isingExpect β (J' t) (h' t) f) =
      fun t : ℝ ↦ (∑ σ : V → Bool, isingBoltzmannWeight β (J' t) (h' t) σ * f σ) /
        ∑ σ : V → Bool, isingBoltzmannWeight β (J' t) (h' t) σ :=
    funext fun t ↦ by rw [isingExpect_eq_sum, isingPartition_def]
  rw [hfun]
  have hdW : ∀ σ, HasDerivAt (fun t : ℝ ↦ isingBoltzmannWeight β (J' t) (h' t) σ)
      (isingBoltzmannWeight β J h σ * A σ) 0 := by
    intro σ
    rw [funext fun t ↦ hW t σ]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const (A σ)).exp.const_mul _).congr_deriv ?_
    simp
  have hd_num := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ (hdW σ).mul_const (f σ)
  have hd_den := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ hdW σ
  have hW0 : ∀ σ, isingBoltzmannWeight β (J' 0) (h' 0) σ = isingBoltzmannWeight β J h σ :=
    fun σ ↦ by rw [hW, zero_mul, Real.exp_zero, mul_one]
  have hZpos := isingPartition_pos β J h
  have hden0 : (∑ σ : V → Bool, isingBoltzmannWeight β (J' 0) (h' 0) σ) =
      isingPartition β J h := by
    simp_rw [hW0]; exact (isingPartition_def β J h).symm
  refine (hd_num.div hd_den (hden0.symm ▸ hZpos.ne')).congr_deriv ?_
  rw [hden0, isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  have hnum0 : (∑ σ : V → Bool, isingBoltzmannWeight β (J' 0) (h' 0) σ * f σ) =
      ∑ σ : V → Bool, isingBoltzmannWeight β J h σ * f σ :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [hW0]
  have hm1 : (∑ σ : V → Bool, isingBoltzmannWeight β J h σ * A σ * f σ) =
      ∑ σ : V → Bool, isingBoltzmannWeight β J h σ * (f σ * A σ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hnum0, hm1]; field_simp [hZpos.ne']

private lemma hasDerivAt_isingExpect_single_field {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (k : V) (f : (V → Bool) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single k 1) f)
      (β * (isingExpect β J h (fun σ ↦ f σ * isingSpin (σ k)) -
        isingExpect β J h f * isingExpect β J h (isingSpinProd {k}))) 0 := by
  have hW : ∀ t σ, isingBoltzmannWeight β J (h + t • Pi.single k 1) σ =
      isingBoltzmannWeight β J h σ * Real.exp (t * (β * isingSpin (σ k))) := by
    intro t σ
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ← Real.exp_add]
    congr 1
    have hsum : (∑ x : V, (h x + t * (Pi.single k (1 : ℝ) : V → ℝ) x) * isingSpin (σ x)) =
        (∑ x : V, h x * isingSpin (σ x)) + t * isingSpin (σ k) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h0 ↦ absurd (Finset.mem_univ k) h0)]
      simp
    rw [hsum]; ring
  refine (hasDerivAt_isingExpect_tilt β J h (fun _ ↦ J) (fun t ↦ h + t • Pi.single k 1)
    (fun σ ↦ β * isingSpin (σ k)) f hW).congr_deriv ?_
  have h1 : isingExpect β J h (fun σ ↦ f σ * (β * isingSpin (σ k))) =
      β * isingExpect β J h (fun σ ↦ f σ * isingSpin (σ k)) := by
    rw [isingExpect_def, isingExpect_def, ← MeasureTheory.integral_const_mul]
    congr 1; ext σ; ring
  have h2 : isingExpect β J h (fun σ ↦ β * isingSpin (σ k)) =
      β * isingExpect β J h (isingSpinProd {k}) := by
    rw [isingExpect_def, isingExpect_def, ← MeasureTheory.integral_const_mul]
    congr 1; ext σ; simp
  rw [h1, h2]; ring

private lemma hasDerivAt_isingExpect_symPair {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (j k : V) (f : (V → Bool) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ isingExpect β (J + t • symPairMatrix j k) h f)
      (β * (isingExpect β J h (fun σ ↦ f σ * (isingSpin (σ j) * isingSpin (σ k))) -
        isingExpect β J h f *
          isingExpect β J h (fun σ ↦ isingSpin (σ j) * isingSpin (σ k)))) 0 := by
  by_cases hjk : j = k
  · subst hjk
    have hW : ∀ t σ, isingBoltzmannWeight β (J + t • symPairMatrix j j) h σ =
        isingBoltzmannWeight β J h σ * Real.exp (t * (β / 2)) := by
      intro t σ
      simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, symPairMatrix, Matrix.of_apply, ← Real.exp_add]
      congr 1
      have hquad : (∑ x : V, ∑ y : V,
            (J x y + t * (if (x = j ∧ y = j) ∨ (x = j ∧ y = j) then 1 else 0)) *
              isingSpin (σ x) * isingSpin (σ y)) =
          (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y)) + t := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
          (fun h0 ↦ absurd (Finset.mem_univ j) h0)]
        rw [Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy])
          (fun h0 ↦ absurd (Finset.mem_univ j) h0)]
        simp [mul_assoc, ← sq]
      rw [hquad]; ring
    refine (hasDerivAt_isingExpect_tilt β J h (fun t ↦ J + t • symPairMatrix j j) (fun _ ↦ h)
      (fun _ ↦ β / 2) f hW).congr_deriv ?_
    have hc : ∀ (c : ℝ) (g : (V → Bool) → ℝ),
        isingExpect β J h (fun σ ↦ g σ * c) = c * isingExpect β J h g := fun c g ↦ by
      rw [isingExpect_def, isingExpect_def, ← MeasureTheory.integral_const_mul]
      congr 1; ext σ; ring
    have hconst : ∀ c : ℝ, isingExpect β J h (fun _ ↦ c) = c := fun c ↦ by
      rw [isingExpect_def, MeasureTheory.integral_const]
      simp [MeasureTheory.probReal_univ]
    have hsq : ∀ σ : V → Bool, isingSpin (σ j) * isingSpin (σ j) = 1 := fun σ ↦ by
      rw [← sq, isingSpin_sq]
    have h1 : isingExpect β J h (fun σ ↦ f σ * (isingSpin (σ j) * isingSpin (σ j))) =
        isingExpect β J h f := by
      congr 1; ext σ; rw [hsq σ, mul_one]
    rw [hc (β / 2) f, hconst (β / 2), h1, show (fun σ : V → Bool ↦ isingSpin (σ j) *
      isingSpin (σ j)) = fun _ ↦ 1 from funext hsq, hconst 1]; ring
  · have hW : ∀ t σ, isingBoltzmannWeight β (J + t • symPairMatrix j k) h σ =
        isingBoltzmannWeight β J h σ *
          Real.exp (t * (β * (isingSpin (σ j) * isingSpin (σ k)))) := by
      intro t σ
      simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, symPairMatrix, Matrix.of_apply, ← Real.exp_add]
      congr 1
      have hquad : (∑ x : V, ∑ y : V,
            (J x y + t * (if (x = j ∧ y = k) ∨ (x = k ∧ y = j) then 1 else 0)) *
              isingSpin (σ x) * isingSpin (σ y)) =
          (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y)) +
            2 * t * (isingSpin (σ j) * isingSpin (σ k)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        have hpair : ∀ x y : V,
            t * (if (x = j ∧ y = k) ∨ (x = k ∧ y = j) then (1 : ℝ) else 0) *
              isingSpin (σ x) * isingSpin (σ y) =
            (if x = j ∧ y = k then t * (isingSpin (σ j) * isingSpin (σ k)) else 0) +
            (if x = k ∧ y = j then t * (isingSpin (σ j) * isingSpin (σ k)) else 0) := fun x y ↦ by
          by_cases h1 : x = j ∧ y = k
          · obtain ⟨rfl, rfl⟩ := h1; simp [hjk, mul_assoc]
          · by_cases h2 : x = k ∧ y = j
            · obtain ⟨rfl, rfl⟩ := h2; simp [Ne.symm hjk]; ring
            · simp [h1, h2]
        simp_rw [hpair, Finset.sum_add_distrib, ite_and]; simp; ring
      rw [hquad]; ring
    refine (hasDerivAt_isingExpect_tilt β J h (fun t ↦ J + t • symPairMatrix j k) (fun _ ↦ h)
      (fun σ ↦ β * (isingSpin (σ j) * isingSpin (σ k))) f hW).congr_deriv ?_
    have h1 : isingExpect β J h (fun σ ↦ f σ * (β * (isingSpin (σ j) * isingSpin (σ k)))) =
        β * isingExpect β J h (fun σ ↦ f σ * (isingSpin (σ j) * isingSpin (σ k))) := by
      rw [isingExpect_def, isingExpect_def, ← MeasureTheory.integral_const_mul]
      congr 1; ext σ; ring
    have h2 : isingExpect β J h (fun σ ↦ β * (isingSpin (σ j) * isingSpin (σ k))) =
        β * isingExpect β J h (fun σ ↦ isingSpin (σ j) * isingSpin (σ k)) := by
      rw [isingExpect_def, isingExpect_def, ← MeasureTheory.integral_const_mul]
    rw [h1, h2]; ring

private lemma spin_pair_eq_spinProd {V : Type*} [DecidableEq V] (i j : V) :
    (fun σ : V → Bool ↦ isingSpin (σ i) * isingSpin (σ j)) =
      if i = j then isingSpinProd (∅ : Finset V) else isingSpinProd ({i, j} : Finset V) := by
  ext σ; split_ifs with h
  · subst h; simp [← sq]
  · simp [isingSpinProd_def, Finset.prod_pair h]

/-- **Remark `GKS_rem`, Eq. `GKS_i_h`** (`Draft2.tex:1670`): partial derivative of single-site
magnetization with respect to external field $h_j$ is nonnegative under GKS conditions. -/
theorem gks_deriv_magnetization_field {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j : V) :
    deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single j 1) (isingSpinProd {i})) 0 =
        β * (isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) -
          isingExpect β J h (isingSpinProd {i}) * isingExpect β J h (isingSpinProd {j})) ∧
      0 ≤ deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single j 1) (isingSpinProd {i})) 0 := by
  have hd := (hasDerivAt_isingExpect_single_field β J h j (isingSpinProd {i})).deriv
  have heq : (fun σ : V → Bool ↦ isingSpinProd {i} σ * isingSpin (σ j)) =
      fun σ ↦ isingSpin (σ i) * isingSpin (σ j) := funext fun _ ↦ by simp
  rw [heq] at hd
  refine ⟨hd, ?_⟩
  rw [hd]
  have hcov : isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) -
      isingExpect β J h (isingSpinProd {i}) * isingExpect β J h (isingSpinProd {j}) =
      isingSpinCov β J h {i} {j} := by
    rw [isingSpinCov_def]; congr 2; ext σ; simp
  rw [hcov]
  exact mul_nonneg hβ (isingSpinCov_isingSpinProd_nonneg hβ hJ hh {i} {j})

/-- **Remark `FKG_field`** (`Draft2.tex:1688–1694`): for ferromagnetic couplings and arbitrary
external fields $h \in \mathbb{R}^V$, $\partial m_i / \partial h_j \ge 0$ by FKG. -/
theorem fkg_deriv_magnetization_field {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ) (i j : V) :
    deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single j 1) (isingSpinProd {i})) 0 =
        β * (isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) -
          isingExpect β J h (isingSpinProd {i}) * isingExpect β J h (isingSpinProd {j})) ∧
      0 ≤ deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single j 1) (isingSpinProd {i})) 0 := by
  have hd := (hasDerivAt_isingExpect_single_field β J h j (isingSpinProd {i})).deriv
  have heq : (fun σ : V → Bool ↦ isingSpinProd {i} σ * isingSpin (σ j)) =
      fun σ ↦ isingSpin (σ i) * isingSpin (σ j) := funext fun _ ↦ by simp
  rw [heq] at hd
  refine ⟨hd, ?_⟩
  rw [hd]
  have hcov : isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) -
      isingExpect β J h (isingSpinProd {i}) * isingExpect β J h (isingSpinProd {j}) =
      isingSpinCov β J h {i} {j} := by
    rw [isingSpinCov_def]; congr 2; ext σ; simp
  rw [hcov]
  exact mul_nonneg hβ (isingSpinCov_singleton_nonneg hβ hJ h i j)

/-- **Remark `GKS_rem`, Eq. `GKS_i_beta`** (`Draft2.tex:1671`): partial derivative of single-site
magnetization with respect to pair coupling $\beta_{jk}$ is nonnegative under GKS conditions. -/
theorem gks_deriv_magnetization_coupling {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j k : V) :
    deriv (fun t : ℝ ↦ isingExpect β (J + t • symPairMatrix j k) h (isingSpinProd {i})) 0 =
        β * (isingExpect β J h (fun σ ↦ isingSpin (σ i) * (isingSpin (σ j) * isingSpin (σ k))) -
          isingExpect β J h (isingSpinProd {i}) *
            isingExpect β J h (fun σ ↦ isingSpin (σ j) * isingSpin (σ k))) ∧
      0 ≤ deriv
        (fun t : ℝ ↦ isingExpect β (J + t • symPairMatrix j k) h (isingSpinProd {i})) 0 := by
  have hd := (hasDerivAt_isingExpect_symPair β J h j k (isingSpinProd {i})).deriv
  have heq : (fun σ : V → Bool ↦ isingSpinProd {i} σ * (isingSpin (σ j) * isingSpin (σ k))) =
      fun σ ↦ isingSpin (σ i) * (isingSpin (σ j) * isingSpin (σ k)) := funext fun _ ↦ by simp
  rw [heq] at hd
  refine ⟨hd, ?_⟩
  rw [hd]
  let B : Finset V := if j = k then ∅ else {j, k}
  have hB : (fun σ : V → Bool ↦ isingSpin (σ j) * isingSpin (σ k)) = isingSpinProd B := by
    dsimp only [B]; rw [spin_pair_eq_spinProd]; split_ifs <;> rfl
  have hcov : isingExpect β J h (fun σ ↦ isingSpin (σ i) * (isingSpin (σ j) * isingSpin (σ k))) -
      isingExpect β J h (isingSpinProd {i}) *
        isingExpect β J h (fun σ ↦ isingSpin (σ j) * isingSpin (σ k)) =
      isingSpinCov β J h {i} B := by
    rw [isingSpinCov_def, ← hB]; congr 2; ext σ; simp
  rw [hcov]
  exact mul_nonneg hβ (isingSpinCov_isingSpinProd_nonneg hβ hJ hh {i} B)

/-- **Remark `GKS_rem`, Eq. `GKS_ij_h`** (`Draft2.tex:1672`): partial derivative of two-point
correlation $\langle \sigma_i \sigma_j \rangle$ with respect to external field $h_k$ is nonnegative
under GKS conditions. -/
theorem gks_deriv_twoPointCorr_field {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j k : V) :
    deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single k 1)
        (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))) 0 =
        β * (isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k)) -
          isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) *
            isingExpect β J h (isingSpinProd {k})) ∧
      0 ≤ deriv (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single k 1)
        (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))) 0 := by
  have hd := (hasDerivAt_isingExpect_single_field β J h k
    (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))).deriv
  refine ⟨hd, ?_⟩
  rw [hd]
  let A : Finset V := if i = j then ∅ else {i, j}
  have hA : (fun σ : V → Bool ↦ isingSpin (σ i) * isingSpin (σ j)) = isingSpinProd A := by
    dsimp only [A]; rw [spin_pair_eq_spinProd]; split_ifs <;> rfl
  have hcov : isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k)) -
      isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) *
        isingExpect β J h (isingSpinProd {k}) =
      isingSpinCov β J h A {k} := by
    rw [isingSpinCov_def, ← hA]; congr 2; ext σ; simp
  rw [hcov]
  exact mul_nonneg hβ (isingSpinCov_isingSpinProd_nonneg hβ hJ hh A {k})

/-- **Remark `GKS_rem`, Eq. `GKS_ij_beta`** (`Draft2.tex:1673`): partial derivative of two-point
correlation $\langle \sigma_i \sigma_j \rangle$ with respect to pair coupling $\beta_{kl}$ is
nonnegative under GKS conditions. -/
theorem gks_deriv_twoPointCorr_coupling {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j k l : V) :
    deriv (fun t : ℝ ↦ isingExpect β (J + t • symPairMatrix k l) h
        (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))) 0 =
        β * (isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) *
            (isingSpin (σ k) * isingSpin (σ l))) -
          isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) *
            isingExpect β J h (fun σ ↦ isingSpin (σ k) * isingSpin (σ l))) ∧
      0 ≤ deriv (fun t : ℝ ↦ isingExpect β (J + t • symPairMatrix k l) h
        (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))) 0 := by
  have hd := (hasDerivAt_isingExpect_symPair β J h k l
    (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))).deriv
  refine ⟨hd, ?_⟩
  rw [hd]
  let A : Finset V := if i = j then ∅ else {i, j}
  let B : Finset V := if k = l then ∅ else {k, l}
  have hA : (fun σ : V → Bool ↦ isingSpin (σ i) * isingSpin (σ j)) = isingSpinProd A := by
    dsimp only [A]; rw [spin_pair_eq_spinProd]; split_ifs <;> rfl
  have hB : (fun σ : V → Bool ↦ isingSpin (σ k) * isingSpin (σ l)) = isingSpinProd B := by
    dsimp only [B]; rw [spin_pair_eq_spinProd]; split_ifs <;> rfl
  have hcov : isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) *
        (isingSpin (σ k) * isingSpin (σ l))) -
      isingExpect β J h (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) *
        isingExpect β J h (fun σ ↦ isingSpin (σ k) * isingSpin (σ l)) =
      isingSpinCov β J h A B := by
    rw [isingSpinCov_def, ← hA, ← hB]
  rw [hcov]
  exact mul_nonneg hβ (isingSpinCov_isingSpinProd_nonneg hβ hJ hh A B)

private def kRegTreeVertEmbed {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k s a p → KRegTreeVert k (s + 1) a p
  | _, _, _, .root => .root
  | _, _, _, .child c idx sub => .child c idx (kRegTreeVertEmbed sub)

private def kRegTreeVertTrunc {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p}, KRegTreeVert k (s + 1) a p → Option (KRegTreeVert k s a p)
  | 0, _, _, .root => some .root
  | _ + 1, _, _, .root => some .root
  | 0, _, _, .child _ _ _ => none
  | _ + 1, _, _, .child c idx sub => (kRegTreeVertTrunc sub).map (.child c idx)

private lemma kRegTreeVertTrunc_embed {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v : KRegTreeVert k s a p),
      kRegTreeVertTrunc (kRegTreeVertEmbed v) = some v
  | 0, _, _, .root => rfl
  | _ + 1, _, _, .root => rfl
  | s + 1, _, _, .child c idx sub => by
      have ih := kRegTreeVertTrunc_embed sub
      change Option.map (KRegTreeVert.child c idx)
          (kRegTreeVertTrunc (kRegTreeVertEmbed sub)) =
        some (.child c idx sub)
      rw [ih]; rfl

private lemma kRegTreeVertEmbed_injective {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {s : ℕ} {a : Fin n} {p : Option (Fin n)} {u v : KRegTreeVert k s a p}
    (h : kRegTreeVertEmbed u = kRegTreeVertEmbed v) : u = v := by
  have h1 := congrArg kRegTreeVertTrunc h
  rw [kRegTreeVertTrunc_embed u, kRegTreeVertTrunc_embed v] at h1
  exact Option.some.inj h1

private lemma kRegTreeVertEmbed_cls {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v : KRegTreeVert k s a p), kRegVertCls (kRegTreeVertEmbed v) = kRegVertCls v
  | _, _, _, .root => rfl
  | _, _, _, .child _ _ sub => kRegTreeVertEmbed_cls sub

private lemma kRegTreeVertEmbed_depth {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (v : KRegTreeVert k s a p), kRegVertDepth (kRegTreeVertEmbed v) = kRegVertDepth v
  | _, _, _, .root => rfl
  | _, _, _, .child _ _ sub => congrArg (· + 1) (kRegTreeVertEmbed_depth sub)

private lemma kRegTreeVert_adj_child_inv {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {s : ℕ} {a : Fin n} {p : Option (Fin n)} :
    ∀ {x y : KRegTreeVert k (s + 1) a p}, KRegTreeVertAdj x y →
      (∀ (c : Fin n) idx (sub : KRegTreeVert k s c (some a)),
        x = .root → y = .child c idx sub → sub = .root) ∧
      (∀ (c : Fin n) idx (sub : KRegTreeVert k s c (some a)),
        x = .child c idx sub → y = .root → sub = .root) ∧
      (∀ (c₁ : Fin n) idx₁ (sub₁ : KRegTreeVert k s c₁ (some a))
         (c₂ : Fin n) idx₂ (sub₂ : KRegTreeVert k s c₂ (some a)),
        x = .child c₁ idx₁ sub₁ → y = .child c₂ idx₂ sub₂ →
        ∃ hc : c₁ = c₂, idx₁ ≍ idx₂ ∧
          KRegTreeVertAdj sub₁
            (cast (congrArg (fun c ↦ KRegTreeVert k s c (some a)) hc.symm) sub₂))
  | _, _, .root_child =>
      ⟨fun _ _ _ _ hy ↦ (by cases hy; rfl),
       fun _ _ _ hx _ ↦ (by cases hx),
       fun _ _ _ _ _ _ hx _ ↦ (by cases hx)⟩
  | _, _, .child_root =>
      ⟨fun _ _ _ hx _ ↦ (by cases hx),
       fun _ _ _ hx _ ↦ (by cases hx; rfl),
       fun _ _ _ _ _ _ _ hy ↦ (by cases hy)⟩
  | _, _, .child_step h =>
      ⟨fun _ _ _ hx _ ↦ (by cases hx),
       fun _ _ _ _ hy ↦ (by cases hy),
       fun _ _ _ _ _ _ hx hy ↦ (by
         cases hx; cases hy; exact ⟨rfl, HEq.rfl, h⟩)⟩

private lemma kRegTreeVertEmbed_adj_mp {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} {u v : KRegTreeVert k s a p},
      KRegTreeVertAdj (kRegTreeVertEmbed u) (kRegTreeVertEmbed v) → KRegTreeVertAdj u v
  | 0, _, _, .root, .root, h => by cases h
  | s + 1, _, _, .root, .root, h => by cases h
  | s + 1, _, _, .root, .child c idx sub, h => by
      have hsub : kRegTreeVertEmbed sub = .root :=
        (kRegTreeVert_adj_child_inv h).1 c idx (kRegTreeVertEmbed sub) rfl rfl
      have hsub' : kRegTreeVertEmbed sub = kRegTreeVertEmbed .root := hsub
      obtain rfl : sub = .root := kRegTreeVertEmbed_injective hsub'
      exact .root_child
  | s + 1, _, _, .child c idx sub, .root, h => by
      have hsub : kRegTreeVertEmbed sub = .root :=
        (kRegTreeVert_adj_child_inv h).2.1 c idx (kRegTreeVertEmbed sub) rfl rfl
      have hsub' : kRegTreeVertEmbed sub = kRegTreeVertEmbed .root := hsub
      obtain rfl : sub = .root := kRegTreeVertEmbed_injective hsub'
      exact .child_root
  | s + 1, _, _, .child c₁ idx₁ sub₁, .child c₂ idx₂ sub₂, h => by
      obtain ⟨hc, hidx, hsub⟩ := (kRegTreeVert_adj_child_inv h).2.2
        c₁ idx₁ (kRegTreeVertEmbed sub₁) c₂ idx₂ (kRegTreeVertEmbed sub₂) rfl rfl
      subst hc
      obtain rfl : idx₁ = idx₂ := eq_of_heq hidx
      exact .child_step (kRegTreeVertEmbed_adj_mp hsub)

private lemma kRegTreeVertEmbed_adj_mpr {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} {u v : KRegTreeVert k s a p},
      KRegTreeVertAdj u v → KRegTreeVertAdj (kRegTreeVertEmbed u) (kRegTreeVertEmbed v)
  | _, _, _, _, _, .root_child => .root_child
  | _, _, _, _, _, .child_root => .child_root
  | _, _, _, _, _, .child_step h => .child_step (kRegTreeVertEmbed_adj_mpr h)

private lemma kRegTreeVertEmbed_adj_iff {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {s : ℕ} {a : Fin n} {p : Option (Fin n)} (u v : KRegTreeVert k s a p) :
    KRegTreeVertAdj (kRegTreeVertEmbed u) (kRegTreeVertEmbed v) ↔ KRegTreeVertAdj u v :=
  ⟨kRegTreeVertEmbed_adj_mp, kRegTreeVertEmbed_adj_mpr⟩

private lemma kRegTreeVertEmbed_surj_le {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} :
    ∀ {s a p} (w : KRegTreeVert k (s + 1) a p),
      kRegVertDepth w ≤ s → ∃ v : KRegTreeVert k s a p, kRegTreeVertEmbed v = w
  | _, _, _, .root, _ => ⟨.root, rfl⟩
  | 0, _, _, .child _ _ _, h => by
      change kRegVertDepth _ + 1 ≤ 0 at h; omega
  | s + 1, _, _, .child c idx sub, h => by
      have hsub : kRegVertDepth sub ≤ s := by
        change kRegVertDepth sub + 1 ≤ s + 1 at h; omega
      obtain ⟨v, hv⟩ := kRegTreeVertEmbed_surj_le sub hsub
      exact ⟨.child c idx v, by dsimp only [kRegTreeVertEmbed]; rw [hv]⟩

private noncomputable def kRegSubtreeTruncIso {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (s : ℕ)
    (a b : Fin n) :
    kRegSubtreeGraph k s a b ≃g
      (kRegSubtreeGraph k (s + 1) a b).induce
        ((Finset.univ.filter fun w : SubtreeVert k (s + 1) a b ↦ subtreeDepth w ≤ s) : Set _) :=
  { toEquiv := Equiv.ofBijective
      (fun v ↦ ⟨kRegTreeVertEmbed v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change kRegVertDepth (kRegTreeVertEmbed v) ≤ s
        rw [kRegTreeVertEmbed_depth]; exact kRegVertDepth_le v⟩⟩)
      ⟨fun _ _ h ↦ kRegTreeVertEmbed_injective (Subtype.mk.inj h),
       fun ⟨w, hw⟩ ↦ by
         obtain ⟨v, hv⟩ := kRegTreeVertEmbed_surj_le w (Finset.mem_filter.mp hw).2
         exact ⟨v, Subtype.ext hv⟩⟩
    map_rel_iff' := fun {u v} ↦ kRegTreeVertEmbed_adj_iff u v }

/-- **Remark `remark_proof_GKS` (free boundary conditions)** (`Draft2.tex:771–774`, `1730–1752`):
for ferromagnetic couplings and nonnegative external fields, adding a new generation cannot
decrease the free-BC root magnetization of $T_a^{(b)}(s)$, proved directly via GKS edge-removal
monotonicity (`T_1 = T_2 ≤ T_3`). -/
theorem kRegSubtree_free_magnetization_mono_depth {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ x y, 0 ≤ β x y)
    {h : Fin n → ℝ} (hh : ∀ x, 0 ≤ h x) (s : ℕ) (a b : Fin n) :
    graphMagnetization subtreeCls (kRegSubtreeGraph k s a b) β h .root ≤
      graphMagnetization subtreeCls (kRegSubtreeGraph k (s + 1) a b) β h .root := by
  let S : Finset (SubtreeVert k (s + 1) a b) := Finset.univ.filter fun w ↦ subtreeDepth w ≤ s
  let e := kRegSubtreeTruncIso k s a b
  have hcls : ∀ v, (subtreeCls ∘ Subtype.val) (e v) = subtreeCls v :=
    fun v ↦ kRegTreeVertEmbed_cls v
  rw [graphMagnetization_iso e hcls β h .root, graphMagnetization_def, graphMagnetization_def]
  have hle := gks_subgraph_lower subtreeCls (kRegSubtreeGraph k (s + 1) a b) hβ hh S {e .root}
  have he_root : (e .root).1 = .root := rfl
  have hS_eq : ({e .root} : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ = {.root} := by
    ext v; simp [he_root]
  rw [hS_eq] at hle
  exact hle

/-- **Remark `remark_proof_GKS` (`+∞` pinned boundary conditions)** (`Draft2.tex:771–774`,
`1704–1728`): for ferromagnetic couplings and nonnegative external fields, adding a new generation
cannot increase the `+∞`-pinned root magnetization of $T_a^{(b)}(s)$, proved directly via GKS
field monotonicity and Markov separation (`T_3 ≤ T_2 = T_1`). -/
theorem kRegSubtree_pinned_plus_magnetization_anti_depth {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ x y, 0 ≤ β x y)
    {h : Fin n → ℝ} (hh : ∀ x, 0 ≤ h x) (s : ℕ) (a b : Fin n) :
    isingPinnedExpect (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k (s + 1) a b) β)
        (fun v ↦ h (subtreeCls v)) (subtreeBoundary k (s + 1) a b) true (isingSpinProd {.root}) ≤
      isingPinnedExpect (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (fun v ↦ h (subtreeCls v)) (subtreeBoundary k s a b) true (isingSpinProd {.root}) := by
  let T := kRegSubtreeGraph k (s + 1) a b
  let S : Finset (SubtreeVert k (s + 1) a b) := Finset.univ.filter fun w ↦ subtreeDepth w ≤ s
  let B₁ : Finset (SubtreeVert k (s + 1) a b) := Finset.univ.filter fun w ↦ subtreeDepth w = s
  let B₂ : Finset (SubtreeVert k (s + 1) a b) := subtreeBoundary k (s + 1) a b
  let B₁₂ : Finset (SubtreeVert k (s + 1) a b) := B₁ ∪ B₂
  let BS : Finset S := Finset.univ.filter fun u : S ↦ subtreeDepth u.1 = s
  let e := kRegSubtreeTruncIso k s a b
  have hT3_le_T2 : isingPinnedExpect (graphCouplingMatrix subtreeCls T β)
        (fun v ↦ h (subtreeCls v)) B₂ true (isingSpinProd {.root}) ≤
      isingPinnedExpect (graphCouplingMatrix subtreeCls T β)
        (fun v ↦ h (subtreeCls v)) B₁₂ true (isingSpinProd {.root}) := by
    refine le_of_tendsto_of_tendsto
      (isingPinnedExpect_eq_limit_atTop _ _ B₂ true _)
      (isingPinnedExpect_eq_limit_atTop _ _ B₁₂ true _)
      (eventually_atTop.mpr ⟨0, fun H hH ↦ isingExpect_isingSpinProd_mono zero_le_one
        (isFerromagnetic_graphCouplingMatrix subtreeCls T hβ) (fun _ _ _ ↦ le_rfl)
        (fun v ↦ add_nonneg (hh (subtreeCls v)) (by split_ifs <;> simp [hH]))
        (fun v ↦ add_le_add_right (by
          by_cases hv : v ∈ B₂
          · simp [hv, B₁₂]
          · by_cases hv' : v ∈ B₁₂ <;> simp [hv, hv', hH]) _) {.root}⟩)
  have hsep : ∀ u ∈ S, u ∉ B₁₂ → ∀ v ∉ S,
      graphCouplingMatrix subtreeCls T β u v = 0 ∧ graphCouplingMatrix subtreeCls T β v u = 0 := by
    intro u hu huB v hv
    have hdu : subtreeDepth u < s := by
      have hle := (Finset.mem_filter.mp hu).2
      have hne : subtreeDepth u ≠ s := fun heq ↦
        huB (Finset.mem_union_left B₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
      omega
    have hdv : s < subtreeDepth v := by
      have hnot : ¬ subtreeDepth v ≤ s :=
        fun hle ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      omega
    have hna : ¬ T.Adj u v := fun hadj ↦ by
      have hstep := isTree_dist_adj_cases (kRegSubtreeGraph_isTree k (s + 1) a b) .root hadj
      rw [kRegSubtreeGraph_dist_root, kRegSubtreeGraph_dist_root] at hstep; omega
    exact ⟨graphCouplingMatrix_of_not_adj subtreeCls T β hna,
      graphCouplingMatrix_of_not_adj subtreeCls T β (fun h' ↦ hna h'.symm)⟩
  have hres := isingPinnedExpect_eq_restricted (graphCouplingMatrix subtreeCls T β)
    (fun v ↦ h (subtreeCls v)) S B₁₂ true (isingSpinProd {e .root}) hsep
  have hobs : (fun σ : SubtreeVert k (s + 1) a b → Bool ↦
      isingSpinProd {e .root} (fun u : S ↦ σ u.1)) = isingSpinProd {.root} := by
    ext σ; simp only [isingSpinProd_singleton]; rfl
  have hBfilt : (Finset.univ.filter fun u : S ↦ u.1 ∈ B₁₂) = BS := by
    ext u
    have hle : kRegVertDepth u.1 ≤ s := (Finset.mem_filter.mp u.2).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B₁₂, B₁, B₂, BS, Finset.mem_union,
      mem_kRegVertBoundary]
    change kRegVertDepth u.1 = s ∨ kRegVertDepth u.1 = s + 1 ↔ kRegVertDepth u.1 = s
    omega
  have hsubJ : (graphCouplingMatrix subtreeCls T β).submatrix (Subtype.val : S → _) Subtype.val =
      graphCouplingMatrix (subtreeCls ∘ Subtype.val) (T.induce (S : Set _)) β := by
    ext u v; dsimp only [Matrix.submatrix_apply, Function.comp_apply]
    have hadj_iff : (T.induce (S : Set _)).Adj u v ↔ T.Adj u.1 v.1 := Iff.rfl
    by_cases hadj : T.Adj u.1 v.1
    · rw [graphCouplingMatrix_of_adj subtreeCls T β hadj,
        graphCouplingMatrix_of_adj (subtreeCls ∘ Subtype.val) (T.induce (S : Set _)) β
          (hadj_iff.mpr hadj)]
      rfl
    · rw [graphCouplingMatrix_of_not_adj subtreeCls T β hadj,
        graphCouplingMatrix_of_not_adj (subtreeCls ∘ Subtype.val) (T.induce (S : Set _)) β
          (mt hadj_iff.mp hadj)]
  have hres' : isingPinnedExpect (graphCouplingMatrix subtreeCls T β)
        (fun v ↦ h (subtreeCls v)) B₁₂ true (isingSpinProd {.root}) =
      isingPinnedExpect (graphCouplingMatrix (subtreeCls ∘ Subtype.val) (T.induce (S : Set _)) β)
        (fun u : S ↦ h (subtreeCls u.1)) BS true (isingSpinProd {e .root}) := by
    rw [← hobs, ← hBfilt, ← hsubJ]; exact hres
  have hT1_eq_T2 : isingPinnedExpect (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (fun v ↦ h (subtreeCls v)) (subtreeBoundary k s a b) true (isingSpinProd {.root}) =
      isingPinnedExpect (graphCouplingMatrix (subtreeCls ∘ Subtype.val) (T.induce (S : Set _)) β)
        (fun u : S ↦ h (subtreeCls u.1)) BS true (isingSpinProd {e .root}) :=
    isingPinnedExpect_graph_iso e (fun v ↦ kRegTreeVertEmbed_cls v) β h
      (fun v ↦ by
        simp only [mem_kRegVertBoundary, BS, Finset.mem_filter, Finset.mem_univ, true_and]
        change kRegVertDepth v = s ↔ kRegVertDepth (kRegTreeVertEmbed v) = s
        rw [kRegTreeVertEmbed_depth])
      true (fun σ ↦ by simp)
  exact hT3_le_T2.trans_eq (hres'.trans hT1_eq_T2.symm)

private def kRegSubtreeBoundaryDir {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {s : ℕ} {a b : Fin n}
    (w : SubtreeVert k s a b) : ℝ :=
  if subtreeDepth w = s then
    match kRegVertParentCls w with
    | some b' => if k (subtreeCls w) b' ≠ 0 then 1 else 0
    | none => 0
  else 0

private lemma kRegPerturbedField_const_eq_line {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (h : Fin n → ℝ) (s : ℕ) (a b : Fin n) (t : ℝ) :
    kRegPerturbedField k h (fun _ ↦ t) =
      (fun w : SubtreeVert k s a b ↦ h (subtreeCls w)) + t • kRegSubtreeBoundaryDir k := by
  ext w
  change h (kRegVertCls w) +
      (if kRegVertDepth w = s then
        match kRegVertParentCls w with
        | some b' => if k (kRegVertCls w) b' ≠ 0 then t else 0
        | none => 0
      else 0) =
    h (kRegVertCls w) + t * kRegSubtreeBoundaryDir k w
  congr 1
  dsimp only [kRegSubtreeBoundaryDir]
  by_cases hd : kRegVertDepth w = s
  · simp only [hd, ↓reduceIte]
    cases kRegVertParentCls w with
    | none => simp
    | some b' => by_cases hc : k (kRegVertCls w) b' ≠ 0 <;> simp [hc]
  · simp [hd]

private lemma kRegSubtreeBoundaryDir_nonneg {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {s : ℕ}
    {a b : Fin n} (w : SubtreeVert k s a b) : 0 ≤ kRegSubtreeBoundaryDir k w := by
  dsimp only [kRegSubtreeBoundaryDir]
  split_ifs
  · cases kRegVertParentCls w with
    | none => exact le_rfl
    | some b' => dsimp only; split_ifs <;> norm_num
  · exact le_rfl

/-- **Remark `remark_concavity_GHS` (global concavity via GHS)** (`Draft2.tex:828–831`,
`1755–1764`): for ferromagnetic couplings and nonnegative external fields $h_1, \dots, h_n \ge 0$,
the root magnetization $h_* \mapsto m_a^{(b)}(s, h_*)$ on $T_a^{(b)}(s)$ is concave on
$[0, \infty)$, proved directly via the Griffiths–Hurst–Sherman inequality
(`ProbabilityTheory.concaveOn_isingMagnetization_line`). -/
theorem kRegSubtree_magnetization_concaveOn_boundary_via_ghs {n : ℕ}
    (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ x y, 0 ≤ β x y)
    {h : Fin n → ℝ} (hh : ∀ x, 0 ≤ h x) (s : ℕ) (a b : Fin n) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun hStar : ℝ ↦
        isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
          (kRegPerturbedField k h (fun _ ↦ hStar)) (isingSpinProd {.root})) := by
  simp_rw [kRegPerturbedField_const_eq_line k h s a b]
  exact concaveOn_isingMagnetization_line zero_le_one
    (isFerromagnetic_graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) hβ)
    (fun w ↦ hh (subtreeCls w)) (kRegSubtreeBoundaryDir_nonneg k) .root

/-- **Remark `remark_concavity_GHS` (nonpositive second derivative via GHS)** (`Draft2.tex` Eq.
`GHS_POSITIVE_concavity_cond`, lines 1755–1764): for ferromagnetic couplings, $h \ge 0$, and
$h_* \ge 0$, $\frac{\mathrm{d}^2}{\mathrm{d} h_*^2} m_a^{(b)}(s, h_*) \le 0$ by the chain rule
and `ProbabilityTheory.ghs_inequality`. -/
theorem kRegSubtree_magnetization_secondDeriv_nonpos_via_ghs {n : ℕ}
    (k : Matrix (Fin n) (Fin n) ℕ) {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ x y, 0 ≤ β x y)
    {h : Fin n → ℝ} (hh : ∀ x, 0 ≤ h x) (s : ℕ) (a b : Fin n)
    {hStar : ℝ} (hhStar : 0 ≤ hStar) :
    deriv (deriv fun t : ℝ ↦
      isingExpect 1 (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
        (kRegPerturbedField k h (fun _ ↦ t)) (isingSpinProd {.root})) hStar ≤ 0 := by
  simp_rw [kRegPerturbedField_const_eq_line k h s a b]
  rw [(hasDerivAt_deriv_isingMagnetization_line 1
    (graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) β)
    (fun w ↦ h (subtreeCls w)) (kRegSubtreeBoundaryDir k) .root hStar).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg 1)
    (Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun l _ ↦
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (kRegSubtreeBoundaryDir_nonneg k j) (kRegSubtreeBoundaryDir_nonneg k l))
        (ghs_inequality zero_le_one
          (isFerromagnetic_graphCouplingMatrix subtreeCls (kRegSubtreeGraph k s a b) hβ)
          (fun w ↦ add_nonneg (hh (subtreeCls w))
            (mul_nonneg hhStar (kRegSubtreeBoundaryDir_nonneg k w))) .root j l))

end AppendixBRemarks

end Papers.arxiv_2403_14307
