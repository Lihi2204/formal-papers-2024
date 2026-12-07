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

public import Papers.arxiv_2407_07051.ExcludedGrid.GridBridge

/-!
# Excluded Grid Theorem Helper: `GridSuper`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridSuper

variable {V α β : Type*}

/-! ### Edge capacities and finite flow sums -/

section ClusterCapAndSum

/-- Undirected cluster-edge capacity equal to the number of `H`-edges between `A` and `B`. -/
@[expose] def clusterCap [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : Sym2 (Finset V)) : ℝ :=
  e.lift ⟨fun A B ↦ (#(edgeBetween H A B) : ℝ), fun A B ↦ by dsimp only; rw [edgeBetween_comm]⟩

@[simp]
theorem clusterCap_mk [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) :
    clusterCap H s(A, B) = (#(edgeBetween H A B) : ℝ) := rfl

theorem clusterCap_nonneg [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : Sym2 (Finset V)) : 0 ≤ clusterCap H e := by
  induction e using Sym2.ind with
  | _ A B => exact Nat.cast_nonneg _

/-- Finite sum of a family of `ClusterFlow`s over a `Finset`. -/
@[expose] noncomputable def flowSum (s : Finset β) (f : β → ClusterFlow α) : ClusterFlow α :=
  s.toList.flatMap f

@[simp]
theorem flowSum_empty (f : β → ClusterFlow α) : flowSum (∅ : Finset β) f = [] := by
  simp [flowSum]

theorem mem_flowSum {s : Finset β} {f : β → ClusterFlow α} {pw : List α × ℝ} :
    pw ∈ flowSum s f ↔ ∃ b ∈ s, pw ∈ f b := by
  simp [flowSum, List.mem_flatMap, Finset.mem_toList]

theorem isNonnegFlow_flowSum {s : Finset β} {f : β → ClusterFlow α}
    (h : ∀ b ∈ s, IsNonnegFlow (f b)) : IsNonnegFlow (flowSum s f) := by
  intro pw hpw
  rcases mem_flowSum.mp hpw with ⟨b, hb, hmem⟩
  exact h b hb pw hmem

private lemma flatMap_additive (g : ClusterFlow α → ℝ) (h0 : g [] = 0)
    (happ : ∀ F₁ F₂, g (F₁ ++ F₂) = g F₁ + g F₂) (l : List β) (f : β → ClusterFlow α) :
    g (l.flatMap f) = (l.map fun b ↦ g (f b)).sum := by
  induction l with
  | nil => simp [h0]
  | cons b tl ih => simp [List.flatMap_cons, happ, ih]

private lemma flowSum_additive (g : ClusterFlow α → ℝ) (h0 : g [] = 0)
    (happ : ∀ F₁ F₂, g (F₁ ++ F₂) = g F₁ + g F₂) (s : Finset β) (f : β → ClusterFlow α) :
    g (flowSum s f) = ∑ b ∈ s, g (f b) := by
  unfold flowSum
  rw [flatMap_additive g h0 happ, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem flowValue_flowSum (s : Finset β) (f : β → ClusterFlow α) :
    flowValue (flowSum s f) = ∑ b ∈ s, flowValue (f b) :=
  flowSum_additive flowValue flowValue_nil flowValue_append s f

theorem flowEdgeLoad_flowSum [DecidableEq α] (s : Finset β) (f : β → ClusterFlow α) (e : Sym2 α) :
    flowEdgeLoad (flowSum s f) e = ∑ b ∈ s, flowEdgeLoad (f b) e :=
  flowSum_additive (fun F ↦ flowEdgeLoad F e) (flowEdgeLoad_nil e)
    (fun F₁ F₂ ↦ flowEdgeLoad_append F₁ F₂ e) s f

theorem flowVertexLoad_flowSum [DecidableEq α] (s : Finset β) (f : β → ClusterFlow α) (x : α) :
    flowVertexLoad (flowSum s f) x = ∑ b ∈ s, flowVertexLoad (f b) x :=
  flowSum_additive (fun F ↦ flowVertexLoad F x) (flowVertexLoad_nil x)
    (fun F₁ F₂ ↦ flowVertexLoad_append F₁ F₂ x) s f

theorem flowExpWeight_flowSum (s : Finset β) (f : β → ClusterFlow α) :
    flowExpWeight (flowSum s f) = ∑ b ∈ s, flowExpWeight (f b) :=
  flowSum_additive flowExpWeight flowExpWeight_nil flowExpWeight_append s f

theorem flowStartLoad_flowSum [DecidableEq α] (s : Finset β) (f : β → ClusterFlow α) (u : α) :
    flowStartLoad (flowSum s f) u = ∑ b ∈ s, flowStartLoad (f b) u :=
  flowSum_additive (fun F ↦ flowStartLoad F u) (flowStartLoad_nil u)
    (fun F₁ F₂ ↦ flowStartLoad_append F₁ F₂ u) s f

theorem flowPairLoad_append [DecidableEq α] (F₁ F₂ : ClusterFlow α) (u v : α) :
    flowPairLoad (F₁ ++ F₂) u v = flowPairLoad F₁ u v + flowPairLoad F₂ u v := by
  induction F₁ with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.cons_append, flowPairLoad_cons, ih]
      ring

theorem flowPairLoad_scale [DecidableEq α] (c : ℝ) (F : ClusterFlow α) (u v : α) :
    flowPairLoad (flowScale c F) u v = c * flowPairLoad F u v := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      simp only [flowScale_cons, flowPairLoad_cons] at ih ⊢
      rw [ih]; split_ifs <;> ring

theorem flowPairLoad_flowSum [DecidableEq α] (s : Finset β)
    (f : β → ClusterFlow α) (u v : α) :
    flowPairLoad (flowSum s f) u v = ∑ b ∈ s, flowPairLoad (f b) u v :=
  flowSum_additive (fun F ↦ flowPairLoad F u v) (flowPairLoad_nil u v)
    (fun F₁ F₂ ↦ flowPairLoad_append F₁ F₂ u v) s f

theorem flowSum_filter (s : Finset β) (f : β → ClusterFlow α) (P : List α × ℝ → Bool) :
    (flowSum s f).filter P = flowSum s fun b ↦ (f b).filter P := by
  unfold flowSum
  exact List.filter_flatMap

theorem flowValue_filter_flowSum (s : Finset β) (f : β → ClusterFlow α)
    (P : List α × ℝ → Bool) :
    flowValue ((flowSum s f).filter P) = ∑ b ∈ s, flowValue ((f b).filter P) := by
  rw [flowSum_filter, flowValue_flowSum]

theorem flowStartLoad_nonneg [DecidableEq α] {F : ClusterFlow α} (h : IsNonnegFlow F) (u : α) :
    0 ≤ flowStartLoad F u := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      rw [flowStartLoad_cons]
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw)
      split_ifs <;> linarith

theorem flowPairLoad_nonneg [DecidableEq α] {F : ClusterFlow α} (h : IsNonnegFlow F) (u v : α) :
    0 ≤ flowPairLoad F u v := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      rw [flowPairLoad_cons]
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw)
      split_ifs <;> linarith

theorem flowEdgeLoad_filter_le [DecidableEq α] {F : ClusterFlow α} (h : IsNonnegFlow F)
    (P : List α × ℝ → Bool) (e : Sym2 α) :
    flowEdgeLoad (F.filter P) e ≤ flowEdgeLoad F e := by
  induction F with
  | nil => exact le_rfl
  | cons hd tl ih =>
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih (fun pw hpw ↦ h pw (List.mem_cons_of_mem _ hpw))
      rw [List.filter_cons, flowEdgeLoad_cons]
      cases hP : P hd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (pathEdgeCount hd.1 e : ℝ) * hd.2 :=
          mul_nonneg (Nat.cast_nonneg _) hhd
        linarith
      · simp only [↓reduceIte, flowEdgeLoad_cons]
        linarith

theorem respectsCap_filter [DecidableEq α] {cap : Sym2 α → ℝ} {F : ClusterFlow α}
    (hnn : IsNonnegFlow F) (hcap : RespectsCap cap F) (P : List α × ℝ → Bool) :
    RespectsCap cap (F.filter P) :=
  fun e ↦ (flowEdgeLoad_filter_le hnn P e).trans (hcap e)

theorem flowEdgeLoad_eq_zero_of_forall_ne [DecidableEq α] {F : ClusterFlow α} {e : Sym2 α}
    (hne : ∀ pw ∈ F, ∀ p ∈ BuildTree.pathEdges pw.1, s(p.1, p.2) ≠ e) :
    flowEdgeLoad F e = 0 := by
  induction F with
  | nil => exact flowEdgeLoad_nil e
  | cons hd tl ih =>
      have hhd : pathEdgeCount hd.1 e = 0 := by
        rw [pathEdgeCount_def, List.countP_eq_zero]
        intro p hp
        simp [hne hd (List.mem_cons_self ..) p hp]
      have htl := ih fun pw hpw ↦ hne pw (List.mem_cons_of_mem _ hpw)
      rw [flowEdgeLoad_cons, hhd, htl]
      simp

theorem flowStartLoad_eq_zero_of_forall_ne [DecidableEq α] {F : ClusterFlow α} {u : α}
    (hne : ∀ pw ∈ F, pw.1.head? ≠ some u) :
    flowStartLoad F u = 0 := by
  induction F with
  | nil => exact flowStartLoad_nil u
  | cons hd tl ih =>
      simp only [flowStartLoad_cons, hne hd (List.mem_cons_self ..), ↓reduceIte, zero_add]
      exact ih fun pw hpw ↦ hne pw (List.mem_cons_of_mem _ hpw)

theorem flowValue_filter_scale (c : ℝ) (F : ClusterFlow α) (P : List α → Bool) :
    flowValue ((flowScale c F).filter fun pw ↦ P pw.1) =
      c * flowValue (F.filter fun pw ↦ P pw.1) := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      rw [flowScale_cons, List.filter_cons, List.filter_cons]
      cases P hd.1
      · simpa using ih
      · simp only [↓reduceIte, flowValue_cons, ih]
        ring

private lemma flowPairLoad_map_comb [DecidableEq α] (p : List α × ℝ) (E : ℝ)
    (F₂ : ClusterFlow α) (u v : α) (comb : List α → List α)
    (hhead : ∀ q ∈ F₂, (comb q.1).head? = p.1.head?)
    (hlast : ∀ q ∈ F₂, (comb q.1).getLast? = q.1.head?) :
    flowPairLoad (F₂.map fun q ↦ (comb q.1, p.2 * q.2 / E)) u v =
      (if p.1.head? = some u then p.2 else 0) * flowStartLoad F₂ v / E := by
  induction F₂ with
  | nil => simp
  | cons q qt ih =>
      have hqh := hhead q (List.mem_cons_self ..)
      have hql := hlast q (List.mem_cons_self ..)
      have hqt := ih (fun r hr ↦ hhead r (List.mem_cons_of_mem _ hr))
        (fun r hr ↦ hlast r (List.mem_cons_of_mem _ hr))
      rw [List.map_cons, flowPairLoad_cons, hqh, hql, hqt, flowStartLoad_cons]
      by_cases hpu : p.1.head? = some u <;> by_cases hqv : q.1.head? = some v
      · simp only [hpu, hqv, and_self, ↓reduceIte]; ring
      · simp [hpu, hqv]
      · simp [hpu, hqv]
      · simp [hpu, hqv]

theorem flowPairLoad_flowPair [DecidableEq α] (E : ℝ) {F₁ F₂ : ClusterFlow α}
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (hne2 : ∀ q ∈ F₂, q.1 ≠ []) (u v : α) :
    flowPairLoad (flowPair E F₁ F₂) u v =
      flowStartLoad F₁ u * flowStartLoad F₂ v / E := by
  induction F₁ with
  | nil => simp
  | cons p tl ih =>
      have hp := hne1 p (List.mem_cons_self ..)
      have htl := ih fun r hr ↦ hne1 r (List.mem_cons_of_mem _ hr)
      rw [flowPair_cons, flowPairLoad_append, htl, flowStartLoad_cons,
        flowPairLoad_map_comb p E F₂ u v (fun q ↦ p.1 ++ q.reverse)
          (fun _ _ ↦ List.head?_append_of_ne_nil _ hp)
          (fun q hq ↦ by
            have hqne : q.1.reverse ≠ [] := by simp [hne2 q hq]
            rw [List.getLast?_append_of_ne_nil _ hqne, List.getLast?_reverse])]
      ring

theorem flowPairLoad_flowPairVia [DecidableEq α] (x : α) (E : ℝ) {F₁ F₂ : ClusterFlow α}
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (hne2 : ∀ q ∈ F₂, q.1 ≠ []) (u v : α) :
    flowPairLoad (flowPairVia x E F₁ F₂) u v =
      flowStartLoad F₁ u * flowStartLoad F₂ v / E := by
  induction F₁ with
  | nil => simp
  | cons p tl ih =>
      have hp := hne1 p (List.mem_cons_self ..)
      have htl := ih fun r hr ↦ hne1 r (List.mem_cons_of_mem _ hr)
      rw [flowPairVia_cons, flowPairLoad_append, htl, flowStartLoad_cons,
        flowPairLoad_map_comb p E F₂ u v (fun q ↦ p.1 ++ x :: q.reverse)
          (fun _ _ ↦ List.head?_append_of_ne_nil _ hp)
          (fun q hq ↦ by
            have hqne : q.1.reverse ≠ [] := by simp [hne2 q hq]
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil hqne, List.getLast?_reverse])]
      ring

end ClusterCapAndSum

/-! ### Super-cluster invariants and primitive transitions -/

section SuperClusterDefs

/-- A super-cluster in Stage 3: a diameter-balanced `BuildTree` of good clusters together with
its absorbed domain `dom ⊆ π`, internal boundary flows `phi`, subtree ownership `owner`, and
capacity / exponential-length / start-load / cut-potential invariants. -/
structure SuperCluster [Fintype V] [DecidableEq V] (H : SimpleGraph V)
  [DecidableRel H.Adj]
    (π : Finset (Finset V)) (w : ℕ) where
  /-- Merge tree on the good clusters contained in this super-cluster. -/
  tree : BuildTree (Finset V)
  /-- Full cluster domain (tree vertices plus absorbed small clusters). -/
  dom : Finset (Finset V)
  /-- Absorption inflow capacity of each cluster in `dom`. -/
  inCap : Finset V → ℕ
  /-- Out-degree of each cluster at the time it joined `dom`. -/
  birthOut : Finset V → ℕ
  /-- Internal flow from `tree.verts` to each cluster `y ∈ dom`. -/
  phi : Finset V → ClusterFlow (Finset V)
  /-- Tree snapshot at the moment each absorbed cluster entered `dom`. -/
  owner : Finset V → BuildTree (Finset V)
  tree_wf : tree.WellFormed
  tree_bal : tree.IsDiamBalanced
  verts_sub : tree.verts ⊆ dom
  dom_sub : dom ⊆ π
  verts_good : ∀ u ∈ tree.verts, w ≤ degM H u
  absorbed_small : ∀ z ∈ dom \ tree.verts, degM H z < w
  inCap_pos : ∀ y ∈ dom, 0 < inCap y
  vert_phi : ∀ u ∈ tree.verts,
    inCap u = degM H u ∧ birthOut u = degM H u ∧ phi u = [([u], (degM H u : ℝ))]
  phi_nn : ∀ y ∈ dom, IsNonnegFlow (phi y)
  phi_val : ∀ y ∈ dom, flowValue (phi y) = (inCap y : ℝ)
  phi_walk : ∀ y ∈ dom, ∀ pw ∈ phi y,
    (∃ u ∈ tree.verts, pw.1.head? = some u) ∧
    pw.1.getLast? = some y ∧
    pw.1.Nodup ∧
    (∀ c ∈ pw.1, c ∈ dom ∧
      (pw.1.head? = some c ∨
        (c ∈ dom \ tree.verts ∧ BuildTree.IsSubtree (owner c) tree ∧
          ∃ u ∈ (owner c).verts, pw.1.head? = some u))) ∧
    (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty)
  cap_bound : ∀ e : Sym2 (Finset V),
    ∑ y ∈ dom, ((wtBetween H {y} (π \ dom) : ℝ) / (inCap y : ℝ)) * flowEdgeLoad (phi y) e
      ≤ clusterCap H e
  exp_bound :
    ∑ y ∈ dom, ((wtBetween H {y} (π \ dom) : ℝ) / (inCap y : ℝ)) * flowExpWeight (phi y)
      ≤ ∑ u ∈ tree.verts, (degM H u : ℝ)
  start_bound : ∀ u ∈ tree.verts,
    (∑ y ∈ dom, ((wtBetween H {y} (π \ dom) : ℝ) / (inCap y : ℝ)) * flowStartLoad (phi y) u) +
      2 * (∑ z ∈ dom \ tree.verts,
        ((birthOut z : ℝ) / (inCap z : ℝ)) * flowStartLoad (phi z) u)
      ≤ (degM H u : ℝ)
  pot_bound :
    2 * cutM H dom + ∑ z ∈ dom \ tree.verts, degM H z ≤ 2 * ∑ u ∈ tree.verts, degM H u

namespace SuperCluster

variable [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {π : Finset (Finset V)} {w : ℕ}

/-- Every walk in `sc.phi y` is nonempty. -/
theorem phi_ne_nil (sc : SuperCluster H π w) {y : Finset V} (hy : y ∈ sc.dom)
    {pw : List (Finset V) × ℝ} (hpw : pw ∈ sc.phi y) : pw.1 ≠ [] := by
  obtain ⟨⟨u, -, hu⟩, -⟩ := sc.phi_walk y hy pw hpw
  intro hnil
  simp [hnil] at hu

/-- Internal flows carry zero edge load on any edge not having both endpoints in `sc.dom`. -/
theorem phi_edgeLoad_zero_of_not_inside (sc : SuperCluster H π w) {y : Finset V} (hy : y ∈ sc.dom)
    {e : Sym2 (Finset V)} (hnot : ∀ a ∈ sc.dom, ∀ b ∈ sc.dom, s(a, b) ≠ e) :
    flowEdgeLoad (sc.phi y) e = 0 := by
  refine flowEdgeLoad_eq_zero_of_forall_ne fun pw hpw p hp ↦ ?_
  have hmem := (sc.phi_walk y hy pw hpw).2.2.2.1
  have hp1 := BuildTree.mem_of_mem_pathEdges hp
  exact hnot p.1 (hmem p.1 hp1.1).1 p.2 (hmem p.2 hp1.2).1

/-- Total birth-outdegree-weighted start load on any good vertex `u` is at most `(3/2) degM H u`. -/
theorem sum_birthOut_startLoad_le (sc : SuperCluster H π w) {u : Finset V}
    (hu : u ∈ sc.tree.verts) :
    ∑ y ∈ sc.dom, ((sc.birthOut y : ℝ) / (sc.inCap y : ℝ)) * flowStartLoad (sc.phi y) u
      ≤ (3 / 2 : ℝ) * (degM H u : ℝ) := by
  have hsplit : sc.dom = sc.tree.verts ∪ (sc.dom \ sc.tree.verts) :=
    (Finset.union_sdiff_of_subset sc.verts_sub).symm
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hverts :
      ∑ y ∈ sc.tree.verts,
          ((sc.birthOut y : ℝ) / (sc.inCap y : ℝ)) * flowStartLoad (sc.phi y) u =
        (degM H u : ℝ) := by
    rw [Finset.sum_eq_single u]
    · obtain ⟨hic, hbo, hphi⟩ := sc.vert_phi u hu
      have hpos : (sc.inCap u : ℝ) ≠ 0 := by
        exact_mod_cast (sc.inCap_pos u (sc.verts_sub hu)).ne'
      rw [hphi, flowStartLoad_cons, flowStartLoad_nil, add_zero]
      simp only [List.head?_cons, ↓reduceIte, hic, hbo]
      have hpos' : (degM H u : ℝ) ≠ 0 := by rwa [hic] at hpos
      field_simp [hpos']
    · intro y hy hne
      obtain ⟨-, -, hphi⟩ := sc.vert_phi y hy
      rw [hphi, flowStartLoad_cons, flowStartLoad_nil, add_zero]
      simp [hne]
    · intro hnot; exact (hnot hu).elim
  have hrem_nn :
      0 ≤ ∑ y ∈ sc.dom,
        ((wtBetween H {y} (π \ sc.dom) : ℝ) / (sc.inCap y : ℝ)) * flowStartLoad (sc.phi y) u :=
    Finset.sum_nonneg fun y hy ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (flowStartLoad_nonneg (sc.phi_nn y hy) u)
  have hsb := sc.start_bound u hu
  linarith

/-- Every connected component of `sc.dom` contains at least one good tree vertex. -/
theorem comp_has_vert (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    {K : Finset (Finset V)} (hK : K ∈ clusterComps H sc.dom) :
    (K ∩ sc.tree.verts).Nonempty := by
  have hc := clusterComps_props hpart sc.dom_sub hC_conn
  obtain ⟨⟨y, hyK⟩, hKsub⟩ := hc.1 K hK
  have hyD : y ∈ sc.dom := hKsub hyK
  have hval_pos : 0 < flowValue (sc.phi y) := by
    rw [sc.phi_val y hyD]
    exact_mod_cast sc.inCap_pos y hyD
  have hphi_ne : sc.phi y ≠ [] := fun hemp ↦ by
    rw [hemp, flowValue_nil] at hval_pos
    exact lt_irrefl 0 hval_pos
  obtain ⟨pw, hpw⟩ := List.exists_mem_of_ne_nil _ hphi_ne
  obtain ⟨⟨u, huT, hhd⟩, hlast, -, hmem, hedges⟩ := sc.phi_walk y hyD pw hpw
  refine ⟨u, Finset.mem_inter.mpr ⟨?_, huT⟩⟩
  by_contra huK
  have huS : u ∈ sc.dom \ K := Finset.mem_sdiff.mpr ⟨sc.verts_sub huT, huK⟩
  have hyS : y ∉ sc.dom \ K := fun h ↦ (Finset.mem_sdiff.mp h).2 hyK
  obtain ⟨e, he_pe, he1, he2⟩ := BuildTree.exists_crossing_pathEdges hhd hlast huS hyS
  have he_mem := BuildTree.mem_of_mem_pathEdges he_pe
  have he1D : e.1 ∈ sc.dom := (hmem e.1 he_mem.1).1
  have he2D : e.2 ∈ sc.dom := (hmem e.2 he_mem.2).1
  have he1nK : e.1 ∉ K := (Finset.mem_sdiff.mp he1).2
  have he2K : e.2 ∈ K := by
    by_contra hnot
    exact he2 (Finset.mem_sdiff.mpr ⟨he2D, hnot⟩)
  have he1_bi : e.1 ∈ (clusterComps H sc.dom).biUnion id := hc.2.2.1.symm ▸ he1D
  rcases Finset.mem_biUnion.mp he1_bi with ⟨K₁, hK₁, he1K₁⟩
  have hKne : K₁ ≠ K := fun h ↦ he1nK (h ▸ he1K₁)
  have hwt0 : wtBetween H K₁ K = 0 := hc.2.2.2.1 K₁ hK₁ K hK hKne
  have hdisj : Disjoint K₁ K := hc.2.1 hK₁ hK hKne
  rw [wtBetween_eq_sum H hpart ((hc.1 K₁ hK₁).2.trans sc.dom_sub) (hKsub.trans sc.dom_sub) hdisj]
    at hwt0
  have hle : #(edgeBetween H e.1 e.2) ≤
      ∑ A ∈ K₁, ∑ B ∈ K, #(edgeBetween H A B) := by
    calc #(edgeBetween H e.1 e.2)
        ≤ ∑ B ∈ K, #(edgeBetween H e.1 B) :=
          Finset.single_le_sum (f := fun B ↦ #(edgeBetween H e.1 B)) (fun _ _ ↦ Nat.zero_le _) he2K
      _ ≤ ∑ A ∈ K₁, ∑ B ∈ K, #(edgeBetween H A B) :=
          Finset.single_le_sum (f := fun A ↦ ∑ B ∈ K, #(edgeBetween H A B))
            (fun _ _ ↦ Nat.zero_le _) he1K₁
  have hpos : 0 < #(edgeBetween H e.1 e.2) := Finset.card_pos.mpr (hedges e he_pe).2
  omega

/-- Construct a singleton leaf `SuperCluster` from a good cluster `u ∈ π`. -/
@[expose] noncomputable def leaf
    (hpart : IsClusterPartition π) {u : Finset V} (huπ : u ∈ π)
    (hgood : w ≤ degM H u) (hdeg_pos : 0 < degM H u) : SuperCluster H π w where
  tree := BuildTree.leaf u
  dom := {u}
  inCap := fun _ ↦ degM H u
  birthOut := fun _ ↦ degM H u
  phi := fun _ ↦ [([u], (degM H u : ℝ))]
  owner := fun _ ↦ BuildTree.leaf u
  tree_wf := trivial
  tree_bal := trivial
  verts_sub := Finset.Subset.refl {u}
  dom_sub := Finset.singleton_subset_iff.mpr huπ
  verts_good := fun v hv ↦ by
    rw [BuildTree.verts_leaf, Finset.mem_singleton] at hv
    exact hv ▸ hgood
  absorbed_small := fun z hz ↦ by
    simp [BuildTree.verts_leaf] at hz
  inCap_pos := fun _ _ ↦ hdeg_pos
  vert_phi := fun v hv ↦ by
    rw [BuildTree.verts_leaf, Finset.mem_singleton] at hv
    subst hv
    exact ⟨rfl, rfl, rfl⟩
  phi_nn := fun _ _ pw hpw ↦ by
    rw [List.mem_singleton] at hpw
    subst hpw
    exact Nat.cast_nonneg _
  phi_val := fun _ _ ↦ by
    rw [flowValue_cons, flowValue_nil, add_zero]
  phi_walk := fun y hy pw hpw ↦ by
    rw [Finset.mem_singleton] at hy
    rw [List.mem_singleton] at hpw
    subst y; subst pw
    refine ⟨⟨u, Finset.mem_singleton_self u, rfl⟩, rfl, List.nodup_singleton u, ?_, ?_⟩
    · intro c hc
      rw [List.mem_singleton] at hc
      subst c
      exact ⟨Finset.mem_singleton_self u, Or.inl rfl⟩
    · intro e he
      simp [BuildTree.pathEdges_singleton] at he
  cap_bound := fun e ↦ by
    rw [Finset.sum_singleton]
    have h0 : flowEdgeLoad [([u], (degM H u : ℝ))] e = 0 :=
      flowEdgeLoad_eq_zero_of_forall_ne fun pw hpw p hp ↦ by
        rw [List.mem_singleton] at hpw
        subst hpw
        simp [BuildTree.pathEdges_singleton] at hp
    rw [h0, mul_zero]
    exact clusterCap_nonneg H e
  exp_bound := by
    rw [Finset.sum_singleton, BuildTree.verts_leaf, Finset.sum_singleton]
    have hwt : wtBetween H {u} (π \ {u}) = degM H u := by
      rw [← cutM_eq_wtBetween_sdiff H hpart (Finset.singleton_subset_iff.mpr huπ), cutM_singleton]
    have hpos : (degM H u : ℝ) ≠ 0 := by exact_mod_cast hdeg_pos.ne'
    rw [hwt, flowExpWeight_cons, flowExpWeight_nil, add_zero]
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul]
    field_simp [hpos]
    exact le_rfl
  start_bound := fun v hv ↦ by
    rw [BuildTree.verts_leaf, Finset.mem_singleton] at hv
    subst v
    have hsdiff : ({u} : Finset (Finset V)) \ (BuildTree.leaf u).verts = ∅ := by
      simp [BuildTree.verts_leaf]
    rw [hsdiff, Finset.sum_empty, mul_zero, add_zero, Finset.sum_singleton]
    have hwt : wtBetween H {u} (π \ {u}) = degM H u := by
      rw [← cutM_eq_wtBetween_sdiff H hpart (Finset.singleton_subset_iff.mpr huπ), cutM_singleton]
    have hpos : (degM H u : ℝ) ≠ 0 := by exact_mod_cast hdeg_pos.ne'
    rw [hwt, flowStartLoad_cons, flowStartLoad_nil, add_zero]
    simp only [List.head?_cons, ↓reduceIte]
    field_simp [hpos]
    exact le_rfl
  pot_bound := by
    have hsdiff : ({u} : Finset (Finset V)) \ (BuildTree.leaf u).verts = ∅ := by
      simp [BuildTree.verts_leaf]
    rw [hsdiff, Finset.sum_empty, add_zero, BuildTree.verts_leaf, Finset.sum_singleton,
      cutM_singleton]

theorem wtBetween_sdiff_insert_add (hpart : IsClusterPartition π)
    {D : Finset (Finset V)} (hD : D ⊆ π) {z y : Finset V}
    (hzπ : z ∈ π) (hzD : z ∉ D) (hyD : y ∈ D) :
    wtBetween H {y} (π \ insert z D) + #(edgeBetween H y z) = wtBetween H {y} (π \ D) := by
  have hyπ : y ∈ π := hD hyD
  have hyne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
  have hsp : π \ D = insert z (π \ insert z D) := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hCπ, hCnD⟩
      by_cases hCz : C = z
      · exact Or.inl hCz
      · exact Or.inr ⟨hCπ, hCz, hCnD⟩
    · rintro (rfl | ⟨hCπ, -, hCnD⟩)
      · exact ⟨hzπ, hzD⟩
      · exact ⟨hCπ, hCnD⟩
  have hzn : z ∉ π \ insert z D := by simp
  rw [wtBetween_singleton_left H hpart hyπ Finset.sdiff_subset (by simp [hyD]),
    wtBetween_singleton_left H hpart hyπ Finset.sdiff_subset (by simp [hyD]),
    hsp, Finset.sum_insert hzn]
  omega

theorem degM_eq_inCap_add_birthOut (hpart : IsClusterPartition π)
    {D : Finset (Finset V)} (hD : D ⊆ π) {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ D) :
    degM H z = wtBetween H {z} D + wtBetween H {z} (π \ insert z D) := by
  rw [degM_eq_sum_sdiff H hpart hzπ,
    wtBetween_singleton_left H hpart hzπ hD hzD,
    wtBetween_singleton_left H hpart hzπ Finset.sdiff_subset (by simp)]
  have hsp : π.erase z = D ∪ (π \ insert z D) := by
    ext C
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, not_or]
    by_cases hCD : C ∈ D
    · have hne : C ≠ z := fun h ↦ hzD (h ▸ hCD)
      simp [hCD, hne, hD hCD]
    · by_cases hCz : C = z <;> simp [hCD, hCz, hzD]
  have hdisj : Disjoint D (π \ insert z D) :=
    Finset.disjoint_left.mpr fun C h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem h1)
  rw [hsp, Finset.sum_union hdisj]

/-- Absorb a single small cluster `z ∈ π \ sc.dom` having at least `3/4` of its incident edges
entering `sc.dom`. Preserves all `SuperCluster` invariants. -/
@[expose] noncomputable def absorbStep (sc : SuperCluster H π w) (hpart : IsClusterPartition π)
    {z : Finset V} (hzπ : z ∈ π) (hzD : z ∉ sc.dom)
    (hsmall : degM H z < w) (hdeg_pos : 0 < degM H z)
    (h34 : 3 * degM H z ≤ 4 * wtBetween H {z} sc.dom) : SuperCluster H π w :=
  let Nz : Finset (Finset V) := sc.dom.filter fun y ↦ 0 < #(edgeBetween H z y)
  let phiZ : ClusterFlow (Finset V) :=
    flowSum Nz fun y ↦
      flowExtend (flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ)) (sc.phi y)) z
  let inCap' : Finset V → ℕ := fun y ↦ if y = z then wtBetween H {z} sc.dom else sc.inCap y
  let birthOut' : Finset V → ℕ :=
    fun y ↦ if y = z then wtBetween H {z} (π \ insert z sc.dom) else sc.birthOut y
  let phi' : Finset V → ClusterFlow (Finset V) := fun y ↦ if y = z then phiZ else sc.phi y
  let owner' : Finset V → BuildTree (Finset V) := fun y ↦ if y = z then sc.tree else sc.owner y
  have hznT : z ∉ sc.tree.verts := fun h ↦ hzD (sc.verts_sub h)
  have hinZ_pos : 0 < wtBetween H {z} sc.dom := by omega
  have hdeg_split : degM H z = wtBetween H {z} sc.dom + wtBetween H {z} (π \ insert z sc.dom) :=
    degM_eq_inCap_add_birthOut hpart sc.dom_sub hzπ hzD
  have hratio_le :
      (wtBetween H {z} (π \ insert z sc.dom) : ℝ) / (wtBetween H {z} sc.dom : ℝ) ≤ 1 / 3 := by
    have hnat : 3 * wtBetween H {z} (π \ insert z sc.dom) ≤ wtBetween H {z} sc.dom := by omega
    have hpos : (0 : ℝ) < (wtBetween H {z} sc.dom : ℝ) := by exact_mod_cast hinZ_pos
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
    have hcast : (3 : ℝ) * (wtBetween H {z} (π \ insert z sc.dom) : ℝ) ≤
        (wtBetween H {z} sc.dom : ℝ) := by exact_mod_cast hnat
    linarith
  have hphiZ_nn : IsNonnegFlow phiZ := by
    refine isNonnegFlow_flowSum fun y hy ↦ isNonnegFlow_extend ?_ z
    exact isNonnegFlow_scale (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sc.phi_nn y (Finset.mem_filter.mp hy).1)
  have hphiZ_val : flowValue phiZ = (wtBetween H {z} sc.dom : ℝ) := by
    dsimp only [phiZ]
    rw [flowValue_flowSum]
    have hterm : ∀ y ∈ Nz,
        flowValue (flowExtend (flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ))
          (sc.phi y)) z) = (#(edgeBetween H z y) : ℝ) := by
      intro y hy
      have hyD := (Finset.mem_filter.mp hy).1
      have hpos : (sc.inCap y : ℝ) ≠ 0 := by exact_mod_cast (sc.inCap_pos y hyD).ne'
      rw [flowValue_extend, flowValue_scale, sc.phi_val y hyD]
      field_simp [hpos]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum,
      wtBetween_singleton_left H hpart hzπ sc.dom_sub hzD]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyD hnot ↦ ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hyD, Nat.pos_of_ne_zero hne⟩)
  have hphiZ_edge (e : Sym2 (Finset V)) :
      flowEdgeLoad phiZ e =
        (∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
          flowEdgeLoad (sc.phi y) e) +
        (∑ y ∈ sc.dom, if s(y, z) = e then (#(edgeBetween H y z) : ℝ) else 0) := by
    dsimp only [phiZ]
    rw [flowEdgeLoad_flowSum]
    have hterm : ∀ y ∈ Nz,
        flowEdgeLoad (flowExtend (flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ))
          (sc.phi y)) z) e =
        ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowEdgeLoad (sc.phi y) e +
          (if s(y, z) = e then (#(edgeBetween H y z) : ℝ) else 0) := by
      intro y hy
      have hyD := (Finset.mem_filter.mp hy).1
      have hlast : ∀ pw ∈ flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ)) (sc.phi y),
          pw.1.getLast? = some y := by
        intro pw hpw
        rcases mem_flowScale.mp hpw with ⟨q, hq, rfl⟩
        exact (sc.phi_walk y hyD q hq).2.1
      have hpos : (sc.inCap y : ℝ) ≠ 0 := by exact_mod_cast (sc.inCap_pos y hyD).ne'
      rw [flowEdgeLoad_extend hlast, flowEdgeLoad_scale, flowValue_scale, sc.phi_val y hyD,
        edgeBetween_comm H z y]
      have hsimp : (#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ) * (sc.inCap y : ℝ) =
          (#(edgeBetween H y z) : ℝ) := by field_simp [hpos]
      rw [hsimp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyD hnot ↦ ?_
      have h0 : #(edgeBetween H z y) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hyD, Nat.pos_of_ne_zero hne⟩)
      rw [edgeBetween_comm H y z, h0]; simp
    · refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyD hnot ↦ ?_
      have h0 : #(edgeBetween H z y) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hyD, Nat.pos_of_ne_zero hne⟩)
      rw [edgeBetween_comm H y z, h0]; simp
  have hphiZ_exp :
      flowExpWeight phiZ =
        3 * ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
          flowExpWeight (sc.phi y) := by
    dsimp only [phiZ]
    rw [flowExpWeight_flowSum, Finset.mul_sum]
    have hterm : ∀ y ∈ Nz,
        flowExpWeight (flowExtend (flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ))
          (sc.phi y)) z) =
        3 * (((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowExpWeight (sc.phi y)) := by
      intro y hy
      have hyD := (Finset.mem_filter.mp hy).1
      have hne : ∀ pw ∈ flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ)) (sc.phi y),
          pw.1 ≠ [] := by
        intro pw hpw
        rcases mem_flowScale.mp hpw with ⟨q, hq, rfl⟩
        exact sc.phi_ne_nil hyD (pw := q) hq
      rw [flowExpWeight_extend hne, flowExpWeight_scale, edgeBetween_comm H z y]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyD hnot ↦ ?_
    have h0 : #(edgeBetween H z y) = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hyD, Nat.pos_of_ne_zero hne⟩)
    rw [edgeBetween_comm H y z, h0]; simp
  have hphiZ_start (u : Finset V) :
      flowStartLoad phiZ u =
        ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
          flowStartLoad (sc.phi y) u := by
    dsimp only [phiZ]
    rw [flowStartLoad_flowSum]
    have hterm : ∀ y ∈ Nz,
        flowStartLoad (flowExtend (flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ))
          (sc.phi y)) z) u =
        ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowStartLoad (sc.phi y) u := by
      intro y hy
      have hyD := (Finset.mem_filter.mp hy).1
      have hne : ∀ pw ∈ flowScale ((#(edgeBetween H z y) : ℝ) / (sc.inCap y : ℝ)) (sc.phi y),
          pw.1 ≠ [] := by
        intro pw hpw
        rcases mem_flowScale.mp hpw with ⟨q, hq, rfl⟩
        exact sc.phi_ne_nil hyD (pw := q) hq
      rw [flowStartLoad_extend hne, flowStartLoad_scale, edgeBetween_comm H z y]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyD hnot ↦ ?_
    have h0 : #(edgeBetween H z y) = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hyD, Nat.pos_of_ne_zero hne⟩)
    rw [edgeBetween_comm H y z, h0]; simp
  { tree := sc.tree
    dom := insert z sc.dom
    inCap := inCap'
    birthOut := birthOut'
    phi := phi'
    owner := owner'
    tree_wf := sc.tree_wf
    tree_bal := sc.tree_bal
    verts_sub := sc.verts_sub.trans (Finset.subset_insert z sc.dom)
    dom_sub := Finset.insert_subset hzπ sc.dom_sub
    verts_good := sc.verts_good
    absorbed_small := fun x hx ↦ by
      rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnT⟩
      rcases Finset.mem_insert.mp hxI with rfl | hxD
      · exact hsmall
      · exact sc.absorbed_small x (Finset.mem_sdiff.mpr ⟨hxD, hxnT⟩)
    inCap_pos := fun y hy ↦ by
      dsimp only [inCap']
      rcases Finset.mem_insert.mp hy with rfl | hyD
      · simp [hinZ_pos]
      · have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [hne, sc.inCap_pos y hyD]
    vert_phi := fun u hu ↦ by
      have hne : u ≠ z := fun h ↦ hznT (h ▸ hu)
      simpa [inCap', birthOut', phi', hne] using sc.vert_phi u hu
    phi_nn := fun y hy ↦ by
      dsimp only [phi']
      rcases Finset.mem_insert.mp hy with rfl | hyD
      · simp [hphiZ_nn]
      · have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [hne, sc.phi_nn y hyD]
    phi_val := fun y hy ↦ by
      dsimp only [phi', inCap']
      rcases Finset.mem_insert.mp hy with rfl | hyD
      · simp [hphiZ_val]
      · have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [hne, sc.phi_val y hyD]
    phi_walk := fun y hy pw hpw ↦ by
      dsimp only [phi', owner'] at hpw ⊢
      rcases Finset.mem_insert.mp hy with hyz | hyD
      · subst y
        simp only [↓reduceIte] at hpw
        rcases mem_flowSum.mp hpw with ⟨y₀, hy₀N, hmem⟩
        rcases Finset.mem_filter.mp hy₀N with ⟨hy₀D, hpos_e⟩
        rcases mem_flowExtend.mp hmem with ⟨q, hq, rfl⟩
        rcases mem_flowScale.mp hq with ⟨r, hr, rfl⟩
        obtain ⟨⟨u, huT, hhd⟩, hlast, hnd, hmem_r, hedges_r⟩ := sc.phi_walk y₀ hy₀D r hr
        have hr_ne : r.1 ≠ [] := sc.phi_ne_nil hy₀D hr
        have hhd' : (r.1 ++ [z]).head? = some u := by
          rw [List.head?_append_of_ne_nil _ hr_ne, hhd]
        refine ⟨⟨u, huT, hhd'⟩, by simp, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton z, fun a ha b hb heq ↦ ?_⟩
          rw [List.mem_singleton] at hb
          subst hb; subst heq
          exact hzD (hmem_r a ha).1
        · intro c hc
          rcases List.mem_append.mp hc with hcr | hcz
          · obtain ⟨hcD, hc_own⟩ := hmem_r c hcr
            have hcnz : c ≠ z := fun h ↦ hzD (h ▸ hcD)
            refine ⟨Finset.mem_insert_of_mem hcD, ?_⟩
            rcases hc_own with hchead | ⟨hcdiff, hsub, u', hu', hu'h⟩
            · left; rwa [List.head?_append_of_ne_nil _ hr_ne]
            · right
              refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hcD,
                (Finset.mem_sdiff.mp hcdiff).2⟩, ?_, ?_⟩
              · simpa [hcnz] using hsub
              · exact ⟨u', by simpa [hcnz] using hu',
                  by rwa [List.head?_append_of_ne_nil _ hr_ne]⟩
          · rw [List.mem_singleton] at hcz
            subst c
            refine ⟨Finset.mem_insert_self z sc.dom, Or.inr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_insert_self z sc.dom, hznT⟩, ?_, ?_⟩⟩
            · simp only [↓reduceIte]; exact BuildTree.IsSubtree.refl sc.tree
            · exact ⟨u, by simpa using huT, hhd'⟩
        · intro e he
          have hpe := BuildTree.pathEdges_append hlast (rfl : [z].head? = some z)
          rw [hpe, BuildTree.pathEdges_singleton] at he
          rcases List.mem_append.mp he with her | hez
          · exact hedges_r e her
          · rw [List.mem_singleton] at hez
            subst hez
            refine ⟨fun h ↦ by dsimp only at h; exact hzD (h ▸ hy₀D), ?_⟩
            rw [edgeBetween_comm]
            exact Finset.card_pos.mp hpos_e
      · have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp only [hne, ↓reduceIte] at hpw
        obtain ⟨hhd, hlast, hnd, hmem_r, hedges_r⟩ := sc.phi_walk y hyD pw hpw
        refine ⟨hhd, hlast, hnd, fun c hc ↦ ?_, hedges_r⟩
        obtain ⟨hcD, hc_own⟩ := hmem_r c hc
        have hcnz : c ≠ z := fun h ↦ hzD (h ▸ hcD)
        refine ⟨Finset.mem_insert_of_mem hcD, ?_⟩
        rcases hc_own with hchead | ⟨hcdiff, hsub, u', hu', hu'h⟩
        · exact Or.inl hchead
        · right
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hcD,
            (Finset.mem_sdiff.mp hcdiff).2⟩, by simpa [hcnz] using hsub,
            ⟨u', by simpa [hcnz] using hu', hu'h⟩⟩
    cap_bound := fun e ↦ by
      rw [Finset.sum_insert hzD]
      have hrem_eq :
          ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (inCap' y : ℝ)) *
                flowEdgeLoad (phi' y) e =
            ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowEdgeLoad (sc.phi y) e := by
        refine Finset.sum_congr rfl fun y hyD ↦ ?_
        have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [inCap', phi', hne]
      rw [hrem_eq]
      dsimp only [inCap', phi']
      simp only [↓reduceIte]
      rw [hphiZ_edge e]
      let r : ℝ := (wtBetween H {z} (π \ insert z sc.dom) : ℝ) / (wtBetween H {z} sc.dom : ℝ)
      have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hr_le1 : r ≤ 1 := hratio_le.trans (by norm_num)
      by_cases hinc : ∃ y₀ ∈ sc.dom, s(y₀, z) = e
      · obtain ⟨y₀, hy₀D, rfl⟩ := hinc
        have hzero : ∀ y ∈ sc.dom, flowEdgeLoad (sc.phi y) s(y₀, z) = 0 := by
          intro y hyD
          refine sc.phi_edgeLoad_zero_of_not_inside hyD fun a ha b hb heq ↦ ?_
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
          · exact hzD hb
          · exact hzD ha
        have hsum1 :
            ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
              flowEdgeLoad (sc.phi y) s(y₀, z) = 0 :=
          Finset.sum_eq_zero fun y hyD ↦ by rw [hzero y hyD, mul_zero]
        have hsum2 :
            ∑ y ∈ sc.dom, ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
              flowEdgeLoad (sc.phi y) s(y₀, z) = 0 :=
          Finset.sum_eq_zero fun y hyD ↦ by rw [hzero y hyD, mul_zero]
        have hsum_single :
            (∑ y ∈ sc.dom, if s(y, z) = s(y₀, z) then (#(edgeBetween H y z) : ℝ) else 0) =
              (#(edgeBetween H y₀ z) : ℝ) := by
          rw [Finset.sum_eq_single y₀]
          · simp
          · intro y hyD hne
            have hsn : s(y, z) ≠ s(y₀, z) := by
              intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, -⟩ | ⟨h1, h2⟩
              · exact hne h1
              · exact hzD (h1 ▸ hyD)
            simp [hsn]
          · intro hnot; exact (hnot hy₀D).elim
        rw [hsum1, zero_add, hsum2, add_zero, hsum_single, clusterCap_mk]
        nlinarith [Nat.cast_nonneg (α := ℝ) #(edgeBetween H y₀ z)]
      · have hsum0 :
            (∑ y ∈ sc.dom, if s(y, z) = e then (#(edgeBetween H y z) : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun y hyD ↦ by
            simp [show s(y, z) ≠ e from fun h ↦ hinc ⟨y, hyD, h⟩]
        rw [hsum0, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ y ∈ sc.dom,
              (r * (((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowEdgeLoad (sc.phi y) e) +
                ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                  flowEdgeLoad (sc.phi y) e)
            ≤ ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowEdgeLoad (sc.phi y) e := by
                refine Finset.sum_le_sum fun y hyD ↦ ?_
                have hadd :
                    (wtBetween H {y} (π \ insert z sc.dom) : ℝ) + (#(edgeBetween H y z) : ℝ) =
                      (wtBetween H {y} (π \ sc.dom) : ℝ) := by
                  exact_mod_cast wtBetween_sdiff_insert_add hpart sc.dom_sub hzπ hzD hyD
                have hel_nn : 0 ≤ flowEdgeLoad (sc.phi y) e :=
                  flowEdgeLoad_nonneg (sc.phi_nn y hyD) e
                have hterm_nn :
                    0 ≤ ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
                      flowEdgeLoad (sc.phi y) e :=
                  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hel_nn
                have h1 :
                    r * (((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
                        flowEdgeLoad (sc.phi y) e) ≤
                      ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
                        flowEdgeLoad (sc.phi y) e := by nlinarith
                have h2 :
                    ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowEdgeLoad (sc.phi y) e +
                      ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                        flowEdgeLoad (sc.phi y) e =
                      ((wtBetween H {y} (π \ sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                        flowEdgeLoad (sc.phi y) e := by
                  rw [← hadd]; ring
                linarith
          _ ≤ clusterCap H e := sc.cap_bound e
    exp_bound := by
      rw [Finset.sum_insert hzD]
      have hrem_eq :
          ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (inCap' y : ℝ)) *
                flowExpWeight (phi' y) =
            ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowExpWeight (sc.phi y) := by
        refine Finset.sum_congr rfl fun y hyD ↦ ?_
        have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [inCap', phi', hne]
      rw [hrem_eq]
      dsimp only [inCap', phi']
      simp only [↓reduceIte]
      rw [hphiZ_exp]
      let r : ℝ := (wtBetween H {z} (π \ insert z sc.dom) : ℝ) / (wtBetween H {z} sc.dom : ℝ)
      have h3r : r * 3 ≤ 1 := by linarith
      have hexp_nn (y : Finset V) (hyD : y ∈ sc.dom) : 0 ≤ flowExpWeight (sc.phi y) := by
        have h := three_pow_mul_flowValue_filter_le_flowExpWeight (sc.phi_nn y hyD) 0
        have hnn := flowValue_nonneg (isNonnegFlow_filter (sc.phi_nn y hyD)
          fun pw ↦ decide (0 ≤ pw.1.length - 1))
        simp only [pow_zero, one_mul] at h
        linarith
      have hsum_nn :
          0 ≤ ∑ y ∈ sc.dom,
            ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowExpWeight (sc.phi y) :=
        Finset.sum_nonneg fun y hyD ↦
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hexp_nn y hyD)
      have hstep1 :
          r * (3 * ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
              flowExpWeight (sc.phi y)) ≤
            ∑ y ∈ sc.dom,
              ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) * flowExpWeight (sc.phi y) := by
        have : r * (3 * ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
            flowExpWeight (sc.phi y)) =
            (r * 3) * ∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
              flowExpWeight (sc.phi y) := by ring
        rw [this]
        nlinarith
      have hstep2 :
          (∑ y ∈ sc.dom, ((#(edgeBetween H y z) : ℝ) / (sc.inCap y : ℝ)) *
              flowExpWeight (sc.phi y)) +
            (∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowExpWeight (sc.phi y)) =
          ∑ y ∈ sc.dom,
            ((wtBetween H {y} (π \ sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
              flowExpWeight (sc.phi y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y hyD ↦ ?_
        have hadd :
            (wtBetween H {y} (π \ insert z sc.dom) : ℝ) + (#(edgeBetween H y z) : ℝ) =
              (wtBetween H {y} (π \ sc.dom) : ℝ) := by
          exact_mod_cast wtBetween_sdiff_insert_add hpart sc.dom_sub hzπ hzD hyD
        rw [← hadd]; ring
      linarith [sc.exp_bound]
    start_bound := fun u hu ↦ by
      rw [Finset.sum_insert hzD]
      have hsdiff_eq : insert z sc.dom \ sc.tree.verts = insert z (sc.dom \ sc.tree.verts) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxD, hxnT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxD, hxnT⟩
        · rintro (rfl | ⟨hxD, hxnT⟩)
          · exact ⟨Or.inl rfl, hznT⟩
          · exact ⟨Or.inr hxD, hxnT⟩
      have hz_nsdiff : z ∉ sc.dom \ sc.tree.verts := fun h ↦ hzD (Finset.mem_sdiff.mp h).1
      rw [hsdiff_eq, Finset.sum_insert hz_nsdiff]
      have hrem1 :
          ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (inCap' y : ℝ)) *
                flowStartLoad (phi' y) u =
            ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowStartLoad (sc.phi y) u := by
        refine Finset.sum_congr rfl fun y hyD ↦ ?_
        have hne : y ≠ z := fun h ↦ hzD (h ▸ hyD)
        simp [inCap', phi', hne]
      have hrem2 :
          ∑ y ∈ sc.dom \ sc.tree.verts,
              ((birthOut' y : ℝ) / (inCap' y : ℝ)) * flowStartLoad (phi' y) u =
            ∑ y ∈ sc.dom \ sc.tree.verts,
              ((sc.birthOut y : ℝ) / (sc.inCap y : ℝ)) * flowStartLoad (sc.phi y) u := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne : y ≠ z := fun h ↦ hzD (h ▸ (Finset.mem_sdiff.mp hy).1)
        simp [birthOut', inCap', phi', hne]
      rw [hrem1, hrem2]
      dsimp only [birthOut', inCap', phi']
      simp only [↓reduceIte]
      let r : ℝ := (wtBetween H {z} (π \ insert z sc.dom) : ℝ) / (wtBetween H {z} sc.dom : ℝ)
      let Sz : ℝ := flowStartLoad phiZ u
      have hSz_nn : 0 ≤ Sz := flowStartLoad_nonneg hphiZ_nn u
      have h3r : 3 * r ≤ 1 := by linarith
      have hadd_sum :
          Sz + ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ insert z sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowStartLoad (sc.phi y) u =
            ∑ y ∈ sc.dom,
              ((wtBetween H {y} (π \ sc.dom) : ℝ) / (sc.inCap y : ℝ)) *
                flowStartLoad (sc.phi y) u := by
        dsimp only [Sz]
        rw [hphiZ_start u, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y hyD ↦ ?_
        have hadd :
            (wtBetween H {y} (π \ insert z sc.dom) : ℝ) + (#(edgeBetween H y z) : ℝ) =
              (wtBetween H {y} (π \ sc.dom) : ℝ) := by
          exact_mod_cast wtBetween_sdiff_insert_add hpart sc.dom_sub hzπ hzD hyD
        rw [← hadd]; ring
      have hsb := sc.start_bound u hu
      nlinarith
    pot_bound := by
      have hsdiff_eq : insert z sc.dom \ sc.tree.verts = insert z (sc.dom \ sc.tree.verts) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxD, hxnT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxD, hxnT⟩
        · rintro (rfl | ⟨hxD, hxnT⟩)
          · exact ⟨Or.inl rfl, hznT⟩
          · exact ⟨Or.inr hxD, hxnT⟩
      have hz_nsdiff : z ∉ sc.dom \ sc.tree.verts := fun h ↦ hzD (Finset.mem_sdiff.mp h).1
      rw [hsdiff_eq, Finset.sum_insert hz_nsdiff]
      have hcut := cutM_insert_add H hpart sc.dom_sub hzπ hzD
      have hpot := sc.pot_bound
      omega }

theorem wtBetween_sdiff_union_le (hpart : IsClusterPartition π)
    {D₁ D₂ : Finset (Finset V)} (hD₁ : D₁ ⊆ π) {y : Finset V} (hy : y ∈ D₁) :
    wtBetween H {y} (π \ (D₁ ∪ D₂)) ≤ wtBetween H {y} (π \ D₁) := by
  have hyπ : y ∈ π := hD₁ hy
  rw [wtBetween_singleton_left H hpart hyπ Finset.sdiff_subset (by simp [hy]),
    wtBetween_singleton_left H hpart hyπ Finset.sdiff_subset (by simp [hy])]
  refine Finset.sum_le_sum_of_subset ?_
  intro C hC
  rcases Finset.mem_sdiff.mp hC with ⟨hCπ, hCn⟩
  exact Finset.mem_sdiff.mpr ⟨hCπ, fun h ↦ hCn (Finset.mem_union_left _ h)⟩

/-- Merge two disjoint `SuperCluster`s along good endpoints `u₀ ∈ sc₁.tree.verts`,
`v₀ ∈ sc₂.tree.verts` with `sc₂.tree.diamH ≤ sc₁.tree.diamH`. -/
@[expose] noncomputable def mergePair (sc₁ sc₂ : SuperCluster H π w) (hpart : IsClusterPartition π)
    (hdisj : Disjoint sc₁.dom sc₂.dom) {u₀ v₀ : Finset V}
    (hu₀ : u₀ ∈ sc₁.tree.verts) (hv₀ : v₀ ∈ sc₂.tree.verts)
    (hbal : sc₂.tree.diamH ≤ sc₁.tree.diamH) : SuperCluster H π w :=
  let T' : BuildTree (Finset V) := BuildTree.merge sc₁.tree sc₂.tree u₀ v₀
  let D' : Finset (Finset V) := sc₁.dom ∪ sc₂.dom
  let inCap' : Finset V → ℕ := fun y ↦ if y ∈ sc₁.dom then sc₁.inCap y else sc₂.inCap y
  let birthOut' : Finset V → ℕ := fun y ↦ if y ∈ sc₁.dom then sc₁.birthOut y else sc₂.birthOut y
  let phi' : Finset V → ClusterFlow (Finset V) :=
    fun y ↦ if y ∈ sc₁.dom then sc₁.phi y else sc₂.phi y
  let owner' : Finset V → BuildTree (Finset V) :=
    fun y ↦ if y ∈ sc₁.dom then sc₁.owner y else sc₂.owner y
  have hdisjT : Disjoint sc₁.tree.verts sc₂.tree.verts :=
    hdisj.mono sc₁.verts_sub sc₂.verts_sub
  have hsdiff_eq : D' \ T'.verts = (sc₁.dom \ sc₁.tree.verts) ∪ (sc₂.dom \ sc₂.tree.verts) := by
    ext x
    simp only [D', T', BuildTree.verts_merge, Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hx1 | hx2, hxn1, hxn2⟩
      · exact Or.inl ⟨hx1, hxn1⟩
      · exact Or.inr ⟨hx2, hxn2⟩
    · rintro (⟨hx1, hxn1⟩ | ⟨hx2, hxn2⟩)
      · exact ⟨Or.inl hx1, hxn1, fun h ↦ Finset.disjoint_left.mp hdisj hx1 (sc₂.verts_sub h)⟩
      · exact ⟨Or.inr hx2, fun h ↦ Finset.disjoint_right.mp hdisj hx2 (sc₁.verts_sub h), hxn2⟩
  have hsdiff_disj : Disjoint (sc₁.dom \ sc₁.tree.verts) (sc₂.dom \ sc₂.tree.verts) :=
    hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  { tree := T'
    dom := D'
    inCap := inCap'
    birthOut := birthOut'
    phi := phi'
    owner := owner'
    tree_wf := ⟨sc₁.tree_wf, sc₂.tree_wf, hdisjT, hu₀, hv₀⟩
    tree_bal := ⟨sc₁.tree_bal, sc₂.tree_bal, hbal⟩
    verts_sub := by
      dsimp only [T', D']
      rw [BuildTree.verts_merge]
      exact Finset.union_subset_union sc₁.verts_sub sc₂.verts_sub
    dom_sub := Finset.union_subset sc₁.dom_sub sc₂.dom_sub
    verts_good := fun u hu ↦ by
      rw [BuildTree.verts_merge, Finset.mem_union] at hu
      rcases hu with hu1 | hu2
      · exact sc₁.verts_good u hu1
      · exact sc₂.verts_good u hu2
    absorbed_small := fun z hz ↦ by
      rw [hsdiff_eq, Finset.mem_union] at hz
      rcases hz with hz1 | hz2
      · exact sc₁.absorbed_small z hz1
      · exact sc₂.absorbed_small z hz2
    inCap_pos := fun y hy ↦ by
      dsimp only [inCap']
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp [hy1, sc₁.inCap_pos y hy1]
      · have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp [hn1, sc₂.inCap_pos y hy2]
    vert_phi := fun u hu ↦ by
      dsimp only [inCap', birthOut', phi']
      rw [BuildTree.verts_merge, Finset.mem_union] at hu
      rcases hu with hu1 | hu2
      · simp [sc₁.verts_sub hu1, sc₁.vert_phi u hu1]
      · have hn1 : u ∉ sc₁.dom := Finset.disjoint_right.mp hdisj (sc₂.verts_sub hu2)
        simp [hn1, sc₂.vert_phi u hu2]
    phi_nn := fun y hy ↦ by
      dsimp only [phi']
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp [hy1, sc₁.phi_nn y hy1]
      · have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp [hn1, sc₂.phi_nn y hy2]
    phi_val := fun y hy ↦ by
      dsimp only [phi', inCap']
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp [hy1, sc₁.phi_val y hy1]
      · have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp [hn1, sc₂.phi_val y hy2]
    phi_walk := fun y hy pw hpw ↦ by
      dsimp only [phi', owner'] at hpw ⊢
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · simp only [hy1, ↓reduceIte] at hpw
        obtain ⟨⟨u, hu1, hhd⟩, hlast, hnd, hmem, hedges⟩ := sc₁.phi_walk y hy1 pw hpw
        refine ⟨⟨u, by rw [BuildTree.verts_merge]; exact Finset.mem_union_left _ hu1, hhd⟩,
          hlast, hnd, fun c hc ↦ ?_, hedges⟩
        obtain ⟨hc1, hown⟩ := hmem c hc
        refine ⟨Finset.mem_union_left _ hc1, ?_⟩
        rcases hown with hch | ⟨hcdiff, hsub, u', hu', hu'h⟩
        · exact Or.inl hch
        · right
          refine ⟨by rw [hsdiff_eq]; exact Finset.mem_union_left _ hcdiff,
            by simp only [hc1, ↓reduceIte]; exact BuildTree.IsSubtree.left hsub,
            ⟨u', by simpa [hc1] using hu', hu'h⟩⟩
      · have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp only [hn1, ↓reduceIte] at hpw
        obtain ⟨⟨v, hv2, hhd⟩, hlast, hnd, hmem, hedges⟩ := sc₂.phi_walk y hy2 pw hpw
        refine ⟨⟨v, by rw [BuildTree.verts_merge]; exact Finset.mem_union_right _ hv2, hhd⟩,
          hlast, hnd, fun c hc ↦ ?_, hedges⟩
        obtain ⟨hc2, hown⟩ := hmem c hc
        have hcn1 : c ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hc2
        refine ⟨Finset.mem_union_right _ hc2, ?_⟩
        rcases hown with hch | ⟨hcdiff, hsub, v', hv', hv'h⟩
        · exact Or.inl hch
        · right
          refine ⟨by rw [hsdiff_eq]; exact Finset.mem_union_right _ hcdiff,
            by simp only [hcn1, ↓reduceIte]; exact BuildTree.IsSubtree.right hsub,
            ⟨v', by simpa [hcn1] using hv', hv'h⟩⟩
    cap_bound := fun e ↦ by
      rw [Finset.sum_union hdisj]
      have hs1 :
          ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowEdgeLoad (phi' y) e ≤
            ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y : ℝ)) *
              flowEdgeLoad (sc₁.phi y) e := by
        refine Finset.sum_le_sum fun y hy1 ↦ ?_
        simp only [inCap', phi', hy1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₁.phi_nn y hy1) e)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast wtBetween_sdiff_union_le hpart sc₁.dom_sub hy1
      have hs2 :
          ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowEdgeLoad (phi' y) e ≤
            ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y : ℝ)) *
              flowEdgeLoad (sc₂.phi y) e := by
        refine Finset.sum_le_sum fun y hy2 ↦ ?_
        have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp only [inCap', phi', hn1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (flowEdgeLoad_nonneg (sc₂.phi_nn y hy2) e)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hcomm : D' = sc₂.dom ∪ sc₁.dom := Finset.union_comm _ _
        rw [hcomm]
        exact_mod_cast wtBetween_sdiff_union_le hpart sc₂.dom_sub hy2
      by_cases h1 : ∃ a ∈ sc₁.dom, ∃ b ∈ sc₁.dom, s(a, b) = e
      · obtain ⟨a, ha1, b, hb1, rfl⟩ := h1
        have hzero2 :
            ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowEdgeLoad (phi' y) s(a, b) = 0 := by
          refine Finset.sum_eq_zero fun y hy2 ↦ ?_
          have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
          simp only [phi', hn1, ↓reduceIte]
          have h0 : flowEdgeLoad (sc₂.phi y) s(a, b) = 0 := by
            refine sc₂.phi_edgeLoad_zero_of_not_inside hy2 fun c hc d hd heq ↦ ?_
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact Finset.disjoint_left.mp hdisj ha1 hc
            · exact Finset.disjoint_left.mp hdisj ha1 hd
          rw [h0, mul_zero]
        rw [hzero2, add_zero]
        exact hs1.trans (sc₁.cap_bound s(a, b))
      · have hzero1 :
            ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowEdgeLoad (phi' y) e = 0 := by
          refine Finset.sum_eq_zero fun y hy1 ↦ ?_
          simp only [phi', hy1, ↓reduceIte]
          have h0 : flowEdgeLoad (sc₁.phi y) e = 0 :=
            sc₁.phi_edgeLoad_zero_of_not_inside hy1 fun a ha b hb heq ↦ h1 ⟨a, ha, b, hb, heq⟩
          rw [h0, mul_zero]
        rw [hzero1, zero_add]
        exact hs2.trans (sc₂.cap_bound e)
    exp_bound := by
      rw [Finset.sum_union hdisj, BuildTree.verts_merge, Finset.sum_union hdisjT]
      have hexp_nn (sc : SuperCluster H π w) (y : Finset V) (hy : y ∈ sc.dom) :
          0 ≤ flowExpWeight (sc.phi y) := by
        have h := three_pow_mul_flowValue_filter_le_flowExpWeight (sc.phi_nn y hy) 0
        have hnn := flowValue_nonneg (isNonnegFlow_filter (sc.phi_nn y hy)
          fun pw ↦ decide (0 ≤ pw.1.length - 1))
        simp only [pow_zero, one_mul] at h
        linarith
      have hs1 :
          ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowExpWeight (phi' y) ≤
            ∑ u ∈ sc₁.tree.verts, (degM H u : ℝ) := by
        refine (Finset.sum_le_sum fun y hy1 ↦ ?_).trans sc₁.exp_bound
        simp only [inCap', phi', hy1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (hexp_nn sc₁ y hy1)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast wtBetween_sdiff_union_le hpart sc₁.dom_sub hy1
      have hs2 :
          ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowExpWeight (phi' y) ≤
            ∑ u ∈ sc₂.tree.verts, (degM H u : ℝ) := by
        refine (Finset.sum_le_sum fun y hy2 ↦ ?_).trans sc₂.exp_bound
        have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
        simp only [inCap', phi', hn1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_right ?_ (hexp_nn sc₂ y hy2)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hcomm : D' = sc₂.dom ∪ sc₁.dom := Finset.union_comm _ _
        rw [hcomm]
        exact_mod_cast wtBetween_sdiff_union_le hpart sc₂.dom_sub hy2
      linarith
    start_bound := fun u hu ↦ by
      rw [Finset.sum_union hdisj, hsdiff_eq, Finset.sum_union hsdiff_disj]
      rw [BuildTree.verts_merge, Finset.mem_union] at hu
      rcases hu with hu1 | hu2
      · have hzero_sc2 (y : Finset V) (hy2 : y ∈ sc₂.dom) : flowStartLoad (sc₂.phi y) u = 0 := by
          refine flowStartLoad_eq_zero_of_forall_ne fun pw hpw hhead ↦ ?_
          obtain ⟨⟨v, hv2, hhd⟩, -⟩ := sc₂.phi_walk y hy2 pw hpw
          have heq : v = u := Option.some.inj (hhd.symm.trans hhead)
          exact Finset.disjoint_left.mp hdisjT hu1 (heq ▸ hv2)
        have hz_a :
            ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowStartLoad (phi' y) u = 0 :=
          Finset.sum_eq_zero fun y hy2 ↦ by
            have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
            simp [phi', hn1, hzero_sc2 y hy2]
        have hz_b :
            ∑ y ∈ sc₂.dom \ sc₂.tree.verts, ((birthOut' y : ℝ) / (inCap' y : ℝ)) *
              flowStartLoad (phi' y) u = 0 :=
          Finset.sum_eq_zero fun y hy2 ↦ by
            have hy2D := (Finset.mem_sdiff.mp hy2).1
            have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2D
            simp [phi', hn1, hzero_sc2 y hy2D]
        have hs1 :
            ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
                flowStartLoad (phi' y) u ≤
              ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ sc₁.dom) : ℝ) / (sc₁.inCap y : ℝ)) *
                flowStartLoad (sc₁.phi y) u := by
          refine Finset.sum_le_sum fun y hy1 ↦ ?_
          simp only [inCap', phi', hy1, ↓reduceIte]
          refine mul_le_mul_of_nonneg_right ?_ (flowStartLoad_nonneg (sc₁.phi_nn y hy1) u)
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast wtBetween_sdiff_union_le hpart sc₁.dom_sub hy1
        have hb1 :
            ∑ y ∈ sc₁.dom \ sc₁.tree.verts, ((birthOut' y : ℝ) / (inCap' y : ℝ)) *
                flowStartLoad (phi' y) u =
              ∑ y ∈ sc₁.dom \ sc₁.tree.verts, ((sc₁.birthOut y : ℝ) / (sc₁.inCap y : ℝ)) *
                flowStartLoad (sc₁.phi y) u := by
          refine Finset.sum_congr rfl fun y hy1 ↦ ?_
          simp [birthOut', inCap', phi', (Finset.mem_sdiff.mp hy1).1]
        rw [hz_a, add_zero, hz_b, add_zero, hb1]
        linarith [sc₁.start_bound u hu1]
      · have hzero_sc1 (y : Finset V) (hy1 : y ∈ sc₁.dom) : flowStartLoad (sc₁.phi y) u = 0 := by
          refine flowStartLoad_eq_zero_of_forall_ne fun pw hpw hhead ↦ ?_
          obtain ⟨⟨v, hv1, hhd⟩, -⟩ := sc₁.phi_walk y hy1 pw hpw
          have heq : v = u := Option.some.inj (hhd.symm.trans hhead)
          exact Finset.disjoint_right.mp hdisjT hu2 (heq ▸ hv1)
        have hz_a :
            ∑ y ∈ sc₁.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
              flowStartLoad (phi' y) u = 0 :=
          Finset.sum_eq_zero fun y hy1 ↦ by simp [phi', hy1, hzero_sc1 y hy1]
        have hz_b :
            ∑ y ∈ sc₁.dom \ sc₁.tree.verts, ((birthOut' y : ℝ) / (inCap' y : ℝ)) *
              flowStartLoad (phi' y) u = 0 :=
          Finset.sum_eq_zero fun y hy1 ↦ by
            simp [phi', (Finset.mem_sdiff.mp hy1).1, hzero_sc1 y (Finset.mem_sdiff.mp hy1).1]
        have hs2 :
            ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ D') : ℝ) / (inCap' y : ℝ)) *
                flowStartLoad (phi' y) u ≤
              ∑ y ∈ sc₂.dom, ((wtBetween H {y} (π \ sc₂.dom) : ℝ) / (sc₂.inCap y : ℝ)) *
                flowStartLoad (sc₂.phi y) u := by
          refine Finset.sum_le_sum fun y hy2 ↦ ?_
          have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj hy2
          simp only [inCap', phi', hn1, ↓reduceIte]
          refine mul_le_mul_of_nonneg_right ?_ (flowStartLoad_nonneg (sc₂.phi_nn y hy2) u)
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hcomm : D' = sc₂.dom ∪ sc₁.dom := Finset.union_comm _ _
          rw [hcomm]
          exact_mod_cast wtBetween_sdiff_union_le hpart sc₂.dom_sub hy2
        have hb2 :
            ∑ y ∈ sc₂.dom \ sc₂.tree.verts, ((birthOut' y : ℝ) / (inCap' y : ℝ)) *
                flowStartLoad (phi' y) u =
              ∑ y ∈ sc₂.dom \ sc₂.tree.verts, ((sc₂.birthOut y : ℝ) / (sc₂.inCap y : ℝ)) *
                flowStartLoad (sc₂.phi y) u := by
          refine Finset.sum_congr rfl fun y hy2 ↦ ?_
          have hn1 : y ∉ sc₁.dom := Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp hy2).1
          simp [birthOut', inCap', phi', hn1]
        rw [hz_a, zero_add, hz_b, zero_add, hb2]
        linarith [sc₂.start_bound u hu2]
    pot_bound := by
      rw [hsdiff_eq, Finset.sum_union hsdiff_disj, BuildTree.verts_merge, Finset.sum_union hdisjT]
      have hcut := cutM_union_le H hpart sc₁.dom_sub sc₂.dom_sub hdisj
      have hp1 := sc₁.pot_bound
      have hp2 := sc₂.pot_bound
      dsimp only [D']
      omega }

end SuperCluster

end SuperClusterDefs

end GridSuper

end Papers.arxiv_2407_07051.ExcludedGrid
