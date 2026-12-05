module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.Defs
import Mathlib.Tactic.Linarith

/-!
# CSR-Encoded Rooted Trees and Canonical DFS Euler Tour

Pure mathematical foundation for DFS Euler-tour reduction of pairwise lowest common ancestor
queries to `±1` range minimum queries (`main.tex:392–399`):

* `Papers.arxiv_2411_11049.TreeInstance`: rooted `n`-vertex tree `(T, s)` on `Fin n` with
  duplicate-free CSR adjacency lists and flat word encoding `encode`.
* `Papers.arxiv_2411_11049.TreeInstance.dfsTour`: canonical DFS Euler tour of length `2 * n - 1`.
* `Papers.arxiv_2411_11049.TreeInstance.euler`, `edepth`, `firstIdx`, `lastIdx`: indexed Euler
  tour, `±1` depth sequence, and first/last occurrence timestamps.

## Main results

* `Papers.arxiv_2411_11049.TreeInstance.edepth_pm1`: consecutive Euler-tour depths differ by `1`.
* `Papers.arxiv_2411_11049.TreeInstance.mem_subtree_interval_iff`: `k ∈ [firstIdx v, lastIdx v]`
  iff `v` is an ancestor of `euler k`.
* `Papers.arxiv_2411_11049.TreeInstance.euler_eq_lca₂_of_isMinDepth`: any depth-minimizer on
  `[min (firstIdx u) (firstIdx v), max (firstIdx u) (firstIdx v)]` yields `lca₂ hT s u v`.
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

/-! ### CSR-Encoded Rooted Tree Instances -/

/-- A rooted `n`-vertex tree `(T, s)` on `Fin n` presented by duplicate-free adjacency lists
for compressed sparse row (CSR) encoding on the Word RAM. -/
structure TreeInstance where
  /-- Number of vertices `n ≥ 1`. -/
  n : ℕ
  /-- Positivity of vertex count. -/
  hn : 0 < n
  /-- Underlying simple graph on `Fin n`. -/
  T : SimpleGraph (Fin n)
  /-- Tree certificate. -/
  hT : T.IsTree
  /-- Distinguished root vertex. -/
  s : Fin n
  /-- Adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list is duplicate-free. -/
  adj_nodup : ∀ u, (adj u).Nodup
  /-- Each adjacency list enumerates the exact neighborhood in `T`. -/
  adj_spec : ∀ u v, v ∈ adj u ↔ T.Adj u v

namespace TreeInstance

/-- Prefix sum of adjacency-list lengths up to index `i` (CSR offset table). -/
@[expose] def csrOffset {n : ℕ} (adj : Fin n → List (Fin n)) : ℕ → ℕ
  | 0 => 0
  | i + 1 => csrOffset adj i + if h : i < n then (adj ⟨i, h⟩).length else 0

theorem csrOffset_zero {n : ℕ} (adj : Fin n → List (Fin n)) : csrOffset adj 0 = 0 := rfl

theorem csrOffset_succ {n : ℕ} (adj : Fin n → List (Fin n)) {i : ℕ} (hi : i < n) :
    csrOffset adj (i + 1) = csrOffset adj i + (adj ⟨i, hi⟩).length := by
  simp [csrOffset, hi]

theorem csrOffset_mono {n : ℕ} (adj : Fin n → List (Fin n)) {i j : ℕ} (hij : i ≤ j) :
    csrOffset adj i ≤ csrOffset adj j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    dsimp only [csrOffset]
    omega

/-- Concatenated CSR neighbor array. -/
@[expose] def edgeWords (inst : TreeInstance) : List ℕ :=
  (List.finRange inst.n).flatMap fun u ↦ (inst.adj u).map Fin.val

/-- CSR offset array `[csrOffset 0, ..., csrOffset n]`. -/
@[expose] def offsetWords (inst : TreeInstance) : List ℕ :=
  (List.range (inst.n + 1)).map (csrOffset inst.adj)

/-- Flat word-list encoding of a rooted tree:
`[n, s, off[0], ..., off[n], edges[0], ..., edges[2n-3]]`. -/
@[expose] def encode (inst : TreeInstance) : List ℕ :=
  [inst.n, inst.s.val] ++ inst.offsetWords ++ inst.edgeWords

theorem csrOffset_eq_sum_range {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ i ≤ n, csrOffset adj i =
      ((List.finRange n).take i).foldl (fun acc u ↦ acc + (adj u).length) 0 := by
  intro i
  induction i with
  | zero => intro _; simp [csrOffset]
  | succ k ih =>
    intro hk
    rw [csrOffset_succ adj (by omega), ih (by omega),
      List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append]
    simp

theorem edgeWords_length (inst : TreeInstance) :
    inst.edgeWords.length = csrOffset inst.adj inst.n := by
  rw [csrOffset_eq_sum_range inst.adj inst.n le_rfl]
  simp only [edgeWords, List.length_flatMap, List.length_map, List.take_of_length_le
    (by simp : (List.finRange inst.n).length ≤ inst.n)]
  have hfold : ∀ (L : List (Fin inst.n)) (acc : ℕ),
      L.foldl (fun a u ↦ a + (inst.adj u).length) acc =
        acc + (L.map fun u ↦ (inst.adj u).length).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simpa using (hfold (List.finRange inst.n) 0).symm

theorem csrOffset_total (inst : TreeInstance) :
    csrOffset inst.adj inst.n = 2 * (inst.n - 1) := by
  classical
  have haux : ∀ k (hk : k ≤ inst.n),
      csrOffset inst.adj k =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.n ↦ u.val < k), (inst.adj u).length := by
    intro k
    induction k with
    | zero => intro _; simp [csrOffset]
    | succ m ih =>
      intro hm
      rw [csrOffset_succ inst.adj (by omega), ih (by omega)]
      let u₀ : Fin inst.n := ⟨m, by omega⟩
      have hnot : u₀ ∉ Finset.univ.filter (fun u : Fin inst.n ↦ u.val < m) := by
        simp [u₀]
      have hins : Finset.univ.filter (fun u : Fin inst.n ↦ u.val < m + 1) =
          insert u₀ (Finset.univ.filter (fun u : Fin inst.n ↦ u.val < m)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u₀]
        constructor
        · intro h; by_cases hum : u.val = m
          · exact Or.inl (Fin.ext hum)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · dsimp only; omega
          · omega
      rw [hins, Finset.sum_insert hnot, add_comm]
  have hsum : csrOffset inst.adj inst.n = ∑ u : Fin inst.n, (inst.adj u).length := by
    simpa using haux inst.n le_rfl
  rw [hsum]
  have hdeg : ∀ u : Fin inst.n, (inst.adj u).length = inst.T.degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup (inst.adj_nodup u), ← inst.T.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [List.mem_toFinset, mem_neighborFinset, inst.adj_spec]
  simp_rw [hdeg]
  have hhand : ∑ u : Fin inst.n, inst.T.degree u = 2 * inst.T.edgeFinset.card :=
    inst.T.sum_degrees_eq_twice_card_edges
  have hcard : inst.T.edgeFinset.card + 1 = inst.n := by
    have h1 := inst.hT.card_edgeFinset
    have h2 : Fintype.card (Fin inst.n) = inst.n := Fintype.card_fin inst.n
    omega
  have := inst.hn
  omega

theorem encode_length (inst : TreeInstance) :
    inst.encode.length = 3 + 3 * inst.n - 2 := by
  have htot := inst.csrOffset_total
  have hedge := inst.edgeWords_length
  have hn := inst.hn
  simp only [encode, offsetWords, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

theorem offsetWords_length (inst : TreeInstance) : inst.offsetWords.length = inst.n + 1 := by
  simp [offsetWords]

theorem mem_encode_le (inst : TreeInstance) {x : ℕ} (hx : x ∈ inst.encode) :
    x ≤ 2 * inst.n := by
  have htot := inst.csrOffset_total
  have hn := inst.hn
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl) | hoff) | hedge
  · omega
  · have := inst.s.isLt; omega
  · simp only [offsetWords, List.mem_map, List.mem_range] at hoff
    obtain ⟨k, hk, rfl⟩ := hoff
    have hle := csrOffset_mono inst.adj (show k ≤ inst.n by omega)
    omega
  · simp only [edgeWords, List.mem_flatMap, List.mem_map] at hedge
    obtain ⟨_, _, v, _, rfl⟩ := hedge
    have := v.isLt; omega

theorem encode_getElem_zero (inst : TreeInstance) :
    inst.encode[0]'(by rw [inst.encode_length]; have := inst.hn; omega) = inst.n := by
  simp [encode]

theorem encode_getElem_one (inst : TreeInstance) :
    inst.encode[1]'(by rw [inst.encode_length]; have := inst.hn; omega) = inst.s.val := by
  simp [encode]

theorem encode_getElem_offset (inst : TreeInstance) {i : ℕ} (hi : i ≤ inst.n) :
    inst.encode[2 + i]'(by rw [inst.encode_length]; have := inst.hn; omega) =
      csrOffset inst.adj i := by
  have hlen_off := inst.offsetWords_length
  simp only [encode]
  rw [List.getElem_append_left (by simp [hlen_off]; omega),
    List.getElem_append_right (by simp)]
  simp [offsetWords]

theorem edgeWords_getElem (inst : TreeInstance) (u : Fin inst.n) (j : ℕ)
    (hj : j < (inst.adj u).length) :
    ∃ hidx : csrOffset inst.adj u.val + j < inst.edgeWords.length,
      inst.edgeWords[csrOffset inst.adj u.val + j]'hidx = ((inst.adj u)[j]'hj).val := by
  have hlen := inst.edgeWords_length
  have hmono : csrOffset inst.adj (u.val + 1) ≤ csrOffset inst.adj inst.n :=
    csrOffset_mono inst.adj (by omega)
  rw [csrOffset_succ inst.adj u.isLt] at hmono
  simp only [Fin.eta] at hmono
  have hidx : csrOffset inst.adj u.val + j < inst.edgeWords.length := by omega
  refine ⟨hidx, ?_⟩
  have hsplit : List.finRange inst.n =
      (List.finRange inst.n).take u.val ++ u :: (List.finRange inst.n).drop (u.val + 1) := by
    have h1 := (List.take_append_drop u.val (List.finRange inst.n)).symm
    have hdrop : (List.finRange inst.n).drop u.val =
        u :: (List.finRange inst.n).drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact u.isLt)]
      simp
    rw [← hdrop]
    exact h1
  have hpref_len :
      (((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val).length =
        csrOffset inst.adj u.val := by
    rw [csrOffset_eq_sum_range inst.adj u.val (Nat.le_of_lt u.isLt)]
    simp only [List.length_flatMap, List.length_map]
    have hfold : ∀ (L : List (Fin inst.n)) (acc : ℕ),
        L.foldl (fun a v ↦ a + (inst.adj v).length) acc =
          acc + (L.map fun v ↦ (inst.adj v).length).sum := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    simpa using (hfold ((List.finRange inst.n).take u.val) 0).symm
  have hflat : inst.edgeWords =
      (((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val) ++
      ((inst.adj u).map Fin.val ++
        (((List.finRange inst.n).drop (u.val + 1)).flatMap fun v ↦
          (inst.adj v).map Fin.val)) := by
    unfold edgeWords
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.flatMap_cons]
  have hget : inst.edgeWords[csrOffset inst.adj u.val + j]'hidx =
      ((inst.adj u).map Fin.val)[j]'(by simpa using hj) := by
    have hidx' : csrOffset inst.adj u.val + j <
        ((((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val) ++
        ((inst.adj u).map Fin.val ++
          (((List.finRange inst.n).drop (u.val + 1)).flatMap fun v ↦
            (inst.adj v).map Fin.val))).length := hflat ▸ hidx
    have heq : inst.edgeWords[csrOffset inst.adj u.val + j]'hidx =
        ((((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val) ++
        ((inst.adj u).map Fin.val ++
          (((List.finRange inst.n).drop (u.val + 1)).flatMap fun v ↦
            (inst.adj v).map Fin.val)))[csrOffset inst.adj u.val + j]'hidx' := by
      congr 1
    rw [heq, List.getElem_append_right (by omega)]
    simp only [hpref_len, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simpa using hj)]
  simpa using hget

theorem encode_getElem_edge (inst : TreeInstance) (u : Fin inst.n) (j : ℕ)
    (hj : j < (inst.adj u).length) :
    ∃ hidx : inst.n + 3 + (csrOffset inst.adj u.val + j) < inst.encode.length,
      inst.encode[inst.n + 3 + (csrOffset inst.adj u.val + j)]'hidx = ((inst.adj u)[j]'hj).val := by
  obtain ⟨he, hget⟩ := inst.edgeWords_getElem u j hj
  have hlen_off := inst.offsetWords_length
  have hidx : inst.n + 3 + (csrOffset inst.adj u.val + j) < inst.encode.length := by
    rw [encode, List.length_append, List.length_append, List.length_cons, List.length_cons,
      List.length_nil, hlen_off]; omega
  refine ⟨hidx, ?_⟩
  simp only [encode]
  rw [List.getElem_append_right (by simp [hlen_off])]
  have hsub : inst.n + 3 + (csrOffset inst.adj u.val + j) -
      ([inst.n, inst.s.val] ++ inst.offsetWords).length = csrOffset inst.adj u.val + j := by
    simp [hlen_off]
  simpa only [hsub] using hget

/-! ### Ordered Children and Canonical DFS Euler Tour -/

/-- Ordered list of children of `u` in CSR adjacency order. -/
noncomputable def children (inst : TreeInstance) (u : Fin inst.n) : List (Fin inst.n) := by
  classical
  exact (inst.adj u).filter (fun w ↦ decide (w ≠ inst.hT.treeParent inst.s u))

theorem children_nodup (inst : TreeInstance) (u : Fin inst.n) : (inst.children u).Nodup := by
  classical
  exact (inst.adj_nodup u).filter _

theorem mem_children_iff (inst : TreeInstance) {u c : Fin inst.n} :
    c ∈ inst.children u ↔ inst.hT.IsChild inst.s u c := by
  classical
  simp only [children, List.mem_filter, inst.adj_spec, decide_eq_true_eq]
  constructor
  · rintro ⟨hadj, hne⟩
    rcases inst.hT.adj_iff_isChild_or_isChild (o := inst.s) |>.mp hadj with h | h
    · exact h
    · exfalso
      exact hne (inst.hT.isAncestor_treeParent_of_isChild h).symm
  · intro h
    refine ⟨h.adj, ?_⟩
    intro heq
    by_cases hus : u = inst.s
    · subst hus
      rw [inst.hT.treeParent_root] at heq
      exact h.ne_root heq
    · have hp := inst.hT.isChild_treeParent hus
      rw [← heq] at hp
      exact h.ne (inst.hT.isAncestor_antisymm h.isAncestor hp.isAncestor)

theorem vertexLength_lt_n (inst : TreeInstance) (v : Fin inst.n) :
    inst.T.vertexLength inst.s v < inst.n := by
  have hcard := inst.hT.card_ancestorFinset inst.s v
  have hle : (inst.hT.ancestorFinset inst.s v).card ≤ inst.n := by
    simpa using Finset.card_le_univ (inst.hT.ancestorFinset inst.s v)
  omega

/-- Canonical DFS Euler tour of the subtree rooted at `u`: enters at `u`, recursively visits each
child `c ∈ inst.children u` returning to `u` after each child. -/
noncomputable def dfsTour (inst : TreeInstance) (u : Fin inst.n) : List (Fin inst.n) :=
  u :: (inst.children u).attach.flatMap fun (c : { x // x ∈ inst.children u }) ↦
    have hdec :
        inst.n - inst.T.vertexLength inst.s c.1 < inst.n - inst.T.vertexLength inst.s u := by
      have hc := (mem_children_iff inst).mp c.2
      have hlen := hc.vertexLength_eq
      have hlt := inst.vertexLength_lt_n c.1
      omega
    inst.dfsTour c.1 ++ [u]
termination_by inst.n - inst.T.vertexLength inst.s u

theorem dfsTour_eq (inst : TreeInstance) (u : Fin inst.n) :
    inst.dfsTour u = u :: (inst.children u).flatMap (fun c ↦ inst.dfsTour c ++ [u]) := by
  rw [dfsTour]
  congr 1
  have hattach : ∀ (L : List (Fin inst.n)) (f : Fin inst.n → List (Fin inst.n)),
      L.attach.flatMap (fun x ↦ f x.1) = L.flatMap f := by
    intro L f
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      congr 1
  exact hattach (inst.children u) (fun c ↦ inst.dfsTour c ++ [u])

theorem dfsTour_ne_nil (inst : TreeInstance) (u : Fin inst.n) : inst.dfsTour u ≠ [] := by
  rw [dfsTour_eq]; simp

theorem dfsTour_head (inst : TreeInstance) (u : Fin inst.n) :
    (inst.dfsTour u).head (inst.dfsTour_ne_nil u) = u := by
  have h := inst.dfsTour_eq u
  have h1 : (inst.dfsTour u).head? = some u := by rw [h]; rfl
  rw [List.head?_eq_some_head (inst.dfsTour_ne_nil u)] at h1
  exact Option.some.inj h1

theorem dfsTour_getLast (inst : TreeInstance) (u : Fin inst.n) :
    (inst.dfsTour u).getLast (inst.dfsTour_ne_nil u) = u := by
  have hlast? : (inst.dfsTour u).getLast? = some u := by
    rw [dfsTour_eq]
    generalize inst.children u = L
    induction L with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons, ← List.cons_append]
      by_cases hcs : (cs.flatMap fun x ↦ inst.dfsTour x ++ [u]) = []
      · rw [hcs, List.append_nil, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      · rw [List.getLast?_append_of_ne_nil _ hcs]
        rw [List.getLast?_cons, List.getLast?_eq_some_getLast hcs] at ih
        rw [List.getLast?_eq_some_getLast hcs]
        simpa using ih
  rw [List.getLast?_eq_some_getLast (inst.dfsTour_ne_nil u)] at hlast?
  exact Option.some.inj hlast?

theorem mem_dfsTour_iff (inst : TreeInstance) (u v : Fin inst.n) :
    v ∈ inst.dfsTour u ↔ inst.hT.IsAncestor inst.s u v := by
  induction hd : inst.n - inst.T.vertexLength inst.s u using Nat.strong_induction_on
      generalizing u with
  | ind d ih =>
    subst hd
    rw [dfsTour_eq, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hvc⟩)
      · exact inst.hT.isAncestor_refl inst.s v
      · have huc := inst.mem_children_iff.mp hc
        rw [List.mem_append, List.mem_singleton] at hvc
        rcases hvc with hvc | rfl
        · have hlt : inst.n - inst.T.vertexLength inst.s c <
              inst.n - inst.T.vertexLength inst.s u := by
            have := huc.vertexLength_eq; have := inst.vertexLength_lt_n c; omega
          exact inst.hT.isAncestor_trans huc.isAncestor ((ih _ hlt c rfl).mp hvc)
        · exact inst.hT.isAncestor_refl inst.s v
    · intro huv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · right
        obtain ⟨c, ⟨huc, hcv⟩, _⟩ :=
          (inst.hT.mem_sector_ne_iff_existsUnique_child (o := inst.s)).mp ⟨huv, hvu⟩
        have hlt : inst.n - inst.T.vertexLength inst.s c <
            inst.n - inst.T.vertexLength inst.s u := by
          have := huc.vertexLength_eq; have := inst.vertexLength_lt_n c; omega
        exact ⟨c, inst.mem_children_iff.mpr huc,
          List.mem_append_left _ ((ih _ hlt c rfl).mpr hcv)⟩

/-- Subtree vertex set of `u` as a `Finset`. -/
noncomputable def subtreeFinset (inst : TreeInstance) (u : Fin inst.n) : Finset (Fin inst.n) := by
  classical
  exact Finset.univ.filter fun v ↦ inst.hT.IsAncestor inst.s u v

theorem mem_subtreeFinset_iff (inst : TreeInstance) {u v : Fin inst.n} :
    v ∈ inst.subtreeFinset u ↔ inst.hT.IsAncestor inst.s u v := by
  classical
  simp [subtreeFinset]

theorem subtreeFinset_root (inst : TreeInstance) :
    inst.subtreeFinset inst.s = Finset.univ := by
  ext v; simp [mem_subtreeFinset_iff]

theorem card_subtreeFinset_pos (inst : TreeInstance) (u : Fin inst.n) :
    0 < (inst.subtreeFinset u).card :=
  Finset.card_pos.mpr ⟨u, (inst.mem_subtreeFinset_iff).mpr (inst.hT.isAncestor_refl inst.s u)⟩

theorem length_dfsTour (inst : TreeInstance) (u : Fin inst.n) :
    (inst.dfsTour u).length = 2 * (inst.subtreeFinset u).card - 1 := by
  classical
  induction hd : inst.n - inst.T.vertexLength inst.s u using Nat.strong_induction_on
      generalizing u with
  | ind d ih =>
    subst hd
    rw [dfsTour_eq, List.length_cons, List.length_flatMap]
    have hcard_eq : (inst.subtreeFinset u).card =
        1 + ((inst.children u).map fun c ↦ (inst.subtreeFinset c).card).sum := by
      have hset : inst.subtreeFinset u =
          insert u ((inst.children u).toFinset.biUnion fun c ↦ inst.subtreeFinset c) := by
        ext v
        simp only [mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
          mem_children_iff]
        constructor
        · intro huv
          by_cases hvu : v = u
          · exact Or.inl hvu
          · right
            obtain ⟨c, ⟨huc, hcv⟩, _⟩ :=
              (inst.hT.mem_sector_ne_iff_existsUnique_child (o := inst.s)).mp ⟨huv, hvu⟩
            exact ⟨c, huc, hcv⟩
        · rintro (rfl | ⟨c, huc, hcv⟩)
          · exact inst.hT.isAncestor_refl inst.s v
          · exact inst.hT.isAncestor_trans huc.isAncestor hcv
      have hu_not : u ∉ (inst.children u).toFinset.biUnion fun c ↦ inst.subtreeFinset c := by
        simp only [Finset.mem_biUnion, List.mem_toFinset, mem_children_iff, mem_subtreeFinset_iff]
        rintro ⟨c, huc, hcu⟩
        exact huc.ne (inst.hT.isAncestor_antisymm huc.isAncestor hcu)
      have hdisj : Set.PairwiseDisjoint ((inst.children u).toFinset : Set (Fin inst.n))
          (fun c ↦ inst.subtreeFinset c) := by
        intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have h1 := inst.mem_children_iff.mp (List.mem_toFinset.mp hc₁)
        have h2 := inst.mem_children_iff.mp (List.mem_toFinset.mp hc₂)
        exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne h1 h2 hne)
          (inst.mem_subtreeFinset_iff.mp hv₁) (inst.mem_subtreeFinset_iff.mp hv₂)
      rw [hset, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj,
        List.sum_toFinset _ (inst.children_nodup u)]
      omega
    have hsum_len : ((inst.children u).map fun c ↦ (inst.dfsTour c ++ [u]).length).sum =
        2 * ((inst.children u).map fun c ↦ (inst.subtreeFinset c).card).sum := by
      have haux : ∀ L : List (Fin inst.n), (∀ c ∈ L, c ∈ inst.children u) →
          (L.map fun c ↦ (inst.dfsTour c ++ [u]).length).sum =
            2 * (L.map fun c ↦ (inst.subtreeFinset c).card).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons c cs ihL =>
          intro hL
          have hc := hL c (by simp)
          have huc := inst.mem_children_iff.mp hc
          have hlt : inst.n - inst.T.vertexLength inst.s c <
              inst.n - inst.T.vertexLength inst.s u := by
            have := huc.vertexLength_eq; have := inst.vertexLength_lt_n c; omega
          have hlen_c := ih _ hlt c rfl
          have hpos_c := inst.card_subtreeFinset_pos c
          have hcs := ihL fun x hx ↦ hL x (by simp [hx])
          simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
          simp only [List.length_append, List.length_singleton] at hcs
          rw [hlen_c, hcs]
          omega
      exact haux (inst.children u) fun _ h ↦ h
    have hpos_u := inst.card_subtreeFinset_pos u
    rw [hsum_len, hcard_eq]
    omega

theorem length_dfsTour_root (inst : TreeInstance) :
    (inst.dfsTour inst.s).length = 2 * inst.n - 1 := by
  rw [inst.length_dfsTour inst.s, inst.subtreeFinset_root, Finset.card_univ, Fintype.card_fin]

/-- Every consecutive pair of vertices in `inst.dfsTour u` is an edge of `inst.T`. -/
theorem dfsTour_adj (inst : TreeInstance) (u : Fin inst.n) :
    ∀ (k : ℕ) (hk : k + 1 < (inst.dfsTour u).length),
      inst.T.Adj ((inst.dfsTour u)[k]'(by omega)) ((inst.dfsTour u)[k + 1]'hk) := by
  induction hd : inst.n - inst.T.vertexLength inst.s u using Nat.strong_induction_on
      generalizing u with
  | ind d ih =>
    subst hd
    suffices haux : ∀ (L : List (Fin inst.n)), (∀ c ∈ L, c ∈ inst.children u) →
        ∀ (k : ℕ) (hk : k + 1 < (u :: L.flatMap (fun c ↦ inst.dfsTour c ++ [u])).length),
          inst.T.Adj ((u :: L.flatMap (fun c ↦ inst.dfsTour c ++ [u]))[k]'(by omega))
            ((u :: L.flatMap (fun c ↦ inst.dfsTour c ++ [u]))[k + 1]'hk) by
      intro k hk
      have heq := inst.dfsTour_eq u
      have hk' :
          k + 1 < (u :: (inst.children u).flatMap (fun c ↦ inst.dfsTour c ++ [u])).length :=
        heq ▸ hk
      have h := haux (inst.children u) (fun _ h ↦ h) k hk'
      simpa only [← heq] using h
    intro L
    induction L with
    | nil => intro _ k hk; simp at hk
    | cons c cs ihL =>
      intro hL k hk
      have hc := hL c (by simp)
      have huc := inst.mem_children_iff.mp hc
      have hlt : inst.n - inst.T.vertexLength inst.s c <
          inst.n - inst.T.vertexLength inst.s u := by
        have := huc.vertexLength_eq; have := inst.vertexLength_lt_n c; omega
      have hih_c := ih _ hlt c rfl
      have hrest := ihL (fun x hx ↦ hL x (by simp [hx]))
      set tourC := inst.dfsTour c
      set tail := cs.flatMap (fun x ↦ inst.dfsTour x ++ [u])
      have htour_pos : 0 < tourC.length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil c)
      have hlist : (u :: (c :: cs).flatMap (fun x ↦ inst.dfsTour x ++ [u])) =
          (u :: tourC) ++ (u :: tail) := by
        simp [tourC, tail, List.flatMap_cons, List.append_assoc]
      have hk' : k + 1 < ((u :: tourC) ++ (u :: tail)).length := hlist ▸ hk
      suffices inst.T.Adj (((u :: tourC) ++ (u :: tail))[k]'(by omega))
          (((u :: tourC) ++ (u :: tail))[k + 1]'hk') by
        simpa only [← hlist] using this
      by_cases h0 : k = 0
      · subst h0
        simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.getElem_append_left htour_pos]
        have hhead : tourC[0]'htour_pos = c := by
          simpa [List.head_eq_getElem_zero] using inst.dfsTour_head c
        rw [hhead]
        exact huc.adj
      · by_cases h1 : k < tourC.length
        · have hk1 : k + 1 < (u :: tourC).length := by simp; omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk1]
          cases k with
          | zero => exact (h0 rfl).elim
          | succ m =>
            simp only [List.getElem_cons_succ]
            exact hih_c m (by omega)
        · by_cases h2 : k = tourC.length
          · subst h2
            rw [List.getElem_append_left (by simp),
              List.getElem_append_right (by simp)]
            simp only [List.length_cons, Nat.sub_self, List.getElem_cons_zero]
            have hlast_eq : (u :: tourC)[tourC.length]'(by simp) =
                tourC[tourC.length - 1]'(by omega) := by
              match htl : inst.dfsTour c with
              | [] => exact (inst.dfsTour_ne_nil c htl).elim
              | x :: xs => simp [tourC, htl]
            rw [hlast_eq]
            have hlast : tourC[tourC.length - 1]'(by omega) = c := by
              simpa [List.getLast_eq_getElem] using inst.dfsTour_getLast c
            rw [hlast]
            exact huc.adj.symm
          · have hge : (u :: tourC).length ≤ k := by simp; omega
            rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            have hidx : k + 1 - (u :: tourC).length = (k - (u :: tourC).length) + 1 := by omega
            simp only [hidx]
            exact hrest (k - (u :: tourC).length) (by
              dsimp only [tail] at hk' ⊢
              simp only [List.length_append, List.length_cons] at hk' ⊢
              omega)

/-- Every vertex `v` appears in `inst.dfsTour u` (when `IsAncestor u v`) as a single contiguous
occurrence of `inst.dfsTour v`, and nowhere outside that interval. -/
theorem dfsTour_contiguous_slice (inst : TreeInstance) (u v : Fin inst.n)
    (huv : inst.hT.IsAncestor inst.s u v) :
    ∃ (p q : List (Fin inst.n)),
      inst.dfsTour u = p ++ inst.dfsTour v ++ q ∧
      (∀ x ∈ p, ¬ inst.hT.IsAncestor inst.s v x) ∧
      (∀ x ∈ q, ¬ inst.hT.IsAncestor inst.s v x) := by
  induction hd : inst.n - inst.T.vertexLength inst.s u using Nat.strong_induction_on
      generalizing u with
  | ind d ih =>
    subst hd
    by_cases hvu : v = u
    · subst hvu
      exact ⟨[], [], by simp, by simp, by simp⟩
    · obtain ⟨c, ⟨huc, hcv⟩, _⟩ :=
        (inst.hT.mem_sector_ne_iff_existsUnique_child (o := inst.s)).mp ⟨huv, hvu⟩
      have hlt : inst.n - inst.T.vertexLength inst.s c <
          inst.n - inst.T.vertexLength inst.s u := by
        have := huc.vertexLength_eq; have := inst.vertexLength_lt_n c; omega
      obtain ⟨pc, qc, htourC, hpc, hqc⟩ := ih _ hlt c hcv rfl
      have hc_mem : c ∈ inst.children u := inst.mem_children_iff.mpr huc
      obtain ⟨L₁, L₂, hLsplit⟩ := List.append_of_mem hc_mem
      have hnodup := inst.children_nodup u
      rw [hLsplit] at hnodup
      have hc_not_L1 : c ∉ L₁ := by
        intro hc1
        have := (List.nodup_append.mp hnodup).2.2 c hc1 c (by simp)
        exact this rfl
      have hc_not_L2 : c ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
      have hnot_u : ¬ inst.hT.IsAncestor inst.s v u := fun h ↦
        hvu (inst.hT.isAncestor_antisymm h huv)
      have hnot_other : ∀ c' ∈ inst.children u, c' ≠ c →
          ∀ x ∈ inst.dfsTour c' ++ [u], ¬ inst.hT.IsAncestor inst.s v x := by
        intro c' hc' hne x hx hvx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hc'x := (inst.mem_dfsTour_iff c' x).mp hx
          have hcx := inst.hT.isAncestor_trans hcv hvx
          exact Set.disjoint_left.mp
            (inst.hT.disjoint_sector_of_isChild_ne (inst.mem_children_iff.mp hc') huc hne)
            hc'x hcx
        · exact hnot_u hvx
      refine ⟨u :: L₁.flatMap (fun c' ↦ inst.dfsTour c' ++ [u]) ++ pc,
        qc ++ [u] ++ L₂.flatMap (fun c' ↦ inst.dfsTour c' ++ [u]), ?_, ?_, ?_⟩
      · rw [inst.dfsTour_eq u, hLsplit, List.flatMap_append, List.flatMap_cons, htourC]
        simp [List.append_assoc]
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hnot_u
          · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx
            have hc'_mem : c' ∈ inst.children u := by rw [hLsplit]; simp [hc']
            have hc'_ne : c' ≠ c := fun h ↦ hc_not_L1 (h ▸ hc')
            exact hnot_other c' hc'_mem hc'_ne x hx'
        · exact hpc x hx
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hqc x hx
          · exact hnot_u
        · obtain ⟨c', hc', hx'⟩ := List.mem_flatMap.mp hx
          have hc'_mem : c' ∈ inst.children u := by rw [hLsplit]; simp [hc']
          have hc'_ne : c' ≠ c := fun h ↦ hc_not_L2 (h ▸ hc')
          exact hnot_other c' hc'_mem hc'_ne x hx'

/-- Length of the root Euler tour `E = 2 * n - 1`. -/
@[expose] def eulerLen (inst : TreeInstance) : ℕ := 2 * inst.n - 1

theorem eulerLen_eq (inst : TreeInstance) : inst.eulerLen = 2 * inst.n - 1 := rfl

theorem eulerLen_pos (inst : TreeInstance) : 0 < inst.eulerLen := by
  have := inst.hn; unfold eulerLen; omega

/-- Indexed root Euler tour `euler : Fin (2 * n - 1) → Fin n`. -/
noncomputable def euler (inst : TreeInstance) (k : Fin inst.eulerLen) : Fin inst.n :=
  (inst.dfsTour inst.s)[k.val]'(by rw [inst.length_dfsTour_root]; exact k.isLt)

/-- Depth along the Euler tour: `edepth k = vertexLength s (euler k)`. -/
noncomputable def edepth (inst : TreeInstance) (k : Fin inst.eulerLen) : ℕ :=
  inst.T.vertexLength inst.s (inst.euler k)

theorem euler_adj (inst : TreeInstance) (k : ℕ) (hk : k + 1 < inst.eulerLen) :
    inst.T.Adj (inst.euler ⟨k, by omega⟩) (inst.euler ⟨k + 1, hk⟩) :=
  inst.dfsTour_adj inst.s k (by rw [inst.length_dfsTour_root]; exact hk)

/-- The Euler-tour depth array satisfies the `±1` adjacent-difference property. -/
theorem edepth_pm1 (inst : TreeInstance) (k : ℕ) (hk : k + 1 < inst.eulerLen) :
    inst.edepth ⟨k + 1, hk⟩ = inst.edepth ⟨k, by omega⟩ + 1 ∨
    inst.edepth ⟨k, by omega⟩ = inst.edepth ⟨k + 1, hk⟩ + 1 := by
  have hadj := inst.euler_adj k hk
  rcases inst.hT.adj_iff_isChild_or_isChild (o := inst.s) |>.mp hadj with h | h
  · exact Or.inl h.vertexLength_eq
  · exact Or.inr h.vertexLength_eq

/-- First occurrence index of vertex `v` in `inst.dfsTour inst.s`. -/
noncomputable def firstIdx (inst : TreeInstance) (v : Fin inst.n) : ℕ := by
  classical
  exact (inst.dfsTour inst.s).idxOf v

/-- Last occurrence index of vertex `v` in `inst.dfsTour inst.s`. -/
noncomputable def lastIdx (inst : TreeInstance) (v : Fin inst.n) : ℕ :=
  inst.firstIdx v + (inst.dfsTour v).length - 1

theorem dfsTour_root_slice_eq (inst : TreeInstance) (v : Fin inst.n) :
    ∃ (p q : List (Fin inst.n)),
      inst.dfsTour inst.s = p ++ inst.dfsTour v ++ q ∧
      p.length = inst.firstIdx v ∧
      p.length + (inst.dfsTour v).length - 1 = inst.lastIdx v ∧
      (∀ x ∈ p, ¬ inst.hT.IsAncestor inst.s v x) ∧
      (∀ x ∈ q, ¬ inst.hT.IsAncestor inst.s v x) := by
  classical
  obtain ⟨p, q, heq, hp, hq⟩ := inst.dfsTour_contiguous_slice inst.s v
    (inst.hT.isAncestor_root inst.s v)
  have hv_not_p : v ∉ p := fun h ↦ hp v h (inst.hT.isAncestor_refl inst.s v)
  have hfirst : inst.firstIdx v = p.length := by
    unfold firstIdx
    rw [heq, List.append_assoc, List.idxOf_append_of_notMem hv_not_p]
    rw [inst.dfsTour_eq v, List.cons_append, List.idxOf_cons_self]
    omega
  exact ⟨p, q, heq, hfirst.symm, by unfold lastIdx; rw [hfirst], hp, hq⟩

theorem firstIdx_le_lastIdx (inst : TreeInstance) (v : Fin inst.n) :
    inst.firstIdx v ≤ inst.lastIdx v := by
  have hpos : 0 < (inst.dfsTour v).length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil v)
  unfold lastIdx; omega

theorem lastIdx_lt (inst : TreeInstance) (v : Fin inst.n) :
    inst.lastIdx v < inst.eulerLen := by
  obtain ⟨p, q, heq, hplen, hlast, -, -⟩ := inst.dfsTour_root_slice_eq v
  have hlen := congrArg List.length heq
  rw [inst.length_dfsTour_root] at hlen
  have hpos : 0 < (inst.dfsTour v).length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil v)
  simp only [List.length_append] at hlen
  unfold eulerLen; omega

theorem firstIdx_lt (inst : TreeInstance) (v : Fin inst.n) :
    inst.firstIdx v < inst.eulerLen :=
  Nat.lt_of_le_of_lt (inst.firstIdx_le_lastIdx v) (inst.lastIdx_lt v)

theorem euler_firstIdx (inst : TreeInstance) (v : Fin inst.n) :
    inst.euler ⟨inst.firstIdx v, inst.firstIdx_lt v⟩ = v := by
  obtain ⟨p, q, heq, hplen, -, -, -⟩ := inst.dfsTour_root_slice_eq v
  unfold euler
  have htour_pos : 0 < (inst.dfsTour v).length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil v)
  have hget : (inst.dfsTour inst.s)[inst.firstIdx v]'(by
      rw [inst.length_dfsTour_root]; exact inst.firstIdx_lt v) =
      (inst.dfsTour v)[0]'htour_pos := by
    have hidx' : inst.firstIdx v < (p ++ (inst.dfsTour v ++ q)).length := by
      rw [← List.append_assoc, ← heq, inst.length_dfsTour_root]; exact inst.firstIdx_lt v
    have h1 : (inst.dfsTour inst.s)[inst.firstIdx v]'(by
        rw [inst.length_dfsTour_root]; exact inst.firstIdx_lt v) =
        (p ++ (inst.dfsTour v ++ q))[inst.firstIdx v]'hidx' := by
      congr 1; rw [heq, List.append_assoc]
    rw [h1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp [hplen]
  rw [hget]
  simpa [List.head_eq_getElem_zero] using inst.dfsTour_head v

theorem euler_lastIdx (inst : TreeInstance) (v : Fin inst.n) :
    inst.euler ⟨inst.lastIdx v, inst.lastIdx_lt v⟩ = v := by
  obtain ⟨p, q, heq, hplen, hlast, -, -⟩ := inst.dfsTour_root_slice_eq v
  unfold euler
  have htour_pos : 0 < (inst.dfsTour v).length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil v)
  have hidx' : inst.lastIdx v < (p ++ (inst.dfsTour v ++ q)).length := by
    rw [← List.append_assoc, ← heq, inst.length_dfsTour_root]; exact inst.lastIdx_lt v
  have h1 : (inst.dfsTour inst.s)[inst.lastIdx v]'(by
      rw [inst.length_dfsTour_root]; exact inst.lastIdx_lt v) =
      (p ++ (inst.dfsTour v ++ q))[inst.lastIdx v]'hidx' := by
    congr 1; rw [heq, List.append_assoc]
  rw [h1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  have hsub : inst.lastIdx v - p.length = (inst.dfsTour v).length - 1 := by omega
  simp only [hsub]
  simpa [List.getLast_eq_getElem] using inst.dfsTour_getLast v

/-- Parenthesis / subtree-interval theorem: position `k` in the Euler tour lies in
`[firstIdx v, lastIdx v]` if and only if `euler k` is in the subtree of `v`. -/
theorem mem_subtree_interval_iff (inst : TreeInstance) (v : Fin inst.n) (k : Fin inst.eulerLen) :
    (inst.firstIdx v ≤ k.val ∧ k.val ≤ inst.lastIdx v) ↔
      inst.hT.IsAncestor inst.s v (inst.euler k) := by
  obtain ⟨p, q, heq, hplen, hlast, hp, hq⟩ := inst.dfsTour_root_slice_eq v
  have htour_pos : 0 < (inst.dfsTour v).length := List.length_pos_of_ne_nil (inst.dfsTour_ne_nil v)
  have hidx' : k.val < (p ++ (inst.dfsTour v ++ q)).length := by
    rw [← List.append_assoc, ← heq, inst.length_dfsTour_root]; exact k.isLt
  have hget : inst.euler k = (p ++ (inst.dfsTour v ++ q))[k.val]'hidx' := by
    unfold euler; congr 1; rw [heq, List.append_assoc]
  constructor
  · rintro ⟨hk1, hk2⟩
    rw [hget, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    exact (inst.mem_dfsTour_iff v _).mp (List.getElem_mem _)
  · intro hanc
    by_contra hnot
    by_cases hlt : k.val < p.length
    · rw [hget, List.getElem_append_left hlt] at hanc
      exact hp _ (List.getElem_mem _) hanc
    · have hgt : p.length + (inst.dfsTour v).length ≤ k.val := by omega
      rw [hget, List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)] at hanc
      exact hq _ (List.getElem_mem _) hanc

theorem isAncestor_iff_firstIdx_between (inst : TreeInstance) {u v : Fin inst.n} :
    inst.hT.IsAncestor inst.s u v ↔
      inst.firstIdx u ≤ inst.firstIdx v ∧ inst.firstIdx v ≤ inst.lastIdx u := by
  have h := inst.mem_subtree_interval_iff u ⟨inst.firstIdx v, inst.firstIdx_lt v⟩
  rw [inst.euler_firstIdx v] at h
  exact h.symm

theorem firstIdx_injective (inst : TreeInstance) : Function.Injective inst.firstIdx := by
  intro u v huv
  have h1 := inst.euler_firstIdx u
  have h2 := inst.euler_firstIdx v
  have hfin : (⟨inst.firstIdx u, inst.firstIdx_lt u⟩ : Fin inst.eulerLen) =
      ⟨inst.firstIdx v, inst.firstIdx_lt v⟩ := Fin.ext huv
  rw [hfin] at h1
  exact h1.symm.trans h2

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support = x :: p.support.tail := by
  cases p <;> rfl

/-- Every walk in a tree from `u` to `v` passes through `lca₂ hT s u v`. -/
theorem lca₂_mem_walk_support {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (s u v : V) (w : T.Walk u v) :
    lca₂ hT s u v ∈ w.support := by
  classical
  set a := lca₂ hT s u v
  have hau : hT.IsAncestor s a u := lca₂_isAncestor_left hT s u v
  have hav : hT.IsAncestor s a v := lca₂_isAncestor_right hT s u v
  let p₁ : T.Walk u a := hT.uniquePath u a
  let p₂ : T.Walk a v := hT.uniquePath a v
  have hp_isPath : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 : p₁.support.Nodup := (hT.uniquePath_isPath u a).support_nodup
    have hnd2 : p₂.support.Nodup := (hT.uniquePath_isPath a v).support_nodup
    have hdisj : ∀ x ∈ p₁.support, x ∈ p₂.support.tail → False := by
      intro x hx1 hx2
      have hx2_mem : x ∈ (hT.uniquePath a v).support := List.mem_of_mem_tail hx2
      have hne_a : x ≠ a := by
        intro rfl
        have hhead : p₂.support = a :: p₂.support.tail := walk_support_eq_cons p₂
        rw [hhead] at hnd2
        exact (List.nodup_cons.mp hnd2).1 hx2
      have hpu : (hT.uniquePath s a).append (hT.uniquePath a u) = hT.uniquePath s u :=
        hT.uniquePath_append_of_mem_support hau
      have hpv : (hT.uniquePath s a).append (hT.uniquePath a v) = hT.uniquePath s v :=
        hT.uniquePath_append_of_mem_support hav
      have hxu : hT.IsAncestor s x u := by
        rw [IsTree.isAncestor_def, ← hpu, Walk.support_append, List.mem_append]
        right
        have hx_au : x ∈ (hT.uniquePath a u).support := by
          rw [← hT.uniquePath_reverse u a, Walk.support_reverse, List.mem_reverse]
          exact hx1
        have hhead : (hT.uniquePath a u).support = a :: (hT.uniquePath a u).support.tail :=
          walk_support_eq_cons _
        rw [hhead, List.mem_cons] at hx_au
        exact hx_au.resolve_left hne_a
      have hxv : hT.IsAncestor s x v := by
        rw [IsTree.isAncestor_def, ← hpv, Walk.support_append, List.mem_append]
        exact Or.inr hx2
      have hxa : hT.IsAncestor s x a := (isAncestor_lca₂_iff hT s x u v).mpr ⟨hxu, hxv⟩
      have hax : hT.IsAncestor s a x := by
        have hpx : (hT.uniquePath s a).append (hT.uniquePath a x) = hT.uniquePath s x := by
          refine hT.uniquePath_eq_of_isPath ?_
          have hsub_walk :
              ((hT.uniquePath s a).append (hT.uniquePath a x)).append (hT.uniquePath x v) =
                hT.uniquePath s v := by
            rw [← Walk.append_assoc, hT.uniquePath_append_of_mem_support hx2_mem, hpv]
          have hpath_sv := hT.uniquePath_isPath s v
          rw [← hsub_walk] at hpath_sv
          exact hpath_sv.of_append_left
        rw [IsTree.isAncestor_def, ← hpx, Walk.support_append, List.mem_append]
        exact Or.inl (Walk.end_mem_support _)
      exact hne_a (hT.isAncestor_antisymm hxa hax)
    exact List.nodup_append.mpr
      ⟨hnd1, hnd2.tail, fun x hx1 y hy2 heq ↦ hdisj x hx1 (heq ▸ hy2)⟩
  have huniq : hT.uniquePath u v = p₁.append p₂ := (hT.uniquePath_eq_of_isPath hp_isPath).symm
  have ha_mem : a ∈ (hT.uniquePath u v).support := by
    rw [huniq, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support p₁)
  have hpath : w.toPath.1 = hT.uniquePath u v := hT.uniquePath_eq_of_isPath w.toPath.2
  exact Walk.support_toPath_subset_support w (hpath ▸ ha_mem)

/-- Build a walk in `inst.T` along any contiguous Euler-tour slice `[l, l + d]`. -/
private noncomputable def eulerWalk (inst : TreeInstance) :
    ∀ (d l : ℕ) (h : l + d < inst.eulerLen),
      inst.T.Walk (inst.euler ⟨l, by omega⟩) (inst.euler ⟨l + d, h⟩)
  | 0, l, _ => .nil
  | d + 1, l, h =>
    (eulerWalk inst d l (by omega)).concat (inst.euler_adj (l + d) h)

private theorem mem_eulerWalk_support (inst : TreeInstance) :
    ∀ (d l : ℕ) (h : l + d < inst.eulerLen) {x : Fin inst.n},
      x ∈ (eulerWalk inst d l h).support →
      ∃ k : Fin inst.eulerLen, l ≤ k.val ∧ k.val ≤ l + d ∧ inst.euler k = x := by
  intro d
  induction d with
  | zero =>
    intro l h x hx
    simp only [eulerWalk, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨l, h⟩, le_rfl, by dsimp only; omega, hx.symm⟩
  | succ d ih =>
    intro l h x hx
    simp only [eulerWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨k, hk1, hk2, hkeq⟩ := ih l (by omega) hx
      exact ⟨k, hk1, by omega, hkeq⟩
    · exact ⟨⟨l + d + 1, h⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩

/-- **Euler-Tour LCA = RMQ Theorem**: for any `u, v : Fin inst.n`, let
`L = min (firstIdx u) (firstIdx v)` and `R = max (firstIdx u) (firstIdx v)`.
Any index `k ∈ [L, R]` minimizing `inst.edepth` satisfies `inst.euler k = lca₂ inst.hT inst.s u v`.
-/
theorem euler_eq_lca₂_of_isMinDepth (inst : TreeInstance) (u v : Fin inst.n)
    (k : Fin inst.eulerLen)
    (hkL : min (inst.firstIdx u) (inst.firstIdx v) ≤ k.val)
    (hkR : k.val ≤ max (inst.firstIdx u) (inst.firstIdx v))
    (hmin : ∀ j : Fin inst.eulerLen,
      min (inst.firstIdx u) (inst.firstIdx v) ≤ j.val →
      j.val ≤ max (inst.firstIdx u) (inst.firstIdx v) →
      inst.edepth k ≤ inst.edepth j) :
    inst.euler k = lca₂ inst.hT inst.s u v := by
  set a := lca₂ inst.hT inst.s u v
  set L := min (inst.firstIdx u) (inst.firstIdx v)
  set R := max (inst.firstIdx u) (inst.firstIdx v)
  have hR_lt : R < inst.eulerLen := max_lt (inst.firstIdx_lt u) (inst.firstIdx_lt v)
  have hu_int : inst.firstIdx a ≤ inst.firstIdx u ∧ inst.firstIdx u ≤ inst.lastIdx a :=
    (inst.isAncestor_iff_firstIdx_between).mp (lca₂_isAncestor_left inst.hT inst.s u v)
  have hv_int : inst.firstIdx a ≤ inst.firstIdx v ∧ inst.firstIdx v ≤ inst.lastIdx a :=
    (inst.isAncestor_iff_firstIdx_between).mp (lca₂_isAncestor_right inst.hT inst.s u v)
  have ha_anc_k : inst.hT.IsAncestor inst.s a (inst.euler k) :=
    (inst.mem_subtree_interval_iff a k).mp ⟨by omega, by omega⟩
  have hLR : L ≤ R := min_le_max
  let w0 := eulerWalk inst (R - L) L (by omega)
  have ha_mem : ∃ j : Fin inst.eulerLen, L ≤ j.val ∧ j.val ≤ R ∧ inst.euler j = a := by
    by_cases huv : inst.firstIdx u ≤ inst.firstIdx v
    · have hL_eq : L = inst.firstIdx u := min_eq_left huv
      have hR_eq : R = inst.firstIdx v := max_eq_right huv
      have hstart : inst.euler ⟨L, by omega⟩ = u := by
        have : (⟨L, by omega⟩ : Fin inst.eulerLen) = ⟨inst.firstIdx u, inst.firstIdx_lt u⟩ :=
          Fin.ext hL_eq
        rw [this]; exact inst.euler_firstIdx u
      have hend : inst.euler ⟨L + (R - L), by omega⟩ = v := by
        have : (⟨L + (R - L), by omega⟩ : Fin inst.eulerLen) =
            ⟨inst.firstIdx v, inst.firstIdx_lt v⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact inst.euler_firstIdx v
      let w : inst.T.Walk u v := w0.copy hstart hend
      have ha_supp : a ∈ w0.support := by
        have h := lca₂_mem_walk_support inst.hT inst.s u v w
        simpa [w] using h
      obtain ⟨j, hj1, hj2, hjeq⟩ := mem_eulerWalk_support inst (R - L) L (by omega) ha_supp
      exact ⟨j, hj1, by omega, hjeq⟩
    · have hvu : inst.firstIdx v ≤ inst.firstIdx u := by omega
      have hL_eq : L = inst.firstIdx v := min_eq_right hvu
      have hR_eq : R = inst.firstIdx u := max_eq_left hvu
      have hstart : inst.euler ⟨L, by omega⟩ = v := by
        have : (⟨L, by omega⟩ : Fin inst.eulerLen) = ⟨inst.firstIdx v, inst.firstIdx_lt v⟩ :=
          Fin.ext hL_eq
        rw [this]; exact inst.euler_firstIdx v
      have hend : inst.euler ⟨L + (R - L), by omega⟩ = u := by
        have : (⟨L + (R - L), by omega⟩ : Fin inst.eulerLen) =
            ⟨inst.firstIdx u, inst.firstIdx_lt u⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact inst.euler_firstIdx u
      let w : inst.T.Walk v u := w0.copy hstart hend
      have ha_eq : lca₂ inst.hT inst.s v u = a := lca₂_comm inst.hT inst.s v u
      have ha_supp : a ∈ w0.support := by
        have h := lca₂_mem_walk_support inst.hT inst.s v u w
        rw [ha_eq] at h
        simpa [w] using h
      obtain ⟨j, hj1, hj2, hjeq⟩ := mem_eulerWalk_support inst (R - L) L (by omega) ha_supp
      exact ⟨j, hj1, by omega, hjeq⟩
  obtain ⟨j, hjL, hjR, hjeq⟩ := ha_mem
  have hle : inst.edepth k ≤ inst.T.vertexLength inst.s a := by
    have h1 := hmin j hjL hjR
    unfold edepth at h1 ⊢
    rw [hjeq] at h1
    exact h1
  by_contra hne
  have hlt := inst.hT.vertexLength_lt_of_isAncestor_ne ha_anc_k (Ne.symm hne)
  unfold edepth at hle
  omega

theorem children_eq_filter (inst : TreeInstance) (u : Fin inst.n) :
    inst.children u = (inst.adj u).filter (fun w ↦ decide (w ≠ inst.hT.treeParent inst.s u)) := by
  unfold children
  congr 1

theorem euler_eq_getElem (inst : TreeInstance) (k : Fin inst.eulerLen) :
    inst.euler k =
      (inst.dfsTour inst.s)[k.val]'(by rw [inst.length_dfsTour_root]; exact k.isLt) := by
  rfl

theorem edepth_eq (inst : TreeInstance) (k : Fin inst.eulerLen) :
    inst.edepth k = inst.T.vertexLength inst.s (inst.euler k) := by
  rfl

theorem firstIdx_eq_of_euler (inst : TreeInstance) (v : Fin inst.n) (k : Fin inst.eulerLen)
    (hk : inst.euler k = v) (hmin : ∀ j : Fin inst.eulerLen, j.val < k.val → inst.euler j ≠ v) :
    inst.firstIdx v = k.val := by
  have hle : inst.firstIdx v ≤ k.val :=
    ((inst.mem_subtree_interval_iff v k).mpr (hk ▸ inst.hT.isAncestor_refl inst.s v)).1
  by_contra hne
  exact hmin ⟨inst.firstIdx v, inst.firstIdx_lt v⟩ (by dsimp only; omega) (inst.euler_firstIdx v)

end TreeInstance

end Papers.arxiv_2411_11049
