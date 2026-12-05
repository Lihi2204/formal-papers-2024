module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04572.WeightedDigraphs

/-!
# Subdivision Path Correspondence, Triangle-Collapsing Maps, and Homotopy Claims

This module formalizes the combinatorial path-length analysis, shortest-path digraph morphisms,
and intermediate homotopy claims for edge subdivisions of weighted digraphs in Section 6.2 of
Chaplin, Harrington, and Tillmann (`arXiv:2411.04572v1`, `ms.tex` lines 2591–2706) under standard
Lean axioms:
1. **Exact walk correspondence in `G.subdivide S`**: barycentric prefix/suffix bounds, canonical
   segment walks (`segmentSubdivWalk`, `fullSubdivWalk`, `interiorPrefixWalk`,
   `interiorSuffixWalk`), walk lifting (`liftWalk`), and classification of walks from/to
   subdivided interior vertices (`walk_from_inr_decomp`, `walk_from_inl_inl`, `walk_from_inl_inr`,
   `walk_to_inr_decomp`).
2. **Shortest-path digraph maps (`ms.tex` lines 2608–2652)**: strong and triangle-collapsing
   properties of `subdivIncl`, and path pushforwards, weak, and DAG triangle-collapsing properties
   of `subdivRound` (`≤ p.length + δ`) and `subdivHalf` (`≤ p.length + δ / 2`).
3. **One-step homotopy conditions (`ms.tex` lines 2654–2705)**: Claims 1–4 of Proposition 6.10
   (`subdivHalf_adjOrEq_id`, `subdivHalf_ne_of_adj`, `subdivHalf_adjOrEq_comp`,
   `subdivHalf_collapse_of_adj`) for upper bounds `0 ≤ δ` and thresholds `-3 * δ / 2 ≤ t`.

## Formalization Notes
- Section 6.2, proof of Proposition 6.10, Claims 1 & 3 (`arXiv:2411.04572v1`, `ms.tex` lines 2659 &
  2681): when `x = y` lies in the first half of a subdivided edge (`S.prefixBarySum e i < 1 / 2`),
  `subdivHalf G S x = .inl e.1.st ≠ x`, while at thresholds `t + 2 * δ ≤ 0` we have
  `(G.subdivide S).shortestPathDigraph (t + 2 * δ) = ⊥` (`not_subdivHalf_adjOrEq_id_of_nonpos`).
  Requiring `-3 * δ / 2 ≤ t` (in particular `0 ≤ t`) ensures both Claims 1 and 3 hold universally.
-/

@[expose] public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Relation

universe u

namespace WeightedWalk
variable {V : Type u} {G : WeightedDigraph V}
/-- Transport a `WeightedWalk` along endpoint equalities without altering its weighted length. -/
def cast {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : WeightedWalk G u₁ v₁) :
    WeightedWalk G u₂ v₂ := hu ▸ hv ▸ p
@[simp] theorem length_cast {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : WeightedWalk G u₁ v₁) : (p.cast hu hv).length = p.length := by subst hu hv; rfl
@[simp] theorem vertices_length_cast {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : WeightedWalk G u₁ v₁) : (p.cast hu hv).vertices.length = p.vertices.length := by
  subst hu hv; rfl
theorem IsNonempty.append_left {u v w : V} {p : WeightedWalk G u v} (hp : p.IsNonempty)
    (q : WeightedWalk G v w) : (p.append q).IsNonempty := by
  cases p with | nil => exact hp.elim | cons _ _ => trivial
theorem IsNonempty.append_right {u v w : V} (p : WeightedWalk G u v) {q : WeightedWalk G v w}
    (hq : q.IsNonempty) : (p.append q).IsNonempty := by
  induction p with | nil => exact hq | cons _ _ _ => trivial
end WeightedWalk

namespace EdgeSubdivision
variable {V : Type u} {G : WeightedDigraph V} {F : Set (DirEdge G.digraph)}
  (S : EdgeSubdivision G F)
/-- Value of `prefixBarySum` at the first interior vertex `⟨0, hd⟩`. -/
theorem prefixBarySum_zero (e : F) (hd : 0 < S.dim e) :
    S.prefixBarySum e ⟨0, hd⟩ = (S.bary e).coords 0 := by
  have hset : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ 0) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero]; omega
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ 0), (S.bary e).coords j) = _
  rw [hset, Finset.sum_singleton]
/-- Strict positivity of every cumulative barycentric prefix sum `prefixBarySum e i`. -/
theorem prefixBarySum_pos (e : F) (i : Fin (S.dim e)) : 0 < S.prefixBarySum e i :=
  Finset.sum_pos (fun j _ ↦ (S.bary e).coords_pos j)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
/-- Monotonicity of `prefixBarySum e` with respect to the interior vertex index. -/
theorem prefixBarySum_mono (e : F) {i k : Fin (S.dim e)} (hik : i ≤ k) :
    S.prefixBarySum e i ≤ S.prefixBarySum e k :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hik⟩)
    fun j _ _ ↦ ((S.bary e).coords_pos j).le
/-- Difference formula `prefixBarySum e k - prefixBarySum e i` for `i ≤ k`. -/
theorem prefixBarySum_sub_eq (e : F) {i k : Fin (S.dim e)} (hik : i ≤ k) :
    S.prefixBarySum e k - S.prefixBarySum e i =
      ∑ j : Fin (S.dim e + 1) with i.1 < j.1 ∧ j.1 ≤ k.1, (S.bary e).coords j := by
  let A := Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ i.1)
  let B := Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ i.1 < j.1 ∧ j.1 ≤ k.1)
  have hunion : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ k.1) = A ∪ B := by
    ext j; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hle : i.1 ≤ k.1 := hik; omega
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
    not_lt_of_ge (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2.1
  change (∑ j ∈ Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ k.1), _) -
    (∑ j ∈ A, (S.bary e).coords j) = ∑ j ∈ B, (S.bary e).coords j
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
/-- Strict monotonicity of `prefixBarySum e` along interior vertices. -/
theorem prefixBarySum_strictMono (e : F) : StrictMono (S.prefixBarySum e) := fun _ k hik ↦
  sub_pos.mp ((S.prefixBarySum_sub_eq e hik.le).symm ▸
    Finset.sum_pos (fun j _ ↦ (S.bary e).coords_pos j)
      ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, le_rfl⟩⟩)
/-- Complementary barycentric suffix identity `1 - prefixBarySum e i`. -/
theorem one_sub_prefixBarySum_eq (e : F) (i : Fin (S.dim e)) :
    1 - S.prefixBarySum e i = ∑ j : Fin (S.dim e + 1) with i.1 < j.1, (S.bary e).coords j := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ i.1) (S.bary e).coords
  simp only [not_le, (S.bary e).sum_coords] at h
  change 1 - (∑ j ∈ Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ j.1 ≤ i.1), _) = _
  rw [← h, add_sub_cancel_left]
/-- Strict positivity of `1 - prefixBarySum e i` for every interior vertex `i`. -/
theorem one_sub_prefixBarySum_pos (e : F) (i : Fin (S.dim e)) : 0 < 1 - S.prefixBarySum e i :=
  (S.one_sub_prefixBarySum_eq e i).symm ▸ Finset.sum_pos (fun j _ ↦ (S.bary e).coords_pos j)
    ⟨.last (S.dim e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
/-- Every cumulative barycentric prefix sum at an interior vertex is strictly less than `1`. -/
theorem prefixBarySum_lt_one (e : F) (i : Fin (S.dim e)) : S.prefixBarySum e i < 1 :=
  sub_pos.mp (S.one_sub_prefixBarySum_pos e i)
end EdgeSubdivision

section CanonicalSubdivWalks
variable {V : Type u} (G : WeightedDigraph V) {F : Set (DirEdge G.digraph)}
  (S : EdgeSubdivision G F)
/-- Canonical walk in `G.subdivide S` traversing segments `a, …, b - 1` along `e ∈ F`. -/
noncomputable def segmentSubdivWalk (e : F) (a : ℕ) : (b : ℕ) → (hab : a ≤ b) →
    (hb : b ≤ S.dim e + 1) → WeightedWalk (G.subdivide S)
      (S.chainVertex e ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩)
      (S.chainVertex e ⟨b, Nat.lt_succ_of_le hb⟩)
  | 0, hab, _ => by obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact .nil
  | b + 1, hab, hb =>
    if h : a = b + 1 then by subst h; exact .nil
    else (segmentSubdivWalk e a b (Nat.le_of_lt_succ (lt_of_le_of_ne hab h))
      (Nat.le_of_succ_le hb)).append (.single (subdivide_adj_subdiv G S e ⟨b, hb⟩))
/-- Weighted length of `segmentSubdivWalk` along segments `[a, b)` of `e ∈ F`. -/
theorem length_segmentSubdivWalk (e : F) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ S.dim e + 1) :
    (segmentSubdivWalk G S e a b hab hb).length =
      (∑ j : Fin (S.dim e + 1) with a ≤ j.1 ∧ j.1 < b, (S.bary e).coords j) *
        G.weight e.1.adj := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp [segmentSubdivWalk]
  | succ b ih =>
    simp only [segmentSubdivWalk]; split_ifs with h
    · subst h
      have hemp : Finset.univ.filter
          (fun j : Fin (S.dim e + 1) ↦ b + 1 ≤ j.1 ∧ j.1 < b + 1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, zero_mul, WeightedWalk.length_nil]
    · rw [WeightedWalk.length_append, ih (Nat.le_of_lt_succ (lt_of_le_of_ne hab h))
        (Nat.le_of_succ_le hb), WeightedWalk.length_single, subdivide_weight_subdiv G S e ⟨b, hb⟩,
        ← add_mul]; congr 1
      have hins : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ a ≤ j.1 ∧ j.1 < b + 1) =
          insert (⟨b, hb⟩ : Fin (S.dim e + 1))
            (Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ a ≤ j.1 ∧ j.1 < b)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hins, Finset.sum_insert (by simp), add_comm]
/-- Full subdivided walk `.inl e.1.st ⇝ .inl e.1.fn` traversing all segments of `e ∈ F`. -/
noncomputable def fullSubdivWalk (e : F) :
    WeightedWalk (G.subdivide S) (.inl e.1.st) (.inl e.1.fn) :=
  (segmentSubdivWalk G S e 0 (S.dim e + 1) (Nat.zero_le _) le_rfl).cast
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_zero e))
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_last e))
@[simp] theorem length_fullSubdivWalk (e : F) :
    (fullSubdivWalk G S e).length = G.weight e.1.adj := by
  refine (WeightedWalk.length_cast _ _ _).trans
    ((length_segmentSubdivWalk _ _ _ _ _ _ _).trans ?_)
  have huniv : Finset.univ.filter
      (fun j : Fin (S.dim e + 1) ↦ 0 ≤ j.1 ∧ j.1 < S.dim e + 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Nat.zero_le _, j.isLt⟩
  rw [huniv, (S.bary e).sum_coords, one_mul]
/-- Canonical prefix walk `.inl e.1.st ⇝ .inr ⟨e, i⟩` along `e ∈ F`. -/
noncomputable def interiorPrefixWalk (e : F) (i : Fin (S.dim e)) :
    WeightedWalk (G.subdivide S) (.inl e.1.st) (.inr ⟨e, i⟩) :=
  (segmentSubdivWalk G S e 0 (i.1 + 1) (Nat.zero_le _)
    (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt))).cast
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_zero e))
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_interior e i))
@[simp] theorem length_interiorPrefixWalk (e : F) (i : Fin (S.dim e)) :
    (interiorPrefixWalk G S e i).length = S.prefixBarySum e i * G.weight e.1.adj := by
  refine (WeightedWalk.length_cast _ _ _).trans
    ((length_segmentSubdivWalk _ _ _ _ _ _ _).trans ?_)
  exact congrArg (· * G.weight e.1.adj) (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)
/-- Canonical suffix walk `.inr ⟨e, i⟩ ⇝ .inl e.1.fn` along `e ∈ F`. -/
noncomputable def interiorSuffixWalk (e : F) (i : Fin (S.dim e)) :
    WeightedWalk (G.subdivide S) (.inr ⟨e, i⟩) (.inl e.1.fn) :=
  (segmentSubdivWalk G S e (i.1 + 1) (S.dim e + 1)
    (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt)) le_rfl).cast
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_interior e i))
    ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_last e))
@[simp] theorem length_interiorSuffixWalk (e : F) (i : Fin (S.dim e)) :
    (interiorSuffixWalk G S e i).length = (1 - S.prefixBarySum e i) * G.weight e.1.adj := by
  refine (WeightedWalk.length_cast _ _ _).trans
    ((length_segmentSubdivWalk _ _ _ _ _ _ _).trans ?_)
  rw [S.one_sub_prefixBarySum_eq e i]; congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨And.left, fun h ↦ ⟨h, j.isLt⟩⟩
/-- Upper bound `< δ / 2` on `interiorPrefixWalk` in the first half of a subdivided edge. -/
theorem length_interiorPrefixWalk_lt_half {e : F} {i : Fin (S.dim e)}
    (hhi : S.prefixBarySum e i < 1 / 2) {δ : ℝ} (hδ : G.weight e.1.adj ≤ δ) :
    (interiorPrefixWalk G S e i).length < δ / 2 := by
  rw [length_interiorPrefixWalk]
  linarith [mul_lt_mul_of_pos_right hhi (G.weight_pos e.1.adj), hδ]
/-- Upper bound `≤ δ / 2` on `interiorSuffixWalk` in the second half of a subdivided edge. -/
theorem length_interiorSuffixWalk_le_half {e : F} {i : Fin (S.dim e)}
    (hlo : 1 / 2 ≤ S.prefixBarySum e i) {δ : ℝ} (hδ : G.weight e.1.adj ≤ δ) :
    (interiorSuffixWalk G S e i).length ≤ δ / 2 := by
  rw [length_interiorSuffixWalk]
  linarith [mul_le_mul_of_nonneg_right (show 1 - S.prefixBarySum e i ≤ 1 / 2 by linarith)
    (G.weight_nonneg e.1.adj), hδ]
/-- Lift a directed edge `h : G.digraph.Adj u v` to `.inl u ⇝ .inl v` in `G.subdivide S`. -/
noncomputable def liftEdgeWalk {u v : V} (h : G.digraph.Adj u v) :
    WeightedWalk (G.subdivide S) (.inl u) (.inl v) := by
  classical
  exact if he : (⟨(u, v), h⟩ : DirEdge G.digraph) ∈ F then fullSubdivWalk G S ⟨⟨(u, v), h⟩, he⟩
  else .single (subdivide_adj_unsubdiv G S h he)
@[simp] theorem length_liftEdgeWalk {u v : V} (h : G.digraph.Adj u v) :
    (liftEdgeWalk G S h).length = G.weight h := by
  by_cases he : (⟨(u, v), h⟩ : DirEdge G.digraph) ∈ F
  · simp only [liftEdgeWalk, he, ↓reduceDIte]; exact length_fullSubdivWalk G S ⟨⟨(u, v), h⟩, he⟩
  · simp [liftEdgeWalk, he, subdivide_weight_unsubdiv G S h he]
/-- Lift any `WeightedWalk` in `G` to a `WeightedWalk` in `G.subdivide S` of identical length. -/
noncomputable def liftWalk : ∀ {u v : V}, WeightedWalk G u v →
    WeightedWalk (G.subdivide S) (.inl u) (.inl v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (liftEdgeWalk G S h).append (liftWalk p)
@[simp] theorem length_liftWalk {u v : V} (p : WeightedWalk G u v) :
    (liftWalk G S p).length = p.length := by
  induction p with | nil => simp [liftWalk] | cons h p ih => simp [liftWalk, ih]

/-- Unique outgoing edge from `.inr ⟨e, i⟩` in `G.subdivide S`. -/
theorem subdivide_adj_inr_left (e : F) (i : Fin (S.dim e)) {y : SubdivVertex G S}
    (hadj : (G.subdivide S).digraph.Adj (.inr ⟨e, i⟩) y) :
    y = S.chainVertex e i.succ.succ ∧
      (G.subdivide S).weight hadj = (S.bary e).coords i.succ * G.weight e.1.adj := by
  let s : SubdivEdgeSpec G S (.inr ⟨e, i⟩) y := Classical.choice hadj
  have hwt : (G.subdivide S).weight hadj = s.edgeWeight :=
    congrArg SubdivEdgeSpec.edgeWeight (Subsingleton.elim (Classical.choice hadj) s)
  revert hwt; cases s with
  | unsubdiv _ _ _ _ hx _ => cases hx
  | subdiv e' k hx hy =>
    revert hx hy; refine k.cases (fun hx _ _ ↦ by simp at hx) fun i' hx hy hwt ↦ ?_
    rw [S.chainVertex_succ_castSucc] at hx
    obtain ⟨rfl, hfin⟩ := Sigma.mk.inj (Sum.inr.inj hx)
    obtain rfl : i = i' := eq_of_heq hfin; exact ⟨hy, hwt⟩
/-- Outgoing edges in `G.subdivide S` from `.inl u` either land at `.inl v` or enter `⟨0, hd⟩`. -/
theorem subdivide_adj_inl_left {u : V} {y : SubdivVertex G S}
    (hadj : (G.subdivide S).digraph.Adj (.inl u) y) :
    (∃ (v : V) (huv : G.digraph.Adj u v),
        y = .inl v ∧ (G.subdivide S).weight hadj = G.weight huv) ∨
      ∃ (e : F) (hd : 0 < S.dim e), e.1.st = u ∧ y = .inr ⟨e, ⟨0, hd⟩⟩ ∧
        (G.subdivide S).weight hadj = (S.bary e).coords 0 * G.weight e.1.adj := by
  let s : SubdivEdgeSpec G S (.inl u) y := Classical.choice hadj
  have hwt : (G.subdivide S).weight hadj = s.edgeWeight :=
    congrArg SubdivEdgeSpec.edgeWeight (Subsingleton.elim (Classical.choice hadj) s)
  revert hwt; cases s with
  | unsubdiv u' v' huv _ hx hy =>
    intro hwt; obtain rfl := Sum.inl.inj hx; exact .inl ⟨v', huv, hy, hwt⟩
  | subdiv e k hx hy =>
    revert hx hy; refine k.cases ?_ fun i hx _ _ ↦ ?_
    · intro hx hy hwt; have hst : e.1.st = u := Sum.inl.inj hx.symm
      by_cases hd : 0 < S.dim e
      · have h0' : (0 : Fin (S.dim e + 1)) = (⟨0, hd⟩ : Fin (S.dim e)).castSucc := rfl
        exact .inr ⟨e, hd, hst, by rw [hy, h0', S.chainVertex_interior], hwt⟩
      · have hd0 : S.dim e = 0 := Nat.eq_zero_of_not_pos hd
        have hlast : (0 : Fin (S.dim e + 1)) = .last (S.dim e) := Fin.ext hd0.symm
        have hy' : y = .inl e.1.fn := by rw [hy, hlast, Fin.succ_last, S.chainVertex_last]
        have hc0 : (S.bary e).coords 0 = 1 := by
          have huniv : (Finset.univ : Finset (Fin (S.dim e + 1))) = {0} := by
            ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
            have := j.isLt; omega
          simpa [huniv] using (S.bary e).sum_coords
        refine .inl ⟨e.1.fn, hst ▸ e.1.adj, hy', hwt.trans ?_⟩
        change (S.bary e).coords 0 * G.weight e.1.adj = _; rw [hc0, one_mul]; subst hst; rfl
    · rw [S.chainVertex_succ_castSucc] at hx; cases hx
private theorem walk_from_chainVertex_top {x y : SubdivVertex G S}
    (p : WeightedWalk (G.subdivide S) x y) (e : F)
    (hx : x = S.chainVertex e ⟨S.dim e + 1, Nat.lt_succ_self _⟩) :
    ∃ q : WeightedWalk (G.subdivide S) (.inl e.1.fn) y, q.vertices.length ≤ p.vertices.length ∧
      p.length = (∑ j : Fin (S.dim e + 1) with S.dim e + 1 ≤ j.1, (S.bary e).coords j) *
        G.weight e.1.adj + q.length := by
  have hfn := hx.trans ((congrArg (S.chainVertex e) (Fin.ext rfl)).trans (S.chainVertex_last e))
  have hemp : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ S.dim e + 1 ≤ j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; exact Nat.not_le.mpr j.isLt
  refine ⟨p.cast hfn rfl, by rw [WeightedWalk.vertices_length_cast], ?_⟩
  rw [hemp, Finset.sum_empty, zero_mul, zero_add, WeightedWalk.length_cast]
private theorem walk_from_chainVertex_aux {x y : SubdivVertex G S}
    (p : WeightedWalk (G.subdivide S) x y) (e : F) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (hm : m ≤ S.dim e + 1),
      x = S.chainVertex e ⟨m, Nat.lt_succ_of_le hm⟩ →
      (∃ k : Fin (S.dim e), m ≤ k.1 + 1 ∧ y = .inr ⟨e, k⟩ ∧ p.length =
          (∑ j : Fin (S.dim e + 1) with m ≤ j.1 ∧ j.1 ≤ k.1, (S.bary e).coords j) *
            G.weight e.1.adj) ∨
        ∃ q : WeightedWalk (G.subdivide S) (.inl e.1.fn) y,
          q.vertices.length ≤ p.vertices.length ∧ p.length =
            (∑ j : Fin (S.dim e + 1) with m ≤ j.1, (S.bary e).coords j) * G.weight e.1.adj +
              q.length := by
  induction p with
  | @nil z =>
    intro m hm1 hm hx; by_cases htop : m = S.dim e + 1
    · subst htop; exact .inr (walk_from_chainVertex_top G S .nil e hx)
    · let k : Fin (S.dim e) := ⟨m - 1, by omega⟩
      have hmk : k.1 + 1 = m := by dsimp [k]; omega
      have hfin : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (S.dim e + 2)) = k.castSucc.succ :=
        Fin.ext hmk.symm
      refine .inl ⟨k, le_of_eq hmk.symm, hx.trans (hfin ▸ S.chainVertex_interior e k), ?_⟩
      have hemp : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ m ≤ j.1 ∧ j.1 ≤ k.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; dsimp [k]; omega
      rw [hemp, Finset.sum_empty, zero_mul, WeightedWalk.length_nil]
  | @cons x₀ z y₀ hadj p' ih =>
    intro m hm1 hm hx; by_cases htop : m = S.dim e + 1
    · subst htop; exact .inr (walk_from_chainVertex_top G S (.cons hadj p') e hx)
    · let i : Fin (S.dim e) := ⟨m - 1, by omega⟩
      have hmi : i.1 + 1 = m := by dsimp [i]; omega
      have hxi : x₀ = .inr ⟨e, i⟩ := hx.trans
        ((Fin.ext hmi.symm : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin _) = i.castSucc.succ) ▸
          S.chainVertex_interior e i)
      have hadj' : (G.subdivide S).digraph.Adj (.inr ⟨e, i⟩) z := hxi ▸ hadj
      have hweq : (G.subdivide S).weight hadj = (G.subdivide S).weight hadj' := by subst hxi; rfl
      obtain ⟨hz, hwt⟩ := subdivide_adj_inr_left G S e i hadj'
      have hm1_le : m + 1 ≤ S.dim e + 1 := by omega
      have hz' : z = S.chainVertex e ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ :=
        hz.trans (congrArg (S.chainVertex e) (Fin.ext (by simp [hmi])))
      have hisucc : i.succ = ⟨m, by omega⟩ := Fin.ext hmi
      rcases ih (m + 1) (by omega) hm1_le hz' with ⟨k, hmk, hyk, hlen⟩ | ⟨q, hqvert, hlen⟩
      · refine .inl ⟨k, by omega, hyk, ?_⟩
        rw [WeightedWalk.length_cons, hweq, hwt, hisucc, hlen, ← add_mul]; congr 1
        have hins : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ m ≤ j.1 ∧ j.1 ≤ k.1) =
            insert (⟨m, by omega⟩ : Fin (S.dim e + 1))
              (Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ m + 1 ≤ j.1 ∧ j.1 ≤ k.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.sum_insert (by simp)]
      · refine .inr ⟨q, hqvert.trans (Nat.le_succ _), ?_⟩
        rw [WeightedWalk.length_cons, hweq, hwt, hisucc, hlen, ← add_assoc, ← add_mul]; congr 2
        have hins : Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ m ≤ j.1) =
            insert (⟨m, by omega⟩ : Fin (S.dim e + 1))
              (Finset.univ.filter (fun j : Fin (S.dim e + 1) ↦ m + 1 ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.sum_insert (by simp)]
/-- **Walk classification from an interior vertex**: every walk starting at `.inr ⟨e, i⟩` in
`G.subdivide S` either stays inside `e` (`i ≤ k`) or exits `e` through `.inl e.1.fn`. -/
theorem walk_from_inr_decomp {e : F} {i : Fin (S.dim e)} {y : SubdivVertex G S}
    (p : WeightedWalk (G.subdivide S) (.inr ⟨e, i⟩) y) :
    (∃ k : Fin (S.dim e), i ≤ k ∧ y = .inr ⟨e, k⟩ ∧
        p.length = (S.prefixBarySum e k - S.prefixBarySum e i) * G.weight e.1.adj) ∨
      ∃ q : WeightedWalk (G.subdivide S) (.inl e.1.fn) y,
        q.vertices.length ≤ p.vertices.length ∧
        p.length = (1 - S.prefixBarySum e i) * G.weight e.1.adj + q.length := by
  rcases walk_from_chainVertex_aux G S p e (i.1 + 1) (Nat.succ_pos _)
    (Nat.succ_le_succ i.isLt.le) (S.chainVertex_interior e i).symm with
    ⟨k, hik1, hyk, hlen⟩ | ⟨q, hqvert, hlen⟩
  · have hik : i ≤ k := Nat.le_of_succ_le_succ hik1
    exact .inl ⟨k, hik, hyk, hlen.trans (by rw [S.prefixBarySum_sub_eq e hik]; rfl)⟩
  · exact .inr ⟨q, hqvert, hlen.trans (by rw [S.one_sub_prefixBarySum_eq e i]; rfl)⟩
private theorem walk_from_inl_aux :
    ∀ (n : ℕ) {u : V} {y : SubdivVertex G S} (p : WeightedWalk (G.subdivide S) (.inl u) y),
      p.vertices.length ≤ n →
      match y with
      | .inl v => ∃ q : WeightedWalk G u v, p.length = q.length
      | .inr ⟨e, k⟩ => ∃ q : WeightedWalk G u e.1.st,
          p.length = q.length + S.prefixBarySum e k * G.weight e.1.adj
  | 0, _, _, p, hn => by obtain ⟨tl, htl⟩ := p.vertices_eq_cons; simp [htl] at hn
  | n + 1, u, y, p, hn => by
    cases p with
    | nil => exact ⟨.nil, rfl⟩
    | @cons _ z _ hadj p' =>
      have hn' : p'.vertices.length ≤ n := Nat.le_of_succ_le_succ hn
      rcases subdivide_adj_inl_left G S hadj with
        ⟨w, huw, hzw, hwt⟩ | ⟨e₀, hd₀, hst₀, hz₀, hwt⟩
      · subst hzw; have ih := walk_from_inl_aux n p' hn'
        cases y with
        | inl _ => obtain ⟨q', hq'⟩ := ih; exact ⟨.cons huw q', by simp [hwt, hq']⟩
        | inr ek =>
          rcases ek with ⟨e, k⟩; obtain ⟨q', hq'⟩ := ih
          exact ⟨.cons huw q', by simp [hwt, hq', add_assoc]⟩
      · subst hz₀; have hc0 := (S.prefixBarySum_zero e₀ hd₀).symm
        rcases walk_from_inr_decomp G S p' with ⟨k, _, hyk, hlen⟩ | ⟨r, hrvert, hlen⟩
        · subst hyk; refine ⟨WeightedWalk.nil.cast hst₀ rfl, ?_⟩
          rw [WeightedWalk.length_cons, hwt, hc0, hlen, WeightedWalk.length_cast,
            WeightedWalk.length_nil, zero_add, ← add_mul, add_sub_cancel]
        · have ihr := walk_from_inl_aux n r (hrvert.trans hn')
          have hu_fn : G.digraph.Adj u e₀.1.fn := hst₀ ▸ e₀.1.adj
          have hw_eq : G.weight e₀.1.adj = G.weight hu_fn := by subst hst₀; rfl
          have hp_len : (WeightedWalk.cons hadj p').length = G.weight hu_fn + r.length := by
            rw [WeightedWalk.length_cons, hwt, hc0, hlen, ← add_assoc, ← add_mul, add_sub_cancel,
              one_mul, hw_eq]
          cases y with
          | inl _ =>
            obtain ⟨q', hq'⟩ := ihr; exact ⟨.cons hu_fn q', by rw [hp_len, hq']; rfl⟩
          | inr ek =>
            rcases ek with ⟨e, k⟩; obtain ⟨q', hq'⟩ := ihr
            exact ⟨.cons hu_fn q', by rw [hp_len, hq', WeightedWalk.length_cons, add_assoc]⟩
/-- Every walk `.inl u ⇝ .inl v` in `G.subdivide S` corresponds to a walk `u ⇝ v` in `G` of the
exact same weighted length. -/
theorem walk_from_inl_inl {u v : V} (p : WeightedWalk (G.subdivide S) (.inl u) (.inl v)) :
    ∃ q : WeightedWalk G u v, p.length = q.length :=
  walk_from_inl_aux G S p.vertices.length p le_rfl
/-- Every walk `.inl u ⇝ .inr ⟨e, k⟩` in `G.subdivide S` decomposes into `u ⇝ e.1.st` in `G` plus
`S.prefixBarySum e k * G.weight e.1.adj`. -/
theorem walk_from_inl_inr {u : V} {e : F} {k : Fin (S.dim e)}
    (p : WeightedWalk (G.subdivide S) (.inl u) (.inr ⟨e, k⟩)) :
    ∃ q : WeightedWalk G u e.1.st,
      p.length = q.length + S.prefixBarySum e k * G.weight e.1.adj :=
  walk_from_inl_aux G S p.vertices.length p le_rfl
/-- **Walk classification into an interior vertex**: every walk ending at `.inr ⟨e, k⟩` in
`G.subdivide S` either starts inside `e` at `i ≤ k` or enters `e` through `.inl e.1.st`. -/
theorem walk_to_inr_decomp {x : SubdivVertex G S} {e : F} {k : Fin (S.dim e)}
    (p : WeightedWalk (G.subdivide S) x (.inr ⟨e, k⟩)) :
    (∃ i : Fin (S.dim e), i ≤ k ∧ x = .inr ⟨e, i⟩ ∧
        p.length = (S.prefixBarySum e k - S.prefixBarySum e i) * G.weight e.1.adj) ∨
      ∃ r : WeightedWalk (G.subdivide S) x (.inl e.1.st),
        p.length = r.length + S.prefixBarySum e k * G.weight e.1.adj := by
  cases x with
  | inl u =>
    obtain ⟨q, hq⟩ := walk_from_inl_inr G S p
    exact .inr ⟨liftWalk G S q, by rw [length_liftWalk, hq]⟩
  | inr ei =>
    rcases ei with ⟨e₁, i⟩
    rcases walk_from_inr_decomp G S p with ⟨k', hik', heq, hlen⟩ | ⟨r₀, -, hlen⟩
    · obtain ⟨rfl, hfin⟩ := Sigma.mk.inj (Sum.inr.inj heq)
      obtain rfl : k = k' := eq_of_heq hfin; exact .inl ⟨i, hik', rfl, hlen⟩
    · obtain ⟨q, hq⟩ := walk_from_inl_inr G S r₀
      refine .inr ⟨(interiorSuffixWalk G S e₁ i).append (liftWalk G S q), ?_⟩
      rw [WeightedWalk.length_append, length_interiorSuffixWalk, length_liftWalk, hlen, hq,
        add_assoc]
/-- Exact edge preservation and reflection of `subdivIncl` on shortest-path digraphs. -/
theorem shortestPathDigraph_subdivIncl_adj_iff (t : ℝ) (u v : V) :
    ((G.subdivide S).shortestPathDigraph t).Adj (subdivIncl G S u) (subdivIncl G S v) ↔
      (G.shortestPathDigraph t).Adj u v := by
  simp only [WeightedDigraph.shortestPathDigraph_adj, subdivIncl_apply]
  refine ⟨fun ⟨hne, p, hp⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inl h), ?_⟩,
    fun ⟨hne, q, hq⟩ ↦ ⟨Sum.inl_injective.ne hne, liftWalk G S q, by rwa [length_liftWalk]⟩⟩
  obtain ⟨q, hq⟩ := walk_from_inl_inl G S p; exact ⟨q, hq ▸ hp⟩
/-- At every `t : ℝ`, `subdivIncl G S` is a strong digraph map on shortest-path digraphs. -/
theorem isStrongDigraphMap_subdivIncl_shortestPathDigraph (t : ℝ) :
    IsStrongDigraphMap (G.shortestPathDigraph t) ((G.subdivide S).shortestPathDigraph t)
      (subdivIncl G S) :=
  fun _ _ huv ↦ (shortestPathDigraph_subdivIncl_adj_iff G S t _ _).mpr huv
/-- For any `0 ≤ δ`, `subdivIncl G S` is a strong digraph map into shift `t + δ`. -/
theorem isStrongDigraphMap_subdivIncl_shift {t δ : ℝ} (hδ0 : 0 ≤ δ) :
    IsStrongDigraphMap (G.shortestPathDigraph t) ((G.subdivide S).shortestPathDigraph (t + δ))
      (subdivIncl G S) :=
  fun _ _ huv ↦ (G.subdivide S).monotone_shortestPathDigraph (by linarith)
    (isStrongDigraphMap_subdivIncl_shortestPathDigraph G S t huv)
/-- At every `t : ℝ`, `subdivIncl G S` is triangle-collapsing on shortest-path digraphs. -/
theorem isTriangleCollapsingDigraphMap_subdivIncl_shortestPathDigraph (t : ℝ) :
    IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph t) (subdivIncl G S) :=
  (isStrongDigraphMap_subdivIncl_shortestPathDigraph G S t).isTriangleCollapsingDigraphMap
    ((G.subdivide S).isLoopless_shortestPathDigraph t)
/-- For any `0 ≤ δ`, `subdivIncl G S` is triangle-collapsing into shift `t + δ`. -/
theorem isTriangleCollapsingDigraphMap_subdivIncl_shift {t δ : ℝ} (hδ0 : 0 ≤ δ) :
    IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph (t + δ)) (subdivIncl G S) :=
  (isStrongDigraphMap_subdivIncl_shift G S hδ0).isTriangleCollapsingDigraphMap
    ((G.subdivide S).isLoopless_shortestPathDigraph (t + δ))
theorem subdivRound_inr_of_lt (e : F) {i : Fin (S.dim e)} (h : S.prefixBarySum e i < 1 / 2) :
    subdivRound G S (.inr ⟨e, i⟩) = e.1.st := by rw [subdivRound_inr]; split_ifs; rfl
theorem subdivRound_inr_of_not_lt (e : F) {i : Fin (S.dim e)}
    (h : ¬ S.prefixBarySum e i < 1 / 2) : subdivRound G S (.inr ⟨e, i⟩) = e.1.fn := by
  rw [subdivRound_inr]; split_ifs; rfl
theorem subdivHalf_inr_of_lt (e : F) {i : Fin (S.dim e)} (h : S.prefixBarySum e i < 1 / 2) :
    subdivHalf G S (.inr ⟨e, i⟩) = .inl e.1.st := by rw [subdivHalf_inr]; split_ifs; rfl
theorem subdivHalf_inr_of_not_lt (e : F) {i : Fin (S.dim e)}
    (h : ¬ S.prefixBarySum e i < 1 / 2) : subdivHalf G S (.inr ⟨e, i⟩) = .inr ⟨e, i⟩ := by
  rw [subdivHalf_inr]; split_ifs; rfl
/-- The midpoint-rounding map `subdivRound G S` is a weak digraph map `(G.subdivide S).digraph →
G.digraph`. -/
theorem isWeakDigraphMap_subdivRound :
    IsWeakDigraphMap (G.subdivide S).digraph G.digraph (subdivRound G S) := by
  rintro x y ⟨s⟩; cases s with
  | unsubdiv u v huv _ hx hy => subst hx hy; exact adjOrEq_of_adj huv
  | subdiv e k hx hy =>
    subst hx hy
    have hk : subdivRound G S (S.chainVertex e k.castSucc) = e.1.st ∨
        (∃ i : Fin (S.dim e), k = i.succ ∧ 1 / 2 ≤ S.prefixBarySum e i ∧
          subdivRound G S (S.chainVertex e k.castSucc) = e.1.fn) := by
      refine k.cases (.inl rfl) fun i ↦ ?_; rw [S.chainVertex_succ_castSucc]
      by_cases hlt : S.prefixBarySum e i < 1 / 2
      · exact .inl (subdivRound_inr_of_lt G S e hlt)
      · exact .inr ⟨i, rfl, not_lt.mp hlt, subdivRound_inr_of_not_lt G S e hlt⟩
    rcases hk with hst | ⟨i, rfl, hlo, hfn⟩
    · rw [hst]
      suffices subdivRound G S (S.chainVertex e k.succ) = e.1.st ∨
          subdivRound G S (S.chainVertex e k.succ) = e.1.fn by
        rcases this with h2 | h2; · exact adjOrEq_of_eq h2.symm
        · rw [h2]; exact adjOrEq_of_adj e.1.adj
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [Fin.succ_last, S.chainVertex_last, subdivRound_inl]; exact .inr rfl
      · rw [S.chainVertex_interior, subdivRound_inr]
        split_ifs <;> [exact .inl rfl; exact .inr rfl]
    · rw [hfn]
      suffices subdivRound G S (S.chainVertex e i.succ.succ) = e.1.fn from adjOrEq_of_eq this.symm
      by_cases htop : i.1 + 1 = S.dim e
      · rw [(Fin.ext (by simp [htop]) : i.succ.succ = .last (S.dim e + 1)), S.chainVertex_last,
          subdivRound_inl]
      · let j : Fin (S.dim e) := ⟨i.1 + 1, lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) htop⟩
        have hloj : ¬ S.prefixBarySum e j < 1 / 2 :=
          not_lt.mpr (hlo.trans (S.prefixBarySum_mono e (Nat.le_succ i.1)))
        rw [(Fin.ext rfl : i.succ = j.castSucc), S.chainVertex_interior,
          subdivRound_inr_of_not_lt G S e hloj]
/-- On a weighted DAG `G`, `subdivRound G S` is path-collapsing from `(G.subdivide S).digraph`. -/
theorem isPathCollapsing_subdivRound_of_isDAG (hDAG : G.IsDAG) :
    IsPathCollapsing (G.subdivide S).digraph G.digraph (subdivRound G S) :=
  (isWeakDigraphMap_subdivRound G S).isPathCollapsing_of_isAcyclic hDAG
private theorem round_start_walk {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    (e : F) (i : Fin (S.dim e)) :
    ∃ q : WeightedWalk G (subdivRound G S (.inr ⟨e, i⟩)) e.1.fn,
      q.length ≤ (1 - S.prefixBarySum e i) * G.weight e.1.adj + δ / 2 := by
  by_cases hlt : S.prefixBarySum e i < 1 / 2
  · rw [subdivRound_inr_of_lt G S e hlt]; refine ⟨.single e.1.adj, ?_⟩
    rw [WeightedWalk.length_single, sub_mul, one_mul]
    linarith [mul_lt_mul_of_pos_right hlt (G.weight_pos e.1.adj), hδ e]
  · rw [subdivRound_inr_of_not_lt G S e hlt]; refine ⟨.nil, ?_⟩; rw [WeightedWalk.length_nil]
    linarith [mul_nonneg (S.one_sub_prefixBarySum_pos e i).le (G.weight_nonneg e.1.adj)]
private theorem round_end_walk {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    (e : F) (k : Fin (S.dim e)) :
    ∃ q : WeightedWalk G e.1.st (subdivRound G S (.inr ⟨e, k⟩)),
      q.length ≤ S.prefixBarySum e k * G.weight e.1.adj + δ / 2 := by
  by_cases hlt : S.prefixBarySum e k < 1 / 2
  · rw [subdivRound_inr_of_lt G S e hlt]; refine ⟨.nil, ?_⟩; rw [WeightedWalk.length_nil]
    linarith [mul_nonneg (S.prefixBarySum_pos e k).le (G.weight_nonneg e.1.adj)]
  · rw [subdivRound_inr_of_not_lt G S e hlt]; refine ⟨.single e.1.adj, ?_⟩
    rw [WeightedWalk.length_single]
    have h1 : (1 - S.prefixBarySum e k) * G.weight e.1.adj ≤ (1 / 2) * G.weight e.1.adj :=
      mul_le_mul_of_nonneg_right (by linarith) (G.weight_nonneg e.1.adj)
    rw [sub_mul, one_mul] at h1; linarith [hδ e]
/-- Every walk `p : x ⇝ y` in `G.subdivide S` pushes forward under `subdivRound G S` to a walk in
`G` of length at most `p.length + δ`. -/
theorem subdivRound_pushWalk {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    {x y : SubdivVertex G S} (p : WeightedWalk (G.subdivide S) x y) :
    ∃ q : WeightedWalk G (subdivRound G S x) (subdivRound G S y), q.length ≤ p.length + δ := by
  cases x with
  | inl _ =>
    rw [subdivRound_inl]; cases y with
    | inl _ =>
      rw [subdivRound_inl]; obtain ⟨q, hq⟩ := walk_from_inl_inl G S p; exact ⟨q, by linarith⟩
    | inr ek =>
      rcases ek with ⟨e₂, k⟩; obtain ⟨q, hq⟩ := walk_from_inl_inr G S p
      obtain ⟨qend, hqend⟩ := round_end_walk G S hδ0 hδ e₂ k
      exact ⟨q.append qend, by rw [WeightedWalk.length_append]; linarith⟩
  | inr ei =>
    rcases ei with ⟨e₁, i⟩
    rcases walk_from_inr_decomp G S p with ⟨k, hik, hyk, hlen⟩ | ⟨r, -, hlen⟩
    · subst hyk; have hmono := S.prefixBarySum_mono e₁ hik; have hp0 := p.length_nonneg
      by_cases hi : S.prefixBarySum e₁ i < 1 / 2
      · rw [subdivRound_inr_of_lt G S e₁ hi]; by_cases hk : S.prefixBarySum e₁ k < 1 / 2
        · rw [subdivRound_inr_of_lt G S e₁ hk]
          exact ⟨.nil, by rw [WeightedWalk.length_nil]; linarith⟩
        · rw [subdivRound_inr_of_not_lt G S e₁ hk]
          exact ⟨.single e₁.1.adj, by rw [WeightedWalk.length_single]; linarith [hδ e₁]⟩
      · have hk : ¬ S.prefixBarySum e₁ k < 1 / 2 := fun h ↦ hi (lt_of_le_of_lt hmono h)
        rw [subdivRound_inr_of_not_lt G S e₁ hi, subdivRound_inr_of_not_lt G S e₁ hk]
        exact ⟨.nil, by rw [WeightedWalk.length_nil]; linarith⟩
    · obtain ⟨qst, hqst⟩ := round_start_walk G S hδ0 hδ e₁ i; cases y with
      | inl _ =>
        rw [subdivRound_inl]; obtain ⟨q, hq⟩ := walk_from_inl_inl G S r
        exact ⟨qst.append q, by rw [WeightedWalk.length_append]; linarith⟩
      | inr ek =>
        rcases ek with ⟨e₂, k⟩; obtain ⟨q, hq⟩ := walk_from_inl_inr G S r
        obtain ⟨qend, hqend⟩ := round_end_walk G S hδ0 hδ e₂ k
        exact ⟨(qst.append q).append qend, by simp only [WeightedWalk.length_append]; linarith⟩
/-- `subdivRound G S` induces a weak digraph map into `G.shortestPathDigraph (t + δ)`. -/
theorem isWeakDigraphMap_subdivRound_shortestPathDigraph {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsWeakDigraphMap ((G.subdivide S).shortestPathDigraph t) (G.shortestPathDigraph (t + δ))
      (subdivRound G S) := by
  rintro x y ⟨_, p, hpt⟩; by_cases hxy : subdivRound G S x = subdivRound G S y
  · exact adjOrEq_of_eq hxy
  · obtain ⟨q, hq⟩ := subdivRound_pushWalk G S hδ0 hδ p
    exact adjOrEq_of_adj ⟨hxy, q, by linarith⟩
/-- On a weighted DAG `G`, `subdivRound G S` induces a triangle-collapsing digraph map into
`G.shortestPathDigraph (t + δ)`. -/
theorem isTriangleCollapsingDigraphMap_subdivRound_shortestPathDigraph (hDAG : G.IsDAG) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsTriangleCollapsingDigraphMap ((G.subdivide S).shortestPathDigraph t)
      (G.shortestPathDigraph (t + δ)) (subdivRound G S) := by
  refine ⟨isWeakDigraphMap_subdivRound_shortestPathDigraph G S hδ0 hδ t, fun x v y hp hxy ↦ ?_⟩
  obtain ⟨_, hne, _, ⟨-, pxv, -⟩, _, ⟨-, pvy, -⟩⟩ := triple_mem_dFl_iff.mp hp
  exact (isPathCollapsing_subdivRound_of_isDAG G S hDAG).2 hne
    (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨pxv⟩)
    (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨pvy⟩) hxy
private theorem exists_walk_subdivHalf_self_unif (x : SubdivVertex G S) :
    ∃ p : WeightedWalk (G.subdivide S) (subdivHalf G S x) x,
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → (∀ e : F, G.weight e.1.adj ≤ δ) → p.length ≤ δ / 2 := by
  cases x with
  | inl _ =>
    rw [subdivHalf_inl]; exact ⟨.nil, fun _ _ _ ↦ by rw [WeightedWalk.length_nil]; linarith⟩
  | inr ei =>
    rcases ei with ⟨e, i⟩; by_cases hlt : S.prefixBarySum e i < 1 / 2
    · rw [subdivHalf_inr_of_lt G S e hlt]
      exact ⟨interiorPrefixWalk G S e i, fun _ _ hδ ↦
        (length_interiorPrefixWalk_lt_half G S hlt (hδ e)).le⟩
    · rw [subdivHalf_inr_of_not_lt G S e hlt]
      exact ⟨.nil, fun _ _ _ ↦ by rw [WeightedWalk.length_nil]; linarith⟩
/-- Every vertex `x` of `G.subdivide S` admits a walk from `subdivHalf G S x` to `x`. -/
theorem nonempty_walk_subdivHalf_self (x : SubdivVertex G S) :
    Nonempty (WeightedWalk (G.subdivide S) (subdivHalf G S x) x) :=
  let ⟨p, _⟩ := exists_walk_subdivHalf_self_unif G S x; ⟨p⟩
/-- Every vertex `x` admits a walk `subdivHalf G S x ⇝ x` of length `≤ δ / 2`. -/
theorem exists_walk_subdivHalf_self {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    (x : SubdivVertex G S) :
    ∃ p : WeightedWalk (G.subdivide S) (subdivHalf G S x) x, p.length ≤ δ / 2 :=
  let ⟨p, hp⟩ := exists_walk_subdivHalf_self_unif G S x; ⟨p, hp hδ0 hδ⟩
private theorem subdivHalf_pushWalk_unif {x y : SubdivVertex G S}
    (p : WeightedWalk (G.subdivide S) x y) :
    ∃ q : WeightedWalk (G.subdivide S) (subdivHalf G S x) (subdivHalf G S y),
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → (∀ e : F, G.weight e.1.adj ≤ δ) → q.length ≤ p.length + δ / 2 := by
  obtain ⟨p₀, hp₀⟩ := exists_walk_subdivHalf_self_unif G S x; cases y with
  | inl _ =>
    rw [subdivHalf_inl]; refine ⟨p₀.append p, fun _ hδ0 hδ ↦ ?_⟩
    rw [WeightedWalk.length_append]; linarith [hp₀ hδ0 hδ]
  | inr ek =>
    rcases ek with ⟨e, k⟩; by_cases hk : S.prefixBarySum e k < 1 / 2
    · rw [subdivHalf_inr_of_lt G S e hk]
      rcases walk_to_inr_decomp G S p with ⟨i, hik, hxi, _⟩ | ⟨r, hr⟩
      · have hx : subdivHalf G S x = .inl e.1.st :=
          hxi.symm ▸ subdivHalf_inr_of_lt G S e (lt_of_le_of_lt (S.prefixBarySum_mono e hik) hk)
        refine ⟨WeightedWalk.nil.cast hx.symm rfl, fun _ _ _ ↦ ?_⟩
        rw [WeightedWalk.length_cast, WeightedWalk.length_nil]; linarith [p.length_nonneg]
      · have hpos := mul_nonneg (S.prefixBarySum_pos e k).le (G.weight_nonneg e.1.adj)
        refine ⟨p₀.append r, fun _ hδ0 hδ ↦ ?_⟩
        rw [WeightedWalk.length_append]; linarith [hp₀ hδ0 hδ]
    · rw [subdivHalf_inr_of_not_lt G S e hk]; refine ⟨p₀.append p, fun _ hδ0 hδ ↦ ?_⟩
      rw [WeightedWalk.length_append]; linarith [hp₀ hδ0 hδ]
/-- Every walk `p : x ⇝ y` in `G.subdivide S` pushes forward under `subdivHalf G S` to a walk of
length at most `p.length + δ / 2`. -/
theorem subdivHalf_pushWalk {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    {x y : SubdivVertex G S} (p : WeightedWalk (G.subdivide S) x y) :
    ∃ q : WeightedWalk (G.subdivide S) (subdivHalf G S x) (subdivHalf G S y),
      q.length ≤ p.length + δ / 2 :=
  let ⟨q, hq⟩ := subdivHalf_pushWalk_unif G S p; ⟨q, hq hδ0 hδ⟩
/-- `subdivHalf G S` preserves reflexive-transitive reachability in `(G.subdivide S).digraph`. -/
theorem subdivHalf_reflTransGen {x y : SubdivVertex G S}
    (hxy : ReflTransGen (G.subdivide S).digraph.Adj x y) :
    ReflTransGen (G.subdivide S).digraph.Adj (subdivHalf G S x) (subdivHalf G S y) := by
  obtain ⟨p⟩ := WeightedWalk.nonempty_iff_reflTransGen.mpr hxy
  obtain ⟨q, -⟩ := subdivHalf_pushWalk_unif G S p
  exact WeightedWalk.nonempty_iff_reflTransGen.mp ⟨q⟩
/-- `subdivHalf G S` induces a weak digraph map into shift `t + δ / 2`. -/
theorem isWeakDigraphMap_subdivHalf_shortestPathDigraph_half {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsWeakDigraphMap ((G.subdivide S).shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph (t + δ / 2)) (subdivHalf G S) := by
  rintro x y ⟨_, p, hpt⟩; by_cases hxy : subdivHalf G S x = subdivHalf G S y
  · exact adjOrEq_of_eq hxy
  · obtain ⟨q, hq⟩ := subdivHalf_pushWalk G S hδ0 hδ p; exact adjOrEq_of_adj ⟨hxy, q, by linarith⟩
/-- `subdivHalf G S` induces a weak digraph map into shift `t + 2 * δ`. -/
theorem isWeakDigraphMap_subdivHalf_shortestPathDigraph {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsWeakDigraphMap ((G.subdivide S).shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph (t + 2 * δ)) (subdivHalf G S) :=
  fun _ _ hxy ↦ adjOrEq_mono ((G.subdivide S).monotone_shortestPathDigraph (by linarith))
    (isWeakDigraphMap_subdivHalf_shortestPathDigraph_half G S hδ0 hδ t hxy)
/-- On a weighted DAG `G`, `subdivHalf G S` induces a triangle-collapsing map into `t + δ / 2`. -/
theorem isTriangleCollapsingDigraphMap_subdivHalf_shortestPathDigraph_half (hDAG : G.IsDAG)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsTriangleCollapsingDigraphMap ((G.subdivide S).shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph (t + δ / 2)) (subdivHalf G S) := by
  refine ⟨isWeakDigraphMap_subdivHalf_shortestPathDigraph_half G S hδ0 hδ t,
    fun x v y hp hxy ↦ ?_⟩
  obtain ⟨_, _, _, ⟨-, pxv, -⟩, _, ⟨-, pvy, -⟩⟩ := triple_mem_dFl_iff.mp hp
  have h1 := subdivHalf_reflTransGen G S (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨pxv⟩)
  have h2 := subdivHalf_reflTransGen G S (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨pvy⟩)
  have heq := ((subdivide_isDAG_iff G S).mpr hDAG).eq_of_reflTransGen h1 (hxy ▸ h2)
  exact ⟨heq, heq.symm.trans hxy⟩
/-- On a weighted DAG `G`, `subdivHalf G S` induces a triangle-collapsing map into `t + 2 * δ`. -/
theorem isTriangleCollapsingDigraphMap_subdivHalf_shortestPathDigraph (hDAG : G.IsDAG) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (t : ℝ) :
    IsTriangleCollapsingDigraphMap ((G.subdivide S).shortestPathDigraph t)
      ((G.subdivide S).shortestPathDigraph (t + 2 * δ)) (subdivHalf G S) :=
  ⟨isWeakDigraphMap_subdivHalf_shortestPathDigraph G S hδ0 hδ t, fun x v y hp hxy ↦
    (isTriangleCollapsingDigraphMap_subdivHalf_shortestPathDigraph_half G S hDAG hδ0 hδ t).2
      x v y hp hxy⟩
/-- Characterization of vertices where `subdivHalf G S` agrees with
`subdivIncl G S ∘ subdivRound G S`. -/
theorem subdivHalf_eq_subdivIncl_subdivRound_iff (v : SubdivVertex G S) :
    subdivHalf G S v = subdivIncl G S (subdivRound G S v) ↔
      ∀ (e : F) (i : Fin (S.dim e)), v = .inr ⟨e, i⟩ → S.prefixBarySum e i < 1 / 2 := by
  cases v with
  | inl _ => simp
  | inr ei =>
    rcases ei with ⟨e, i⟩; by_cases hlt : S.prefixBarySum e i < 1 / 2
    · rw [subdivHalf_inr_of_lt G S e hlt, subdivRound_inr_of_lt G S e hlt, subdivIncl_apply]
      refine ⟨fun _ _ i' hv ↦ ?_, fun _ ↦ rfl⟩
      obtain ⟨rfl, hfin⟩ := Sigma.mk.inj (Sum.inr.inj hv)
      obtain rfl : i = i' := eq_of_heq hfin; exact hlt
    · rw [subdivHalf_inr_of_not_lt G S e hlt, subdivRound_inr_of_not_lt G S e hlt,
        subdivIncl_apply]
      exact ⟨(fun h ↦ nomatch h), fun h ↦ absurd (h e i rfl) hlt⟩
/-- Walk `subdivHalf G S x ⇝ subdivIncl G S (subdivRound G S x)` of length `≤ δ / 2`. -/
theorem exists_walk_subdivHalf_comp_self {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (x : SubdivVertex G S) :
    ∃ p : WeightedWalk (G.subdivide S) (subdivHalf G S x) (subdivIncl G S (subdivRound G S x)),
      p.length ≤ δ / 2 := by
  cases x with
  | inl _ =>
    rw [subdivHalf_inl, subdivRound_inl, subdivIncl_apply]
    exact ⟨.nil, by rw [WeightedWalk.length_nil]; linarith⟩
  | inr ei =>
    rcases ei with ⟨e, i⟩; by_cases hlt : S.prefixBarySum e i < 1 / 2
    · rw [subdivHalf_inr_of_lt G S e hlt, subdivRound_inr_of_lt G S e hlt, subdivIncl_apply]
      exact ⟨.nil, by rw [WeightedWalk.length_nil]; linarith⟩
    · rw [subdivHalf_inr_of_not_lt G S e hlt, subdivRound_inr_of_not_lt G S e hlt,
        subdivIncl_apply]
      exact ⟨interiorSuffixWalk G S e i,
        length_interiorSuffixWalk_le_half G S (not_lt.mp hlt) (hδ e)⟩
/-- Reflexive adjacency from `subdivHalf G S` to `id` across shift `2 * δ` (`-3 * δ / 2 ≤ t`). -/
theorem subdivHalf_adjOrEq_id {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    (ht : -3 * δ / 2 ≤ t) {x y : SubdivVertex G S}
    (hxy : adjOrEq ((G.subdivide S).shortestPathDigraph t) x y) :
    adjOrEq ((G.subdivide S).shortestPathDigraph (t + 2 * δ)) (subdivHalf G S x) y := by
  by_cases heq : subdivHalf G S x = y
  · exact adjOrEq_of_eq heq
  · obtain ⟨p₀, hp₀⟩ := exists_walk_subdivHalf_self G S hδ0 hδ x
    rcases hxy with rfl | ⟨_, p, hpt⟩
    · exact adjOrEq_of_adj ⟨heq, p₀, by linarith⟩
    · exact adjOrEq_of_adj ⟨heq, p₀.append p, by rw [WeightedWalk.length_append]; linarith⟩
/-- Specialization of `subdivHalf_adjOrEq_id` to nonnegative thresholds `0 ≤ t`. -/
theorem subdivHalf_adjOrEq_id_of_nonneg {δ t : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (ht : 0 ≤ t) {x y : SubdivVertex G S}
    (hxy : adjOrEq ((G.subdivide S).shortestPathDigraph t) x y) :
    adjOrEq ((G.subdivide S).shortestPathDigraph (t + 2 * δ)) (subdivHalf G S x) y :=
  subdivHalf_adjOrEq_id G S hδ0 hδ (by linarith) hxy
/-- Sharpness of the lower threshold condition on `t` when `t + 2 * δ ≤ 0`. -/
theorem not_subdivHalf_adjOrEq_id_of_nonpos {δ t : ℝ} (ht : t + 2 * δ ≤ 0) {e : F}
    {i : Fin (S.dim e)} (hlt : S.prefixBarySum e i < 1 / 2) :
    adjOrEq ((G.subdivide S).shortestPathDigraph t) (.inr ⟨e, i⟩) (.inr ⟨e, i⟩) ∧
      ¬ adjOrEq ((G.subdivide S).shortestPathDigraph (t + 2 * δ))
          (subdivHalf G S (.inr ⟨e, i⟩)) (.inr ⟨e, i⟩) := by
  refine ⟨adjOrEq_refl _ _, ?_⟩
  rw [(G.subdivide S).shortestPathDigraph_eq_bot_of_nonpos ht, subdivHalf_inr_of_lt G S e hlt]
  rintro (heq | hadj) <;> [exact nomatch heq; exact hadj]
/-- On a weighted DAG `G`, no edge `x → y` satisfies `subdivHalf G S x = y`. -/
theorem subdivHalf_ne_of_adj (hDAG : G.IsDAG) {t : ℝ} {x y : SubdivVertex G S}
    (hadj : ((G.subdivide S).shortestPathDigraph t).Adj x y) : subdivHalf G S x ≠ y := by
  intro heq; obtain ⟨hne, p, -⟩ := hadj; obtain ⟨p₀⟩ := nonempty_walk_subdivHalf_self G S x
  exact WeightedDigraph.isDAG_iff_forall_not_isNonempty_self.mp
    ((subdivide_isDAG_iff G S).mpr hDAG) x
    ⟨p.append (p₀.cast heq rfl), (WeightedWalk.isNonempty_of_ne hne p).append_left _⟩
/-- Reflexive adjacency from `subdivHalf G S` to `subdivIncl G S ∘ subdivRound G S`. -/
theorem subdivHalf_adjOrEq_comp {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ e : F, G.weight e.1.adj ≤ δ)
    (ht : -3 * δ / 2 ≤ t) {x y : SubdivVertex G S}
    (hxy : adjOrEq ((G.subdivide S).shortestPathDigraph t) x y) :
    adjOrEq ((G.subdivide S).shortestPathDigraph (t + 2 * δ))
      (subdivHalf G S x) (subdivIncl G S (subdivRound G S y)) := by
  by_cases heq : subdivHalf G S x = subdivIncl G S (subdivRound G S y)
  · exact adjOrEq_of_eq heq
  · obtain ⟨p₀, hp₀⟩ := exists_walk_subdivHalf_comp_self G S hδ0 hδ x
    rcases hxy with rfl | ⟨_, p, hpt⟩
    · exact adjOrEq_of_adj ⟨heq, p₀, by linarith⟩
    · obtain ⟨q, hq⟩ := subdivRound_pushWalk G S hδ0 hδ p
      let hl : WeightedWalk (G.subdivide S) (subdivIncl G S (subdivRound G S x))
          (subdivIncl G S (subdivRound G S y)) := liftWalk G S q
      refine adjOrEq_of_adj ⟨heq, p₀.append hl, ?_⟩
      rw [WeightedWalk.length_append]
      linarith [show hl.length = q.length from length_liftWalk G S q]
/-- Specialization of `subdivHalf_adjOrEq_comp` to nonnegative thresholds `0 ≤ t`. -/
theorem subdivHalf_adjOrEq_comp_of_nonneg {δ t : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ e : F, G.weight e.1.adj ≤ δ) (ht : 0 ≤ t) {x y : SubdivVertex G S}
    (hxy : adjOrEq ((G.subdivide S).shortestPathDigraph t) x y) :
    adjOrEq ((G.subdivide S).shortestPathDigraph (t + 2 * δ))
      (subdivHalf G S x) (subdivIncl G S (subdivRound G S y)) :=
  subdivHalf_adjOrEq_comp G S hδ0 hδ (by linarith) hxy
/-- Edge-collapsing compatibility between `subdivHalf G S` and `subdivIncl G S ∘ subdivRound G S`
on a weighted DAG `G`. -/
theorem subdivHalf_collapse_of_adj (hDAG : G.IsDAG) {t : ℝ} {x y : SubdivVertex G S}
    (hadj : ((G.subdivide S).shortestPathDigraph t).Adj x y)
    (heq : subdivHalf G S x = subdivIncl G S (subdivRound G S y)) :
    subdivHalf G S x = subdivHalf G S y ∧
      subdivHalf G S y = subdivIncl G S (subdivRound G S x) ∧
      subdivIncl G S (subdivRound G S x) = subdivIncl G S (subdivRound G S y) := by
  have hx : subdivHalf G S x = subdivIncl G S (subdivRound G S x) := by
    refine (subdivHalf_eq_subdivIncl_subdivRound_iff G S x).mpr fun e i hxi ↦ ?_
    by_contra hge; rw [hxi, subdivHalf_inr_of_not_lt G S e hge] at heq; exact nomatch heq
  have hy : subdivHalf G S y = subdivIncl G S (subdivRound G S y) := by
    refine (subdivHalf_eq_subdivIncl_subdivRound_iff G S y).mpr fun e i hyi ↦ ?_
    by_contra hge
    have hfg_y : subdivIncl G S (subdivRound G S y) = .inl e.1.fn := by
      rw [hyi, subdivRound_inr_of_not_lt G S e hge, subdivIncl_apply]
    obtain ⟨hne, p, -⟩ := hadj; obtain ⟨p₀⟩ := nonempty_walk_subdivHalf_self G S x
    have hp : p.IsNonempty := WeightedWalk.isNonempty_of_ne hne p
    have psuf := (interiorSuffixWalk G S e i).cast hyi.symm rfl
    have ppre := p₀.cast (heq.trans hfg_y) rfl
    exact WeightedDigraph.isDAG_iff_forall_not_isNonempty_self.mp
      ((subdivide_isDAG_iff G S).mpr hDAG) (.inl e.1.fn)
      ⟨(ppre.append p).append psuf, (hp.append_right ppre).append_left psuf⟩
  exact ⟨heq.trans hy.symm, hy.trans (heq.symm.trans hx), hx.symm.trans heq⟩
end CanonicalSubdivWalks

end Papers.arxiv_2411_04572
