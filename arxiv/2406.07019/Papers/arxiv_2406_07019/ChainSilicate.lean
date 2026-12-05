module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, T. Jenifer Janany, "Edge Metric
   Dimension of Silicate Networks", arXiv:2406.07019 (v1), https://arxiv.org/abs/2406.07019.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07019.SilicateGeneratorCriterion
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Edge Metric Dimension of Chain Silicate Networks

Formalizes the chain silicate network `chainSilicateGraph n` ($CS_n$, built from
`pathGraph (n + 1)`), its structural counts and connectedness, and Theorems 1 and 2 from
Prabhu--Janany (`arXiv:2406.07019v1`) under standard Lean axioms.

## Main declarations

* `chainSilicateGraph`, `chainEdge`, `chainTetrahedron`, `edgeSet_pathGraph_equiv`: chain
  silicate network $CS_n$ and its `n` tetrahedra.
* `card_chainSilicateGraph_verts`, `card_chainSilicateGraph_edgeSet`,
  `chainSilicateGraph_connected`: vertex count `3n + 1`, edge count `6n`, and connectedness.
* `chainSilicateGraph_one_iso`, `edgeMetricDim_chainSilicateGraph_one`,
  `chainSilicateGraph_one_counterexample_lemma2`: $CS_1 \cong K_4$ with edge metric dimension `3`
  and counterexample to unguarded Lemma 2 (label `ubd`) on isolated-edge base graphs.
* `edgeMetricDim_chainSilicateGraph_even`: `dim_E(CS_n) = 3n / 2 + 2` for even `n ≥ 2`.
* `edgeMetricDim_chainSilicateGraph_odd`: `dim_E(CS_n) = 3(n + 1) / 2` for odd `n`.
* Concrete `IsEdgeMetricBasis` witnesses and evaluations for `CS_1`, `CS_2`, `CS_4`, and `CS_7`.

## Source correspondence

* `silicate_arxiv.tex` (`arXiv:2406.07019v1`):
  * Section 2 (label `cs`): `chainSilicateGraph`, `card_chainSilicateGraph_verts`,
    `card_chainSilicateGraph_edgeSet`.
  * Section 3, Lemma 2 (label `ubd`): on `CS_1` (`H = pathGraph 2`, a single isolated edge),
    every vertex has degree `3`, so there are no twin, Type I, or Type II tetrahedra; thus `S = ∅`
    satisfies all three cubic-set conditions vacuously while failing to resolve the `6` edges of
    `CS_1` (`chainSilicateGraph_one_counterexample_lemma2`). This confirms that the
    non-isolated-edge hypothesis in `isEdgeMetricGenerator_of_cubic_conditions` is necessary
    alongside `H.CliqueFree 3`. See `README.md#formalization-notes`.
  * Section 3 (even `CS_n` theorem, lines 192--203): `edgeMetricDim_chainSilicateGraph_even`. For
    `n = 2`, `dim_E(CS_2) = 5` holds via the 5-vertex basis `csTwoBasis` (including endpoint base
    cubic vertices, since `CS_2` has one twin tetrahedron with `6` cubic vertices while the
    `l(w_i)` private-vertex pattern of the proof text gives only `4` vertices at `n = 2`).
  * Section 3 (odd `CS_n` theorem, lines 204--213): `edgeMetricDim_chainSilicateGraph_odd`.
-/

namespace Papers.arxiv_2406_07019

open SimpleGraph

public section

/-! ### 1. Chain Silicate Graph, Path Edges, Cardinalities, and Connectedness -/

/-- The chain silicate network $CS_n$, obtained by replacing each edge of `pathGraph (n + 1)`
with a silicate tetrahedron $K_4$. -/
def chainSilicateGraph (n : ℕ) : SimpleGraph (EdgeTetrahedronVertex (pathGraph (n + 1))) :=
  edgeTetrahedronNetwork (pathGraph (n + 1))

theorem chainSilicateGraph_def (n : ℕ) :
    chainSilicateGraph n = edgeTetrahedronNetwork (pathGraph (n + 1)) := by rfl

@[simp, grind =] theorem chainSilicateGraph_adj (n : ℕ)
    (u v : EdgeTetrahedronVertex (pathGraph (n + 1))) :
    (chainSilicateGraph n).Adj u v ↔
      (edgeTetrahedronNetwork (pathGraph (n + 1))).Adj u v := Iff.rfl

/-- Explicit `DecidableRel` instance for `(chainSilicateGraph n).Adj`. -/
instance instDecidableRelChainSilicateGraphAdj (n : ℕ) :
    DecidableRel (chainSilicateGraph n).Adj :=
  fun u v ↦ decidable_of_iff' _ (chainSilicateGraph_adj n u v)

/-- The `i`-th edge `s(i.castSucc, i.succ)` in `pathGraph (n + 1)`. -/
def chainEdge (n : ℕ) (i : Fin n) : (pathGraph (n + 1)).edgeSet :=
  ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩

theorem chainEdge_def (n : ℕ) (i : Fin n) :
    chainEdge n i = ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩ := by rfl

@[simp, grind =] theorem chainEdge_coe (n : ℕ) (i : Fin n) :
    (chainEdge n i).1 = s(i.castSucc, i.succ) := by rfl

/-- Endpoint membership in `chainEdge n i`. -/
theorem mem_chainEdge_iff (n : ℕ) (i : Fin n) (w : Fin (n + 1)) :
    w ∈ (chainEdge n i).1 ↔ w = i.castSucc ∨ w = i.succ := by
  simp [chainEdge_coe, Sym2.mem_iff]

/-- The edge indexing `chainEdge n` is injective. -/
theorem chainEdge_injective (n : ℕ) : Function.Injective (chainEdge n) := by
  intro i j hij
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_inj.mp h1
  · have hv1 : i.val = j.val + 1 := congrArg Fin.val h1
    have hv2 : i.val + 1 = j.val := congrArg Fin.val h2
    omega

private lemma pathGraph_edge_min_lt {n : ℕ} {u v : Fin (n + 1)}
    (h : (pathGraph (n + 1)).Adj u v) : min u.val v.val < n := by
  have hu := u.isLt; have hv := v.isLt
  rcases pathGraph_adj.mp h with huv | hvu
  · rw [min_eq_left (by omega)]; omega
  · rw [min_eq_right (by omega)]; omega

/-- Explicit equivalence between the edge set of `pathGraph (n + 1)` and `Fin n`. -/
def edgeSet_pathGraph_equiv (n : ℕ) : (pathGraph (n + 1)).edgeSet ≃ Fin n where
  toFun e :=
    ⟨e.1.lift ⟨fun u v ↦ min u.val v.val, fun u v ↦ min_comm u.val v.val⟩, by
      rcases e with ⟨s, hs⟩
      revert hs
      refine Sym2.ind (fun u v hs ↦ ?_) s
      simpa [Sym2.lift_mk] using pathGraph_edge_min_lt hs⟩
  invFun := chainEdge n
  left_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hs' : (pathGraph (n + 1)).Adj u v := hs
      ext1
      simp only [chainEdge_coe, Sym2.lift_mk]
      rcases pathGraph_adj.mp hs' with huv | hvu
      · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
        have hu : (⟨min u.val v.val, pathGraph_edge_min_lt hs'⟩ : Fin n).castSucc = u :=
          Fin.ext hmin
        have hv : (⟨min u.val v.val, pathGraph_edge_min_lt hs'⟩ : Fin n).succ = v :=
          Fin.ext (by dsimp; rw [hmin, huv])
        rw [hu, hv]
      · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
        have hv : (⟨min u.val v.val, pathGraph_edge_min_lt hs'⟩ : Fin n).castSucc = v :=
          Fin.ext hmin
        have hu : (⟨min u.val v.val, pathGraph_edge_min_lt hs'⟩ : Fin n).succ = u :=
          Fin.ext (by dsimp; rw [hmin, hvu])
        rw [hv, hu, Sym2.eq_swap]
  right_inv i := by ext; simp [chainEdge_coe]

@[simp] theorem edgeSet_pathGraph_equiv_symm_apply (n : ℕ) (i : Fin n) :
    (edgeSet_pathGraph_equiv n).symm i = chainEdge n i := by rfl

/-- Every edge of `pathGraph (n + 1)` equals `chainEdge n i` for some `i : Fin n`. -/
theorem exists_chainEdge_eq (n : ℕ) (e : (pathGraph (n + 1)).edgeSet) :
    ∃ i : Fin n, chainEdge n i = e :=
  ⟨edgeSet_pathGraph_equiv n e, (edgeSet_pathGraph_equiv n).left_inv e⟩

/-- The `i`-th tetrahedron in `chainSilicateGraph n`, replacing `chainEdge n i`. -/
noncomputable def chainTetrahedron (n : ℕ) (i : Fin n) :
    Finset (EdgeTetrahedronVertex (pathGraph (n + 1))) :=
  tetrahedronFinset (pathGraph (n + 1)) (chainEdge n i)

theorem chainTetrahedron_def (n : ℕ) (i : Fin n) :
    chainTetrahedron n i = tetrahedronFinset (pathGraph (n + 1)) (chainEdge n i) := by rfl

/-- Membership characterization for `chainTetrahedron n i`. -/
theorem mem_chainTetrahedron (n : ℕ) (i : Fin n)
    (x : EdgeTetrahedronVertex (pathGraph (n + 1))) :
    x ∈ chainTetrahedron n i ↔
      x = .inl i.castSucc ∨ x = .inl i.succ ∨
        x = .inr (chainEdge n i, 0) ∨ x = .inr (chainEdge n i, 1) := by
  rw [chainTetrahedron_def, mem_tetrahedronFinset]
  constructor
  · rintro (⟨u, rfl, hu⟩ | ⟨b, rfl⟩)
    · rcases (mem_chainEdge_iff n i u).mp hu with rfl | rfl <;> tauto
    · fin_cases b <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨i.castSucc, rfl, (mem_chainEdge_iff n i _).mpr (Or.inl rfl)⟩
    · exact Or.inl ⟨i.succ, rfl, (mem_chainEdge_iff n i _).mpr (Or.inr rfl)⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩

private lemma inl_zero_mem_chainTetrahedron {n : ℕ} {i : Fin n} :
    (.inl 0 : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈ chainTetrahedron n i ↔ i.1 = 0 := by
  rw [mem_chainTetrahedron]
  simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff, Fin.val_zero,
    Fin.val_castSucc, Fin.val_succ]
  omega

private lemma inl_last_mem_chainTetrahedron {n : ℕ} {i : Fin n} :
    (.inl (Fin.last n) : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈ chainTetrahedron n i ↔
      i.1 + 1 = n := by
  rw [mem_chainTetrahedron]
  simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff, Fin.val_last,
    Fin.val_castSucc, Fin.val_succ]
  omega

private lemma inr_mem_chainTetrahedron {n : ℕ} {i : Fin n}
    {e : (pathGraph (n + 1)).edgeSet} {b : Fin 2} :
    (.inr (e, b) : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈ chainTetrahedron n i ↔
      e = chainEdge n i := by
  rw [mem_chainTetrahedron]
  simp only [reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
  exact ⟨by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl, by rintro rfl; fin_cases b <;> simp⟩

/-- `pathGraph (n + 1)` has `n` edges. -/
theorem card_pathGraph_edgeSet (n : ℕ) : Fintype.card (pathGraph (n + 1)).edgeSet = n :=
  (Fintype.card_congr (edgeSet_pathGraph_equiv n)).trans (Fintype.card_fin n)

/-- $CS_n$ has `3 * n + 1` vertices. -/
theorem card_chainSilicateGraph_verts (n : ℕ) :
    Fintype.card (EdgeTetrahedronVertex (pathGraph (n + 1))) = 3 * n + 1 := by
  rw [card_edgeTetrahedronVertex, Fintype.card_fin, card_pathGraph_edgeSet]
  omega

/-- $CS_n$ has `6 * n` edges. -/
theorem card_chainSilicateGraph_edgeSet (n : ℕ) :
    Fintype.card (chainSilicateGraph n).edgeSet = 6 * n := by
  rw [← Nat.card_eq_fintype_card, chainSilicateGraph_def, Nat.card_eq_fintype_card,
    card_edgeTetrahedronNetwork_edgeSet, card_pathGraph_edgeSet]

/-- $CS_n$ is connected for every `n : ℕ`. -/
theorem chainSilicateGraph_connected (n : ℕ) : (chainSilicateGraph n).Connected := by
  rw [chainSilicateGraph_def]
  exact edgeTetrahedronNetwork_connected_of_connected (pathGraph (n + 1))
    (connected_pathGraph_add_one n)

/-- Every path graph `pathGraph n` is triangle-free. -/
theorem cliqueFree_pathGraph_three (n : ℕ) : (pathGraph n).CliqueFree 3 :=
  cliqueFree_hasse_three

/-! ### 2. The Base Case $CS_1 \cong K_4$ -/

/-- The single-tetrahedron chain silicate `chainSilicateGraph 1` is isomorphic to
`silicateTetrahedron` ($K_4$). -/
def chainSilicateGraph_one_iso : chainSilicateGraph 1 ≃g silicateTetrahedron where
  toFun := fun
    | .inl 0 => 0 | .inl 1 => 1 | .inr (_, 0) => 2 | .inr (_, 1) => 3
  invFun := fun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr (chainEdge 1 0, 0) | 3 => .inr (chainEdge 1 0, 1)
  left_inv x := by
    rcases x with u | ⟨e, b⟩
    · fin_cases u <;> rfl
    · obtain ⟨i, rfl⟩ := exists_chainEdge_eq 1 e
      fin_cases i; fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e₁, b₁⟩ <;> rcases y with v | ⟨e₂, b₂⟩
    · fin_cases u <;> fin_cases v <;> simp [chainSilicateGraph_adj, pathGraph_adj]
    · obtain ⟨i, rfl⟩ := exists_chainEdge_eq 1 e₂
      fin_cases u <;> (fin_cases i; fin_cases b₂ <;> simp [chainSilicateGraph_adj, chainEdge_coe])
    · obtain ⟨i, rfl⟩ := exists_chainEdge_eq 1 e₁
      fin_cases i; fin_cases b₁ <;> fin_cases v <;> simp [chainSilicateGraph_adj, chainEdge_coe]
    · obtain ⟨i, rfl⟩ := exists_chainEdge_eq 1 e₁
      obtain ⟨j, rfl⟩ := exists_chainEdge_eq 1 e₂
      fin_cases i; fin_cases j; fin_cases b₁ <;> fin_cases b₂ <;>
        simp [chainSilicateGraph_adj]

@[simp] theorem chainSilicateGraph_one_iso_symm_zero :
    chainSilicateGraph_one_iso.symm 0 = .inl 0 := by rfl

@[simp] theorem chainSilicateGraph_one_iso_symm_one :
    chainSilicateGraph_one_iso.symm 1 = .inl 1 := by rfl

@[simp] theorem chainSilicateGraph_one_iso_symm_two :
    chainSilicateGraph_one_iso.symm 2 = .inr (chainEdge 1 0, 0) := by rfl

/-- Explicit edge metric basis for $CS_1$. -/
def csOneBasis : Finset (EdgeTetrahedronVertex (pathGraph 2)) :=
  {.inl 0, .inl 1, .inr (chainEdge 1 0, 0)}

theorem csOneBasis_def :
    csOneBasis = ({.inl 0, .inl 1, .inr (chainEdge 1 0, 0)} :
      Finset (EdgeTetrahedronVertex (pathGraph 2))) := by rfl

/-- `csOneBasis` has cardinality `3`. -/
theorem card_csOneBasis : csOneBasis.card = 3 := by
  rw [csOneBasis_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- The edge metric dimension of $CS_1$ is `3`. -/
theorem edgeMetricDim_chainSilicateGraph_one : (chainSilicateGraph 1).edgeMetricDim = 3 :=
  chainSilicateGraph_one_iso.edgeMetricDim_eq.trans edgeMetricDim_silicateTetrahedron

/-- `csOneBasis` is an edge metric basis of $CS_1$. -/
theorem isEdgeMetricBasis_csOneBasis :
    (chainSilicateGraph 1).IsEdgeMetricBasis (csOneBasis : Set _) := by
  have hgen0 : silicateTetrahedron.IsEdgeMetricGenerator
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro e₁ e₂ hne; by_contra hnot; push Not at hnot
    have hmem : ∀ u : Fin 4, u ∈ ({0, 1, 2} : Set (Fin 4)) → (u ∈ e₁.1 ↔ u ∈ e₂.1) := by
      intro u hu; have hEq := hnot u (by simpa using hu)
      rw [← silicateTetrahedron.edgeEDist_eq_zero_iff (v := u) (e := e₁.1),
        ← silicateTetrahedron.edgeEDist_eq_zero_iff (v := u) (e := e₂.1), hEq]
    rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ a b => induction s₂ using Sym2.ind with | _ c d =>
      have hab : a ≠ b := (silicateTetrahedron_adj a b).mp hs₁
      have hcd : c ≠ d := (silicateTetrahedron_adj c d).mp hs₂
      have hsub : s(a, b) ≠ s(c, d) := fun h ↦ hne (Subtype.ext h)
      have h0 := hmem 0 (by simp); have h1 := hmem 1 (by simp); have h2 := hmem 2 (by simp)
      simp only [Sym2.mem_iff] at h0 h1 h2
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  have hbasis0 : silicateTetrahedron.IsEdgeMetricBasis (({0, 1, 2} : Finset (Fin 4)) : Set _) :=
    isEdgeMetricBasis_coe_finset_iff.mpr
      ⟨hgen0, by rw [edgeMetricDim_silicateTetrahedron]; decide⟩
  have himg : chainSilicateGraph_one_iso.symm '' (({0, 1, 2} : Finset (Fin 4)) : Set _) =
      (csOneBasis : Set _) := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      csOneBasis_def]
    exact ⟨by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl | rfl); exacts [⟨0, Or.inl rfl, rfl⟩,
        ⟨1, Or.inr (Or.inl rfl), rfl⟩, ⟨2, Or.inr (Or.inr rfl), rfl⟩]⟩
  rw [← himg]
  exact chainSilicateGraph_one_iso.symm.isEdgeMetricBasis_iff.mpr hbasis0

private lemma isCubicVertex_all_chainSilicateGraph_one
    (x : EdgeTetrahedronVertex (pathGraph 2)) :
    IsCubicVertex (chainSilicateGraph 1) x := by
  classical
  have hdeg : (chainSilicateGraph 1).degree x = silicateTetrahedron.degree
      (chainSilicateGraph_one_iso x) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨chainSilicateGraph_one_iso y,
          chainSilicateGraph_one_iso.map_adj_iff.mpr hy⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨chainSilicateGraph_one_iso.symm z,
          chainSilicateGraph_one_iso.map_adj_iff.mp
            (by simpa [mem_neighborSet] using hz)⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (chainSilicateGraph_one_iso.symm_apply_apply y)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (chainSilicateGraph_one_iso.apply_symm_apply z) }
  rw [isCubicVertex_iff, hdeg]
  set j := chainSilicateGraph_one_iso x
  have eN : silicateTetrahedron.neighborSet j ≃ (Finset.univ.erase j : Finset (Fin 4)) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_erase.mpr
        ⟨((silicateTetrahedron_adj j w).mp hw).symm, Finset.mem_univ w⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, (silicateTetrahedron_adj j w).mpr
        (Finset.mem_erase.mp hw).1.symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eN, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- Counterexample on $CS_1$ (`H = pathGraph 2`, an isolated edge) to the unguarded cubic-set
sufficiency criterion: `(pathGraph 2).CliqueFree 3` holds and `∅` satisfies all three cubic-set
conditions on `chainSilicateGraph 1` vacuously (all `4` vertices have degree `3`, so there are no
twin, Type I, or Type II tetrahedra), yet `∅` is not an edge metric generator of $CS_1$. -/
theorem chainSilicateGraph_one_counterexample_lemma2 :
    (pathGraph 2).CliqueFree 3 ∧
      (∀ T₁ T₂ v₀, IsTwinTetrahedron (chainSilicateGraph 1) T₁ T₂ v₀ →
        (cubicSet (chainSilicateGraph 1) ((T₁ : Set _) ∪ T₂) \ (∅ : Set _)).ncard ≤ 1) ∧
      (∀ T, IsTypeITetrahedron (chainSilicateGraph 1) T →
        2 ≤ ((∅ : Set _) ∩ cubicSet (chainSilicateGraph 1) (T : Set _)).ncard) ∧
      (∀ T, IsTypeIITetrahedron (chainSilicateGraph 1) T →
        1 ≤ ((∅ : Set _) ∩ cubicSet (chainSilicateGraph 1) (T : Set _)).ncard) ∧
      ¬ (chainSilicateGraph 1).IsEdgeMetricGenerator
        (∅ : Set (EdgeTetrahedronVertex (pathGraph 2))) := by
  have huniv : ∀ {T : Finset (EdgeTetrahedronVertex (pathGraph 2))},
      IsTetrahedron (chainSilicateGraph 1) T → T = Finset.univ := fun {T} hT ↦
    Finset.eq_univ_of_card T
      (((isTetrahedron_def _ T).mp hT).card_eq.trans (card_chainSilicateGraph_verts 1).symm)
  have hcub4 : (cubicSet (chainSilicateGraph 1)
      ((Finset.univ : Finset (EdgeTetrahedronVertex (pathGraph 2))) : Set _)).ncard = 4 := by
    have heq : cubicSet (chainSilicateGraph 1)
        ((Finset.univ : Finset (EdgeTetrahedronVertex (pathGraph 2))) : Set _) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦
        (mem_cubicSet _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_univ x),
          isCubicVertex_all_chainSilicateGraph_one x⟩
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, card_chainSilicateGraph_verts 1]
  refine ⟨cliqueFree_pathGraph_three 2, ?_, ?_, ?_, ?_⟩
  · intro T₁ T₂ v₀ hTwin
    obtain ⟨hT1, hT2, hInter⟩ := (isTwinTetrahedron_def _ T₁ T₂ v₀).mp hTwin
    rw [huniv hT1, huniv hT2, Finset.coe_univ, Set.inter_self] at hInter
    have h1 : (Set.univ : Set (EdgeTetrahedronVertex (pathGraph 2))).ncard = 1 := by
      rw [hInter, Set.ncard_singleton]
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_chainSilicateGraph_verts 1] at h1
    omega
  · intro T hT
    obtain ⟨hT1, hc3⟩ := (isTypeITetrahedron_def _ T).mp hT
    rw [huniv hT1, hcub4] at hc3; omega
  · intro T hT
    obtain ⟨hT1, hc2⟩ := (isTypeIITetrahedron_def _ T).mp hT
    rw [huniv hT1, hcub4] at hc2; omega
  · intro hgen
    have hle := edgeMetricDim_le_of_isEdgeMetricGenerator (S := ∅) (by simpa using hgen)
    rw [edgeMetricDim_chainSilicateGraph_one, Finset.card_empty] at hle
    omega

/-! ### 3. Path Degrees, Tetrahedron Types, and Twin-Tetrahedron Lower Bounds -/

/-- Endpoint `0` has degree `1` in `pathGraph (n + 1)` whenever `1 ≤ n`. -/
theorem degree_zero_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph (n + 1)).degree 0 = 1 := by
  have hnf : (pathGraph (n + 1)).neighborFinset 0 = {⟨1, by omega⟩} := by
    ext v; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    simp only [Fin.val_zero, zero_add]; omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- Endpoint `Fin.last n` has degree `1` in `pathGraph (n + 1)` whenever `1 ≤ n`. -/
theorem degree_last_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph (n + 1)).degree (Fin.last n) = 1 := by
  have hnf : (pathGraph (n + 1)).neighborFinset (Fin.last n) = {⟨n - 1, by omega⟩} := by
    ext v; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    simp only [Fin.val_last]; omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- Interior vertices `0 < u.val < n` have degree at least `2` in `pathGraph (n + 1)`. -/
theorem two_le_degree_pathGraph {n : ℕ} {u : Fin (n + 1)} (hu0 : 0 < u.val) (hun : u.val < n) :
    2 ≤ (pathGraph (n + 1)).degree u := by
  have hne : (⟨u.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨u.val + 1, by omega⟩ := by
    intro h; have h' := congrArg Fin.val h; simp at h'
  have hsub : ({⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} : Finset (Fin (n + 1))) ⊆
      (pathGraph (n + 1)).neighborFinset u := by
    intro v hv; rw [mem_neighborFinset, pathGraph_adj]
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · right; simp; omega
    · rw [Finset.mem_singleton.mp hv']; left; simp
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hne, card_neighborFinset_eq_degree] at hcard

/-- A base vertex `.inl u` of `edgeTetrahedronNetwork (pathGraph (n + 1))` (`1 ≤ n`) is cubic iff
`u = 0` or `u = Fin.last n`. -/
theorem isCubicVertex_inl_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1)) :
    IsCubicVertex (edgeTetrahedronNetwork (pathGraph (n + 1))) (.inl u) ↔
      u = 0 ∨ u = Fin.last n := by
  rw [isCubicVertex_inl_edgeTetrahedronNetwork_iff]
  constructor
  · intro hd
    by_cases hu0 : u.val = 0
    · exact Or.inl (Fin.ext hu0)
    · by_cases hun : u.val = n
      · exact Or.inr (Fin.ext hun)
      · have := two_le_degree_pathGraph (by omega : 0 < u.val) (by omega : u.val < n); omega
  · rintro (rfl | rfl)
    · exact degree_zero_pathGraph hn
    · exact degree_last_pathGraph hn

/-- For `2 ≤ n`, the end tetrahedron `chainTetrahedron n i` (`i.val = 0` or `i.val = n - 1`) is
Type I in `edgeTetrahedronNetwork (pathGraph (n + 1))`. -/
theorem isTypeITetrahedron_chainTetrahedron {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val = 0 ∨ i.val = n - 1) :
    IsTypeITetrahedron (edgeTetrahedronNetwork (pathGraph (n + 1))) (chainTetrahedron n i) := by
  rw [isTypeITetrahedron_def]
  refine ⟨isTetrahedron_tetrahedronFinset (pathGraph (n + 1)) (chainEdge n i), ?_⟩
  rcases hi with h0 | hn1
  · have hC : cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        (chainTetrahedron n i : Set _) =
        {.inl 0, .inr (chainEdge n i, 0), .inr (chainEdge n i, 1)} := by
      ext x; rw [mem_cubicSet, Finset.mem_coe, mem_chainTetrahedron]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hc : i.castSucc = 0 := Fin.ext h0
      have hs0 : i.succ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
      have hsL : i.succ ≠ Fin.last n := fun h ↦ by
        have := congrArg Fin.val h; simp [h0] at this; omega
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hxc⟩
        · exact Or.inl (congrArg Sum.inl hc)
        · rw [isCubicVertex_inl_pathGraph_iff (by omega)] at hxc; exact absurd hxc (by tauto)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl (congrArg Sum.inl hc.symm),
            (isCubicVertex_inl_pathGraph_iff (by omega) 0).mpr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
    rw [hC, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  · have hC : cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        (chainTetrahedron n i : Set _) =
        {.inl (Fin.last n), .inr (chainEdge n i, 0), .inr (chainEdge n i, 1)} := by
      ext x; rw [mem_cubicSet, Finset.mem_coe, mem_chainTetrahedron]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hs : i.succ = Fin.last n := Fin.ext (by simp [hn1]; omega)
      have hc0 : i.castSucc ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp [hn1] at this; omega
      have hcL : i.castSucc ≠ Fin.last n := fun h ↦ by
        have := congrArg Fin.val h; simp [hn1] at this; omega
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hxc⟩
        · rw [isCubicVertex_inl_pathGraph_iff (by omega)] at hxc; exact absurd hxc (by tauto)
        · exact Or.inl (congrArg Sum.inl hs)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl (congrArg Sum.inl hs.symm)),
            (isCubicVertex_inl_pathGraph_iff (by omega) (Fin.last n)).mpr (Or.inr rfl)⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
    rw [hC, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]

/-- For `2 ≤ n`, an interior tetrahedron `chainTetrahedron n i` (`0 < i.val < n - 1`) is Type II
in `edgeTetrahedronNetwork (pathGraph (n + 1))`. -/
theorem isTypeIITetrahedron_chainTetrahedron {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi0 : 0 < i.val) (hin : i.val < n - 1) :
    IsTypeIITetrahedron (edgeTetrahedronNetwork (pathGraph (n + 1))) (chainTetrahedron n i) := by
  rw [isTypeIITetrahedron_def]
  refine ⟨isTetrahedron_tetrahedronFinset (pathGraph (n + 1)) (chainEdge n i), ?_⟩
  have hC : cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1))) (chainTetrahedron n i : Set _) =
      {.inr (chainEdge n i, 0), .inr (chainEdge n i, 1)} := by
    ext x; rw [mem_cubicSet, Finset.mem_coe, mem_chainTetrahedron]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hc0 : i.castSucc ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hcL : i.castSucc ≠ Fin.last n := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hs0 : i.succ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
    have hsL : i.succ ≠ Fin.last n := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxc⟩
      · rw [isCubicVertex_inl_pathGraph_iff (by omega)] at hxc; exact absurd hxc (by tauto)
      · rw [isCubicVertex_inl_pathGraph_iff (by omega)] at hxc; exact absurd hxc (by tauto)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
  rw [hC, Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

private noncomputable def chainPairCubicFinset (n : ℕ) (k : Fin (n / 2)) :
    Finset (EdgeTetrahedronVertex (pathGraph (n + 1))) := by
  classical
  exact (chainTetrahedron n ⟨2 * k.1, by omega⟩ ∪
    chainTetrahedron n ⟨2 * k.1 + 1, by omega⟩).filter
    (fun x ↦ IsCubicVertex (edgeTetrahedronNetwork (pathGraph (n + 1))) x)

private lemma mem_chainPairCubicFinset {n : ℕ} {k : Fin (n / 2)}
    {x : EdgeTetrahedronVertex (pathGraph (n + 1))} :
    x ∈ chainPairCubicFinset n k ↔
      (x ∈ chainTetrahedron n ⟨2 * k.1, by omega⟩ ∨
        x ∈ chainTetrahedron n ⟨2 * k.1 + 1, by omega⟩) ∧
      IsCubicVertex (edgeTetrahedronNetwork (pathGraph (n + 1))) x := by
  classical
  simp [chainPairCubicFinset]

private lemma coe_chainPairCubicFinset {n : ℕ} (k : Fin (n / 2)) :
    (chainPairCubicFinset n k : Set _) =
      cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        ((chainTetrahedron n ⟨2 * k.1, by omega⟩ : Set _) ∪
          chainTetrahedron n ⟨2 * k.1 + 1, by omega⟩) := by
  ext x; simp [mem_chainPairCubicFinset, mem_cubicSet]

private lemma isTwinTetrahedron_chainPair {n : ℕ} (k : Fin (n / 2)) :
    IsTwinTetrahedron (edgeTetrahedronNetwork (pathGraph (n + 1)))
      (chainTetrahedron n ⟨2 * k.1, by omega⟩) (chainTetrahedron n ⟨2 * k.1 + 1, by omega⟩)
      (.inl ⟨2 * k.1 + 1, by omega⟩) := by
  refine isTwinTetrahedron_of_adjacent_edges (pathGraph (n + 1)) ?_ ?_ ?_
  · intro h; have h' := congrArg Fin.val (chainEdge_injective n h); dsimp at h'; omega
  · rw [mem_chainEdge_iff]; right; rfl
  · rw [mem_chainEdge_iff]; left; rfl

private lemma card_chainPairCubicFinset_ge {n : ℕ} (hn : 2 ≤ n) (k : Fin (n / 2)) :
    4 + (if k.1 = 0 then 1 else 0) + (if 2 * k.1 + 2 = n then 1 else 0) ≤
      (chainPairCubicFinset n k).card := by
  classical
  let i : Fin n := ⟨2 * k.1, by omega⟩
  let j : Fin n := ⟨2 * k.1 + 1, by omega⟩
  have heij : chainEdge n i ≠ chainEdge n j := fun h ↦ by
    have h' := congrArg Fin.val (chainEdge_injective n h); dsimp [i, j] at h'; omega
  let base : Finset (EdgeTetrahedronVertex (pathGraph (n + 1))) :=
    {.inr (chainEdge n i, 0), .inr (chainEdge n i, 1),
     .inr (chainEdge n j, 0), .inr (chainEdge n j, 1)}
  have hbase_card : base.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [heij]),
      Finset.card_insert_of_notMem (by simp [heij]), Finset.card_pair (by simp)]
  have hbase_sub : base ⊆ chainPairCubicFinset n k := by
    intro x hx; rw [mem_chainPairCubicFinset]
    simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [i, j, inr_mem_chainTetrahedron],
        isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩
  have h0_mem : k.1 = 0 → (.inl 0 : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈
      chainPairCubicFinset n k := fun hk0 ↦ mem_chainPairCubicFinset.mpr
    ⟨Or.inl (inl_zero_mem_chainTetrahedron.mpr (by simp [hk0])),
      (isCubicVertex_inl_pathGraph_iff (by omega) 0).mpr (Or.inl rfl)⟩
  have hL_mem : 2 * k.1 + 2 = n → (.inl (Fin.last n) :
      EdgeTetrahedronVertex (pathGraph (n + 1))) ∈ chainPairCubicFinset n k :=
    fun hkn ↦ mem_chainPairCubicFinset.mpr
      ⟨Or.inr (inl_last_mem_chainTetrahedron.mpr (by simp [hkn])),
        (isCubicVertex_inl_pathGraph_iff (by omega) (Fin.last n)).mpr (Or.inr rfl)⟩
  by_cases hk0 : k.1 = 0 <;> by_cases hkn : 2 * k.1 + 2 = n
  · rw [ite_eq_left hk0, ite_eq_left hkn]
    have hsub : insert (.inl (Fin.last n)) (insert (.inl 0) base) ⊆ chainPairCubicFinset n k :=
      fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hL_mem hkn) fun hx' ↦
        (Finset.mem_insert.mp hx').elim (fun h ↦ h ▸ h0_mem hk0) (fun h ↦ hbase_sub h)
    have h0L : (.inl (Fin.last n) : EdgeTetrahedronVertex (pathGraph (n + 1))) ∉
        insert (.inl 0) base := by simp [base, Fin.ext_iff]; omega
    have hc : (insert (.inl (Fin.last n)) (insert (.inl 0) base)).card = 6 := by
      rw [Finset.card_insert_of_notMem h0L, Finset.card_insert_of_notMem (by simp [base]),
        hbase_card]
    have hle := Finset.card_le_card hsub; omega
  · rw [ite_eq_left hk0, ite_eq_right hkn]
    have hsub : insert (.inl 0) base ⊆ chainPairCubicFinset n k := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ h0_mem hk0) (fun h ↦ hbase_sub h)
    have hc : (insert (.inl 0) base).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [base]), hbase_card]
    have hle := Finset.card_le_card hsub; omega
  · rw [ite_eq_right hk0, ite_eq_left hkn]
    have hsub : insert (.inl (Fin.last n)) base ⊆ chainPairCubicFinset n k := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hL_mem hkn) (fun h ↦ hbase_sub h)
    have hc : (insert (.inl (Fin.last n)) base).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [base]), hbase_card]
    have hle := Finset.card_le_card hsub; omega
  · rw [ite_eq_right hk0, ite_eq_right hkn]
    have hle := Finset.card_le_card hbase_sub; omega

private lemma pairwiseDisjoint_chainPairCubicFinset {n : ℕ} (hn : 2 ≤ n) :
    Pairwise fun k₁ k₂ : Fin (n / 2) ↦
      Disjoint (chainPairCubicFinset n k₁) (chainPairCubicFinset n k₂) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [mem_chainPairCubicFinset] at hx1 hx2
  rcases x with u | ⟨e, b⟩
  · rcases (isCubicVertex_inl_pathGraph_iff (by omega) u).mp hx1.2 with rfl | rfl
    · simp only [inl_zero_mem_chainTetrahedron] at hx1 hx2
      exact hne (Fin.ext (by omega))
    · simp only [inl_last_mem_chainTetrahedron] at hx1 hx2
      exact hne (Fin.ext (by omega))
  · simp only [inr_mem_chainTetrahedron] at hx1 hx2
    rcases hx1.1 with rfl | rfl <;> rcases hx2.1 with he | he <;>
      have h' := congrArg Fin.val (chainEdge_injective n he) <;> dsimp at h' <;> omega

private lemma card_inter_chainPairCubicFinset {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (pathGraph (n + 1)))}
    (hS : (edgeTetrahedronNetwork (pathGraph (n + 1))).IsEdgeMetricGenerator (S : Set _))
    (k : Fin (n / 2)) :
    3 + (if k.1 = 0 then 1 else 0) + (if 2 * k.1 + 2 = n then 1 else 0) ≤
      (S ∩ chainPairCubicFinset n k).card := by
  have hnc := ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron (isTwinTetrahedron_chainPair k) hS
  rw [← coe_chainPairCubicFinset k, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hnc
  have hadd := Finset.card_sdiff_add_card_inter (chainPairCubicFinset n k) S
  rw [Finset.inter_comm] at hadd
  have hge := card_chainPairCubicFinset_ge hn k
  omega

private lemma sum_chainPairCubicFinset_le {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (pathGraph (n + 1)))}
    (hS : (edgeTetrahedronNetwork (pathGraph (n + 1))).IsEdgeMetricGenerator (S : Set _)) :
    3 * (n / 2) + 1 + (if Even n then 1 else 0) ≤
      (Finset.univ.biUnion fun k : Fin (n / 2) ↦ S ∩ chainPairCubicFinset n k).card := by
  have hdisj : Pairwise fun k₁ k₂ : Fin (n / 2) ↦
      Disjoint (S ∩ chainPairCubicFinset n k₁) (S ∩ chainPairCubicFinset n k₂) :=
    fun _ _ hne ↦ (pairwiseDisjoint_chainPairCubicFinset hn hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [Finset.card_biUnion (fun _ _ _ _ h ↦ hdisj h)]
  have hlb : ∑ k : Fin (n / 2),
      (3 + (if k.1 = 0 then 1 else 0) + (if 2 * k.1 + 2 = n then 1 else 0)) ≤
      ∑ k : Fin (n / 2), (S ∩ chainPairCubicFinset n k).card :=
    Finset.sum_le_sum fun k _ ↦ card_inter_chainPairCubicFinset hn hS k
  let k0 : Fin (n / 2) := ⟨0, by omega⟩
  have hk0 : (fun k : Fin (n / 2) ↦ (if k.1 = 0 then 1 else 0)) =
      fun k ↦ if k = k0 then 1 else 0 := by ext k; simp [k0, Fin.ext_iff]
  by_cases hev : Even n
  · obtain ⟨m, rfl⟩ := hev
    let kL : Fin ((m + m) / 2) := ⟨m - 1, by omega⟩
    have hkL : (fun k : Fin ((m + m) / 2) ↦ (if 2 * k.1 + 2 = m + m then 1 else 0)) =
        fun k ↦ if k = kL then 1 else 0 := by
      ext k; have : 2 * k.1 + 2 = m + m ↔ k = kL := by rw [Fin.ext_iff]; dsimp [kL]; omega
      simp [this]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hk0, hkL, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlb
    have hev' : Even (m + m) := ⟨m, rfl⟩
    simp only [hev', ↓reduceIte]; omega
  · have hkL : ∀ k : Fin (n / 2), (if 2 * k.1 + 2 = n then 1 else 0) = 0 := fun k ↦ by
      split_ifs with h <;> [exact absurd ⟨k.1 + 1, by omega⟩ hev; rfl]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hk0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkL, add_zero] at hlb
    simp only [hev, ↓reduceIte]; omega

private lemma chainSilicateGraph_even_lower_bound {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (pathGraph (n + 1)))}
    (hS : (chainSilicateGraph n).IsEdgeMetricGenerator (S : Set _)) :
    3 * n / 2 + 2 ≤ S.card := by
  rw [chainSilicateGraph_def] at hS
  have hsum := sum_chainPairCubicFinset_le hn hS
  have hle : (Finset.univ.biUnion fun k : Fin (n / 2) ↦ S ∩ chainPairCubicFinset n k).card ≤
      S.card := Finset.card_le_card fun x hx ↦ by
    obtain ⟨_, _, hxk⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxk).1
  simp only [heven, ↓reduceIte] at hsum
  obtain ⟨m, rfl⟩ := heven; omega

private noncomputable def chainLastCubicFinset (n : ℕ) (hn : 1 ≤ n) :
    Finset (EdgeTetrahedronVertex (pathGraph (n + 1))) := by
  classical
  exact (chainTetrahedron n ⟨n - 1, by omega⟩).filter
    (fun x ↦ IsCubicVertex (edgeTetrahedronNetwork (pathGraph (n + 1))) x)

private lemma mem_chainLastCubicFinset {n : ℕ} {hn : 1 ≤ n}
    {x : EdgeTetrahedronVertex (pathGraph (n + 1))} :
    x ∈ chainLastCubicFinset n hn ↔
      x ∈ chainTetrahedron n ⟨n - 1, by omega⟩ ∧
        IsCubicVertex (edgeTetrahedronNetwork (pathGraph (n + 1))) x := by
  classical
  simp [chainLastCubicFinset]

private lemma chainSilicateGraph_odd_lower_bound {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (pathGraph (n + 1)))}
    (hS : (chainSilicateGraph n).IsEdgeMetricGenerator (S : Set _)) :
    3 * (n + 1) / 2 ≤ S.card := by
  rw [chainSilicateGraph_def] at hS
  obtain ⟨m, rfl⟩ := hodd
  have hdisj_last : Disjoint
      (Finset.univ.biUnion fun k : Fin ((2 * m + 1) / 2) ↦
        S ∩ chainPairCubicFinset (2 * m + 1) k)
      (S ∩ chainLastCubicFinset (2 * m + 1) (by omega)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx1
    have hxP := mem_chainPairCubicFinset.mp (Finset.mem_inter.mp hxk).2
    have hxL := mem_chainLastCubicFinset.mp (Finset.mem_inter.mp hx2).2
    rcases x with u | ⟨e, b⟩
    · rcases (isCubicVertex_inl_pathGraph_iff (by omega) u).mp hxP.2 with rfl | rfl
      · rw [inl_zero_mem_chainTetrahedron] at hxL; dsimp at hxL; omega
      · simp only [inl_last_mem_chainTetrahedron] at hxP; omega
    · rw [inr_mem_chainTetrahedron] at hxL; simp only [inr_mem_chainTetrahedron] at hxP
      rcases hxP.1 with he | he <;>
        have h' := congrArg Fin.val (chainEdge_injective _ (hxL.1.symm.trans he)) <;>
        dsimp at h' <;> omega
  have hsub : (Finset.univ.biUnion fun k : Fin ((2 * m + 1) / 2) ↦
        S ∩ chainPairCubicFinset (2 * m + 1) k) ∪
      (S ∩ chainLastCubicFinset (2 * m + 1) (by omega)) ⊆ S := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨_, _, hxk⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hxk).1
    · exact (Finset.mem_inter.mp h).1
  have hsum := sum_chainPairCubicFinset_le (n := 2 * m + 1) (by omega) hS
  have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  simp only [hne, ↓reduceIte] at hsum
  have htypeI := isTypeITetrahedron_chainTetrahedron (n := 2 * m + 1) (by omega)
    (i := ⟨2 * m + 1 - 1, by omega⟩) (Or.inr rfl)
  have hlast := two_le_ncard_inter_cubicSet_of_isTypeITetrahedron htypeI hS
  have hcoe : (chainLastCubicFinset (2 * m + 1) (by omega) : Set _) =
      cubicSet (edgeTetrahedronNetwork (pathGraph (2 * m + 1 + 1)))
        (chainTetrahedron (2 * m + 1) ⟨2 * m + 1 - 1, by omega⟩ : Set _) := by
    ext x; simp [mem_chainLastCubicFinset, mem_cubicSet]
  rw [← hcoe, ← Finset.coe_inter, Set.ncard_coe_finset] at hlast
  have htot := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj_last] at htot
  omega

/-! ### 4. Explicit Resolving Witnesses for $CS_2$ and $CS_n$ ($n \ge 3$) -/

/-- Explicit 5-vertex edge metric basis for $CS_2$. -/
def csTwoBasis : Finset (EdgeTetrahedronVertex (pathGraph 3)) :=
  {.inl 0, .inr (chainEdge 2 0, 0), .inr (chainEdge 2 0, 1),
   .inl 2, .inr (chainEdge 2 1, 0)}

theorem csTwoBasis_def :
    csTwoBasis = ({.inl 0, .inr (chainEdge 2 0, 0), .inr (chainEdge 2 0, 1),
      .inl 2, .inr (chainEdge 2 1, 0)} : Finset (EdgeTetrahedronVertex (pathGraph 3))) := by
  rfl

/-- `csTwoBasis` has cardinality `5`. -/
theorem card_csTwoBasis : csTwoBasis.card = 5 := by
  have h01 : chainEdge 2 0 ≠ chainEdge 2 1 := fun h ↦ by
    have h' := congrArg Fin.val (chainEdge_injective 2 h); dsimp at h'; omega
  rw [csTwoBasis_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [h01]), Finset.card_insert_of_notMem (by simp [h01]),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma pathGraph_has_adjacent_edge {n : ℕ} (hn : 2 ≤ n) (e : (pathGraph (n + 1)).edgeSet) :
    ∃ e' : (pathGraph (n + 1)).edgeSet, e' ≠ e ∧ ∃ w : Fin (n + 1), w ∈ e.1 ∧ w ∈ e'.1 := by
  obtain ⟨i, rfl⟩ := exists_chainEdge_eq n e
  by_cases hi : i.1 + 1 < n
  · refine ⟨chainEdge n ⟨i.1 + 1, hi⟩, ?_, i.succ, ?_, ?_⟩
    · intro h; have h' := congrArg Fin.val (chainEdge_injective n h); dsimp at h'; omega
    · rw [mem_chainEdge_iff]; exact Or.inr rfl
    · rw [mem_chainEdge_iff]; exact Or.inl rfl
  · refine ⟨chainEdge n ⟨i.1 - 1, by omega⟩, ?_, i.castSucc, ?_, ?_⟩
    · intro h; have h' := congrArg Fin.val (chainEdge_injective n h); dsimp at h'; omega
    · rw [mem_chainEdge_iff]; exact Or.inl rfl
    · rw [mem_chainEdge_iff]; right; apply Fin.ext; simp; omega

private lemma isEdgeMetricGenerator_csTwoBasis :
    (chainSilicateGraph 2).IsEdgeMetricGenerator (csTwoBasis : Set _) := by
  rw [chainSilicateGraph_def]
  refine isEdgeMetricGenerator_of_cubic_conditions (cliqueFree_pathGraph_three 3)
    (pathGraph_has_adjacent_edge (by omega)) ?_ ?_ ?_
  · intro T₁ T₂ v₀ hTwin
    have hfin : (cubicSet (edgeTetrahedronNetwork (pathGraph 3)) ((T₁ : Set _) ∪ T₂) \
        (csTwoBasis : Set _)).Finite :=
      ((T₁ : Set _) ∪ T₂).toFinite.subset fun _ hx ↦ ((mem_cubicSet _).mp hx.1).1
    have huniq : ∀ z ∈ cubicSet (edgeTetrahedronNetwork (pathGraph 3)) ((T₁ : Set _) ∪ T₂) \
        (csTwoBasis : Set _), z = .inr (chainEdge 2 1, 1) := by
      intro z hz; have hzc := ((mem_cubicSet _).mp hz.1).2
      rcases z with u | ⟨e, b⟩
      · rw [isCubicVertex_inl_pathGraph_iff (by omega) u] at hzc
        exfalso; apply hz.2; rw [Finset.mem_coe, csTwoBasis_def]
        rcases hzc with rfl | rfl <;> simp
      · obtain ⟨i, rfl⟩ := exists_chainEdge_eq 2 e
        fin_cases i <;> fin_cases b <;>
          first | rfl | (exfalso; apply hz.2; rw [Finset.mem_coe, csTwoBasis_def]; simp)
    exact (Set.ncard_le_one hfin).mpr fun x hx y hy ↦ (huniq x hx).trans (huniq y hy).symm
  · intro T hT
    obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
      ((cliqueFree_pathGraph_three 3).mono (by decide)) ((isTypeITetrahedron_def _ _).mp hT).1
    obtain ⟨i, rfl⟩ := exists_chainEdge_eq 2 e
    let G := edgeTetrahedronNetwork (pathGraph 3)
    have hpair : ∀ (u : Fin 3) (j : Fin 2),
        (u = 0 ∧ j = 0) ∨ (u = 2 ∧ j = 1) →
        2 ≤ ((csTwoBasis : Set _) ∩ cubicSet G (chainTetrahedron 2 j : Set _)).ncard := by
      intro u j huj
      have hsub : ({.inl u, .inr (chainEdge 2 j, 0)} :
          Set (EdgeTetrahedronVertex (pathGraph 3))) ⊆
          (csTwoBasis : Set _) ∩ cubicSet G (chainTetrahedron 2 j : Set _) := by
        rintro x (rfl | rfl)
        · rcases huj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by rw [Finset.mem_coe, csTwoBasis_def]; simp, (mem_cubicSet G).mpr
              ⟨(mem_chainTetrahedron 2 _ _).mpr (by tauto),
                (isCubicVertex_inl_pathGraph_iff (by omega) _).mpr (by tauto)⟩⟩
        · rcases huj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by rw [Finset.mem_coe, csTwoBasis_def]; simp, (mem_cubicSet G).mpr
              ⟨(mem_chainTetrahedron 2 _ _).mpr (Or.inr (Or.inr (Or.inl rfl))),
                isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩⟩
      have hc := Set.ncard_le_ncard hsub
        ((chainTetrahedron 2 j).finite_toSet.subset fun _ hx ↦ ((mem_cubicSet G).mp hx.2).1)
      rwa [Set.ncard_pair (by simp)] at hc
    fin_cases i
    · exact hpair 0 0 (Or.inl ⟨rfl, rfl⟩)
    · exact hpair 2 1 (Or.inr ⟨rfl, rfl⟩)
  · intro T hT
    obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
      ((cliqueFree_pathGraph_three 3).mono (by decide)) ((isTypeIITetrahedron_def _ _).mp hT).1
    obtain ⟨i, rfl⟩ := exists_chainEdge_eq 2 e
    exfalso
    have hc2 := ((isTypeIITetrahedron_def _ _).mp hT).2
    have hI : i.val = 0 ∨ i.val = 2 - 1 := by fin_cases i <;> simp
    have hc3 := ((isTypeITetrahedron_def _ _).mp
      (isTypeITetrahedron_chainTetrahedron (n := 2) (by omega) hI)).2
    have heq : (2 : ℕ) = 3 := by convert hc2.symm.trans hc3
    omega

/-- Edge metric dimension of $CS_2$ is `5`. -/
theorem edgeMetricDim_chainSilicateGraph_two : (chainSilicateGraph 2).edgeMetricDim = 5 := by
  apply le_antisymm
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator isEdgeMetricGenerator_csTwoBasis).trans_eq
      card_csTwoBasis
  · obtain ⟨S, hcard, hS⟩ := (chainSilicateGraph 2).exists_finset_card_eq_edgeMetricDim
    rw [← hcard]; exact chainSilicateGraph_even_lower_bound (by decide) (by omega) hS

/-- `csTwoBasis` is an edge metric basis of $CS_2$. -/
theorem isEdgeMetricBasis_csTwoBasis :
    (chainSilicateGraph 2).IsEdgeMetricBasis (csTwoBasis : Set _) :=
  isEdgeMetricBasis_coe_finset_iff.mpr
    ⟨isEdgeMetricGenerator_csTwoBasis,
      card_csTwoBasis.trans edgeMetricDim_chainSilicateGraph_two.symm⟩

/-- Predicate selecting interior even-indexed tetrahedra `i` (`2 ≤ i.1 ≤ n - 3`) that keep only
one private degree-3 vertex in `chainBasis n`. -/
def dropSecondCubic (n : ℕ) (i : Fin n) : Prop :=
  Even i.1 ∧ 2 ≤ i.1 ∧ i.1 ≤ n - 3

/-- Explicit `Decidable` instance for `dropSecondCubic n i`. -/
instance instDecidableDropSecondCubic (n : ℕ) (i : Fin n) : Decidable (dropSecondCubic n i) :=
  inferInstanceAs (Decidable (Even i.1 ∧ 2 ≤ i.1 ∧ i.1 ≤ n - 3))

/-- Explicit edge metric basis for $CS_n$ (`3 ≤ n`), consisting purely of degree-3 private
vertices `.inr (chainEdge n i, b)` (taking both `b = 0, 1` except dropping `b = 1` when `i.1`
is even and `2 ≤ i.1 ≤ n - 3`). -/
def chainBasis (n : ℕ) : Finset (EdgeTetrahedronVertex (pathGraph (n + 1))) :=
  (Finset.univ.image fun i : Fin n ↦ .inr (chainEdge n i, 0)) ∪
    ((Finset.univ.filter fun i : Fin n ↦ ¬ dropSecondCubic n i).image
      fun i : Fin n ↦ .inr (chainEdge n i, 1))

theorem chainBasis_def (n : ℕ) :
    chainBasis n = (Finset.univ.image fun i : Fin n ↦ .inr (chainEdge n i, 0)) ∪
      ((Finset.univ.filter fun i : Fin n ↦ ¬ dropSecondCubic n i).image
        fun i : Fin n ↦ .inr (chainEdge n i, 1)) := by rfl

/-- Characterization of private vertices `.inr (chainEdge n i, b)` belonging to `chainBasis n`. -/
theorem mem_chainBasis_inr (n : ℕ) (i : Fin n) (b : Fin 2) :
    (.inr (chainEdge n i, b) : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈ chainBasis n ↔
      b = 0 ∨ (b = 1 ∧ ¬ dropSecondCubic n i) := by
  rw [chainBasis_def, Finset.mem_union]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq,
    Finset.mem_filter]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hj', rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, (chainEdge_injective n hj') ▸ hj⟩
  · rintro (rfl | ⟨rfl, hi⟩)
    · exact Or.inl ⟨i, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, rfl, rfl⟩

/-- For `3 ≤ n`, `chainBasis n` has cardinality `2 * n - (n - 3) / 2`. -/
theorem card_chainBasis {n : ℕ} (hn : 3 ≤ n) :
    (chainBasis n).card = 2 * n - (n - 3) / 2 := by
  let A := (Finset.univ.image fun i : Fin n ↦
    (.inr (chainEdge n i, 0) : EdgeTetrahedronVertex (pathGraph (n + 1))))
  let B := ((Finset.univ.filter fun i : Fin n ↦ ¬ dropSecondCubic n i).image
    fun i : Fin n ↦ (.inr (chainEdge n i, 1) : EdgeTetrahedronVertex (pathGraph (n + 1))))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨_, _, hj⟩ := Finset.mem_image.mp hxB
    exact absurd (Prod.mk.inj (Sum.inr.inj hj)).2 (by decide)
  have hinj : ∀ b : Fin 2, Function.Injective fun i : Fin n ↦
      (.inr (chainEdge n i, b) : EdgeTetrahedronVertex (pathGraph (n + 1))) := fun b i j h ↦
    chainEdge_injective n (Prod.mk.inj (Sum.inr.inj h)).1
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ (hinj 0), Finset.card_univ, Fintype.card_fin]
  have hB : B.card = (Finset.univ.filter fun i : Fin n ↦ ¬ dropSecondCubic n i).card :=
    Finset.card_image_of_injective _ (hinj 1)
  have eqv : {i : Fin n // dropSecondCubic n i} ≃ Fin ((n - 3) / 2) :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1 / 2 - 1, by rcases hi with ⟨⟨m, hm⟩, h2, hle⟩; omega⟩
      invFun := fun k ↦
        have hk := k.isLt
        ⟨⟨2 * (k.1 + 1), by omega⟩, ⟨⟨k.1 + 1, by dsimp; omega⟩,
          by dsimp; omega, by dsimp; omega⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ by ext; rcases hi with ⟨⟨m, hm⟩, h2, _⟩; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  have hdrop : (Finset.univ.filter (dropSecondCubic n)).card = (n - 3) / 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr (Equiv.trans
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } eqv), Fintype.card_fin]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ ¬ dropSecondCubic n i) =
      Finset.univ \ Finset.univ.filter (dropSecondCubic n) := by ext i; simp
  have hcomp : B.card = n - (n - 3) / 2 := by
    rw [hB, hfilt, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, hdrop]
  rw [chainBasis_def, Finset.card_union_of_disjoint hdisj, hA, hcomp]; omega

private lemma isEdgeMetricGenerator_chainBasis {n : ℕ} (hn : 3 ≤ n) :
    (chainSilicateGraph n).IsEdgeMetricGenerator (chainBasis n : Set _) := by
  rw [chainSilicateGraph_def]
  refine isEdgeMetricGenerator_of_cubic_conditions (cliqueFree_pathGraph_three (n + 1))
    (pathGraph_has_adjacent_edge (by omega)) ?_ ?_ ?_
  · intro T₁ T₂ v₀ hTwin
    have hfin : (cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1))) ((T₁ : Set _) ∪ T₂) \
        (chainBasis n : Set _)).Finite :=
      ((T₁ : Set _) ∪ T₂).toFinite.subset fun _ hx ↦ ((mem_cubicSet _).mp hx.1).1
    refine (Set.ncard_le_one hfin).mpr ?_
    obtain ⟨e₁, e₂, w, hne, rfl, hw1, hw2, rfl, rfl⟩ :=
      exists_adjacent_edges_of_isTwinTetrahedron
        ((cliqueFree_pathGraph_three (n + 1)).mono (by decide)) hTwin
    obtain ⟨i, rfl⟩ := exists_chainEdge_eq n e₁
    obtain ⟨j, rfl⟩ := exists_chainEdge_eq n e₂
    have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
    have hadj_ij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      rcases (mem_chainEdge_iff n i w).mp hw1 with hw_eq | hw_eq <;>
        rcases (mem_chainEdge_iff n j w).mp hw2 with h | h <;> rw [hw_eq] at h
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hij
      · exact Or.inr (by simpa using (congrArg Fin.val h).symm)
      · exact Or.inl (by simpa using congrArg Fin.val h)
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h)) hij
    suffices haux : ∀ i₀ j₀ : Fin n, i₀.1 + 1 = j₀.1 →
        (cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
          ((chainTetrahedron n i₀ : Set _) ∪ chainTetrahedron n j₀) \
          (chainBasis n : Set _)).Subsingleton by
      rcases hadj_ij with hij1 | hji1
      · exact haux i j hij1
      · rw [Set.union_comm]; exact haux j i hji1
    intro i₀ j₀ hij1 x hx y hy
    have hmem : ∀ z ∈ cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        ((chainTetrahedron n i₀ : Set _) ∪ chainTetrahedron n j₀) \ (chainBasis n : Set _),
        (i₀.1 = 0 ∧ z = .inl 0) ∨ (j₀.1 = n - 1 ∧ z = .inl (Fin.last n)) ∨
        (0 < i₀.1 ∧ j₀.1 < n - 1 ∧
          ((z = .inr (chainEdge n i₀, 1) ∧ dropSecondCubic n i₀) ∨
           (z = .inr (chainEdge n j₀, 1) ∧ dropSecondCubic n j₀))) := by
      intro z hz
      have hzc := ((mem_cubicSet _).mp hz.1).2
      have hzT := ((mem_cubicSet _).mp hz.1).1
      rcases z with u | ⟨e, b⟩
      · rcases (isCubicVertex_inl_pathGraph_iff (by omega) u).mp hzc with rfl | rfl
        · simp only [Set.mem_union, Finset.mem_coe, inl_zero_mem_chainTetrahedron] at hzT
          exact Or.inl ⟨by omega, rfl⟩
        · simp only [Set.mem_union, Finset.mem_coe, inl_last_mem_chainTetrahedron] at hzT
          exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · simp only [Set.mem_union, Finset.mem_coe, inr_mem_chainTetrahedron] at hzT
        have hnot := hz.2
        rcases hzT with rfl | rfl <;> rw [Finset.mem_coe, mem_chainBasis_inr] at hnot <;>
          fin_cases b
        · exact absurd (Or.inl rfl) hnot
        · have hd : dropSecondCubic n i₀ := by by_contra h'; exact hnot (Or.inr ⟨rfl, h'⟩)
          have ⟨_, h2, hle⟩ := hd
          exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨rfl, hd⟩⟩)
        · exact absurd (Or.inl rfl) hnot
        · have hd : dropSecondCubic n j₀ := by by_contra h'; exact hnot (Or.inr ⟨rfl, h'⟩)
          have ⟨_, h2, hle⟩ := hd
          exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨rfl, hd⟩⟩)
    rcases hmem x hx with ⟨hi0, rfl⟩ | ⟨hjL, rfl⟩ | ⟨hi_pos, hj_lt, hx3⟩ <;>
      rcases hmem y hy with ⟨hi0', rfl⟩ | ⟨hjL', rfl⟩ | ⟨hi_pos', hj_lt', hy3⟩
    · rfl
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · rcases hx3 with ⟨rfl, hdi⟩ | ⟨rfl, hdj⟩ <;> rcases hy3 with ⟨rfl, hdi'⟩ | ⟨rfl, hdj'⟩
      · rfl
      · exfalso; obtain ⟨⟨m1, hm1⟩, _⟩ := hdi; obtain ⟨⟨m2, hm2⟩, _⟩ := hdj'; omega
      · exfalso; obtain ⟨⟨m1, hm1⟩, _⟩ := hdi'; obtain ⟨⟨m2, hm2⟩, _⟩ := hdj; omega
      · rfl
  · intro T hT
    obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
      ((cliqueFree_pathGraph_three (n + 1)).mono (by decide))
      ((isTypeITetrahedron_def _ _).mp hT).1
    obtain ⟨i, rfl⟩ := exists_chainEdge_eq n e
    have hnot : ¬ dropSecondCubic n i := by
      intro hd; obtain ⟨_, h2, hle⟩ := hd
      have hII := isTypeIITetrahedron_chainTetrahedron (n := n) (i := i) (by omega)
        (by omega) (by omega)
      have h1 := ((isTypeITetrahedron_def _ _).mp hT).2
      have h2' := ((isTypeIITetrahedron_def _ _).mp hII).2
      change (cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        (chainTetrahedron n i : Set _)).ncard = 3 at h1
      change (cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        (chainTetrahedron n i : Set _)).ncard = 2 at h2'
      omega
    have hsub : ({.inr (chainEdge n i, 0), .inr (chainEdge n i, 1)} :
        Set (EdgeTetrahedronVertex (pathGraph (n + 1)))) ⊆
        (chainBasis n : Set _) ∩
          cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1))) (chainTetrahedron n i : Set _) := by
      rintro x (rfl | rfl)
      · exact ⟨by rw [Finset.mem_coe, mem_chainBasis_inr]; exact Or.inl rfl,
          (mem_cubicSet _).mpr ⟨(mem_chainTetrahedron n i _).mpr (Or.inr (Or.inr (Or.inl rfl))),
            isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩⟩
      · exact ⟨by rw [Finset.mem_coe, mem_chainBasis_inr]; exact Or.inr ⟨rfl, hnot⟩,
          (mem_cubicSet _).mpr ⟨(mem_chainTetrahedron n i _).mpr (Or.inr (Or.inr (Or.inr rfl))),
            isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩⟩
    have hcard := Set.ncard_le_ncard hsub
      ((chainTetrahedron n i).finite_toSet.subset fun _ hx ↦ ((mem_cubicSet _).mp hx.2).1)
    rwa [Set.ncard_pair (by simp)] at hcard
  · intro T hT
    obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
      ((cliqueFree_pathGraph_three (n + 1)).mono (by decide))
      ((isTypeIITetrahedron_def _ _).mp hT).1
    obtain ⟨i, rfl⟩ := exists_chainEdge_eq n e
    have hmem : (.inr (chainEdge n i, 0) : EdgeTetrahedronVertex (pathGraph (n + 1))) ∈
        (chainBasis n : Set _) ∩
          cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1))) (chainTetrahedron n i : Set _) :=
      ⟨by rw [Finset.mem_coe, mem_chainBasis_inr]; exact Or.inl rfl,
        (mem_cubicSet _).mpr ⟨(mem_chainTetrahedron n i _).mpr (Or.inr (Or.inr (Or.inl rfl))),
          isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩⟩
    have hfin : ((chainBasis n : Set _) ∩ cubicSet (edgeTetrahedronNetwork (pathGraph (n + 1)))
        (chainTetrahedron n i : Set _)).Finite :=
      (chainTetrahedron n i).finite_toSet.subset fun _ hx ↦ ((mem_cubicSet _).mp hx.2).1
    exact (Set.ncard_pos hfin).mpr ⟨_, hmem⟩

/-! ### 5. Exact Edge Metric Dimension of $CS_n$ and Concrete Evaluations -/

/-- For any even `n ≥ 2`, the edge metric dimension of the chain silicate network $CS_n$ is
`3 * n / 2 + 2`. -/
theorem edgeMetricDim_chainSilicateGraph_even {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (chainSilicateGraph n).edgeMetricDim = 3 * n / 2 + 2 := by
  by_cases hn2 : n = 2
  · subst hn2; exact edgeMetricDim_chainSilicateGraph_two
  · have hn4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    apply le_antisymm
    · have hcard : (chainBasis n).card = 3 * n / 2 + 2 := by
        rw [card_chainBasis (by omega)]; obtain ⟨m, rfl⟩ := heven; omega
      exact (edgeMetricDim_le_of_isEdgeMetricGenerator
        (isEdgeMetricGenerator_chainBasis (by omega))).trans_eq hcard
    · obtain ⟨S, hcard, hS⟩ := (chainSilicateGraph n).exists_finset_card_eq_edgeMetricDim
      rw [← hcard]; exact chainSilicateGraph_even_lower_bound heven hn hS

/-- For any odd `n : ℕ`, the edge metric dimension of the chain silicate network $CS_n$ is
`3 * (n + 1) / 2`. -/
theorem edgeMetricDim_chainSilicateGraph_odd {n : ℕ} (hodd : Odd n) :
    (chainSilicateGraph n).edgeMetricDim = 3 * (n + 1) / 2 := by
  by_cases hn1 : n = 1
  · subst hn1; exact edgeMetricDim_chainSilicateGraph_one
  · have hn3 : 3 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
    apply le_antisymm
    · have hcard : (chainBasis n).card = 3 * (n + 1) / 2 := by
        rw [card_chainBasis hn3]; obtain ⟨m, rfl⟩ := hodd; omega
      exact (edgeMetricDim_le_of_isEdgeMetricGenerator
        (isEdgeMetricGenerator_chainBasis hn3)).trans_eq hcard
    · obtain ⟨S, hcard, hS⟩ := (chainSilicateGraph n).exists_finset_card_eq_edgeMetricDim
      rw [← hcard]; exact chainSilicateGraph_odd_lower_bound hodd hn3 hS

/-- `chainBasis n` is an edge metric basis of $CS_n$ whenever `n` is even and `4 ≤ n`. -/
theorem isEdgeMetricBasis_chainBasis_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (chainSilicateGraph n).IsEdgeMetricBasis (chainBasis n : Set _) := by
  refine isEdgeMetricBasis_coe_finset_iff.mpr
    ⟨isEdgeMetricGenerator_chainBasis (by omega), ?_⟩
  rw [card_chainBasis (by omega), edgeMetricDim_chainSilicateGraph_even heven (by omega)]
  obtain ⟨m, rfl⟩ := heven; omega

/-- `chainBasis n` is an edge metric basis of $CS_n$ whenever `n` is odd and `3 ≤ n`. -/
theorem isEdgeMetricBasis_chainBasis_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (chainSilicateGraph n).IsEdgeMetricBasis (chainBasis n : Set _) := by
  refine isEdgeMetricBasis_coe_finset_iff.mpr ⟨isEdgeMetricGenerator_chainBasis hn, ?_⟩
  rw [card_chainBasis hn, edgeMetricDim_chainSilicateGraph_odd hodd]
  obtain ⟨m, rfl⟩ := hodd; omega

/-- The edge metric dimension of $CS_4$ is `8`, witnessed by `chainBasis 4`. -/
theorem edgeMetricDim_chainSilicateGraph_four : (chainSilicateGraph 4).edgeMetricDim = 8 := by
  simpa using edgeMetricDim_chainSilicateGraph_even (n := 4) (by decide) (by omega)

/-- `chainBasis 4` is an edge metric basis of $CS_4$. -/
theorem isEdgeMetricBasis_chainBasis_four :
    (chainSilicateGraph 4).IsEdgeMetricBasis (chainBasis 4 : Set _) :=
  isEdgeMetricBasis_chainBasis_even (n := 4) (by decide) (by omega)

/-- The edge metric dimension of $CS_7$ is `12`, witnessed by `chainBasis 7`. -/
theorem edgeMetricDim_chainSilicateGraph_seven : (chainSilicateGraph 7).edgeMetricDim = 12 := by
  simpa using edgeMetricDim_chainSilicateGraph_odd (n := 7) (by decide)

/-- `chainBasis 7` is an edge metric basis of $CS_7$. -/
theorem isEdgeMetricBasis_chainBasis_seven :
    (chainSilicateGraph 7).IsEdgeMetricBasis (chainBasis 7 : Set _) :=
  isEdgeMetricBasis_chainBasis_odd (n := 7) (by decide) (by omega)

/-- Non-vacuity and concrete evaluation witness for $CS_4$. -/
theorem chainSilicateGraph_four_witness :
    (chainSilicateGraph 4).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (pathGraph 5)) = 13 ∧
      Fintype.card (chainSilicateGraph 4).edgeSet = 24 ∧
      (chainSilicateGraph 4).edgeMetricDim = 8 ∧
      (chainSilicateGraph 4).IsEdgeMetricBasis (chainBasis 4 : Set _) :=
  ⟨chainSilicateGraph_connected 4, card_chainSilicateGraph_verts 4,
    card_chainSilicateGraph_edgeSet 4, edgeMetricDim_chainSilicateGraph_four,
    isEdgeMetricBasis_chainBasis_four⟩

/-- Non-vacuity and concrete evaluation witness for $CS_7$. -/
theorem chainSilicateGraph_seven_witness :
    (chainSilicateGraph 7).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (pathGraph 8)) = 22 ∧
      Fintype.card (chainSilicateGraph 7).edgeSet = 42 ∧
      (chainSilicateGraph 7).edgeMetricDim = 12 ∧
      (chainSilicateGraph 7).IsEdgeMetricBasis (chainBasis 7 : Set _) :=
  ⟨chainSilicateGraph_connected 7, card_chainSilicateGraph_verts 7,
    card_chainSilicateGraph_edgeSet 7, edgeMetricDim_chainSilicateGraph_seven,
    isEdgeMetricBasis_chainBasis_seven⟩

end

end Papers.arxiv_2406_07019
