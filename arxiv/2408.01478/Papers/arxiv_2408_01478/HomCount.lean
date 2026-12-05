module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Lüchtrath, Christian Mönch, "A very
   short proof of Sidorenko's inequality for counts of homomorphism between graphs",
   arXiv:2408.01478, https://arxiv.org/abs/2408.01478, DOI:
   https://doi.org/10.1017/S000497272500019X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Graph Homomorphism Counts, Homomorphism Preorder, and Leaf Regrouping

Homomorphism-count primitives, the homomorphism-count preorder, closed-form counts for stars,
double stars, and path graphs, and the skeleton-leaf regrouping decomposition used in the proof
of Sidorenko's tree homomorphism inequality (`arXiv:2408.01478v2`, `sidosimplev2.tex`).

## Main declarations

* `Papers.«arxiv-2408.01478».HomLe`, `≼`: homomorphism-count preorder on graphs, together with
  congruence lemmas `natCard_hom_congr_left` and `natCard_hom_congr_right`.
* `Papers.«arxiv-2408.01478».natCard_hom_starGraph`, `natCard_hom_doubleStar`,
  `natCard_hom_pathGraph`: closed-form homomorphism counts for stars, double stars, and paths.
* `Papers.«arxiv-2408.01478».baseVerts`, `baseTree`, `regroupLeaves`: removal of leaves at two
  skeleton leaves and reattachment onto a single skeleton leaf.
* `Papers.«arxiv-2408.01478».natCard_hom_eq_sum_baseTree`,
  `natCard_hom_regroupLeaves_eq_sum_baseTree`: exact homomorphism counting formulas matching
  equations `eq:shortcut` and `eq:forkoff` of `sidosimplev2.tex`.

## Source correspondence

Corresponds to `sidosimplev2.tex` (`arXiv:2408.01478v2`):
* Homomorphism count and preorder (`sidosimplev2.tex:122,131`): `HomLe`.
* Skeleton leaf-removal decomposition (`sidosimplev2.tex:155-161`, `eq:shortcut`):
  `baseVerts`, `baseTree`, `natCard_hom_eq_sum_baseTree`.
* Leaf-regrouping tree and count (`sidosimplev2.tex:174-180`, `eq:forkoff`):
  `regroupLeaves`, `isTree_regroupLeaves`, `ncard_leafSet_regroupLeaves`,
  `natCard_hom_regroupLeaves_eq_sum_baseTree`.

-/

public section

namespace Papers.arxiv_2408_01478

open SimpleGraph

/-! ### 1. Homomorphism Preorder and Basic Counting -/

section HomPreorder

universe u v w w'

/-- The homomorphism-count preorder: `G ≼ G'` holds when every finite simple graph `H` receives
at most as many homomorphisms from `G` as from `G'`. -/
def HomLe {V : Type u} {V' : Type v} (G : SimpleGraph V) (G' : SimpleGraph V') : Prop :=
  ∀ {W : Type w} [Finite W] (H : SimpleGraph W), Nat.card (G →g H) ≤ Nat.card (G' →g H)

@[inherit_doc] scoped infixl:50 " ≼ " => HomLe

theorem homLe_def {V : Type u} {V' : Type v} (G : SimpleGraph V) (G' : SimpleGraph V') :
    HomLe.{u, v, w} G G' ↔
      ∀ {W : Type w} [Finite W] (H : SimpleGraph W), Nat.card (G →g H) ≤ Nat.card (G' →g H) :=
  Iff.rfl

/-- Isomorphic source graphs have the same number of homomorphisms into any target graph. -/
theorem natCard_hom_congr_left {V₁ : Type*} {V₂ : Type*} {W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    Nat.card (G₁ →g H) = Nat.card (G₂ →g H) :=
  Nat.card_congr (e.homCongr (SimpleGraph.Iso.refl (G := H)))

/-- Isomorphic target graphs receive the same number of homomorphisms from any source graph. -/
theorem natCard_hom_congr_right {V : Type*} {W₁ : Type*} {W₂ : Type*}
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    Nat.card (G →g H₁) = Nat.card (G →g H₂) :=
  Nat.card_congr ((SimpleGraph.Iso.refl (G := G)).homCongr e)

/-- Removing edges from the domain graph can only increase homomorphism counts. -/
theorem natCard_hom_mono_left {V : Type*} {W : Type*} [Finite V] [Finite W]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (H : SimpleGraph W) :
    Nat.card (G₂ →g H) ≤ Nat.card (G₁ →g H) := by
  refine Nat.card_le_card_of_injective (fun f ↦ f.comp (Hom.ofLE hle)) ?_
  intro f g hfg
  ext v
  exact DFunLike.congr_fun hfg v

/-- `HomLe` is independent of the universe level of the finite target graph. -/
theorem homLe_universe_iff {V : Type u} {V' : Type v}
    (G : SimpleGraph V) (G' : SimpleGraph V') :
    HomLe.{u, v, w} G G' ↔ HomLe.{u, v, w'} G G' := by
  constructor
  · intro h W _ H
    have : Fintype W := Fintype.ofFinite W
    let e : W ≃ ULift.{w} (Fin (Fintype.card W)) :=
      (Fintype.equivFin W).trans Equiv.ulift.symm
    let H' : SimpleGraph (ULift.{w} (Fin (Fintype.card W))) := H.comap e.symm
    have hiso : H ≃g H' := ⟨e, fun {x y} ↦ by simp [H']⟩
    rw [natCard_hom_congr_right G hiso, natCard_hom_congr_right G' hiso]
    exact h H'
  · intro h W _ H
    have : Fintype W := Fintype.ofFinite W
    let e : W ≃ ULift.{w'} (Fin (Fintype.card W)) :=
      (Fintype.equivFin W).trans Equiv.ulift.symm
    let H' : SimpleGraph (ULift.{w'} (Fin (Fintype.card W))) := H.comap e.symm
    have hiso : H ≃g H' := ⟨e, fun {x y} ↦ by simp [H']⟩
    rw [natCard_hom_congr_right G hiso, natCard_hom_congr_right G' hiso]
    exact h H'

/-- Reflexivity of the homomorphism preorder. -/
theorem homLe_refl {V : Type u} (G : SimpleGraph V) : HomLe.{u, u, w} G G :=
  fun _ ↦ le_rfl

/-- Transitivity of the homomorphism preorder. -/
theorem homLe_trans {V₁ : Type*} {V₂ : Type*} {V₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h₁₂ : HomLe.{_, _, w} G₁ G₂) (h₂₃ : HomLe.{_, _, w} G₂ G₃) :
    HomLe.{_, _, w} G₁ G₃ :=
  fun H ↦ (h₁₂ H).trans (h₂₃ H)

/-- Transfer of `HomLe` along a left graph isomorphism. -/
theorem homLe_of_iso_left {V₁ : Type*} {V₂ : Type*} {V₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (e : G₁ ≃g G₂) (h : HomLe.{_, _, w} G₂ G₃) : HomLe.{_, _, w} G₁ G₃ := by
  intro W _ H
  rw [natCard_hom_congr_left e H]
  exact h H

/-- Transfer of `HomLe` along a right graph isomorphism. -/
theorem homLe_of_iso_right {V₁ : Type*} {V₂ : Type*} {V₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h : HomLe.{_, _, w} G₁ G₂) (e : G₂ ≃g G₃) : HomLe.{_, _, w} G₁ G₃ := by
  intro W _ H
  rw [← natCard_hom_congr_left e H]
  exact h H

/-- Removing edges from a graph increases homomorphism counts and gives an upper bound in `≼`. -/
theorem homLe_of_le {V : Type u} [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    HomLe.{u, u, w} G₂ G₁ :=
  fun H ↦ natCard_hom_mono_left hle H

end HomPreorder

/-! ### 2. Closed-Form Homomorphism Counts for Stars, Double Stars, and Paths -/

section ConcreteCounts

private def starGraphHomEquiv {V W : Type*} [DecidableEq V] {H : SimpleGraph W} (r : V) :
    (starGraph r →g H) ≃ Σ u : W, ({v : V // v ≠ r} → H.neighborSet u) where
  toFun f := ⟨f r, fun v ↦ ⟨f v.1, f.map_adj (starGraph_center_adj v.2.symm)⟩⟩
  invFun p :=
    { toFun := fun v ↦ if hv : v = r then p.1 else (p.2 ⟨v, hv⟩).1
      map_rel' := by
        intro x y hxy
        rw [starGraph_adj] at hxy
        rcases hxy with ⟨hne, rfl | rfl⟩
        · simp only [↓reduceDIte, hne.symm]
          exact (p.2 ⟨y, hne.symm⟩).2
        · simp only [hne, ↓reduceDIte]
          exact ((H.adj_comm _ _).mp (p.2 ⟨x, hne⟩).2) }
  left_inv f := by
    ext v
    by_cases hv : v = r <;> simp [hv]
  right_inv p := by
    rcases p with ⟨u, g⟩
    dsimp
    refine Sigma.ext (by simp) ?_
    refine Function.hfunext rfl fun v _ hv ↦ ?_
    subst hv
    refine (Subtype.heq_iff_coe_eq (fun z ↦ by simp)).mpr ?_
    simp [v.2]

/-- The number of graph homomorphisms from a star `starGraph r` on `V` into a finite graph `H`
equals `∑ u : W, H.degree u ^ (Fintype.card V - 1)`. -/
theorem natCard_hom_starGraph {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : V) :
    Nat.card (starGraph r →g H) = ∑ u : W, H.degree u ^ (Fintype.card V - 1) := by
  classical
  rw [Nat.card_congr (starGraphHomEquiv r), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_fun, card_neighborSet_eq_degree,
    Fintype.card_subtype_compl, Fintype.card_unique (α := {x : V // x = r})]

private def doubleStarHomEquiv {W : Type*} {H : SimpleGraph W} (m n : ℕ) :
    (doubleStar m n →g H) ≃
      Σ e : {p : W × W // H.Adj p.1 p.2},
        (Fin m → H.neighborSet e.1.1) × (Fin n → H.neighborSet e.1.2) where
  toFun f :=
    ⟨⟨(f (.inl none), f (.inr none)), f.map_adj (by simp)⟩,
      (fun i ↦ ⟨f (.inl (some i)), f.map_adj (by simp)⟩,
       fun j ↦ ⟨f (.inr (some j)), f.map_adj (by simp)⟩)⟩
  invFun q :=
    { toFun := fun
        | .inl none => q.1.1.1
        | .inl (some i) => (q.2.1 i).1
        | .inr none => q.1.1.2
        | .inr (some j) => (q.2.2 j).1
      map_rel' := by
        intro x y hxy
        rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j')
        · simp at hxy
        · exact (q.2.1 i').2
        · exact q.1.2
        · simp at hxy
        · exact (H.adj_comm _ _).mp (q.2.1 i).2
        · simp at hxy
        · simp at hxy
        · simp at hxy
        · exact (H.adj_comm _ _).mp q.1.2
        · simp at hxy
        · simp at hxy
        · exact (q.2.2 j').2
        · simp at hxy
        · simp at hxy
        · exact (H.adj_comm _ _).mp (q.2.2 j).2
        · simp at hxy }
  left_inv f := by
    ext x
    rcases x with (_ | i) | (_ | j) <;> rfl
  right_inv q := by
    rcases q with ⟨⟨⟨u, v⟩, huv⟩, ⟨g₁, g₂⟩⟩
    ext <;> rfl

/-- The number of graph homomorphisms from a double star `doubleStar m n` into a finite graph `H`
equals `∑ u : W, ∑ v : W, if H.Adj u v then H.degree u ^ m * H.degree v ^ n else 0`. -/
theorem natCard_hom_doubleStar {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (m n : ℕ) :
    Nat.card (doubleStar m n →g H) =
      ∑ u : W, ∑ v : W, if H.Adj u v then H.degree u ^ m * H.degree v ^ n else 0 := by
  classical
  rw [Nat.card_congr (doubleStarHomEquiv m n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  let s : Finset (W × W) := Finset.univ.filter fun p ↦ H.Adj p.1 p.2
  have hs : (∑ e : {p : W × W // H.Adj p.1 p.2},
      Fintype.card ((Fin m → H.neighborSet e.1.1) × (Fin n → H.neighborSet e.1.2))) =
      ∑ p ∈ s, H.degree p.1 ^ m * H.degree p.2 ^ n := by
    refine Finset.sum_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ ?_)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      card_neighborSet_eq_degree, card_neighborSet_eq_degree]
  rw [hs, Finset.sum_filter, Fintype.sum_prod_type]

private def pathHomZeroEquiv {W : Type*} (H : SimpleGraph W) (u v : W) :
    {f : pathGraph 1 →g H // f 0 = u ∧ f ⟨0, Nat.lt_succ_self 0⟩ = v} ≃
      { _h : u = v // True } where
  toFun f := ⟨f.2.1.symm.trans f.2.2, trivial⟩
  invFun h :=
    ⟨{ toFun := fun _ ↦ u
       map_rel' := by
         intro a b hab
         fin_cases a; fin_cases b
         exact absurd hab ((pathGraph 1).loopless.irrefl 0) },
     rfl, h.1⟩
  left_inv f := by
    ext x
    fin_cases x
    exact f.2.1.symm
  right_inv _ := rfl

private def pathHomSuccEquiv {W : Type*} (H : SimpleGraph W) (k : ℕ) (u v : W) :
    {f : pathGraph (k + 2) →g H // f 0 = u ∧ f ⟨k + 1, Nat.lt_succ_self _⟩ = v} ≃
      Σ w : H.neighborSet v,
        {g : pathGraph (k + 1) →g H // g 0 = u ∧ g ⟨k, Nat.lt_succ_self _⟩ = w.1} where
  toFun f :=
    ⟨⟨f.1 ⟨k, by omega⟩, by
      have hadj : (pathGraph (k + 2)).Adj ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ := by
        rw [pathGraph_adj]
        exact Or.inl rfl
      have hf := f.1.map_adj hadj
      rw [f.2.2] at hf
      exact (H.adj_comm _ _).mp hf⟩,
      ⟨{ toFun := fun i ↦ f.1 i.castSucc
         map_rel' := by
           intro a b hab
           refine f.1.map_adj ?_
           simpa [pathGraph_adj] using hab },
       f.2.1, rfl⟩⟩
  invFun q :=
    ⟨{ toFun := fun i ↦ if hi : i.val < k + 1 then q.2.1 ⟨i.val, hi⟩ else v
       map_rel' := by
         intro a b hab
         rw [pathGraph_adj] at hab
         by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
         · simp only [ha, ↓reduceDIte, hb]
           refine q.2.1.map_adj ?_
           simpa [pathGraph_adj] using hab
         · have hbk : b.val = k + 1 := by omega
           have hak : a.val = k := by omega
           have ha_fin : (⟨a.val, ha⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hak
           simp only [ha, ↓reduceDIte, hb, ha_fin, q.2.2.2]
           exact (H.adj_comm _ _).mp (show H.Adj v q.1.1 from q.1.2)
         · have hak : a.val = k + 1 := by omega
           have hbk : b.val = k := by omega
           have hb_fin : (⟨b.val, hb⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hbk
           simp only [ha, ↓reduceDIte, hb, hb_fin, q.2.2.2]
           exact q.1.2
         · omega },
     by
       dsimp
       exact q.2.2.1,
     by simp⟩
  left_inv f := by
    ext i
    dsimp
    split_ifs with hi
    · rfl
    · have hik : i = ⟨k + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      subst hik
      exact f.2.2.symm
  right_inv q := by
    rcases q with ⟨⟨w, hw⟩, ⟨g, hg0, hgk⟩⟩
    dsimp
    apply Sigma.ext
    · apply Subtype.ext
      dsimp
      split_ifs
      · exact hgk
      · omega
    · refine (Subtype.heq_iff_coe_eq (fun g' ↦ by
        dsimp
        split_ifs
        · simp [hgk]
        · omega)).mpr ?_
      ext i
      dsimp
      split_ifs
      · rfl
      · omega

private lemma card_pathHom_endpoints {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) (u v : W) :
    Nat.card {f : pathGraph (k + 1) →g H // f 0 = u ∧ f ⟨k, Nat.lt_succ_self _⟩ = v} =
      (H.adjMatrix ℕ ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    rw [Nat.card_congr (pathHomZeroEquiv H u v), pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      exact @Nat.card_of_isEmpty _ ⟨fun h ↦ huv h.1⟩
  | succ k ih =>
    rw [Nat.card_congr (pathHomSuccEquiv H k u v), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∑ w : H.neighborSet v,
        Fintype.card {g : pathGraph (k + 1) →g H //
          g 0 = u ∧ g ⟨k, Nat.lt_succ_self k⟩ = w.1} =
        ∑ w ∈ H.neighborFinset v, (H.adjMatrix ℕ ^ k) u w := by
      let eN : H.neighborSet v ≃ H.neighborFinset v :=
        Equiv.subtypeEquiv (Equiv.refl W) (fun w ↦ by simp)
      rw [← Finset.sum_coe_sort (H.neighborFinset v)]
      refine Finset.sum_equiv eN (fun _ ↦ by simp) (fun w _ ↦ ?_)
      rw [← Nat.card_eq_fintype_card, ih u w.1]
      rfl
    rw [hsum, pow_succ, mul_adjMatrix_apply]

/-- The number of graph homomorphisms from the `k`-edge path graph `pathGraph (k + 1)` into a
finite graph `H` equals the entry sum `∑ u, ∑ v, (H.adjMatrix ℕ ^ k) u v`. -/
theorem natCard_hom_pathGraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    Nat.card (pathGraph (k + 1) →g H) =
      ∑ u : W, ∑ v : W, (H.adjMatrix ℕ ^ k) u v := by
  classical
  let e : (pathGraph (k + 1) →g H) ≃
      Σ u : W, Σ v : W,
        {f : pathGraph (k + 1) →g H // f 0 = u ∧ f ⟨k, Nat.lt_succ_self _⟩ = v} :=
    { toFun := fun f ↦ ⟨f 0, f ⟨k, Nat.lt_succ_self _⟩, ⟨f, rfl, rfl⟩⟩
      invFun := fun q ↦ q.2.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        rcases q with ⟨u, v, ⟨f, rfl, rfl⟩⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact card_pathHom_endpoints H k u v

end ConcreteCounts

/-! ### 3. Skeleton Leaves, Leaf Removal, and Leaf Regrouping -/

section LeafRegrouping

variable {V W : Type*}

/-- The vertex set of `T(b₁, b₂)`, obtained from `T` by removing all leaf neighbors of `b₁` and
`b₂`. -/
@[expose] def baseVerts (T : SimpleGraph V) (b₁ b₂ : V) : Set V :=
  (T.leafNeighbors b₁ ∪ T.leafNeighbors b₂)ᶜ

theorem baseVerts_def (T : SimpleGraph V) (b₁ b₂ : V) :
    baseVerts T b₁ b₂ = (T.leafNeighbors b₁ ∪ T.leafNeighbors b₂)ᶜ := rfl

@[simp, grind =]
theorem mem_baseVerts_iff {T : SimpleGraph V} {b₁ b₂ x : V} :
    x ∈ baseVerts T b₁ b₂ ↔ x ∉ T.leafNeighbors b₁ ∧ x ∉ T.leafNeighbors b₂ := by
  simp [baseVerts]

theorem baseVerts_comm (T : SimpleGraph V) (b₁ b₂ : V) :
    baseVerts T b₁ b₂ = baseVerts T b₂ b₁ := by
  simp [baseVerts, Set.union_comm]

theorem mem_baseVerts_of_isNonLeaf {T : SimpleGraph V} {b₁ b₂ x : V} (hx : T.IsNonLeaf x) :
    x ∈ baseVerts T b₁ b₂ :=
  mem_baseVerts_iff.mpr ⟨fun h ↦ hx.not_isLeaf h.2, fun h ↦ hx.not_isLeaf h.2⟩

/-- The graph `T(b₁, b₂)` obtained by removing all leaves adjacent to `b₁` and `b₂`. -/
@[expose] def baseTree (T : SimpleGraph V) (b₁ b₂ : V) : SimpleGraph (baseVerts T b₁ b₂) :=
  T.induce (baseVerts T b₁ b₂)

theorem baseTree_def (T : SimpleGraph V) (b₁ b₂ : V) :
    baseTree T b₁ b₂ = T.induce (baseVerts T b₁ b₂) := rfl

@[simp]
theorem baseTree_adj {T : SimpleGraph V} {b₁ b₂ : V} {x y : baseVerts T b₁ b₂} :
    (baseTree T b₁ b₂).Adj x y ↔ T.Adj x.1 y.1 := Iff.rfl

/-- Deleting the leaf neighbors of `b₁` and `b₂` from a tree `T` preserves being a tree
whenever `b₁` is a non-leaf vertex of `T`. -/
theorem isTree_baseTree {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) :
    (baseTree T b₁ b₂).IsTree := by
  have hpre : (baseTree T b₁ b₂).Preconnected :=
    hT.connected.preconnected.induce_of_degree_eq_one fun x hx ↦ by
      rw [mem_baseVerts_iff, not_and_or, not_not, not_not] at hx
      rcases hx with h | h
      · exact h.2.subsingleton_neighborSet
      · exact h.2.subsingleton_neighborSet
  have hne : Nonempty (baseVerts T b₁ b₂) := ⟨⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩⟩
  exact ⟨⟨hpre⟩, hT.isAcyclic.induce _⟩

/-- Every leaf of the skeleton tree `T.induce T.leafSetᶜ` has at least one leaf neighbor in `T`. -/
theorem one_le_ncard_leafNeighbors_of_isLeaf_skeleton [Finite V] {T : SimpleGraph V}
    {b : V} (hb : T.IsNonLeaf b) (hsk : (T.induce T.leafSetᶜ).IsLeaf ⟨b, hb.not_isLeaf⟩) :
    1 ≤ (T.leafNeighbors b).ncard := by
  have hbnl : b ∈ T.leafSetᶜ := hb.not_isLeaf
  refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
  obtain ⟨x, hx, y, hy, hxy⟩ := hb
  by_cases hxl : T.IsLeaf x
  · exact ⟨x, hx, hxl⟩
  · by_cases hyl : T.IsLeaf y
    · exact ⟨y, hy, hyl⟩
    · exfalso
      have hx' : (T.induce T.leafSetᶜ).Adj ⟨b, hbnl⟩ ⟨x, hxl⟩ := hx
      have hy' : (T.induce T.leafSetᶜ).Adj ⟨b, hbnl⟩ ⟨y, hyl⟩ := hy
      exact hxy (congrArg Subtype.val (hsk.eq_of_adj hx' hy'))

/-- The tree `T'` obtained from `T(b₁, b₂)` by attaching all removed leaves from `b₁` and `b₂`
onto `b₁` instead. -/
def regroupLeaves (T : SimpleGraph V) (b₁ b₂ : V) : SimpleGraph V where
  Adj x y :=
    (x ∈ baseVerts T b₁ b₂ ∧ y ∈ baseVerts T b₁ b₂ ∧ T.Adj x y) ∨
    (x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ ∧ y = b₁ ∧ b₁ ≠ x) ∨
    (y ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ ∧ x = b₁ ∧ b₁ ≠ y)
  symm.symm x y h := by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx, rfl, hne⟩ | ⟨hy, rfl, hne⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hx, rfl, hne⟩)
    · exact Or.inr (Or.inl ⟨hy, rfl, hne⟩)
  loopless.irrefl x h := by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, rfl, hne⟩ | ⟨_, rfl, hne⟩
    · exact T.irrefl hadj
    · exact hne rfl
    · exact hne rfl

theorem regroupLeaves_adj_base {T : SimpleGraph V} {b₁ b₂ x y : V}
    (hx : x ∈ baseVerts T b₁ b₂) (hy : y ∈ baseVerts T b₁ b₂) :
    (regroupLeaves T b₁ b₂).Adj x y ↔ T.Adj x y := by
  have hx' : x ∉ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
    simp only [baseVerts, Set.mem_compl_iff] at hx
    exact hx
  have hy' : y ∉ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
    simp only [baseVerts, Set.mem_compl_iff] at hy
    exact hy
  constructor
  · intro h
    rcases h with ⟨_, _, hadj⟩ | ⟨hmem, _⟩ | ⟨hmem, _⟩
    · exact hadj
    · exact absurd hmem hx'
    · exact absurd hmem hy'
  · intro hadj
    exact Or.inl ⟨hx, hy, hadj⟩

theorem regroupLeaves_adj_leaf {T : SimpleGraph V} {b₁ b₂ x y : V}
    (hb₁ : T.IsNonLeaf b₁) (hx : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂) :
    (regroupLeaves T b₁ b₂).Adj x y ↔ y = b₁ := by
  have hx' : x ∉ baseVerts T b₁ b₂ := by
    simp only [baseVerts, Set.mem_compl_iff, not_not]
    exact hx
  have hne : b₁ ≠ x := fun h ↦ by
    subst h
    rcases hx with hx1 | hx2
    · exact hb₁.not_isLeaf hx1.2
    · exact hb₁.not_isLeaf hx2.2
  constructor
  · intro h
    rcases h with ⟨hxb, _⟩ | ⟨_, hy, _⟩ | ⟨_, rfl, _⟩
    · exact absurd hxb hx'
    · exact hy
    · exact absurd rfl hne
  · rintro rfl
    exact Or.inr (Or.inl ⟨hx, rfl, hne⟩)

theorem isLeaf_regroupLeaves_of_mem {T : SimpleGraph V} {b₁ b₂ x : V}
    (hb₁ : T.IsNonLeaf b₁) (hx : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂) :
    (regroupLeaves T b₁ b₂).IsLeaf x :=
  ⟨b₁, (regroupLeaves_adj_leaf hb₁ hx).mpr rfl, fun _ hy ↦ (regroupLeaves_adj_leaf hb₁ hx).mp hy⟩

/-- Regrouping the leaves of `b₁` and `b₂` onto `b₁` produces a tree. -/
theorem isTree_regroupLeaves {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) :
    (regroupLeaves T b₁ b₂).IsTree := by
  classical
  have hbase := isTree_baseTree hT hb₁ (b₂ := b₂)
  have hb₁S : b₁ ∈ baseVerts T b₁ b₂ := mem_baseVerts_of_isNonLeaf hb₁
  have hconn : (regroupLeaves T b₁ b₂).Connected := by
    have hreach : ∀ x : V, (regroupLeaves T b₁ b₂).Reachable x b₁ := fun x ↦ by
      by_cases hx : x ∈ baseVerts T b₁ b₂
      · obtain ⟨p⟩ := hbase.connected.preconnected ⟨x, hx⟩ ⟨b₁, hb₁S⟩
        refine ⟨p.map ⟨Subtype.val, fun {a b} hab ↦ ?_⟩⟩
        exact (regroupLeaves_adj_base a.2 b.2).mpr hab
      · simp only [baseVerts, Set.mem_compl_iff, not_not] at hx
        exact Adj.reachable ((regroupLeaves_adj_leaf hb₁ hx).mpr rfl)
    have : Nonempty V := ⟨b₁⟩
    exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  by_cases hxS : x ∈ baseVerts T b₁ b₂
  · by_cases hyS : y ∈ baseVerts T b₁ b₂
    · have hbase_adj : (baseTree T b₁ b₂).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ :=
        (regroupLeaves_adj_base hxS hyS).mp hxy
      have hbr := isAcyclic_iff_forall_adj_isBridge.mp hbase.isAcyclic hbase_adj
      refine isBridge_iff.mpr fun ⟨q⟩ ↦ (isBridge_iff.mp hbr) ?_
      let proj : V → baseVerts T b₁ b₂ := fun z ↦
        if hz : z ∈ baseVerts T b₁ b₂ then ⟨z, hz⟩ else ⟨b₁, hb₁S⟩
      have hproj_b1 : ∀ (a : V) (ha : a = b₁), proj a = ⟨b₁, hb₁S⟩ := fun a ha ↦ by
        subst ha
        simp only [proj, hb₁S, ↓reduceDIte]
      have hproj_not : ∀ (a : V) (ha : a ∉ baseVerts T b₁ b₂), proj a = ⟨b₁, hb₁S⟩ := fun a ha ↦ by
        simp only [proj, ha, ↓reduceDIte]
      have hproj : ∀ {a b : V},
          ((regroupLeaves T b₁ b₂).deleteEdges {s(x, y)}).Walk a b →
          ((baseTree T b₁ b₂).deleteEdges {s(⟨x, hxS⟩, ⟨y, hyS⟩)}).Reachable
            (proj a) (proj b) := fun w ↦ by
        induction w with
        | nil => exact .refl _
        | @cons a b c hadj _ ih =>
          obtain ⟨hreg, hne_edge⟩ := deleteEdges_adj.mp hadj
          by_cases haS : a ∈ baseVerts T b₁ b₂ <;> by_cases hbS : b ∈ baseVerts T b₁ b₂
          · have hbase_ab : (baseTree T b₁ b₂).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
              (regroupLeaves_adj_base haS hbS).mp hreg
            have hne' : s(⟨a, haS⟩, ⟨b, hbS⟩) ∉
                ({s(⟨x, hxS⟩, ⟨y, hyS⟩)} : Set (Sym2 (baseVerts T b₁ b₂))) := by
              intro heq
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              apply hne_edge
              rw [Set.mem_singleton_iff, Sym2.eq_iff]
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            have hstep : ((baseTree T b₁ b₂).deleteEdges
                {s(⟨x, hxS⟩, ⟨y, hyS⟩)}).Adj (proj a) (proj b) := by
              simp only [proj, haS, ↓reduceDIte, hbS]
              exact deleteEdges_adj.mpr ⟨hbase_ab, hne'⟩
            exact (Adj.reachable hstep).trans ih
          · have hbL : b ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
              simp only [baseVerts, Set.mem_compl_iff, not_not] at hbS
              exact hbS
            have ha_eq : a = b₁ := (regroupLeaves_adj_leaf hb₁ hbL).mp hreg.symm
            rw [hproj_b1 a ha_eq]
            rw [hproj_not b hbS] at ih
            exact ih
          · have haL : a ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
              simp only [baseVerts, Set.mem_compl_iff, not_not] at haS
              exact haS
            have hb_eq : b = b₁ := (regroupLeaves_adj_leaf hb₁ haL).mp hreg
            rw [hproj_not a haS]
            rw [hproj_b1 b hb_eq] at ih
            exact ih
          · have haL : a ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
              simp only [baseVerts, Set.mem_compl_iff, not_not] at haS
              exact haS
            have hb_eq : b = b₁ := (regroupLeaves_adj_leaf hb₁ haL).mp hreg
            exact absurd hb_eq (fun h ↦ hbS (h ▸ hb₁S))
      have hp := hproj q
      simp only [proj, hxS, ↓reduceDIte, hyS] at hp
      exact hp
    · have hyL : y ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
        simp only [baseVerts, Set.mem_compl_iff, not_not] at hyS
        exact hyS
      have hleafy := isLeaf_regroupLeaves_of_mem hb₁ hyL
      refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
      exact not_reachable_of_neighborSet_right_eq_empty ((regroupLeaves T b₁ b₂).ne_of_adj hxy)
        (by
          ext z
          simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hzy
          have hzx : z = x := hleafy.eq_of_adj hzy hxy.symm
          subst hzx
          exact Sym2.eq_swap)
        ⟨q⟩
  · have hxL : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
      simp only [baseVerts, Set.mem_compl_iff, not_not] at hxS
      exact hxS
    have hleafx := isLeaf_regroupLeaves_of_mem hb₁ hxL
    refine isBridge_iff.mpr fun ⟨q⟩ ↦ ?_
    exact not_reachable_of_neighborSet_left_eq_empty ((regroupLeaves T b₁ b₂).ne_of_adj hxy)
      (by
        ext z
        simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hxz
        have hzy : z = y := hleafx.eq_of_adj hxz hxy
        subst hzy
        rfl)
      ⟨q⟩

theorem isLeaf_regroupLeaves_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (hsk₁ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩)
    (hsk₂ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩) (x : V) :
    (regroupLeaves T b₁ b₂).IsLeaf x ↔ x = b₂ ∨ T.IsLeaf x := by
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hb₁
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hxL : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂
  · have hleafx : T.IsLeaf x := hxL.elim (fun h ↦ h.2) (fun h ↦ h.2)
    exact iff_of_true (isLeaf_regroupLeaves_of_mem hb₁ hxL) (Or.inr hleafx)
  have hxS : x ∈ baseVerts T b₁ b₂ := by
    simp only [baseVerts, Set.mem_compl_iff]
    exact hxL
  by_cases hxb₂ : x = b₂
  · rw [hxb₂]
    refine iff_of_true ?_ (Or.inl rfl)
    rcases hsk₂ with ⟨w, hw, huniq⟩
    have hxb₂S : b₂ ∈ baseVerts T b₁ b₂ := hxb₂ ▸ hxS
    refine ⟨w.1, (regroupLeaves_adj_base hxb₂S (mem_baseVerts_of_isNonLeaf
      ((isNonLeaf_iff_not_isLeaf hT.connected).mpr w.2))).mpr hw, fun y hy ↦ ?_⟩
    rcases hy with ⟨_, hyS, hxy⟩ | ⟨hymem, hyb, _⟩ | ⟨_, rfl, _⟩
    · have hy_nl : y ∈ T.leafSetᶜ := fun hyl ↦
        (mem_baseVerts_iff.mp hyS).2 ⟨hxy, hyl⟩
      exact congrArg Subtype.val (huniq ⟨y, hy_nl⟩ hxy)
    · exact absurd hymem (hxb₂ ▸ hxL)
    · exact absurd rfl hne.symm
  by_cases hxb₁ : x = b₁
  · rw [hxb₁]
    refine iff_of_false ?_ (fun h ↦ h.elim (hxb₁ ▸ hxb₂) hb₁.not_isLeaf)
    have hpos1 : (T.leafNeighbors b₁).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp
        (one_le_ncard_leafNeighbors_of_isLeaf_skeleton hb₁ hsk₁)
    rcases hsk₁ with ⟨w, hw, _⟩
    have hw_nl : T.IsNonLeaf w.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr w.2
    have hwS : w.1 ∈ baseVerts T b₁ b₂ := mem_baseVerts_of_isNonLeaf hw_nl
    have hadjw : (regroupLeaves T b₁ b₂).Adj b₁ w.1 :=
      (regroupLeaves_adj_base (hxb₁ ▸ hxS) hwS).mpr hw
    obtain ⟨l₁, hl₁⟩ := hpos1
    have hadjl₁ : (regroupLeaves T b₁ b₂).Adj b₁ l₁ :=
      ((regroupLeaves_adj_leaf hb₁ (Or.inl hl₁)).mpr rfl).symm
    have hnel₁ : w.1 ≠ l₁ := fun h ↦ hw_nl.not_isLeaf (h ▸ hl₁.2)
    exact IsNonLeaf.not_isLeaf ⟨w.1, hadjw, l₁, hadjl₁, hnel₁⟩
  · have hsame : ∀ y : V, (regroupLeaves T b₁ b₂).Adj x y ↔ T.Adj x y := fun y ↦ by
      constructor
      · intro h
        rcases h with ⟨_, _, hadj⟩ | ⟨hymem, _⟩ | ⟨_, rfl, _⟩
        · exact hadj
        · exact absurd hymem hxL
        · exact absurd rfl hxb₁
      · intro hadj
        by_cases hyS : y ∈ baseVerts T b₁ b₂
        · exact (regroupLeaves_adj_base hxS hyS).mpr hadj
        · exfalso
          have hyL : y ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
            simp only [baseVerts, Set.mem_compl_iff, not_not] at hyS
            exact hyS
          rcases hyL with hy1 | hy2
          · exact hxb₁ (hy1.2.eq_of_adj hadj.symm hy1.1.symm)
          · exact hxb₂ (hy2.2.eq_of_adj hadj.symm hy2.1.symm)
    simp only [isLeaf_iff, hsame]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hxb₂⟩

/-- Regrouping the leaves of `b₁` and `b₂` onto `b₁` strictly increases the leaf count by `1`. -/
theorem ncard_leafSet_regroupLeaves [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (hsk₁ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩)
    (hsk₂ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩) :
    (regroupLeaves T b₁ b₂).leafSet.ncard = T.leafSet.ncard + 1 := by
  have hset : (regroupLeaves T b₁ b₂).leafSet = insert b₂ T.leafSet := by
    ext x
    exact isLeaf_regroupLeaves_iff hT hb₁ hb₂ hne hsk₁ hsk₂ x
  rw [hset, Set.ncard_insert_of_notMem hb₂.not_isLeaf (Set.toFinite _)]

/-- Regrouping increases `leafFinset.card` by `1`. -/
theorem card_leafFinset_regroupLeaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (hsk₁ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩)
    (hsk₂ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩) :
    (regroupLeaves T b₁ b₂).leafFinset.card = T.leafFinset.card + 1 := by
  rw [card_leafFinset_eq_ncard_leafSet, card_leafFinset_eq_ncard_leafSet]
  exact ncard_leafSet_regroupLeaves hT hb₁ hb₂ hne hsk₁ hsk₂

private lemma prod_heq.{u₁, u₂} {α₁ α₂ : Type u₁} {β₁ β₂ : Type u₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂} (ha : a₁ ≍ a₂) (hb : b₁ ≍ b₂) :
    (a₁, b₁) ≍ (a₂, b₂) := by
  subst hα hβ
  rw [eq_of_heq ha, eq_of_heq hb]

private def treeHomDecompEquiv {T : SimpleGraph V} {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    [DecidablePred (· ∈ T.leafNeighbors b₁)] [DecidablePred (· ∈ T.leafNeighbors b₂)]
    (H : SimpleGraph W) :
    (T →g H) ≃
      Σ f₀ : baseTree T b₁ b₂ →g H,
        (T.leafNeighbors b₁ → H.neighborSet (f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩)) ×
        (T.leafNeighbors b₂ → H.neighborSet (f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩)) where
  toFun f :=
    ⟨{ toFun := fun x ↦ f x.1
       map_rel' := fun hadj ↦ f.map_adj hadj },
      (fun l ↦ ⟨f l.1, f.map_adj l.2.1⟩, fun l ↦ ⟨f l.1, f.map_adj l.2.1⟩)⟩
  invFun p :=
    { toFun := fun x ↦
        if hx1 : x ∈ T.leafNeighbors b₁ then (p.2.1 ⟨x, hx1⟩).1
        else if hx2 : x ∈ T.leafNeighbors b₂ then (p.2.2 ⟨x, hx2⟩).1
        else p.1 ⟨x, mem_baseVerts_iff.mpr ⟨hx1, hx2⟩⟩
      map_rel' := by
        intro x y hxy
        by_cases hx1 : x ∈ T.leafNeighbors b₁
        · have hy : y = b₁ := hx1.2.eq_of_adj hxy hx1.1.symm
          subst hy
          have h1 : y ∉ T.leafNeighbors y := fun h ↦ hb₁.not_isLeaf h.2
          have h2 : y ∉ T.leafNeighbors b₂ := fun h ↦ hb₁.not_isLeaf h.2
          simp only [hx1, ↓reduceDIte, h1, h2]
          exact (H.adj_comm _ _).mp (show H.Adj _ _ from (p.2.1 ⟨x, hx1⟩).2)
        · by_cases hx2 : x ∈ T.leafNeighbors b₂
          · have hy : y = b₂ := hx2.2.eq_of_adj hxy hx2.1.symm
            subst hy
            have h1 : y ∉ T.leafNeighbors b₁ := fun h ↦ hb₂.not_isLeaf h.2
            have h2 : y ∉ T.leafNeighbors y := fun h ↦ hb₂.not_isLeaf h.2
            simp only [hx1, ↓reduceDIte, hx2, h1, h2]
            exact (H.adj_comm _ _).mp (show H.Adj _ _ from (p.2.2 ⟨x, hx2⟩).2)
          · by_cases hy1 : y ∈ T.leafNeighbors b₁
            · have hx : x = b₁ := hy1.2.eq_of_adj hxy.symm hy1.1.symm
              subst hx
              simp only [hx1, ↓reduceDIte, hx2, hy1]
              exact (p.2.1 ⟨y, hy1⟩).2
            · by_cases hy2 : y ∈ T.leafNeighbors b₂
              · have hx : x = b₂ := hy2.2.eq_of_adj hxy.symm hy2.1.symm
                subst hx
                simp only [hx1, ↓reduceDIte, hx2, hy1, hy2]
                exact (p.2.2 ⟨y, hy2⟩).2
              · simp only [hx1, ↓reduceDIte, hx2, hy1, hy2]
                exact p.1.map_adj hxy }
  left_inv f := by
    ext x
    dsimp
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨f₀, ⟨g₁, g₂⟩⟩
    dsimp
    apply Sigma.ext
    · ext x
      have h1 : x.1 ∉ T.leafNeighbors b₁ := (mem_baseVerts_iff.mp x.2).1
      have h2 : x.1 ∉ T.leafNeighbors b₂ := (mem_baseVerts_iff.mp x.2).2
      dsimp
      simp only [h1, ↓reduceDIte, h2]
    · have hb₁_eq : (if hx1 : b₁ ∈ T.leafNeighbors b₁ then (g₁ ⟨b₁, hx1⟩).1
          else if hx2 : b₁ ∈ T.leafNeighbors b₂ then (g₂ ⟨b₁, hx2⟩).1
          else f₀ ⟨b₁, mem_baseVerts_iff.mpr ⟨hx1, hx2⟩⟩) =
          f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ := by
        have h1 : b₁ ∉ T.leafNeighbors b₁ := fun h ↦ hb₁.not_isLeaf h.2
        have h2 : b₁ ∉ T.leafNeighbors b₂ := fun h ↦ hb₁.not_isLeaf h.2
        simp only [h1, ↓reduceDIte, h2]
      have hb₂_eq : (if hx1 : b₂ ∈ T.leafNeighbors b₁ then (g₁ ⟨b₂, hx1⟩).1
          else if hx2 : b₂ ∈ T.leafNeighbors b₂ then (g₂ ⟨b₂, hx2⟩).1
          else f₀ ⟨b₂, mem_baseVerts_iff.mpr ⟨hx1, hx2⟩⟩) =
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ := by
        have h1 : b₂ ∉ T.leafNeighbors b₁ := fun h ↦ hb₂.not_isLeaf h.2
        have h2 : b₂ ∉ T.leafNeighbors b₂ := fun h ↦ hb₂.not_isLeaf h.2
        simp only [h1, ↓reduceDIte, h2]
      refine prod_heq
        (congrArg (fun u ↦ ↥(T.leafNeighbors b₁) → ↥(H.neighborSet u)) hb₁_eq)
        (congrArg (fun u ↦ ↥(T.leafNeighbors b₂) → ↥(H.neighborSet u)) hb₂_eq) ?_ ?_
      · refine Function.hfunext rfl fun l _ hl ↦ ?_
        subst hl
        refine (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hb₁_eq])).mpr ?_
        simp only [l.2, ↓reduceDIte]
      · refine Function.hfunext rfl fun l _ hl ↦ ?_
        subst hl
        refine (Subtype.heq_iff_coe_eq (fun z ↦ by rw [hb₂_eq])).mpr ?_
        have h1 : l.1 ∉ T.leafNeighbors b₁ :=
          Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hne) l.2
        simp only [h1, ↓reduceDIte, l.2]

private def regroupHomDecompEquiv {T : SimpleGraph V} {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁)
    [DecidablePred (· ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂)]
    (H : SimpleGraph W) :
    (regroupLeaves T b₁ b₂ →g H) ≃
      Σ f₀ : baseTree T b₁ b₂ →g H,
        ((↥(T.leafNeighbors b₁ ∪ T.leafNeighbors b₂)) →
          H.neighborSet (f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩)) where
  toFun f :=
    ⟨{ toFun := fun x ↦ f x.1
       map_rel' := fun {a b} hadj ↦ f.map_adj ((regroupLeaves_adj_base a.2 b.2).mpr hadj) },
      fun l ↦ ⟨f l.1, f.map_adj (((regroupLeaves_adj_leaf hb₁ l.2).mpr rfl).symm)⟩⟩
  invFun p :=
    { toFun := fun x ↦
        if hx : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ then (p.2 ⟨x, hx⟩).1
        else p.1 ⟨x, by
          simp only [baseVerts, Set.mem_compl_iff]
          exact hx⟩
      map_rel' := by
        intro x y hxy
        by_cases hx : x ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂
        · have hy : y = b₁ := (regroupLeaves_adj_leaf hb₁ hx).mp hxy
          subst hy
          have hb1L : y ∉ T.leafNeighbors y ∪ T.leafNeighbors b₂ := fun h ↦
            h.elim (fun h1 ↦ hb₁.not_isLeaf h1.2) (fun h2 ↦ hb₁.not_isLeaf h2.2)
          simp only [hx, ↓reduceDIte, hb1L]
          exact (H.adj_comm _ _).mp (show H.Adj _ _ from (p.2 ⟨x, hx⟩).2)
        · by_cases hy : y ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂
          · have hxb : x = b₁ := (regroupLeaves_adj_leaf hb₁ hy).mp hxy.symm
            subst hxb
            simp only [hx, ↓reduceDIte, hy]
            exact (p.2 ⟨y, hy⟩).2
          · simp only [hx, ↓reduceDIte, hy]
            have hxS : x ∈ baseVerts T b₁ b₂ := by
              simp only [baseVerts, Set.mem_compl_iff]; exact hx
            have hyS : y ∈ baseVerts T b₁ b₂ := by
              simp only [baseVerts, Set.mem_compl_iff]; exact hy
            exact p.1.map_adj ((regroupLeaves_adj_base hxS hyS).mp hxy) }
  left_inv f := by
    ext x
    dsimp
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨f₀, g⟩
    dsimp
    apply Sigma.ext
    · ext x
      have hx : x.1 ∉ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := by
        simpa [baseVerts] using x.2
      dsimp
      simp only [hx, ↓reduceDIte]
    · have hb₁_eq : (if hx : b₁ ∈ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ then (g ⟨b₁, hx⟩).1
          else f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩) =
          f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ := by
        have h1 : b₁ ∉ T.leafNeighbors b₁ ∪ T.leafNeighbors b₂ := fun h ↦
          h.elim (fun h1 ↦ hb₁.not_isLeaf h1.2) (fun h2 ↦ hb₁.not_isLeaf h2.2)
        simp only [h1, ↓reduceDIte]
      refine Function.hfunext rfl fun l _ hl ↦ ?_
      subst hl
      refine (Subtype.heq_iff_coe_eq (fun z ↦ by dsimp; rw [hb₁_eq])).mpr ?_
      simp only [l.2, ↓reduceDIte]

/-- Number of homomorphisms from `baseTree T b₁ b₂` to `H` mapping `b₁ ↦ u` and `b₂ ↦ v`. -/
@[expose] noncomputable def baseFiberCard (T : SimpleGraph V) {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (H : SimpleGraph W) (u v : W) : ℕ :=
  Nat.card {f₀ : baseTree T b₁ b₂ →g H //
    f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
    f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v}

theorem baseFiberCard_def (T : SimpleGraph V) {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (H : SimpleGraph W) (u v : W) :
    baseFiberCard T hb₁ hb₂ H u v =
      Nat.card {f₀ : baseTree T b₁ b₂ →g H //
        f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
        f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v} := rfl

theorem sum_sum_baseFiberCard [Finite V] [Fintype W] (T : SimpleGraph V) {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (H : SimpleGraph W) :
    ∑ u : W, ∑ v : W, baseFiberCard T hb₁ hb₂ H u v = Nat.card (baseTree T b₁ b₂ →g H) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : (baseTree T b₁ b₂ →g H) ≃
      Σ u : W, Σ v : W, {f₀ : baseTree T b₁ b₂ →g H //
        f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
        f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v} :=
    { toFun := fun f₀ ↦
        ⟨f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩,
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩, ⟨f₀, rfl, rfl⟩⟩
      invFun := fun q ↦ q.2.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        rcases q with ⟨u, v, ⟨f₀, rfl, rfl⟩⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, baseFiberCard_def]

/-- Exact counting decomposition (`eq:shortcut`):
`Nat.card (T →g H)` decomposes over `(f₀ b₁, f₀ b₂) = (u, v)` with factors
`H.degree u ^ d₁ * H.degree v ^ d₂`. -/
theorem natCard_hom_eq_sum_baseTree [Finite V] [Fintype W] (T : SimpleGraph V) {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card (T →g H) = ∑ u : W, ∑ v : W,
      baseFiberCard T hb₁ hb₂ H u v *
        H.degree u ^ (T.leafNeighbors b₁).ncard *
        H.degree v ^ (T.leafNeighbors b₂).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e₁ : (T.leafNeighbors b₁ : Set V) ≃ Fin (T.leafNeighbors b₁).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₂ : (T.leafNeighbors b₂ : Set V) ≃ Fin (T.leafNeighbors b₂).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let eSigma : (Σ f₀ : baseTree T b₁ b₂ →g H,
      (T.leafNeighbors b₁ → H.neighborSet (f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩)) ×
      (T.leafNeighbors b₂ → H.neighborSet (f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩))) ≃
      Σ u : W, Σ v : W,
        {f₀ : baseTree T b₁ b₂ →g H //
          f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v} ×
        ((Fin (T.leafNeighbors b₁).ncard → H.neighborSet u) ×
         (Fin (T.leafNeighbors b₂).ncard → H.neighborSet v)) :=
    { toFun := fun ⟨f₀, g₁, g₂⟩ ↦
        ⟨f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩,
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩,
          ⟨⟨f₀, rfl, rfl⟩, ⟨fun i ↦ g₁ (e₁.symm i), fun j ↦ g₂ (e₂.symm j)⟩⟩⟩
      invFun := fun ⟨u, v, ⟨⟨f₀, h1, h2⟩, ⟨g₁, g₂⟩⟩⟩ ↦
        ⟨f₀, (fun x ↦ ⟨(g₁ (e₁ x)).1, by simp [h1]⟩,
              fun y ↦ ⟨(g₂ (e₂ y)).1, by simp [h2]⟩)⟩
      left_inv := fun ⟨f₀, g₁, g₂⟩ ↦ by
        ext x <;> simp
      right_inv := fun q ↦ by
        rcases q with ⟨u, v, ⟨⟨f₀, rfl, rfl⟩, ⟨g₁, g₂⟩⟩⟩
        dsimp
        congr 4
        · ext i; simp
        · ext j; simp }
  rw [Nat.card_congr ((treeHomDecompEquiv hb₁ hb₂ hne H).trans eSigma),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_neighborSet_eq_degree, card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card, ← baseFiberCard_def, mul_assoc]

/-- Exact counting formula (`eq:forkoff`) for `regroupLeaves T b₁ b₂`:
summing over `u` with weight `(∑ v, baseFiberCard u v) * H.degree u ^ (d₁ + d₂)`. -/
theorem natCard_hom_regroupLeaves_eq_sum_baseTree [Finite V] [Fintype W] (T : SimpleGraph V)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card (regroupLeaves T b₁ b₂ →g H) = ∑ u : W,
      (∑ v : W, baseFiberCard T hb₁ hb₂ H u v) *
        H.degree u ^ ((T.leafNeighbors b₁).ncard + (T.leafNeighbors b₂).ncard) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdisj : Disjoint (T.leafNeighbors b₁) (T.leafNeighbors b₂) :=
    disjoint_leafNeighbors_of_ne hne
  have hcard : (T.leafNeighbors b₁ ∪ T.leafNeighbors b₂).ncard =
      (T.leafNeighbors b₁).ncard + (T.leafNeighbors b₂).ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  let eL : ↥(T.leafNeighbors b₁ ∪ T.leafNeighbors b₂) ≃
      Fin ((T.leafNeighbors b₁).ncard + (T.leafNeighbors b₂).ncard) :=
    Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hcard])
  let eSigma : (Σ f₀ : baseTree T b₁ b₂ →g H,
      (↥(T.leafNeighbors b₁ ∪ T.leafNeighbors b₂) →
        H.neighborSet (f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩))) ≃
      Σ u : W, Σ v : W,
        {f₀ : baseTree T b₁ b₂ →g H //
          f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v} ×
        (Fin ((T.leafNeighbors b₁).ncard + (T.leafNeighbors b₂).ncard) → H.neighborSet u) :=
    { toFun := fun ⟨f₀, g⟩ ↦
        ⟨f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩,
          f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩,
          ⟨⟨f₀, rfl, rfl⟩, fun i ↦ g (eL.symm i)⟩⟩
      invFun := fun ⟨u, v, ⟨⟨f₀, h1, h2⟩, g⟩⟩ ↦
        ⟨f₀, fun x ↦ ⟨(g (eL x)).1, by simp [h1]⟩⟩
      left_inv := fun ⟨f₀, g⟩ ↦ by
        ext x <;> simp
      right_inv := fun q ↦ by
        rcases q with ⟨u, v, ⟨⟨f₀, rfl, rfl⟩, g⟩⟩
        dsimp
        congr 3
        ext i
        simp }
  rw [Nat.card_congr ((regroupHomDecompEquiv hb₁ H).trans eSigma),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card, ← baseFiberCard_def]

theorem baseFiberCard_comm (T : SimpleGraph V) {b₁ b₂ : V}
    (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (H : SimpleGraph W) (u v : W) :
    baseFiberCard T hb₂ hb₁ H v u = baseFiberCard T hb₁ hb₂ H u v := by
  let eV : baseVerts T b₂ b₁ ≃ baseVerts T b₁ b₂ :=
    { toFun := fun x ↦ ⟨x.1, by rw [baseVerts_comm]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [← baseVerts_comm]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : baseTree T b₂ b₁ ≃g baseTree T b₁ b₂ :=
    ⟨eV, fun {x y} ↦ by simp [baseTree_adj]; rfl⟩
  let eFib : {f₀ : baseTree T b₂ b₁ →g H //
      f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v ∧
      f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u} ≃
      {f₀ : baseTree T b₁ b₂ →g H //
        f₀ ⟨b₁, mem_baseVerts_of_isNonLeaf hb₁⟩ = u ∧
        f₀ ⟨b₂, mem_baseVerts_of_isNonLeaf hb₂⟩ = v} :=
    { toFun := fun ⟨f₀, h2, h1⟩ ↦
        ⟨f₀.comp iso.symm.toHom, h1, h2⟩
      invFun := fun ⟨f₀, h1, h2⟩ ↦
        ⟨f₀.comp iso.toHom, h2, h1⟩
      left_inv := fun ⟨f₀, _, _⟩ ↦ by ext x; rfl
      right_inv := fun ⟨f₀, _, _⟩ ↦ by ext x; rfl }
  exact Nat.card_congr eFib

/-- Swapped regrouping formula (`regroupLeaves T b₂ b₁`): summing over `v` with weight
`(∑ u, baseFiberCard u v) * H.degree v ^ (d₁ + d₂)`. -/
theorem natCard_hom_regroupLeaves_swap_eq_sum_baseTree [Finite V] [Fintype W] (T : SimpleGraph V)
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card (regroupLeaves T b₂ b₁ →g H) = ∑ v : W,
      (∑ u : W, baseFiberCard T hb₁ hb₂ H u v) *
        H.degree v ^ ((T.leafNeighbors b₁).ncard + (T.leafNeighbors b₂).ncard) := by
  rw [natCard_hom_regroupLeaves_eq_sum_baseTree T hb₂ hb₁ hne.symm H, add_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ baseFiberCard_comm T hb₁ hb₂ H u v

/-- Every finite tree with at least two non-leaf vertices admits two distinct non-leaf vertices
`b₁, b₂` that are leaves of the skeleton tree `T.induce T.leafSetᶜ`. -/
theorem exists_skeleton_two_leaves [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (h2 : 2 ≤ {u : V | T.IsNonLeaf u}.ncard) :
    ∃ b₁ b₂ : V, ∃ (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂), b₁ ≠ b₂ ∧
      (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩ ∧
      (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩ := by
  classical
  obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {u | T.IsNonLeaf u}.ncard)
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hw₀
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  have : Fintype (T.leafSetᶜ : Set V) := Fintype.ofFinite _
  have : Nontrivial (T.leafSetᶜ : Set V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_coe_set_eq, hcompl]; omega)
  have hsk := hT.isTree_induce_compl_leafSet h3
  obtain ⟨u, v, huv, hu, hv⟩ := hsk.exists_ne_and_degree_eq_one
  refine ⟨u.1, v.1, (isNonLeaf_iff_not_isLeaf hT.connected).mpr u.2,
    (isNonLeaf_iff_not_isLeaf hT.connected).mpr v.2, fun h ↦ huv (Subtype.ext h), ?_, ?_⟩
  · exact isLeaf_iff_degree_eq_one.mpr hu
  · exact isLeaf_iff_degree_eq_one.mpr hv

end LeafRegrouping

end Papers.arxiv_2408_01478
