module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03767.Formulation

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Mathematical Program Networks: Constellation Game and the 47 Network Configurations

Formalizes Section 6.2 (`examples/constellation.tex` and `example_graphs.tex`) of Forrest Laine,
*Mathematical Program Networks* (`arXiv:2404.03767v2`), under standard Lean axioms:

- **Constellation Game QPN (`constellationMPN`)**: four-node MPN on `ℝ^8 = (ℝ^2)^4` where node
  `i ∈ Fin 4` controls `constellationPos i x ∈ ℝ^2` (`constellationDecisionIndices i`), minimizes
  squared Euclidean deviations from `g i` and `r i j` (`j ≠ i`) subject to `‖p^i‖_∞ ≤ 5`
  (Section 6.2), and forms a QPN (`isQPN_constellationMPN`).
- **Transitive reduction and Node-1 symmetry**: transitively reduced digraphs
  `IsTransitivelyReduced`, equivalence with `Relation.TransGen` edge non-redundancy on acyclic
  digraphs (`isTransitivelyReduced_iff_forall_erase_transGen_ne`), valid four-node networks
  `IsValidConstellationGraph`, and Node-1-fixing isomorphism `ConstellationGraphEquiv`.
- **Complete 47-configuration classification**: explicit transcription `constellationGraph` of all
  47 TikZ networks `\graph1`–`\graph47` (`example_graphs.tex`), validity
  (`isValidConstellationGraph_constellationGraph`), pairwise non-equivalence
  (`constellationGraphEquiv_constellationGraph_iff`), and unique classification of all valid
  four-node networks (`existsUnique_constellationGraphEquiv`, `validConstellationGraphQuotEquiv`,
  `card_validConstellationGraphQuot`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03767.constellationPos`,
  `Papers.arxiv_2404_03767.constellationDecisionIndices`,
  `Papers.arxiv_2404_03767.constellationMPN`,
  `Papers.arxiv_2404_03767.isQPN_constellationMPN`.
- `Papers.arxiv_2404_03767.IsTransitivelyReduced`,
  `Papers.arxiv_2404_03767.isTransitivelyReduced_iff_forall_erase_transGen_ne`,
  `Papers.arxiv_2404_03767.IsValidConstellationGraph`,
  `Papers.arxiv_2404_03767.ConstellationGraphEquiv`,
  `Papers.arxiv_2404_03767.equivalence_constellationGraphEquiv`.
- `Papers.arxiv_2404_03767.constellationGraphEdges`,
  `Papers.arxiv_2404_03767.constellationGraph`,
  `Papers.arxiv_2404_03767.isValidConstellationGraph_constellationGraph`,
  `Papers.arxiv_2404_03767.constellationGraphEquiv_constellationGraph_iff`,
  `Papers.arxiv_2404_03767.existsUnique_constellationGraphEquiv`,
  `Papers.arxiv_2404_03767.validConstellationGraphQuotEquiv`,
  `Papers.arxiv_2404_03767.card_validConstellationGraphQuot`.

## Source correspondence

- `examples/constellation.tex:15-31, 155-162`:
  `constellationPos`, `constellationDecisionIndices`, `constellationMPN`,
  `isQPN_constellationMPN`.
- `examples/constellation.tex:163-176`: `IsTransitivelyReduced`, `IsValidConstellationGraph`,
  `isTransitivelyReduced_iff_forall_erase_transGen_ne`, `ConstellationGraphEquiv`.
- `examples/constellation.tex:54-154, 175-176` and
  `example_graphs.tex:1-425`: `constellationGraph`,
  `isValidConstellationGraph_constellationGraph`,
  `constellationGraphEquiv_constellationGraph_iff`, `existsUnique_constellationGraphEquiv`,
  `validConstellationGraphQuotEquiv`, `card_validConstellationGraphQuot`.
-/

public section

namespace Papers.arxiv_2404_03767

open Relation Set

/-! ### 1. Constellation Game Mathematical Program Network -/

private def constellationPosLM (i : Fin 4) :
    EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun c : Fin 2 ↦ x ⟨2 * i.1 + c.1, by omega⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Continuous linear extraction of node `i`'s planar position `p^i = (x_{2i}, x_{2i+1}) ∈ ℝ^2`
from the joint state `x ∈ ℝ^8` of the four-node constellation game. -/
noncomputable def constellationPos (i : Fin 4) :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (constellationPosLM i).toContinuousLinearMap

@[simp, grind =] theorem constellationPos_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 8))
    (c : Fin 2) : constellationPos i x c = x ⟨2 * i.1 + c.1, by omega⟩ := by rfl

/-- Explicit `WithLp.toLp` representation of `constellationPos i x`. -/
theorem constellationPos_eq_toLp (i : Fin 4) (x : EuclideanSpace ℝ (Fin 8)) :
    constellationPos i x = WithLp.toLp 2 fun c : Fin 2 ↦ x ⟨2 * i.1 + c.1, by omega⟩ := by rfl

/-- Private decision coordinate index set `J^i = {2i, 2i + 1} ⊆ Fin 8` of node `i ∈ Fin 4`. -/
def constellationDecisionIndices (i : Fin 4) : Finset (Fin 8) :=
  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}

theorem constellationDecisionIndices_def (i : Fin 4) :
    constellationDecisionIndices i = {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by rfl

@[simp, grind =] theorem mem_constellationDecisionIndices_iff {i : Fin 4} {j : Fin 8} :
    j ∈ constellationDecisionIndices i ↔ j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 := by
  simp only [constellationDecisionIndices, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- Distinct nodes in the constellation game control disjoint decision index sets. -/
theorem disjoint_constellationDecisionIndices {i₁ i₂ : Fin 4} (hne : i₁ ≠ i₂) :
    Disjoint (constellationDecisionIndices i₁) (constellationDecisionIndices i₂) := by
  rw [Finset.disjoint_left]; intro j hj₁ hj₂
  rw [mem_constellationDecisionIndices_iff] at hj₁ hj₂; exact hne (Fin.ext (by omega))

/-- The four private decision index sets `J^0, J^1, J^2, J^3` cover `Fin 8`. -/
theorem biUnion_constellationDecisionIndices :
    Finset.univ.biUnion constellationDecisionIndices = Finset.univ := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
    mem_constellationDecisionIndices_iff]; exact ⟨⟨j.1 / 2, by omega⟩, by dsimp; omega⟩

/-- Four-node Constellation Game Mathematical Program Network on `ℝ^8` parameterized by target
locations `g : Fin 4 → ℝ^2`, target relative displacements `r : Fin 4 → Fin 4 → ℝ^2`, and network
digraph `G : Digraph (Fin 4)`. -/
noncomputable def constellationMPN (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) : MPN 4 8 where
  nodes i :=
    { cost x := ‖constellationPos i x - g i‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i, ‖constellationPos j x - constellationPos i x - r i j‖ ^ 2
      feasibleSet := {x | ∀ c : Fin 2, |constellationPos i x c| ≤ 5}
      decisionIndices := constellationDecisionIndices i }
  graph := G

theorem constellationMPN_def (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) :
    constellationMPN g r G = { nodes := fun i ↦
      { cost x := ‖constellationPos i x - g i‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i, ‖constellationPos j x - constellationPos i x - r i j‖ ^ 2
        feasibleSet := {x | ∀ c : Fin 2, |constellationPos i x c| ≤ 5}
        decisionIndices := constellationDecisionIndices i }, graph := G } := by rfl

@[simp, grind =] theorem constellationMPN_graph (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) :
    (constellationMPN g r G).graph = G := by rfl

@[simp, grind =] theorem constellationMPN_cost (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4))
    (i : Fin 4) (x : EuclideanSpace ℝ (Fin 8)) :
    ((constellationMPN g r G).nodes i).cost x = ‖constellationPos i x - g i‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i, ‖constellationPos j x - constellationPos i x - r i j‖ ^ 2 := by
  rfl

@[simp, grind =] theorem constellationMPN_feasibleSet (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) (i : Fin 4) :
    ((constellationMPN g r G).nodes i).feasibleSet =
      {x | ∀ c : Fin 2, |constellationPos i x c| ≤ 5} := by rfl

@[simp, grind =] theorem constellationMPN_decisionIndices (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) (i : Fin 4) :
    ((constellationMPN g r G).nodes i).decisionIndices = constellationDecisionIndices i := by rfl

private lemma isQuadraticFunc_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ j ∈ s, IsQuadraticFunc (f j)) :
    IsQuadraticFunc (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using isQuadraticFunc_const (E := E) 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_sq_affine_combo_le {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (v : F) (x y : E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖A (a • x + b • y) - v‖ ^ 2 ≤ a * ‖A x - v‖ ^ 2 + b * ‖A y - v‖ ^ 2 := by
  have hcomb : A (a • x + b • y) - v = a • (A x - v) + b • (A y - v) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab,
      one_smul]
  have htri : ‖A (a • x + b • y) - v‖ ≤ a * ‖A x - v‖ + b * ‖A y - v‖ := by
    rw [hcomb]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdiff : a * ‖A x - v‖ ^ 2 + b * ‖A y - v‖ ^ 2 - (a * ‖A x - v‖ + b * ‖A y - v‖) ^ 2 =
      a * b * (‖A x - v‖ - ‖A y - v‖) ^ 2 := by
    rw [← mul_one (a * _), ← mul_one (b * _), ← hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖A x - v‖ - ‖A y - v‖)),
    norm_nonneg (A (a • x + b • y) - v)]

private lemma recombineByIndices_combo {n : ℕ} (I : Finset (Fin n))
    (x y xStar : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    recombineByIndices I (a • x + b • y) xStar =
      a • recombineByIndices I x xStar + b • recombineByIndices I y xStar := by
  ext k; by_cases hk : k ∈ I; · simp [hk]
  simp only [recombineByIndices_apply, hk, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; rw [← add_mul, hab, one_mul]

/-- Each node's box constraint `{x | ∀ c, |constellationPos i x c| ≤ 5}` is a closed convex
polyhedron. -/
theorem isConvexPolyhedron_constellationMPN_feasibleSet
    (g : Fin 4 → EuclideanSpace ℝ (Fin 2)) (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (G : Digraph (Fin 4)) (i : Fin 4) :
    TauCeti.IsConvexPolyhedron ((constellationMPN g r G).nodes i).feasibleSet := by
  let coordCLM (c : Fin 2) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp (constellationPos i)
  let affConstraint : Fin 2 × Bool → (EuclideanSpace ℝ (Fin 8) →ᴬ[ℝ] ℝ)
    | (c, false) => ContinuousAffineMap.const ℝ _ (-5 : ℝ) - (coordCLM c).toContinuousAffineMap
    | (c, true) => (coordCLM c).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (5 : ℝ)
  have heq : ((constellationMPN g r G).nodes i).feasibleSet =
      {x | ∀ p : Fin 2 × Bool, affConstraint p x ≤ 0} := by
    ext x; simp only [constellationMPN_feasibleSet, Set.mem_ofPred_eq, Prod.forall,
      Bool.forall_bool]; refine forall_congr' fun c ↦ ?_
    change |constellationPos i x c| ≤ 5 ↔
      -5 - constellationPos i x c ≤ 0 ∧ constellationPos i x c - 5 ≤ 0
    rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_forall affConstraint

/-- Every Constellation Game MPN is a Quadratic Program Network (`MPN.IsQPN`). -/
theorem isQPN_constellationMPN (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (G : Digraph (Fin 4)) :
    (constellationMPN g r G).IsQPN := by
  rw [MPN.isQPN_iff]; intro i
  refine ⟨?_, ?_, Convex.IsMixedPolyhedron.of_isConvexPolyhedron
    (isConvexPolyhedron_constellationMPN_feasibleSet g r G i)⟩
  · refine (isQuadraticFunc_norm_sq_comp
        ((constellationPos i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (g i))).add
      (isQuadraticFunc_finset_sum _ _ fun j _ ↦ ?_)
    let A : EuclideanSpace ℝ (Fin 8) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (constellationPos j - constellationPos i).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ _ (r i j)
    have hA : (fun x ↦ ‖constellationPos j x - constellationPos i x - r i j‖ ^ 2) =
        fun x ↦ ‖A x‖ ^ 2 := by
      ext x; change ‖constellationPos j x - constellationPos i x - r i j‖ ^ 2 =
        ‖(constellationPos j - constellationPos i) x - r i j‖ ^ 2; rw [sub_apply]
    exact hA ▸ isQuadraticFunc_norm_sq_comp A
  · intro xStar; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, MPN.recombine_def, recombineByIndices_combo _ x y xStar hab,
      constellationMPN_cost]
    set s := Finset.univ.erase i
    set rx := recombineByIndices ((constellationMPN g r G).descendantDecisionIndices i) x xStar
    set ry := recombineByIndices ((constellationMPN g r G).descendantDecisionIndices i) y xStar
    have h0 := norm_sq_affine_combo_le (constellationPos i) (g i) rx ry ha hb hab
    have hsum : ∑ j ∈ s, ‖constellationPos j (a • rx + b • ry) -
          constellationPos i (a • rx + b • ry) - r i j‖ ^ 2 ≤
        a * ∑ j ∈ s, ‖constellationPos j rx - constellationPos i rx - r i j‖ ^ 2 +
          b * ∑ j ∈ s, ‖constellationPos j ry - constellationPos i ry - r i j‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [sub_apply] using
        norm_sq_affine_combo_le (constellationPos j - constellationPos i) (r i j) rx ry ha hb hab
    linarith

/-! ### 2. Transitive Reduction and Node-1 Constellation Equivalence -/

/-- A digraph `D` is *transitively reduced* if no directed edge `(u, v)` is bypassed by an edge
`u → w` followed by a nonempty directed walk `w →+ v`. -/
def IsTransitivelyReduced {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v, D.Adj u v → ¬ ∃ w, D.Adj u w ∧ TransGen D.Adj w v

theorem isTransitivelyReduced_def {V : Type*} (D : Digraph V) :
    IsTransitivelyReduced D = ∀ u v, D.Adj u v → ¬ ∃ w, D.Adj u w ∧ TransGen D.Adj w v := by rfl

@[simp, grind =] theorem isTransitivelyReduced_iff {V : Type*} {D : Digraph V} :
    IsTransitivelyReduced D ↔ ∀ u v, D.Adj u v → ¬ ∃ w, D.Adj u w ∧ TransGen D.Adj w v := by rfl

/-- On an acyclic digraph `D`, `IsTransitivelyReduced D` holds if and only if removing any single
edge `(u, v)` strictly alters the positive-length reachability relation `Relation.TransGen`. -/
theorem isTransitivelyReduced_iff_forall_erase_transGen_ne {V : Type*} {D : Digraph V}
    (hacyc : D.IsAcyclic) :
    IsTransitivelyReduced D ↔ ∀ u v, D.Adj u v →
      TransGen (fun x y ↦ D.Adj x y ∧ ¬ (x = u ∧ y = v)) ≠ TransGen D.Adj := by
  constructor
  · intro hTR u v huv heq
    obtain ⟨w, ⟨huw, hne_uv⟩, hwv⟩ := TransGen.head'_iff.mp (heq ▸ TransGen.single huv)
    rcases reflTransGen_iff_eq_or_transGen.mp (ReflTransGen.mono (fun _ _ h ↦ h.1) w v hwv) with
      rfl | hwv_pos
    · exact hne_uv ⟨rfl, rfl⟩
    · exact hTR u v huv ⟨w, huw, hwv_pos⟩
  · intro hne u v huv ⟨w, huw, hwv⟩; apply hne u v huv
    let R' : V → V → Prop := fun x y ↦ D.Adj x y ∧ ¬ (x = u ∧ y = v)
    have huw' : R' u w := ⟨huw, fun ⟨_, hw⟩ ↦ hacyc v (hw ▸ hwv)⟩
    have hw_walk : ∀ {z : V}, TransGen D.Adj w z → TransGen R' w z := fun htr ↦ by
      induction htr with
      | single h_wz => exact .single ⟨h_wz, fun ⟨h₁, _⟩ ↦ hacyc.isLoopless u (h₁ ▸ huw)⟩
      | @tail x _ h_wx h_xz ih =>
        exact ih.tail ⟨h_xz, fun ⟨h₁, _⟩ ↦ hacyc u ((TransGen.single huw).trans (h₁ ▸ h_wx))⟩
    have huv_R' : TransGen R' u v := TransGen.head huw' (hw_walk hwv)
    ext x y; change TransGen R' x y ↔ TransGen D.Adj x y
    refine ⟨fun h ↦ TransGen.mono (fun _ _ h' ↦ h'.1) x y h, fun h ↦ ?_⟩
    induction h with
    | @single b hab =>
      if he : x = u ∧ b = v then rw [he.1, he.2]; exact huv_R' else exact .single ⟨hab, he⟩
    | @tail b c _ hbc ih =>
      if he : b = u ∧ c = v then rw [he.1] at ih; rw [he.2]; exact ih.trans huv_R'
      else exact ih.tail ⟨hbc, he⟩

/-- A four-node network `D : Digraph (Fin 4)` is a *valid constellation configuration* if it is
both acyclic and transitively reduced. -/
def IsValidConstellationGraph (D : Digraph (Fin 4)) : Prop :=
  D.IsAcyclic ∧ IsTransitivelyReduced D

theorem isValidConstellationGraph_def (D : Digraph (Fin 4)) :
    IsValidConstellationGraph D = (D.IsAcyclic ∧ IsTransitivelyReduced D) := by rfl

@[simp, grind =] theorem isValidConstellationGraph_iff {D : Digraph (Fin 4)} :
    IsValidConstellationGraph D ↔ D.IsAcyclic ∧ IsTransitivelyReduced D := by rfl

/-- Two four-node networks `D₁` and `D₂` are equivalent from Node 1's perspective (`0 : Fin 4`) if
some permutation of `Fin 4` fixing `0` carries `D₁` isomorphically onto `D₂`. -/
def ConstellationGraphEquiv (D₁ D₂ : Digraph (Fin 4)) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ ∀ u v, D₂.Adj (σ u) (σ v) ↔ D₁.Adj u v

theorem constellationGraphEquiv_def (D₁ D₂ : Digraph (Fin 4)) :
    ConstellationGraphEquiv D₁ D₂ =
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ ∀ u v, D₂.Adj (σ u) (σ v) ↔ D₁.Adj u v := by rfl

theorem constellationGraphEquiv_iff {D₁ D₂ : Digraph (Fin 4)} :
    ConstellationGraphEquiv D₁ D₂ ↔
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ ∀ u v, D₂.Adj (σ u) (σ v) ↔ D₁.Adj u v := by rfl

/-- Reflexivity of `ConstellationGraphEquiv`. -/
theorem ConstellationGraphEquiv.refl (D : Digraph (Fin 4)) : ConstellationGraphEquiv D D :=
  ⟨Equiv.refl (Fin 4), rfl, fun _ _ ↦ .rfl⟩

/-- Symmetry of `ConstellationGraphEquiv`. -/
theorem ConstellationGraphEquiv.symm {D₁ D₂ : Digraph (Fin 4)}
    (h : ConstellationGraphEquiv D₁ D₂) : ConstellationGraphEquiv D₂ D₁ := by
  obtain ⟨σ, h0, hadj⟩ := h
  refine ⟨σ.symm, σ.symm_apply_eq.mpr h0.symm, fun u v ↦ ?_⟩
  simpa only [σ.apply_symm_apply] using (hadj (σ.symm u) (σ.symm v)).symm

/-- Transitivity of `ConstellationGraphEquiv`. -/
theorem ConstellationGraphEquiv.trans {D₁ D₂ D₃ : Digraph (Fin 4)}
    (h₁₂ : ConstellationGraphEquiv D₁ D₂) (h₂₃ : ConstellationGraphEquiv D₂ D₃) :
    ConstellationGraphEquiv D₁ D₃ := by
  obtain ⟨σ₁, h0₁, hadj₁⟩ := h₁₂; obtain ⟨σ₂, h0₂, hadj₂⟩ := h₂₃
  exact ⟨σ₁.trans σ₂, by simp [h0₁, h0₂], fun u v ↦ (hadj₂ (σ₁ u) (σ₁ v)).trans (hadj₁ u v)⟩

/-- `ConstellationGraphEquiv` is an equivalence relation on `Digraph (Fin 4)`. -/
theorem equivalence_constellationGraphEquiv : Equivalence ConstellationGraphEquiv :=
  ⟨ConstellationGraphEquiv.refl, ConstellationGraphEquiv.symm, ConstellationGraphEquiv.trans⟩

private lemma transGen_map_iff_of_perm {V : Type*} {D₁ D₂ : Digraph V} (σ : Equiv.Perm V)
    (hadj : ∀ u v, D₂.Adj (σ u) (σ v) ↔ D₁.Adj u v) {u v : V} :
    TransGen D₂.Adj (σ u) (σ v) ↔ TransGen D₁.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    induction h with
    | single huv => exact .single ((hadj _ _).mpr huv)
    | tail _ hbc ih => exact ih.tail ((hadj _ _).mpr hbc)⟩
  have hgen : ∀ {a b : V}, TransGen D₂.Adj a b → TransGen D₁.Adj (σ.symm a) (σ.symm b) := by
    intro a b ht; induction ht with
    | @single y hxy => exact .single ((hadj _ _).mp
        ((σ.apply_symm_apply a).symm ▸ (σ.apply_symm_apply y).symm ▸ hxy))
    | @tail y z _ hyz ih => exact ih.tail ((hadj _ _).mp
        ((σ.apply_symm_apply y).symm ▸ (σ.apply_symm_apply z).symm ▸ hyz))
  simpa only [σ.symm_apply_apply] using hgen h

/-- `ConstellationGraphEquiv` preserves and reflects directed acyclicity. -/
theorem ConstellationGraphEquiv.isAcyclic_iff {D₁ D₂ : Digraph (Fin 4)}
    (h : ConstellationGraphEquiv D₁ D₂) : D₁.IsAcyclic ↔ D₂.IsAcyclic := by
  obtain ⟨σ, _, hadj⟩ := h; simp only [Digraph.isAcyclic_iff]
  exact ⟨fun h₁ v hv ↦ h₁ (σ.symm v) ((transGen_map_iff_of_perm σ hadj).mp
      (by simpa only [σ.apply_symm_apply] using hv)),
    fun h₂ u hu ↦ h₂ (σ u) ((transGen_map_iff_of_perm σ hadj).mpr hu)⟩

/-- `ConstellationGraphEquiv` preserves and reflects `IsTransitivelyReduced`. -/
theorem ConstellationGraphEquiv.isTransitivelyReduced_iff {D₁ D₂ : Digraph (Fin 4)}
    (h : ConstellationGraphEquiv D₁ D₂) :
    IsTransitivelyReduced D₁ ↔ IsTransitivelyReduced D₂ := by
  obtain ⟨σ, _, hadj⟩ := h
  refine ⟨fun h₁ u v huv ⟨w, huw, hwv⟩ ↦ ?_, fun h₂ u v huv ⟨w, huw, hwv⟩ ↦
    h₂ (σ u) (σ v) ((hadj u v).mpr huv)
      ⟨σ w, (hadj u w).mpr huw, (transGen_map_iff_of_perm σ hadj).mpr hwv⟩⟩
  exact h₁ (σ.symm u) (σ.symm v)
    ((hadj _ _).mp ((σ.apply_symm_apply u).symm ▸ (σ.apply_symm_apply v).symm ▸ huv))
    ⟨σ.symm w, (hadj _ _).mp ((σ.apply_symm_apply u).symm ▸ (σ.apply_symm_apply w).symm ▸ huw),
     (transGen_map_iff_of_perm σ hadj).mp
       ((σ.apply_symm_apply w).symm ▸ (σ.apply_symm_apply v).symm ▸ hwv)⟩

/-- `ConstellationGraphEquiv` preserves and reflects `IsValidConstellationGraph`. -/
theorem ConstellationGraphEquiv.isValidConstellationGraph_iff {D₁ D₂ : Digraph (Fin 4)}
    (h : ConstellationGraphEquiv D₁ D₂) :
    IsValidConstellationGraph D₁ ↔ IsValidConstellationGraph D₂ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h.isAcyclic_iff.mp h1, h.isTransitivelyReduced_iff.mp h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h.isAcyclic_iff.mpr h1, h.isTransitivelyReduced_iff.mpr h2⟩⟩

/-! ### 3. The 47 Explicit Constellation Networks and Complete Classification -/

private def constellationGraphEdgesTable : List (List (Fin 4 × Fin 4)) := [
  [], [(0, 1)], [(1, 2)], [(1, 0)], [(0, 1), (0, 2)], [(0, 1), (1, 2)], [(0, 1), (2, 0)],
  [(2, 1), (0, 1)], [(0, 1), (2, 3)], [(1, 3), (1, 2)], [(1, 0), (1, 2)], [(2, 0), (1, 2)],
  [(2, 3), (1, 2)], [(3, 0), (1, 2)], [(3, 2), (1, 2)], [(2, 0), (1, 0)],
  [(0, 1), (0, 2), (0, 3)], [(1, 3), (0, 1), (0, 2)], [(0, 1), (3, 0), (0, 2)],
  [(0, 1), (3, 1), (0, 2)], [(1, 3), (0, 1), (1, 2)], [(0, 1), (2, 3), (1, 2)],
  [(0, 1), (3, 0), (1, 2)], [(0, 1), (3, 1), (1, 2)], [(0, 1), (3, 2), (1, 2)],
  [(0, 1), (2, 0), (2, 3)], [(0, 1), (2, 0), (3, 0)], [(0, 1), (2, 0), (3, 1)],
  [(0, 1), (2, 0), (3, 2)], [(2, 1), (0, 1), (2, 3)], [(2, 1), (0, 1), (3, 1)],
  [(2, 1), (0, 1), (3, 2)], [(1, 3), (1, 0), (1, 2)], [(1, 3), (2, 0), (1, 2)],
  [(1, 0), (2, 3), (1, 2)], [(3, 0), (1, 0), (1, 2)], [(3, 1), (1, 0), (1, 2)],
  [(3, 2), (1, 0), (1, 2)], [(2, 0), (3, 0), (1, 2)], [(2, 0), (3, 1), (1, 2)],
  [(2, 0), (3, 2), (1, 2)], [(2, 0), (3, 0), (1, 0)], [(1, 3), (0, 1), (0, 2), (2, 3)],
  [(0, 1), (3, 1), (0, 2), (3, 2)], [(0, 1), (2, 0), (3, 1), (2, 3)],
  [(1, 3), (2, 0), (3, 0), (1, 2)], [(3, 0), (3, 2), (1, 0), (1, 2)]]

/-- Explicit directed edge lists for the 47 four-node constellation networks `\graph1`–`\graph47`
(converting 1-indexed TikZ nodes `1..4` to `0..3` in `Fin 4`, with yellow node `1` at `0`). -/
def constellationGraphEdges (k : Fin 47) : List (Fin 4 × Fin 4) :=
  constellationGraphEdgesTable.getD k.1 []

/-- The `k`-th explicit constellation network `constellationGraph k : Digraph (Fin 4)`
(`k : Fin 47`), corresponding to `\graph{k+1}` in `example_graphs.tex`. -/
def constellationGraph (k : Fin 47) : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ constellationGraphEdges k

theorem constellationGraph_def (k : Fin 47) :
    constellationGraph k = ⟨fun u v ↦ (u, v) ∈ constellationGraphEdges k⟩ := by rfl

@[simp, grind =] theorem constellationGraph_adj (k : Fin 47) (u v : Fin 4) :
    (constellationGraph k).Adj u v ↔ (u, v) ∈ constellationGraphEdges k := by rfl

/-- Configuration `0` (`\graph1`, the Nash configuration) is the edgeless digraph `⊥`. -/
@[simp] theorem constellationGraph_zero : constellationGraph 0 = ⊥ := by
  have h0 : constellationGraphEdges 0 = [] := rfl
  ext u v; simp [h0]

private def forallFin4 (p : Fin 4 → Bool) : Bool := p 0 && p 1 && p 2 && p 3
private def existsFin4 (p : Fin 4 → Bool) : Bool := p 0 || p 1 || p 2 || p 3
private def stepBool (A B : Fin 4 → Fin 4 → Bool) (u v : Fin 4) : Bool :=
  existsFin4 fun w ↦ A u w && B w v
private lemma forallFin4_eq_true_iff {p : Fin 4 → Bool} :
    forallFin4 p = true ↔ ∀ x : Fin 4, p x = true := by
  simp only [forallFin4, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ x ↦ by fin_cases x <;> assumption,
    fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩
private lemma existsFin4_eq_true_iff {p : Fin 4 → Bool} :
    existsFin4 p = true ↔ ∃ x : Fin 4, p x = true := by
  simp only [existsFin4, Bool.or_eq_true]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ by
    fin_cases x; exacts [.inl (.inl (.inl hx)), .inl (.inl (.inr hx)), .inl (.inr hx), .inr hx]⟩
  rcases h with (((h0 | h1) | h2) | h3); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩]
private lemma stepBool_eq_true_iff {A B : Fin 4 → Fin 4 → Bool} {u v : Fin 4} :
    stepBool A B u v = true ↔ ∃ w : Fin 4, A u w = true ∧ B w v = true := by
  simp [stepBool, existsFin4_eq_true_iff, Bool.and_eq_true]
private def transBool (A : Fin 4 → Fin 4 → Bool) (u v : Fin 4) : Bool :=
  let A2 := stepBool A A; let A3 := stepBool A A2; let A4 := stepBool A A3
  A u v || A2 u v || A3 u v || A4 u v

private lemma transBool_eq_true_iff {A : Fin 4 → Fin 4 → Bool} {u v : Fin 4} :
    transBool A u v = true ↔ TransGen (fun x y ↦ A x y = true) u v := by
  let R : Fin 4 → Fin 4 → Prop := fun x y ↦ A x y = true
  have h1 : ∀ {x y}, A x y = true → transBool A x y = true := fun h ↦ by simp [transBool, h]
  have h2 : ∀ {x z y}, A x z = true → A z y = true → transBool A x y = true := fun hxz hzy ↦ by
    simp [transBool, stepBool_eq_true_iff.mpr ⟨_, hxz, hzy⟩]
  have h3 : ∀ {x a b y}, A x a = true → A a b = true → A b y = true → transBool A x y = true :=
    fun hxa hab hby ↦ by
      simp [transBool, stepBool_eq_true_iff.mpr ⟨_, hxa, stepBool_eq_true_iff.mpr ⟨_, hab, hby⟩⟩]
  have h4 : ∀ {x a b c y}, A x a = true → A a b = true → A b c = true → A c y = true →
      transBool A x y = true := fun hxa hab hbc hcy ↦ by
    simp [transBool, stepBool_eq_true_iff.mpr
      ⟨_, hxa, stepBool_eq_true_iff.mpr ⟨_, hab, stepBool_eq_true_iff.mpr ⟨_, hbc, hcy⟩⟩⟩]
  refine ⟨fun h ↦ ?_, fun htr ↦ ?_⟩
  · simp only [transBool, Bool.or_eq_true] at h; rcases h with (((hA1 | hA2) | hA3) | hA4)
    · exact TransGen.single (r := R) hA1
    · obtain ⟨_, h₁, h₂⟩ := stepBool_eq_true_iff.mp hA2
      exact (TransGen.single (r := R) h₁).tail h₂
    · obtain ⟨_, h₁, hs2⟩ := stepBool_eq_true_iff.mp hA3
      obtain ⟨_, h₂, h₃⟩ := stepBool_eq_true_iff.mp hs2
      exact ((TransGen.single (r := R) h₁).tail h₂).tail h₃
    · obtain ⟨_, h₁, hs3⟩ := stepBool_eq_true_iff.mp hA4
      obtain ⟨_, h₂, hs2⟩ := stepBool_eq_true_iff.mp hs3
      obtain ⟨_, h₃, h₄⟩ := stepBool_eq_true_iff.mp hs2
      exact (((TransGen.single (r := R) h₁).tail h₂).tail h₃).tail h₄
  · induction htr with
    | single hab => exact h1 hab
    | @tail w z _ hwz ih =>
      simp only [transBool, Bool.or_eq_true] at ih; rcases ih with (((hA1 | hA2) | hA3) | hA4)
      · exact h2 hA1 hwz
      · obtain ⟨_, ha₁, ha₂⟩ := stepBool_eq_true_iff.mp hA2; exact h3 ha₁ ha₂ hwz
      · obtain ⟨_, ha, hs2⟩ := stepBool_eq_true_iff.mp hA3
        obtain ⟨_, hb₁, hb₂⟩ := stepBool_eq_true_iff.mp hs2; exact h4 ha hb₁ hb₂ hwz
      · obtain ⟨x₁, hx₀₁, hs3⟩ := stepBool_eq_true_iff.mp hA4
        obtain ⟨x₂, hx₁₂, hs2⟩ := stepBool_eq_true_iff.mp hs3
        obtain ⟨x₃, hx₂₃, hx₃₄⟩ := stepBool_eq_true_iff.mp hs2
        if e01 : u = x₁ then subst e01; exact h4 hx₁₂ hx₂₃ hx₃₄ hwz
        else if e02 : u = x₂ then subst e02; exact h3 hx₂₃ hx₃₄ hwz
        else if e03 : u = x₃ then subst e03; exact h2 hx₃₄ hwz
        else if e04 : u = w then subst e04; exact h1 hwz
        else if e12 : x₁ = x₂ then subst e12; exact h4 hx₀₁ hx₂₃ hx₃₄ hwz
        else if e13 : x₁ = x₃ then subst e13; exact h3 hx₀₁ hx₃₄ hwz
        else if e14 : x₁ = w then subst e14; exact h2 hx₀₁ hwz
        else if e23 : x₂ = x₃ then subst e23; exact h4 hx₀₁ hx₁₂ hx₃₄ hwz
        else if e24 : x₂ = w then subst e24; exact h3 hx₀₁ hx₁₂ hwz
        else if e34 : x₃ = w then subst e34; exact h4 hx₀₁ hx₁₂ hx₂₃ hwz
        else exfalso; simp only [Fin.ext_iff] at e01 e02 e03 e04 e12 e13 e14 e23 e24 e34; omega

private def isAcyclicBool (A : Fin 4 → Fin 4 → Bool) : Bool := forallFin4 fun v ↦ !transBool A v v
private def isTransRedBool (A : Fin 4 → Fin 4 → Bool) : Bool :=
  forallFin4 fun u ↦ forallFin4 fun v ↦ !A u v || !existsFin4 fun w ↦ A u w && transBool A w v
private lemma isAcyclicBool_eq_true_iff {A : Fin 4 → Fin 4 → Bool} {D : Digraph (Fin 4)}
    (hD : ∀ u v, D.Adj u v ↔ A u v = true) : isAcyclicBool A = true ↔ D.IsAcyclic := by
  have hEq : D.Adj = fun u v ↦ A u v = true := funext fun u ↦ funext fun v ↦ propext (hD u v)
  simp only [isAcyclicBool, forallFin4_eq_true_iff, Digraph.isAcyclic_iff, hEq, Bool.not_eq_true']
  exact forall_congr' fun _ ↦ by rw [← Bool.not_eq_true, transBool_eq_true_iff]
private lemma isTransRedBool_eq_true_iff {A : Fin 4 → Fin 4 → Bool} {D : Digraph (Fin 4)}
    (hD : ∀ u v, D.Adj u v ↔ A u v = true) :
    isTransRedBool A = true ↔ IsTransitivelyReduced D := by
  have hEq : D.Adj = fun u v ↦ A u v = true := funext fun u ↦ funext fun v ↦ propext (hD u v)
  simp only [isTransRedBool, forallFin4_eq_true_iff, isTransitivelyReduced_iff, hEq,
    Bool.or_eq_true, Bool.not_eq_true']
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  cases A u v <;>
    simp [← Bool.not_eq_true, existsFin4_eq_true_iff, Bool.and_eq_true, transBool_eq_true_iff]
private def constellationAdjBool (k : Fin 47) (u v : Fin 4) : Bool :=
  (constellationGraphEdges k).contains (u, v)
private lemma constellationGraph_adj_iff_bool (k : Fin 47) (u v : Fin 4) :
    (constellationGraph k).Adj u v ↔ constellationAdjBool k u v = true := by
  simp [constellationGraph, constellationAdjBool]

/-- Every one of the 47 explicit networks `constellationGraph k` is acyclic and transitively
reduced. -/
theorem isValidConstellationGraph_constellationGraph (k : Fin 47) :
    IsValidConstellationGraph (constellationGraph k) := by
  have hk := (by decide : ∀ j : Fin 47,
    (isAcyclicBool (constellationAdjBool j) && isTransRedBool (constellationAdjBool j)) = true) k
  rw [Bool.and_eq_true] at hk
  exact ⟨(isAcyclicBool_eq_true_iff (constellationGraph_adj_iff_bool k)).mp hk.1,
    (isTransRedBool_eq_true_iff (constellationGraph_adj_iff_bool k)).mp hk.2⟩

private def permFix0 : Fin 6 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.refl (Fin 4) | ⟨1, _⟩ => Equiv.swap 2 3 | ⟨2, _⟩ => Equiv.swap 1 2
  | ⟨3, _⟩ => (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  | ⟨4, _⟩ => (Equiv.swap 1 2).trans (Equiv.swap 2 3) | ⟨5, _⟩ => Equiv.swap 1 3
private lemma permFix0_zero (p : Fin 6) : permFix0 p 0 = 0 := by fin_cases p <;> decide
private def codeFix0 (σ : Equiv.Perm (Fin 4)) : Fin 6 :=
  if σ 1 = 1 then if σ 2 = 2 then 0 else 1
  else if σ 1 = 2 then if σ 2 = 1 then 2 else 3 else if σ 2 = 1 then 4 else 5
private lemma eq_permFix0_codeFix0 {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0) :
    σ = permFix0 (codeFix0 σ) := by
  have h01 : (0 : Fin 4) ≠ σ 1 := h0 ▸ σ.injective.ne (by decide)
  have h02 : (0 : Fin 4) ≠ σ 2 := h0 ▸ σ.injective.ne (by decide)
  have h03 : (0 : Fin 4) ≠ σ 3 := h0 ▸ σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  generalize ha : σ 1 = a at h01 h12 h13; generalize hb : σ 2 = b at h02 h12 h23
  generalize hc : σ 3 = c at h03 h13 h23; fin_cases a; · exact (h01 rfl).elim
  all_goals
    fin_cases b <;> try exact (h02 rfl).elim
    all_goals try exact (h12 rfl).elim
    all_goals
      fin_cases c <;> try exact (h03 rfl).elim
      all_goals try exact (h13 rfl).elim
      all_goals try exact (h23 rfl).elim
      ext x; fin_cases x <;> simp [codeFix0, h0, ha, hb, hc, permFix0, Equiv.swap_apply_def]

private def pullbackBool (σ : Equiv.Perm (Fin 4)) (A : Fin 4 → Fin 4 → Bool)
    (u v : Fin 4) : Bool := A (σ u) (σ v)
private def mask12 (A : Fin 4 → Fin 4 → Bool) : ℕ :=
  (if A 0 1 then 1 else 0) + (if A 0 2 then 2 else 0) + (if A 0 3 then 4 else 0) +
    (if A 1 0 then 8 else 0) + (if A 1 2 then 16 else 0) + (if A 1 3 then 32 else 0) +
    (if A 2 0 then 64 else 0) + (if A 2 1 then 128 else 0) + (if A 2 3 then 256 else 0) +
    (if A 3 0 then 512 else 0) + (if A 3 1 then 1024 else 0) + (if A 3 2 then 2048 else 0)
private def canonMaskBool (A : Fin 4 → Fin 4 → Bool) : ℕ :=
  min (min (mask12 (pullbackBool (permFix0 0) A)) (mask12 (pullbackBool (permFix0 1) A)))
    (min (min (mask12 (pullbackBool (permFix0 2) A)) (mask12 (pullbackBool (permFix0 3) A)))
      (min (mask12 (pullbackBool (permFix0 4) A)) (mask12 (pullbackBool (permFix0 5) A))))
private lemma le_canonMaskBool_iff {n : ℕ} {A : Fin 4 → Fin 4 → Bool} :
    n ≤ canonMaskBool A ↔ ∀ p : Fin 6, n ≤ mask12 (pullbackBool (permFix0 p) A) := by
  simp only [canonMaskBool, le_min_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ p ↦ by fin_cases p <;> assumption,
    fun h ↦ ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩, ⟨h 4, h 5⟩⟩⟩

private lemma canonMaskBool_pullback {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0)
    (A : Fin 4 → Fin 4 → Bool) : canonMaskBool (pullbackBool σ A) = canonMaskBool A := by
  have hiff : ∀ n : ℕ, n ≤ canonMaskBool (pullbackBool σ A) ↔ n ≤ canonMaskBool A := by
    intro n; rw [le_canonMaskBool_iff, le_canonMaskBool_iff]; constructor
    · intro h q
      let τ : Equiv.Perm (Fin 4) := (permFix0 q).trans σ.symm
      have hsymm0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
      have hp : permFix0 (codeFix0 τ) = τ :=
        (eq_permFix0_codeFix0 (by simp [τ, permFix0_zero, hsymm0])).symm
      have hpb : pullbackBool (permFix0 (codeFix0 τ)) (pullbackBool σ A) =
          pullbackBool (permFix0 q) A := by ext u v; simp [pullbackBool, hp, τ]
      simpa only [hpb] using h (codeFix0 τ)
    · intro h p
      let τ : Equiv.Perm (Fin 4) := (permFix0 p).trans σ
      have hq : permFix0 (codeFix0 τ) = τ :=
        (eq_permFix0_codeFix0 (by simp [τ, permFix0_zero, h0])).symm
      have hpb : pullbackBool (permFix0 p) (pullbackBool σ A) =
          pullbackBool (permFix0 (codeFix0 τ)) A := by ext u v; simp [pullbackBool, hq, τ]
      exact hpb ▸ h (codeFix0 τ)
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private def canonMaskK (k : Fin 47) : ℕ := canonMaskBool (constellationAdjBool k)
private def sortedIdx (i : Fin 47) : Fin 47 :=
  [0, 1, 4, 16, 3, 6, 18, 2, 5, 7, 8, 17, 19, 10, 25, 9, 20, 29, 43, 32, 15, 26, 11, 28,
   13, 22, 27, 35, 33, 12, 23, 21, 31, 36, 34, 44, 14, 24, 42, 30, 37, 46, 41, 38, 45, 39,
   40].getD i.1 0
private def invSortedIdx (k : Fin 47) : Fin 47 :=
  [0, 1, 7, 4, 2, 8, 5, 9, 10, 15, 13, 22, 29, 24, 36, 20, 3, 11, 6, 12, 16, 31, 25, 30,
   37, 14, 21, 26, 23, 17, 39, 32, 19, 28, 34, 27, 33, 40, 43, 45, 46, 42, 38, 18, 35, 44,
   41].getD k.1 0
private lemma canonMaskK_sortedIdx_strictMono :
    StrictMono (fun i : Fin 47 ↦ canonMaskK (sortedIdx i)) :=
  Fin.strictMono_iff_lt_succ.mpr (by decide)
private lemma sortedIdx_invSortedIdx (k : Fin 47) : sortedIdx (invSortedIdx k) = k :=
  (by decide : ∀ j : Fin 47, sortedIdx (invSortedIdx j) = j) k

/-- Two of the 47 constellation networks `constellationGraph k₁` and `constellationGraph k₂` are
equivalent under Node-1-fixing permutations if and only if `k₁ = k₂`. -/
theorem constellationGraphEquiv_constellationGraph_iff {k₁ k₂ : Fin 47} :
    ConstellationGraphEquiv (constellationGraph k₁) (constellationGraph k₂) ↔ k₁ = k₂ := by
  refine ⟨fun ⟨σ, h0, hadj⟩ ↦ ?_, fun h ↦ h ▸ ConstellationGraphEquiv.refl _⟩
  have hpb : pullbackBool σ (constellationAdjBool k₂) = constellationAdjBool k₁ := by
    ext u v; exact Bool.eq_iff_iff.mpr ((constellationGraph_adj_iff_bool k₂ _ _).symm.trans
      ((hadj u v).trans (constellationGraph_adj_iff_bool k₁ u v)))
  have hcanon : canonMaskK k₁ = canonMaskK k₂ := by
    dsimp only [canonMaskK]; rw [← hpb, canonMaskBool_pullback h0]
  rw [← sortedIdx_invSortedIdx k₁, ← sortedIdx_invSortedIdx k₂] at hcanon ⊢
  rw [canonMaskK_sortedIdx_strictMono.injective hcanon]

private def mkUpperMat (b01 b02 b03 b12 b13 b23 : Bool) (u v : Fin 4) : Bool :=
  if u = 0 ∧ v = 1 then b01 else if u = 0 ∧ v = 2 then b02 else if u = 0 ∧ v = 3 then b03
  else if u = 1 ∧ v = 2 then b12 else if u = 1 ∧ v = 3 then b13 else if u = 2 ∧ v = 3 then b23
  else false
private def eqMatBool (A B : Fin 4 → Fin 4 → Bool) : Bool :=
  forallFin4 fun u ↦ forallFin4 fun v ↦ A u v == B u v
private lemma eqMatBool_eq_true_iff {A B : Fin 4 → Fin 4 → Bool} :
    eqMatBool A B = true ↔ ∀ u v, A u v = B u v := by simp [eqMatBool, forallFin4_eq_true_iff]

private def upperWitnessList : Fin 4 → List (Fin 47 × Fin 6)
  | ⟨0, _⟩ => [(0, 0), (1, 0), (1, 2), (4, 0), (1, 3), (4, 1), (4, 4), (16, 0), (2, 0), (5, 0),
    (7, 2), (0, 0), (8, 3), (17, 1), (19, 4), (0, 0), (2, 1), (5, 1), (8, 2), (17, 0), (7, 3),
    (0, 0), (19, 5), (0, 0), (9, 0), (20, 0), (29, 2), (0, 0), (29, 3), (0, 0), (43, 4), (0, 0),
    (2, 4), (8, 0), (5, 4), (17, 2), (7, 5), (19, 3), (0, 0), (0, 0), (12, 0), (21, 0), (23, 4),
    (0, 0), (31, 5), (0, 0), (0, 0), (0, 0), (14, 1), (24, 1), (24, 4), (42, 0), (30, 3)]
  | ⟨1, _⟩ => [(0, 0), (3, 0), (2, 0), (10, 0), (2, 1), (10, 1), (9, 0), (32, 0), (1, 2), (6, 2),
    (7, 2), (0, 0), (8, 2), (25, 2), (29, 2), (0, 0), (1, 3), (6, 3), (8, 3), (25, 3), (7, 3),
    (0, 0), (29, 3), (0, 0), (4, 4), (18, 4), (19, 4), (0, 0), (19, 5), (0, 0), (43, 4), (0, 0),
    (2, 4), (13, 4), (12, 0), (34, 0), (14, 1), (37, 1), (0, 0), (0, 0), (5, 4), (22, 4), (23, 4),
    (0, 0), (24, 4), (0, 0), (0, 0), (0, 0), (7, 5), (27, 3), (31, 5), (44, 3), (30, 3)]
  | ⟨2, _⟩ => [(0, 0), (2, 2), (3, 2), (10, 2), (2, 4), (9, 2), (10, 4), (32, 2), (3, 0), (11, 2),
    (15, 0), (0, 0), (13, 4), (33, 2), (35, 4), (0, 0), (2, 1), (12, 2), (13, 1), (34, 2),
    (14, 1), (0, 0), (37, 4), (0, 0), (10, 1), (36, 1), (35, 1), (0, 0), (37, 1), (0, 0), (46, 1),
    (0, 0), (1, 3), (8, 5), (6, 5), (25, 5), (7, 5), (29, 5), (0, 0), (0, 0), (6, 3), (28, 3),
    (26, 3), (0, 0), (27, 3), (0, 0), (0, 0), (0, 0), (7, 3), (31, 3), (27, 5), (44, 5), (30, 3)]
  | ⟨3, _⟩ => [(0, 0), (2, 3), (2, 5), (9, 3), (3, 3), (10, 3), (10, 5), (32, 3), (2, 0), (12, 3),
    (14, 0), (0, 0), (13, 0), (34, 3), (37, 5), (0, 0), (3, 0), (11, 3), (13, 5), (33, 3),
    (15, 1), (0, 0), (35, 5), (0, 0), (10, 0), (36, 0), (37, 0), (0, 0), (35, 0), (0, 0), (46, 0),
    (0, 0), (3, 2), (13, 3), (11, 5), (33, 5), (15, 4), (35, 3), (0, 0), (0, 0), (11, 0), (39, 0),
    (40, 0), (0, 0), (38, 0), (0, 0), (0, 0), (0, 0), (15, 0), (38, 3), (38, 5), (45, 3), (41, 0)]

private def upperCode (b01 b02 b03 b12 b13 b23 : Bool) : ℕ :=
  (if b01 then 1 else 0) + (if b02 then 2 else 0) + (if b03 then 4 else 0) +
    (if b12 then 8 else 0) + (if b13 then 16 else 0) + (if b23 then 32 else 0)
private def upperWitness (c : Fin 4) (b01 b02 b03 b12 b13 b23 : Bool) : Fin 47 × Fin 6 :=
  (upperWitnessList c).getD (upperCode b01 b02 b03 b12 b13 b23) (0, 0)
private def checkUpperWitnessBool (c : Fin 4) (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  let U := mkUpperMat b01 b02 b03 b12 b13 b23; let kp := upperWitness c b01 b02 b03 b12 b13 b23
  !isTransRedBool U || eqMatBool (pullbackBool (permFix0 kp.2) (constellationAdjBool kp.1))
    (pullbackBool (Equiv.swap 0 c) U)
private lemma checkUpperWitnessBool_eq_true (c : Fin 4) (b01 b02 b03 b12 b13 b23 : Bool) :
    checkUpperWitnessBool c b01 b02 b03 b12 b13 b23 = true := by
  revert b01 b02 b03 b12 b13 b23; fin_cases c <;> decide

/-- Every valid four-node constellation network `D` is equivalent from Node 1's perspective to a
unique configuration `constellationGraph k` among the 47 explicit networks. -/
theorem existsUnique_constellationGraphEquiv (D : Digraph (Fin 4))
    (hD : IsValidConstellationGraph D) :
    ∃! k : Fin 47, ConstellationGraphEquiv D (constellationGraph k) := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD.1
  let τ : Equiv.Perm (Fin 4) := τ₀.trans (finCongr (Fintype.card_fin 4))
  have hτ_lt : ∀ u v : Fin 4, D.Adj u v → τ u < τ v := fun u v huv ↦ by simpa [τ] using hτ₀ huv
  let U : Digraph (Fin 4) := ⟨fun a b ↦ D.Adj (τ.symm a) (τ.symm b)⟩
  have hU_lt : ∀ a b : Fin 4, U.Adj a b → a < b := fun a b hab ↦ by
    simpa only [τ.apply_symm_apply] using hτ_lt (τ.symm a) (τ.symm b) hab
  have hUD : ∀ u v : Fin 4, D.Adj u v ↔ U.Adj (τ u) (τ v) := fun u v ↦ by simp [U]
  have hU_TR : IsTransitivelyReduced U := by
    rw [isTransitivelyReduced_iff]; intro a b hab ⟨w, haw, hwb⟩
    exact hD.2 (τ.symm a) (τ.symm b) hab ⟨τ.symm w, haw,
      (transGen_map_iff_of_perm τ (fun x y ↦ (hUD x y).symm)).mp
        ((τ.apply_symm_apply w).symm ▸ (τ.apply_symm_apply b).symm ▸ hwb)⟩
  let mat := mkUpperMat (decide (U.Adj 0 1)) (decide (U.Adj 0 2)) (decide (U.Adj 0 3))
    (decide (U.Adj 1 2)) (decide (U.Adj 1 3)) (decide (U.Adj 2 3))
  have hUm : ∀ a b : Fin 4, U.Adj a b ↔ mat a b = true := by
    intro a b; fin_cases a <;> fin_cases b <;> first
      | (simp [mat, mkUpperMat]; done)
      | exact iff_of_false (fun h ↦ absurd (hU_lt _ _ h) (by decide)) Bool.false_ne_true
  have hm_TR : isTransRedBool mat = true := (isTransRedBool_eq_true_iff hUm).mpr hU_TR
  let c : Fin 4 := τ 0
  let kp := upperWitness c (decide (U.Adj 0 1)) (decide (U.Adj 0 2)) (decide (U.Adj 0 3))
    (decide (U.Adj 1 2)) (decide (U.Adj 1 3)) (decide (U.Adj 2 3))
  have hchk := checkUpperWitnessBool_eq_true c (decide (U.Adj 0 1)) (decide (U.Adj 0 2))
    (decide (U.Adj 0 3)) (decide (U.Adj 1 2)) (decide (U.Adj 1 3)) (decide (U.Adj 2 3))
  change (!isTransRedBool mat ||
    eqMatBool (pullbackBool (permFix0 kp.2) (constellationAdjBool kp.1))
      (pullbackBool (Equiv.swap 0 c) mat)) = true at hchk
  rw [hm_TR] at hchk; simp only [Bool.not_true, Bool.false_or] at hchk
  have hmat := eqMatBool_eq_true_iff.mp hchk
  let B : Digraph (Fin 4) := ⟨fun x y ↦ pullbackBool (Equiv.swap 0 c) mat x y = true⟩
  have hDB : ConstellationGraphEquiv D B := ⟨τ.trans (Equiv.swap 0 c), by simp [c],
    fun u v ↦ by simp only [B, pullbackBool, Equiv.trans_apply, Equiv.swap_apply_self, ← hUm,
      ← hUD]⟩
  have hBk : ConstellationGraphEquiv B (constellationGraph kp.1) :=
    ⟨permFix0 kp.2, permFix0_zero kp.2, fun u v ↦
      (constellationGraph_adj_iff_bool kp.1 _ _).trans (congrArg (· = true) (hmat u v)).to_iff⟩
  exact ⟨kp.1, hDB.trans hBk, fun k' hk' ↦
    constellationGraphEquiv_constellationGraph_iff.mp (hk'.symm.trans (hDB.trans hBk))⟩

/-- Setoid of valid four-node constellation networks modulo `ConstellationGraphEquiv`. -/
def validConstellationGraphSetoid :
    Setoid {D : Digraph (Fin 4) // IsValidConstellationGraph D} where
  r D₁ D₂ := ConstellationGraphEquiv D₁.1 D₂.1
  iseqv := ⟨fun D ↦ ConstellationGraphEquiv.refl D.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of valid four-node constellation networks modulo Node-1-preserving isomorphism. -/
abbrev ValidConstellationGraphQuot : Type := Quotient validConstellationGraphSetoid

/-- Canonical bijection between the quotient of valid four-node constellation networks modulo
`ConstellationGraphEquiv` and `Fin 47`. -/
noncomputable def validConstellationGraphQuotEquiv : ValidConstellationGraphQuot ≃ Fin 47 :=
  (Equiv.ofBijective
    (fun k : Fin 47 ↦ Quotient.mk validConstellationGraphSetoid
      ⟨constellationGraph k, isValidConstellationGraph_constellationGraph k⟩)
    ⟨fun _ _ h ↦ constellationGraphEquiv_constellationGraph_iff.mp (Quotient.exact h),
     fun q ↦ Quotient.inductionOn q fun ⟨D, hD⟩ ↦
      let ⟨k, hk, _⟩ := existsUnique_constellationGraphEquiv D hD
      ⟨k, Quotient.sound hk.symm⟩⟩).symm

@[simp] theorem validConstellationGraphQuotEquiv_symm_apply (k : Fin 47) :
    validConstellationGraphQuotEquiv.symm k = Quotient.mk validConstellationGraphSetoid
      ⟨constellationGraph k, isValidConstellationGraph_constellationGraph k⟩ := by rfl

/-- Finite type instance on `ValidConstellationGraphQuot` transported from `Fin 47`. -/
noncomputable instance instFintypeValidConstellationGraphQuot :
    Fintype ValidConstellationGraphQuot :=
  Fintype.ofEquiv (Fin 47) validConstellationGraphQuotEquiv.symm

/-- There are exactly 47 equivalence classes of valid four-node constellation networks from
Node 1's perspective. -/
@[simp] theorem card_validConstellationGraphQuot :
    Fintype.card ValidConstellationGraphQuot = 47 := by
  rw [Fintype.card_congr validConstellationGraphQuotEquiv, Fintype.card_fin]

end Papers.arxiv_2404_03767
