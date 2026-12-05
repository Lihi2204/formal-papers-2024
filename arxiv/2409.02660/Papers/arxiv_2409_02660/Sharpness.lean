module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.GameGraph
public import PaperLib.Combinatorics.BooleanFunction.InfluenceThreshold
public import PaperLib.Probability.Percolation.PivotalRusso

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharpness of the Transition for ${\rm Ab}_n(p)$ and ${\rm aB}_n(p)$

Formalizes Section 2.6 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Binary-tree symmetry and coordinate-influence bound** (`binTreeFlip`,
   `coordInfluence_gameAb_eq_of_snd_eq`, `coordInfluence_gameaB_eq_of_fst_eq`,
   `totalInfluence_ge_two_pow_mul_max_gameAb`, `totalInfluence_ge_two_pow_mul_max_gameaB`):
   coordinate-wise flips $c \mapsto c + f(k)$ act transitively on $\partial_n\mathbb{T}$ and lift to
   automorphisms of $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ and $G_{2n}(\mathbb{N}^2 \ltimes
   \mathbb{T})$, showing $I^p_{2n} \ge 2^n J^p_{2n}$.
2. **Lower bound on total influence** (`totalInfluence_gameAb_ge_inflow`,
   `totalInfluence_gameaB_ge_inflow`, Lemma `L:inflow`): $I^p_{2n} \ge 2^n J^p_{2n}$ plus BKKKL
   (`BooleanFunction.totalInfluence_const_ge_bkkkl_max_of_isUpperSet`, $c = 1/16$).
3. **Russo's formula, strict monotonicity, continuity, and invertibility** (`probAb_zero_param`,
   `probAb_one_param`, `strictMono_probAb_unitInterval`, `continuous_probAb_unitInterval`,
   `hasDerivAt_probAb`, `probAb_sub_eq_integral_totalInfluence`, `probAbInv`, `probaB`,
   `probaBInv`).
4. **Sharpness** (`sharpness_probAb`, `sharpness_probaB`, Theorem `T:sharp`, `\eqref{sharp}`):
   for every $0 < \varepsilon \le 1/2$, $(P_n)^{-1}(1 - \varepsilon) - (P_n)^{-1}(\varepsilon)
   \le C / n$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2409_02660.binTreeFlip`, `Papers.arxiv_2409_02660.binTreeFlip_transitive`,
  `Papers.arxiv_2409_02660.coordInfluence_gameAb_eq_of_snd_eq`,
  `Papers.arxiv_2409_02660.coordInfluence_gameaB_eq_of_fst_eq`,
  `Papers.arxiv_2409_02660.totalInfluence_ge_two_pow_mul_max_gameAb`,
  `Papers.arxiv_2409_02660.totalInfluence_ge_two_pow_mul_max_gameaB`,
  `Papers.arxiv_2409_02660.totalInfluence_gameAb_ge_inflow`,
  `Papers.arxiv_2409_02660.totalInfluence_gameaB_ge_inflow` (Lemma `L:inflow`)
- `Papers.arxiv_2409_02660.probAb_zero_param`, `Papers.arxiv_2409_02660.probAb_one_param`,
  `Papers.arxiv_2409_02660.probaB_zero_param`, `Papers.arxiv_2409_02660.probaB_one_param`,
  `Papers.arxiv_2409_02660.strictMono_probAb_unitInterval`,
  `Papers.arxiv_2409_02660.strictMono_probaB_unitInterval`,
  `Papers.arxiv_2409_02660.continuous_probAb_unitInterval`,
  `Papers.arxiv_2409_02660.continuous_probaB_unitInterval`,
  `Papers.arxiv_2409_02660.hasDerivWithinAt_probAb`,
  `Papers.arxiv_2409_02660.hasDerivAt_probAb`,
  `Papers.arxiv_2409_02660.probAb_sub_eq_integral_totalInfluence`,
  `Papers.arxiv_2409_02660.hasDerivWithinAt_probaB`,
  `Papers.arxiv_2409_02660.hasDerivAt_probaB`,
  `Papers.arxiv_2409_02660.probaB_sub_eq_integral_totalInfluence` (`\eqref{eq:russo}`),
  `Papers.arxiv_2409_02660.probAbInv`, `Papers.arxiv_2409_02660.probaBInv`,
  `Papers.arxiv_2409_02660.strictMono_probAbInv`,
  `Papers.arxiv_2409_02660.strictMono_probaBInv`,
  `Papers.arxiv_2409_02660.sharpness_probAb`, `Papers.arxiv_2409_02660.sharpness_probaB`
  (Theorem `T:sharp`)

## Source correspondence

- `minmax.tex` §2.6 (`\eqref{eq:russo}`,
  `\eqref{sharp}`, `\eqref{inflow}`, `\eqref{difineq}`, `\eqref{wlog}`,
  `\eqref{lrest}`, `\eqref{event}`).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

/-! ### Boundary Finiteness and Nonemptiness Instances -/

section Instances

/-- Canonical `Fintype` instance on `G.boundary`. -/
instance GameGraph.instFintypeBoundary {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    Fintype G.boundary := have := G.finite_boundary; Fintype.ofFinite G.boundary

/-- Nonemptiness of `(G.truncateGraph n).boundary` for every $n \in \mathbb{N}$. -/
instance DecisionGraph.instNonemptyTruncateBoundary {D : Type*} (G : DecisionGraph D)
    [hG : IsDecisionGraph G] (n : ℕ) : Nonempty (G.truncateGraph n).boundary := by
  induction n with
  | zero =>
    exact ⟨⟨⟨G.root, hG.depth_root.le⟩,
      (G.mem_boundary_truncateGraph_iff 0 ⟨G.root, hG.depth_root.le⟩).mpr hG.depth_root⟩⟩
  | succ k ih =>
    obtain ⟨⟨⟨u, _⟩, hu⟩⟩ := ih; obtain ⟨w, huw⟩ := hG.out_nonempty u
    have hw : G.depth w = k + 1 := by
      rw [hG.depth_adj huw, (G.mem_boundary_truncateGraph_iff k _).mp hu]
    exact ⟨⟨⟨w, hw.le⟩, (G.mem_boundary_truncateGraph_iff (k + 1) ⟨w, hw.le⟩).mpr hw⟩⟩

instance instNonemptyGameAbBoundary (n : ℕ) : Nonempty (gameAb n).boundary := by
  rw [gameAb_def]; infer_instance
instance instNonemptyGameaBBoundary (n : ℕ) : Nonempty (gameaB n).boundary := by
  rw [gameaB_def]; infer_instance

end Instances

/-! ### Binary-Tree Symmetry Automorphisms and Coordinate-Influence Invariance -/

section TreeSymmetry

private lemma fin_two_add_self (c : Fin 2) : c + c = 0 := by fin_cases c <;> rfl

/-- Coordinate-wise $\mathbb{Z}/2\mathbb{Z}$ flip involution on binary words `List (Fin 2)`
defined by `(binTreeFlip f w)[k] = w[k] + f k`. -/
def binTreeFlip (f : ℕ → Fin 2) (w : List (Fin 2)) : List (Fin 2) :=
  w.mapIdx (fun k c ↦ c + f k)

lemma binTreeFlip_def (f : ℕ → Fin 2) (w : List (Fin 2)) :
    binTreeFlip f w = w.mapIdx (fun k c ↦ c + f k) := rfl
@[simp] lemma binTreeFlip_nil (f : ℕ → Fin 2) : binTreeFlip f [] = [] := rfl
@[simp] lemma binTreeFlip_length (f : ℕ → Fin 2) (w : List (Fin 2)) :
    (binTreeFlip f w).length = w.length := by simp [binTreeFlip_def]
lemma binTreeFlip_append_singleton (f : ℕ → Fin 2) (w : List (Fin 2)) (c : Fin 2) :
    binTreeFlip f (w ++ [c]) = binTreeFlip f w ++ [c + f w.length] := by simp [binTreeFlip_def]

@[simp] lemma binTreeFlip_binTreeFlip (f : ℕ → Fin 2) (w : List (Fin 2)) :
    binTreeFlip f (binTreeFlip f w) = w := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [binTreeFlip_def, List.getElem_mapIdx]; rw [add_assoc, fin_two_add_self, add_zero]

/-- `binTreeFlip f` is a directed-graph automorphism of `binTreeGraph`. -/
theorem binTreeFlip_adj_iff (f : ℕ → Fin 2) (u v : List (Fin 2)) :
    binTreeGraph.graph.Adj (binTreeFlip f u) (binTreeFlip f v) ↔ binTreeGraph.graph.Adj u v := by
  constructor
  · intro hAdj; obtain ⟨k, hk⟩ := (binTreeGraph_adj _ _).mp hAdj
    refine (binTreeGraph_adj u v).mpr ⟨k + f u.length, ?_⟩
    have hFl := congrArg (binTreeFlip f) hk
    rwa [binTreeFlip_binTreeFlip, binTreeFlip_append_singleton, binTreeFlip_binTreeFlip,
      binTreeFlip_length] at hFl
  · intro hAdj; obtain ⟨k, rfl⟩ := (binTreeGraph_adj u v).mp hAdj
    exact (binTreeGraph_adj _ _).mpr ⟨k + f u.length, binTreeFlip_append_singleton f u k⟩

/-- `binTreeFlip` acts transitively on every layer `binTreeGraph.Layer n`
($\partial_n\mathbb{T}$). -/
theorem binTreeFlip_transitive (n : ℕ) (u v : binTreeGraph.Layer n) :
    ∃ f : ℕ → Fin 2, binTreeFlip f u.1 = v.1 := by
  have hu : u.1.length = n := u.2; have hv : v.1.length = n := v.2
  let f : ℕ → Fin 2 := fun k ↦ if hk : k < n then u.1[k]'(by omega) + v.1[k]'(by omega) else 0
  refine ⟨f, List.ext_getElem (by simp [hu, hv]) fun i hi1 hi2 ↦ ?_⟩
  have hin : i < n := by simpa [hu] using hi1
  simp only [binTreeFlip_def, List.getElem_mapIdx, f, hin, dite_true]
  rw [← add_assoc, fin_two_add_self, zero_add]

/-- Boundary bijection `G.boundary ≃ G.boundary` induced by a digraph automorphism of `G`. -/
def GameGraph.boundaryAutEquiv {V : Type*} (G : GameGraph V) (φ : V ≃ V)
    (hadj : ∀ v w, G.graph.Adj v w ↔ G.graph.Adj (φ v) (φ w)) : G.boundary ≃ G.boundary where
  toFun v := ⟨φ v.1, G.mem_boundary_iff.mpr fun w hw ↦
    (G.mem_boundary_iff.mp v.2) (φ.symm w) ((hadj v.1 (φ.symm w)).mpr (by simpa using hw))⟩
  invFun v := ⟨φ.symm v.1, G.mem_boundary_iff.mpr fun w hw ↦
    (G.mem_boundary_iff.mp v.2) (φ w) (by simpa using (hadj (φ.symm v.1) w).mp hw)⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv v := Subtype.ext (φ.apply_symm_apply v.1)

@[simp] lemma GameGraph.boundaryAutEquiv_apply_val {V : Type*} (G : GameGraph V) (φ : V ≃ V)
    (hadj : ∀ v w, G.graph.Adj v w ↔ G.graph.Adj (φ v) (φ w)) (v : G.boundary) :
    (G.boundaryAutEquiv φ hadj v).1 = φ v.1 := rfl

lemma GameGraph.evalExtend_comp_boundaryAutEquiv {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (φ : V ≃ V) (hturn : ∀ v, G.turn (φ v) = G.turn v)
    (hadj : ∀ v w, G.graph.Adj v w ↔ G.graph.Adj (φ v) (φ w))
    (x : G.boundary → Bool) (v : V) :
    G.evalExtend (x ∘ G.boundaryAutEquiv φ hadj) v = G.evalExtend x (φ v) := by
  induction v using (G.wellFounded_flip).induction with
  | h v ih =>
    by_cases hv : v ∈ G.boundary
    · have hv' : φ v ∈ G.boundary := (G.boundaryAutEquiv φ hadj ⟨v, hv⟩).2
      rw [G.evalExtend_boundary _ hv, G.evalExtend_boundary _ hv']
      exact congrArg x (Subtype.ext rfl)
    · have hvInt := G.not_mem_boundary_iff_mem_interior.mp hv
      have hv'Int := G.not_mem_boundary_iff_mem_interior.mp (fun hB ↦
        hv (G.mem_boundary_iff.mpr fun w hw ↦ (G.mem_boundary_iff.mp hB) (φ w) ((hadj v w).mp hw)))
      rw [Bool.eq_iff_iff]
      cases ht : G.turn v
      · have ht' : G.turn (φ v) = .alice := (hturn v).trans ht
        rw [G.evalExtend_alice_eq_true_iff _ hvInt ht, G.evalExtend_alice_eq_true_iff _ hv'Int ht']
        constructor
        · intro hAll w' hφw'
          have hw : G.graph.Adj v (φ.symm w') := (hadj v (φ.symm w')).mpr (by simpa using hφw')
          have hStep := hAll (φ.symm w') hw
          rwa [ih (φ.symm w') hw, φ.apply_symm_apply] at hStep
        · intro hAll w hvw; simpa [ih w hvw] using hAll (φ w) ((hadj v w).mp hvw)
      · have ht' : G.turn (φ v) = .bob := (hturn v).trans ht
        rw [G.evalExtend_bob_eq_true_iff _ hvInt ht, G.evalExtend_bob_eq_true_iff _ hv'Int ht']
        constructor
        · rintro ⟨w, hvw, hw⟩; exact ⟨φ w, (hadj v w).mp hvw, (ih w hvw).symm.trans hw⟩
        · rintro ⟨w', hφw', hw'⟩
          have hw : G.graph.Adj v (φ.symm w') := (hadj v (φ.symm w')).mpr (by simpa using hφw')
          exact ⟨φ.symm w', hw, by rw [ih (φ.symm w') hw, φ.apply_symm_apply]; exact hw'⟩

/-- Automorphism invariance of `GameGraph.booleanFn`. -/
theorem GameGraph.booleanFn_comp_boundaryAutEquiv {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (φ : V ≃ V) (hroot : φ G.root = G.root) (hturn : ∀ v, G.turn (φ v) = G.turn v)
    (hadj : ∀ v w, G.graph.Adj v w ↔ G.graph.Adj (φ v) (φ w)) (x : G.boundary → Bool) :
    G.booleanFn (x ∘ G.boundaryAutEquiv φ hadj) = G.booleanFn x := by
  rw [G.booleanFn_def, G.booleanFn_def, G.evalExtend_comp_boundaryAutEquiv φ hturn hadj x G.root,
    hroot]

private lemma coordInfluence_eq_of_perm {ι : Type*} [Finite ι] (p : unitInterval)
    {A : Set (ι → Bool)} (e : ι ≃ ι) (hA : ∀ x : ι → Bool, x ∘ e ∈ A ↔ x ∈ A) (i : ι) :
    ProbabilityTheory.coordInfluence (fun _ ↦ p) A (e i) =
      ProbabilityTheory.coordInfluence (fun _ ↦ p) A i := by
  let Φ : (ι → Bool) ≃ᵐ (ι → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm
  have hΦ : ∀ x : ι → Bool, Φ x = x ∘ e := fun x ↦ by
    ext j; change MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm x j = x (e j)
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
  have hSC : ∀ (x : ι → Bool) (b : Bool),
      Φ (ProbabilityTheory.setCoord x (e i) b) = ProbabilityTheory.setCoord (Φ x) i b := by
    intro x b; ext j; rw [hΦ, hΦ]
    by_cases hji : j = i
    · subst hji; simp [Function.comp_apply]
    · simp [Function.comp_apply, ProbabilityTheory.setCoord_of_ne _ _ (fun h ↦ hji (e.injective h)),
        ProbabilityTheory.setCoord_of_ne _ _ hji]
  have hPre : ProbabilityTheory.pivotalSet A (e i) = Φ ⁻¹' ProbabilityTheory.pivotalSet A i := by
    ext x; rw [Set.mem_preimage, ProbabilityTheory.mem_pivotalSet, ProbabilityTheory.mem_pivotalSet,
      ← hA (ProbabilityTheory.setCoord x (e i) true),
      ← hA (ProbabilityTheory.setCoord x (e i) false), ← hΦ, ← hΦ, hSC x true, hSC x false, hΦ]
  have hMap : (ProbabilityTheory.bernoulliHomMeasure ι p).map Φ =
      ProbabilityTheory.bernoulliHomMeasure ι p := by
    rw [ProbabilityTheory.bernoulliHomMeasure_def]
    exact ProbabilityTheory.map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e.symm
  have hMeas := ProbabilityTheory.measurableSet_pivotalSet
    (Set.Countable.measurableSet (Set.to_countable A)) i
  rw [ProbabilityTheory.coordInfluence_def, ← ProbabilityTheory.bernoulliHomMeasure_def, hPre,
    MeasureTheory.measureReal_def, ← MeasureTheory.Measure.map_apply Φ.measurable hMeas, hMap,
    ← MeasureTheory.measureReal_def, ProbabilityTheory.bernoulliHomMeasure_def,
    ← ProbabilityTheory.coordInfluence_def]

/-- Automorphism invariance of `coordInfluence` for `GameGraph.booleanFn`. -/
theorem GameGraph.coordInfluence_eq_of_automorphism {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (φ : V ≃ V) (hroot : φ G.root = G.root) (hturn : ∀ v, G.turn (φ v) = G.turn v)
    (hadj : ∀ v w, G.graph.Adj v w ↔ G.graph.Adj (φ v) (φ w)) (p : unitInterval)
    (v : G.boundary) :
    ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | G.booleanFn x = true}
        (G.boundaryAutEquiv φ hadj v) =
      ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | G.booleanFn x = true} v := by
  refine coordInfluence_eq_of_perm p (G.boundaryAutEquiv φ hadj) (fun x ↦ ?_) v
  simp [G.booleanFn_comp_boundaryAutEquiv φ hroot hturn hadj x]

private lemma treeGrid_depth_flip (f : ℕ → Fin 2)
    (p p' : DecisionGraph.LtimesVert binTreeGraph gridGraph)
    (hp : p'.1 = (binTreeFlip f p.1.1, p.1.2)) : treeGrid.depth p' = treeGrid.depth p := by
  rw [treeGrid_depth, treeGrid_depth, hp]; simp
private lemma gridTree_depth_flip (f : ℕ → Fin 2)
    (p p' : DecisionGraph.LtimesVert gridGraph binTreeGraph)
    (hp : p'.1 = (p.1.1, binTreeFlip f p.1.2)) : gridTree.depth p' = gridTree.depth p := by
  rw [gridTree_depth, gridTree_depth, hp]; simp

/-- Involutive vertex automorphism `(a, b) ↦ (binTreeFlip f a, b)` on `treeGrid.LeDepth (2 * n)`
for `gameAb n`. -/
def gameAbFlipVert (f : ℕ → Fin 2) (n : ℕ) :
    treeGrid.LeDepth (2 * n) ≃ treeGrid.LeDepth (2 * n) where
  toFun v :=
    let p' : DecisionGraph.LtimesVert binTreeGraph gridGraph :=
      ⟨(binTreeFlip f v.1.1.1, v.1.1.2), by simpa [binTreeGraph_depth] using v.1.2⟩
    ⟨p', by rw [treeGrid_depth_flip f v.1 p' rfl]; exact v.2⟩
  invFun v :=
    let p' : DecisionGraph.LtimesVert binTreeGraph gridGraph :=
      ⟨(binTreeFlip f v.1.1.1, v.1.1.2), by simpa [binTreeGraph_depth] using v.1.2⟩
    ⟨p', by rw [treeGrid_depth_flip f v.1 p' rfl]; exact v.2⟩
  left_inv v := Subtype.ext (Subtype.ext (Prod.ext (binTreeFlip_binTreeFlip f v.1.1.1) rfl))
  right_inv v := Subtype.ext (Subtype.ext (Prod.ext (binTreeFlip_binTreeFlip f v.1.1.1) rfl))

/-- Involutive vertex automorphism `(a, b) ↦ (a, binTreeFlip f b)` on `gridTree.LeDepth (2 * n)`
for `gameaB n`. -/
def gameaBFlipVert (f : ℕ → Fin 2) (n : ℕ) :
    gridTree.LeDepth (2 * n) ≃ gridTree.LeDepth (2 * n) where
  toFun v :=
    let p' : DecisionGraph.LtimesVert gridGraph binTreeGraph :=
      ⟨(v.1.1.1, binTreeFlip f v.1.1.2), by simpa [binTreeGraph_depth] using v.1.2⟩
    ⟨p', by rw [gridTree_depth_flip f v.1 p' rfl]; exact v.2⟩
  invFun v :=
    let p' : DecisionGraph.LtimesVert gridGraph binTreeGraph :=
      ⟨(v.1.1.1, binTreeFlip f v.1.1.2), by simpa [binTreeGraph_depth] using v.1.2⟩
    ⟨p', by rw [gridTree_depth_flip f v.1 p' rfl]; exact v.2⟩
  left_inv v := Subtype.ext (Subtype.ext (Prod.ext rfl (binTreeFlip_binTreeFlip f v.1.1.2)))
  right_inv v := Subtype.ext (Subtype.ext (Prod.ext rfl (binTreeFlip_binTreeFlip f v.1.1.2)))

@[simp] lemma gameAbFlipVert_apply_val (f : ℕ → Fin 2) (n : ℕ) (v : treeGrid.LeDepth (2 * n)) :
    (gameAbFlipVert f n v).1.1 = (binTreeFlip f v.1.1.1, v.1.1.2) := rfl
@[simp] lemma gameaBFlipVert_apply_val (f : ℕ → Fin 2) (n : ℕ) (v : gridTree.LeDepth (2 * n)) :
    (gameaBFlipVert f n v).1.1 = (v.1.1.1, binTreeFlip f v.1.1.2) := rfl

private lemma gameAbFlipVert_root (f : ℕ → Fin 2) (n : ℕ) :
    gameAbFlipVert f n (gameAb n).root = (gameAb n).root := by
  apply Subtype.ext; apply Subtype.ext
  rw [gameAbFlipVert_apply_val, gameAb_def, DecisionGraph.truncateGraph_root_val, treeGrid_root_val]
  simp
private lemma gameAbFlipVert_turn (f : ℕ → Fin 2) (n : ℕ) (v : treeGrid.LeDepth (2 * n)) :
    (gameAb n).turn (gameAbFlipVert f n v) = (gameAb n).turn v := by
  rw [gameAb_def, DecisionGraph.truncateGraph_turn, DecisionGraph.truncateGraph_turn,
    treeGrid_depth_flip f v.1 (gameAbFlipVert f n v).1 rfl]

private lemma treeGrid_adj_flip (f : ℕ → Fin 2)
    (p q p' q' : DecisionGraph.LtimesVert binTreeGraph gridGraph)
    (hp : p'.1 = (binTreeFlip f p.1.1, p.1.2)) (hq : q'.1 = (binTreeFlip f q.1.1, q.1.2)) :
    treeGrid.graph.Adj p q ↔ treeGrid.graph.Adj p' q' := by
  rw [treeGrid_def, DecisionGraph.ltimes_adj, DecisionGraph.ltimes_adj, hp, hq]
  simp only [binTreeGraph_depth, binTreeFlip_length, binTreeFlip_adj_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> [exact Or.inl ⟨h1, h2, h3⟩;
      exact Or.inr ⟨h1, congrArg (binTreeFlip f) h2, h3⟩]
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> [exact Or.inl ⟨h1, h2, h3⟩;
      exact Or.inr ⟨h1, by simpa [binTreeFlip_binTreeFlip] using congrArg (binTreeFlip f) h2, h3⟩]

private lemma gameAbFlipVert_adj_iff (f : ℕ → Fin 2) (n : ℕ) (v w : treeGrid.LeDepth (2 * n)) :
    (gameAb n).graph.Adj v w ↔
      (gameAb n).graph.Adj (gameAbFlipVert f n v) (gameAbFlipVert f n w) := by
  rw [gameAb_def, DecisionGraph.truncateGraph_adj, DecisionGraph.truncateGraph_adj]
  exact treeGrid_adj_flip f v.1 w.1 (gameAbFlipVert f n v).1 (gameAbFlipVert f n w).1 rfl rfl

private lemma gameaBFlipVert_root (f : ℕ → Fin 2) (n : ℕ) :
    gameaBFlipVert f n (gameaB n).root = (gameaB n).root := by
  apply Subtype.ext; apply Subtype.ext
  rw [gameaBFlipVert_apply_val, gameaB_def, DecisionGraph.truncateGraph_root_val, gridTree_root_val]
  simp
private lemma gameaBFlipVert_turn (f : ℕ → Fin 2) (n : ℕ) (v : gridTree.LeDepth (2 * n)) :
    (gameaB n).turn (gameaBFlipVert f n v) = (gameaB n).turn v := by
  rw [gameaB_def, DecisionGraph.truncateGraph_turn, DecisionGraph.truncateGraph_turn,
    gridTree_depth_flip f v.1 (gameaBFlipVert f n v).1 rfl]

private lemma gridTree_adj_flip (f : ℕ → Fin 2)
    (p q p' q' : DecisionGraph.LtimesVert gridGraph binTreeGraph)
    (hp : p'.1 = (p.1.1, binTreeFlip f p.1.2)) (hq : q'.1 = (q.1.1, binTreeFlip f q.1.2)) :
    gridTree.graph.Adj p q ↔ gridTree.graph.Adj p' q' := by
  rw [gridTree_def, DecisionGraph.ltimes_adj, DecisionGraph.ltimes_adj, hp, hq]
  simp only [binTreeGraph_depth, binTreeFlip_length, binTreeFlip_adj_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      [exact Or.inl ⟨h1, h2, congrArg (binTreeFlip f) h3⟩; exact Or.inr ⟨h1, h2, h3⟩]
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      [exact Or.inl ⟨h1, h2, by simpa [binTreeFlip_binTreeFlip] using congrArg (binTreeFlip f) h3⟩;
        exact Or.inr ⟨h1, h2, h3⟩]

private lemma gameaBFlipVert_adj_iff (f : ℕ → Fin 2) (n : ℕ) (v w : gridTree.LeDepth (2 * n)) :
    (gameaB n).graph.Adj v w ↔
      (gameaB n).graph.Adj (gameaBFlipVert f n v) (gameaBFlipVert f n w) := by
  rw [gameaB_def, DecisionGraph.truncateGraph_adj, DecisionGraph.truncateGraph_adj]
  exact gridTree_adj_flip f v.1 w.1 (gameaBFlipVert f n v).1 (gameaBFlipVert f n w).1 rfl rfl

private lemma gameAb_boundary_lengths {n : ℕ} (v : (gameAb n).boundary) :
    v.1.1.1.1.length = n ∧ v.1.1.1.2.1 + v.1.1.1.2.2 = n := by
  have hD := (treeGrid.mem_boundary_truncateGraph_iff (2 * n) v.1).mp v.2
  rw [treeGrid_depth] at hD; have hL := v.1.1.2
  simp only [binTreeGraph_depth, gridGraph_depth] at hL; omega

private lemma gameaB_boundary_lengths {n : ℕ} (v : (gameaB n).boundary) :
    v.1.1.1.1.1 + v.1.1.1.1.2 = n ∧ v.1.1.1.2.length = n := by
  have hD := (gridTree.mem_boundary_truncateGraph_iff (2 * n) v.1).mp v.2
  rw [gridTree_depth] at hD; have hL := v.1.1.2
  simp only [binTreeGraph_depth, gridGraph_depth] at hL; omega

/-- Coordinate-influence invariance for `gameAb n`: the influence at `(a, b) ∈ ∂G_{2n}` depends
only on the $\partial_n\mathbb{N}^2$ coordinate `b`. -/
theorem coordInfluence_gameAb_eq_of_snd_eq {n : ℕ} (p : unitInterval)
    {v₁ v₂ : (gameAb n).boundary} (hsnd : v₁.1.1.1.2 = v₂.1.1.1.2) :
    ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true} v₁ =
      ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true} v₂ := by
  obtain ⟨h1, _⟩ := gameAb_boundary_lengths v₁; obtain ⟨h2, _⟩ := gameAb_boundary_lengths v₂
  obtain ⟨f, hf⟩ := binTreeFlip_transitive n ⟨v₁.1.1.1.1, h1⟩ ⟨v₂.1.1.1.1, h2⟩
  have hEqV : (gameAb n).boundaryAutEquiv (gameAbFlipVert f n)
      (gameAbFlipVert_adj_iff f n) v₁ = v₂ := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact Prod.ext hf hsnd
  rw [← hEqV]
  exact ((gameAb n).coordInfluence_eq_of_automorphism (gameAbFlipVert f n)
    (gameAbFlipVert_root f n) (gameAbFlipVert_turn f n) (gameAbFlipVert_adj_iff f n) p v₁).symm

/-- Coordinate-influence invariance for `gameaB n`: the influence at `(a, b) ∈ ∂G_{2n}` depends
only on the $\partial_n\mathbb{N}^2$ coordinate `a`. -/
theorem coordInfluence_gameaB_eq_of_fst_eq {n : ℕ} (p : unitInterval)
    {v₁ v₂ : (gameaB n).boundary} (hfst : v₁.1.1.1.1 = v₂.1.1.1.1) :
    ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true} v₁ =
      ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true} v₂ := by
  obtain ⟨_, h1⟩ := gameaB_boundary_lengths v₁; obtain ⟨_, h2⟩ := gameaB_boundary_lengths v₂
  obtain ⟨f, hf⟩ := binTreeFlip_transitive n ⟨v₁.1.1.1.2, h1⟩ ⟨v₂.1.1.1.2, h2⟩
  have hEqV : (gameaB n).boundaryAutEquiv (gameaBFlipVert f n)
      (gameaBFlipVert_adj_iff f n) v₁ = v₂ := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact Prod.ext hfst hf
  rw [← hEqV]
  exact ((gameaB n).coordInfluence_eq_of_automorphism (gameaBFlipVert f n)
    (gameaBFlipVert_root f n) (gameaBFlipVert_turn f n) (gameaBFlipVert_adj_iff f n) p v₁).symm

private noncomputable def binTreeLayerEquivFinFun (n : ℕ) :
    binTreeGraph.Layer n ≃ (Fin n → Fin 2) where
  toFun a i := a.1[i.1]'(by have ha := a.2; rw [binTreeGraph_depth] at ha; omega)
  invFun g := ⟨List.ofFn g, by simp⟩
  left_inv a := Subtype.ext (List.ext_getElem
    (by have ha := a.2; rw [binTreeGraph_depth] at ha; simp [ha]) fun i hi1 hi2 ↦ by simp)
  right_inv g := funext fun i ↦ by simp

private lemma card_binTreeLayer (n : ℕ) : Nat.card (binTreeGraph.Layer n) = 2 ^ n := by
  rw [Nat.card_congr (binTreeLayerEquivFinFun n), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

private def gameAbFiberEquiv (n : ℕ) (v₀ : (gameAb n).boundary) :
    {v : (gameAb n).boundary // v.1.1.1.2 = v₀.1.1.1.2} ≃ binTreeGraph.Layer n where
  toFun v := ⟨v.1.1.1.1.1, (gameAb_boundary_lengths v.1).1⟩
  invFun a :=
    have ha := a.2; have hb := (gameAb_boundary_lengths v₀).2
    let vert : DecisionGraph.LtimesVert binTreeGraph gridGraph := ⟨(a.1, v₀.1.1.1.2),
      Or.inl (by simp only [binTreeGraph_depth, gridGraph_depth] at ha ⊢; omega)⟩
    have hD : treeGrid.depth vert = 2 * n := by
      rw [treeGrid_depth]; dsimp only [vert]; simp only [binTreeGraph_depth] at ha; omega
    ⟨⟨⟨vert, hD.le⟩, (treeGrid.mem_boundary_truncateGraph_iff (2 * n) ⟨vert, hD.le⟩).mpr hD⟩,
      rfl⟩
  left_inv v := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl v.2.symm
  right_inv a := Subtype.ext rfl

private def gameaBFiberEquiv (n : ℕ) (v₀ : (gameaB n).boundary) :
    {v : (gameaB n).boundary // v.1.1.1.1 = v₀.1.1.1.1} ≃ binTreeGraph.Layer n where
  toFun v := ⟨v.1.1.1.1.2, (gameaB_boundary_lengths v.1).2⟩
  invFun b :=
    have ha := (gameaB_boundary_lengths v₀).1; have hb := b.2
    let vert : DecisionGraph.LtimesVert gridGraph binTreeGraph := ⟨(v₀.1.1.1.1, b.1),
      Or.inl (by simp only [binTreeGraph_depth, gridGraph_depth] at hb ⊢; omega)⟩
    have hD : gridTree.depth vert = 2 * n := by
      rw [gridTree_depth]; dsimp only [vert]; simp only [binTreeGraph_depth] at hb; omega
    ⟨⟨⟨vert, hD.le⟩, (gridTree.mem_boundary_truncateGraph_iff (2 * n) ⟨vert, hD.le⟩).mpr hD⟩,
      rfl⟩
  left_inv v := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext v.2.symm rfl
  right_inv b := Subtype.ext rfl

private lemma totalInfluence_ge_two_pow_mul_max_of_fiber {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (p : unitInterval) (A : Set (ι → Bool)) (F : ι → Finset ι)
    (hCard : ∀ v₀ : ι, (F v₀).card = 2 ^ n)
    (hConst : ∀ v₀ : ι, ∀ v ∈ F v₀, ProbabilityTheory.coordInfluence (fun _ ↦ p) A v =
      ProbabilityTheory.coordInfluence (fun _ ↦ p) A v₀) :
    (2 : ℝ) ^ n * Finset.univ.sup' Finset.univ_nonempty
        (fun v : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A v) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) A := by
  classical
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun v : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A v)
  have hSum : (∑ v ∈ F v₀, ProbabilityTheory.coordInfluence (fun _ ↦ p) A v) =
      (2 : ℝ) ^ n * Finset.univ.sup' Finset.univ_nonempty
        (fun v : ι ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A v) := by
    rw [hv₀, Finset.sum_congr rfl (hConst v₀), Finset.sum_const, nsmul_eq_mul, hCard v₀]
    push_cast; rfl
  rw [← hSum, ProbabilityTheory.totalInfluence_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (F v₀))
    fun v _ _ ↦ ProbabilityTheory.coordInfluence_nonneg (fun _ ↦ p) A v

/-- Total-influence lower bound $I^p_{2n} \ge 2^n J^p_{2n}$ for `gameAb n`. -/
theorem totalInfluence_ge_two_pow_mul_max_gameAb (n : ℕ) (p : unitInterval) :
    (2 : ℝ) ^ n * Finset.univ.sup' Finset.univ_nonempty
        (fun v : (gameAb n).boundary ↦
          ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true} v) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true} := by
  classical
  refine totalInfluence_ge_two_pow_mul_max_of_fiber n p _
    (fun v₀ ↦ Finset.univ.filter fun v : (gameAb n).boundary ↦ v.1.1.1.2 = v₀.1.1.1.2)
    (fun v₀ ↦ by
      rw [show (Finset.univ.filter fun v : (gameAb n).boundary ↦ v.1.1.1.2 = v₀.1.1.1.2).card =
        Nat.card {v : (gameAb n).boundary // v.1.1.1.2 = v₀.1.1.1.2} by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        Nat.card_congr (gameAbFiberEquiv n v₀), card_binTreeLayer])
    (fun v₀ v hv ↦ coordInfluence_gameAb_eq_of_snd_eq p (Finset.mem_filter.mp hv).2)

/-- Total-influence lower bound $I^p_{2n} \ge 2^n J^p_{2n}$ for `gameaB n`. -/
theorem totalInfluence_ge_two_pow_mul_max_gameaB (n : ℕ) (p : unitInterval) :
    (2 : ℝ) ^ n * Finset.univ.sup' Finset.univ_nonempty
        (fun v : (gameaB n).boundary ↦
          ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true} v) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true} := by
  classical
  refine totalInfluence_ge_two_pow_mul_max_of_fiber n p _
    (fun v₀ ↦ Finset.univ.filter fun v : (gameaB n).boundary ↦ v.1.1.1.1 = v₀.1.1.1.1)
    (fun v₀ ↦ by
      rw [show (Finset.univ.filter fun v : (gameaB n).boundary ↦ v.1.1.1.1 = v₀.1.1.1.1).card =
        Nat.card {v : (gameaB n).boundary // v.1.1.1.1 = v₀.1.1.1.1} by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        Nat.card_congr (gameaBFiberEquiv n v₀), card_binTreeLayer])
    (fun v₀ v hv ↦ coordInfluence_gameaB_eq_of_fst_eq p (Finset.mem_filter.mp hv).2)

end TreeSymmetry

/-! ### Lemma `L:inflow`: BKKKL + Symmetry Lower Bound on Total Influence -/

section InflowLemma

private lemma isUpperSet_booleanFn_eq_true {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    IsUpperSet {x : G.boundary → Bool | G.booleanFn x = true} := fun _ _ hxy hx ↦
  Bool.eq_true_of_true_le (hx ▸ G.booleanFn_monotone hxy)

private lemma totalInfluence_ge_inflow_of_two_pow_mul_max {V : Type*} (G : GameGraph V)
    [IsGameGraph G] [Nonempty G.boundary] (n : ℕ) (p : unitInterval)
    (hSymm : (2 : ℝ) ^ n * Finset.univ.sup' Finset.univ_nonempty
        (fun v : G.boundary ↦
          ProbabilityTheory.coordInfluence (fun _ ↦ p) {x | G.booleanFn x = true} v) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | G.booleanFn x = true}) :
    sInf ((fun J : ℝ ↦ max (2 ^ n * J) ((1 / 16 : ℝ) *
        ((ProbabilityTheory.bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = true} *
          (1 - (ProbabilityTheory.bernoulliHomMeasure G.boundary p).real
            {x | G.booleanFn x = true})) * Real.log (1 / J))) '' Set.Ioi 0) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | G.booleanFn x = true} := by
  let A : Set (G.boundary → Bool) := {x | G.booleanFn x = true}
  have hA : IsUpperSet A := isUpperSet_booleanFn_eq_true G
  let P : ℝ := (ProbabilityTheory.bernoulliHomMeasure G.boundary p).real A
  let f : ℝ → ℝ := fun J ↦ max (2 ^ n * J) ((1 / 16 : ℝ) * (P * (1 - P)) * Real.log (1 / J))
  have hBdd : BddBelow (f '' Set.Ioi 0) :=
    ⟨0, fun y ⟨J, hJ, hy⟩ ↦ hy ▸ le_max_of_le_left (mul_nonneg (by positivity) hJ.le)⟩
  let Jmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun v : G.boundary ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A v)
  by_cases hPos : 0 < Jmax
  · exact (csInf_le hBdd ⟨Jmax, hPos, rfl⟩).trans
      (max_le hSymm (BooleanFunction.totalInfluence_const_ge_bkkkl_max_of_isUpperSet p hA hPos))
  · push Not at hPos
    have hInfZero : ProbabilityTheory.totalInfluence (fun _ ↦ p) A = 0 := le_antisymm
      (by rw [ProbabilityTheory.totalInfluence_def]; exact Finset.sum_nonpos fun v _ ↦
        (Finset.le_sup' (fun w : G.boundary ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A w)
          (Finset.mem_univ v)).trans hPos)
      (ProbabilityTheory.totalInfluence_nonneg (fun _ ↦ p) A)
    have hBKKKLHalf := BooleanFunction.totalInfluence_const_ge_bkkkl_of_isUpperSet p hA
      (by norm_num : (0 : ℝ) < 1 / 2) fun v ↦
        ((Finset.le_sup' (fun w : G.boundary ↦ ProbabilityTheory.coordInfluence (fun _ ↦ p) A w)
          (Finset.mem_univ v)).trans hPos).trans (by norm_num)
    have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hVarLe : (1 / 16 : ℝ) * (P * (1 - P)) * Real.log 2 ≤ 0 := by
      simpa [P, hInfZero] using hBKKKLHalf
    have hVarNN : 0 ≤ (1 / 16 : ℝ) * (P * (1 - P)) * Real.log 2 := mul_nonneg (mul_nonneg
      (by norm_num) (mul_nonneg MeasureTheory.measureReal_nonneg
        (sub_nonneg.mpr MeasureTheory.measureReal_le_one))) hLog2.le
    have hVarZero : P * (1 - P) = 0 :=
      ((mul_eq_zero.mp (le_antisymm hVarLe hVarNN)).resolve_right hLog2.ne' |>
        mul_eq_zero.mp).resolve_left (by norm_num)
    have hInfNonpos : sInf (f '' Set.Ioi 0) ≤ 0 := by
      by_contra hGt; push Not at hGt
      let δ : ℝ := sInf (f '' Set.Ioi 0) / 2; have hδ : 0 < δ := half_pos hGt
      have hfJ : f (δ / 2 ^ n) = δ := by
        have hEq : (2 : ℝ) ^ n * (δ / 2 ^ n) = δ := by field_simp
        simp [f, hVarZero, hEq, hδ.le]
      have hLe := csInf_le hBdd ⟨δ / 2 ^ n, div_pos hδ (by positivity), rfl⟩
      have hδEq : δ = sInf (f '' Set.Ioi 0) / 2 := rfl; rw [hfJ] at hLe; linarith [hδEq]
    exact hInfNonpos.trans (by rw [hInfZero])

/-- **Lemma `L:inflow`** for ${\rm Ab}_n$: there exists $c > 0$ ($c = 1/16$) such that
$$I^p_{2n} \ge \inf_{J > 0}\bigl(2^n J \vee
  c\,\mathrm{Var}(L^{\rm Ab}_{2n}(X^p))\,\log(1 / J)\bigr).$$ -/
theorem totalInfluence_gameAb_ge_inflow :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : unitInterval),
      sInf ((fun J : ℝ ↦ max (2 ^ n * J)
        (c * (probAb n (p : ℝ) * (1 - probAb n (p : ℝ))) * Real.log (1 / J))) '' Set.Ioi 0) ≤
        ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true} := by
  refine ⟨1 / 16, by norm_num, fun n p ↦ ?_⟩
  rw [show probAb n (p : ℝ) = (ProbabilityTheory.bernoulliHomMeasure (gameAb n).boundary p).real
    {x | (gameAb n).booleanFn x = true} by rw [probAb_def, Set.projIcc_val]]
  exact totalInfluence_ge_inflow_of_two_pow_mul_max (gameAb n) n p
    (totalInfluence_ge_two_pow_mul_max_gameAb n p)

/-- **Lemma `L:inflow`** for ${\rm aB}_n$: there exists $c > 0$ ($c = 1/16$) such that
$$I^p_{2n} \ge \inf_{J > 0}\bigl(2^n J \vee
  c\,\mathrm{Var}(L^{\rm aB}_{2n}(X^p))\,\log(1 / J)\bigr).$$ -/
theorem totalInfluence_gameaB_ge_inflow :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : unitInterval),
      sInf ((fun J : ℝ ↦ max (2 ^ n * J)
        (c * (probaB n (p : ℝ) * (1 - probaB n (p : ℝ))) * Real.log (1 / J))) '' Set.Ioi 0) ≤
        ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true} := by
  refine ⟨1 / 16, by norm_num, fun n p ↦ ?_⟩
  rw [show probaB n (p : ℝ) = (ProbabilityTheory.bernoulliHomMeasure (gameaB n).boundary p).real
    {x | (gameaB n).booleanFn x = true} by rw [probaB_def, Set.projIcc_val]]
  exact totalInfluence_ge_inflow_of_two_pow_mul_max (gameaB n) n p
    (totalInfluence_ge_two_pow_mul_max_gameaB n p)

end InflowLemma

/-! ### Russo's Formula (`\eqref{eq:russo}`), Monotonicity, Continuity, and Invertibility -/

section RussoAndInvertibility

private lemma evalExtend_const_false {V : Type*} (G : GameGraph V) [IsGameGraph G] (v : V) :
    G.evalExtend (fun _ ↦ false) v = false := by
  induction v using (G.wellFounded_flip).induction with
  | h v ih =>
    by_cases hv : v ∈ G.boundary
    · exact G.evalExtend_boundary _ hv
    · have hvI := G.not_mem_boundary_iff_mem_interior.mp hv
      cases ht : G.turn v
      · rw [G.evalExtend_alice_eq_false_iff _ hvI ht]
        obtain ⟨w, hvw⟩ := G.mem_interior_iff.mp hvI; exact ⟨w, hvw, ih w hvw⟩
      · rw [G.evalExtend_bob_eq_false_iff _ hvI ht]; exact fun w hvw ↦ ih w hvw

private lemma evalExtend_const_true {V : Type*} (G : GameGraph V) [IsGameGraph G] (v : V) :
    G.evalExtend (fun _ ↦ true) v = true := by
  induction v using (G.wellFounded_flip).induction with
  | h v ih =>
    by_cases hv : v ∈ G.boundary
    · exact G.evalExtend_boundary _ hv
    · have hvI := G.not_mem_boundary_iff_mem_interior.mp hv
      cases ht : G.turn v
      · rw [G.evalExtend_alice_eq_true_iff _ hvI ht]; exact fun w hvw ↦ ih w hvw
      · rw [G.evalExtend_bob_eq_true_iff _ hvI ht]
        obtain ⟨w, hvw⟩ := G.mem_interior_iff.mp hvI; exact ⟨w, hvw, ih w hvw⟩

private lemma booleanFn_eq_true_nonempty {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    ({x : G.boundary → Bool | G.booleanFn x = true}).Nonempty :=
  ⟨fun _ ↦ true, by rw [Set.mem_ofPred_eq, G.booleanFn_def]; exact evalExtend_const_true G _⟩

private lemma booleanFn_eq_true_ne_univ {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    {x : G.boundary → Bool | G.booleanFn x = true} ≠ Set.univ := fun hUniv ↦ by
  have hFalse : (fun _ : G.boundary ↦ false) ∈ {x | G.booleanFn x = true} := hUniv ▸ Set.mem_univ _
  rw [Set.mem_ofPred_eq, G.booleanFn_def, evalExtend_const_false] at hFalse
  exact Bool.false_ne_true hFalse

private lemma bernoulliHomMeasure_booleanFn_zero {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    (ProbabilityTheory.bernoulliHomMeasure G.boundary 0).real {x | G.booleanFn x = true} = 0 := by
  rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.to_countable _)),
    Set.indicator_of_notMem] <;> simp [G.booleanFn_def, evalExtend_const_false]

private lemma bernoulliHomMeasure_booleanFn_one {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    (ProbabilityTheory.bernoulliHomMeasure G.boundary 1).real {x | G.booleanFn x = true} = 1 := by
  rw [ProbabilityTheory.bernoulliHomMeasure_one, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.to_countable _)),
    Set.indicator_of_mem] <;> simp [G.booleanFn_def, evalExtend_const_true]

/-- At parameter $p = 0$, Bob's winning probability $P^{\rm Ab}_n(0)$ equals $0$. -/
theorem probAb_zero_param (n : ℕ) : probAb n 0 = 0 := by
  rw [probAb_def, show Set.projIcc 0 1 zero_le_one (0 : ℝ) = 0 from Subtype.ext (by simp)]
  exact bernoulliHomMeasure_booleanFn_zero (gameAb n)
/-- At parameter $p = 1$, Bob's winning probability $P^{\rm Ab}_n(1)$ equals $1$. -/
theorem probAb_one_param (n : ℕ) : probAb n 1 = 1 := by
  rw [probAb_def, show Set.projIcc 0 1 zero_le_one (1 : ℝ) = 1 from Subtype.ext (by simp)]
  exact bernoulliHomMeasure_booleanFn_one (gameAb n)
/-- At parameter $p = 0$, Bob's winning probability $P^{\rm aB}_n(0)$ equals $0$. -/
theorem probaB_zero_param (n : ℕ) : probaB n 0 = 0 := by
  rw [probaB_def, show Set.projIcc 0 1 zero_le_one (0 : ℝ) = 0 from Subtype.ext (by simp)]
  exact bernoulliHomMeasure_booleanFn_zero (gameaB n)
/-- At parameter $p = 1$, Bob's winning probability $P^{\rm aB}_n(1)$ equals $1$. -/
theorem probaB_one_param (n : ℕ) : probaB n 1 = 1 := by
  rw [probaB_def, show Set.projIcc 0 1 zero_le_one (1 : ℝ) = 1 from Subtype.ext (by simp)]
  exact bernoulliHomMeasure_booleanFn_one (gameaB n)
lemma probAb_mem_unitInterval (n : ℕ) (p : ℝ) : probAb n p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probAb_def]; exact ⟨MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩
lemma probaB_mem_unitInterval (n : ℕ) (p : ℝ) : probaB n p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [probaB_def]; exact ⟨MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩

private lemma strictMono_gameGraph_prob {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (P : ℝ → ℝ) (hP : ∀ p : ℝ, P p = (ProbabilityTheory.bernoulliHomMeasure G.boundary
      (Set.projIcc 0 1 zero_le_one p)).real {x | G.booleanFn x = true}) :
    StrictMono (fun p : unitInterval ↦ P (p : ℝ)) := fun p q hpq ↦ by
  dsimp only; rw [hP (p : ℝ), hP (q : ℝ), Set.projIcc_val, Set.projIcc_val]
  exact ProbabilityTheory.bernoulliHomMeasure_real_strictMono_of_isUpperSet
    (isUpperSet_booleanFn_eq_true G) (booleanFn_eq_true_nonempty G)
    (booleanFn_eq_true_ne_univ G) hpq
/-- Strict monotonicity of $p \mapsto P^{\rm Ab}_n(p)$ on `[0, 1]`. -/
theorem strictMono_probAb_unitInterval (n : ℕ) :
    StrictMono (fun p : unitInterval ↦ probAb n (p : ℝ)) :=
  strictMono_gameGraph_prob (gameAb n) (probAb n) (fun _ ↦ probAb_def _ _)
/-- Strict monotonicity of $p \mapsto P^{\rm aB}_n(p)$ on `[0, 1]`. -/
theorem strictMono_probaB_unitInterval (n : ℕ) :
    StrictMono (fun p : unitInterval ↦ probaB n (p : ℝ)) :=
  strictMono_gameGraph_prob (gameaB n) (probaB n) (fun _ ↦ probaB_def _ _)

private lemma continuous_gameGraph_prob {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (P : ℝ → ℝ) (hP : ∀ p : ℝ, P p = (ProbabilityTheory.bernoulliHomMeasure G.boundary
      (Set.projIcc 0 1 zero_le_one p)).real {x | G.booleanFn x = true}) : Continuous P := by
  rw [show P = fun p : ℝ ↦ ProbabilityTheory.multilinearExt {x | G.booleanFn x = true}
      (fun _ ↦ (Set.projIcc 0 1 zero_le_one p : ℝ)) from funext fun p ↦ by
    rw [hP p, ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]]
  exact (ProbabilityTheory.contDiff_multilinearExt _).continuous.comp
    (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_projIcc)
/-- Continuity of $P^{\rm Ab}_n : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_probAb (n : ℕ) : Continuous (probAb n) :=
  continuous_gameGraph_prob (gameAb n) (probAb n) (fun _ ↦ probAb_def _ _)
/-- Continuity of $p \mapsto P^{\rm Ab}_n(p)$ on `[0, 1]`. -/
theorem continuous_probAb_unitInterval (n : ℕ) :
    Continuous (fun p : unitInterval ↦ probAb n (p : ℝ)) :=
  (continuous_probAb n).comp continuous_subtype_val
/-- Continuity of $P^{\rm aB}_n : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_probaB (n : ℕ) : Continuous (probaB n) :=
  continuous_gameGraph_prob (gameaB n) (probaB n) (fun _ ↦ probaB_def _ _)
/-- Continuity of $p \mapsto P^{\rm aB}_n(p)$ on `[0, 1]`. -/
theorem continuous_probaB_unitInterval (n : ℕ) :
    Continuous (fun p : unitInterval ↦ probaB n (p : ℝ)) :=
  (continuous_probaB n).comp continuous_subtype_val

private lemma hasDerivWithinAt_gameGraph_prob {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (P : ℝ → ℝ) (hP : ∀ p : ℝ, P p = (ProbabilityTheory.bernoulliHomMeasure G.boundary
      (Set.projIcc 0 1 zero_le_one p)).real {x | G.booleanFn x = true}) (p : unitInterval) :
    HasDerivWithinAt P (ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | G.booleanFn x = true})
      (Set.Icc 0 1) (p : ℝ) := by
  let A : Set (G.boundary → Bool) := {x | G.booleanFn x = true}
  have hMult : HasDerivAt (fun s : ℝ ↦ ProbabilityTheory.multilinearExt A (fun _ ↦ s))
      (ProbabilityTheory.totalInfluence (fun _ ↦ p) A) (p : ℝ) := by
    have hd := ProbabilityTheory.hasDerivAt_multilinearExt_const_of_isUpperSet
      (isUpperSet_booleanFn_eq_true G) p
    have hSum : (∑ i : G.boundary, (ProbabilityTheory.bernoulliHomMeasure G.boundary p).real
        (ProbabilityTheory.pivotalSet A i)) = ProbabilityTheory.totalInfluence (fun _ ↦ p) A := by
      rw [ProbabilityTheory.totalInfluence_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ProbabilityTheory.coordInfluence_def, ← ProbabilityTheory.bernoulliHomMeasure_def]
    rwa [hSum] at hd
  refine hMult.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
  · rw [hP s]; dsimp only [A]
    rw [← ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
    congr 2; ext _; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
  · rw [hP (p : ℝ), Set.projIcc_val]; dsimp only [A]
    rw [← ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]

/-- **Russo's formula** (`\eqref{eq:russo}`, within `[0, 1]`) for `probAb n`. -/
theorem hasDerivWithinAt_probAb (n : ℕ) (p : unitInterval) :
    HasDerivWithinAt (probAb n)
      (ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameAb n).booleanFn x = true})
      (Set.Icc 0 1) (p : ℝ) :=
  hasDerivWithinAt_gameGraph_prob (gameAb n) (probAb n) (fun _ ↦ probAb_def _ _) p
/-- **Russo's formula** (`\eqref{eq:russo}`) for `probAb n` at interior points $p \in (0, 1)$. -/
theorem hasDerivAt_probAb (n : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    HasDerivAt (probAb n) (ProbabilityTheory.totalInfluence (fun _ ↦ p)
      {x | (gameAb n).booleanFn x = true}) (p : ℝ) :=
  (hasDerivWithinAt_probAb n p).hasDerivAt
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, ⟨hp0, hp1⟩⟩)
/-- **Russo's formula** (`\eqref{eq:russo}`, within `[0, 1]`) for `probaB n`. -/
theorem hasDerivWithinAt_probaB (n : ℕ) (p : unitInterval) :
    HasDerivWithinAt (probaB n)
      (ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (gameaB n).booleanFn x = true})
      (Set.Icc 0 1) (p : ℝ) :=
  hasDerivWithinAt_gameGraph_prob (gameaB n) (probaB n) (fun _ ↦ probaB_def _ _) p
/-- **Russo's formula** (`\eqref{eq:russo}`) for `probaB n` at interior points $p \in (0, 1)$. -/
theorem hasDerivAt_probaB (n : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    HasDerivAt (probaB n) (ProbabilityTheory.totalInfluence (fun _ ↦ p)
      {x | (gameaB n).booleanFn x = true}) (p : ℝ) :=
  (hasDerivWithinAt_probaB n p).hasDerivAt
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, ⟨hp0, hp1⟩⟩)

private lemma gameGraph_sub_eq_integral_totalInfluence {V : Type*} (G : GameGraph V)
    [IsGameGraph G] (p q : unitInterval) :
    (ProbabilityTheory.bernoulliHomMeasure G.boundary q).real {x | G.booleanFn x = true} -
        (ProbabilityTheory.bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = true} =
      ∫ t in (p : ℝ)..(q : ℝ), ProbabilityTheory.totalInfluence
        (fun _ ↦ Set.projIcc 0 1 zero_le_one t) {x | G.booleanFn x = true} := by
  rw [ProbabilityTheory.bernoulliHomMeasure_real_sub_eq_integral_pivotalSet
    (isUpperSet_booleanFn_eq_true G) p q]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ProbabilityTheory.totalInfluence_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.coordInfluence_def, ← ProbabilityTheory.bernoulliHomMeasure_def]

/-- **Integral Russo formula** ($P^{\rm Ab}_n(q) - P^{\rm Ab}_n(p) = \int_p^q I^t_{2n}\,dt$). -/
theorem probAb_sub_eq_integral_totalInfluence (n : ℕ) (p q : unitInterval) :
    probAb n (q : ℝ) - probAb n (p : ℝ) = ∫ t in (p : ℝ)..(q : ℝ), ProbabilityTheory.totalInfluence
      (fun _ ↦ Set.projIcc 0 1 zero_le_one t) {x | (gameAb n).booleanFn x = true} := by
  rw [probAb_def, probAb_def, Set.projIcc_val, Set.projIcc_val]
  exact gameGraph_sub_eq_integral_totalInfluence (gameAb n) p q

/-- **Integral Russo formula** ($P^{\rm aB}_n(q) - P^{\rm aB}_n(p) = \int_p^q I^t_{2n}\,dt$). -/
theorem probaB_sub_eq_integral_totalInfluence (n : ℕ) (p q : unitInterval) :
    probaB n (q : ℝ) - probaB n (p : ℝ) = ∫ t in (p : ℝ)..(q : ℝ), ProbabilityTheory.totalInfluence
      (fun _ ↦ Set.projIcc 0 1 zero_le_one t) {x | (gameaB n).booleanFn x = true} := by
  rw [probaB_def, probaB_def, Set.projIcc_val, Set.projIcc_val]
  exact gameGraph_sub_eq_integral_totalInfluence (gameaB n) p q

/-- Every continuous $P : \mathbb{R} \to \mathbb{R}$ with $P(0)=0, P(1)=1$ maps `[0,1]` onto
`[0,1]`. -/
lemma exists_prob_eq_of_cont (P : ℝ → ℝ) (hP0 : P 0 = 0) (hP1 : P 1 = 1)
    (hCont : Continuous P) (q : unitInterval) : ∃ p : unitInterval, P (p : ℝ) = (q : ℝ) := by
  obtain ⟨p, hp, hEq⟩ := intermediate_value_Icc zero_le_one hCont.continuousOn
    (by rw [hP0, hP1]; exact q.2)
  exact ⟨⟨p, hp⟩, hEq⟩

/-- Inverse winning-probability function $(P^{\rm Ab}_n)^{-1} : [0, 1] \to [0, 1]$. -/
def probAbInv (n : ℕ) (q : unitInterval) : unitInterval :=
  Classical.choose (exists_prob_eq_of_cont (probAb n) (probAb_zero_param n)
    (probAb_one_param n) (continuous_probAb n) q)
lemma probAbInv_def (n : ℕ) (q : unitInterval) : probAbInv n q =
    Classical.choose (exists_prob_eq_of_cont (probAb n) (probAb_zero_param n)
      (probAb_one_param n) (continuous_probAb n) q) := rfl
@[simp] theorem probAb_probAbInv (n : ℕ) (q : unitInterval) :
    probAb n (probAbInv n q : ℝ) = (q : ℝ) :=
  Classical.choose_spec (exists_prob_eq_of_cont (probAb n) (probAb_zero_param n)
    (probAb_one_param n) (continuous_probAb n) q)
@[simp] theorem probAbInv_probAb (n : ℕ) (p : unitInterval) :
    probAbInv n ⟨probAb n (p : ℝ), probAb_mem_unitInterval n (p : ℝ)⟩ = p :=
  (strictMono_probAb_unitInterval n).injective (probAb_probAbInv n _)
/-- Characterization of `probAbInv`: `(P^{\rm Ab}_n)^{-1}(q) = p` iff $P^{\rm Ab}_n(p) = q$. -/
theorem probAbInv_eq_iff (n : ℕ) (p q : unitInterval) :
    probAbInv n q = p ↔ probAb n (p : ℝ) = (q : ℝ) :=
  ⟨fun h ↦ h ▸ probAb_probAbInv n q,
    fun h ↦ (strictMono_probAb_unitInterval n).injective ((probAb_probAbInv n q).trans h.symm)⟩

private lemma strictMono_inv_of_strictMono {f : unitInterval → ℝ} {g : unitInterval → unitInterval}
    (hf : StrictMono f) (hfg : ∀ q : unitInterval, f (g q) = (q : ℝ)) : StrictMono g := by
  intro q₁ q₂ hq; by_contra hLe; push Not at hLe
  have hMono := hf.monotone hLe; rw [hfg, hfg] at hMono; exact absurd hMono (not_le_of_gt hq)
/-- Strict monotonicity of $(P^{\rm Ab}_n)^{-1}$ on `[0, 1]`. -/
theorem strictMono_probAbInv (n : ℕ) : StrictMono (probAbInv n) :=
  strictMono_inv_of_strictMono (strictMono_probAb_unitInterval n) (probAb_probAbInv n)

/-- Inverse winning-probability function $(P^{\rm aB}_n)^{-1} : [0, 1] \to [0, 1]$. -/
def probaBInv (n : ℕ) (q : unitInterval) : unitInterval :=
  Classical.choose (exists_prob_eq_of_cont (probaB n) (probaB_zero_param n)
    (probaB_one_param n) (continuous_probaB n) q)
lemma probaBInv_def (n : ℕ) (q : unitInterval) : probaBInv n q =
    Classical.choose (exists_prob_eq_of_cont (probaB n) (probaB_zero_param n)
      (probaB_one_param n) (continuous_probaB n) q) := rfl
@[simp] theorem probaB_probaBInv (n : ℕ) (q : unitInterval) :
    probaB n (probaBInv n q : ℝ) = (q : ℝ) :=
  Classical.choose_spec (exists_prob_eq_of_cont (probaB n) (probaB_zero_param n)
    (probaB_one_param n) (continuous_probaB n) q)
@[simp] theorem probaBInv_probaB (n : ℕ) (p : unitInterval) :
    probaBInv n ⟨probaB n (p : ℝ), probaB_mem_unitInterval n (p : ℝ)⟩ = p :=
  (strictMono_probaB_unitInterval n).injective (probaB_probaBInv n _)
/-- Characterization of `probaBInv`: `(P^{\rm aB}_n)^{-1}(q) = p` iff $P^{\rm aB}_n(p) = q$. -/
theorem probaBInv_eq_iff (n : ℕ) (p q : unitInterval) :
    probaBInv n q = p ↔ probaB n (p : ℝ) = (q : ℝ) :=
  ⟨fun h ↦ h ▸ probaB_probaBInv n q,
    fun h ↦ (strictMono_probaB_unitInterval n).injective ((probaB_probaBInv n q).trans h.symm)⟩
/-- Strict monotonicity of $(P^{\rm aB}_n)^{-1}$ on `[0, 1]`. -/
theorem strictMono_probaBInv (n : ℕ) : StrictMono (probaBInv n) :=
  strictMono_inv_of_strictMono (strictMono_probaB_unitInterval n) (probaB_probaBInv n)

end RussoAndInvertibility

/-! ### Theorem `T:sharp`: Sharpness of the Phase Transition (`\eqref{sharp}`) -/

section SharpnessTheorem

private lemma nat_pow_four_le_two_pow_three_mul {n : ℕ} (hn : 1 ≤ n) : n ^ 4 ≤ 2 ^ (3 * n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have hBase := ih (by omega : 1 ≤ m + 2)
      have hPow := Nat.pow_le_pow_left (by omega : 2 * (m + 3) ≤ 3 * (m + 2)) 4
      have h1 : (2 * (m + 3)) ^ 4 = 16 * (m + 3) ^ 4 := by ring
      have h2 : (3 * (m + 2)) ^ 4 = 81 * (m + 2) ^ 4 := by ring
      have h3 : (m + 3) ^ 4 ≤ 8 * (m + 2) ^ 4 := by omega
      exact (h3.trans (Nat.mul_le_mul_left 8 hBase)).trans_eq
        (by rw [show 3 * (m + 3) = 3 + 3 * (m + 2) by omega, pow_add]; norm_num)

private lemma n_log_two_sub_log_n_ge {n : ℕ} (hn : 1 ≤ n) :
    (Real.log 2 / 4) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log (n : ℝ) := by
  have hLog := Real.log_le_log (by positivity)
    (by exact_mod_cast nat_pow_four_le_two_pow_three_mul hn : ((n : ℝ) ^ 4) ≤ (2 : ℝ) ^ (3 * n))
  rw [Real.log_pow, Real.log_pow] at hLog; push_cast at hLog; linarith

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_totalInfluence_projIcc {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    Continuous (fun t : ℝ ↦ ProbabilityTheory.totalInfluence
      (fun _ ↦ Set.projIcc 0 1 zero_le_one t) {x | G.booleanFn x = true}) := by
  let A : Set (G.boundary → Bool) := {x | G.booleanFn x = true}
  have hEq : (fun t : ℝ ↦ ProbabilityTheory.totalInfluence
      (fun _ ↦ Set.projIcc 0 1 zero_le_one t) A) = fun t : ℝ ↦ ∑ i : G.boundary,
      ProbabilityTheory.multilinearExt (ProbabilityTheory.pivotalSet A i)
        (fun _ ↦ (Set.projIcc 0 1 zero_le_one t : ℝ)) := by
    ext t; rw [ProbabilityTheory.totalInfluence_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ProbabilityTheory.coordInfluence_def, ← ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
  rw [hEq]
  exact continuous_sum_finset Finset.univ _ fun i _ ↦
    (ProbabilityTheory.contDiff_multilinearExt _).continuous.comp
      (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_projIcc)

private lemma inflow_ge_linear_of_var {n : ℕ} (hn : 1 ≤ n) {c c0 w v : ℝ}
    (hc : 0 < c) (hc0 : 0 < c0) (hc0c : c0 ≤ c) (hw : 0 < w) (hwv : w ≤ v)
    (hWlog : c0 * w * Real.log 2 ≤ 1) : (c0 * w * (Real.log 2 / 4)) * (n : ℝ) ≤
      sInf ((fun J : ℝ ↦ max (2 ^ n * J) (c * v * Real.log (1 / J))) '' Set.Ioi 0) := by
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  let Jn : ℝ := (n : ℝ) / 2 ^ n; have hJnPos : 0 < Jn := div_pos hnPos (by positivity)
  have hLogJn : Real.log (1 / Jn) = (n : ℝ) * Real.log 2 - Real.log (n : ℝ) := by
    rw [show 1 / Jn = (2 : ℝ) ^ n / (n : ℝ) by dsimp only [Jn]; rw [one_div_div],
      Real.log_div (by positivity) hnPos.ne', Real.log_pow]
  have hLogGe : (Real.log 2 / 4) * (n : ℝ) ≤ Real.log (1 / Jn) := by
    rw [hLogJn]; exact n_log_two_sub_log_n_ge hn
  have hLogPos : 0 < Real.log (1 / Jn) := lt_of_lt_of_le (by positivity) hLogGe
  have hLeN : c0 * w * Real.log (1 / Jn) ≤ (n : ℝ) := by
    rw [hLogJn]; have hLogN := Real.log_nonneg (show (1 : ℝ) ≤ n from by exact_mod_cast hn)
    have h1 : c0 * w * ((n : ℝ) * Real.log 2 - Real.log (n : ℝ)) ≤ (c0 * w * Real.log 2) * n := by
      nlinarith [mul_pos hc0 hw]
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hWlog hnPos.le)
  refine le_csInf ⟨_, 1, by norm_num, rfl⟩ fun y ⟨J, hJ, hy⟩ ↦ hy ▸ ?_
  have hC'Le : (c0 * w * (Real.log 2 / 4)) * (n : ℝ) ≤ c0 * w * Real.log (1 / Jn) := by
    rw [mul_assoc (c0 * w)]; exact mul_le_mul_of_nonneg_left hLogGe (mul_pos hc0 hw).le
  by_cases hJGe : Jn ≤ J
  · have hLeft : (n : ℝ) ≤ 2 ^ n * J :=
      (mul_le_mul_of_nonneg_left hJGe (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans_eq'
        (by dsimp only [Jn]; field_simp)
    exact ((hC'Le.trans hLeN).trans hLeft).trans (le_max_left _ _)
  · push Not at hJGe
    have hLogLe := Real.log_le_log (one_div_pos.mpr hJnPos) (one_div_le_one_div_of_le hJ hJGe.le)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hc0c hwv hw.le hc.le) hLogPos.le
    have h2 := mul_le_mul_of_nonneg_left hLogLe (mul_nonneg hc.le (hw.le.trans hwv))
    exact ((hC'Le.trans h1).trans h2).trans (le_max_right _ _)

private lemma sharpness_of_inflow_and_russo {V : ℕ → Type*} (G : ∀ n : ℕ, GameGraph (V n))
    [∀ n, IsGameGraph (G n)] (P : ℕ → ℝ → ℝ) (PInv : ℕ → unitInterval → unitInterval)
    (hPInv : ∀ n (q : unitInterval), P n (PInv n q : ℝ) = (q : ℝ))
    (hMonoP : ∀ n, StrictMono (fun p : unitInterval ↦ P n (p : ℝ)))
    (hMonoInv : ∀ n, StrictMono (PInv n))
    (hSub : ∀ n (p₁ p₂ : unitInterval), P n (p₂ : ℝ) - P n (p₁ : ℝ) =
      ∫ t in (p₁ : ℝ)..(p₂ : ℝ), ProbabilityTheory.totalInfluence
        (fun _ ↦ Set.projIcc 0 1 zero_le_one t) {x | (G n).booleanFn x = true})
    (hInflow : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : unitInterval),
      sInf ((fun J : ℝ ↦ max (2 ^ n * J)
        (c * (P n (p : ℝ) * (1 - P n (p : ℝ))) * Real.log (1 / J))) '' Set.Ioi 0) ≤
        ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (G n).booleanFn x = true})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (PInv n ⟨1 - ε, sub_nonneg.mpr (hε1.trans (by norm_num)), sub_le_self 1 hε0.le⟩ : ℝ) -
        (PInv n ⟨ε, hε0.le, hε1.trans (by norm_num)⟩ : ℝ) ≤ C / (n : ℝ) := by
  obtain ⟨c, hcPos, hcBound⟩ := hInflow
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEpsVarPos : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
  let c0 : ℝ := min c (1 / (ε * (1 - ε) * Real.log 2))
  have hc0Pos : 0 < c0 := lt_min hcPos (one_div_pos.mpr (mul_pos hEpsVarPos hLog2Pos))
  have hc0Wlog : c0 * (ε * (1 - ε)) * Real.log 2 ≤ 1 := by
    rw [mul_assoc c0]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hEpsVarPos hLog2Pos).le).trans
      (one_div_mul_cancel (mul_pos hEpsVarPos hLog2Pos).ne').le
  let c' : ℝ := c0 * (ε * (1 - ε)) * (Real.log 2 / 4)
  have hc'Pos : 0 < c' := by positivity
  refine ⟨1 / c', one_div_pos.mpr hc'Pos, fun n hn ↦ ?_⟩
  let q₁ : unitInterval := ⟨ε, hε0.le, hε1.trans (by norm_num)⟩
  let q₂ : unitInterval := ⟨1 - ε, sub_nonneg.mpr (hε1.trans (by norm_num)), sub_le_self 1 hε0.le⟩
  let p₁ : unitInterval := PInv n q₁; let p₂ : unitInterval := PInv n q₂
  have hpLe : p₁ ≤ p₂ := (hMonoInv n).monotone (show ε ≤ 1 - ε by linarith)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLowerOn : ∀ p : unitInterval, p₁ ≤ p → p ≤ p₂ → c' * (n : ℝ) ≤
      ProbabilityTheory.totalInfluence (fun _ ↦ p) {x | (G n).booleanFn x = true} := by
    intro p hp1 hp2
    have hP1 : ε ≤ P n (p : ℝ) := by have hm := (hMonoP n).monotone hp1; rwa [hPInv n q₁] at hm
    have hP2 : P n (p : ℝ) ≤ 1 - ε := by have hm := (hMonoP n).monotone hp2; rwa [hPInv n q₂] at hm
    have hVarGe : ε * (1 - ε) ≤ P n (p : ℝ) * (1 - P n (p : ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hP2)]
    exact (inflow_ge_linear_of_var hn hcPos hc0Pos (min_le_left _ _) hEpsVarPos hVarGe
      hc0Wlog).trans (hcBound n p)
  have hSubVal : (1 - ε) - ε = ∫ t in (p₁ : ℝ)..(p₂ : ℝ),
      ProbabilityTheory.totalInfluence (fun _ ↦ Set.projIcc 0 1 zero_le_one t)
        {x | (G n).booleanFn x = true} := by
    have h1 := hSub n p₁ p₂
    change P n (PInv n q₂ : ℝ) - P n (PInv n q₁ : ℝ) = _ at h1
    rwa [hPInv n q₁, hPInv n q₂] at h1
  have hIntLe : c' * (n : ℝ) * ((p₂ : ℝ) - (p₁ : ℝ)) ≤ (1 - ε) - ε := by
    rw [hSubVal, ← show ∫ _t in (p₁ : ℝ)..(p₂ : ℝ), c' * (n : ℝ) =
        c' * (n : ℝ) * ((p₂ : ℝ) - (p₁ : ℝ)) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on hpLe intervalIntegrable_const
      ((continuous_totalInfluence_projIcc (G n)).intervalIntegrable _ _) fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨p₁.2.1.trans ht.1, ht.2.trans p₂.2.2⟩
    refine hLowerOn (Set.projIcc 0 1 zero_le_one t) ?_ ?_
    · change (p₁ : ℝ) ≤ (Set.projIcc 0 1 zero_le_one t : ℝ)
      rw [Set.projIcc_of_mem zero_le_one htIcc]; exact ht.1
    · change (Set.projIcc 0 1 zero_le_one t : ℝ) ≤ (p₂ : ℝ)
      rw [Set.projIcc_of_mem zero_le_one htIcc]; exact ht.2
  calc (p₂ : ℝ) - (p₁ : ℝ) ≤ 1 / (c' * (n : ℝ)) :=
        (le_div_iff₀' (mul_pos hc'Pos hnPos)).mpr (by linarith)
    _ = (1 / c') / (n : ℝ) := by rw [div_div]

/-- **Theorem `T:sharp`** (`\eqref{sharp}`) for ${\rm Ab}_n$:
$\forall 0 < \varepsilon \le 1/2$, $\exists C > 0$ with $(P^{\rm Ab}_n)^{-1}(1-\varepsilon) -
(P^{\rm Ab}_n)^{-1}(\varepsilon) \le C/n$ ($n \ge 1$). -/
theorem sharpness_probAb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (probAbInv n ⟨1 - ε, sub_nonneg.mpr (hε1.trans (by norm_num)),
          sub_le_self 1 hε0.le⟩ : ℝ) -
        (probAbInv n ⟨ε, hε0.le, hε1.trans (by norm_num)⟩ : ℝ) ≤ C / (n : ℝ) :=
  sharpness_of_inflow_and_russo gameAb probAb probAbInv probAb_probAbInv
    strictMono_probAb_unitInterval strictMono_probAbInv probAb_sub_eq_integral_totalInfluence
    totalInfluence_gameAb_ge_inflow hε0 hε1

/-- **Theorem `T:sharp`** (`\eqref{sharp}`) for ${\rm aB}_n$:
$\forall 0 < \varepsilon \le 1/2$, $\exists C > 0$ with $(P^{\rm aB}_n)^{-1}(1-\varepsilon) -
(P^{\rm aB}_n)^{-1}(\varepsilon) \le C/n$ ($n \ge 1$). -/
theorem sharpness_probaB {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (probaBInv n ⟨1 - ε, sub_nonneg.mpr (hε1.trans (by norm_num)),
          sub_le_self 1 hε0.le⟩ : ℝ) -
        (probaBInv n ⟨ε, hε0.le, hε1.trans (by norm_num)⟩ : ℝ) ≤ C / (n : ℝ) :=
  sharpness_of_inflow_and_russo gameaB probaB probaBInv probaB_probaBInv
    strictMono_probaB_unitInterval strictMono_probaBInv probaB_sub_eq_integral_totalInfluence
    totalInfluence_gameaB_ge_inflow hε0 hε1

end SharpnessTheorem
end Papers.arxiv_2409_02660
