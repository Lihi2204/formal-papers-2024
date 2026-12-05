module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.VertexCover
public import Papers.arxiv_2410_16231.Corridor

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Direct Unconditional NP-Completeness of the Flow-Refueling CSLP

Establishes direct unconditional $\mathrm{NP}$-completeness of the Section 3 flow-refueling
Charging Station Location Problem (`Equations (1)–(5)`, `sec:Problem Statement`, connecting
directly to Section 4 Theorem 1 `theorem1`) of Tina Radvand, Alireza Talebpour, and Homa
Khosravian, *"A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under standard Lean axioms.

## Main declarations

- **Section 3 CSLP decision carrier & language**: `CSLPDecisionInstance`,
  `CSLPDecisionInstance.toNetwork`, `cslpLanguage`, `mem_cslpLanguage_iff`,
  `mem_cslpLanguage_iff_checkTripHalfRange`, `mem_cslpLanguage_iff_exists_optimal`.
- **Injective polynomial-size encoding & $\mathrm{NP}$ membership**: `encodeCSLP`,
  `length_encodeCSLP_ge_sq`, `encodeCSLP_injective`, `cslpLanguage_inNP`.
- **Direct unconditional reduction from Vertex Cover**: `vertexCoverToCSLP`,
  `vertexCoverToCSLP_mem_iff`, `computableInPolyTime_vertexCoverToCSLP`,
  `polyTimeManyOneReducible_vertexCover_cslp`, `polyTimeManyOneReducible_threeSAT_cslp`,
  `cslpLanguage_isNPHard`, `cslpLanguage_isNPComplete`, `inP_cslpLanguage_iff_eq`,
  `exists_mem_and_not_mem_cslpLanguage`.

## Source correspondence

- `main.tex`, Section 3 (`sec:Problem Statement`, Equations (1)–(5), lines 105–147) and Section 4
  (`Complexity Analysis`, Theorem 1 `theorem1`, lines 148–189).
-/

public section

namespace Papers.arxiv_2410_16231

open Computability

/-! ### Section 1: Finite CSLP Decision Carrier and Optimal-Placement Characterization -/

/-- Finite integer-distance, positive-even-range decision instance of the Section 3
flow-refueling Charging Station Location Problem (`Equations (1)–(5)`). -/
structure CSLPDecisionInstance where
  /-- Number of candidate charging station locations `|N|`. -/
  numNodes : ℕ
  /-- Underlying undirected road network graph `G = (N, E)`. -/
  graph : SimpleGraph (Fin numNodes)
  /-- Symmetric natural-number road distance between network nodes. -/
  edgeWeight : Fin numNodes → Fin numNodes → ℕ
  /-- Symmetry of road distances. -/
  edgeWeight_symm : ∀ u v, edgeWeight u v = edgeWeight v u
  /-- Half-battery EV driving range `R / 2 > 0` (full range `R = 2 * halfRange`). -/
  halfRange : ℕ
  /-- Positivity of `halfRange`. -/
  halfRange_pos : 0 < halfRange
  /-- Finite list of predetermined simple routes `Q`. -/
  trips : List (TripPath (Fin numNodes))
  /-- Every predetermined trip traverses edges of `graph`. -/
  trips_valid : ∀ p ∈ trips, p.nodes.IsChain graph.Adj
  /-- Station-count budget `C`. -/
  budget : ℕ

/-- Associated Section 3 `TransportationNetwork` for `I : CSLPDecisionInstance`, with full EV
range `R = 2 * I.halfRange` and edge lengths `(I.edgeWeight u v : ℝ)`. -/
def CSLPDecisionInstance.toNetwork (I : CSLPDecisionInstance) :
    TransportationNetwork (Fin I.numNodes) (Fin I.trips.length) where
  graph := I.graph
  edgeLen u v := (I.edgeWeight u v : ℝ)
  edgeLen_symm u v := congrArg Nat.cast (I.edgeWeight_symm u v)
  edgeLen_nonneg _ _ := Nat.cast_nonneg _
  range := (2 * I.halfRange : ℝ)
  range_pos := by
    have hpos : (0 : ℝ) < (I.halfRange : ℝ) := Nat.cast_pos.mpr I.halfRange_pos
    linarith
  trips q := I.trips[q.1]
  trips_valid q := I.trips_valid (I.trips[q.1]) (List.getElem_mem _)

/-- Decision language of the Section 3 flow-refueling CSLP: instances admitting a feasible binary
station placement `S` (`Equations (2)–(5)`) with `stationCount S ≤ I.budget` (`Equation (1)`). -/
def cslpLanguage : Set CSLPDecisionInstance :=
  {I | ∃ S : Fin I.numNodes → Bool, IsFeasiblePlacement I.toNetwork S ∧ stationCount S ≤ I.budget}

@[simp]
lemma mem_cslpLanguage_iff {I : CSLPDecisionInstance} :
    I ∈ cslpLanguage ↔
      ∃ S : Fin I.numNodes → Bool,
        IsFeasiblePlacement I.toNetwork S ∧ stationCount S ≤ I.budget := by
  rfl

/-- Exact computability bridge for `cslpLanguage` via `checkTripHalfRange`. -/
theorem mem_cslpLanguage_iff_checkTripHalfRange (I : CSLPDecisionInstance) :
    I ∈ cslpLanguage ↔
      ∃ S : Fin I.numNodes → Bool,
        (∀ q : Fin I.trips.length,
          checkTripHalfRange I.edgeWeight I.halfRange I.trips[q.1] S = true) ∧
        stationCount S ≤ I.budget := by
  rw [mem_cslpLanguage_iff]
  refine exists_congr fun S ↦ and_congr_left fun _ ↦ ?_
  rw [isFeasiblePlacement_iff_checkTripHalfRange I.toNetwork I.edgeWeight I.halfRange
    (fun q : Fin I.trips.length ↦ I.trips[q.1]) (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) S]
  simp only [decide_eq_true_eq]

/-- Equivalence between `I ∈ cslpLanguage` and the existence of an `IsOptimalPlacement`
(`Equations (1)–(5)`) of cost at most `I.budget`. -/
theorem mem_cslpLanguage_iff_exists_optimal (I : CSLPDecisionInstance) :
    I ∈ cslpLanguage ↔
      ∃ S : Fin I.numNodes → Bool,
        IsOptimalPlacement I.toNetwork S ∧ stationCount S ≤ I.budget := by
  rw [mem_cslpLanguage_iff]
  constructor
  · rintro ⟨S₀, hfeas₀, hle₀⟩
    classical
    let F : Finset (Fin I.numNodes → Bool) :=
      Finset.univ.filter fun S ↦ IsFeasiblePlacement I.toNetwork S
    have hS₀ : S₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas₀⟩
    obtain ⟨S, hSF, hmin⟩ := Finset.exists_min_image F stationCount ⟨S₀, hS₀⟩
    have hfeas : IsFeasiblePlacement I.toNetwork S := (Finset.mem_filter.mp hSF).2
    have hopt : IsOptimalPlacement I.toNetwork S := isOptimalPlacement_iff.mpr
      ⟨hfeas, fun S' hS' ↦ hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
    exact ⟨S, hopt, (hmin S₀ hS₀).trans hle₀⟩
  · rintro ⟨S, hopt, hle⟩
    exact ⟨S, (isOptimalPlacement_iff.mp hopt).1, hle⟩

/-! ### Section 2: Injective Polynomial-Size Encoding `encodeCSLP` -/

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pnth {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken
private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma punary {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea id (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat
private lemma psum_lt [Finite αΓ] {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).map (fun i ↦ f (x, i))).sum) := by
  have hrep : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ List.replicate (f p) true) :=
    (hf.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  exact ((hbound.build_flatMap_bool hrep).comp
    (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [List.length_flatMap]
    congr 1; ext i; simp
end PolyComb

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h₁ : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have h₂ : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (ha h₁) (hb h₂)

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private lemma tripPath_length_le (n : ℕ) (p : TripPath (Fin n)) : p.nodes.length ≤ n := by
  rw [← List.toFinset_card_of_nodup p.nodup]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private def encodeEdgeWeights (I : CSLPDecisionInstance) : List Bool :=
  (((List.finRange I.numNodes).flatMap fun u ↦
    (List.finRange I.numNodes).map fun v ↦ I.edgeWeight u v)).flatMap encodeUnaryNat

private lemma nthUnaryToken_encodeEdgeWeights (I : CSLPDecisionInstance)
    (u v : Fin I.numNodes) :
    nthUnaryToken (encodeEdgeWeights I) (u.1 * I.numNodes + v.1) = I.edgeWeight u v := by
  rw [encodeEdgeWeights, nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
  rw [getElem?_flatMap_const (m := I.numNodes) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

private def encodeTripTokens (n : ℕ) (p : TripPath (Fin n)) : List ℕ :=
  p.nodes.length :: (List.range n).map (fun k ↦ (p.nodes[k]?.map Fin.val).getD 0)

private lemma length_encodeTripTokens (n : ℕ) (p : TripPath (Fin n)) :
    (encodeTripTokens n p).length = n + 1 := by
  simp [encodeTripTokens]

private def encodeTrips (I : CSLPDecisionInstance) : List Bool :=
  (I.trips.flatMap (encodeTripTokens I.numNodes)).flatMap encodeUnaryNat

private lemma nthUnaryToken_encodeTrips_len (I : CSLPDecisionInstance)
    (q : Fin I.trips.length) :
    nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) = (I.trips[q.1]).nodes.length := by
  rw [encodeTrips, nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
  have hidx : q.1 * (I.numNodes + 1) = q.1 * (I.numNodes + 1) + 0 := (Nat.add_zero _).symm
  rw [hidx, getElem?_flatMap_const (m := I.numNodes + 1)
    (length_encodeTripTokens I.numNodes) I.trips q.1 0 (by omega)]
  simp [q.2, encodeTripTokens]

private lemma nthUnaryToken_encodeTrips_node (I : CSLPDecisionInstance)
    (q : Fin I.trips.length) {k : ℕ} (hk : k < I.numNodes) :
    nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (k + 1)) =
      (((I.trips[q.1]).nodes)[k]?.map Fin.val).getD 0 := by
  rw [encodeTrips, nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD]
  rw [getElem?_flatMap_const (m := I.numNodes + 1)
    (length_encodeTripTokens I.numNodes) I.trips q.1 (k + 1) (by omega)]
  simp [q.2, hk, encodeTripTokens]

/-- Canonical injective polynomial-size encoding of `CSLPDecisionInstance`, storing the finite
graph `⟨numNodes, graph⟩`, all `numNodes × numNodes` unary edge weights, unary `halfRange`,
unary trip count, fixed-stride unary trip node sequences, and unary `budget`. -/
noncomputable def encodeCSLP (I : CSLPDecisionInstance) :
    List (((((Bool ⊕ Bool) ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) :=
  encodeProdList
    (encodeProdList
      (encodeProdList
        (encodeProdList
          (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
          unaryUnit)
        unaryUnit)
      (id : List Bool → List Bool))
    unaryUnit
    (((((⟨I.numNodes, I.graph⟩, encodeEdgeWeights I), I.halfRange),
      I.trips.length), encodeTrips I), I.budget)

/-- Lower bound on `(encodeCSLP I).length` in terms of `I.numNodes`. -/
theorem length_encodeCSLP_ge_sq (I : CSLPDecisionInstance) :
    I.numNodes * I.numNodes ≤ (encodeCSLP I).length := by
  simp only [encodeCSLP, length_encodeProdList, SimpleGraph.length_encodeFinGraph, id_eq,
    length_unaryUnit]
  omega

/-- `encodeCSLP` is genuinely injective on `CSLPDecisionInstance`. -/
theorem encodeCSLP_injective : Function.Injective encodeCSLP := by
  rintro ⟨n₁, G₁, w₁, hws₁, hr₁, hrp₁, tr₁, htv₁, b₁⟩
         ⟨n₂, G₂, w₂, hws₂, hr₂, hrp₂, tr₂, htv₂, b₂⟩ h
  have hinj_u : Function.Injective unaryUnit := fun x y hxy ↦ by
    simpa [length_unaryUnit] using congrArg List.length hxy
  have hinj :=
    encodeProdList_injective
      (encodeProdList_injective
        (encodeProdList_injective
          (encodeProdList_injective
            (encodeProdList_injective SimpleGraph.encodeFinGraph_injective Function.injective_id)
            hinj_u)
          hinj_u)
        Function.injective_id)
      hinj_u h
  rcases Prod.mk.inj hinj with ⟨h5, rfl⟩
  rcases Prod.mk.inj h5 with ⟨h4, htrBits⟩
  rcases Prod.mk.inj h4 with ⟨h3, htrLen⟩
  rcases Prod.mk.inj h3 with ⟨h2, rfl⟩
  rcases Prod.mk.inj h2 with ⟨hG, hwBits⟩
  cases hG
  let I₁ : CSLPDecisionInstance := ⟨n₁, G₁, w₁, hws₁, hr₁, hrp₁, tr₁, htv₁, b₁⟩
  let I₂ : CSLPDecisionInstance := ⟨n₁, G₁, w₂, hws₂, hr₁, hrp₂, tr₂, htv₂, b₁⟩
  have hw_eq : w₁ = w₂ := by
    funext u v
    have huv := congrArg (fun L ↦ nthUnaryToken L (u.1 * n₁ + v.1)) hwBits
    have h₁ := nthUnaryToken_encodeEdgeWeights I₁ u v
    have h₂ := nthUnaryToken_encodeEdgeWeights I₂ u v
    exact h₁.symm.trans (huv.trans h₂)
  have htr_eq : tr₁ = tr₂ := by
    refine List.ext_getElem htrLen fun q hq₁ hq₂ ↦ ?_
    have hlen_q : (tr₁[q]).nodes.length = (tr₂[q]).nodes.length := by
      have hq := congrArg (fun L ↦ nthUnaryToken L (q * (n₁ + 1))) htrBits
      have h₁ := nthUnaryToken_encodeTrips_len I₁ ⟨q, hq₁⟩
      have h₂ := nthUnaryToken_encodeTrips_len I₂ ⟨q, hq₂⟩
      exact h₁.symm.trans (hq.trans h₂)
    have hle₁ : (tr₁[q]).nodes.length ≤ n₁ := tripPath_length_le n₁ tr₁[q]
    have hnodes : (tr₁[q]).nodes = (tr₂[q]).nodes := by
      refine List.ext_getElem hlen_q fun k hk₁ hk₂ ↦ ?_
      have hk_lt : k < n₁ := lt_of_lt_of_le hk₁ hle₁
      have htok := congrArg (fun L ↦ nthUnaryToken L (q * (n₁ + 1) + (k + 1))) htrBits
      have h₁ := nthUnaryToken_encodeTrips_node I₁ ⟨q, hq₁⟩ hk_lt
      have h₂ := nthUnaryToken_encodeTrips_node I₂ ⟨q, hq₂⟩ hk_lt
      have heq_val : ((tr₁[q]).nodes[k]).1 = ((tr₂[q]).nodes[k]).1 := by
        have hcomb := h₁.symm.trans (htok.trans h₂)
        simpa [I₁, I₂, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] using hcomb
      exact Fin.ext heq_val
    rcases hp₁ : tr₁[q] with ⟨nds₁, hne₁, hnd₁⟩
    rcases hp₂ : tr₂[q] with ⟨nds₂, hne₂, hnd₂⟩
    rw [hp₁, hp₂] at hnodes
    dsimp only at hnodes
    subst hnodes
    rfl
  subst hw_eq htr_eq
  rfl

/-! ### Section 3: Polynomial-Time Verification (`cslpLanguage ∈ NP`) -/

private lemma stepPos_eq_sum_range {V : Type*} (wNat : V → V → ℕ) :
    ∀ (L : List V) (k : ℕ), k < L.length →
      stepPos wNat L k =
        ((List.range k).map fun t ↦
          match L[t]?, L[t + 1]? with
          | some u, some v => wNat u v
          | _, _ => 0).sum
  | [], _, hk => by simp at hk
  | [_], k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | _ :: _ :: _, 0, _ => by simp
  | u :: v :: vs, k + 1, hk => by
    rw [stepPos_cons_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    congr 1
    exact stepPos_eq_sum_range wNat (v :: vs) k (by simp only [List.length_cons] at hk ⊢; omega)

private def effStepIdx (len a : ℕ) : ℕ :=
  if a = 0 then 0 else if a ≤ len then a - 1 else len - 1

private lemma getElem_extNodes_cases {V : Type*} (p : TripPath V) {a : ℕ}
    (ha : a < p.nodes.length + 2) :
    p.extNodes[a]'(by simp [TripPath.extNodes_def]; omega) =
      if h0 : a = 0 then .origin
      else if hle : a ≤ p.nodes.length then .net (p.nodes[a - 1]'(by omega))
      else .dest := by
  by_cases h0 : a = 0
  · subst h0
    simp [TripPath.extNodes_def]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    by_cases hle : k + 1 ≤ p.nodes.length
    · have hk : k < (p.nodes.map ExtNode.net).length := by simp; omega
      simp only [Nat.succ_ne_zero, ↓reduceDIte, hle]
      simp [TripPath.extNodes_def, List.getElem_append_left hk]
    · have hk_eq : k = p.nodes.length := by omega
      subst hk_eq
      simp [TripPath.extNodes_def]

private lemma extPos_getElem_extNodes {V : Type*} [DecidableEq V] (wNat : V → V → ℕ)
    (p : TripPath V) {a : ℕ} (ha : a < p.nodes.length + 2) :
    extPos wNat p (p.extNodes[a]'(by simp [TripPath.extNodes_def]; omega)) =
      stepPos wNat p.nodes (effStepIdx p.nodes.length a) := by
  rw [getElem_extNodes_cases p ha]
  by_cases h0 : a = 0
  · subst h0; simp [effStepIdx]
  · by_cases hle : a ≤ p.nodes.length
    · have hk : a - 1 < p.nodes.length := by omega
      have hidx : p.nodes.idxOf (p.nodes[a - 1]'hk) = a - 1 :=
        List.Nodup.idxOf_getElem p.nodup (a - 1) hk
      simp [h0, hle, effStepIdx, hidx]
    · simp [h0, hle, effStepIdx]

private lemma checkTripHalfRange_eq_indexed {V : Type*} [DecidableEq V] (wNat : V → V → ℕ)
    (halfR : ℕ) (p : TripPath V) (S : V → Bool) :
    checkTripHalfRange wNat halfR p S =
      (List.range (p.nodes.length + 1)).all fun a ↦
        if ha : a < p.nodes.length + 1 then
          let extVal (x : ℕ) (hx : x < p.nodes.length + 2) : Bool :=
            if h : x = 0 ∨ x = p.nodes.length + 1 then true
            else S (p.nodes[x - 1]'(by omega))
          !(extVal a (by omega)) ||
            (List.range (p.nodes.length + 2)).any fun b ↦
              if hb : b < p.nodes.length + 2 then
                decide (a < b) &&
                decide (stepPos wNat p.nodes (effStepIdx p.nodes.length b) -
                  stepPos wNat p.nodes (effStepIdx p.nodes.length a) ≤
                    if 0 < a ∧ 0 < b ∧ b ≤ p.nodes.length then 2 * halfR else halfR) &&
                extVal b hb
              else false
        else true := by
  have hchk_len : p.checkNodes.length = p.nodes.length + 1 := by simp [TripPath.checkNodes_def]
  have hext_len : p.extNodes.length = p.nodes.length + 2 := by simp [TripPath.extNodes_def]
  have hchk_get : ∀ (a : ℕ) (ha : a < p.nodes.length + 1),
      p.checkNodes[a]'(by omega) = p.extNodes[a]'(by omega) := by
    intro a ha
    cases a with
    | zero => simp [TripPath.checkNodes_def, TripPath.extNodes_def]
    | succ k =>
      have hk : k < (p.nodes.map ExtNode.net).length := by simp; omega
      simp [TripPath.checkNodes_def, TripPath.extNodes_def, List.getElem_append_left hk]
  have hextPl : ∀ (x : ℕ) (hx : x < p.nodes.length + 2),
      extPlacement S (p.extNodes[x]'(by omega)) =
        if h : x = 0 ∨ x = p.nodes.length + 1 then true
        else S (p.nodes[x - 1]'(by omega)) := by
    intro x hx
    rw [getElem_extNodes_cases p hx]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hxle : x ≤ p.nodes.length
      · have hne_last : x ≠ p.nodes.length + 1 := by omega
        simp [hx0, hxle, hne_last]
      · have hlast : x = p.nodes.length + 1 := by omega
        subst hlast
        have hnot_le : ¬ (p.nodes.length + 1 ≤ p.nodes.length) := by omega
        simp [hnot_le]
  apply Bool.eq_iff_iff.mpr
  rw [checkTripHalfRange_def]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall a ha
    simp only [ha, ↓reduceDIte]
    have hmem : p.extNodes[a]'(by omega) ∈ p.checkNodes := by
      rw [← hchk_get a ha]; exact List.getElem_mem _
    have h1 := hall _ hmem
    rw [Bool.or_eq_true] at h1 ⊢
    rcases h1 with hnot | hex
    · left
      rwa [hextPl a (by omega)] at hnot
    · right
      rw [List.any_eq_true] at hex ⊢
      rcases hex with ⟨j, hj_mem, hj_ok⟩
      obtain ⟨b, hb_len, rfl⟩ := List.getElem_of_mem hj_mem
      have hb : b < p.nodes.length + 2 := by omega
      refine ⟨b, List.mem_range.mpr hb, ?_⟩
      simp only [hb, ↓reduceDIte]
      have hidx_a := List.Nodup.idxOf_getElem p.extNodes_nodup a (by omega)
      have hidx_b := List.Nodup.idxOf_getElem p.extNodes_nodup b hb_len
      rw [hidx_a, hidx_b, extPos_getElem_extNodes wNat p (a := a) (by omega),
          extPos_getElem_extNodes wNat p (a := b) hb, hextPl b hb,
          getElem_extNodes_cases p (a := a) (by omega), getElem_extNodes_cases p hb] at hj_ok
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0; simp at hj_ok
        · by_cases hble : b ≤ p.nodes.length
          · simpa [hb0, hble] using hj_ok
          · have hblast : b = p.nodes.length + 1 := by omega
            subst hblast
            simpa [show ¬ p.nodes.length + 1 ≤ p.nodes.length by omega] using hj_ok
      · have hale : a ≤ p.nodes.length := by omega
        have hapos : 0 < a := by omega
        by_cases hb0 : b = 0
        · subst hb0; simp [ha0, hale] at hj_ok
        · have hbpos : 0 < b := by omega
          by_cases hble : b ≤ p.nodes.length
          · simpa [ha0, hale, hapos, hb0, hbpos, hble] using hj_ok
          · have hblast : b = p.nodes.length + 1 := by omega
            subst hblast
            simpa [ha0, hale, show ¬ p.nodes.length + 1 ≤ p.nodes.length by omega] using hj_ok
  · intro hall i hi_mem
    obtain ⟨a, ha_len, rfl⟩ := List.getElem_of_mem hi_mem
    have ha : a < p.nodes.length + 1 := by omega
    have h1 := hall a ha
    simp only [ha, ↓reduceDIte] at h1
    rw [Bool.or_eq_true] at h1
    rw [hchk_get a ha, Bool.or_eq_true]
    rcases h1 with hnot | hex
    · left
      rwa [hextPl a (by omega)]
    · right
      rw [List.any_eq_true] at hex ⊢
      rcases hex with ⟨b, hb_mem, hb_ok⟩
      have hb : b < p.nodes.length + 2 := List.mem_range.mp hb_mem
      simp only [hb, ↓reduceDIte] at hb_ok
      refine ⟨p.extNodes[b]'(by omega), List.getElem_mem _, ?_⟩
      have hidx_a := List.Nodup.idxOf_getElem p.extNodes_nodup a (by omega)
      have hidx_b := List.Nodup.idxOf_getElem p.extNodes_nodup b (by omega)
      rw [hidx_a, hidx_b, extPos_getElem_extNodes wNat p (a := a) (by omega),
          extPos_getElem_extNodes wNat p (a := b) hb, hextPl b hb,
          getElem_extNodes_cases p (a := a) (by omega), getElem_extNodes_cases p hb]
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0; simp at hb_ok
        · by_cases hble : b ≤ p.nodes.length
          · simpa [hb0, hble] using hb_ok
          · have hblast : b = p.nodes.length + 1 := by omega
            subst hblast
            simpa [show ¬ p.nodes.length + 1 ≤ p.nodes.length by omega] using hb_ok
      · have hale : a ≤ p.nodes.length := by omega
        have hapos : 0 < a := by omega
        by_cases hb0 : b = 0
        · subst hb0; simp at hb_ok
        · have hbpos : 0 < b := by omega
          by_cases hble : b ≤ p.nodes.length
          · simpa [ha0, hale, hapos, hb0, hbpos, hble] using hb_ok
          · have hblast : b = p.nodes.length + 1 := by omega
            subst hblast
            simpa [ha0, hale, show ¬ p.nodes.length + 1 ≤ p.nodes.length by omega] using hb_ok

/-- `cslpLanguage` belongs to $\mathrm{NP}$ under `encodeCSLP`. -/
theorem cslpLanguage_inNP : InNP encodeCSLP cslpLanguage := by
  let encRaw :=
    encodeProdList
      (encodeProdList
        (encodeProdList
          (encodeProdList
            (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
            unaryUnit)
          unaryUnit)
        (id : List Bool → List Bool))
      unaryUnit
  let enc := encodeProdList encodeCSLP (id : List Bool → List Bool)
  let encQ := encodeProdList enc unaryUnit
  let encQA := encodeProdList encQ unaryUnit
  let encQAB := encodeProdList encQA unaryUnit
  let encStep := encodeProdList encQAB unaryUnit
  have htoRaw : ComputableInPolyTime encodeCSLP encRaw
      (fun I ↦ (((((⟨I.numNodes, I.graph⟩, encodeEdgeWeights I), I.halfRange),
        I.trips.length), encodeTrips I), I.budget)) :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  have hI : ComputableInPolyTime enc encodeCSLP (fun p : CSLPDecisionInstance × List Bool ↦ p.1) :=
    pfst
  have hcert : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : CSLPDecisionInstance × List Bool ↦ p.2) := psnd
  have hgraphI : ComputableInPolyTime encodeCSLP SimpleGraph.encodeFinGraph
      (fun I ↦ ⟨I.numNodes, I.graph⟩) :=
    htoRaw.comp (((((pfst.comp pfst).comp pfst).comp pfst).comp pfst))
  have hn0 : ComputableInPolyTime encodeCSLP unaryUnit (fun I ↦ I.numNodes) :=
    (hgraphI.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numNodes) := hI.comp hn0
  have hwBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ encodeEdgeWeights p.1) :=
    hI.comp (htoRaw.comp ((((pfst.comp pfst).comp pfst).comp pfst).comp psnd))
  have hhalfR : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.halfRange) :=
    hI.comp (htoRaw.comp (((pfst.comp pfst).comp pfst).comp psnd))
  have hnumTrips : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.trips.length) :=
    hI.comp (htoRaw.comp ((pfst.comp pfst).comp psnd))
  have htrBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ encodeTrips p.1) :=
    hI.comp (htoRaw.comp (pfst.comp psnd))
  have hbudget : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.budget) :=
    hI.comp (htoRaw.comp psnd)
  have hcnt : ComputableInPolyTime enc unaryUnit
      (fun p ↦ ((List.range p.1.numNodes).filter (fun u ↦ p.2.getD u false)).length) :=
    hn.count_lt (pgetD (pfst.comp hcert) psnd)
  have hBudgetOk := ple hcnt hbudget
  -- Level Q: (p, q)
  have htrQ : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun x ↦ encodeTrips x.1.1) := pfst.comp htrBits
  have hnQ : ComputableInPolyTime encQ unaryUnit (fun x ↦ x.1.1.numNodes) := pfst.comp hn
  have hqQ : ComputableInPolyTime encQ unaryUnit (fun x ↦ x.2) := psnd
  have hlenQ : ComputableInPolyTime encQ unaryUnit
      (fun x ↦ nthUnaryToken (encodeTrips x.1.1) (x.2 * (x.1.1.numNodes + 1))) :=
    pnth htrQ (pmul hqQ (padd hnQ (pconst 1)))
  -- Level QA: ((p, q), a)
  have hcertQA : ComputableInPolyTime encQA (id : List Bool → List Bool) (fun x ↦ x.1.1.2) :=
    (pfst.comp pfst).comp hcert
  have htrQA : ComputableInPolyTime encQA (id : List Bool → List Bool)
      (fun x ↦ encodeTrips x.1.1.1) := pfst.comp htrQ
  have hnQA : ComputableInPolyTime encQA unaryUnit (fun x ↦ x.1.1.1.numNodes) := pfst.comp hnQ
  have hqQA : ComputableInPolyTime encQA unaryUnit (fun x ↦ x.1.2) := pfst.comp psnd
  have hlenQA : ComputableInPolyTime encQA unaryUnit
      (fun x ↦ nthUnaryToken (encodeTrips x.1.1.1) (x.1.2 * (x.1.1.1.numNodes + 1))) :=
    pfst.comp hlenQ
  have haQA : ComputableInPolyTime encQA unaryUnit (fun x ↦ x.2) := psnd
  have hnodeA : ComputableInPolyTime encQA unaryUnit
      (fun x ↦ nthUnaryToken (encodeTrips x.1.1.1)
        (x.1.2 * (x.1.1.1.numNodes + 1) + ((x.2 - 1) + 1))) :=
    pnth htrQA (padd (pmul hqQA (padd hnQA (pconst 1))) (padd (psub haQA (pconst 1)) (pconst 1)))
  have hextValA : ComputableInPolyTime encQA encodeBool
      (fun x ↦ (decide (x.2 = 0) || decide (x.2 = nthUnaryToken (encodeTrips x.1.1.1)
        (x.1.2 * (x.1.1.1.numNodes + 1)) + 1)) ||
        x.1.1.2.getD (nthUnaryToken (encodeTrips x.1.1.1)
          (x.1.2 * (x.1.1.1.numNodes + 1) + ((x.2 - 1) + 1))) false) :=
    ((peq haQA (pconst 0)).or (peq haQA (padd hlenQA (pconst 1)))).or (pgetD hcertQA hnodeA)
  -- Level QAB: (((p, q), a), b)
  have hpQAB : ComputableInPolyTime encQAB enc (fun x ↦ x.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hcertQAB : ComputableInPolyTime encQAB (id : List Bool → List Bool) (fun x ↦ x.1.1.1.2) :=
    hpQAB.comp hcert
  have htrQAB : ComputableInPolyTime encQAB (id : List Bool → List Bool)
      (fun x ↦ encodeTrips x.1.1.1.1) := hpQAB.comp htrBits
  have hnQAB : ComputableInPolyTime encQAB unaryUnit (fun x ↦ x.1.1.1.1.numNodes) :=
    hpQAB.comp hn
  have hhalfRQAB : ComputableInPolyTime encQAB unaryUnit (fun x ↦ x.1.1.1.1.halfRange) :=
    hpQAB.comp hhalfR
  have hqQAB : ComputableInPolyTime encQAB unaryUnit (fun x ↦ x.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have haQAB : ComputableInPolyTime encQAB unaryUnit (fun x ↦ x.1.2) := pfst.comp psnd
  have hbQAB : ComputableInPolyTime encQAB unaryUnit (fun x ↦ x.2) := psnd
  have hlenQAB : ComputableInPolyTime encQAB unaryUnit
      (fun x ↦ nthUnaryToken (encodeTrips x.1.1.1.1) (x.1.1.2 * (x.1.1.1.1.numNodes + 1))) :=
    pfst.comp hlenQA
  have heffA : ComputableInPolyTime encQAB unaryUnit
      (fun x ↦ effStepIdx
        (nthUnaryToken (encodeTrips x.1.1.1.1) (x.1.1.2 * (x.1.1.1.1.numNodes + 1))) x.1.2) :=
    ((peq haQAB (pconst 0)).ite (pconst 0)
      ((ple haQAB hlenQAB).ite (psub haQAB (pconst 1)) (psub hlenQAB (pconst 1)))).of_eq
      fun x ↦ by
        simp only [effStepIdx]
        by_cases h0 : x.1.2 = 0 <;> simp [h0]
  have heffB : ComputableInPolyTime encQAB unaryUnit
      (fun x ↦ effStepIdx
        (nthUnaryToken (encodeTrips x.1.1.1.1) (x.1.1.2 * (x.1.1.1.1.numNodes + 1))) x.2) :=
    ((peq hbQAB (pconst 0)).ite (pconst 0)
      ((ple hbQAB hlenQAB).ite (psub hbQAB (pconst 1)) (psub hlenQAB (pconst 1)))).of_eq
      fun x ↦ by
        simp only [effStepIdx]
        by_cases h0 : x.2 = 0 <;> simp [h0]
  -- Level Step: ((((p, q), a), b), t)
  have hpStep : ComputableInPolyTime encStep enc (fun y ↦ y.1.1.1.1) := pfst.comp hpQAB
  have hwStep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun y ↦ encodeEdgeWeights y.1.1.1.1.1) := hpStep.comp hwBits
  have htrStep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun y ↦ encodeTrips y.1.1.1.1.1) := hpStep.comp htrBits
  have hnStep : ComputableInPolyTime encStep unaryUnit (fun y ↦ y.1.1.1.1.1.numNodes) :=
    hpStep.comp hn
  have hqStep : ComputableInPolyTime encStep unaryUnit (fun y ↦ y.1.1.1.2) := pfst.comp hqQAB
  have htStep : ComputableInPolyTime encStep unaryUnit (fun y ↦ y.2) := psnd
  have huStep := pnth htrStep
    (padd (pmul hqStep (padd hnStep (pconst 1))) (padd htStep (pconst 1)))
  have hvStep := pnth htrStep
    (padd (pmul hqStep (padd hnStep (pconst 1))) (padd htStep (pconst 2)))
  have hwAtStep : ComputableInPolyTime encStep unaryUnit
      (fun y ↦ nthUnaryToken (encodeEdgeWeights y.1.1.1.1.1)
        (nthUnaryToken (encodeTrips y.1.1.1.1.1)
          (y.1.1.1.2 * (y.1.1.1.1.1.numNodes + 1) + (y.2 + 1)) * y.1.1.1.1.1.numNodes +
         nthUnaryToken (encodeTrips y.1.1.1.1.1)
          (y.1.1.1.2 * (y.1.1.1.1.1.numNodes + 1) + (y.2 + 2)))) :=
    pnth hwStep (padd (pmul huStep hnStep) hvStep)
  have hposA := psum_lt heffA hwAtStep
  have hposB := psum_lt heffB hwAtStep
  have hthreshAB : ComputableInPolyTime encQAB unaryUnit
      (fun x ↦ if 0 < x.1.2 ∧ 0 < x.2 ∧
          x.2 ≤ nthUnaryToken (encodeTrips x.1.1.1.1) (x.1.1.2 * (x.1.1.1.1.numNodes + 1)) then
        2 * x.1.1.1.1.halfRange else x.1.1.1.1.halfRange) :=
    (((plt (pconst 0) haQAB).and ((plt (pconst 0) hbQAB).and (ple hbQAB hlenQAB))).ite
      (pmul (pconst 2) hhalfRQAB) hhalfRQAB).of_eq fun x ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hnodeB :=
    pnth htrQAB
      (padd (pmul hqQAB (padd hnQAB (pconst 1))) (padd (psub hbQAB (pconst 1)) (pconst 1)))
  have hextValB : ComputableInPolyTime encQAB encodeBool
      (fun x ↦ (decide (x.2 = 0) || decide (x.2 = nthUnaryToken (encodeTrips x.1.1.1.1)
        (x.1.1.2 * (x.1.1.1.1.numNodes + 1)) + 1)) ||
        x.1.1.1.2.getD (nthUnaryToken (encodeTrips x.1.1.1.1)
          (x.1.1.2 * (x.1.1.1.1.numNodes + 1) + ((x.2 - 1) + 1))) false) :=
    ((peq hbQAB (pconst 0)).or (peq hbQAB (padd hlenQAB (pconst 1)))).or (pgetD hcertQAB hnodeB)
  have hPairOk :=
    ((plt haQAB hbQAB).and (ple (psub hposB hposA) hthreshAB)).and hextValB
  have hNodeOk := hextValA.not.or ((padd hlenQA (pconst 2)).exists_lt hPairOk)
  have hTripOk := (padd hlenQ (pconst 1)).forall_lt hNodeOk
  have hAllTripsOk := hnumTrips.forall_lt hTripOk
  refine inNP_iff.mpr ⟨Polynomial.X, _, hBudgetOk.and hAllTripsOk, fun I ↦ ?_⟩
  rw [mem_cslpLanguage_iff_checkTripHalfRange]
  have hstepSum : ∀ (q : Fin I.trips.length) (x : ℕ) (hx : x < (I.trips[q.1]).nodes.length + 2),
      ((List.range (effStepIdx (I.trips[q.1]).nodes.length x)).map fun t ↦
        nthUnaryToken (encodeEdgeWeights I)
          (nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 1)) * I.numNodes +
           nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 2)))).sum =
        stepPos I.edgeWeight (I.trips[q.1]).nodes (effStepIdx (I.trips[q.1]).nodes.length x) := by
    intro q x hx
    let p := I.trips[q.1]
    have hlen_pos : 1 ≤ p.nodes.length := List.length_pos_iff.mpr p.nonempty
    have hlen_le : p.nodes.length ≤ I.numNodes := tripPath_length_le I.numNodes p
    have heff_lt : effStepIdx p.nodes.length x < p.nodes.length := by
      simp only [effStepIdx]
      split_ifs <;> omega
    rw [stepPos_eq_sum_range I.edgeWeight p.nodes _ heff_lt]
    congr 1
    refine List.map_congr_left fun t ht_mem ↦ ?_
    have ht_eff : t < effStepIdx p.nodes.length x := List.mem_range.mp ht_mem
    have ht1_len : t + 1 < p.nodes.length := by
      simp only [effStepIdx] at ht_eff
      split_ifs at ht_eff <;> omega
    have ht_len : t < p.nodes.length := by omega
    have ht_n : t < I.numNodes := by omega
    have ht1_n : t + 1 < I.numNodes := by omega
    have htok_t := nthUnaryToken_encodeTrips_node I q ht_n
    have htok_t1 := nthUnaryToken_encodeTrips_node I q ht1_n
    rw [show q.1 * (I.numNodes + 1) + (t + 2) = q.1 * (I.numNodes + 1) + ((t + 1) + 1) by omega,
        htok_t, htok_t1]
    simp only [p, List.getElem?_eq_getElem ht_len, List.getElem?_eq_getElem ht1_len,
      Option.map_some, Option.getD_some]
    exact nthUnaryToken_encodeEdgeWeights I _ _
  have htripEq : ∀ (cert : List Bool) (q : Fin I.trips.length),
      ((List.range (nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) + 1)).all fun a ↦
        !((decide (a = 0) ||
            decide (a = nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) + 1)) ||
          cert.getD (nthUnaryToken (encodeTrips I)
            (q.1 * (I.numNodes + 1) + ((a - 1) + 1))) false) ||
        (List.range (nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) + 2)).any fun b ↦
          (decide (a < b) &&
            decide (
              ((List.range (effStepIdx (nthUnaryToken (encodeTrips I)
                (q.1 * (I.numNodes + 1))) b)).map fun t ↦
                nthUnaryToken (encodeEdgeWeights I)
                  (nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 1)) * I.numNodes +
                   nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 2)))).sum -
              ((List.range (effStepIdx (nthUnaryToken (encodeTrips I)
                (q.1 * (I.numNodes + 1))) a)).map fun t ↦
                nthUnaryToken (encodeEdgeWeights I)
                  (nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 1)) * I.numNodes +
                   nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1) + (t + 2)))).sum ≤
              if 0 < a ∧ 0 < b ∧ b ≤ nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) then
                2 * I.halfRange else I.halfRange)) &&
          ((decide (b = 0) ||
              decide (b = nthUnaryToken (encodeTrips I) (q.1 * (I.numNodes + 1)) + 1)) ||
            cert.getD (nthUnaryToken (encodeTrips I)
              (q.1 * (I.numNodes + 1) + ((b - 1) + 1))) false)) =
      checkTripHalfRange I.edgeWeight I.halfRange I.trips[q.1]
        (fun v : Fin I.numNodes ↦ cert.getD v.1 false) := by
    intro cert q
    rw [nthUnaryToken_encodeTrips_len I q, checkTripHalfRange_eq_indexed]
    let p := I.trips[q.1]
    have hlen_le : p.nodes.length ≤ I.numNodes := tripPath_length_le I.numNodes p
    have hext_eq : ∀ (x : ℕ) (hx : x < p.nodes.length + 2),
        ((decide (x = 0) || decide (x = p.nodes.length + 1)) ||
          cert.getD (nthUnaryToken (encodeTrips I)
            (q.1 * (I.numNodes + 1) + ((x - 1) + 1))) false) =
        (if h : x = 0 ∨ x = p.nodes.length + 1 then true
         else cert.getD (p.nodes[x - 1]'(by omega)).1 false) := by
      intro x hx
      by_cases h01 : x = 0 ∨ x = p.nodes.length + 1
      · rcases h01 with rfl | rfl <;> simp
      · push Not at h01
        have hx1_len : x - 1 < p.nodes.length := by omega
        have hx1_n : x - 1 < I.numNodes := by omega
        rw [nthUnaryToken_encodeTrips_node I q hx1_n]
        simp [h01.1, h01.2, p, List.getElem?_eq_getElem hx1_len]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine forall_congr' fun a ↦ imp_congr_right fun ha ↦ ?_
    have ha2 : a < p.nodes.length + 2 := by dsimp only [p]; omega
    simp only [ha, ↓reduceDIte]
    rw [hext_eq a ha2, Bool.or_eq_true, Bool.or_eq_true]
    refine or_congr_right ?_
    simp only [List.any_eq_true, List.mem_range]
    refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
    simp only [hb, ↓reduceDIte]
    have hb2 : b < p.nodes.length + 2 := hb
    rw [hext_eq b hb2, hstepSum q b hb2, hstepSum q a ha2]
  simp only [Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  rw [exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ List.all_eq_true]
  constructor
  · rintro ⟨S, hchk, hle⟩
    let cert : List Bool := (List.finRange I.numNodes).map S
    have hlen : cert.length ≤ (encodeCSLP I).length := by
      have hsq : I.numNodes ≤ I.numNodes * I.numNodes := Nat.le_mul_self I.numNodes
      have hcs := length_encodeCSLP_ge_sq I
      simp only [cert, List.length_map, List.length_finRange]; omega
    have hS : (fun v : Fin I.numNodes ↦ cert.getD v.1 false) = S := by
      funext v; simp [cert, List.getD_eq_getElem?_getD, v.2]
    have hflt : (List.range I.numNodes).filter (fun u ↦ cert.getD u false) =
        (List.range I.numNodes).filter
          (fun u ↦ if h : u < I.numNodes then S ⟨u, h⟩ else false) :=
      List.filter_congr fun u hu ↦ by simp [cert, List.getD_eq_getElem?_getD, List.mem_range.mp hu]
    refine ⟨cert, hlen, ?_, fun q hq ↦ ?_⟩
    · rw [hflt, count_range_finset_filter, ← stationCount_def]; exact hle
    · have hq' : q < I.trips.length := List.mem_range.mp hq
      rw [htripEq cert ⟨q, hq'⟩, hS]; exact hchk ⟨q, hq'⟩
  · rintro ⟨cert, _, hbudget_ok, htrips_ok⟩
    refine ⟨fun v : Fin I.numNodes ↦ cert.getD v.1 false, fun q ↦ ?_, ?_⟩
    · rw [← htripEq cert q]; exact htrips_ok q.1 (List.mem_range.mpr q.2)
    · have hflt :
          (List.range I.numNodes).filter
            (fun u ↦ if h : u < I.numNodes then cert.getD (⟨u, h⟩ : Fin I.numNodes).1 false
              else false) =
          (List.range I.numNodes).filter (fun u ↦ cert.getD u false) :=
        List.filter_congr fun u hu ↦ by simp [List.mem_range.mp hu]
      rw [stationCount_def, ← count_range_finset_filter, hflt]
      exact hbudget_ok

/-! ### Section 4: Direct Unconditional Karp Reduction from Vertex Cover (`Theorem 1`) -/

private def hubTrip (n : ℕ) : TripPath (Fin (n + 2)) where
  nodes := [⟨n, by omega⟩, ⟨n + 1, by omega⟩]
  nonempty := by simp
  nodup := by simp [Fin.ext_iff]

private def edgeTrip (n : ℕ) {u v : ℕ} (hu : u < n) (hv : v < n) (huv : u < v) :
    TripPath (Fin (n + 2)) where
  nodes := [⟨u, by omega⟩, ⟨v, by omega⟩, ⟨n + 1, by omega⟩]
  nonempty := by simp
  nodup := by simp [Fin.ext_iff]; omega

private def vcGraph (G : SimpleGraph.FinGraph) : SimpleGraph (Fin (G.1 + 2)) where
  Adj x y := x ≠ y ∧
    ((∃ (hx : x.1 < G.1) (hy : y.1 < G.1), G.2.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (x.1 = G.1 + 1 ∧ y.1 ≤ G.1) ∨ (y.1 = G.1 + 1 ∧ x.1 ≤ G.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def vcWeight (n : ℕ) (x y : Fin (n + 2)) : ℕ :=
  if x = y then 0
  else if (x.1 = n ∧ y.1 = n + 1) ∨ (x.1 = n + 1 ∧ y.1 = n) then 2
  else 1

private lemma hubTrip_chain (G : SimpleGraph.FinGraph) :
    (hubTrip G.1).nodes.IsChain (vcGraph G).Adj := by
  dsimp only [hubTrip, vcGraph]
  exact List.isChain_cons_cons.mpr
    ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inr ⟨rfl, le_rfl⟩)⟩,
      List.IsChain.singleton _⟩

private lemma edgeTrip_chain (G : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < G.1) (hv : v < G.1)
    (huv : u < v) (hadj : G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    (edgeTrip G.1 hu hv huv).nodes.IsChain (vcGraph G).Adj := by
  dsimp only [edgeTrip, vcGraph]
  refine List.isChain_cons_cons.mpr
    ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inl ⟨hu, hv, hadj⟩⟩, ?_⟩
  exact List.isChain_cons_cons.mpr
    ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩)⟩,
      List.IsChain.singleton _⟩

private noncomputable def vcTripAt (G : SimpleGraph.FinGraph) (t : ℕ) :
    TripPath (Fin (G.1 + 2)) := by
  classical
  exact if h : ∃ (hu : t / G.1 < G.1) (hv : t % G.1 < G.1),
      t / G.1 < t % G.1 ∧ G.2.Adj ⟨t / G.1, hu⟩ ⟨t % G.1, hv⟩ then
    edgeTrip G.1 h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
  else hubTrip G.1

private lemma vcTripAt_chain (G : SimpleGraph.FinGraph) (t : ℕ) :
    (vcTripAt G t).nodes.IsChain (vcGraph G).Adj := by
  classical
  dsimp only [vcTripAt]
  split_ifs with h
  · exact edgeTrip_chain G h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
  · exact hubTrip_chain G

/-- Direct unconditional Karp reduction mapping a Vertex Cover instance `(⟨n, G⟩, C)` to a
Section 3 `CSLPDecisionInstance` on `n + 2` nodes (`Fin n` plus forced hubs `n, n + 1`) with
`halfRange = 1`, budget `C + 2`, and `1 + n * n` fixed-stride trips. -/
noncomputable def vertexCoverToCSLP (I : SimpleGraph.FinGraph × ℕ) : CSLPDecisionInstance where
  numNodes := I.1.1 + 2
  graph := vcGraph I.1
  edgeWeight := vcWeight I.1.1
  edgeWeight_symm x y := by dsimp only [vcWeight]; rw [eq_comm]; split_ifs <;> tauto
  halfRange := 1
  halfRange_pos := Nat.one_pos
  trips := hubTrip I.1.1 :: (List.range (I.1.1 * I.1.1)).map (vcTripAt I.1)
  trips_valid p hp := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hubTrip_chain I.1
    · rcases List.mem_map.mp hp' with ⟨t, _, rfl⟩
      exact vcTripAt_chain I.1 t
  budget := I.2 + 2

private lemma checkTripHalfRange_hubTrip (n : ℕ) (S : Fin (n + 2) → Bool) :
    checkTripHalfRange (vcWeight n) 1 (hubTrip n) S = true ↔
      S ⟨n, by omega⟩ = true ∧ S ⟨n + 1, by omega⟩ = true := by
  rw [checkTripHalfRange_eq_indexed]
  have hlen : (hubTrip n).nodes.length = 2 := rfl
  have hw01 : vcWeight n ⟨n, by omega⟩ ⟨n + 1, by omega⟩ = 2 := by
    simp [vcWeight, Fin.ext_iff]
  simp only [hlen, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < 2 + 1))] at h0
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at h0
    have ha0 : S ⟨n, by omega⟩ = true := by
      rcases h0 with hfalse | ⟨b, hb, hcond⟩
      · simp at hfalse
      · rw [dite_eq_left_of_eq_true (eq_true hb)] at hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨h0b, hdist⟩, hval⟩
        rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl
        · simpa [hubTrip] using hval
        · simp [effStepIdx, hubTrip, hw01] at hdist
        · simp [effStepIdx, hubTrip, hw01] at hdist
    have h1 := h 1 (by omega)
    rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < 2 + 1))] at h1
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at h1
    rcases h1 with hfalse | ⟨b, hb, hcond⟩
    · simp [hubTrip, ha0] at hfalse
    · rw [dite_eq_left_of_eq_true (eq_true hb)] at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨h1b, hdist⟩, hval⟩
      rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl
      · exact ⟨ha0, by simpa [hubTrip] using hval⟩
      · simp [effStepIdx, hubTrip, hw01] at hdist
  · rintro ⟨ha0, hb0⟩ a ha
    rw [dite_eq_left_of_eq_true (eq_true ha)]
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · right
      refine ⟨1, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < 2 + 2))]
      simp [effStepIdx, hubTrip, ha0]
    · right
      refine ⟨2, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 < 2 + 2))]
      simp [effStepIdx, hubTrip, hw01, hb0]
    · right
      refine ⟨3, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 3 < 2 + 2))]
      simp [effStepIdx, hubTrip, hw01]

private lemma checkTripHalfRange_edgeTrip (n : ℕ) {u v : ℕ} (hu : u < n) (hv : v < n)
    (huv : u < v) (S : Fin (n + 2) → Bool) (hb0 : S ⟨n + 1, by omega⟩ = true) :
    checkTripHalfRange (vcWeight n) 1 (edgeTrip n hu hv huv) S = true ↔
      S ⟨u, by omega⟩ = true ∨ S ⟨v, by omega⟩ = true := by
  rw [checkTripHalfRange_eq_indexed]
  have hlen : (edgeTrip n hu hv huv).nodes.length = 3 := rfl
  have hwuv : vcWeight n ⟨u, by omega⟩ ⟨v, by omega⟩ = 1 := by
    simp only [vcWeight, Fin.ext_iff]
    split_ifs <;> omega
  have hwvb : vcWeight n ⟨v, by omega⟩ ⟨n + 1, by omega⟩ = 1 := by
    simp only [vcWeight, Fin.ext_iff]
    split_ifs <;> omega
  simp only [hlen, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < 3 + 1))] at h0
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at h0
    rcases h0 with hfalse | ⟨b, hb, hcond⟩
    · simp at hfalse
    · rw [dite_eq_left_of_eq_true (eq_true hb)] at hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨h0b, hdist⟩, hval⟩
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
      · left; simpa [edgeTrip] using hval
      · right; simpa [edgeTrip] using hval
      · simp [effStepIdx, edgeTrip, hwuv, hwvb] at hdist
      · simp [effStepIdx, edgeTrip, hwuv, hwvb] at hdist
  · intro huv_sat a ha
    rw [dite_eq_left_of_eq_true (eq_true ha)]
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
    · right
      rcases huv_sat with hSu | hSv
      · refine ⟨1, by omega, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < 3 + 2))]
        simp [effStepIdx, edgeTrip, hSu]
      · refine ⟨2, by omega, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 < 3 + 2))]
        simp [effStepIdx, edgeTrip, hwuv, hSv]
    · right
      refine ⟨3, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 3 < 3 + 2))]
      simp [effStepIdx, edgeTrip, hwuv, hwvb, hb0]
    · right
      refine ⟨3, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 3 < 3 + 2))]
      simp [effStepIdx, edgeTrip, hwuv, hwvb, hb0]
    · right
      refine ⟨4, by omega, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 4 < 3 + 2))]
      simp [effStepIdx, edgeTrip, hwuv, hwvb]

private lemma stationCount_split_add_two (n : ℕ) (S : Fin (n + 2) → Bool) :
    stationCount S =
      (Finset.univ.filter fun u : Fin n ↦ S ⟨u.1, by omega⟩ = true).card +
        (if S ⟨n, by omega⟩ then 1 else 0) + (if S ⟨n + 1, by omega⟩ then 1 else 0) := by
  rw [stationCount_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [Finset.card_filter]
  rfl

private lemma vertexCoverToCSLP_mem_iff_aux (n C : ℕ) (G : SimpleGraph (Fin n)) :
    vertexCoverToCSLP (⟨n, G⟩, C) ∈ cslpLanguage ↔
      ∃ S : Fin (n + 2) → Bool,
        (∀ (q : ℕ) (hq : q < 1 + n * n),
          checkTripHalfRange (vcWeight n) 1
            ((hubTrip n :: (List.range (n * n)).map (vcTripAt ⟨n, G⟩))[q]'(by
              simp; omega))
            S = true) ∧
        stationCount S ≤ C + 2 := by
  rw [mem_cslpLanguage_iff_checkTripHalfRange]
  refine exists_congr fun S ↦ and_congr_left fun _ ↦ ?_
  have hlen : (vertexCoverToCSLP (⟨n, G⟩, C)).trips.length = 1 + n * n := by
    simp [vertexCoverToCSLP]; omega
  constructor
  · intro h q hq; exact h ⟨q, hlen.symm ▸ hq⟩
  · rintro h ⟨q, hq⟩; exact h q (hlen ▸ hq)

/-- Exact soundness and completeness of the direct Karp reduction `vertexCoverToCSLP`. -/
theorem vertexCoverToCSLP_mem_iff (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToCSLP I ∈ cslpLanguage ↔ I ∈ vertexCoverLanguage := by
  rcases I with ⟨⟨n, G⟩, C⟩
  rw [vertexCoverToCSLP_mem_iff_aux, mem_vertexCoverLanguage_iff]
  constructor
  · rintro ⟨S, hchk, hle⟩
    have hhub := hchk 0 (by omega)
    dsimp only [List.getElem_cons_zero] at hhub
    obtain ⟨ha0, hb0⟩ := (checkTripHalfRange_hubTrip n S).mp hhub
    let s : Finset (Fin n) := Finset.univ.filter fun u ↦ S ⟨u.1, by omega⟩ = true
    have hcnt := stationCount_split_add_two n S
    rw [ha0, hb0] at hcnt
    simp only [↓reduceIte] at hcnt
    have hle_s : s.card ≤ C := by dsimp only [s] at hcnt ⊢; omega
    refine ⟨s, ?_, hle_s⟩
    have hedge : ∀ x y : Fin n, x.1 < y.1 → G.Adj x y → x ∈ s ∨ y ∈ s := by
      intro x y hxy hadj
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
      let t := x.1 * n + y.1
      have ht_lt : t < n * n := by dsimp only [t]; nlinarith [x.2, y.2]
      have hdiv : t / n = x.1 := by
        dsimp only [t]
        rw [Nat.mul_comm x.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt y.2, Nat.add_zero]
      have hmod : t % n = y.1 := by
        dsimp only [t]
        rw [Nat.mul_comm x.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]
      have htrip := hchk (t + 1) (by omega)
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range] at htrip
      have hcond : ∃ (hu : t / n < n) (hv : t % n < n),
          t / n < t % n ∧ G.Adj ⟨t / n, hu⟩ ⟨t % n, hv⟩ := by
        refine ⟨by omega, by omega, by omega, ?_⟩
        convert hadj using 1 <;> exact Fin.ext (by simp [hdiv, hmod])
      have hvc_eq : vcTripAt ⟨n, G⟩ t = edgeTrip n hcond.choose hcond.choose_spec.choose
          hcond.choose_spec.choose_spec.1 := by
        classical
        dsimp only [vcTripAt]
        exact dite_eq_left_of_eq_true (eq_true hcond)
      rw [hvc_eq, checkTripHalfRange_edgeTrip n hcond.choose hcond.choose_spec.choose
        hcond.choose_spec.choose_spec.1 S hb0] at htrip
      rcases htrip with hSx | hSy
      · left; simpa [s, hdiv] using hSx
      · right; simpa [s, hmod] using hSy
    intro u v hadj
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact hedge u v hlt hadj
    · exact (G.ne_of_adj hadj (Fin.ext heq)).elim
    · exact (hedge v u hgt hadj.symm).symm
  · rintro ⟨s, hs_cov, hs_card⟩
    let S : Fin (n + 2) → Bool := fun x ↦ if h : x.1 < n then decide (⟨x.1, h⟩ ∈ s) else true
    have ha0 : S ⟨n, by omega⟩ = true := by simp [S]
    have hb0 : S ⟨n + 1, by omega⟩ = true := by simp [S]
    have hcnt := stationCount_split_add_two n S
    rw [ha0, hb0] at hcnt
    have hs_eq : (Finset.univ.filter fun u : Fin n ↦ S ⟨u.1, by omega⟩ = true) = s := by
      ext u; simp [S]
    rw [hs_eq] at hcnt
    refine ⟨S, fun q hq ↦ ?_, by simp only [↓reduceIte] at hcnt; omega⟩
    cases q with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      exact (checkTripHalfRange_hubTrip n S).mpr ⟨ha0, hb0⟩
    | succ t =>
      have ht : t < n * n := by omega
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      classical
      dsimp only [vcTripAt]
      split_ifs with hcond
      · rw [checkTripHalfRange_edgeTrip n hcond.choose hcond.choose_spec.choose
          hcond.choose_spec.choose_spec.1 S hb0]
        rcases hs_cov hcond.choose_spec.choose_spec.2 with hu | hv
        · left; simpa [S, hcond.choose] using Finset.mem_coe.mp hu
        · right; simpa [S, hcond.choose_spec.choose] using Finset.mem_coe.mp hv
      · exact (checkTripHalfRange_hubTrip n S).mpr ⟨ha0, hb0⟩

private lemma encodeTripTokens_hubTrip_flatMap (n : ℕ) :
    (encodeTripTokens (n + 2) (hubTrip n)).flatMap encodeUnaryNat =
      encodeUnaryNat 2 ++
        (List.range (n + 2)).flatMap fun k ↦
          encodeUnaryNat (if k = 0 then n else if k = 1 then n + 1 else 0) := by
  simp only [encodeTripTokens, List.flatMap_cons, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun k _ ↦ ?_
  rcases k with _ | _ | k <;> simp [hubTrip]

private lemma encodeTripTokens_edgeTrip_flatMap (n : ℕ) {u v : ℕ} (hu : u < n) (hv : v < n)
    (huv : u < v) :
    (encodeTripTokens (n + 2) (edgeTrip n hu hv huv)).flatMap encodeUnaryNat =
      encodeUnaryNat 3 ++
        (List.range (n + 2)).flatMap fun k ↦
          encodeUnaryNat
            (if k = 0 then u else if k = 1 then v else if k = 2 then n + 1 else 0) := by
  simp only [encodeTripTokens, List.flatMap_cons, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun k _ ↦ ?_
  rcases k with _ | _ | _ | k <;> simp [edgeTrip]

/-- The direct reduction `vertexCoverToCSLP` is computable in polynomial time from
`encodeIndependentSet` to `encodeCSLP`. -/
theorem computableInPolyTime_vertexCoverToCSLP :
    ComputableInPolyTime encodeIndependentSet encodeCSLP vertexCoverToCSLP := by
  let enc0 := encodeIndependentSet
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hG0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun I : SimpleGraph.FinGraph × ℕ ↦ I.1) := computableInPolyTime_graph_independentSet
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun I : SimpleGraph.FinGraph × ℕ ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hC0 : ComputableInPolyTime enc0 unaryUnit (fun I : SimpleGraph.FinGraph × ℕ ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hn0_2 : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1.1 + 2) :=
    padd hn0 (pconst 2)
  have hGBits0 : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    hG0.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  -- Level 1: (I, x)
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.1) := pfst.comp hn0
  have hn1_2 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.1 + 2) := padd hn1 (pconst 2)
  have hx1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.2) := psnd
  have hGBits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) := pfst.comp hGBits0
  -- Level 2: ((I, x), y)
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hn1
  have hn2_1 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1 + 1) := padd hn2 (pconst 1)
  have hx2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hy2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hGBits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := pfst.comp hGBits1
  -- 1. Graph component
  have hadjG2 := pgetD hGBits2 (padd (pmul hx2 hn2) hy2)
  have hvcAdj :=
    (peq hx2 hy2).not.and
      ((((plt hx2 hn2).and (plt hy2 hn2)).and hadjG2).or
        (((peq hx2 hn2_1).and (ple hy2 hn2)).or ((peq hy2 hn2_1).and (ple hx2 hn2))))
  have hGraphBits := hn0_2.build_flatMap_bool (hn1_2.build_bool_list hvcAdj)
  have hGraph : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun I ↦ ⟨(vertexCoverToCSLP I).numNodes, (vertexCoverToCSLP I).graph⟩) := by
    refine hGraphBits.of_encode_eq fun ⟨⟨n, G⟩, C⟩ ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    dsimp only [vertexCoverToCSLP]
    refine flatMap_finRange_eq_range (n + 2) _ _ fun x ↦ ?_
    refine map_finRange_eq_range (n + 2) _ _ fun y ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr
    simp only [vcGraph, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, (⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩)⟩
      · refine ⟨hne, Or.inl ⟨⟨hx, hy⟩, ?_⟩⟩
        have hbit := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨x.1, hx⟩ ⟨y.1, hy⟩
        change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (x.1 * n + y.1) false = _ at hbit
        rw [hbit]; exact decide_eq_true hadj
      · exact ⟨hne, Or.inr (Or.inl ⟨hx, hy⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨hy, hx⟩)⟩
    · rintro ⟨hne, (⟨⟨hx, hy⟩, hbit⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩)⟩
      · have hget := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨x.1, hx⟩ ⟨y.1, hy⟩
        change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (x.1 * n + y.1) false = _ at hget
        rw [hget] at hbit
        exact ⟨hne, Or.inl ⟨hx, hy, of_decide_eq_true hbit⟩⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨hx, hy⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨hy, hx⟩)⟩
  -- 2. Edge weights component
  have hwVal2 : ComputableInPolyTime enc2 unaryUnit
      (fun q ↦ if q.1.2 = q.2 then 0
        else if (q.1.2 = q.1.1.1.1 ∧ q.2 = q.1.1.1.1 + 1) ∨
          (q.1.2 = q.1.1.1.1 + 1 ∧ q.2 = q.1.1.1.1) then 2 else 1) :=
    ((peq hx2 hy2).ite (pconst 0)
      ((((peq hx2 hn2).and (peq hy2 hn2_1)).or
        ((peq hx2 hn2_1).and (peq hy2 hn2))).ite (pconst 2) (pconst 1))).of_eq fun q ↦ by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hWeightsBits := hn0_2.build_flatMap_bool (hn1_2.build_flatMap_bool (punary hwVal2))
  have hWeights : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun I ↦ encodeEdgeWeights (vertexCoverToCSLP I)) := by
    refine hWeightsBits.of_eq fun ⟨⟨n, G⟩, C⟩ ↦ ?_
    simp only [encodeEdgeWeights, vertexCoverToCSLP, List.flatMap_assoc, List.flatMap_map]
    refine (flatMap_finRange_eq_range (n + 2) _ _ fun x ↦ ?_).symm
    refine flatMap_finRange_eq_range (n + 2) _ _ fun y ↦ ?_
    simp only [vcWeight, Fin.ext_iff]
  -- 3. Trips component
  have hHubTok1 : ComputableInPolyTime enc1 unaryUnit
      (fun p ↦ if p.2 = 0 then p.1.1.1 else if p.2 = 1 then p.1.1.1 + 1 else 0) :=
    ((peq hx1 (pconst 0)).ite hn1
      ((peq hx1 (pconst 1)).ite (padd hn1 (pconst 1)) (pconst 0))).of_eq fun p ↦ by
        simp only [decide_eq_true_eq]
  have hHubBits : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun I ↦ encodeUnaryNat 2 ++
        (List.range (I.1.1 + 2)).flatMap fun k ↦
          encodeUnaryNat (if k = 0 then I.1.1 else if k = 1 then I.1.1 + 1 else 0)) :=
    pappend (pconst (encodeUnaryNat 2)) (hn0_2.build_flatMap_bool (punary hHubTok1))
  have hu1 := pdiv hx1 hn1
  have hv1 := pmod hx1 hn1
  have hIsEdge1 : ComputableInPolyTime enc1 encodeBool
      (fun p ↦ ((decide (p.2 / p.1.1.1 < p.1.1.1) && decide (p.2 % p.1.1.1 < p.1.1.1)) &&
        decide (p.2 / p.1.1.1 < p.2 % p.1.1.1)) &&
        (SimpleGraph.encodeFinGraph p.1.1).getD
          ((p.2 / p.1.1.1) * p.1.1.1 + p.2 % p.1.1.1) false) :=
    (((plt hu1 hn1).and (plt hv1 hn1)).and (plt hu1 hv1)).and
      (pgetD hGBits1 (padd (pmul hu1 hn1) hv1))
  have hIsEdge2 := (pfst (eb := unaryUnit)).comp hIsEdge1
  have hu2 := pdiv hx2 hn2
  have hv2 := pmod hx2 hn2
  have hEdgeTok2 : ComputableInPolyTime enc2 unaryUnit
      (fun q ↦ if q.2 = 0 then q.1.2 / q.1.1.1.1
        else if q.2 = 1 then q.1.2 % q.1.1.1.1
        else if q.2 = 2 then q.1.1.1.1 + 1 else 0) :=
    ((peq hy2 (pconst 0)).ite hu2
      ((peq hy2 (pconst 1)).ite hv2
        ((peq hy2 (pconst 2)).ite hn2_1 (pconst 0)))).of_eq fun q ↦ by
      simp only [decide_eq_true_eq]
  have hHubTok2 : ComputableInPolyTime enc2 unaryUnit
      (fun q ↦ if q.2 = 0 then q.1.1.1.1 else if q.2 = 1 then q.1.1.1.1 + 1 else 0) :=
    ((peq hy2 (pconst 0)).ite hn2
      ((peq hy2 (pconst 1)).ite hn2_1 (pconst 0))).of_eq fun q ↦ by
      simp only [decide_eq_true_eq]
  have hTripTok2 := hIsEdge2.ite hEdgeTok2 hHubTok2
  have hTripBody1 := hn1_2.build_flatMap_bool (punary hTripTok2)
  have hTripBits1 := pappend (punary (hIsEdge1.ite (pconst 3) (pconst 2))) hTripBody1
  have hAllTrips := pappend hHubBits ((pmul hn0 hn0).build_flatMap_bool hTripBits1)
  have hTrips : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun I ↦ encodeTrips (vertexCoverToCSLP I)) := by
    refine hAllTrips.of_eq fun ⟨⟨n, G⟩, C⟩ ↦ ?_
    simp only [encodeTrips, vertexCoverToCSLP, List.flatMap_cons, List.flatMap_append,
      List.flatMap_assoc, List.flatMap_map, encodeTripTokens_hubTrip_flatMap]
    congr 1
    refine List.flatMap_congr fun t _ ↦ ?_
    classical
    have hcond_iff :
        (((decide (t / n < n) && decide (t % n < n)) && decide (t / n < t % n)) &&
          (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((t / n) * n + t % n) false = true) ↔
        (∃ (hu : t / n < n) (hv : t % n < n),
          t / n < t % n ∧ G.Adj ⟨t / n, hu⟩ ⟨t % n, hv⟩) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hu, hv⟩, huv⟩, hbit⟩
        have hget := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨t / n, hu⟩ ⟨t % n, hv⟩
        change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((t / n) * n + t % n) false = _ at hget
        rw [hget] at hbit
        exact ⟨hu, hv, huv, of_decide_eq_true hbit⟩
      · rintro ⟨hu, hv, huv, hadj⟩
        have hget := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨t / n, hu⟩ ⟨t % n, hv⟩
        change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((t / n) * n + t % n) false = _ at hget
        refine ⟨⟨⟨hu, hv⟩, huv⟩, ?_⟩
        rw [hget]; exact decide_eq_true hadj
    dsimp only [vcTripAt]
    by_cases hcond :
        ∃ (hu : t / n < n) (hv : t % n < n), t / n < t % n ∧ G.Adj ⟨t / n, hu⟩ ⟨t % n, hv⟩
    · have hflag :
          (((decide (t / n < n) && decide (t % n < n)) && decide (t / n < t % n)) &&
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((t / n) * n + t % n) false) = true :=
        hcond_iff.mpr hcond
      rw [dite_eq_left_of_eq_true (eq_true hcond),
        encodeTripTokens_edgeTrip_flatMap n hcond.choose hcond.choose_spec.choose
          hcond.choose_spec.choose_spec.1]
      dsimp only [Function.comp_apply]; simp only [hflag]; simp
    · have hflag :
          (((decide (t / n < n) && decide (t % n < n)) && decide (t / n < t % n)) &&
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((t / n) * n + t % n) false) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hcond (hcond_iff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false hcond), encodeTripTokens_hubTrip_flatMap n]
      dsimp only [Function.comp_apply]; simp only [hflag]; simp
  -- 4. Combine all 6 components into encodeCSLP
  have hHalfR : ComputableInPolyTime enc0 unaryUnit
      (fun I ↦ (vertexCoverToCSLP I).halfRange) := pconst 1
  have hTripsLen : ComputableInPolyTime enc0 unaryUnit
      (fun I ↦ (vertexCoverToCSLP I).trips.length) :=
    (padd (pconst 1) (pmul hn0 hn0)).of_eq fun I ↦ by simp [vertexCoverToCSLP]; omega
  have hBudget : ComputableInPolyTime enc0 unaryUnit
      (fun I ↦ (vertexCoverToCSLP I).budget) := padd hC0 (pconst 2)
  have hTuple := ((((hGraph.prodMk hWeights).prodMk hHalfR).prodMk hTripsLen).prodMk hTrips).prodMk
    hBudget
  have hId := hTuple.comp
    ((computableInPolyTime_id
      (id : List (((((Bool ⊕ Bool) ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) →
        List (((((Bool ⊕ Bool) ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit))).reencode fun _ ↦ rfl)
  exact hId.of_encode_eq fun I ↦ rfl

/-- Polynomial-time many-one (Karp) reduction from canonical `vertexCoverLanguage` to
`cslpLanguage`. -/
theorem polyTimeManyOneReducible_vertexCover_cslp :
    PolyTimeManyOneReducible encodeIndependentSet encodeCSLP vertexCoverLanguage cslpLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨vertexCoverToCSLP, computableInPolyTime_vertexCoverToCSLP,
      fun I ↦ (vertexCoverToCSLP_mem_iff I).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to `cslpLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_cslp :
    PolyTimeManyOneReducible encodeThreeSAT encodeCSLP threeSATLanguage cslpLanguage :=
  polyTimeManyOneReducible_threeSAT_vertexCover.trans polyTimeManyOneReducible_vertexCover_cslp

/-- **Section 6 Theorem 1 (`\label{theorem1}`)**: `cslpLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeCSLP`. -/
theorem cslpLanguage_isNPHard : IsNPHard encodeCSLP cslpLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_cslp

/-- **Section 6 Theorem 1 (`\label{theorem1}`)**: `cslpLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeCSLP`. -/
theorem cslpLanguage_isNPComplete : IsNPComplete encodeCSLP cslpLanguage :=
  IsNPComplete.of_threeSAT_reducible cslpLanguage_inNP polyTimeManyOneReducible_threeSAT_cslp

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for CSLP**: `cslpLanguage` belongs to
`InP encodeCSLP` if and only if `InP encodeCSLP` and `InNP encodeCSLP` coincide on all decision
languages over `CSLPDecisionInstance`. -/
theorem inP_cslpLanguage_iff_eq :
    InP encodeCSLP cslpLanguage ↔
      {S : Set CSLPDecisionInstance | InP encodeCSLP S} =
        {S : Set CSLPDecisionInstance | InNP encodeCSLP S} :=
  cslpLanguage_isNPComplete.inP_iff_eq

/-- Non-vacuity: `cslpLanguage` contains concrete yes- and no-instances. -/
theorem exists_mem_and_not_mem_cslpLanguage :
    ∃ I₁ I₂ : CSLPDecisionInstance, I₁ ∈ cslpLanguage ∧ I₂ ∉ cslpLanguage := by
  have hyes : yesWitnessVertexCover ∈ vertexCoverLanguage := by
    rw [yesWitnessVertexCover_def]; exact yesWitnessVertexCover_mem
  have hno : noWitnessVertexCover ∉ vertexCoverLanguage := by
    rw [noWitnessVertexCover_def]; exact noWitnessVertexCover_not_mem
  exact ⟨vertexCoverToCSLP yesWitnessVertexCover, vertexCoverToCSLP noWitnessVertexCover,
    (vertexCoverToCSLP_mem_iff yesWitnessVertexCover).mpr hyes,
    fun h ↦ hno ((vertexCoverToCSLP_mem_iff noWitnessVertexCover).mp h)⟩

end Papers.arxiv_2410_16231

