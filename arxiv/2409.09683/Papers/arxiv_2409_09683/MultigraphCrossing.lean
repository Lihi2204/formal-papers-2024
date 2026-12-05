module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

/-!
# Multigraph Crossing Numbers and Székely's Crossing Lemma

Models finite loopless multigraphs on vertex type `V` and edge type `E` via their endpoint map
`ends : E → Sym2 V`, defines edge multiplicity, maximum edge multiplicity, good topological
multigraph drawings in `ℂ`, edge-pair crossings, and the multigraph crossing number; constructs
good topological drawings for every finite loopless multigraph using parabola vertex placements and
quadratic lens arcs; establishes the planar multi-edge and $K_5$ benchmarks together with the
bridge to `SimpleGraph.pairCrossingNumber`; and proves Székely's multigraph crossing number lemma.

## Main declarations

- Edge multiplicity and topological multigraph crossings:
  `SimpleGraph.edgeMultiplicity`, `SimpleGraph.edgeMultiplicity_def`,
  `SimpleGraph.edgeMultiplicity_eq_zero_of_notMem_range`,
  `SimpleGraph.sum_edgeMultiplicity_eq_card`,
  `SimpleGraph.maxEdgeMultiplicity`, `SimpleGraph.maxEdgeMultiplicity_def`,
  `SimpleGraph.edgeMultiplicity_le_maxEdgeMultiplicity`, `SimpleGraph.maxEdgeMultiplicity_le_iff`,
  `SimpleGraph.maxEdgeMultiplicity_pos_of_nonempty`, `SimpleGraph.IsGoodMultigraphDrawing`,
  `SimpleGraph.isGoodMultigraphDrawing_def`, `SimpleGraph.isGoodMultigraphDrawing_iff`,
  `SimpleGraph.MultigraphEdgePairCrosses`, `SimpleGraph.multigraphEdgePairCrosses_def`,
  `SimpleGraph.multigraphEdgePairCrosses_iff`, `SimpleGraph.multigraphCrossingCount`,
  `SimpleGraph.multigraphCrossingNumber`,
  `SimpleGraph.IsGoodMultigraphDrawing.multigraphCrossingNumber_le`,
  `SimpleGraph.IsGoodMultigraphDrawing.disjoint_of_multigraphEdgePairCrosses`,
  `SimpleGraph.IsGoodMultigraphDrawing.ncard_endpoints_of_multigraphEdgePairCrosses`.
- Existence and benchmarks:
  `SimpleGraph.lensArc`, `SimpleGraph.exists_isGoodMultigraphDrawing`,
  `SimpleGraph.exists_isGoodMultigraphDrawing_crossingCount_eq`,
  `SimpleGraph.multigraphCrossingNumber_const_fin2_eq_zero`,
  `SimpleGraph.multigraphCrossingNumber_edgeSet_eq_pairCrossingNumber`,
  `SimpleGraph.multigraphCrossingNumber_completeGraph_fin5`.
- Székely's multigraph crossing lemma:
  `SimpleGraph.bernoulli_multigraphCrossingNumber_ineq`,
  `SimpleGraph.ncard_pow_three_le_multigraphCrossingNumber`,
  `SimpleGraph.ncard_pow_three_le_multigraphCrossingNumber_maxEdgeMultiplicity`,
  `SimpleGraph.div_le_multigraphCrossingNumber`,
  `SimpleGraph.div_le_multigraphCrossingNumber_of_gt_five_mul`,
  `SimpleGraph.div_le_multigraphCrossingNumber_maxEdgeMultiplicity`.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Multigraph edge multiplicity and crossing number (lines 141–145):
  `SimpleGraph.edgeMultiplicity`, `SimpleGraph.maxEdgeMultiplicity`,
  `SimpleGraph.IsGoodMultigraphDrawing`, `SimpleGraph.MultigraphEdgePairCrosses`,
  `SimpleGraph.multigraphCrossingCount`, `SimpleGraph.multigraphCrossingNumber`,
  `SimpleGraph.exists_isGoodMultigraphDrawing`,
  `SimpleGraph.exists_isGoodMultigraphDrawing_crossingCount_eq`.
- `\label{CNL}` (lines 142–145):
  `SimpleGraph.bernoulli_multigraphCrossingNumber_ineq`,
  `SimpleGraph.ncard_pow_three_le_multigraphCrossingNumber`,
  `SimpleGraph.ncard_pow_three_le_multigraphCrossingNumber_maxEdgeMultiplicity`,
  `SimpleGraph.div_le_multigraphCrossingNumber`,
  `SimpleGraph.div_le_multigraphCrossingNumber_of_gt_five_mul`,
  `SimpleGraph.div_le_multigraphCrossingNumber_maxEdgeMultiplicity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open Complex Function Set SimpleGraph
open scoped unitInterval

/-! ### 1. Multigraph Edge Multiplicity, Good Drawings, and Crossing Number -/

section MultigraphDefinitions

variable {V E : Type*}

/-- Edge multiplicity of an unordered vertex pair `p : Sym2 V` in a multigraph with endpoint map
`ends : E → Sym2 V`. -/
noncomputable def edgeMultiplicity (ends : E → Sym2 V) (p : Sym2 V) : ℕ :=
  {e : E | ends e = p}.ncard

/-- Definitional expansion of `SimpleGraph.edgeMultiplicity`. -/
theorem edgeMultiplicity_def (ends : E → Sym2 V) (p : Sym2 V) :
    edgeMultiplicity ends p = {e : E | ends e = p}.ncard := rfl

/-- An unordered vertex pair outside `Set.range ends` has edge multiplicity `0`. -/
theorem edgeMultiplicity_eq_zero_of_notMem_range {ends : E → Sym2 V} {p : Sym2 V}
    (hp : p ∉ Set.range ends) : edgeMultiplicity ends p = 0 := by
  have hempty : {e : E | ends e = p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ hp ⟨e, he⟩
  rw [edgeMultiplicity, hempty, Set.ncard_empty]

/-- In a finite-edge multigraph, every edge multiplicity is at most `Nat.card E`. -/
theorem edgeMultiplicity_le_card [Finite E] (ends : E → Sym2 V) (p : Sym2 V) :
    edgeMultiplicity ends p ≤ Nat.card E := by
  rw [edgeMultiplicity, ← Set.ncard_univ E]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- On a finite-edge multigraph, `edgeMultiplicity ends p` is positive iff `p ∈ Set.range ends`. -/
theorem edgeMultiplicity_pos_iff [Finite E] {ends : E → Sym2 V} {p : Sym2 V} :
    0 < edgeMultiplicity ends p ↔ p ∈ Set.range ends := by
  rw [edgeMultiplicity, Set.ncard_pos (Set.toFinite _)]
  exact Iff.rfl

/-- On a finite multigraph, summing `edgeMultiplicity ends p` over all pairs `p : Sym2 V` equals
`Nat.card E`. -/
theorem sum_edgeMultiplicity_eq_card [Fintype (Sym2 V)] [Finite E] (ends : E → Sym2 V) :
    ∑ p : Sym2 V, edgeMultiplicity ends p = Nat.card E := by
  cases nonempty_fintype E; classical
  have hcard : ∀ p : Sym2 V, edgeMultiplicity ends p =
      (Finset.univ.filter fun e : E ↦ ends e = p).card := by
    intro p
    rw [edgeMultiplicity, ← Set.ncard_coe_finset]
    congr 1; ext e; simp
  simp_rw [hcard]
  rw [← Finset.card_eq_sum_card_fiberwise (f := ends)
    (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]

/-- Maximum edge multiplicity of a multigraph with endpoint map `ends : E → Sym2 V`. -/
noncomputable def maxEdgeMultiplicity (ends : E → Sym2 V) : ℕ :=
  sSup (insert 0 (Set.range (edgeMultiplicity ends)))

/-- Definitional expansion of `SimpleGraph.maxEdgeMultiplicity`. -/
theorem maxEdgeMultiplicity_def (ends : E → Sym2 V) :
    maxEdgeMultiplicity ends = sSup (insert 0 (Set.range (edgeMultiplicity ends))) := rfl

private lemma bddAbove_insert_zero_range_edgeMultiplicity [Finite E] (ends : E → Sym2 V) :
    BddAbove (insert 0 (Set.range (edgeMultiplicity ends))) := by
  refine ⟨Nat.card E, ?_⟩
  rintro k (rfl | ⟨p, rfl⟩)
  · exact Nat.zero_le _
  · exact edgeMultiplicity_le_card ends p

/-- Every pair's edge multiplicity is at most `maxEdgeMultiplicity ends`. -/
theorem edgeMultiplicity_le_maxEdgeMultiplicity [Finite E] (ends : E → Sym2 V) (p : Sym2 V) :
    edgeMultiplicity ends p ≤ maxEdgeMultiplicity ends :=
  le_csSup (bddAbove_insert_zero_range_edgeMultiplicity ends)
    (Set.mem_insert_of_mem 0 ⟨p, rfl⟩)

@[simp, grind =]
theorem maxEdgeMultiplicity_le_iff [Finite E] {ends : E → Sym2 V} {m : ℕ} :
    maxEdgeMultiplicity ends ≤ m ↔ ∀ p : Sym2 V, edgeMultiplicity ends p ≤ m := by
  refine ⟨fun hm p ↦ (edgeMultiplicity_le_maxEdgeMultiplicity ends p).trans hm, fun h ↦ ?_⟩
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro k (rfl | ⟨p, rfl⟩)
  · exact Nat.zero_le _
  · exact h p

/-- Any finite nonempty multigraph has strictly positive maximum edge multiplicity. -/
theorem maxEdgeMultiplicity_pos_of_nonempty [Finite E] [Nonempty E] (ends : E → Sym2 V) :
    0 < maxEdgeMultiplicity ends := by
  let e : E := Classical.arbitrary E
  exact lt_of_lt_of_le (edgeMultiplicity_pos_iff.mpr ⟨e, rfl⟩)
    (edgeMultiplicity_le_maxEdgeMultiplicity ends (ends e))

/-- An empty edge set has maximum edge multiplicity `0`. -/
@[simp]
theorem maxEdgeMultiplicity_eq_zero_of_isEmpty [IsEmpty E] (ends : E → Sym2 V) :
    maxEdgeMultiplicity ends = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxEdgeMultiplicity_le_iff]
  intro p
  rw [edgeMultiplicity_eq_zero_of_notMem_range]
  rintro ⟨e, _⟩
  exact isEmptyElim e

/-- If a finite-edge multigraph has `maxEdgeMultiplicity ends = 0`, its edge type is empty. -/
theorem isEmpty_of_maxEdgeMultiplicity_eq_zero [Finite E] {ends : E → Sym2 V}
    (h : maxEdgeMultiplicity ends = 0) : IsEmpty E := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : edgeMultiplicity ends (ends e) = 0 :=
    Nat.eq_zero_of_le_zero (h ▸ edgeMultiplicity_le_maxEdgeMultiplicity ends (ends e))
  have hpos : 0 < edgeMultiplicity ends (ends e) := edgeMultiplicity_pos_iff.mpr ⟨e, rfl⟩
  omega

/-- A **good topological drawing** of a multigraph `(ends : E → Sym2 V)` in `ℂ` consists of an
injective vertex placement `ν : V → ℂ` and injective continuous edge arcs
`γ : E → C(unitInterval, ℂ)` matching `ends` at `{0, 1}` whose open interiors avoid all placed
vertices and are pairwise disjoint across distinct edges sharing at least one endpoint (including
parallel edges). -/
def IsGoodMultigraphDrawing (ends : E → Sym2 V) (ν : V → ℂ)
    (γ : E → C(unitInterval, ℂ)) : Prop :=
  Injective ν ∧
    (∀ e : E, s(γ e 0, γ e 1) = Sym2.map ν (ends e)) ∧
    (∀ e : E, Injective (γ e)) ∧
    (∀ (e : E) (w : V), ν w ∉ γ e '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → (∃ w : V, w ∈ ends e₁ ∧ w ∈ ends e₂) →
      Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1)

/-- Definitional expansion of `SimpleGraph.IsGoodMultigraphDrawing`. -/
theorem isGoodMultigraphDrawing_def (ends : E → Sym2 V) (ν : V → ℂ)
    (γ : E → C(unitInterval, ℂ)) :
    IsGoodMultigraphDrawing ends ν γ = (Injective ν ∧
      (∀ e : E, s(γ e 0, γ e 1) = Sym2.map ν (ends e)) ∧
      (∀ e : E, Injective (γ e)) ∧
      (∀ (e : E) (w : V), ν w ∉ γ e '' Ioo (0 : unitInterval) 1) ∧
      ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → (∃ w : V, w ∈ ends e₁ ∧ w ∈ ends e₂) →
        Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1)) := rfl

@[simp, grind =]
theorem isGoodMultigraphDrawing_iff {ends : E → Sym2 V} {ν : V → ℂ}
    {γ : E → C(unitInterval, ℂ)} :
    IsGoodMultigraphDrawing ends ν γ ↔ Injective ν ∧
      (∀ e : E, s(γ e 0, γ e 1) = Sym2.map ν (ends e)) ∧
      (∀ e : E, Injective (γ e)) ∧
      (∀ (e : E) (w : V), ν w ∉ γ e '' Ioo (0 : unitInterval) 1) ∧
      ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → (∃ w : V, w ∈ ends e₁ ∧ w ∈ ends e₂) →
        Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1) :=
  Iff.rfl

section GoodMultigraphDrawingAccessors

variable {ends : E → Sym2 V} {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)}

/-- Vertex placement injectivity in a good multigraph drawing. -/
theorem IsGoodMultigraphDrawing.injective_vertex (hD : IsGoodMultigraphDrawing ends ν γ) :
    Injective ν := hD.1

/-- Endpoint matching in a good multigraph drawing. -/
theorem IsGoodMultigraphDrawing.endpoints_eq (hD : IsGoodMultigraphDrawing ends ν γ) (e : E) :
    s(γ e 0, γ e 1) = Sym2.map ν (ends e) := hD.2.1 e

/-- Edge-arc injectivity in a good multigraph drawing. -/
theorem IsGoodMultigraphDrawing.injective_arc (hD : IsGoodMultigraphDrawing ends ν γ) (e : E) :
    Injective (γ e) := hD.2.2.1 e

/-- No placed vertex lies in any open edge interior of a good multigraph drawing. -/
theorem IsGoodMultigraphDrawing.vertex_notMem_image_Ioo (hD : IsGoodMultigraphDrawing ends ν γ)
    (e : E) (w : V) : ν w ∉ γ e '' Ioo (0 : unitInterval) 1 := hD.2.2.2.1 e w

/-- Distinct incident edges (including parallel edges) have disjoint open interiors in a good
multigraph drawing. -/
theorem IsGoodMultigraphDrawing.disjoint_image_Ioo_of_incident
    (hD : IsGoodMultigraphDrawing ends ν γ) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hinc : ∃ w : V, w ∈ ends e₁ ∧ w ∈ ends e₂) :
    Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1) :=
  hD.2.2.2.2 hne hinc

/-- Every multigraph admitting a good topological drawing is loopless. -/
theorem IsGoodMultigraphDrawing.not_isDiag (hD : IsGoodMultigraphDrawing ends ν γ) (e : E) :
    ¬ (ends e).IsDiag := by
  have hdiag : ¬ (Sym2.map ν (ends e)).IsDiag := by
    rw [← hD.endpoints_eq e, Sym2.mk_isDiag_iff]
    exact fun h ↦ zero_ne_one (hD.injective_arc e h)
  intro hd
  exact hdiag (Sym2.IsDiag.map hd)

/-- Pulling a good multigraph drawing back along an injective edge map `f : E' → E`. -/
theorem IsGoodMultigraphDrawing.comp_inj {E' : Type*} (hD : IsGoodMultigraphDrawing ends ν γ)
    {f : E' → E} (hf : Injective f) :
    IsGoodMultigraphDrawing (ends ∘ f) ν (γ ∘ f) :=
  ⟨hD.injective_vertex, fun e ↦ hD.endpoints_eq (f e), fun e ↦ hD.injective_arc (f e),
    fun e w ↦ hD.vertex_notMem_image_Ioo (f e) w,
    fun _ _ hne hinc ↦ hD.disjoint_image_Ioo_of_incident (hf.ne hne) hinc⟩

end GoodMultigraphDrawingAccessors

/-- Symmetric crossing relation on unordered pairs of distinct edges in a multigraph drawing
`γ : E → C(unitInterval, ℂ)`. -/
def MultigraphEdgePairCrosses (γ : E → C(unitInterval, ℂ)) (q : Sym2 E) : Prop :=
  ∃ e₁ e₂ : E, q = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧
    ((γ e₁ '' Ioo (0 : unitInterval) 1) ∩ (γ e₂ '' Ioo (0 : unitInterval) 1)).Nonempty

/-- Definitional expansion of `SimpleGraph.MultigraphEdgePairCrosses`. -/
theorem multigraphEdgePairCrosses_def (γ : E → C(unitInterval, ℂ)) (q : Sym2 E) :
    MultigraphEdgePairCrosses γ q = (∃ e₁ e₂ : E, q = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧
      ((γ e₁ '' Ioo (0 : unitInterval) 1) ∩ (γ e₂ '' Ioo (0 : unitInterval) 1)).Nonempty) :=
  rfl

@[simp, grind =]
theorem multigraphEdgePairCrosses_iff {γ : E → C(unitInterval, ℂ)} {q : Sym2 E} :
    MultigraphEdgePairCrosses γ q ↔ ∃ e₁ e₂ : E, q = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧
      ((γ e₁ '' Ioo (0 : unitInterval) 1) ∩ (γ e₂ '' Ioo (0 : unitInterval) 1)).Nonempty :=
  Iff.rfl

/-- Characterization of `MultigraphEdgePairCrosses` on explicit pairs `s(e₁, e₂)`. -/
theorem multigraphEdgePairCrosses_mk_iff (γ : E → C(unitInterval, ℂ)) (e₁ e₂ : E) :
    MultigraphEdgePairCrosses γ s(e₁, e₂) ↔ e₁ ≠ e₂ ∧
      ((γ e₁ '' Ioo (0 : unitInterval) 1) ∩ (γ e₂ '' Ioo (0 : unitInterval) 1)).Nonempty := by
  refine ⟨?_, fun ⟨hne, hint⟩ ↦ ⟨e₁, e₂, rfl, hne, hint⟩⟩
  rintro ⟨a, b, hq, hne, hint⟩
  rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne, hint⟩
  · exact ⟨hne.symm, inter_comm (γ e₁ '' Ioo (0 : unitInterval) 1) _ ▸ hint⟩

/-- In a good multigraph drawing, any two crossing edges have disjoint vertex-endpoint pairs. -/
theorem IsGoodMultigraphDrawing.disjoint_of_multigraphEdgePairCrosses
    {ends : E → Sym2 V} {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)}
    (hD : IsGoodMultigraphDrawing ends ν γ) {e₁ e₂ : E}
    (hcross : MultigraphEdgePairCrosses γ s(e₁, e₂)) (w : V) :
    ¬ (w ∈ ends e₁ ∧ w ∈ ends e₂) := by
  obtain ⟨hne, hint⟩ := (multigraphEdgePairCrosses_mk_iff γ e₁ e₂).mp hcross
  intro hinc
  exact Set.not_nonempty_empty
    (Set.disjoint_iff_inter_eq_empty.mp
      (hD.disjoint_image_Ioo_of_incident hne ⟨w, hinc⟩) ▸ hint)

/-- In a good multigraph drawing, any two crossing edges have distinct endpoint pairs. -/
theorem IsGoodMultigraphDrawing.ends_ne_of_multigraphEdgePairCrosses
    {ends : E → Sym2 V} {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)}
    (hD : IsGoodMultigraphDrawing ends ν γ) {e₁ e₂ : E}
    (hcross : MultigraphEdgePairCrosses γ s(e₁, e₂)) : ends e₁ ≠ ends e₂ := by
  intro heq
  induction he1 : ends e₁ using Sym2.ind with | _ u v =>
  have hu₁ : u ∈ ends e₁ := by simp [he1]
  have hu₂ : u ∈ ends e₂ := by rw [← heq]; exact hu₁
  exact hD.disjoint_of_multigraphEdgePairCrosses hcross u ⟨hu₁, hu₂⟩

/-- In a good multigraph drawing, the union of endpoints of any crossing edge pair has size `4`. -/
theorem IsGoodMultigraphDrawing.ncard_endpoints_of_multigraphEdgePairCrosses
    {ends : E → Sym2 V} {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)}
    (hD : IsGoodMultigraphDrawing ends ν γ) {e₁ e₂ : E}
    (hcross : MultigraphEdgePairCrosses γ s(e₁, e₂)) :
    {w : V | w ∈ ends e₁ ∨ w ∈ ends e₂}.ncard = 4 := by
  classical
  have hdisj := hD.disjoint_of_multigraphEdgePairCrosses hcross
  have hd₁ : ¬ (ends e₁).IsDiag := hD.not_isDiag e₁
  have hd₂ : ¬ (ends e₂).IsDiag := hD.not_isDiag e₂
  induction he₁ : ends e₁ using Sym2.ind with | _ a b =>
  induction he₂ : ends e₂ using Sym2.ind with | _ c d =>
  rw [he₁] at hd₁ hdisj
  rw [he₂] at hd₂ hdisj
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hd₁
  have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp hd₂
  have hac : a ≠ c := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_left c d⟩
  have had : a ≠ d := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_right c d⟩
  have hbc : b ≠ c := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_left c d⟩
  have hbd : b ≠ d := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_right c d⟩
  have hset : {w : V | w ∈ s(a, b) ∨ w ∈ s(c, d)} = ({a, b, c, d} : Finset V) := by
    ext w; simp [or_assoc]
  rw [hset, Set.ncard_coe_finset]
  simp [hab, hac, had, hbc, hbd, hcd]

/-- Number of unordered pairs of distinct edges whose open interior arcs intersect in `γ`. -/
noncomputable def multigraphCrossingCount (γ : E → C(unitInterval, ℂ)) : ℕ :=
  {q : Sym2 E | MultigraphEdgePairCrosses γ q}.ncard

/-- Definitional expansion of `SimpleGraph.multigraphCrossingCount`. -/
theorem multigraphCrossingCount_def (γ : E → C(unitInterval, ℂ)) :
    multigraphCrossingCount γ = {q : Sym2 E | MultigraphEdgePairCrosses γ q}.ncard := rfl

/-- If distinct edges have pairwise disjoint open interiors, `multigraphCrossingCount γ = 0`. -/
theorem multigraphCrossingCount_eq_zero_of_disjoint (γ : E → C(unitInterval, ℂ))
    (hdisj : ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
      Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1)) :
    multigraphCrossingCount γ = 0 := by
  have hempty : {q : Sym2 E | MultigraphEdgePairCrosses γ q} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨e₁, e₂, -, hne, hint⟩
    exact Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp (hdisj hne) ▸ hint)
  rw [multigraphCrossingCount, hempty, Set.ncard_empty]

/-- On a finite edge type, `multigraphCrossingCount γ = 0` iff distinct edges have disjoint open
interiors. -/
theorem multigraphCrossingCount_eq_zero_iff [Finite E] (γ : E → C(unitInterval, ℂ)) :
    multigraphCrossingCount γ = 0 ↔
      ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ →
        Disjoint (γ e₁ '' Ioo (0 : unitInterval) 1) (γ e₂ '' Ioo (0 : unitInterval) 1) := by
  refine ⟨fun h0 e₁ e₂ hne ↦ ?_, multigraphCrossingCount_eq_zero_of_disjoint γ⟩
  have hempty := (Set.ncard_eq_zero (s := {q : Sym2 E | MultigraphEdgePairCrosses γ q})).mp h0
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hint
  have hmem : s(e₁, e₂) ∈ {q : Sym2 E | MultigraphEdgePairCrosses γ q} := ⟨e₁, e₂, rfl, hne, hint⟩
  rw [hempty] at hmem
  exact hmem

/-- **Multigraph crossing number** $\mathrm{cr}(G) \in \mathbb{N}$ of a multigraph with endpoint
map `ends : E → Sym2 V`, defined as the infimum of `multigraphCrossingCount γ` over all good
topological drawings `(ν, γ)` in `ℂ`. -/
noncomputable def multigraphCrossingNumber (ends : E → Sym2 V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)),
    IsGoodMultigraphDrawing ends ν γ ∧ multigraphCrossingCount γ = c}

/-- Definitional expansion of `SimpleGraph.multigraphCrossingNumber`. -/
theorem multigraphCrossingNumber_def (ends : E → Sym2 V) :
    multigraphCrossingNumber ends =
      sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)),
        IsGoodMultigraphDrawing ends ν γ ∧ multigraphCrossingCount γ = c} := rfl

/-- `multigraphCrossingNumber ends` is at most `multigraphCrossingCount γ` for any good drawing. -/
theorem IsGoodMultigraphDrawing.multigraphCrossingNumber_le
    {ends : E → Sym2 V} {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)}
    (hD : IsGoodMultigraphDrawing ends ν γ) :
    multigraphCrossingNumber ends ≤ multigraphCrossingCount γ :=
  Nat.sInf_le ⟨ν, γ, hD, rfl⟩

end MultigraphDefinitions

/-! ### 2. Quadratic Lens Drawings, Existence, and Benchmarks -/

section QuadraticLensExistence

/-- Quadratic lens arc connecting `z₁` and `z₂` in `ℂ` with transverse offset parameter `ε : ℝ`. -/
noncomputable def lensArc (z₁ z₂ : ℂ) (ε : ℝ) : C(unitInterval, ℂ) where
  toFun t := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ +
    (ε * (t : ℝ) * (1 - (t : ℝ))) • (Complex.I * (z₂ - z₁))
  continuous_toFun := by fun_prop

/-- Definitional expansion of `SimpleGraph.lensArc`. -/
theorem lensArc_def (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    lensArc z₁ z₂ ε t = (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ +
      (ε * (t : ℝ) * (1 - (t : ℝ))) • (Complex.I * (z₂ - z₁)) := rfl

/-- Evaluation formula for `SimpleGraph.lensArc`. -/
@[simp, grind =]
theorem lensArc_apply (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    lensArc z₁ z₂ ε t = (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ +
      (ε * (t : ℝ) * (1 - (t : ℝ))) • (Complex.I * (z₂ - z₁)) := rfl

/-- `SimpleGraph.lensArc` starts at `z₁`. -/
theorem lensArc_zero (z₁ z₂ : ℂ) (ε : ℝ) : lensArc z₁ z₂ ε 0 = z₁ := by simp

/-- `SimpleGraph.lensArc` ends at `z₂`. -/
theorem lensArc_one (z₁ z₂ : ℂ) (ε : ℝ) : lensArc z₁ z₂ ε 1 = z₂ := by simp

private def dot2 (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma dot2_self_pos {d : ℂ} (hd : d ≠ 0) : 0 < dot2 d d := by
  by_contra hle
  push Not at hle
  have hsq : dot2 d d = d.re ^ 2 + d.im ^ 2 := by simp only [dot2]; ring
  have hre : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
  have him : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
  exact hd (Complex.ext hre him)

private lemma abs_dot2_le_of_self_le {u v : ℂ} {M : ℝ}
    (hu : dot2 u u ≤ M ^ 2) (hv : dot2 v v ≤ M ^ 2) : |dot2 u v| ≤ M ^ 2 := by
  have hcs : dot2 u v ^ 2 ≤ dot2 u u * dot2 v v := by
    have hsq : dot2 u v ^ 2 + det2 u v ^ 2 = dot2 u u * dot2 v v := by
      simp only [dot2, det2]; ring
    nlinarith [sq_nonneg (det2 u v)]
  have hv_nn : 0 ≤ dot2 v v := by
    simp only [dot2]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hle : dot2 u v ^ 2 ≤ (M ^ 2) ^ 2 := by
    calc dot2 u v ^ 2 ≤ dot2 u u * dot2 v v := hcs
      _ ≤ M ^ 2 * M ^ 2 := mul_le_mul hu hv hv_nn (sq_nonneg M)
      _ = (M ^ 2) ^ 2 := by ring
  rw [abs_le]
  exact abs_le_of_sq_le_sq' hle (sq_nonneg M)

private lemma dot2_lensArc_sub (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    dot2 (z₂ - z₁) (lensArc z₁ z₂ ε t - z₁) = (t : ℝ) * dot2 (z₂ - z₁) (z₂ - z₁) := by
  simp only [dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma det2_lensArc_sub (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    det2 (z₂ - z₁) (lensArc z₁ z₂ ε t - z₁) =
      ε * (t : ℝ) * (1 - (t : ℝ)) * dot2 (z₂ - z₁) (z₂ - z₁) := by
  simp only [det2, dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma lensArc_injective_of_ne {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (ε : ℝ) :
    Injective (lensArc z₁ z₂ ε) := by
  intro t₁ t₂ ht
  have hd : 0 < dot2 (z₂ - z₁) (z₂ - z₁) := dot2_self_pos (sub_ne_zero.mpr hne.symm)
  have hdot : dot2 (z₂ - z₁) (lensArc z₁ z₂ ε t₁ - z₁) =
      dot2 (z₂ - z₁) (lensArc z₁ z₂ ε t₂ - z₁) := by rw [ht]
  rw [dot2_lensArc_sub, dot2_lensArc_sub] at hdot
  exact Subtype.ext (mul_right_cancel₀ hd.ne' hdot)

private lemma lensArc_symm_apply (z₁ z₂ : ℂ) (ε : ℝ) (t : unitInterval) :
    lensArc z₁ z₂ ε (unitInterval.symm t) = lensArc z₂ z₁ (-ε) t := by
  apply Complex.ext <;>
  · simp only [lensArc_apply, unitInterval.coe_symm_eq, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private def parabolaPt (i : ℕ) : ℂ := ⟨(i : ℝ), (i : ℝ) ^ 2⟩

private lemma parabolaPt_injective : Injective parabolaPt := by
  intro i j h
  have hre : (i : ℝ) = (j : ℝ) := congrArg Complex.re h
  exact Nat.cast_injective hre

private lemma dot2_parabolaPt_sub_le (N : ℕ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    dot2 (parabolaPt j - parabolaPt i) (parabolaPt j - parabolaPt i) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by
  have hiR : (i : ℝ) ≤ N := Nat.cast_le.mpr hi.le
  have hjR : (j : ℝ) ≤ N := Nat.cast_le.mpr hj.le
  have h1 : ((j : ℝ) - (i : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have h2 : ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have hi2 : (i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hj2 : (j : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [sq_nonneg ((i : ℝ) : ℝ), sq_nonneg ((j : ℝ) : ℝ)]
  simp only [dot2, parabolaPt, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (N : ℝ)]

private lemma one_le_abs_det2_parabolaPt {r a b : ℕ} (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) :
    (1 : ℝ) ≤ |det2 (parabolaPt b - parabolaPt r) (parabolaPt a - parabolaPt r)| := by
  let dZ : ℤ := ((b : ℤ) - (r : ℤ)) * ((a : ℤ) - (r : ℤ)) * ((a : ℤ) - (b : ℤ))
  have hdZ : dZ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> omega
  have h1 : (1 : ℝ) ≤ |(dZ : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdZ
  have hdet : det2 (parabolaPt b - parabolaPt r) (parabolaPt a - parabolaPt r) = (dZ : ℝ) := by
    simp only [det2, parabolaPt, Complex.sub_re, Complex.sub_im, dZ]
    push_cast; ring
  rwa [hdet]

private lemma det2_lensArc_linear (z₀ z₁ z₂ : ℂ) (σ₁ σ₂ : ℝ) (t₁ t₂ : unitInterval)
    (heq : lensArc z₀ z₁ σ₁ t₁ = lensArc z₀ z₂ σ₂ t₂) :
    (t₁ : ℝ) * det2 (z₂ - z₀) (z₁ - z₀) =
      σ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * dot2 (z₂ - z₀) (z₂ - z₀) -
        σ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (z₂ - z₀) (z₁ - z₀) := by
  have hdiff : lensArc z₀ z₁ σ₁ t₁ - z₀ = lensArc z₀ z₂ σ₂ t₂ - z₀ := by rw [heq]
  have hdet := congrArg (det2 (z₂ - z₀)) hdiff
  simp only [det2, dot2, lensArc_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hdet ⊢
  linarith

private lemma lensArc_incident_contradiction_of_le {N : ℕ} {r a b : ℕ}
    (hr : r < N) (ha : a < N) (hb : b < N) (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b)
    {σ₁ σ₂ : ℝ} (hσ₁ : |σ₁| < 1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2))
    (hσ₂ : |σ₂| < 1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2))
    {t₁ t₂ : unitInterval} (ht₁ : t₁ ∈ Ioo (0 : unitInterval) 1)
    (ht₂ : t₂ ∈ Ioo (0 : unitInterval) 1) (hle : (t₂ : ℝ) ≤ (t₁ : ℝ))
    (heq : lensArc (parabolaPt r) (parabolaPt a) σ₁ t₁ =
      lensArc (parabolaPt r) (parabolaPt b) σ₂ t₂) : False := by
  let M : ℝ := (N : ℝ) ^ 2 + 1
  have hMpos : 0 < M := by positivity
  have hu : dot2 (parabolaPt a - parabolaPt r) (parabolaPt a - parabolaPt r) ≤ M ^ 2 :=
    dot2_parabolaPt_sub_le N hr ha
  have hv : dot2 (parabolaPt b - parabolaPt r) (parabolaPt b - parabolaPt r) ≤ M ^ 2 :=
    dot2_parabolaPt_sub_le N hr hb
  have huv := abs_dot2_le_of_self_le hv hu
  have hdet1 := one_le_abs_det2_parabolaPt hra hrb hab
  have ht1_pos : (0 : ℝ) < t₁ := ht₁.1; have ht1_lt : (t₁ : ℝ) < 1 := ht₁.2
  have ht2_pos : (0 : ℝ) < t₂ := ht₂.1; have ht2_lt : (t₂ : ℝ) < 1 := ht₂.2
  have hlin := det2_lensArc_linear (parabolaPt r) (parabolaPt a) (parabolaPt b) σ₁ σ₂ t₁ t₂ heq
  have hterm1 : |σ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt b - parabolaPt r)| ≤
      |σ₂| * (t₁ : ℝ) * M ^ 2 := by
    have hvnn : 0 ≤ dot2 (parabolaPt b - parabolaPt r) (parabolaPt b - parabolaPt r) := by
      simp only [dot2]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht2_pos, abs_of_pos (sub_pos.mpr ht2_lt),
      abs_of_nonneg hvnn]
    calc |σ₂| * (t₂ : ℝ) * (1 - (t₂ : ℝ)) * dot2 _ _
        ≤ |σ₂| * (t₁ : ℝ) * 1 * M ^ 2 := by gcongr; linarith
      _ = |σ₂| * (t₁ : ℝ) * M ^ 2 := by ring
  have hterm2 : |σ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt a - parabolaPt r)| ≤
      |σ₁| * (t₁ : ℝ) * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht1_pos, abs_of_pos (sub_pos.mpr ht1_lt)]
    calc |σ₁| * (t₁ : ℝ) * (1 - (t₁ : ℝ)) * |dot2 _ _|
        ≤ |σ₁| * (t₁ : ℝ) * 1 * M ^ 2 := by gcongr; linarith
      _ = |σ₁| * (t₁ : ℝ) * M ^ 2 := by ring
  have hlhs : (t₁ : ℝ) ≤ |(t₁ : ℝ) * det2 (parabolaPt b - parabolaPt r)
      (parabolaPt a - parabolaPt r)| := by
    rw [abs_mul, abs_of_pos ht1_pos]; exact le_mul_of_one_le_right ht1_pos.le hdet1
  have hrhs_lt : |σ₂| * (t₁ : ℝ) * M ^ 2 + |σ₁| * (t₁ : ℝ) * M ^ 2 < (t₁ : ℝ) := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hMpos
    have h1 : |σ₂| * M ^ 2 < 1 / 16 := by
      calc |σ₂| * M ^ 2 < (1 / (16 * M ^ 2)) * M ^ 2 := mul_lt_mul_of_pos_right hσ₂ hM2
        _ = 1 / 16 := by field_simp
    have h2 : |σ₁| * M ^ 2 < 1 / 16 := by
      calc |σ₁| * M ^ 2 < (1 / (16 * M ^ 2)) * M ^ 2 := mul_lt_mul_of_pos_right hσ₁ hM2
        _ = 1 / 16 := by field_simp
    nlinarith
  have htri := abs_sub_le (σ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt b - parabolaPt r))
    (0 : ℝ) (σ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt a - parabolaPt r))
  rw [sub_zero, zero_sub, abs_neg] at htri
  have hcomb : (t₁ : ℝ) ≤ |σ₂ * (t₂ : ℝ) * (1 - (t₂ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt b - parabolaPt r)| +
      |σ₁ * (t₁ : ℝ) * (1 - (t₁ : ℝ)) *
      dot2 (parabolaPt b - parabolaPt r) (parabolaPt a - parabolaPt r)| :=
    hlhs.trans (hlin ▸ htri)
  linarith

private noncomputable def canonPair {V : Type*} {N : ℕ} (eV : V ≃ Fin N) : Sym2 V → V × V :=
  Sym2.lift ⟨fun a b ↦ if eV a ≤ eV b then (a, b) else (b, a), fun a b ↦ by
    by_cases h1 : eV a ≤ eV b <;> by_cases h2 : eV b ≤ eV a
    · have hab : a = b := eV.injective (le_antisymm h1 h2)
      simp [hab]
    · simp [h1, h2]
    · simp [h1, h2]
    · exact (h1 (le_of_lt (lt_of_not_ge h2))).elim⟩

private lemma mk_canonPair {V : Type*} {N : ℕ} (eV : V ≃ Fin N) (p : Sym2 V) :
    s((canonPair eV p).1, (canonPair eV p).2) = p := by
  induction p using Sym2.ind with | _ a b =>
  simp only [canonPair, Sym2.lift_mk]
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private lemma canonPair_fst_ne_snd {V : Type*} {N : ℕ} (eV : V ≃ Fin N) {p : Sym2 V}
    (hp : ¬ p.IsDiag) : (canonPair eV p).1 ≠ (canonPair eV p).2 := by
  intro h
  apply hp
  rw [← mk_canonPair eV p, h]
  exact Sym2.mk_isDiag_iff.mpr rfl

private lemma mem_lensArc_of_endpoint {V : Type*} {N : ℕ} (eV : V ≃ Fin N)
    (ν : V → ℂ) {p : Sym2 V} (hp : ¬ p.IsDiag) {w : V} (hw : w ∈ p) (ε : ℝ) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    ∃ (x : V) (σ' : ℝ) (s : unitInterval), w ≠ x ∧ s(w, x) = p ∧ |σ'| = |ε| ∧
      s ∈ Ioo (0 : unitInterval) 1 ∧
      lensArc (ν (canonPair eV p).1) (ν (canonPair eV p).2) ε t =
        lensArc (ν w) (ν x) σ' s := by
  let a := (canonPair eV p).1; let b := (canonPair eV p).2
  have hab : a ≠ b := canonPair_fst_ne_snd eV hp
  have hmk : s(a, b) = p := mk_canonPair eV p
  rcases (by simpa [← hmk] using hw : w = a ∨ w = b) with rfl | rfl
  · exact ⟨b, ε, t, hab, hmk, rfl, ht, rfl⟩
  · refine ⟨a, -ε, unitInterval.symm t, hab.symm, Sym2.eq_swap.trans hmk, abs_neg ε, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change (0 : ℝ) < (unitInterval.symm t : ℝ)
        rw [unitInterval.coe_symm_eq]; linarith [show (t : ℝ) < 1 from ht.2]
      · change (unitInterval.symm t : ℝ) < 1
        rw [unitInterval.coe_symm_eq]; linarith [show (0 : ℝ) < t from ht.1]
    · rw [lensArc_symm_apply (ν b) (ν a) (-ε) t, neg_neg]

end QuadraticLensExistence

section ExistenceTheorems

variable {V E : Type*}

/-- Every finite loopless multigraph admits a good topological drawing in `ℂ` (constructed with
vertices on the parabola $t \mapsto (t, t^2)$ and distinct quadratic lens arcs). -/
theorem exists_isGoodMultigraphDrawing [Finite V] [Finite E] {ends : E → Sym2 V}
    (hloop : ∀ e : E, ¬ (ends e).IsDiag) :
    ∃ (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)), IsGoodMultigraphDrawing ends ν γ := by
  let N : ℕ := Nat.card V
  let M : ℕ := Nat.card E
  let eV : V ≃ Fin N := Finite.equivFin V
  let eE : E ≃ Fin M := Finite.equivFin E
  let ν : V → ℂ := fun v ↦ parabolaPt (eV v)
  let δ : ℝ := 1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2 * ((M : ℝ) + 1))
  let ε : E → ℝ := fun e ↦ ((eE e : ℝ) + 1) * δ
  let γ : E → C(unitInterval, ℂ) := fun e ↦
    lensArc (ν (canonPair eV (ends e)).1) (ν (canonPair eV (ends e)).2) (ε e)
  have hδ_pos : 0 < δ := by positivity
  have hε_bound : ∀ e : E, |ε e| < 1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2) := by
    intro e
    have hltM : (eE e : ℝ) + 1 ≤ M := by
      have : (eE e : ℕ) + 1 ≤ M := (eE e).isLt
      exact_mod_cast this
    have hpos : 0 < ε e := by positivity
    rw [abs_of_pos hpos]
    have hMlt : (M : ℝ) < (M : ℝ) + 1 := lt_add_one _
    have hdiv : ((eE e : ℝ) + 1) / ((M : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    calc ε e = ((eE e : ℝ) + 1) / ((M : ℝ) + 1) * (1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2)) := by
          dsimp only [ε, δ]; field_simp
      _ < 1 * (1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2)) := by
          gcongr
      _ = 1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2) := one_mul _
  have hε_inj : Injective ε := by
    intro e₁ e₂ heq
    have h1 : (eE e₁ : ℝ) + 1 = (eE e₂ : ℝ) + 1 := mul_right_cancel₀ hδ_pos.ne' heq
    have h2 : (eE e₁ : ℕ) = (eE e₂ : ℕ) := by
      exact_mod_cast (by linarith : ((eE e₁ : ℕ) : ℝ) = ((eE e₂ : ℕ) : ℝ))
    exact eE.injective (Fin.ext h2)
  have hν_inj : Injective ν := fun u v h ↦ eV.injective (Fin.ext (parabolaPt_injective h))
  refine ⟨ν, γ, hν_inj, ?_, ?_, ?_, ?_⟩
  · intro e
    dsimp only [γ]
    rw [lensArc_zero, lensArc_one, ← Sym2.map_mk, mk_canonPair]
  · intro e
    exact lensArc_injective_of_ne (hν_inj.ne (canonPair_fst_ne_snd eV (hloop e))) (ε e)
  · intro e w ⟨t, ht, htw⟩
    let a := (canonPair eV (ends e)).1
    let b := (canonPair eV (ends e)).2
    have hab : a ≠ b := canonPair_fst_ne_snd eV (hloop e)
    have hdot_pos : 0 < dot2 (ν b - ν a) (ν b - ν a) :=
      dot2_self_pos (sub_ne_zero.mpr (hν_inj.ne hab.symm))
    by_cases hwa : w = a
    · have hdot := congrArg (fun z ↦ dot2 (ν b - ν a) (z - ν a)) htw
      dsimp only [γ] at hdot
      rw [dot2_lensArc_sub, hwa, sub_self] at hdot
      have h0 : dot2 (ν b - ν a) 0 = 0 := by simp only [dot2, Complex.zero_re, Complex.zero_im,
        mul_zero, add_zero]
      rw [h0] at hdot
      have ht_pos : (0 : ℝ) < (t : ℝ) := ht.1
      nlinarith
    · by_cases hwb : w = b
      · have hdot := congrArg (fun z ↦ dot2 (ν b - ν a) (z - ν a)) htw
        dsimp only [γ] at hdot
        rw [dot2_lensArc_sub, hwb] at hdot
        have ht_lt : (t : ℝ) < 1 := ht.2
        nlinarith
      · have h1 : (1 : ℝ) ≤ |det2 (ν b - ν a) (ν w - ν a)| :=
          one_le_abs_det2_parabolaPt (fun h ↦ hwa (eV.injective (Fin.ext h)).symm)
            (fun h ↦ hab (eV.injective (Fin.ext h)))
            (fun h ↦ hwb (eV.injective (Fin.ext h)))
        have hdet := congrArg (fun z ↦ det2 (ν b - ν a) (z - ν a)) htw
        dsimp only [γ] at hdet
        rw [det2_lensArc_sub] at hdet
        have hbound : dot2 (ν b - ν a) (ν b - ν a) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 :=
          dot2_parabolaPt_sub_le N (eV a).isLt (eV b).isLt
        have h0 : (0 : ℝ) < t := ht.1
        have h1t : (t : ℝ) < 1 := ht.2
        have hlt1 : |det2 (ν b - ν a) (ν w - ν a)| < 1 := by
          rw [← hdet, abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (sub_pos.mpr h1t),
            abs_of_pos hdot_pos]
          have hε1 : |ε e| * ((N : ℝ) ^ 2 + 1) ^ 2 < 1 / 16 := by
            have hM2 : 0 < ((N : ℝ) ^ 2 + 1) ^ 2 := by positivity
            calc |ε e| * ((N : ℝ) ^ 2 + 1) ^ 2
                < (1 / (16 * ((N : ℝ) ^ 2 + 1) ^ 2)) * ((N : ℝ) ^ 2 + 1) ^ 2 :=
                  mul_lt_mul_of_pos_right (hε_bound e) hM2
              _ = 1 / 16 := by field_simp
          calc |ε e| * (t : ℝ) * (1 - (t : ℝ)) * dot2 (ν b - ν a) (ν b - ν a)
              ≤ |ε e| * 1 * 1 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
                gcongr; linarith
            _ = |ε e| * ((N : ℝ) ^ 2 + 1) ^ 2 := by ring
            _ < 1 / 16 := hε1
            _ < 1 := by norm_num
        linarith
  · intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    by_cases hends : ends e₁ = ends e₂
    · let a := (canonPair eV (ends e₁)).1
      let b := (canonPair eV (ends e₁)).2
      have hdot_pos : 0 < dot2 (ν b - ν a) (ν b - ν a) :=
        dot2_self_pos (sub_ne_zero.mpr (hν_inj.ne (canonPair_fst_ne_snd eV (hloop e₁)).symm))
      have heq' : lensArc (ν a) (ν b) (ε e₂) t₂ = lensArc (ν a) (ν b) (ε e₁) t₁ := by
        simpa [γ, a, b, hends] using heq
      have hdot := congrArg (fun z ↦ dot2 (ν b - ν a) (z - ν a)) heq'
      rw [dot2_lensArc_sub, dot2_lensArc_sub] at hdot
      have ht_eq : (t₂ : ℝ) = (t₁ : ℝ) := mul_right_cancel₀ hdot_pos.ne' hdot
      have hdet := congrArg (fun z ↦ det2 (ν b - ν a) (z - ν a)) heq'
      rw [det2_lensArc_sub, det2_lensArc_sub, ht_eq] at hdet
      have h0 : (0 : ℝ) < t₁ := ht₁.1
      have h1t : (t₁ : ℝ) < 1 := ht₁.2
      have hfac : (t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (ν b - ν a) (ν b - ν a) ≠ 0 := by positivity
      have hε_eq : ε e₂ = ε e₁ := by
        have h' : ε e₂ * ((t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (ν b - ν a) (ν b - ν a)) =
            ε e₁ * ((t₁ : ℝ) * (1 - (t₁ : ℝ)) * dot2 (ν b - ν a) (ν b - ν a)) := by linarith
        exact mul_right_cancel₀ hfac h'
      exact hne (hε_inj hε_eq.symm)
    · obtain ⟨x₁, σ₁, s₁, hwx₁, hmk₁, hσ₁, hs₁, hγ₁⟩ :=
        mem_lensArc_of_endpoint eV ν (hloop e₁) hw₁ (ε e₁) ht₁
      obtain ⟨x₂, σ₂, s₂, hwx₂, hmk₂, hσ₂, hs₂, hγ₂⟩ :=
        mem_lensArc_of_endpoint eV ν (hloop e₂) hw₂ (ε e₂) ht₂
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hends (hmk₁.symm.trans (h ▸ hmk₂))
      have heq' : lensArc (parabolaPt (eV w)) (parabolaPt (eV x₁)) σ₁ s₁ =
          lensArc (parabolaPt (eV w)) (parabolaPt (eV x₂)) σ₂ s₂ := by
        rw [← hγ₁, ← hγ₂]; exact heq.symm
      rcases le_total (s₂ : ℝ) (s₁ : ℝ) with hle | hle
      · exact lensArc_incident_contradiction_of_le (eV w).isLt (eV x₁).isLt (eV x₂).isLt
          (Fin.val_injective.ne (eV.injective.ne hwx₁))
          (Fin.val_injective.ne (eV.injective.ne hwx₂))
          (Fin.val_injective.ne (eV.injective.ne hx₁₂))
          (hσ₁ ▸ hε_bound e₁) (hσ₂ ▸ hε_bound e₂) hs₁ hs₂ hle heq'
      · exact lensArc_incident_contradiction_of_le (eV w).isLt (eV x₂).isLt (eV x₁).isLt
          (Fin.val_injective.ne (eV.injective.ne hwx₂))
          (Fin.val_injective.ne (eV.injective.ne hwx₁))
          (Fin.val_injective.ne (eV.injective.ne hx₁₂.symm))
          (hσ₂ ▸ hε_bound e₂) (hσ₁ ▸ hε_bound e₁) hs₂ hs₁ hle heq'.symm

/-- Every finite loopless multigraph admits a good drawing attaining its crossing number. -/
theorem exists_isGoodMultigraphDrawing_crossingCount_eq [Finite V] [Finite E]
    {ends : E → Sym2 V} (hloop : ∀ e : E, ¬ (ends e).IsDiag) :
    ∃ (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)),
      IsGoodMultigraphDrawing ends ν γ ∧
        multigraphCrossingCount γ = multigraphCrossingNumber ends := by
  obtain ⟨ν₀, γ₀, hD₀⟩ := exists_isGoodMultigraphDrawing hloop
  have hne : {c : ℕ | ∃ (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)),
      IsGoodMultigraphDrawing ends ν γ ∧ multigraphCrossingCount γ = c}.Nonempty :=
    ⟨_, ν₀, γ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

end ExistenceTheorems

section BenchmarksAndBridge

variable {V E : Type*}

/-- The `m`-fold parallel multigraph on `Fin 2` has maximum edge multiplicity `m`. -/
theorem maxEdgeMultiplicity_const_fin2 (m : ℕ) :
    maxEdgeMultiplicity (fun _ : Fin m ↦ s((0 : Fin 2), (1 : Fin 2))) = m := by
  apply le_antisymm
  · rw [maxEdgeMultiplicity_le_iff]
    intro p
    simpa [Nat.card_fin] using
      edgeMultiplicity_le_card (fun _ : Fin m ↦ s((0 : Fin 2), (1 : Fin 2))) p
  · have hmem :
        edgeMultiplicity (fun _ : Fin m ↦ s((0 : Fin 2), (1 : Fin 2)))
          s((0 : Fin 2), (1 : Fin 2)) = m := by
      simp [edgeMultiplicity]
    exact hmem.symm.trans_le (edgeMultiplicity_le_maxEdgeMultiplicity _ _)

/-- The `m`-fold parallel multigraph on `Fin 2` is planar (`multigraphCrossingNumber = 0`). -/
theorem multigraphCrossingNumber_const_fin2_eq_zero (m : ℕ) :
    multigraphCrossingNumber (fun _ : Fin m ↦ s((0 : Fin 2), (1 : Fin 2))) = 0 := by
  obtain ⟨ν, γ, hD⟩ := exists_isGoodMultigraphDrawing
    (ends := fun _ : Fin m ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ by decide)
  have h0 : multigraphCrossingCount γ = 0 := by
    rw [multigraphCrossingCount_eq_zero_iff]
    intro e₁ e₂ hne
    exact hD.disjoint_image_Ioo_of_incident hne
      ⟨(0 : Fin 2), Sym2.mem_mk_left 0 1, Sym2.mem_mk_left 0 1⟩
  exact Nat.eq_zero_of_le_zero (h0 ▸ hD.multigraphCrossingNumber_le)

private noncomputable def orientPath {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (c : C(unitInterval, ℂ))
    (hc : s(c 0, c 1) = s(z₁, z₂)) : _root_.Path z₁ z₂ :=
  if h0 : c 0 = z₁ then
    ⟨c, h0, by
      rcases Sym2.eq_iff.mp hc with ⟨_, h1⟩ | ⟨h0', _⟩
      · exact h1
      · exact (hne (h0.symm.trans h0')).elim⟩
  else
    ⟨c.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
      by
        rcases Sym2.eq_iff.mp hc with ⟨h0', _⟩ | ⟨_, h1⟩
        · exact (h0 h0').elim
        · simpa using h1,
      by
        rcases Sym2.eq_iff.mp hc with ⟨h0', _⟩ | ⟨h0', _⟩
        · exact (h0 h0').elim
        · simpa using h0'⟩

private lemma orientPath_injective {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (c : C(unitInterval, ℂ))
    (hc : s(c 0, c 1) = s(z₁, z₂)) (hinj : Injective c) :
    Injective (orientPath hne c hc) := by
  dsimp only [orientPath]
  split_ifs
  · exact hinj
  · exact hinj.comp unitInterval.symm_bijective.injective

private lemma orientPath_range {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (c : C(unitInterval, ℂ))
    (hc : s(c 0, c 1) = s(z₁, z₂)) : range (orientPath hne c hc) = range c := by
  dsimp only [orientPath]
  split_ifs
  · rfl
  · exact unitInterval.symm_bijective.surjective.range_comp c

private lemma symm_image_Ioo :
    unitInterval.symm '' Ioo (0 : unitInterval) 1 = Ioo (0 : unitInterval) 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ht ↦ ⟨unitInterval.symm t, ?_, unitInterval.symm_symm t⟩⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) < (unitInterval.symm s : ℝ)
      rw [unitInterval.coe_symm_eq]
      linarith [show (s : ℝ) < 1 from hs.2]
    · change (unitInterval.symm s : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      linarith [show (0 : ℝ) < s from hs.1]
  · refine ⟨?_, ?_⟩
    · change (0 : ℝ) < (unitInterval.symm t : ℝ)
      rw [unitInterval.coe_symm_eq]
      linarith [show (t : ℝ) < 1 from ht.2]
    · change (unitInterval.symm t : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      linarith [show (0 : ℝ) < t from ht.1]

private lemma orientPath_image_Ioo {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (c : C(unitInterval, ℂ))
    (hc : s(c 0, c 1) = s(z₁, z₂)) :
    orientPath hne c hc '' Ioo (0 : unitInterval) 1 = c '' Ioo (0 : unitInterval) 1 := by
  dsimp only [orientPath]
  split_ifs
  · rfl
  · change (c ∘ unitInterval.symm) '' Ioo (0 : unitInterval) 1 = c '' Ioo (0 : unitInterval) 1
    rw [image_comp, symm_image_Ioo]

private lemma isGoodDrawing_of_isGoodMultigraphDrawing_lift
    {G : SimpleGraph V} {ends : E → Sym2 V} {ν : V → ℂ} {γₘ : E → C(unitInterval, ℂ)}
    (hD : IsGoodMultigraphDrawing ends ν γₘ) (f : G.edgeSet → E)
    (hf : ∀ e : G.edgeSet, ends (f e) = e.1) :
    ∃ γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v),
      G.IsGoodDrawing ν γ ∧
        {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} ⊆
          Sym2.map ends '' {q : Sym2 E | MultigraphEdgePairCrosses γₘ q ∧
            ∀ e ∈ q, e ∈ range f} := by
  classical
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    orientPath (hD.injective_vertex.ne h.ne) (γₘ (f ⟨s(u, v), h⟩))
      (by rw [hD.endpoints_eq, hf ⟨s(u, v), h⟩, Sym2.map_mk])
  have hrange : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      range (γ h) = range (γₘ (f ⟨s(u, v), h⟩)) := fun u v h ↦ orientPath_range _ _ _
  have himg : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      γ h '' Ioo (0 : unitInterval) 1 = γₘ (f ⟨s(u, v), h⟩) '' Ioo (0 : unitInterval) 1 :=
    fun u v h ↦ orientPath_image_Ioo _ _ _
  refine ⟨γ, ⟨hD.injective_vertex, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v h
    exact orientPath_injective _ _ _ (hD.injective_arc _)
  · intro u v h
    rw [hrange h.symm, hrange h]
    exact congrArg (fun x ↦ range (γₘ (f x))) (Subtype.ext Sym2.eq_swap)
  · intro u v h w
    rw [himg h]
    exact hD.vertex_notMem_image_Ioo _ w
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    rw [himg h, himg h']
    have hfne : f ⟨s(u, v), h⟩ ≠ f ⟨s(u', v'), h'⟩ := fun heq ↦ hne (by
      simpa [hf] using congrArg ends heq)
    refine hD.disjoint_image_Ioo_of_incident hfne ⟨w, ?_, ?_⟩ <;> rwa [hf]
  · rintro p ⟨u, v, u', v', h, h', rfl, hne, hint⟩
    let e₁ : E := f ⟨s(u, v), h⟩
    let e₂ : E := f ⟨s(u', v'), h'⟩
    have hene : e₁ ≠ e₂ := fun heq ↦ hne (by simpa [e₁, e₂, hf] using congrArg ends heq)
    refine ⟨s(e₁, e₂), ⟨⟨e₁, e₂, rfl, hene, ?_⟩, ?_⟩, ?_⟩
    · rwa [← himg h, ← himg h']
    · intro e he
      rcases (Sym2.mem_iff.mp he) with rfl | rfl
      · exact ⟨⟨s(u, v), h⟩, rfl⟩
      · exact ⟨⟨s(u', v'), h'⟩, rfl⟩
    · simp only [Sym2.map_mk, e₁, e₂, hf]

/-- Any good drawing `(ν, γ)` of a simple graph `G` yields a good multigraph drawing on `G.edgeSet`
with the same crossing count (and in particular at most `G.pairCrossingCount ν γ`). -/
theorem exists_isGoodMultigraphDrawing_edgeSet_le (G : SimpleGraph V) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ) :
    ∃ γₘ : G.edgeSet → C(unitInterval, ℂ),
      IsGoodMultigraphDrawing (Subtype.val : G.edgeSet → Sym2 V) ν γₘ ∧
        multigraphCrossingCount γₘ ≤ G.pairCrossingCount ν γ := by
  have hadj : ∀ e : G.edgeSet, G.Adj e.1.out.1 e.1.out.2 := fun e ↦
    G.mem_edgeSet.mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2)
  let γₘ : G.edgeSet → C(unitInterval, ℂ) := fun e ↦ (γ (hadj e)).toContinuousMap
  have hIoo : ∀ e : G.edgeSet,
      γₘ e '' Ioo (0 : unitInterval) 1 = γ (hadj e) '' Ioo (0 : unitInterval) 1 := fun _ ↦ rfl
  refine ⟨γₘ, ⟨hD.injective_vertex, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e
    change s((γ (hadj e)).toContinuousMap 0, (γ (hadj e)).toContinuousMap 1) = Sym2.map ν e.1
    rw [Path.coe_toContinuousMap, Path.source, Path.target, ← Sym2.map_mk,
      Sym2.mk_fst_out_snd_out]
  · intro e
    exact hD.injective_arc (hadj e)
  · intro e w
    rw [hIoo e]
    exact hD.vertex_notMem_image_Ioo (hadj e) w
  · intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
    rw [hIoo e₁, hIoo e₂]
    refine hD.disjoint_image_Ioo_of_incident (hadj e₁) (hadj e₂) ?_ ⟨w, ?_, ?_⟩
    · rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]
      exact Subtype.coe_ne_coe.mpr hne
    · rwa [Sym2.mk_fst_out_snd_out]
    · rwa [Sym2.mk_fst_out_snd_out]
  · rw [multigraphCrossingCount_def, pairCrossingCount_def]
    have himg : Sym2.map (Subtype.val : G.edgeSet → Sym2 V) ''
        {q : Sym2 G.edgeSet | MultigraphEdgePairCrosses γₘ q} =
        {p : Sym2 (Sym2 V) | G.EdgePairCrosses ν γ p} := by
      ext p
      constructor
      · rintro ⟨q, ⟨e₁, e₂, rfl, hne, hint⟩, rfl⟩
        refine ⟨e₁.1.out.1, e₁.1.out.2, e₂.1.out.1, e₂.1.out.2,
          hadj e₁, hadj e₂, ?_, ?_, ?_⟩
        · simp [Sym2.mk_fst_out_snd_out]
        · simpa [Sym2.mk_fst_out_snd_out] using Subtype.coe_ne_coe.mpr hne
        · simpa [hIoo] using hint
      · rintro ⟨u, v, u', v', h, h', rfl, hne, hint⟩
        let e₁ : G.edgeSet := ⟨s(u, v), h⟩
        let e₂ : G.edgeSet := ⟨s(u', v'), h'⟩
        refine ⟨s(e₁, e₂), ⟨e₁, e₂, rfl, fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩, rfl⟩
        rw [hIoo e₁, hIoo e₂,
          hD.image_Ioo_eq_of_mk_eq (hadj e₁) h (Sym2.mk_fst_out_snd_out e₁.1),
          hD.image_Ioo_eq_of_mk_eq (hadj e₂) h' (Sym2.mk_fst_out_snd_out e₂.1)]
        exact hint
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- For any finite simple graph `G`, the multigraph crossing number of
`(Subtype.val : G.edgeSet → Sym2 V)` equals `G.pairCrossingNumber`. -/
theorem multigraphCrossingNumber_edgeSet_eq_pairCrossingNumber [Finite V] (G : SimpleGraph V) :
    multigraphCrossingNumber (Subtype.val : G.edgeSet → Sym2 V) = G.pairCrossingNumber := by
  apply le_antisymm
  · obtain ⟨ν, γ, hD, hcount⟩ := G.exists_isGoodDrawing_pairCrossingCount_eq
    obtain ⟨γₘ, hDₘ, hle⟩ := exists_isGoodMultigraphDrawing_edgeSet_le G hD
    exact hDₘ.multigraphCrossingNumber_le.trans (hle.trans_eq hcount)
  · have hloop : ∀ e : G.edgeSet, ¬ e.1.IsDiag := fun e ↦ G.not_isDiag_of_mem_edgeSet e.2
    obtain ⟨ν, γₘ, hDₘ, hcount⟩ := exists_isGoodMultigraphDrawing_crossingCount_eq hloop
    obtain ⟨γ, hD, hsub⟩ :=
      isGoodDrawing_of_isGoodMultigraphDrawing_lift hDₘ id (fun _ ↦ rfl)
    refine hD.pairCrossingNumber_le.trans ?_
    rw [pairCrossingCount_def, ← hcount, multigraphCrossingCount_def]
    refine (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    exact fun _ h ↦ h.1

/-- The multigraph crossing number of the complete graph $K_5$ is `1`. -/
theorem multigraphCrossingNumber_completeGraph_fin5 :
    multigraphCrossingNumber (Subtype.val : (completeGraph (Fin 5)).edgeSet → Sym2 (Fin 5)) = 1 :=
  (multigraphCrossingNumber_edgeSet_eq_pairCrossingNumber (completeGraph (Fin 5))).trans
    pairCrossingNumber_completeGraph_fin5

/-- Nontrivial positive witness for `SimpleGraph.IsGoodMultigraphDrawing`. -/
theorem exists_nontrivial_isGoodMultigraphDrawing :
    ∃ (V E : Type) (_ : Nontrivial V) (_ : Nontrivial E) (ends : E → Sym2 V)
      (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)), IsGoodMultigraphDrawing ends ν γ := by
  obtain ⟨ν, γ, hD⟩ := exists_isGoodMultigraphDrawing
    (ends := fun _ : Fin 2 ↦ s((0 : Fin 2), 1)) (fun _ ↦ by decide)
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, _, ν, γ, hD⟩

/-- Nontrivial negative witness for `SimpleGraph.IsGoodMultigraphDrawing`. -/
theorem exists_nontrivial_not_isGoodMultigraphDrawing :
    ∃ (V E : Type) (_ : Nontrivial V) (_ : Nontrivial E) (ends : E → Sym2 V)
      (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)), ¬ IsGoodMultigraphDrawing ends ν γ :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, fun _ ↦ s(0, 1), fun _ ↦ 0,
    fun _ ↦ ContinuousMap.const unitInterval 0, fun h ↦ Fin.zero_ne_one (h.injective_vertex rfl)⟩

/-- Nontrivial positive witness for `SimpleGraph.MultigraphEdgePairCrosses` in a good drawing. -/
theorem exists_nontrivial_multigraphEdgePairCrosses :
    ∃ (V E : Type) (_ : Nontrivial V) (_ : Nontrivial E) (ends : E → Sym2 V)
      (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)) (q : Sym2 E),
      IsGoodMultigraphDrawing ends ν γ ∧ MultigraphEdgePairCrosses γ q := by
  let G := completeGraph (Fin 5)
  have hloop : ∀ e : G.edgeSet, ¬ e.1.IsDiag := fun e ↦ G.not_isDiag_of_mem_edgeSet e.2
  obtain ⟨ν, γ, hD, hcount⟩ := exists_isGoodMultigraphDrawing_crossingCount_eq hloop
  have hpos : 0 < multigraphCrossingCount γ := by
    rw [hcount, multigraphCrossingNumber_completeGraph_fin5]; exact Nat.one_pos
  rw [multigraphCrossingCount_def, Set.ncard_pos (Set.toFinite _)] at hpos
  obtain ⟨q, hq⟩ := hpos
  have hntE : Nontrivial G.edgeSet :=
    ⟨⟨⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, by decide⟩⟩
  exact ⟨Fin 5, G.edgeSet, inferInstance, hntE, Subtype.val, ν, γ, q, hD, hq⟩

/-- Nontrivial negative witness for `SimpleGraph.MultigraphEdgePairCrosses`. -/
theorem exists_nontrivial_not_multigraphEdgePairCrosses :
    ∃ (V E : Type) (_ : Nontrivial V) (_ : Nontrivial E) (ends : E → Sym2 V)
      (ν : V → ℂ) (γ : E → C(unitInterval, ℂ)) (q : Sym2 E),
      IsGoodMultigraphDrawing ends ν γ ∧ ¬ MultigraphEdgePairCrosses γ q := by
  obtain ⟨ν, γ, hD⟩ := exists_isGoodMultigraphDrawing
    (ends := fun _ : Fin 2 ↦ s((0 : Fin 2), (1 : Fin 2))) (fun _ ↦ by decide)
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, _, ν, γ, s(0, 1), hD, fun hcross ↦
    hD.disjoint_of_multigraphEdgePairCrosses hcross (0 : Fin 2)
      ⟨Sym2.mem_mk_left 0 1, Sym2.mem_mk_left 0 1⟩⟩

end BenchmarksAndBridge

/-! ### 3. Székely's Multigraph Crossing Number Lemma -/

section SzekelyCrossingLemma

private lemma card_subtype_fun_eq_single {α β : Type*} [Finite α] [Finite β]
    (a : α) (b : β) :
    Nat.card {f : α → β // f a = b} = Nat.card β ^ (Nat.card α - 1) := by
  cases nonempty_fintype α; cases nonempty_fintype β; classical
  have heq : Nat.card {f : α → β // f a = b} = Nat.card ({x : α // x ≠ a} → β) :=
    Nat.card_congr ⟨fun f x ↦ f.1 x.1,
      fun g ↦ ⟨fun x ↦ if hx : x = a then b else g ⟨x, hx⟩, by simp⟩,
      fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun x ↦ by by_cases hx : x = a <;> simp [hx, hf]),
      fun g ↦ funext fun ⟨x, hx⟩ ↦ by simp [hx]⟩
  have hcard : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, hcard, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

private lemma card_subtype_fun_eq_pair {α β : Type*} [Finite α] [Finite β]
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) (b₁ b₂ : β) :
    Nat.card {f : α → β // f a₁ = b₁ ∧ f a₂ = b₂} = Nat.card β ^ (Nat.card α - 2) := by
  cases nonempty_fintype α; cases nonempty_fintype β; classical
  have heq : Nat.card {f : α → β // f a₁ = b₁ ∧ f a₂ = b₂} =
      Nat.card ({x : α // x ≠ a₁ ∧ x ≠ a₂} → β) :=
    Nat.card_congr ⟨fun f x ↦ f.1 x.1,
      fun g ↦ ⟨fun x ↦ if h1 : x = a₁ then b₁ else if h2 : x = a₂ then b₂ else g ⟨x, h1, h2⟩,
        by simp [hne.symm]⟩,
      fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun x ↦ by
        by_cases h1 : x = a₁
        · subst h1; simp [hf.1]
        · by_cases h2 : x = a₂
          · subst h2; simp [hne.symm, hf.2]
          · simp [h1, h2]),
      fun g ↦ funext fun ⟨x, hx⟩ ↦ by simp [hx.1, hx.2]⟩
  have hcard : Fintype.card {x : α // x ≠ a₁ ∧ x ≠ a₂} = Fintype.card α - 2 := by
    have hsub : (Finset.univ.filter fun x : α ↦ x ≠ a₁ ∧ x ≠ a₂) =
        (Finset.univ.erase a₁).erase a₂ := by ext x; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,
      Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, hcard, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

private def selectedMultigraph {V E : Type*} (ends : E → Sym2 V) (P : Finset (Sym2 V))
    {m : ℕ} (sel : Sym2 V → Fin m → Option E)
    (hsel : ∀ q i e, sel q i = some e → ends e = q)
    (hloop : ∀ e : E, ¬ (ends e).IsDiag) (τ : P → Fin m) : SimpleGraph V where
  Adj u v := ∃ (hq : s(u, v) ∈ P) (e : E), sel s(u, v) (τ ⟨s(u, v), hq⟩) = some e
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ ⟨_, e, he⟩ ↦
    hloop e (by rw [hsel _ _ _ he]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

private lemma selectedMultigraph_bernoulli_ineq {V E : Type*} [Finite V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} (hloop : ∀ e : E, ¬ (ends e).IsDiag)
    {ν : V → ℂ} {γ : E → C(unitInterval, ℂ)} (hD : IsGoodMultigraphDrawing ends ν γ)
    {P : Finset (Sym2 V)} (hmemP : ∀ e : E, ends e ∈ P)
    {m : ℕ} (sel : Sym2 V → Fin m → Option E)
    (hsel_ends : ∀ q i e, sel q i = some e → ends e = q)
    (idx : E → Fin m) (hidx_iff : ∀ (e : E) (i : Fin m), sel (ends e) i = some e ↔ i = idx e)
    (crossFinset : Finset (Sym2 E))
    (hcross : ∀ q, q ∈ crossFinset ↔ MultigraphEdgePairCrosses γ q)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (τ : P → Fin m) :
    p ^ 2 * ((Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) -
        3 * p * (Nat.card V : ℝ) ≤
      p ^ 4 * ((crossFinset.filter fun q : Sym2 E ↦
        ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) := by
  classical
  let H := selectedMultigraph ends P sel hsel_ends hloop τ
  have hedge_card : H.edgeSet.ncard =
      (Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e).card := by
    rw [← Set.ncard_coe_finset]
    have himg : H.edgeSet = ends ''
        ↑(Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e) := by
      ext q; induction q using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hq, e, he⟩ ↦ ⟨e, (hidx_iff e _).mp (by
        have hend := hsel_ends _ _ _ he; simpa [hend] using he), hsel_ends _ _ _ he⟩,
        fun ⟨e, he, hend⟩ ↦ ⟨hend ▸ hmemP e, e, by
          rw [← hidx_iff] at he; simpa [hend] using he⟩⟩
    have hinj : Set.InjOn ends
        ↑(Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      have h1 : sel (ends e₁) (τ ⟨ends e₁, hmemP e₁⟩) = some e₁ := (hidx_iff e₁ _).mpr he₁
      have h2 : sel (ends e₂) (τ ⟨ends e₂, hmemP e₂⟩) = some e₂ := (hidx_iff e₂ _).mpr he₂
      exact Option.some.inj ((show sel (ends e₂) (τ ⟨ends e₂, hmemP e₂⟩) = some e₁ by
        simpa [heq] using h1).symm.trans h2)
    rw [himg, hinj.ncard_image]
  have hlift_map : ∀ e : H.edgeSet, ∃ x : E, τ ⟨ends x, hmemP x⟩ = idx x ∧ ends x = e.1 := by
    rintro ⟨q, hq⟩; induction q using Sym2.ind with | _ u v =>
    obtain ⟨_, e, he⟩ := hq
    have hend : ends e = s(u, v) := hsel_ends _ _ _ he
    exact ⟨e, (hidx_iff e _).mp (by simpa [hend] using he), hend⟩
  let f : H.edgeSet → E := fun e ↦ (hlift_map e).choose
  have hf_ends : ∀ e : H.edgeSet, ends (f e) = e.1 := fun e ↦ (hlift_map e).choose_spec.2
  have hf_sel : ∀ e : H.edgeSet, τ ⟨ends (f e), hmemP (f e)⟩ = idx (f e) :=
    fun e ↦ (hlift_map e).choose_spec.1
  obtain ⟨γτ, hDτ, hsubτ⟩ := isGoodDrawing_of_isGoodMultigraphDrawing_lift hD f hf_ends
  have hcr_le : H.pairCrossingNumber ≤
      (crossFinset.filter fun q : Sym2 E ↦ ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card := by
    refine hDτ.pairCrossingNumber_le.trans ?_
    rw [pairCrossingCount_def, ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard hsubτ ((Set.toFinite _).image _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans
        (Set.ncard_le_ncard ?_ (Finset.finite_toSet _)))
    rintro q ⟨hqcross, hqrange⟩
    rw [Finset.mem_coe, Finset.mem_filter, hcross]
    exact ⟨hqcross, fun e he ↦ by obtain ⟨e', rfl⟩ := hqrange e he; exact hf_sel e'⟩
  have hbern := H.bernoulli_pairCrossingNumber_ineq hp₀ hp₁
  rw [hedge_card] at hbern
  exact hbern.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcr_le) (pow_nonneg hp₀ 4))

section SzekelyTheorems

variable {V E : Type*}

/-- **Bernoulli multigraph crossing inequality**: for every finite loopless multigraph
`(ends : E → Sym2 V)` with maximum edge multiplicity at most `m ≥ 1` and any `p ∈ [0, 1]`,
$(p^2 / m) |E| - 3 p |V| \le (p^4 / m^2) \, \mathrm{cr}(G)$. -/
theorem bernoulli_multigraphCrossingNumber_ineq [Finite V] [Finite E] {ends : E → Sym2 V}
    (hloop : ∀ e : E, ¬ (ends e).IsDiag) {m : ℕ} (hm₁ : 1 ≤ m)
    (hm : maxEdgeMultiplicity ends ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p ^ 2 / (m : ℝ) * (Nat.card E : ℝ) - 3 * p * (Nat.card V : ℝ) ≤
      p ^ 4 / (m : ℝ) ^ 2 * (multigraphCrossingNumber ends : ℝ) := by
  cases nonempty_fintype V; cases nonempty_fintype E; classical
  obtain ⟨ν, γ, hD, hcount⟩ := exists_isGoodMultigraphDrawing_crossingCount_eq hloop
  let P : Finset (Sym2 V) := (Set.finite_range ends).toFinset
  have hmemP : ∀ e : E, ends e ∈ P := fun e ↦ (Set.Finite.mem_toFinset _).mpr ⟨e, rfl⟩
  let fiber : Sym2 V → Finset E := fun q ↦ Finset.univ.filter fun e : E ↦ ends e = q
  have hfiber_card : ∀ q : Sym2 V, (fiber q).card ≤ m := by
    intro q
    have hq : (fiber q).card = edgeMultiplicity ends q := by
      rw [edgeMultiplicity, ← Set.ncard_coe_finset]
      congr 1; ext e; simp [fiber]
    exact hq ▸ (edgeMultiplicity_le_maxEdgeMultiplicity ends q).trans hm
  let φ : ∀ q : Sym2 V, Fin (fiber q).card ≃ ↥(fiber q) := fun q ↦ (fiber q).equivFin.symm
  let sel : Sym2 V → Fin m → Option E := fun q i ↦
    if hi : (i : ℕ) < (fiber q).card then some (φ q ⟨i, hi⟩).1 else none
  have hsel_ends : ∀ q i e, sel q i = some e → ends e = q := by
    intro q i e he
    dsimp only [sel] at he
    split_ifs at he with hi
    · cases he
      exact (Finset.mem_filter.mp (φ q ⟨i, hi⟩).2).2
  have hsel_unique : ∀ e : E, ∃! i : Fin m, sel (ends e) i = some e := by
    intro e
    have he_mem : e ∈ fiber (ends e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let j := (φ (ends e)).symm ⟨e, he_mem⟩
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 (hfiber_card (ends e))⟩, ?_, ?_⟩
    · dsimp only [sel]
      rw [dite_eq_left j.2]
      congr 1
      exact congrArg Subtype.val ((φ (ends e)).apply_symm_apply ⟨e, he_mem⟩)
    · intro i hi
      dsimp only [sel] at hi
      split_ifs at hi with hii
      · have heq := Option.some.inj hi
        have hinj : (⟨i.1, hii⟩ : Fin (fiber (ends e)).card) = j := by
          apply (φ (ends e)).injective
          apply Subtype.ext
          exact heq.trans (congrArg Subtype.val ((φ (ends e)).apply_symm_apply ⟨e, he_mem⟩)).symm
        exact Fin.ext (congrArg (Fin.val (n := (fiber (ends e)).card)) hinj)
  let idx : E → Fin m := fun e ↦ (hsel_unique e).choose
  have hidx_iff : ∀ (e : E) (i : Fin m), sel (ends e) i = some e ↔ i = idx e := fun e i ↦
    ⟨fun h ↦ (hsel_unique e).choose_spec.2 i h, fun h ↦ h ▸ (hsel_unique e).choose_spec.1⟩
  let crossFinset : Finset (Sym2 E) :=
    (Set.toFinite {q : Sym2 E | MultigraphEdgePairCrosses γ q}).toFinset
  have hcross : ∀ q, q ∈ crossFinset ↔ MultigraphEdgePairCrosses γ q :=
    fun q ↦ Set.Finite.mem_toFinset _
  have hcr_card : crossFinset.card = multigraphCrossingNumber ends :=
    (Set.ncard_coe_finset crossFinset).symm.trans
      ((congrArg Set.ncard (Set.Finite.coe_toFinset _)).trans hcount)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (P → Fin m)))
    (fun τ _ ↦ selectedMultigraph_bernoulli_ineq hloop hD hmemP sel hsel_ends idx hidx_iff
      crossFinset hcross hp₀ hp₁ τ)
  have hPcard : Fintype.card (P → Fin m) = m ^ P.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm₁
  have hmP_pos : (0 : ℝ) < (m : ℝ) ^ P.card := pow_pos hm_pos _
  have hedge_sum : ∑ τ : P → Fin m,
      p ^ 2 * ((Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) =
      (m : ℝ) ^ P.card * (p ^ 2 / (m : ℝ) * (Nat.card E : ℝ)) := by
    have hswap : (∑ τ : P → Fin m,
        ((Finset.univ.filter fun e : E ↦ τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ)) =
        ∑ e : E,
          ((Finset.univ.filter fun τ : P → Fin m ↦ τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hswap]
    have hterm : ∀ e : E,
        ((Finset.univ.filter fun τ : P → Fin m ↦ τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) =
        (m : ℝ) ^ P.card / (m : ℝ) := by
      intro e
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_subtype_fun_eq_single (⟨ends e, hmemP e⟩ : P) (idx e),
        Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨ends e, hmemP e⟩
      have hpow : m ^ P.card = m * m ^ (P.card - 1) := by
        cases hPc : P.card with
        | zero => omega
        | succ k => simp [pow_succ']
      have hcast : ((m : ℝ) ^ P.card) = (m : ℝ) * ((m ^ (P.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      rw [eq_div_iff hm_pos.ne', mul_comm, hcast]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hvert_sum : ∑ _τ : P → Fin m, (3 * p * (Nat.card V : ℝ)) =
      (m : ℝ) ^ P.card * (3 * p * (Nat.card V : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, hPcard, nsmul_eq_mul, Nat.cast_pow]
  have hcr_sum : ∑ τ : P → Fin m,
      p ^ 4 * ((crossFinset.filter fun q : Sym2 E ↦
        ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) =
      (m : ℝ) ^ P.card * (p ^ 4 / (m : ℝ) ^ 2 * (multigraphCrossingNumber ends : ℝ)) := by
    have hswap : (∑ τ : P → Fin m,
        ((crossFinset.filter fun q : Sym2 E ↦
          ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ)) =
        ∑ q ∈ crossFinset, ((Finset.univ.filter fun τ : P → Fin m ↦
          ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hswap]
    have hterm : ∀ q ∈ crossFinset,
        ((Finset.univ.filter fun τ : P → Fin m ↦
          ∀ e ∈ q, τ ⟨ends e, hmemP e⟩ = idx e).card : ℝ) =
        (m : ℝ) ^ P.card / (m : ℝ) ^ 2 := by
      intro q hq
      obtain ⟨e₁, e₂, rfl, hne12, hint⟩ := (hcross q).mp hq
      have hne_ends : ends e₁ ≠ ends e₂ :=
        hD.ends_ne_of_multigraphEdgePairCrosses ⟨e₁, e₂, rfl, hne12, hint⟩
      have hpne : (⟨ends e₁, hmemP e₁⟩ : P) ≠ ⟨ends e₂, hmemP e₂⟩ :=
        fun h ↦ hne_ends (congrArg Subtype.val h)
      have hfilt : (Finset.univ.filter fun τ : P → Fin m ↦
          ∀ e ∈ s(e₁, e₂), τ ⟨ends e, hmemP e⟩ = idx e) =
          (Finset.univ.filter fun τ : P → Fin m ↦
            τ ⟨ends e₁, hmemP e₁⟩ = idx e₁ ∧ τ ⟨ends e₂, hmemP e₂⟩ = idx e₂) := by
        ext τ; simp
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_subtype_fun_eq_pair hpne (idx e₁) (idx e₂),
        Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hP2 : 2 ≤ P.card := by
        have hsub : ({ends e₁, ends e₂} : Finset (Sym2 V)) ⊆ P := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmemP e₁
          · rw [Finset.mem_singleton.mp hx]; exact hmemP e₂
        simpa [Finset.card_pair hne_ends] using Finset.card_le_card hsub
      have hpow : m ^ P.card = m ^ 2 * m ^ (P.card - 2) := by
        rcases Nat.exists_eq_add_of_le' hP2 with ⟨k, hk⟩
        rw [hk, pow_add, mul_comm, Nat.add_sub_cancel]
      have hcast : ((m : ℝ) ^ P.card) = (m : ℝ) ^ 2 * ((m ^ (P.card - 2) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      rw [eq_div_iff (pow_ne_zero 2 hm_pos.ne'), mul_comm, hcast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcr_card]
    ring
  rw [Finset.sum_sub_distrib, hedge_sum, hvert_sum, hcr_sum, ← mul_sub] at hsum
  exact le_of_mul_le_mul_left hsum hmP_pos

/-- **Székely's Multigraph Crossing Lemma (integral cleared form)**: if
$|E(G)| \ge 4 m |V(G)|$ on a finite loopless multigraph with edge multiplicity at most `m ≥ 1`,
then $|E(G)|^3 \le 64 \, \mathrm{cr}(G) \, m \, |V(G)|^2$. -/
theorem ncard_pow_three_le_multigraphCrossingNumber [Finite V] [Finite E] {ends : E → Sym2 V}
    (hloop : ∀ e : E, ¬ (ends e).IsDiag) {m : ℕ} (hm₁ : 1 ≤ m)
    (hm : maxEdgeMultiplicity ends ≤ m) (h : 4 * m * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤ 64 * multigraphCrossingNumber ends * m * Nat.card V ^ 2 := by
  by_cases hn : Nat.card V = 0
  · cases nonempty_fintype V; cases nonempty_fintype E
    have : IsEmpty V := by rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn
    have : IsEmpty E := ⟨fun e ↦ by
      induction ends e using Sym2.ind with | _ u _ => exact isEmptyElim u⟩
    simp [Nat.card_eq_fintype_card]
  · have hn_pos : (0 : ℝ) < Nat.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm₁
    have he_ge : 4 * (m : ℝ) * (Nat.card V : ℝ) ≤ (Nat.card E : ℝ) := by exact_mod_cast h
    have he_pos : (0 : ℝ) < Nat.card E := by
      have h4pos : (0 : ℝ) < 4 * (m : ℝ) * (Nat.card V : ℝ) := by positivity
      linarith
    let p : ℝ := 4 * (m : ℝ) * (Nat.card V : ℝ) / (Nat.card E : ℝ)
    have hp_mul : p * (Nat.card E : ℝ) = 4 * (m : ℝ) * (Nat.card V : ℝ) :=
      div_mul_cancel₀ _ he_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right
      (bernoulli_multigraphCrossingNumber_ineq hloop hm₁ hm (by positivity)
        ((div_le_one he_pos).mpr he_ge))
      (mul_nonneg (sq_nonneg (m : ℝ)) (pow_nonneg he_pos.le 4))
    have hpoly : 4 * (m : ℝ) ^ 3 * (Nat.card V : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 3 ≤
        4 * (m : ℝ) ^ 3 * (Nat.card V : ℝ) ^ 2 *
          (64 * (multigraphCrossingNumber ends : ℝ) * (m : ℝ) * (Nat.card V : ℝ) ^ 2) := by
      calc 4 * (m : ℝ) ^ 3 * (Nat.card V : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 3 =
            (m : ℝ) * (4 * (m : ℝ) * (Nat.card V : ℝ)) ^ 2 * (Nat.card E : ℝ) ^ 3 -
              3 * (m : ℝ) ^ 2 * (4 * (m : ℝ) * (Nat.card V : ℝ)) * (Nat.card V : ℝ) *
                (Nat.card E : ℝ) ^ 3 := by ring
        _ = (p ^ 2 / (m : ℝ) * (Nat.card E : ℝ) - 3 * p * (Nat.card V : ℝ)) *
              ((m : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 4) := by
            rw [← hp_mul]; field_simp
        _ ≤ p ^ 4 / (m : ℝ) ^ 2 * (multigraphCrossingNumber ends : ℝ) *
              ((m : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 4) := hmul
        _ = (p * (Nat.card E : ℝ)) ^ 4 * (multigraphCrossingNumber ends : ℝ) := by
            field_simp
        _ = 4 * (m : ℝ) ^ 3 * (Nat.card V : ℝ) ^ 2 *
              (64 * (multigraphCrossingNumber ends : ℝ) * (m : ℝ) * (Nat.card V : ℝ) ^ 2) := by
            rw [hp_mul]; ring
    have hreal : (Nat.card E : ℝ) ^ 3 ≤
        64 * (multigraphCrossingNumber ends : ℝ) * (m : ℝ) * (Nat.card V : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hpoly (by positivity)
    exact_mod_cast hreal

/-- **Székely's Multigraph Crossing Lemma (integral cleared form at `maxEdgeMultiplicity`)**:
if $|E(G)| \ge 4 \, m(G) \, |V(G)|$ on a finite loopless multigraph, then
$|E(G)|^3 \le 64 \, \mathrm{cr}(G) \, m(G) \, |V(G)|^2$. -/
theorem ncard_pow_three_le_multigraphCrossingNumber_maxEdgeMultiplicity [Finite V] [Finite E]
    {ends : E → Sym2 V} (hloop : ∀ e : E, ¬ (ends e).IsDiag)
    (h : 4 * maxEdgeMultiplicity ends * Nat.card V ≤ Nat.card E) :
    Nat.card E ^ 3 ≤
      64 * multigraphCrossingNumber ends * maxEdgeMultiplicity ends * Nat.card V ^ 2 := by
  by_cases hm0 : maxEdgeMultiplicity ends = 0
  · have : IsEmpty E := isEmpty_of_maxEdgeMultiplicity_eq_zero hm0
    simp
  · exact ncard_pow_three_le_multigraphCrossingNumber hloop (Nat.pos_of_ne_zero hm0) le_rfl h

/-- **Székely's Multigraph Crossing Lemma (fractional form for `|E| ≥ 4 m |V|`)**:
$\frac{1}{64} |E(G)|^3 / (m |V(G)|^2) \le \mathrm{cr}(G)$ when $m \ge 1$ bounds edge
multiplicity and $|V(G)| > 0$. -/
theorem div_le_multigraphCrossingNumber [Finite V] [Finite E] {ends : E → Sym2 V}
    (hloop : ∀ e : E, ¬ (ends e).IsDiag) {m : ℕ} (hm₁ : 1 ≤ m)
    (hm : maxEdgeMultiplicity ends ≤ m) (h : 4 * m * Nat.card V ≤ Nat.card E)
    (hn : 0 < Nat.card V) :
    (1 / 64 : ℝ) * (Nat.card E : ℝ) ^ 3 / ((m : ℝ) * (Nat.card V : ℝ) ^ 2) ≤
      (multigraphCrossingNumber ends : ℝ) := by
  have hdenom : 0 < (m : ℝ) * (Nat.card V : ℝ) ^ 2 := by
    exact mul_pos (Nat.cast_pos.mpr hm₁) (pow_pos (Nat.cast_pos.mpr hn) 2)
  rw [div_le_iff₀ hdenom]
  have hreal : (Nat.card E : ℝ) ^ 3 ≤
      64 * (multigraphCrossingNumber ends : ℝ) * (m : ℝ) * (Nat.card V : ℝ) ^ 2 := by
    exact_mod_cast ncard_pow_three_le_multigraphCrossingNumber hloop hm₁ hm h
  linarith

/-- **Székely's Multigraph Crossing Lemma (`|E| > 5 m |V|` form)**: if a finite loopless
multigraph has edge multiplicity at most `m` and satisfies $|E(G)| > 5 m |V(G)|$, then
$\frac{1}{64} |E(G)|^3 / (m |V(G)|^2) \le \mathrm{cr}(G)$. -/
theorem div_le_multigraphCrossingNumber_of_gt_five_mul [Finite V] [Finite E]
    {ends : E → Sym2 V} (hloop : ∀ e : E, ¬ (ends e).IsDiag) {m : ℕ}
    (hm : maxEdgeMultiplicity ends ≤ m) (h : 5 * m * Nat.card V < Nat.card E) :
    (1 / 64 : ℝ) * (Nat.card E : ℝ) ^ 3 / ((m : ℝ) * (Nat.card V : ℝ) ^ 2) ≤
      (multigraphCrossingNumber ends : ℝ) := by
  have he_pos : 0 < Nat.card E := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hne_E : Nonempty E := (Nat.card_pos_iff.mp he_pos).1
  have hm₁ : 1 ≤ m := (@maxEdgeMultiplicity_pos_of_nonempty _ _ _ hne_E ends).trans_le hm
  have hn : 0 < Nat.card V := by
    by_contra h0
    have hn0 : Nat.card V = 0 := by omega
    cases nonempty_fintype V; cases nonempty_fintype E
    have : IsEmpty V := by rwa [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hn0
    have e0 : E := Classical.arbitrary E
    induction ends e0 using Sym2.ind with | _ u _ => exact isEmptyElim u
  have h4 : 4 * m * Nat.card V ≤ Nat.card E := by nlinarith
  exact div_le_multigraphCrossingNumber hloop hm₁ hm h4 hn

/-- **Székely's Multigraph Crossing Lemma**: if a finite loopless multigraph satisfies
$|E(G)| > 5 \, m(G) \, |V(G)|$ where $m(G)$ is its maximum edge multiplicity, then
$\frac{1}{64} |E(G)|^3 / (m(G) |V(G)|^2) \le \mathrm{cr}(G)$. -/
theorem div_le_multigraphCrossingNumber_maxEdgeMultiplicity [Finite V] [Finite E]
    {ends : E → Sym2 V} (hloop : ∀ e : E, ¬ (ends e).IsDiag)
    (h : 5 * maxEdgeMultiplicity ends * Nat.card V < Nat.card E) :
    (1 / 64 : ℝ) * (Nat.card E : ℝ) ^ 3 /
        ((maxEdgeMultiplicity ends : ℝ) * (Nat.card V : ℝ) ^ 2) ≤
      (multigraphCrossingNumber ends : ℝ) :=
  div_le_multigraphCrossingNumber_of_gt_five_mul hloop le_rfl h

/-- Non-vacuity check for Székely's multigraph crossing lemma: doubling every edge of $K_{12}$
produces a loopless multigraph with $v = 12$, $m = 2$, $e = 132 > 5 \cdot 2 \cdot 12 = 120$, and
multigraph crossing number at least `125`. -/
theorem exists_nontrivial_szekely_multigraph_bound :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (ends : E → Sym2 V),
      (∀ e : E, ¬ (ends e).IsDiag) ∧
        maxEdgeMultiplicity ends = 2 ∧
        5 * maxEdgeMultiplicity ends * Nat.card V < Nat.card E ∧
        125 ≤ multigraphCrossingNumber ends := by
  let V := Fin 12
  let E := (completeGraph (Fin 12)).edgeSet × Fin 2
  let ends : E → Sym2 V := fun e ↦ e.1.1
  have hloop : ∀ e : E, ¬ (ends e).IsDiag :=
    fun e ↦ (completeGraph (Fin 12)).not_isDiag_of_mem_edgeSet e.1.2
  have he_card : Nat.card E = 132 := by
    have hK12 : Nat.card (completeGraph (Fin 12)).edgeSet = 66 := by
      rw [Nat.card_coe_set_eq,
        show (completeGraph (Fin 12)).edgeSet = (⊤ : SimpleGraph (Fin 12)).edgeSet from rfl,
        ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
      decide
    rw [Nat.card_prod, hK12, Nat.card_fin]
  have hmult : ∀ p ∈ (completeGraph (Fin 12)).edgeSet, edgeMultiplicity ends p = 2 := by
    intro p hp
    have hset : {e : E | ends e = p} = (fun i : Fin 2 ↦ (⟨p, hp⟩, i)) '' Set.univ := by
      ext ⟨⟨q, hq⟩, i⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, ends]
      exact ⟨fun heq ↦ ⟨i, Prod.ext (Subtype.ext heq.symm) rfl⟩,
        fun ⟨j, hj⟩ ↦ (congrArg Subtype.val (congrArg Prod.fst hj)).symm⟩
    rw [edgeMultiplicity, hset, Set.ncard_image_of_injective _
      (fun _ _ h ↦ congrArg Prod.snd h), Set.ncard_univ, Nat.card_fin]
  have hm : maxEdgeMultiplicity ends = 2 := by
    apply le_antisymm
    · rw [maxEdgeMultiplicity_le_iff]
      intro p
      by_cases hp : p ∈ (completeGraph (Fin 12)).edgeSet
      · exact (hmult p hp).le
      · rw [edgeMultiplicity_eq_zero_of_notMem_range]
        · exact Nat.zero_le 2
        · rintro ⟨⟨⟨q, hq⟩, _⟩, rfl⟩; exact hp hq
    · have hp0 : s((0 : Fin 12), 1) ∈ (completeGraph (Fin 12)).edgeSet := by decide
      exact (hmult s((0 : Fin 12), 1) hp0) ▸ edgeMultiplicity_le_maxEdgeMultiplicity ends _
  have h5 : 5 * maxEdgeMultiplicity ends * Nat.card V < Nat.card E := by
    rw [hm, he_card, Nat.card_fin]
    decide
  have hcr := div_le_multigraphCrossingNumber_maxEdgeMultiplicity hloop h5
  rw [hm, he_card, Nat.card_fin] at hcr
  have hcr_nat : 125 ≤ multigraphCrossingNumber ends := by
    have hlt : (124 : ℝ) < (multigraphCrossingNumber ends : ℝ) := by norm_num at hcr; linarith
    have : 124 < multigraphCrossingNumber ends := by exact_mod_cast hlt
    omega
  exact ⟨V, E, inferInstance, inferInstance, ends, hloop, hm, h5, hcr_nat⟩

end SzekelyTheorems

end SzekelyCrossingLemma

end Papers.arxiv_2409_09683
