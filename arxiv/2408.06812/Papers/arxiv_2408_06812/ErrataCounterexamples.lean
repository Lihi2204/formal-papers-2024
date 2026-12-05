module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06812.Defs
public import Papers.arxiv_2408_06812.ModPDefs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for *Three Applications of Coverings to Difference Patterns*

Genuine-carrier counterexamples witnessing five compiled source discrepancies in
`arXiv:2408.06812`:

1. `cylinder_lift_square_diff_counterexample`: the cylinder lift of any nonempty family of simple
   graphs on `Fin n` (`1 ≤ n`) into `𝒫([n]²)` always contains a square difference pair `(A, B)`
   with `projGraph A = projGraph B`, obtained by adding the diagonal singleton `{(0, 0)}`.
2. `cylinder_lift_hypergraph_counterexample`: for `1 ≤ s`, `1 ≤ n`, and `∀ i, 2 ≤ d i`, the
   cylinder lift of any nonempty family of multi-degree uniform hypergraphs on `Fin n` into
   `𝒫([n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ})` always contains a polynomial difference pair `(A, B)` with
   `projMultiHypergraph A = projMultiHypergraph B`, obtained by adding `multiDegPower {0}`.
3. `not_equalDegreePolyDiffLiteralStmt`: refutation of the literal quantifier order in
   `EqualDegreePolyDiffLiteralStmt`, where `N` depends on `d` and `δ` independently of `s`.
4. `prop_three_properties_case2_bound_counterexample`: when `|Y| ≤ (3 / 8) n` and
   `t * m * p ≤ |Y|`, the claimed bound `t ≥ n / (p * m) - 2` fails strictly whenever
   `16 * p * m < 5 * n`.
5. `thm_corollary_distance_two_proof_card_counterexample`: for `m = 1` and `δ = 1 / 4`, the three
   families used directly in the proof of the distance-2 corollary all have cardinality strictly
   less than `4 * δ⁻¹ = 16`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### 1. Cylinder lift from simple graphs to `𝒫([n]²)` -/

section GraphCylinderLift

/-- The simple graph on `Fin n` extracted from the strictly upper-triangular pairs
`{(x, y) : x < y}` of `A ⊆ [n]²`. -/
def projGraph {n : ℕ} (A : Finset (Fin 2 → Fin n)) : SimpleGraph (Fin n) where
  Adj x y :=
    (x < y ∧ (fun k : Fin 2 ↦ if k = 0 then x else y) ∈ A) ∨
    (y < x ∧ (fun k : Fin 2 ↦ if k = 0 then y else x) ∈ A)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl x hlt⟩

/-- Adjacency characterization for `projGraph`. -/
@[simp]
lemma projGraph_adj {n : ℕ} (A : Finset (Fin 2 → Fin n)) (x y : Fin n) :
    (projGraph A).Adj x y ↔
      (x < y ∧ (fun k : Fin 2 ↦ if k = 0 then x else y) ∈ A) ∨
      (y < x ∧ (fun k : Fin 2 ↦ if k = 0 then y else x) ∈ A) := by
  rfl

/-- The cylinder lift `{A ⊆ [n]² : projGraph A ∈ 𝒢}` of a family of simple graphs `𝒢`. -/
noncomputable def cylinderLiftGraph {n : ℕ} (𝒢 : Finset (SimpleGraph (Fin n))) :
    Finset (Finset (Fin 2 → Fin n)) := by
  classical
  exact Finset.univ.filter fun A ↦ projGraph A ∈ 𝒢

/-- Membership characterization for `cylinderLiftGraph`. -/
@[simp]
lemma mem_cylinderLiftGraph {n : ℕ} (𝒢 : Finset (SimpleGraph (Fin n)))
    (A : Finset (Fin 2 → Fin n)) :
    A ∈ cylinderLiftGraph 𝒢 ↔ projGraph A ∈ 𝒢 := by
  classical
  simp [cylinderLiftGraph]

/-- For every `n ≥ 1` and every nonempty family `𝒢` of simple graphs on `Fin n`, the cylinder lift
`𝒜 = {A ⊆ [n]² : projGraph A ∈ 𝒢}` contains a square difference pair `(A, B)` whose projections
coincide (`projGraph A = projGraph B`). Consequently, a square difference pair in `𝒜` does not
automatically restrict to a pair of distinct graphs in `𝒢`. -/
theorem cylinder_lift_square_diff_counterexample {n : ℕ} (hn : 1 ≤ n)
    (𝒢 : Finset (SimpleGraph (Fin n))) (h𝒢 : 𝒢.Nonempty) :
    let 𝒜 := cylinderLiftGraph 𝒢
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
      (∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin 2 ↦ S)) ∧
      projGraph A = projGraph B := by
  classical
  rcases h𝒢 with ⟨G, hG⟩
  let A : Finset (Fin 2 → Fin n) :=
    Finset.univ.filter fun u ↦ u 0 < u 1 ∧ G.Adj (u 0) (u 1)
  let v0 : Fin n := ⟨0, hn⟩
  let d0 : Fin 2 → Fin n := fun _ ↦ v0
  let B : Finset (Fin 2 → Fin n) := insert d0 A
  have hprojA : projGraph A = G := by
    ext x y
    rw [projGraph_adj]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hnot : ¬ (y < x) := not_lt_of_gt hxy
      simp [A, hxy, hnot]
    · simp
    · have hnot : ¬ (x < y) := not_lt_of_gt hyx
      simp [A, hyx, hnot, G.adj_comm]
  have hd0_not_mem : d0 ∉ A := by
    simp [A, d0]
  have hne_pair_d0 : ∀ x y : Fin n, x < y → (fun k : Fin 2 ↦ if k = 0 then x else y) ≠ d0 := by
    intro x y hxy hEq
    have h0 : x = v0 := congrFun hEq 0
    have h1 : y = v0 := congrFun hEq 1
    rw [h0, h1] at hxy
    exact lt_irrefl v0 hxy
  have hprojB : projGraph B = projGraph A := by
    ext x y
    simp only [projGraph_adj, B, Finset.mem_insert]
    constructor
    · rintro (⟨hxy, hEq | hmem⟩ | ⟨hyx, hEq | hmem⟩)
      · exact absurd hEq (hne_pair_d0 x y hxy)
      · exact Or.inl ⟨hxy, hmem⟩
      · exact absurd hEq (hne_pair_d0 y x hyx)
      · exact Or.inr ⟨hyx, hmem⟩
    · rintro (⟨hxy, hmem⟩ | ⟨hyx, hmem⟩)
      · exact Or.inl ⟨hxy, Or.inr hmem⟩
      · exact Or.inr ⟨hyx, Or.inr hmem⟩
  refine ⟨A, ?_, B, ?_, ?_, Finset.subset_insert d0 A, ⟨{v0}, ?_⟩, hprojB.symm⟩
  · rw [mem_cylinderLiftGraph, hprojA]
    exact hG
  · rw [mem_cylinderLiftGraph, hprojB, hprojA]
    exact hG
  · intro hAB
    exact hd0_not_mem (hAB ▸ Finset.mem_insert_self d0 A)
  · ext u
    simp only [B, Finset.mem_sdiff, Finset.mem_insert, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | huA, huNotA⟩
      · intro _
        rfl
      · exact absurd huA huNotA
    · intro hu
      have hEq : u = d0 := funext hu
      exact ⟨Or.inl hEq, hEq ▸ hd0_not_mem⟩

end GraphCylinderLift

/-! ### 2. Cylinder lift from multi-degree uniform hypergraphs -/

section HypergraphCylinderLift

/-- The multi-degree uniform hypergraph extracted from the strictly increasing tuples of
`A ⊆ [n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ}`. -/
noncomputable def projMultiHypergraph {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (A : Finset (MultiDegTuple s d n)) : MultiUniformHypergraph s d n :=
  fun i ↦
    { edges := by
        classical
        exact (Finset.univ.powersetCard (d i)).filter fun e ↦
          ∃ u : Fin (d i) → Fin n, StrictMono u ∧ Finset.univ.image u = e ∧
            (⟨i, u⟩ : MultiDegTuple s d n) ∈ A
      edge_card := fun e he ↦ by
        classical
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

/-- Membership characterization for edges of `projMultiHypergraph`. -/
@[simp]
lemma mem_projMultiHypergraph_edges {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (A : Finset (MultiDegTuple s d n)) (i : Fin s) (e : Finset (Fin n)) :
    e ∈ (projMultiHypergraph A i).edges ↔
      ∃ u : Fin (d i) → Fin n, StrictMono u ∧ Finset.univ.image u = e ∧
        (⟨i, u⟩ : MultiDegTuple s d n) ∈ A := by
  classical
  simp only [projMultiHypergraph, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, and_iff_right_iff_imp]
  rintro ⟨u, huMono, rfl, _⟩
  rw [Finset.card_image_of_injective _ huMono.injective, Finset.card_univ, Fintype.card_fin]

private lemma image_orderEmbOfFin {n k : ℕ} (e : Finset (Fin n)) (he : e.card = k) :
    Finset.univ.image (fun j : Fin k ↦ e.orderEmbOfFin he j) = e := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.orderEmbOfFin_mem e he j
  · intro hx
    have hrange : Set.range (e.orderEmbOfFin he) = (e : Set (Fin n)) :=
      Finset.range_orderEmbOfFin e he
    have hx' : x ∈ Set.range (e.orderEmbOfFin he) := by
      rw [hrange]
      exact hx
    exact hx'

/-- For a `d i`-element subset `e ⊆ Fin n`, membership in `(projMultiHypergraph A i).edges` is
equivalent to membership of its unique strictly increasing enumeration `e.orderEmbOfFin he` in
`A`. -/
lemma mem_projMultiHypergraph_edges_iff_orderEmbOfFin {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (A : Finset (MultiDegTuple s d n)) (i : Fin s) {e : Finset (Fin n)} (he : e.card = d i) :
    e ∈ (projMultiHypergraph A i).edges ↔
      (⟨i, fun k ↦ e.orderEmbOfFin he k⟩ : MultiDegTuple s d n) ∈ A := by
  rw [mem_projMultiHypergraph_edges]
  constructor
  · rintro ⟨u, huMono, huImg, huA⟩
    have hEq : u = fun k ↦ e.orderEmbOfFin he k :=
      Finset.orderEmbOfFin_unique he (fun k ↦ by
        rw [← huImg]
        exact Finset.mem_image_of_mem u (Finset.mem_univ k)) huMono
    exact hEq ▸ huA
  · intro hA
    exact ⟨fun k ↦ e.orderEmbOfFin he k, (e.orderEmbOfFin he).strictMono,
      image_orderEmbOfFin e he, hA⟩

/-- The cylinder lift `{A : projMultiHypergraph A ∈ 𝒢}` of a family of multi-degree uniform
hypergraphs `𝒢`. -/
noncomputable def cylinderLiftMultiHypergraph {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (𝒢 : Finset (MultiUniformHypergraph s d n)) : Finset (Finset (MultiDegTuple s d n)) := by
  classical
  exact Finset.univ.filter fun A ↦ projMultiHypergraph A ∈ 𝒢

/-- Membership characterization for `cylinderLiftMultiHypergraph`. -/
@[simp]
lemma mem_cylinderLiftMultiHypergraph {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (𝒢 : Finset (MultiUniformHypergraph s d n)) (A : Finset (MultiDegTuple s d n)) :
    A ∈ cylinderLiftMultiHypergraph 𝒢 ↔ projMultiHypergraph A ∈ 𝒢 := by
  classical
  simp [cylinderLiftMultiHypergraph]

private lemma not_strictMono_of_mem_multiDegPower_singleton {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hd : ∀ i, 2 ≤ d i) (v0 : Fin n) {i : Fin s} {u : Fin (d i) → Fin n}
    (hu : StrictMono u) (hmem : (⟨i, u⟩ : MultiDegTuple s d n) ∈ multiDegPower ({v0} : Finset _)) :
    False := by
  rw [mem_multiDegPower] at hmem
  have hdi : 2 ≤ d i := hd i
  let k0 : Fin (d i) := ⟨0, by omega⟩
  let k1 : Fin (d i) := ⟨1, by omega⟩
  have hlt : k0 < k1 := Fin.mk_lt_mk.mpr (by omega)
  have hu0 : u k0 = v0 := Finset.mem_singleton.mp (hmem k0)
  have hu1 : u k1 = v0 := Finset.mem_singleton.mp (hmem k1)
  have hlt' : u k0 < u k1 := hu hlt
  rw [hu0, hu1] at hlt'
  exact lt_irrefl v0 hlt'

/-- For every `s ≥ 1`, `n ≥ 1`, degrees `d : Fin s → ℕ` with `∀ i, 2 ≤ d i`, and every nonempty
family `𝒢` of multi-degree uniform hypergraphs on `Fin n`, the cylinder lift
`𝒜 = {A : projMultiHypergraph A ∈ 𝒢}` contains a polynomial difference pair `(A, B)` whose
projections coincide (`projMultiHypergraph A = projMultiHypergraph B`). -/
theorem cylinder_lift_hypergraph_counterexample {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    {d : Fin s → ℕ} (hd : ∀ i, 2 ≤ d i) (𝒢 : Finset (MultiUniformHypergraph s d n))
    (h𝒢 : 𝒢.Nonempty) :
    let 𝒜 := cylinderLiftMultiHypergraph 𝒢
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
      (∃ S : Finset (Fin n), B \ A = multiDegPower S) ∧
      projMultiHypergraph A = projMultiHypergraph B := by
  classical
  rcases h𝒢 with ⟨G, hG⟩
  let A : Finset (MultiDegTuple s d n) :=
    Finset.univ.filter fun p ↦ StrictMono p.2 ∧ Finset.univ.image p.2 ∈ (G p.1).edges
  let v0 : Fin n := ⟨0, hn⟩
  let diag : Finset (MultiDegTuple s d n) := multiDegPower (d := d) ({v0} : Finset (Fin n))
  let B : Finset (MultiDegTuple s d n) := A ∪ diag
  have hprojA : projMultiHypergraph A = G := by
    funext i
    apply TauCeti.UniformHypergraph.ext
    ext e
    rw [mem_projMultiHypergraph_edges]
    constructor
    · rintro ⟨u, _, rfl, huA⟩
      exact (Finset.mem_filter.mp huA).2.2
    · intro he
      have hcard : e.card = d i := (G i).edge_card e he
      have himg := image_orderEmbOfFin e hcard
      refine ⟨fun k ↦ e.orderEmbOfFin hcard k, (e.orderEmbOfFin hcard).strictMono, himg, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (e.orderEmbOfFin hcard).strictMono, himg.symm ▸ he⟩
  have hdisj : Disjoint A diag := by
    rw [Finset.disjoint_left]
    intro p hpA hpDiag
    exact not_strictMono_of_mem_multiDegPower_singleton hd v0
      (Finset.mem_filter.mp hpA).2.1 hpDiag
  have hprojB : projMultiHypergraph B = projMultiHypergraph A := by
    funext i
    apply TauCeti.UniformHypergraph.ext
    ext e
    simp only [mem_projMultiHypergraph_edges, B, Finset.mem_union]
    constructor
    · rintro ⟨u, huMono, huImg, huA | huDiag⟩
      · exact ⟨u, huMono, huImg, huA⟩
      · exact absurd huDiag (fun h ↦ not_strictMono_of_mem_multiDegPower_singleton hd v0 huMono h)
    · rintro ⟨u, huMono, huImg, huA⟩
      exact ⟨u, huMono, huImg, Or.inl huA⟩
  have hdiag_nonempty : diag.Nonempty := by
    rw [multiDegPower_nonempty_iff hs (fun i ↦ by have := hd i; omega)]
    exact Finset.singleton_nonempty v0
  have hBA : B \ A = diag := Finset.union_sdiff_cancel_left hdisj
  refine ⟨A, ?_, B, ?_, ?_, Finset.subset_union_left, ⟨{v0}, hBA⟩, hprojB.symm⟩
  · rw [mem_cylinderLiftMultiHypergraph, hprojA]
    exact hG
  · rw [mem_cylinderLiftMultiHypergraph, hprojB, hprojA]
    exact hG
  · intro hAB
    rw [hAB, Finset.sdiff_self] at hBA
    exact Finset.Nonempty.ne_empty hdiag_nonempty hBA.symm

end HypergraphCylinderLift

/-! ### 3. Refutation of the literal quantifier order in `EqualDegreePolyDiffLiteralStmt` -/

section EqualDegreeLiteral

private lemma card_multiDegTuple_one (s n : ℕ) :
    Fintype.card (MultiDegTuple s (fun _ : Fin s ↦ 1) n) = s * n := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, pow_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_fiber_missing_coord (s n : ℕ) (x : Fin n) :
    2 ^ s *
      (Finset.univ.filter fun A : Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n) ↦
        ∀ i : Fin s, (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ A).card =
      2 ^ (s * n) := by
  let col : Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n) :=
    Finset.univ.image fun i : Fin s ↦ (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n)
  have hcol_card : col.card = s := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hEq
      exact congrArg Sigma.fst hEq
  have hfilter_eq :
      (Finset.univ.filter fun A : Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n) ↦
        ∀ i : Fin s, (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ A) =
      colᶜ.powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_compl, col, Finset.mem_image]
    constructor
    · intro hA p hpA
      rintro ⟨i, rfl⟩
      exact hA i hpA
    · intro hA i hiA
      exact hA hiA ⟨i, rfl⟩
  rw [hfilter_eq, Finset.card_powerset, ← pow_add]
  congr 1
  have hsum : col.card + colᶜ.card = Fintype.card (MultiDegTuple s (fun _ : Fin s ↦ 1) n) :=
    Finset.card_add_card_compl col
  rw [hcol_card, card_multiDegTuple_one] at hsum
  exact hsum

/-- Refutation of `EqualDegreePolyDiffLiteralStmt`: the threshold `N` cannot be chosen
independently of the number of copies `s`. For `d = 1`, `δ = 1 / 2`, any `n ≥ 1`, and `s = n + 1`,
the family `𝒜` of sets covering every coordinate `x ∈ Fin n` in at least one copy has density at
least `1 / 2` (by a union bound over `x ∈ Fin n`) yet contains no polynomial difference pair. -/
theorem not_equalDegreePolyDiffLiteralStmt : ¬ EqualDegreePolyDiffLiteralStmt := by
  intro h
  rw [equalDegreePolyDiffLiteralStmt_def] at h
  rcases h 1 (le_refl 1) (1 / 2) (by norm_num) with ⟨N, hN⟩
  let n : ℕ := max N 1
  have hnN : N ≤ n := le_max_left N 1
  let s : ℕ := n + 1
  have hs : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le n)
  let 𝒜 : Finset (Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n)) :=
    Finset.univ.filter fun A ↦
      ∀ x : Fin n, ∃ i : Fin s, (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∈ A
  have hdensity :
      (1 / 2 : ℝ) * (Fintype.card (Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n)) : ℝ) ≤
        (𝒜.card : ℝ) := by
    let bad : Fin n → Finset (Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n)) := fun x ↦
      Finset.univ.filter fun A ↦
        ∀ i : Fin s, (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∉ A
    have hsub : 𝒜ᶜ ⊆ Finset.univ.biUnion bad := by
      intro A hA
      simp only [𝒜, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      push Not at hA
      rcases hA with ⟨x, hx⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ A, hx⟩⟩
    have hcompl_le : 𝒜ᶜ.card ≤ ∑ x : Fin n, (bad x).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hmul_compl : 2 ^ s * 𝒜ᶜ.card ≤ n * 2 ^ (s * n) := by
      calc 2 ^ s * 𝒜ᶜ.card
          ≤ 2 ^ s * ∑ x : Fin n, (bad x).card := Nat.mul_le_mul_left _ hcompl_le
        _ = ∑ x : Fin n, 2 ^ s * (bad x).card := Finset.mul_sum _ _ _
        _ = ∑ _x : Fin n, 2 ^ (s * n) := by
            refine Finset.sum_congr rfl fun x _ ↦ card_fiber_missing_coord s n x
        _ = n * 2 ^ (s * n) := by simp
    have h2n_le : 2 * n ≤ 2 ^ s := by
      have hlt : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      change 2 * n ≤ 2 ^ (n + 1)
      rw [pow_succ]
      omega
    have htwo_compl : 2 * 𝒜ᶜ.card ≤ 2 ^ (s * n) := by
      have hstep : 2 ^ s * (2 * 𝒜ᶜ.card) ≤ 2 ^ s * 2 ^ (s * n) := by
        calc 2 ^ s * (2 * 𝒜ᶜ.card)
            = 2 * (2 ^ s * 𝒜ᶜ.card) := by ring
          _ ≤ 2 * (n * 2 ^ (s * n)) := Nat.mul_le_mul_left 2 hmul_compl
          _ = (2 * n) * 2 ^ (s * n) := by ring
          _ ≤ 2 ^ s * 2 ^ (s * n) := Nat.mul_le_mul_right _ h2n_le
      exact Nat.le_of_mul_le_mul_left hstep (pow_pos (by norm_num) s)
    have htot : Fintype.card (Finset (MultiDegTuple s (fun _ : Fin s ↦ 1) n)) = 2 ^ (s * n) := by
      rw [Fintype.card_finset, card_multiDegTuple_one]
    have hsum : 𝒜.card + 𝒜ᶜ.card = 2 ^ (s * n) := by
      rw [Finset.card_add_card_compl, htot]
    have hnat : 2 ^ (s * n) ≤ 2 * 𝒜.card := by omega
    rw [htot]
    have hreal : ((2 ^ (s * n) : ℕ) : ℝ) ≤ (2 * 𝒜.card : ℕ) := Nat.cast_le.mpr hnat
    push_cast at hreal ⊢
    linarith
  rcases hN n hnN s hs 𝒜 hdensity with ⟨A, hA, B, _, hne, hsub, S, hdiff⟩
  have hS : S.Nonempty :=
    nonempty_of_ne_of_subset_of_sdiff_eq_multiDegPower hs (fun _ ↦ le_refl 1) hne hsub hdiff
  rcases hS with ⟨x, hxS⟩
  have hA_cov : ∀ y : Fin n, ∃ i : Fin s, (⟨i, fun _ ↦ y⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∈ A :=
    (Finset.mem_filter.mp hA).2
  rcases hA_cov x with ⟨i, hiA⟩
  have hiPow : (⟨i, fun _ ↦ x⟩ : MultiDegTuple s (fun _ ↦ 1) n) ∈
      multiDegPower (d := fun _ : Fin s ↦ 1) S := by
    rw [mem_multiDegPower]
    intro _
    exact hxS
  rw [← hdiff, Finset.mem_sdiff] at hiPow
  exact hiPow.2 hiA

end EqualDegreeLiteral

/-! ### 4. Block-count upper bound in Case 2 of Proposition 3.4 -/

section CaseTwoBound

/-- In Case 2 of the block-partition construction, packing `t * m` disjoint blocks of size `p`
inside a subset `Y ⊆ Fin n` with `|Y| ≤ (3 / 8) n` forces `t < n / (p * m) - 2` whenever
`16 * p * m < 5 * n`, contradicting the claimed lower bound `t ≥ n / (p * m) - 2`. -/
theorem prop_three_properties_case2_bound_counterexample {p m n t : ℕ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) (hn : 16 * p * m < 5 * n)
    (Y : Finset (Fin n)) (hY : (Y.card : ℝ) ≤ (3 / 8 : ℝ) * (n : ℝ))
    (ht : t * m * p ≤ Y.card) :
    (t : ℝ) < (n : ℝ) / ((p : ℝ) * (m : ℝ)) - 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpm_pos : (0 : ℝ) < (p : ℝ) * (m : ℝ) := mul_pos hp_pos hm_pos
  have ht_real : (t : ℝ) * ((p : ℝ) * (m : ℝ)) ≤ (Y.card : ℝ) := by
    have hcast : ((t * m * p : ℕ) : ℝ) ≤ (Y.card : ℝ) := Nat.cast_le.mpr ht
    push_cast at hcast
    linarith
  have hn_real : 16 * ((p : ℝ) * (m : ℝ)) < 5 * (n : ℝ) := by
    have hcast : ((16 * p * m : ℕ) : ℝ) < ((5 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hn
    push_cast at hcast
    linarith
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hpm_pos]
  linarith

end CaseTwoBound

/-! ### 5. Cardinality threshold in the proof of the distance-2 corollary -/

section DistanceTwoCard

/-- For `m = 1` and `δ = 1 / 4`, all three families used directly in the proof of the distance-2
corollary (`𝒫([m])`, `{S ⊆ [2m] : |S| = m}`, and `{[t] : t ∈ [m]}`) have cardinality strictly less
than the required threshold `4 * δ⁻¹ = 16`. -/
theorem thm_corollary_distance_two_proof_card_counterexample :
    let m : ℕ := 1
    let δ : ℝ := 1 / 4
    0 < δ ∧
    ((Finset.univ : Finset (Finset (Fin m))).card : ℝ) < 4 * δ⁻¹ ∧
    (((Finset.univ : Finset (Fin (2 * m))).powersetCard m).card : ℝ) < 4 * δ⁻¹ ∧
    ((Finset.Icc 1 m).card : ℝ) < 4 * δ⁻¹ := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Finset (Fin 1))).card = 2 := by
      simp
    rw [hcard]
    norm_num
  · have hcard : ((Finset.univ : Finset (Fin (2 * 1))).powersetCard 1).card = 2 := by
      simp [Finset.card_powersetCard]
    rw [hcard]
    norm_num
  · have hcard : (Finset.Icc (1 : ℕ) 1).card = 1 := by
      simp
    rw [hcard]
    norm_num

end DistanceTwoCard

end Papers.arxiv_2408_06812
