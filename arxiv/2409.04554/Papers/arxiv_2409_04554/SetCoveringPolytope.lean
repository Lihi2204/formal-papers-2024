module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2409_04554.PathCutsAndExamples

import PaperLib.Optimization.IntegerProgramming.ConsecutiveOnes

/-!
# Covering Polytope Facets, Minimal Cut Families, and Simple-Path Integrality

Polyhedral analysis of $\bar{P}(C)$, its binary integer hull, and $U(C)$ for `arXiv:2409.04554v2`
(*The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic Routing*)
under standard Lean axioms. All declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `barP_eq_barP_minimalCutFamily`, `exists_binary_mem_barP_sdiff_notMem`: equivalence of
  $\bar{P}(C)$ and $\bar{P}(C')$ on minimal cuts $C'$, and binary separation when dropping a
  minimal cut.
- `barPBinary`, `barPIntegerHull`, `isPolytope_barPIntegerHull`: binary points of $\bar{P}(C)$ and
  their hull.
- `not_isFacet_barPIntegerHull_empty_of_empty_mem`, `erratum_barP_empty_mem_not_isFacet`,
  `isFacet_barPIntegerHull_of_mem_minimalCutFamily`,
  `FRLPInstance.nonempty_of_mem_aggCutFamily`,
  `FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`: counterexample for $\emptyset \in C$,
  repaired facet characterization for nonempty minimal cuts $S \in C'$, and unconditional facet
  property on `FRLPInstance` aggregated cut families.
- `extremePoints_barP_snd_zero_or_one`: extreme-point $y^* \in \{0, 1\}$ property.
- `unitBox_inter_intPoints_eq_binaryCube`, `extremePoints_unitBox_eq_binaryCube`,
  `extremePoints_barP_inter_snd_eq_zero`, `extremePoints_barP_inter_snd_eq_one`,
  `extremePoints_barP_eq`: extreme-point decomposition of $\bar{P}(C)$.
- `unitCutPolytope_aggCutFamily_extremePoints_subset_binaryCube`,
  `integerHull_unitCutPolytope_aggCutFamily_eq`: Fulkerson–Gross TU and Hoffman–Kruskal
  integrality for $U(C^{\mathrm{agg}}_q)$ along a single simple path.
- `barP_aggCutFamily_extremePoints_binary`, `barP_aggCutFamily_eq_convexHull_binary`: integrality
  of $\bar{P}(C^{\mathrm{agg}}_q)$ along a single simple path.
- `scaledBarP`, `convex_scaledBarP`, `image_scale_barP_eq_scaledBarP`,
  `scaledBarP_aggCutFamily_eq_convexHull_binary`: scaled covering polytope and binary convex-hull
  representation for single-path value functions.

## Source correspondence

Formalizes Section 2 and Section 3 polyhedral results from `main.tex`
(`arXiv:2409.04554v2`):

- Proposition 4 (`\label{prop_minimal_node_set}`, `main.tex:463-521`):
  `barP_eq_barP_minimalCutFamily`, `exists_binary_mem_barP_sdiff_notMem`,
  `isFacet_barPIntegerHull_of_mem_minimalCutFamily`,
  `FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`.
- Proposition 5 (`\label{prop_integrality_of_set_covering_polytope}`, `main.tex:530-535,619-627`):
  `barP_aggCutFamily_extremePoints_binary`, `barP_aggCutFamily_eq_convexHull_binary`.
- Lemma 6 (`\label{lemma_PC_vertexes_has_0_1_y}`, `main.tex:539-595`):
  `extremePoints_barP_snd_zero_or_one`, `extremePoints_barP_eq`.
- Lemma 7 (`\label{lemma_total_unimodularity_of_set_covering_polytope}`, `main.tex:597-617`):
  `unitCutPolytope_aggCutFamily_extremePoints_subset_binaryCube`,
  `integerHull_unitCutPolytope_aggCutFamily_eq`.
- Section 3 (`main.tex:811-820`) scaled subgraph helper:
  `scaledBarP_aggCutFamily_eq_convexHull_binary`.

## Formalization Notes

- **Proposition 4(iii) (`main.tex:463-478,511`)**: Proposition 4(iii) states for an arbitrary cut
  family $C \subset \mathcal{P}(N)$ that every $S \in C'$ defines a facet of
  $\mathrm{conv}(\bar{P}(C) \cap \{0, 1\}^{|N| + 1})$ and that the hull is full-dimensional. When
  $\emptyset \in C$, we have $\emptyset \in C'$ yet $0 \le y \le \sum_{j \in \emptyset} x_j = 0$
  forces $y = 0$ everywhere, so $\{ (x, y) \in P : 0 = y \} = P$ violates properness
  (`not_isFacet_barPIntegerHull_empty_of_empty_mem`, `erratum_barP_empty_mem_not_isFacet`).
  Requiring `S.Nonempty` repairs Proposition 4(iii) in full generality
  (`isFacet_barPIntegerHull_of_mem_minimalCutFamily`), and on every `FRLPInstance` all cuts in
  `aggCutFamily` are automatically nonempty (`FRLPInstance.isFacet_barPIntegerHull_aggCutFamily`).
-/

@[expose] public section

namespace Papers.arxiv_2409_04554

/-! ### Minimal cut subfamilies and binary hull of $\bar{P}(C)$ -/

section MinimalCutFamily

/-- For every cut family `C`, replacing `C` by its inclusion-minimal subfamily `minimalCutFamily C`
leaves the covering polytope `barP C` unchanged. -/
theorem barP_eq_barP_minimalCutFamily {V : Type*} (C : Set (Finset V)) :
    barP C = barP (minimalCutFamily C) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    rw [mem_barP_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, fun S hS ↦
      hp.2.2.2 S (mem_minimalCutFamily_iff.mp hS).1⟩
  · intro p hp
    rw [mem_barP_iff] at hp ⊢
    refine ⟨hp.1, hp.2.1, hp.2.2.1, fun S hS ↦ ?_⟩
    let subC : Finset (Finset V) := S.powerset.filter (fun T ↦ T ∈ C)
    have hS_mem : S ∈ subC := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hS⟩
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image subC Finset.card ⟨S, hS_mem⟩
    have hTC : T ∈ C := (Finset.mem_filter.mp hT_mem).2
    have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
    have hT_minCut : T ∈ minimalCutFamily C := by
      refine mem_minimalCutFamily_iff.mpr ⟨hTC, fun U hUC hUT ↦ ?_⟩
      have hU_mem : U ∈ subC := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hUT.trans hTS), hUC⟩
      exact Finset.eq_of_subset_of_card_le hUT (hT_min U hU_mem)
    have hsum_le : ∑ j ∈ T, p.1 j ≤ ∑ j ∈ S, p.1 j :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS fun j _ _ ↦ (mem_unitBox_iff.mp hp.1 j).1
    exact (hp.2.2.2 T hT_minCut).trans hsum_le

/-- Dropping any minimal cut `S ∈ minimalCutFamily C` introduces a binary point in
`barP (C \ {S}) \ barP C`. -/
theorem exists_binary_mem_barP_sdiff_notMem {V : Type*} {C : Set (Finset V)} {S : Finset V}
    (hS : S ∈ minimalCutFamily C) :
    ∃ x : V → ℝ, ∃ y : ℝ, x ∈ binaryCube V ∧ (y = 0 ∨ y = 1) ∧
      (x, y) ∈ barP (C \ {S}) ∧ (x, y) ∉ barP C := by
  classical
  let x : V → ℝ := fun j ↦ if j ∈ S then 0 else 1
  have hx_bin : x ∈ binaryCube V := mem_binaryCube_iff.mpr fun j ↦ by
    dsimp [x]; split_ifs <;> simp
  have hx_box : x ∈ unitBox V := binaryCube_subset_unitBox V hx_bin
  refine ⟨x, 1, hx_bin, Or.inr rfl, ?_, ?_⟩
  · rw [mem_barP_iff]
    refine ⟨hx_box, zero_le_one, le_rfl, fun T hT ↦ ?_⟩
    have hnot : ¬ T ⊆ S := fun hTS ↦ hT.2 ((mem_minimalCutFamily_iff.mp hS).2 T hT.1 hTS)
    obtain ⟨j₀, hj₀T, hj₀S⟩ := Finset.not_subset.mp hnot
    calc (1 : ℝ) = x j₀ := by simp [x, hj₀S]
      _ ≤ ∑ j ∈ T, x j := Finset.single_le_sum (fun j _ ↦ (mem_unitBox_iff.mp hx_box j).1) hj₀T
  · intro hbar
    rw [mem_barP_iff] at hbar
    have hle := hbar.2.2.2 S (mem_minimalCutFamily_iff.mp hS).1
    have hzero : ∑ j ∈ S, x j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [x, hj]
    linarith

/-- The set of binary vertices $\bar{P}(C) \cap (\{0, 1\}^V \times \{0, 1\})$. -/
def barPBinary {V : Type*} (C : Set (Finset V)) : Set ((V → ℝ) × ℝ) :=
  {p | p ∈ barP C ∧ p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = 1)}

/-- Definitional unfolding of `barPBinary`. -/
lemma barPBinary_def {V : Type*} (C : Set (Finset V)) :
    barPBinary C = {p | p ∈ barP C ∧ p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = 1)} :=
  rfl

/-- Membership characterization for `barPBinary`. -/
@[simp, grind =]
lemma mem_barPBinary_iff {V : Type*} {C : Set (Finset V)} {p : (V → ℝ) × ℝ} :
    p ∈ barPBinary C ↔ p ∈ barP C ∧ p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = 1) :=
  Iff.rfl

/-- The convex hull of binary feasible points $\mathrm{conv}(\bar{P}(C) \cap \{0, 1\}^{|N| + 1})$.
-/
def barPIntegerHull {V : Type*} (C : Set (Finset V)) : Set ((V → ℝ) × ℝ) :=
  convexHull ℝ (barPBinary C)

/-- Definitional unfolding of `barPIntegerHull`. -/
lemma barPIntegerHull_def {V : Type*} (C : Set (Finset V)) :
    barPIntegerHull C = convexHull ℝ (barPBinary C) :=
  rfl

/-- Membership characterization for `barPIntegerHull`. -/
lemma mem_barPIntegerHull_iff {V : Type*} {C : Set (Finset V)} {p : (V → ℝ) × ℝ} :
    p ∈ barPIntegerHull C ↔ p ∈ convexHull ℝ (barPBinary C) :=
  Iff.rfl

private lemma convex_scaledBoxCuts {V : Type*} (C : Set (Finset V)) (flow : ℝ) :
    Convex ℝ {p : (V → ℝ) × ℝ | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ flow ∧
      ∀ S ∈ C, p.2 ≤ flow * ∑ j ∈ S, p.1 j} := by
  rintro p hp q hq a b ha hb hab
  refine ⟨mem_unitBox_iff.mpr fun j ↦ ⟨add_nonneg (mul_nonneg ha (mem_unitBox_iff.mp hp.1 j).1)
      (mul_nonneg hb (mem_unitBox_iff.mp hq.1 j).1), ?_⟩,
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_, fun S hS ↦ ?_⟩
  · calc a * p.1 j + b * q.1 j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp hp.1 j).2 ha)
            (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp hq.1 j).2 hb)
      _ = 1 := by linarith
  · calc a * p.2 + b * q.2 ≤ a * flow + b * flow :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 ha)
            (mul_le_mul_of_nonneg_left hq.2.2.1 hb)
      _ = (a + b) * flow := by ring
      _ = flow := by rw [hab, one_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * p.2 + b * q.2 ≤ a * (flow * ∑ j ∈ S, p.1 j) + b * (flow * ∑ j ∈ S, q.1 j) :=
          add_le_add (mul_le_mul_of_nonneg_left (hp.2.2.2 S hS) ha)
            (mul_le_mul_of_nonneg_left (hq.2.2.2 S hS) hb)
      _ = flow * (a * ∑ j ∈ S, p.1 j + b * ∑ j ∈ S, q.1 j) := by ring

/-- `barP C` is convex for any cut family `C`. -/
theorem convex_barP {V : Type*} (C : Set (Finset V)) : Convex ℝ (barP C) := by
  simpa [barP_def] using convex_scaledBoxCuts C 1

/-- `barPIntegerHull C` is convex. -/
theorem convex_barPIntegerHull {V : Type*} (C : Set (Finset V)) : Convex ℝ (barPIntegerHull C) := by
  rw [barPIntegerHull_def]
  exact convex_convexHull ℝ (barPBinary C)

/-- `barPBinary C` is contained in `barPIntegerHull C`. -/
lemma barPBinary_subset_barPIntegerHull {V : Type*} (C : Set (Finset V)) :
    barPBinary C ⊆ barPIntegerHull C := by
  rw [barPIntegerHull_def]
  exact subset_convexHull ℝ (barPBinary C)

/-- `barPIntegerHull C` is contained in `barP C`. -/
theorem barPIntegerHull_subset_barP {V : Type*} (C : Set (Finset V)) :
    barPIntegerHull C ⊆ barP C := by
  rw [barPIntegerHull_def]
  exact convexHull_min (fun _ hp ↦ (mem_barPBinary_iff.mp hp).1) (convex_barP C)

/-- Replacing `C` with `minimalCutFamily C` leaves `barPIntegerHull C` unchanged. -/
theorem barPIntegerHull_eq_barPIntegerHull_minimalCutFamily {V : Type*} (C : Set (Finset V)) :
    barPIntegerHull C = barPIntegerHull (minimalCutFamily C) := by
  rw [barPIntegerHull_def, barPIntegerHull_def, barPBinary_def, barPBinary_def,
    barP_eq_barP_minimalCutFamily C]

/-- For finite vertex sets, `barPIntegerHull C` is a convex polytope. -/
theorem isPolytope_barPIntegerHull {V : Type*} [Finite V] (C : Set (Finset V)) :
    Convex.IsPolytope (barPIntegerHull C) := by
  classical
  cases nonempty_fintype V
  let binVecs : Finset (V → ℝ) :=
    (Finset.univ : Finset (V → Fin 2)).image fun b j ↦ if b j = 0 then (0 : ℝ) else 1
  let B : Finset ((V → ℝ) × ℝ) :=
    (binVecs ×ˢ ({(0 : ℝ), 1} : Finset ℝ)).filter fun p ↦ p ∈ barP C
  have hB : (B : Set ((V → ℝ) × ℝ)) = barPBinary C := by
    ext p
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, mem_barPBinary_iff,
      binVecs, B]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨b, hb⟩, hy⟩, hp⟩
      refine ⟨hp, mem_binaryCube_iff.mpr fun j ↦ ?_, hy⟩
      rw [← hb]
      dsimp only
      split_ifs <;> simp
    · rintro ⟨hp, hx, hy⟩
      refine ⟨⟨⟨fun j ↦ if p.1 j = 0 then 0 else 1, funext fun j ↦ ?_⟩, hy⟩, hp⟩
      rcases mem_binaryCube_iff.mp hx j with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [Convex.isPolytope_iff]
  exact ⟨B, hB.symm ▸ (barPIntegerHull_def C).symm⟩

end MinimalCutFamily

/-! ### Facets of `barPIntegerHull` and Erratum 1 -/

section Facets

/-- Whenever `∅ ∈ C`, the empty cut belongs to `minimalCutFamily C` yet `∑ j ∈ ∅, p.1 j = p.2`
cuts out all of `barPIntegerHull C`, so it fails properness and does not define a facet. -/
theorem not_isFacet_barPIntegerHull_empty_of_empty_mem {V : Type*} {C : Set (Finset V)}
    (hC : (∅ : Finset V) ∈ C) :
    (∅ : Finset V) ∈ minimalCutFamily C ∧
      ¬ Convex.IsFacet (barPIntegerHull C)
        {p ∈ barPIntegerHull C | ∑ j ∈ (∅ : Finset V), p.1 j = p.2} := by
  refine ⟨mem_minimalCutFamily_iff.mpr ⟨hC, fun T _ hT ↦ Finset.subset_empty.mp hT⟩, ?_⟩
  intro hfac
  have hne : {p ∈ barPIntegerHull C | ∑ j ∈ (∅ : Finset V), p.1 j = p.2} ≠ barPIntegerHull C :=
    (Convex.isFacet_iff.mp hfac).2.2.1
  apply hne
  ext p
  simp only [Set.mem_ofPred_eq, Finset.sum_empty, and_iff_left_iff_imp]
  intro hp
  have hpbar := mem_barP_iff.mp (barPIntegerHull_subset_barP C hp)
  have hle0 : p.2 ≤ 0 := by simpa using hpbar.2.2.2 ∅ hC
  exact (le_antisymm hle0 hpbar.2.1).symm

/-- Counterexample on `Fin 2` with `C = {∅}` showing that `∅ ∈ minimalCutFamily C` does not
yield a facet of `barPIntegerHull C`. -/
theorem erratum_barP_empty_mem_not_isFacet :
    let C : Set (Finset (Fin 2)) := {∅}
    (∅ : Finset (Fin 2)) ∈ minimalCutFamily C ∧
      ¬ Convex.IsFacet (barPIntegerHull C)
        {p ∈ barPIntegerHull C | ∑ j ∈ (∅ : Finset (Fin 2)), p.1 j = p.2} :=
  not_isFacet_barPIntegerHull_empty_of_empty_mem (Set.mem_singleton (∅ : Finset (Fin 2)))

private lemma zero_pair_mem_barPBinary {V : Type*} (C : Set (Finset V)) :
    (0 : (V → ℝ) × ℝ) ∈ barPBinary C := by
  rw [mem_barPBinary_iff, mem_barP_iff]
  refine ⟨⟨mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one,
    fun S _ ↦ by simp⟩, mem_binaryCube_iff.mpr fun _ ↦ Or.inl rfl, Or.inl rfl⟩

private lemma ones_zero_mem_barPBinary {V : Type*} (C : Set (Finset V)) :
    ((fun _ : V ↦ (1 : ℝ)), (0 : ℝ)) ∈ barPBinary C := by
  rw [mem_barPBinary_iff, mem_barP_iff]
  refine ⟨⟨mem_unitBox_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one,
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one⟩,
    mem_binaryCube_iff.mpr fun _ ↦ Or.inr rfl, Or.inl rfl⟩

private lemma single_zero_mem_barPBinary {V : Type*} [DecidableEq V] (C : Set (Finset V))
    (k : V) :
    (Pi.single k (1 : ℝ), (0 : ℝ)) ∈ barPBinary C := by
  rw [mem_barPBinary_iff, mem_barP_iff]
  have hbin : Pi.single k (1 : ℝ) ∈ binaryCube V := mem_binaryCube_iff.mpr fun j ↦ by
    by_cases hj : j = k <;> simp [hj]
  refine ⟨⟨binaryCube_subset_unitBox V hbin, le_rfl, zero_le_one, fun _ _ ↦
    Finset.sum_nonneg fun j _ ↦ (binaryCube_subset_unitBox V hbin j).1⟩, hbin, Or.inl rfl⟩

private lemma minimalCut_lift_mem_barPBinary {V : Type*} [DecidableEq V] {C : Set (Finset V)}
    {S : Finset V} (hS : S ∈ minimalCutFamily C) (k : V) (hk : k ∈ S) :
    ((fun j ↦ if j = k ∨ j ∉ S then (1 : ℝ) else 0), (1 : ℝ)) ∈ barPBinary C := by
  let v : V → ℝ := fun j ↦ if j = k ∨ j ∉ S then 1 else 0
  have hv_bin : v ∈ binaryCube V := mem_binaryCube_iff.mpr fun j ↦ by
    dsimp [v]; split_ifs <;> simp
  have hv_box : v ∈ unitBox V := binaryCube_subset_unitBox V hv_bin
  rw [mem_barPBinary_iff, mem_barP_iff]
  refine ⟨⟨hv_box, zero_le_one, le_rfl, fun T hT ↦ ?_⟩, hv_bin, Or.inr rfl⟩
  have hex : ∃ j ∈ T, j = k ∨ j ∉ S := by
    by_contra hno
    push Not at hno
    have hTeq : T = S := (mem_minimalCutFamily_iff.mp hS).2 T hT fun j hj ↦ (hno j hj).2
    exact (hno k (hTeq ▸ hk)).1 rfl
  obtain ⟨j₀, hj₀T, hj₀⟩ := hex
  calc (1 : ℝ) = v j₀ := by simp [v, hj₀]
    _ ≤ ∑ j ∈ T, v j := Finset.single_le_sum (fun j _ ↦ (mem_unitBox_iff.mp hv_box j).1) hj₀T

private lemma affineDim_barPIntegerHull_of_nonempty_minimalCut {V : Type*} [Fintype V]
    {C : Set (Finset V)} {S : Finset V} (hS : S ∈ minimalCutFamily C) (hSne : S.Nonempty) :
    Convex.affineDim (barPIntegerHull C) = Fintype.card V + 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hSne
  let P := barPIntegerHull C
  have h0P : (0 : (V → ℝ) × ℝ) ∈ P :=
    barPBinary_subset_barPIntegerHull C (zero_pair_mem_barPBinary C)
  let b : Option V → (V → ℝ) × ℝ
    | none => ((fun j ↦ if j = k₀ ∨ j ∉ S then 1 else 0), 1)
    | some k => (Pi.single k (1 : ℝ), 0)
  have hb_mem : ∀ i : Option V, b i ∈ vectorSpan ℝ P := fun i ↦ by
    have hiP : b i ∈ P := by
      cases i with
      | none => exact barPBinary_subset_barPIntegerHull C (minimalCut_lift_mem_barPBinary hS k₀ hk₀)
      | some k => exact barPBinary_subset_barPIntegerHull C (single_zero_mem_barPBinary C k)
    simpa using vsub_mem_vectorSpan ℝ hiP h0P
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fintype.sum_option] at hsum
    have h2 : g none = 0 := by
      simpa [b, Prod.snd_sum] using congrArg Prod.snd hsum
    have h1 : ∀ k : V, g (some k) = 0 := fun k ↦ by
      have hfst := congrFun (congrArg Prod.fst hsum) k
      simp only [h2, zero_smul, zero_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply, b] at hfst
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk.symm])
        (fun hk_u ↦ False.elim (hk_u (Finset.mem_univ k)))] at hfst
      simpa using hfst
    intro i
    cases i with
    | none => exact h2
    | some k => exact h1 k
  have hsub_li : LinearIndependent ℝ (fun i : Option V ↦ (⟨b i, hb_mem i⟩ : vectorSpan ℝ P)) :=
    hb_li.of_comp (vectorSpan ℝ P).subtype
  have hlo : Fintype.card V + 1 ≤ Convex.affineDim P := by
    rw [Convex.affineDim_def]
    simpa using hsub_li.fintype_card_le_finrank
  have hhi : Convex.affineDim P ≤ Fintype.card V + 1 := by
    rw [Convex.affineDim_def]
    calc Module.finrank ℝ (vectorSpan ℝ P)
        ≤ Module.finrank ℝ ((V → ℝ) × ℝ) := Submodule.finrank_le _
      _ = Fintype.card V + 1 := by
          rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  exact le_antisymm hhi hlo

private lemma affineDim_barPIntegerHull_facet_slice {V : Type*} [Fintype V]
    {C : Set (Finset V)} {S : Finset V} (hS : S ∈ minimalCutFamily C)
    (l : StrongDual ℝ ((V → ℝ) × ℝ))
    (hl_apply : ∀ p : (V → ℝ) × ℝ, l p = p.2 - ∑ j ∈ S, p.1 j) :
    Convex.affineDim {p ∈ barPIntegerHull C | ∑ j ∈ S, p.1 j = p.2} = Fintype.card V := by
  classical
  let Q : Set ((V → ℝ) × ℝ) := {p ∈ barPIntegerHull C | ∑ j ∈ S, p.1 j = p.2}
  have h0Q : (0 : (V → ℝ) × ℝ) ∈ Q :=
    ⟨barPBinary_subset_barPIntegerHull C (zero_pair_mem_barPBinary C), by simp⟩
  let vec : V → (V → ℝ) × ℝ := fun k ↦
    if k ∈ S then (fun j ↦ if j = k ∨ j ∉ S then 1 else 0, 1) else (Pi.single k 1, 0)
  have hvec_mem : ∀ k : V, vec k ∈ vectorSpan ℝ Q := fun k ↦ by
    have hkQ : vec k ∈ Q := by
      dsimp only [vec]
      split_ifs with hk
      · refine ⟨barPBinary_subset_barPIntegerHull C (minimalCut_lift_mem_barPBinary hS k hk), ?_⟩
        calc ∑ j ∈ S, (if j = k ∨ j ∉ S then (1 : ℝ) else 0)
            = ∑ j ∈ S, (if j = k then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [hj]
          _ = 1 := by simp [hk]
      · refine ⟨barPBinary_subset_barPIntegerHull C (single_zero_mem_barPBinary C k), ?_⟩
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp [Pi.single_eq_of_ne hjk]
    simpa using vsub_mem_vectorSpan ℝ hkQ h0Q
  have hvec_li : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    have hfst : ∀ j : V, ∑ k : V, g k * (vec k).1 j = 0 := fun j ↦ by
      have h := congrFun (congrArg Prod.fst hsum) j
      simpa only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_zero, Pi.zero_apply] using h
    have hgS : ∀ j ∈ S, g j = 0 := fun j hjS ↦ by
      have hj := hfst j
      rw [Finset.sum_eq_single j] at hj
      · simpa [vec, hjS] using hj
      · intro k _ hkj
        dsimp only [vec]
        split_ifs with hkS
        · have hne : ¬ (j = k ∨ j ∉ S) := fun h ↦ h.elim (fun heq ↦ hkj heq.symm) (· hjS)
          simp [hne]
        · simp [Pi.single_eq_of_ne hkj.symm]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
    intro j
    by_cases hjS : j ∈ S
    · exact hgS j hjS
    · have hj := hfst j
      rw [Finset.sum_eq_single j] at hj
      · simpa [vec, hjS] using hj
      · intro k _ hkj
        dsimp only [vec]
        split_ifs with hkS
        · simp [hgS k hkS]
        · simp [Pi.single_eq_of_ne hkj.symm]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
  have hsub_li : LinearIndependent ℝ (fun k : V ↦ (⟨vec k, hvec_mem k⟩ : vectorSpan ℝ Q)) :=
    hvec_li.of_comp (vectorSpan ℝ Q).subtype
  have hlo : Fintype.card V ≤ Convex.affineDim Q := by
    rw [Convex.affineDim_def]
    simpa using hsub_li.fintype_card_le_finrank
  have hker : vectorSpan ℝ Q ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, haQ, b, hbQ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      show (fun x1 x2 ↦ x1 -ᵥ x2) a b = a - b from rfl,
      map_sub l a b, hl_apply a, hl_apply b, haQ.2, hbQ.2, sub_self, sub_self, sub_self]
  have hrange : LinearMap.range l.toLinearMap = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ ⟨((0 : V → ℝ), r), by simp [hl_apply]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker l.toLinearMap) = Fintype.card V := by
    have hrank := LinearMap.finrank_range_add_finrank_ker l.toLinearMap
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrank
    omega
  have hhi : Convex.affineDim Q ≤ Fintype.card V := by
    rw [Convex.affineDim_def]
    exact (Submodule.finrank_mono hker).trans_eq hker_dim
  exact le_antisymm hhi hlo

/-- For finite `V`, every nonempty minimal cut `S ∈ minimalCutFamily C` defines a facet
`∑ j ∈ S, x j = y` of `barPIntegerHull C`. -/
theorem isFacet_barPIntegerHull_of_mem_minimalCutFamily {V : Type*} [Finite V]
    {C : Set (Finset V)} {S : Finset V} (hS : S ∈ minimalCutFamily C) (hSne : S.Nonempty) :
    Convex.IsFacet (barPIntegerHull C) {p ∈ barPIntegerHull C | ∑ j ∈ S, p.1 j = p.2} := by
  cases nonempty_fintype V
  let P := barPIntegerHull C
  let Q := {p ∈ P | ∑ j ∈ S, p.1 j = p.2}
  let l : StrongDual ℝ ((V → ℝ) × ℝ) :=
    ContinuousLinearMap.snd ℝ (V → ℝ) ℝ -
      ∑ j ∈ S, (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (V → ℝ) ℝ)
  have hl_apply (p : (V → ℝ) × ℝ) : l p = p.2 - ∑ j ∈ S, p.1 j := by simp [l]
  have hl_nonpos : ∀ p ∈ P, l p ≤ 0 := fun p hp ↦ by
    rw [hl_apply, sub_nonpos]
    exact (mem_barP_iff.mp (barPIntegerHull_subset_barP C hp)).2.2.2 S
      (mem_minimalCutFamily_iff.mp hS).1
  have h0P : (0 : (V → ℝ) × ℝ) ∈ P :=
    barPBinary_subset_barPIntegerHull C (zero_pair_mem_barPBinary C)
  have hFace : Convex.IsFace P Q := by
    rw [Convex.isFace_iff]
    intro _
    refine ⟨l, ?_⟩
    ext p
    simp only [Q, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hpP
    constructor
    · intro hp_eq y hyP
      have hlp : l p = 0 := by rw [hl_apply, hp_eq, sub_self]
      exact hlp ▸ hl_nonpos y hyP
    · intro hmax
      have h0le : 0 ≤ l p := by simpa [hl_apply] using hmax (0 : (V → ℝ) × ℝ) h0P
      have hl0 : l p = 0 := le_antisymm (hl_nonpos p hpP) h0le
      rw [hl_apply, sub_eq_zero] at hl0
      exact hl0.symm
  have hQneP : Q ≠ P := by
    intro heq
    have hmem : ((fun _ : V ↦ (1 : ℝ)), (0 : ℝ)) ∈ Q :=
      heq.symm ▸ barPBinary_subset_barPIntegerHull C (ones_zero_mem_barPBinary C)
    have hsum1 : (S.card : ℝ) = 0 := by simpa using hmem.2
    have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
    linarith
  have hdimP := affineDim_barPIntegerHull_of_nonempty_minimalCut hS hSne
  have hdimQ := affineDim_barPIntegerHull_facet_slice hS l hl_apply
  rw [Convex.isFacet_iff]
  exact ⟨hFace, ⟨(0 : (V → ℝ) × ℝ), h0P, by simp⟩, hQneP, by omega⟩

/-- On any `FRLPInstance`, because every edge has length at most `inst.travelRange`, every
aggregated cut `S ∈ (inst.demand q).aggCutFamily inst.travelRange` is nonempty. -/
theorem FRLPInstance.nonempty_of_mem_aggCutFamily {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) {S : Finset V} (hS : S ∈ (inst.demand q).aggCutFamily inst.travelRange) :
    S.Nonempty := by
  obtain ⟨r₀, hr₀⟩ := (inst.demand q).paths_nonempty
  obtain ⟨f, hf, hmemS⟩ :=
    mem_aggCutFamilyOf_iff.mp ((FRLPDemand.mem_aggCutFamily_iff).mp hS)
  have hT := hf r₀ hr₀
  rw [FRLPDemand.mem_disaggCutFamily_iff, Network.mem_walkCutFamily_iff,
    mem_cycleCutFamily_iff] at hT
  rcases hT with ⟨_, hT0⟩ | ⟨hpos, i, hTi⟩
  · refine ⟨(inst.demand q).origin, (hmemS _).mpr ⟨r₀, hr₀, ?_⟩⟩
    rw [hT0]; exact Finset.mem_singleton_self _
  · let c := inst.net.roundTripArrowWalk r₀
    have hvT : cyclicVert c (c.length + i.1) ∈ f r₀ hr₀ := by
      rw [← hTi]
      refine mem_cycleCut_iff.mpr ⟨0, hpos, ?_, rfl⟩
      have hseg : cyclicSegLen inst.net.toDigraphNetwork c (c.length + i.1 - 0)
          (c.length + i.1 + 1) =
          cyclicStepLen inst.net.toDigraphNetwork c (c.length + i.1) := by
        simp [cyclicSegLen_def]
      rw [hseg, cyclicStepLen_def]
      have hposc : 0 < c.length := hpos
      simp only [hposc, ↓reduceIte, inst.net.toDigraphNetwork_arcLen]
      exact inst.adj_edgeLen_le
        ((inst.net.toDigraphNetwork_adj).mp (cyclicVert_succ_adj _ c hpos (c.length + i.1)))
    exact ⟨cyclicVert c (c.length + i.1), (hmemS _).mpr ⟨r₀, hr₀, hvT⟩⟩

/-- On any `FRLPInstance` over a finite vertex type, every minimal aggregated cut
`S ∈ minimalCutFamily ↑((inst.demand q).aggCutFamily inst.travelRange)` defines a facet of
`barPIntegerHull` without any auxiliary nonemptiness hypothesis. -/
theorem FRLPInstance.isFacet_barPIntegerHull_aggCutFamily {V Q : Type*} [Finite V]
    (inst : FRLPInstance V Q) (q : Q) {S : Finset V}
    (hS : S ∈ minimalCutFamily
      ((inst.demand q).aggCutFamily inst.travelRange : Set (Finset V))) :
    Convex.IsFacet
      (barPIntegerHull ((inst.demand q).aggCutFamily inst.travelRange : Set (Finset V)))
      {p ∈ barPIntegerHull ((inst.demand q).aggCutFamily inst.travelRange : Set (Finset V)) |
        ∑ j ∈ S, p.1 j = p.2} :=
  isFacet_barPIntegerHull_of_mem_minimalCutFamily hS
    (inst.nonempty_of_mem_aggCutFamily q
      (Finset.mem_coe.mp (mem_minimalCutFamily_iff.mp hS).1))

end Facets

/-! ### Extreme-point $y \in \{0, 1\}$ integrality for arbitrary $\bar{P}(C)$ -/

section ExtremePoints

/-- For finite `V` and any cut family `C`, every extreme point `p` of `barP C` satisfies
`p.2 = 0 ∨ p.2 = 1`. -/
theorem extremePoints_barP_snd_zero_or_one {V : Type*} [Finite V] {C : Set (Finset V)}
    {p : (V → ℝ) × ℝ} (hp : p ∈ Set.extremePoints ℝ (barP C)) :
    p.2 = 0 ∨ p.2 = 1 := by
  classical
  rcases eq_or_lt_of_le (mem_barP_iff.mp (extremePoints_subset hp)).2.1 with h0 | hy_pos
  · exact Or.inl h0.symm
  rcases eq_or_lt_of_le (mem_barP_iff.mp (extremePoints_subset hp)).2.2.1 with h1 | hy_lt
  · exact Or.inr h1
  exfalso
  have hp_box := (mem_barP_iff.mp (extremePoints_subset hp)).1
  have hp_cuts := (mem_barP_iff.mp (extremePoints_subset hp)).2.2.2
  let Jmid : Finset V :=
    (Set.finite_univ (α := V)).toFinset.filter fun j ↦ 0 < p.1 j ∧ p.1 j < 1
  let ratios : Finset ℝ :=
    insert ((1 - p.2) / p.2) (Jmid.image fun j ↦ (1 - p.1 j) / p.1 j)
  have hratios_ne : ratios.Nonempty := Finset.insert_nonempty _ _
  have hratios_pos : ∀ r ∈ ratios, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact div_pos (sub_pos.mpr hy_lt) hy_pos
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr_img
      exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hj).2.2) (Finset.mem_filter.mp hj).2.1
  let eps : ℝ := min (1 / 2) (ratios.min' hratios_ne)
  have heps_pos : 0 < eps := lt_min (by norm_num) (hratios_pos _ (Finset.min'_mem _ hratios_ne))
  have heps_half : eps ≤ 1 / 2 := min_le_left _ _
  have heps_y : eps ≤ (1 - p.2) / p.2 :=
    (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have heps_j : ∀ j : V, 0 < p.1 j → p.1 j < 1 → eps ≤ (1 - p.1 j) / p.1 j := fun j hj0 hj1 ↦
    (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨(Set.finite_univ (α := V)).mem_toFinset.mpr (Set.mem_univ j), hj0, hj1⟩))))
  have hpert : ∀ s : ℝ, 0 ≤ s → s * p.2 ≤ 1 →
      (∀ j : V, p.1 j ≠ 1 → s * p.1 j ≤ 1) →
      ((fun j ↦ if p.1 j = 1 then 1 else s * p.1 j), s * p.2) ∈ barP C := by
    intro s hs0 hs_y hs_j
    let x : V → ℝ := fun j ↦ if p.1 j = 1 then 1 else s * p.1 j
    have hx_box : x ∈ unitBox V := mem_unitBox_iff.mpr fun j ↦ by
      dsimp only [x]
      split_ifs with hj1
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨mul_nonneg hs0 (mem_unitBox_iff.mp hp_box j).1, hs_j j hj1⟩
    rw [mem_barP_iff]
    refine ⟨hx_box, mul_nonneg hs0 hy_pos.le, hs_y, fun S hS ↦ ?_⟩
    by_cases hex : ∃ j ∈ S, p.1 j = 1
    · obtain ⟨j, hjS, hj1⟩ := hex
      calc s * p.2 ≤ 1 := hs_y
        _ = x j := by simp [x, hj1]
        _ ≤ ∑ k ∈ S, x k := Finset.single_le_sum (fun k _ ↦ (mem_unitBox_iff.mp hx_box k).1) hjS
    · push Not at hex
      calc s * p.2 ≤ s * ∑ j ∈ S, p.1 j := mul_le_mul_of_nonneg_left (hp_cuts S hS) hs0
        _ = ∑ j ∈ S, s * p.1 j := Finset.mul_sum _ _ _
        _ = ∑ j ∈ S, x j := Finset.sum_congr rfl fun j hj ↦ by simp [x, hex j hj]
  have hpPlus_mem := hpert (1 + eps) (by linarith)
    (by have := (le_div_iff₀ hy_pos).mp heps_y; linarith) fun j hj1 ↦ by
    rcases eq_or_lt_of_le (mem_unitBox_iff.mp hp_box j).1 with h0 | hj_pos
    · simp [← h0]
    · have hj_lt1 : p.1 j < 1 := lt_of_le_of_ne (mem_unitBox_iff.mp hp_box j).2 hj1
      have hmul := (le_div_iff₀ hj_pos).mp (heps_j j hj_pos hj_lt1)
      linarith
  have hpMinus_mem := hpert (1 - eps) (by linarith) (by nlinarith) fun j _ ↦ by
    have hj := mem_unitBox_iff.mp hp_box j
    nlinarith
  have hmid : p ∈ openSegment ℝ
      ((fun j ↦ if p.1 j = 1 then 1 else (1 + eps) * p.1 j), (1 + eps) * p.2)
      ((fun j ↦ if p.1 j = 1 then 1 else (1 - eps) * p.1 j), (1 - eps) * p.2) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, Prod.ext (funext fun j ↦ ?_) ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hj1 <;> linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  have hsnd := congrArg Prod.snd
    ((mem_extremePoints_iff_left.mp hp).2 _ hpPlus_mem _ hpMinus_mem hmid)
  dsimp only at hsnd
  nlinarith

end ExtremePoints

/-! ### Polytopality, extreme-point decomposition, and simple-path integrality -/

section SimplePathIntegrality

/-- Lattice points inside the unit hypercube `[0, 1]^V` coincide with `{0, 1}^V`. -/
theorem unitBox_inter_intPoints_eq_binaryCube (V : Type*) :
    unitBox V ∩ intPoints V = binaryCube V := by
  ext x
  simp only [Set.mem_inter_iff, mem_unitBox_iff, mem_intPoints_iff, mem_binaryCube_iff]
  constructor
  · rintro ⟨hbox, hint⟩ j
    obtain ⟨z, hz⟩ := hint j
    obtain ⟨hz0, hz1⟩ := hbox j
    have hz0' : (0 : ℤ) ≤ z := by exact_mod_cast hz.symm ▸ hz0
    have hz1' : z ≤ (1 : ℤ) := by exact_mod_cast hz.symm ▸ hz1
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl <;> [left; right] <;> · rw [← hz]; simp
  · intro hbin
    refine ⟨binaryCube_subset_unitBox V hbin, fun j ↦ ?_⟩
    rcases hbin j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

private lemma isCompact_unitBox (V : Type*) : IsCompact (unitBox V) := by
  rw [show unitBox V = Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1 by
    ext x; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, mem_unitBox_iff]]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For finite `V` and any cut family `C`, `unitCutPolytope C` is a convex polytope. -/
theorem isPolytope_unitCutPolytope {V : Type*} [Finite V] (C : Set (Finset V)) :
    Convex.IsPolytope (unitCutPolytope C) := by
  cases nonempty_fintype V
  by_cases hne : (unitCutPolytope C).Nonempty
  · let coord (j : V) : (V → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj j).toContinuousAffineMap
    let sumCut (S : ↥C) : (V → ℝ) →ᴬ[ℝ] ℝ :=
      ContinuousAffineMap.const ℝ (V → ℝ) 1 -
        (∑ j ∈ S.1, ContinuousLinearMap.proj j).toContinuousAffineMap
    let g : (V ⊕ V) ⊕ ↥C → ((V → ℝ) →ᴬ[ℝ] ℝ) :=
      Sum.elim (Sum.elim (fun j ↦ -(coord j))
        (fun j ↦ coord j - ContinuousAffineMap.const ℝ (V → ℝ) 1)) sumCut
    have hEq : unitCutPolytope C = {x : V → ℝ | ∀ i, g i x ≤ 0} := by
      ext x
      simp only [mem_unitCutPolytope_iff, mem_unitBox_iff, Set.mem_ofPred_eq, Sum.forall,
        g, coord, sumCut]
      exact ⟨fun ⟨hbox, hc⟩ ↦ ⟨⟨fun j ↦ neg_nonpos.mpr (hbox j).1,
          fun j ↦ sub_nonpos.mpr (hbox j).2⟩, fun S ↦ by simpa [sub_nonpos] using hc S.1 S.2⟩,
        fun ⟨⟨h0, h1⟩, hc⟩ ↦ ⟨fun j ↦ ⟨neg_nonpos.mp (h0 j), sub_nonpos.mp (h1 j)⟩,
          fun S hS ↦ by simpa [sub_nonpos] using hc ⟨S, hS⟩⟩⟩
    have hpoly : TauCeti.IsConvexPolyhedron (unitCutPolytope C) := by
      rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g
    have hcomp : IsCompact (unitCutPolytope C) :=
      (isCompact_unitBox V).of_isClosed_subset hpoly.isClosed fun _ hx ↦
        (mem_unitCutPolytope_iff.mp hx).1
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Convex.isPolytope_empty

/-- For finite `V`, the unit hypercube `unitBox V` is a convex polytope. -/
theorem isPolytope_unitBox (V : Type*) [Finite V] : Convex.IsPolytope (unitBox V) := by
  rw [show unitBox V = unitCutPolytope (∅ : Set (Finset V)) by
    ext x; simp [mem_unitCutPolytope_iff]]
  exact isPolytope_unitCutPolytope ∅

/-- For finite `V` and any cut family `C`, `barP C` is a convex polytope. -/
theorem isPolytope_barP {V : Type*} [Finite V] (C : Set (Finset V)) :
    Convex.IsPolytope (barP C) := by
  cases nonempty_fintype V
  let fstProj (j : V) : ((V → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (V → ℝ) ℝ)
  let sndMap : ((V → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V → ℝ) ℝ
  let gBox : V ⊕ V → (((V → ℝ) × ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun j ↦ -(fstProj j).toContinuousAffineMap)
      (fun j ↦ (fstProj j).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1)
  let gY : Unit ⊕ Unit → (((V → ℝ) × ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun _ ↦ -sndMap.toContinuousAffineMap)
      (fun _ ↦ sndMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1)
  let gCut (S : ↥C) : ((V → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
    (sndMap - ∑ j ∈ S.1, fstProj j).toContinuousAffineMap
  let g : (V ⊕ V) ⊕ (Unit ⊕ Unit) ⊕ ↥C → (((V → ℝ) × ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim gBox (Sum.elim gY gCut)
  have hEq : barP C = {p : (V → ℝ) × ℝ | ∀ i, g i p ≤ 0} := by
    ext p
    simp only [mem_barP_iff, mem_unitBox_iff, Set.mem_ofPred_eq, Sum.forall,
      g, gBox, gY, gCut, fstProj, sndMap]
    exact ⟨fun ⟨hbox, hy0, hy1, hc⟩ ↦
        ⟨⟨fun j ↦ neg_nonpos.mpr (hbox j).1, fun j ↦ sub_nonpos.mpr (hbox j).2⟩,
          ⟨fun _ ↦ neg_nonpos.mpr hy0, fun _ ↦ sub_nonpos.mpr hy1⟩,
          fun S ↦ by simpa [sub_nonpos] using hc S.1 S.2⟩,
      fun ⟨⟨h0, h1⟩, ⟨hy0, hy1⟩, hc⟩ ↦
        ⟨fun j ↦ ⟨neg_nonpos.mp (h0 j), sub_nonpos.mp (h1 j)⟩,
          neg_nonpos.mp (hy0 ()), sub_nonpos.mp (hy1 ()),
          fun S hS ↦ by simpa [sub_nonpos] using hc ⟨S, hS⟩⟩⟩
  have hpoly : TauCeti.IsConvexPolyhedron (barP C) := by
    rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hbox_comp : IsCompact {p : (V → ℝ) × ℝ | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    have hbox : {p : (V → ℝ) × ℝ | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} =
        (Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        true_implies, mem_unitBox_iff]
    rw [hbox]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hcomp : IsCompact (barP C) := hbox_comp.of_isClosed_subset hpoly.isClosed fun p hp ↦
    ⟨(mem_barP_iff.mp hp).1, (mem_barP_iff.mp hp).2.1, (mem_barP_iff.mp hp).2.2.1⟩
  have hne : (barP C).Nonempty := ⟨(0 : (V → ℝ) × ℝ), (zero_pair_mem_barPBinary C).1⟩
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

/-- Extreme points of the unit hypercube `unitBox V` are precisely the binary vectors
`binaryCube V`. -/
theorem extremePoints_unitBox_eq_binaryCube (V : Type*) :
    Set.extremePoints ℝ (unitBox V) = binaryCube V := by
  classical
  ext x
  constructor
  · intro hx
    rw [mem_binaryCube_iff]
    intro j
    have hbox := mem_unitBox_iff.mp (extremePoints_subset hx) j
    by_contra hnot
    push Not at hnot
    let δ : ℝ := min (x j) (1 - x j)
    have hδ_pos : 0 < δ :=
      lt_min (lt_of_le_of_ne hbox.1 (Ne.symm hnot.1)) (sub_pos.mpr (lt_of_le_of_ne hbox.2 hnot.2))
    let xPlus : V → ℝ := x + Pi.single j δ
    let xMinus : V → ℝ := x - Pi.single j δ
    have hxPlus_mem : xPlus ∈ unitBox V := mem_unitBox_iff.mpr fun k ↦ by
      by_cases hkj : k = j
      · subst hkj
        simp only [xPlus, Pi.add_apply, Pi.single_eq_same]
        exact ⟨by linarith, by linarith [min_le_right (x k) (1 - x k)]⟩
      · simp [xPlus, Pi.single_eq_of_ne hkj, mem_unitBox_iff.mp (extremePoints_subset hx) k]
    have hxMinus_mem : xMinus ∈ unitBox V := mem_unitBox_iff.mpr fun k ↦ by
      by_cases hkj : k = j
      · subst hkj
        simp only [xMinus, Pi.sub_apply, Pi.single_eq_same]
        exact ⟨by linarith [min_le_left (x k) (1 - x k)], by linarith⟩
      · simp [xMinus, Pi.single_eq_of_ne hkj, mem_unitBox_iff.mp (extremePoints_subset hx) k]
    have hmid : x ∈ openSegment ℝ xPlus xMinus :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext k
        simp only [xPlus, xMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring⟩
    have hkj := congrFun
      ((mem_extremePoints_iff_left.mp hx).2 xPlus hxPlus_mem xMinus hxMinus_mem hmid) j
    simp only [xPlus, Pi.add_apply, Pi.single_eq_same] at hkj
    linarith
  · intro hbin
    refine mem_extremePoints_iff_left.mpr ⟨binaryCube_subset_unitBox V hbin, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, hmix⟩
    ext j
    have hyj := mem_unitBox_iff.mp hy j
    have hzj := mem_unitBox_iff.mp hz j
    have hxj := congrFun hmix j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxj
    rcases mem_binaryCube_iff.mp hbin j with h0 | h1 <;> nlinarith

private lemma extremePoints_image_pair {V : Type*} (S : Set (V → ℝ)) (c : ℝ) :
    Set.extremePoints ℝ ((fun x ↦ (x, c)) '' S) =
      (fun x ↦ (x, c)) '' Set.extremePoints ℝ S := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, mem_extremePoints_iff_left]
  constructor
  · rintro ⟨⟨x', hx', h⟩, hext⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨x', ⟨hx', fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩, rfl⟩
    exact congrArg Prod.fst (hext (x₁, c) ⟨x₁, hx₁, rfl⟩ (x₂, c) ⟨x₂, hx₂, rfl⟩
      ⟨a, b, ha, hb, hab, Prod.ext hmix (by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul])⟩)
  · rintro ⟨x', ⟨hx', hext⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨⟨x', hx', rfl⟩, ?_⟩
    rintro p₁ ⟨x₁, hx₁, rfl⟩ p₂ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
    exact Prod.ext (hext x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩) rfl

/-- The `y = 0` face `{p ∈ barP C | p.2 = 0}` is the embedded unit hypercube `unitBox V × {0}`. -/
lemma barP_inter_snd_eq_zero {V : Type*} (C : Set (Finset V)) :
    {p ∈ barP C | p.2 = 0} = (fun x ↦ (x, (0 : ℝ))) '' unitBox V := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_barP_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨hx, _⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨⟨hx', le_rfl, zero_le_one, fun S _ ↦ Finset.sum_nonneg fun j _ ↦
      (mem_unitBox_iff.mp hx' j).1⟩, rfl⟩

/-- The `y = 1` face `{p ∈ barP C | p.2 = 1}` is the embedded unit-covering polytope
`unitCutPolytope C × {1}`. -/
lemma barP_inter_snd_eq_one {V : Type*} (C : Set (Finset V)) :
    {p ∈ barP C | p.2 = 1} = (fun x ↦ (x, (1 : ℝ))) '' unitCutPolytope C := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_barP_iff, Set.mem_image, mem_unitCutPolytope_iff]
  constructor
  · rintro ⟨⟨hx, _, _, hcuts⟩, rfl⟩
    exact ⟨x, ⟨hx, hcuts⟩, rfl⟩
  · rintro ⟨x', ⟨hx', hcuts⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨⟨hx', zero_le_one, le_rfl, hcuts⟩, rfl⟩

/-- Extreme points of the `y = 0` slice `{p ∈ barP C | p.2 = 0}` are `binaryCube V × {0}`. -/
theorem extremePoints_barP_inter_snd_eq_zero {V : Type*} (C : Set (Finset V)) :
    Set.extremePoints ℝ {p ∈ barP C | p.2 = 0} = (fun x ↦ (x, (0 : ℝ))) '' binaryCube V := by
  rw [barP_inter_snd_eq_zero, extremePoints_image_pair, extremePoints_unitBox_eq_binaryCube]

/-- Extreme points of the `y = 1` slice `{p ∈ barP C | p.2 = 1}` are
`Set.extremePoints ℝ (unitCutPolytope C) × {1}`. -/
theorem extremePoints_barP_inter_snd_eq_one {V : Type*} (C : Set (Finset V)) :
    Set.extremePoints ℝ {p ∈ barP C | p.2 = 1} =
      (fun x ↦ (x, (1 : ℝ))) '' Set.extremePoints ℝ (unitCutPolytope C) := by
  rw [barP_inter_snd_eq_one, extremePoints_image_pair]

/-- `(x, 0)` is an extreme point of `barP C` if and only if `x ∈ binaryCube V`. -/
theorem mem_extremePoints_barP_zero_iff {V : Type*} (C : Set (Finset V)) (x : V → ℝ) :
    (x, (0 : ℝ)) ∈ Set.extremePoints ℝ (barP C) ↔ x ∈ binaryCube V := by
  rw [← extremePoints_unitBox_eq_binaryCube]
  simp only [mem_extremePoints_iff_left, mem_barP_iff]
  constructor
  · rintro ⟨⟨hx, _⟩, hext⟩
    refine ⟨hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hp₁ : (x₁, (0 : ℝ)) ∈ barP C := mem_barP_iff.mpr ⟨hx₁, le_rfl, zero_le_one, fun S _ ↦
      Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hx₁ j).1⟩
    have hp₂ : (x₂, (0 : ℝ)) ∈ barP C := mem_barP_iff.mpr ⟨hx₂, le_rfl, zero_le_one, fun S _ ↦
      Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hx₂ j).1⟩
    exact congrArg Prod.fst (hext (x₁, 0) hp₁ (x₂, 0) hp₂
      ⟨a, b, ha, hb, hab, Prod.ext hmix (by simp)⟩)
  · rintro ⟨hx, hext⟩
    refine ⟨⟨hx, le_rfl, zero_le_one, fun S _ ↦
        Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hx j).1⟩,
      fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hsnd : a * p₁.2 + b * p₂.2 = 0 := by simpa using congrArg Prod.snd hmix
    have hp₁_2 : p₁.2 = 0 := by nlinarith [hp₁.2.1, hp₂.2.1]
    exact Prod.ext (hext p₁.1 hp₁.1 p₂.1 hp₂.1 ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩) hp₁_2

/-- `(x, 1)` is an extreme point of `barP C` if and only if `x` is an extreme point of
`unitCutPolytope C`. -/
theorem mem_extremePoints_barP_one_iff {V : Type*} (C : Set (Finset V)) (x : V → ℝ) :
    (x, (1 : ℝ)) ∈ Set.extremePoints ℝ (barP C) ↔ x ∈ Set.extremePoints ℝ (unitCutPolytope C) := by
  simp only [mem_extremePoints_iff_left, mem_barP_iff, mem_unitCutPolytope_iff]
  constructor
  · rintro ⟨⟨hx, _, _, hcuts⟩, hext⟩
    refine ⟨⟨hx, hcuts⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hp₁ : (x₁, (1 : ℝ)) ∈ barP C := mem_barP_iff.mpr ⟨hx₁.1, zero_le_one, le_rfl, hx₁.2⟩
    have hp₂ : (x₂, (1 : ℝ)) ∈ barP C := mem_barP_iff.mpr ⟨hx₂.1, zero_le_one, le_rfl, hx₂.2⟩
    exact congrArg Prod.fst (hext (x₁, 1) hp₁ (x₂, 1) hp₂
      ⟨a, b, ha, hb, hab, Prod.ext hmix (by simp [hab])⟩)
  · rintro ⟨⟨hx, hcuts⟩, hext⟩
    refine ⟨⟨hx, zero_le_one, le_rfl, hcuts⟩, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hsnd : a * p₁.2 + b * p₂.2 = 1 := by simpa using congrArg Prod.snd hmix
    have hp₁_2 : p₁.2 = 1 := by nlinarith [hp₁.2.2.1, hp₂.2.2.1]
    have hp₂_2 : p₂.2 = 1 := by nlinarith [hp₁.2.2.1, hp₂.2.2.1]
    have hx₁ : p₁.1 ∈ unitCutPolytope C :=
      mem_unitCutPolytope_iff.mpr ⟨hp₁.1, fun S hS ↦ hp₁_2 ▸ hp₁.2.2.2 S hS⟩
    have hx₂ : p₂.1 ∈ unitCutPolytope C :=
      mem_unitCutPolytope_iff.mpr ⟨hp₂.1, fun S hS ↦ hp₂_2 ▸ hp₂.2.2.2 S hS⟩
    exact Prod.ext (hext p₁.1 hx₁ p₂.1 hx₂ ⟨a, b, ha, hb, hab, congrArg Prod.fst hmix⟩) hp₁_2

/-- Extreme points of `barP C` decompose into `(binaryCube V) × {0}` and
`(Set.extremePoints ℝ (unitCutPolytope C)) × {1}`. -/
theorem extremePoints_barP_eq {V : Type*} [Finite V] (C : Set (Finset V)) :
    Set.extremePoints ℝ (barP C) =
      ((fun x ↦ (x, (0 : ℝ))) '' binaryCube V) ∪
      ((fun x ↦ (x, (1 : ℝ))) '' Set.extremePoints ℝ (unitCutPolytope C)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · intro hp
    rcases extremePoints_barP_snd_zero_or_one hp with rfl | rfl
    · exact Or.inl ⟨x, (mem_extremePoints_barP_zero_iff C x).mp hp, rfl⟩
    · exact Or.inr ⟨x, (mem_extremePoints_barP_one_iff C x).mp hp, rfl⟩
  · rintro (⟨x', hx, h⟩ | ⟨x', hx, h⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact (mem_extremePoints_barP_zero_iff C x').mpr hx
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact (mem_extremePoints_barP_one_iff C x').mpr hx

private lemma unitCutPolytope_eq_setCoveringPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (C : Set (Finset V)) :
    unitCutPolytope C =
      PaperLib.Matrix.setCoveringPolytope
        ((Matrix.of fun (S : ↥C) (j : V) ↦ if j ∈ (S.1 : Set V) then (1 : ℤ) else 0).map
          (Int.cast : ℤ → ℝ))
        (fun _ ↦ ((1 : ℤ) : ℝ)) (fun _ ↦ ((0 : ℤ) : ℝ)) (fun _ ↦ ((1 : ℤ) : ℝ)) := by
  ext x
  simp only [mem_unitCutPolytope_iff, mem_unitBox_iff,
    PaperLib.Matrix.mem_setCoveringPolytope_iff, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.of_apply, Int.cast_zero, Int.cast_one]
  refine and_congr_right fun _ ↦ ?_
  have hrow (S : ↥C) :
      ∑ j : V, ((if j ∈ (S.1 : Set V) then (1 : ℤ) else 0 : ℤ) : ℝ) * x j =
        ∑ j ∈ S.1, x j := by
    have h1 : ∀ j : V, ((if j ∈ (S.1 : Set V) then (1 : ℤ) else 0 : ℤ) : ℝ) * x j =
        if j ∈ S.1 then x j else 0 := fun j ↦ by by_cases hj : j ∈ S.1 <;> simp [hj]
    simp_rw [h1]
    simp
  simp_rw [hrow]
  exact ⟨fun h S ↦ h S.1 S.2, fun h S hS ↦ h ⟨S, hS⟩⟩

private lemma isTotallyUnimodular_aggCutFamily {V : Type*} [Finite V] [DecidableEq V]
    {net : Network V} (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    (Matrix.of fun (S : ↥(q.aggCutFamily d : Set (Finset V))) (j : V) ↦
      if j ∈ (S.1 : Set V) then (1 : ℤ) else 0).IsTotallyUnimodular := by
  classical
  cases nonempty_fintype V
  obtain ⟨e, he⟩ := q.exists_equiv_fin_ordConnected_aggCutFamily d hq hr
  exact PaperLib.Matrix.isTotallyUnimodular_of_mem_ordConnected e
    (fun S : ↥(q.aggCutFamily d : Set (Finset V)) ↦ (S.1 : Set V))
    fun S ↦ he S.1 (Finset.mem_coe.mp S.2)

/-- When `q` consists of a single simple path `r`, every extreme point of
`unitCutPolytope (q.aggCutFamily d : Set (Finset V))` belongs to `binaryCube V`. -/
theorem unitCutPolytope_aggCutFamily_extremePoints_subset_binaryCube {V : Type*} [Finite V]
    {net : Network V} (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    Set.extremePoints ℝ (unitCutPolytope (q.aggCutFamily d : Set (Finset V))) ⊆ binaryCube V := by
  classical
  cases nonempty_fintype V
  let C : Set (Finset V) := (q.aggCutFamily d : Set (Finset V))
  have hext : Set.extremePoints ℝ (unitCutPolytope C) ⊆ intPoints V := by
    rw [unitCutPolytope_eq_setCoveringPolytope C]
    have htu := isTotallyUnimodular_aggCutFamily q d hq hr
    exact PaperLib.Matrix.IsTotallyUnimodular.extremePoints_setCoveringPolytope_subset_intPoints
      htu (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
  rw [← unitBox_inter_intPoints_eq_binaryCube V]
  exact fun x hx ↦ ⟨(mem_unitCutPolytope_iff.mp (extremePoints_subset hx)).1, hext hx⟩

/-- When `q` consists of a single simple path `r`,
`unitCutPolytope (q.aggCutFamily d : Set (Finset V))` coincides with its integer hull. -/
theorem integerHull_unitCutPolytope_aggCutFamily_eq {V : Type*} [Finite V] {net : Network V}
    (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    integerHull (unitCutPolytope (q.aggCutFamily d : Set (Finset V))) =
      unitCutPolytope (q.aggCutFamily d : Set (Finset V)) := by
  classical
  cases nonempty_fintype V
  rw [unitCutPolytope_eq_setCoveringPolytope (q.aggCutFamily d : Set (Finset V))]
  exact PaperLib.Matrix.IsTotallyUnimodular.integerHull_setCoveringPolytope_eq
    (isTotallyUnimodular_aggCutFamily q d hq hr) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)

/-- When `q` consists of a single simple path `r`, every extreme point of
`barP (q.aggCutFamily d : Set (Finset V))` is binary in both `x` and `y`. -/
theorem barP_aggCutFamily_extremePoints_binary {V : Type*} [Finite V] {net : Network V}
    (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    ∀ p ∈ Set.extremePoints ℝ (barP (q.aggCutFamily d : Set (Finset V))),
      p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = 1) := by
  intro p hp
  rw [extremePoints_barP_eq] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨hx, Or.inl rfl⟩
  · exact ⟨unitCutPolytope_aggCutFamily_extremePoints_subset_binaryCube q d hq hr hx, Or.inr rfl⟩

/-- When `q` consists of a single simple path `r`, `barP (q.aggCutFamily d : Set (Finset V))` equals
the convex hull of its binary feasible points `barPIntegerHull (q.aggCutFamily d : Set (Finset V))`.
-/
theorem barP_aggCutFamily_eq_convexHull_binary {V : Type*} [Finite V] {net : Network V}
    (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) :
    barP (q.aggCutFamily d : Set (Finset V)) =
      barPIntegerHull (q.aggCutFamily d : Set (Finset V)) := by
  cases nonempty_fintype V
  let C : Set (Finset V) := (q.aggCutFamily d : Set (Finset V))
  refine Set.Subset.antisymm ?_ (barPIntegerHull_subset_barP C)
  rw [(isPolytope_barP C).convexHull_extremePoints, barPIntegerHull_def]
  exact convexHull_mono fun p hp ↦ mem_barPBinary_iff.mpr
    ⟨extremePoints_subset hp, barP_aggCutFamily_extremePoints_binary q d hq hr p hp⟩

end SimplePathIntegrality

/-! ### Scaled covering polytope for single-path value functions -/

section ScaledBarP

/-- Flow-scaled demand-covering polytope
$\{ (x, \theta) \in [0, 1]^V \times [0, f] : \theta \le f \sum_{j \in S} x_j \ \forall S \in C \}$.
-/
def scaledBarP {V : Type*} (C : Set (Finset V)) (flow : ℝ) : Set ((V → ℝ) × ℝ) :=
  {p | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ flow ∧ ∀ S ∈ C, p.2 ≤ flow * ∑ j ∈ S, p.1 j}

/-- Definitional unfolding of `scaledBarP`. -/
lemma scaledBarP_def {V : Type*} (C : Set (Finset V)) (flow : ℝ) :
    scaledBarP C flow =
      {p | p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ flow ∧ ∀ S ∈ C, p.2 ≤ flow * ∑ j ∈ S, p.1 j} :=
  rfl

/-- Membership characterization for `scaledBarP`. -/
@[simp, grind =]
lemma mem_scaledBarP_iff {V : Type*} {C : Set (Finset V)} {flow : ℝ} {p : (V → ℝ) × ℝ} :
    p ∈ scaledBarP C flow ↔
      p.1 ∈ unitBox V ∧ 0 ≤ p.2 ∧ p.2 ≤ flow ∧ ∀ S ∈ C, p.2 ≤ flow * ∑ j ∈ S, p.1 j :=
  Iff.rfl

/-- At `flow = 1`, `scaledBarP C 1` coincides with `barP C`. -/
@[simp]
lemma scaledBarP_one {V : Type*} (C : Set (Finset V)) :
    scaledBarP C 1 = barP C := by
  ext p
  simp [mem_scaledBarP_iff, mem_barP_iff]

/-- `scaledBarP C flow` is convex for any cut family `C` and flow `flow`. -/
theorem convex_scaledBarP {V : Type*} (C : Set (Finset V)) (flow : ℝ) :
    Convex ℝ (scaledBarP C flow) :=
  convex_scaledBoxCuts C flow

/-- When `0 < flow`, vertical scaling `(x, y) ↦ (x, flow * y)` maps `barP C` onto
`scaledBarP C flow`. -/
theorem image_scale_barP_eq_scaledBarP {V : Type*} (C : Set (Finset V)) {flow : ℝ}
    (hflow : 0 < flow) :
    (fun p : (V → ℝ) × ℝ ↦ (p.1, flow * p.2)) '' barP C = scaledBarP C flow := by
  ext ⟨x, θ⟩
  simp only [Set.mem_image, mem_barP_iff, mem_scaledBarP_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hx', hy0, hy1, hcuts⟩, rfl, rfl⟩
    refine ⟨hx', mul_nonneg hflow.le hy0, by nlinarith, fun S hS ↦ ?_⟩
    exact mul_le_mul_of_nonneg_left (hcuts S hS) hflow.le
  · rintro ⟨hx, hθ0, hθf, hcuts⟩
    refine ⟨(x, θ / flow), ⟨hx, div_nonneg hθ0 hflow.le, (div_le_one hflow).mpr hθf,
      fun S hS ↦ (div_le_iff₀' hflow).mpr (hcuts S hS)⟩, rfl, mul_div_cancel₀ θ hflow.ne'⟩

private lemma unitBox_eq_convexHull_binaryCube {V : Type*} [Finite V] :
    unitBox V = convexHull ℝ (binaryCube V) := by
  cases nonempty_fintype V
  refine Set.Subset.antisymm ?_
    (convexHull_min (binaryCube_subset_unitBox V) (isPolytope_unitBox V).convex)
  rw [(isPolytope_unitBox V).convexHull_extremePoints, extremePoints_unitBox_eq_binaryCube]

/-- For `0 ≤ flow` and a single simple-path demand `q.paths = {r}` (`r.IsPath`),
`scaledBarP (q.aggCutFamily d : Set (Finset V)) flow` equals the convex hull of its vertices in
`binaryCube V × {0, flow}`. -/
theorem scaledBarP_aggCutFamily_eq_convexHull_binary {V : Type*} [Finite V] {net : Network V}
    (q : FRLPDemand net) (d : ℝ) {r : net.graph.Walk q.origin q.dest}
    (hq : q.paths = {r}) (hr : r.IsPath) {flow : ℝ} (hflow : 0 ≤ flow) :
    scaledBarP (q.aggCutFamily d : Set (Finset V)) flow =
      convexHull ℝ {p ∈ scaledBarP (q.aggCutFamily d : Set (Finset V)) flow |
        p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = flow)} := by
  cases nonempty_fintype V
  let C : Set (Finset V) := (q.aggCutFamily d : Set (Finset V))
  change scaledBarP C flow =
    convexHull ℝ {p ∈ scaledBarP C flow | p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = flow)}
  rcases eq_or_lt_of_le hflow with rfl | hflow_pos
  · have hleft : scaledBarP C 0 = (LinearMap.inl ℝ (V → ℝ) ℝ) '' unitBox V := by
      ext ⟨x, θ⟩
      simp only [mem_scaledBarP_iff, zero_mul, Set.mem_image, LinearMap.inl_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, h0, hle0, _⟩
        exact ⟨x, hx, rfl, (le_antisymm hle0 h0).symm⟩
      · rintro ⟨x', hx', rfl, rfl⟩
        exact ⟨hx', le_rfl, le_rfl, fun _ _ ↦ le_rfl⟩
    have hright : {p ∈ scaledBarP C 0 | p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = 0)} =
        (LinearMap.inl ℝ (V → ℝ) ℝ) '' binaryCube V := by
      ext ⟨x, θ⟩
      simp only [Set.mem_ofPred_eq, mem_scaledBarP_iff, zero_mul, Set.mem_image,
        LinearMap.inl_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, h0, hle0, _⟩, hxbin, _⟩
        exact ⟨x, hxbin, rfl, (le_antisymm hle0 h0).symm⟩
      · rintro ⟨x', hxbin, rfl, rfl⟩
        exact ⟨⟨binaryCube_subset_unitBox V hxbin, le_rfl, le_rfl, fun _ _ ↦ le_rfl⟩,
          hxbin, Or.inl rfl⟩
    rw [hright, hleft, unitBox_eq_convexHull_binaryCube, LinearMap.image_convexHull]
  · let L : ((V → ℝ) × ℝ) →ₗ[ℝ] ((V → ℝ) × ℝ) :=
      { toFun := fun p ↦ (p.1, flow * p.2)
        map_add' := fun p₁ p₂ ↦ by ext <;> simp [mul_add]
        map_smul' := fun c p ↦ by ext <;> simp; ring }
    have hL_bin : L '' barPBinary C =
        {p ∈ scaledBarP C flow | p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = flow)} := by
      ext ⟨x, θ⟩
      simp only [Set.mem_image, mem_barPBinary_iff, mem_barP_iff, Set.mem_ofPred_eq,
        mem_scaledBarP_iff, L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x', y⟩, ⟨⟨hx', hy0, hy1, hcuts⟩, hxbin, hy01⟩, rfl, rfl⟩
        refine ⟨⟨hx', mul_nonneg hflow_pos.le hy0, by nlinarith, fun S hS ↦
          mul_le_mul_of_nonneg_left (hcuts S hS) hflow_pos.le⟩, hxbin, ?_⟩
        rcases hy01 with rfl | rfl <;> [left; right] <;> ring
      · rintro ⟨⟨hx, hθ0, hθf, hcuts⟩, hxbin, hθ0f⟩
        refine ⟨(x, θ / flow), ⟨⟨hx, div_nonneg hθ0 hflow_pos.le,
          (div_le_one hflow_pos).mpr hθf, fun S hS ↦ (div_le_iff₀' hflow_pos).mpr (hcuts S hS)⟩,
          hxbin, ?_⟩, rfl, mul_div_cancel₀ θ hflow_pos.ne'⟩
        rcases hθ0f with rfl | rfl
        · left; simp
        · right; exact div_self hflow_pos.ne'
    calc scaledBarP C flow
        = L '' barP C := (image_scale_barP_eq_scaledBarP C hflow_pos).symm
      _ = L '' barPIntegerHull C := by rw [barP_aggCutFamily_eq_convexHull_binary q d hq hr]
      _ = convexHull ℝ (L '' barPBinary C) := by rw [barPIntegerHull_def, L.image_convexHull]
      _ = convexHull ℝ {p ∈ scaledBarP C flow | p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = flow)} := by
            rw [hL_bin]

end ScaledBarP

end Papers.arxiv_2409_04554
