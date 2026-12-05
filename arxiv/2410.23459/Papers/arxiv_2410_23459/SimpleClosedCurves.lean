module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 9", arXiv:2410.23459 (v1), https://arxiv.org/abs/2410.23459.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_23459.HanContractions

/-!
# Digital Simple Closed Curves, Uniform Connectedness, and Stability Collapse

Formalization of Subsections 3.8–3.12 and Section 4 of Laurence Boxer, *Remarks on Fixed Point
Assertions in Digital Topology, 9*, arXiv:2410.23459v1
(`10-30-24.tex`, lines 699–1123), reusing canonical `PaperLib`
carriers:
- `SimpleGraph.IsSimpleClosedCurve` (`PaperLib.Topology.Digital.LocalIsomorphism`)
- `SimpleGraph.digitalNeighborhood`, `SimpleGraph.DigitalContinuous`,
  `SimpleGraph.IsDigitalConnected` (`PaperLib.Topology.Digital.Continuity`)
- `SimpleGraph.digitalGridGraph` (`PaperLib.Topology.Digital.GridAdjacency`).

## Main declarations

- **Digital simple closed curves & $c_1$ constancy (§§3.8–3.10, `Papers.arxiv_2410_23459`)**:
  `IsDigitalSimpleClosedCurve`, `isDigitalSimpleClosedCurve_of_isSimpleClosedCurve`,
  `eq_of_isDigitalContraction_digitalGridGraph_one_lpMetricSpace`,
  `eq_of_lpDist_contraction_digitalGridGraph_one`,
  `range_subset_digitalNeighborhood_one_of_digitalGridGraph_one`,
  `image_subset_digitalNeighborhood_one_of_digitalGridGraph_one`,
  `ncard_digitalNeighborhood_one_eq_three_of_isDigitalSimpleClosedCurve`,
  `contractionComplexity_le_three_of_isDigitalSimpleClosedCurve`, `unitSquareCurve`,
  `isSimpleClosedCurve_unitSquareSeq`, `isDigitalSimpleClosedCurve_unitSquareCurve`.
- **7-point simple closed curve (`\label{fig:7ptSCC}`, §3.9)**: `sevenPointSeq`,
  `sevenPointSCC`, `ncard_sevenPointSCC`, `not_even_ncard_sevenPointSCC`,
  `isSimpleClosedCurve_sevenPointSeq`, `isDigitalSimpleClosedCurve_sevenPointSCC`,
  `digitalNeighborhood_sevenPointSCC_x4`, `ncard_digitalNeighborhood_sevenPointSCC_x4`.
- **Uniform $c_u$-connectedness & Han Fig. 4(c) / Theorem 5.3 critique (§3.11)**:
  `IsUniformlyCuConnected`, `eq_of_isUniformlyCuConnected_of_isDigitalContraction`,
  `isUniformlyCuConnected_hanCounterexampleSet`, `two_le_ncard_hanCounterexampleSet`,
  `contractionComplexity_hanCounterexampleSet_ne_one`, `hanFig4cPoints`, `hanFig4cSet`,
  `ncard_hanFig4cSet`, `isDigitalConnected_hanFig4cSet`, `hanFig4c_omitted_diagonals`,
  `hanFig4c_neighbor_card_z0`, `hanFig4c_neighbor_card_z4`,
  `not_isDigitalSimpleClosedCurve_hanFig4cSet`, `not_isSimpleClosedCurve_hanFig4cSet`,
  `mem_digitalNeighborhood_one_of_isSimpleClosedCurve`,
  `han5_3_attempt_fails_on_sevenPointSCC`.
- **Additive maps & midpoint-closed lattice collapse (§4)**: `IsAdditiveMap`,
  `eq_singleton_zero_of_midpoint_closed_intLattice`, `eq_singleton_zero_of_midpoint_closed_intSet`.

## Source correspondence

- §3.7 (lines 692–697): prose remark on finite vs. infinite digital images.
- §3.8 (`\label{Han4.2}`, lines 699–736): `IsDigitalSimpleClosedCurve`,
  `isDigitalSimpleClosedCurve_of_isSimpleClosedCurve`,
  `eq_of_isDigitalContraction_digitalGridGraph_one_lpMetricSpace`,
  `eq_of_lpDist_contraction_digitalGridGraph_one`,
  `range_subset_digitalNeighborhood_one_of_digitalGridGraph_one`,
  `image_subset_digitalNeighborhood_one_of_digitalGridGraph_one`.
- §3.9 (`\label{fig:7ptSCC}`, lines 737–775): `sevenPointSeq`, `sevenPointSCC`,
  `ncard_sevenPointSCC`, `not_even_ncard_sevenPointSCC`, `isSimpleClosedCurve_sevenPointSeq`,
  `isDigitalSimpleClosedCurve_sevenPointSCC`.
- §3.10 (`\label{correctHan4.4}`, lines 776–851): `digitalNeighborhood_sevenPointSCC_x4`,
  `ncard_digitalNeighborhood_sevenPointSCC_x4`,
  `ncard_digitalNeighborhood_one_eq_three_of_isDigitalSimpleClosedCurve`,
  `contractionComplexity_le_three_of_isDigitalSimpleClosedCurve`, `unitSquareCurve`,
  `isSimpleClosedCurve_unitSquareSeq`, `isDigitalSimpleClosedCurve_unitSquareCurve`.
- §3.11 (`\label{unifConnected}`, `\label{unifConnectedTriv}`, `\label{Han5.1}`,
  `\label{fig:ForHanRemark5.2}`, `\label{Han5.3}`, lines 853–995): `IsUniformlyCuConnected`,
  `eq_of_isUniformlyCuConnected_of_isDigitalContraction`,
  `isUniformlyCuConnected_hanCounterexampleSet`, `two_le_ncard_hanCounterexampleSet`,
  `contractionComplexity_hanCounterexampleSet_ne_one`, `hanFig4cPoints`, `hanFig4cSet`,
  `ncard_hanFig4cSet`, `isDigitalConnected_hanFig4cSet`, `hanFig4c_omitted_diagonals`,
  `hanFig4c_neighbor_card_z0`, `hanFig4c_neighbor_card_z4`,
  `not_isDigitalSimpleClosedCurve_hanFig4cSet`, `not_isSimpleClosedCurve_hanFig4cSet`,
  `mem_digitalNeighborhood_one_of_isSimpleClosedCurve`, `han5_3_attempt_fails_on_sevenPointSCC`.
- §3.12 (lines 996–1017): prose critique of undefined subset distance in the literature.
- §4 (`\label{Nawaz2.1}`, Proposition 4.2, lines 1019–1123): `IsAdditiveMap`,
  `eq_singleton_zero_of_midpoint_closed_intLattice`, `eq_singleton_zero_of_midpoint_closed_intSet`.

## Formalization notes

- `contractionComplexity_le_three_of_isDigitalSimpleClosedCurve` (`\label{correctHan4.4}`) is
  proved for all `u : ℕ`.
-/

public section

namespace Papers.arxiv_2410_23459

open Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Digital Simple Closed Curves and $c_1$-Connectedness Constancy -/

section SimpleClosedCurves

/-- A subset `X` is a `κ` digital simple closed curve if `X` is finite, `κ`-connected, has
`4 ≤ X.ncard`, and every vertex in `X` has exactly `2` `κ`-neighbors in `X`. -/
@[expose] def IsDigitalSimpleClosedCurve {α : Type*} (κ : SimpleGraph α) (X : Set α) : Prop :=
  X.Finite ∧ (κ.induce X).IsDigitalConnected ∧ 4 ≤ X.ncard ∧
    ∀ x ∈ X, {y ∈ X | κ.Adj x y}.ncard = 2

theorem isDigitalSimpleClosedCurve_def {α : Type*} (κ : SimpleGraph α) (X : Set α) :
    IsDigitalSimpleClosedCurve κ X = (X.Finite ∧ (κ.induce X).IsDigitalConnected ∧ 4 ≤ X.ncard ∧
      ∀ x ∈ X, {y ∈ X | κ.Adj x y}.ncard = 2) := rfl

@[simp, grind =] theorem isDigitalSimpleClosedCurve_iff {α : Type*} {κ : SimpleGraph α}
    {X : Set α} : IsDigitalSimpleClosedCurve κ X ↔ X.Finite ∧ (κ.induce X).IsDigitalConnected ∧
      4 ≤ X.ncard ∧ ∀ x ∈ X, {y ∈ X | κ.Adj x y}.ncard = 2 := Iff.rfl

/-- Bridge from canonical `SimpleGraph.IsSimpleClosedCurve` to `IsDigitalSimpleClosedCurve`. -/
theorem isDigitalSimpleClosedCurve_of_isSimpleClosedCurve {α : Type*} {G : SimpleGraph α}
    {l : ℕ} {s : Fin l → α} (hs : G.IsSimpleClosedCurve l s) :
    IsDigitalSimpleClosedCurve G (Set.range s) := by
  refine ⟨Set.finite_range s,
    (SimpleGraph.isDigitalConnected_iff_preconnected _).mpr hs.preconnected, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective s hs.2.1).symm, Nat.card_fin]
    exact hs.1
  · rintro _ ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs.1
    let e := Equiv.ofInjective s hs.2.1
    have hbij : {j : Fin (k + 4) | (SimpleGraph.cycleGraph (k + 4)).Adj i j} ≃
        {y ∈ Set.range s | G.Adj (s i) y} :=
      { toFun := fun j ↦ ⟨s j.1, ⟨j.1, rfl⟩, (hs.2.2 i j.1).mpr j.2⟩
        invFun := fun y ↦
          ⟨e.symm ⟨y.1, y.2.1⟩, (hs.2.2 i (e.symm ⟨y.1, y.2.1⟩)).mp (by
            have hy_eq : s (e.symm ⟨y.1, y.2.1⟩) = y.1 :=
              congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩)
            rw [hy_eq]; exact y.2.2)⟩
        left_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1)
        right_inv := fun y ↦ Subtype.ext
          (congrArg (Subtype.val : Set.range s → α) (e.apply_symm_apply ⟨y.1, y.2.1⟩)) }
    have hset : {j : Fin (k + 4) | (SimpleGraph.cycleGraph (k + 4)).Adj i j} =
        {i - 1, i + 1} := by
      ext j
      rw [Set.mem_ofPred_eq, SimpleGraph.cycleGraph_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ?_) (fun h1 ↦ Or.inr ?_),
        fun h ↦ h.elim (fun hj ↦ Or.inl ?_) (fun hj ↦ Or.inr ?_)⟩
      · rw [← h1]; abel
      · rw [← h1]; abel
      · rw [hj]; abel
      · rw [hj]; abel
    have hne : i - 1 ≠ i + 1 := by
      intro heq
      have h2 : (2 : Fin (k + 4)) = 0 := by
        calc (2 : Fin (k + 4)) = (i + 1) - (i - 1) := by abel
          _ = 0 := by rw [heq, sub_self]
      have hval : (2 : ℕ) % (k + 4) = 0 := congrArg Fin.val h2
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_coe_set_eq, hset,
      Set.ncard_pair hne]

/-- Every digital contraction on a $c_1$-connected $\ell_p$ digital metric space (`1 ≤ p`) is
constant. -/
theorem eq_of_isDigitalContraction_digitalGridGraph_one_lpMetricSpace {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {X : Set (Fin n → ℤ)}
    (hconn : ((SimpleGraph.digitalGridGraph n 1).induce X).IsDigitalConnected) {f : X → X}
    (hf : @IsDigitalContraction X (lpMetricSpace p X).toPseudoMetricSpace f) (a b : X) :
    f a = f b := by
  obtain ⟨γ, -, hγ1, hle⟩ := hf
  refine eq_of_isDigitalConnected_of_adj_eq hconn (fun x y hadj ↦ by_contra fun hne ↦ ?_) a b
  have h1 := one_le_dist_lpMetricSpace_of_ne p hne
  have hstep := hle x y
  rw [dist_lpMetricSpace_eq_one_of_digitalGridGraph_one p hadj, mul_one] at hstep
  linarith

/-- Raw real-exponent `lpDist` (`0 < p`) constancy on a $c_1$-connected digital image. -/
theorem eq_of_lpDist_contraction_digitalGridGraph_one {n : ℕ} {p : ℝ} (hp : 0 < p)
    {X : Set (Fin n → ℤ)}
    (hconn : ((SimpleGraph.digitalGridGraph n 1).induce X).IsDigitalConnected) {f : X → X}
    {γ : ℝ} (hγ : γ < 1) (hf : ∀ x y : X, lpDist p (f x).1 (f y).1 ≤ γ * lpDist p x.1 y.1)
    (a b : X) : f a = f b := by
  refine eq_of_isDigitalConnected_of_adj_eq hconn (fun x y hadj ↦ by_contra fun hne ↦ ?_) a b
  have h1 := one_le_lpDist_of_ne hp (Subtype.coe_ne_coe.mpr hne)
  have hstep := hf x y
  have hadj' : (SimpleGraph.digitalGridGraph n 1).Adj x.1 y.1 := hadj
  rw [lpDist_eq_one_of_digitalGridGraph_one hp hadj', mul_one] at hstep
  linarith

private lemma eq_of_isDigitalContraction_digitalGridGraph_one_euclidean {n : ℕ}
    {X : Set (Fin n → ℤ)}
    (hconn : ((SimpleGraph.digitalGridGraph n 1).induce X).IsDigitalConnected) {f : X → X}
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f) (a b : X) :
    f a = f b := by
  rw [euclideanMetricSpace_def] at hf
  exact eq_of_isDigitalContraction_digitalGridGraph_one_lpMetricSpace 2 hconn hf a b

/-- On a $c_1$ digital simple closed curve `X`, any Euclidean digital contraction `f : X → X`
fixing `x'` maps `X` into the radius-`1` neighborhood of `x'` (`\label{Han4.2}`). -/
theorem range_subset_digitalNeighborhood_one_of_digitalGridGraph_one {n : ℕ} {X : Set (Fin n → ℤ)}
    (hcurve : IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph n 1) X) {f : X → X}
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f) {x' : X}
    (hx' : Function.IsFixedPt f x') :
    Subtype.val '' Set.range f ⊆
      Subtype.val '' ((SimpleGraph.digitalGridGraph n 1).induce X).digitalNeighborhood x' 1 := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  rw [eq_of_isDigitalContraction_digitalGridGraph_one_euclidean hcurve.2.1 hf y x', hx'.eq,
    mem_image_induce_digitalNeighborhood_one x'.2]
  exact Or.inl rfl

/-- Ambient version of `range_subset_digitalNeighborhood_one_of_digitalGridGraph_one` for a
$c_1$-continuous ambient self-map `f` whose restriction to `X` is a Euclidean contraction fixing
`x'` (`\label{Han4.2}`). -/
theorem image_subset_digitalNeighborhood_one_of_digitalGridGraph_one {n : ℕ} {X : Set (Fin n → ℤ)}
    (hcurve : IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph n 1) X)
    {f : (Fin n → ℤ) → (Fin n → ℤ)}
    (hf_cont : IsDigitallyContinuousOn (SimpleGraph.digitalGridGraph n 1) X f)
    (hf : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace
      (hf_cont.1.restrict f X X))
    {x' : X} (hx' : Function.IsFixedPt (hf_cont.1.restrict f X X) x') :
    f '' X ⊆
      Subtype.val '' ((SimpleGraph.digitalGridGraph n 1).induce X).digitalNeighborhood x' 1 :=
  fun _ ⟨x, hxX, hfx⟩ ↦
    hfx ▸ range_subset_digitalNeighborhood_one_of_digitalGridGraph_one hcurve hf hx'
      ⟨hf_cont.1.restrict f X X ⟨x, hxX⟩, ⟨⟨x, hxX⟩, rfl⟩, rfl⟩

/-- Every vertex `x'` of a digital simple closed curve `(X, κ)` satisfies
`(Subtype.val '' (κ.induce X).digitalNeighborhood x' 1).ncard = 3`. -/
theorem ncard_digitalNeighborhood_one_eq_three_of_isDigitalSimpleClosedCurve {α : Type*}
    {κ : SimpleGraph α} {X : Set α} (hcurve : IsDigitalSimpleClosedCurve κ X) (x' : X) :
    (Subtype.val '' (κ.induce X).digitalNeighborhood x' 1).ncard = 3 := by
  have hset : Subtype.val '' (κ.induce X).digitalNeighborhood x' 1 =
      insert x'.1 {y ∈ X | κ.Adj x'.1 y} := by
    ext y
    simp only [mem_image_induce_digitalNeighborhood_one x'.2, Set.mem_insert_iff, Set.mem_ofPred_eq]
  have hnotMem : x'.1 ∉ {y ∈ X | κ.Adj x'.1 y} := fun h ↦ κ.loopless.irrefl x'.1 h.2
  have hfin_nbhd : {y ∈ X | κ.Adj x'.1 y}.Finite := hcurve.1.subset fun _ hy ↦ hy.1
  rw [hset, Set.ncard_insert_of_notMem hnotMem hfin_nbhd, hcurve.2.2.2 x'.1 x'.2]

/-- Repaired Han Theorem 4.4 (`\label{correctHan4.4}`): on any $c_u$ digital simple closed curve `X`
whose Euclidean contractions fixing `x'` map `X` into the radius-`1` $c_u$-neighborhood of `x'`,
`contractionComplexity n X ≤ 3`. -/
theorem contractionComplexity_le_three_of_isDigitalSimpleClosedCurve {n u : ℕ}
    {X : Set (Fin n → ℤ)}
    (hcurve : IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph n u) X)
    (hrange : ∀ (f : X → X) (x' : X),
      @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f →
      Function.IsFixedPt f x' → Subtype.val '' Set.range f ⊆
        Subtype.val '' ((SimpleGraph.digitalGridGraph n u).induce X).digitalNeighborhood x' 1) :
    contractionComplexity n X ≤ 3 := by
  have hnt : X.Nontrivial := exists_ne_of_one_lt_ncard hcurve.1 (by have := hcurve.2.2.1; omega)
  refine csSup_le ⟨1, one_mem_contractionComplexitySet_of_nontrivial hnt⟩ fun m hm ↦ ?_
  obtain ⟨-, f, hf, hgt, -⟩ := hm
  obtain ⟨x', hx', -⟩ := existsUnique_fixedPt_euclidean_of_isDigitalContraction hnt.nonempty hf
  obtain ⟨a₀, b₀, -, hS_eq⟩ := Set.ncard_eq_two.mp (hcurve.2.2.2 x'.1 x'.2)
  have ha₀ : a₀ ∈ {y ∈ X | (SimpleGraph.digitalGridGraph n u).Adj x'.1 y} :=
    hS_eq ▸ Set.mem_insert a₀ _
  have hb₀ : b₀ ∈ {y ∈ X | (SimpleGraph.digitalGridGraph n u).Adj x'.1 y} :=
    hS_eq ▸ Set.mem_insert_of_mem a₀ (Set.mem_singleton b₀)
  let a : X := ⟨a₀, ha₀.1⟩
  let b : X := ⟨b₀, hb₀.1⟩
  have hax' : a ≠ x' :=
    Subtype.coe_ne_coe.mp ((SimpleGraph.digitalGridGraph n u).ne_of_adj ha₀.2).symm
  have hbx' : b ≠ x' :=
    Subtype.coe_ne_coe.mp ((SimpleGraph.digitalGridGraph n u).ne_of_adj hb₀.2).symm
  have hf_mem : ∀ z : X, f z = x' ∨ f z = a ∨ f z = b := fun z ↦ by
    have hz := hrange f x' hf hx' ⟨f z, ⟨z, rfl⟩, rfl⟩
    rw [mem_image_induce_digitalNeighborhood_one x'.2] at hz
    rcases hz with hzx | ⟨hzX, hadj⟩
    · exact Or.inl (Subtype.ext hzx)
    · have hmem : (f z).1 ∈ ({a₀, b₀} : Set (Fin n → ℤ)) :=
        hS_eq ▸ ⟨hzX, hadj⟩
      rcases hmem with hza | hzb
      exacts [.inr (.inl (Subtype.ext hza)), .inr (.inr (Subtype.ext hzb))]
  have hne_self : ∀ z : X, z ≠ x' → f z ≠ z := fun z hz h ↦ by
    have hlt := dist_toEuclidean_lt_of_isDigitalContraction hf hz
    rw [h, hx'.eq] at hlt
    exact lt_irrefl _ hlt
  have hnot_swap : ¬ (f a = b ∧ f b = a) := fun ⟨hfab, hfba⟩ ↦ by
    have hlt1 := dist_toEuclidean_lt_of_isDigitalContraction hf hax'
    have hlt2 := dist_toEuclidean_lt_of_isDigitalContraction hf hbx'
    rw [hfab, hx'.eq] at hlt1
    rw [hfba, hx'.eq] at hlt2
    exact lt_asymm hlt1 hlt2
  have hfa : f a = x' ∨ f a = b := (hf_mem a).imp_right fun h ↦ h.resolve_left (hne_self a hax')
  have hfb : f b = x' ∨ f b = a := (hf_mem b).imp_right fun h ↦ h.resolve_right (hne_self b hbx')
  have hf2_a : f (f a) = x' := hfa.elim (fun h ↦ by rw [h, hx'.eq]) fun hfab ↦
    hfb.elim (fun hbx ↦ by rw [hfab, hbx]) fun hfba ↦ (hnot_swap ⟨hfab, hfba⟩).elim
  have hf2_b : f (f b) = x' := hfb.elim (fun h ↦ by rw [h, hx'.eq]) fun hfba ↦
    hfa.elim (fun hax ↦ by rw [hfba, hax]) fun hfab ↦ (hnot_swap ⟨hfab, hfba⟩).elim
  have hf3 : Set.range (f^[3]) ⊆ {x'} := fun _ ⟨z, hz⟩ ↦ hz ▸ by
    change f (f (f z)) = x'
    rcases hf_mem z with hz' | hz' | hz' <;> simp only [hz', hx'.eq, hf2_a, hf2_b]
  by_contra hgt3
  have hsub_sing : Set.range (f^[m - 1]) ⊆ {x'} :=
    (range_iterate_antitone f (by omega : 3 ≤ m - 1)).trans hf3
  exact not_lt_of_ge ((Set.encard_le_encard hsub_sing).trans (by simp)) hgt

/-- Circular parametrization of the four-point unit square
`{![0, 0], ![1, 0], ![1, 1], ![0, 1]}`. -/
@[expose] def unitSquareSeq : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- Four-point unit square `{![0, 0], ![1, 0], ![1, 1], ![0, 1]} ⊆ Fin 2 → ℤ`. -/
@[expose] def unitSquareCurve : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1], ![0, 1]}

theorem unitSquareCurve_def : unitSquareCurve = {![0, 0], ![1, 0], ![1, 1], ![0, 1]} := rfl

theorem unitSquareCurve_eq_range : Set.range unitSquareSeq = unitSquareCurve := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, unitSquareSeq, unitSquareCurve_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

/-- `unitSquareSeq` is a canonical `c_1` simple closed curve (`SimpleGraph.IsSimpleClosedCurve`). -/
theorem isSimpleClosedCurve_unitSquareSeq :
    (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 4 unitSquareSeq := by
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> revert h <;> decide
  · rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_two, SimpleGraph.cycleGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- The planar unit square `unitSquareCurve` is a $c_1$ digital simple closed curve. -/
theorem isDigitalSimpleClosedCurve_unitSquareCurve :
    IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph 2 1) unitSquareCurve := by
  rw [← unitSquareCurve_eq_range]
  exact isDigitalSimpleClosedCurve_of_isSimpleClosedCurve isSimpleClosedCurve_unitSquareSeq

end SimpleClosedCurves

/-! ### 2. Exact 7-Point Simple Closed Curve (`\label{fig:7ptSCC}`) -/

section SevenPointSCC

/-- Exact circular vertex sequence from Figure `\label{fig:7ptSCC}` (`7ptSCC.eps.png`):
`x₀=(0,0), x₁=(1,1), x₂=(2,2), x₃=(1,3), x₄=(0,3), x₅=(-1,2), x₆=(-1,1)`. -/
@[expose] def sevenPointSeq : Fin 7 → Fin 2 → ℤ :=
  ![![0, 0], ![1, 1], ![2, 2], ![1, 3], ![0, 3], ![-1, 2], ![-1, 1]]

theorem sevenPointSeq_def :
    sevenPointSeq = ![![0, 0], ![1, 1], ![2, 2], ![1, 3], ![0, 3], ![-1, 2], ![-1, 1]] := rfl

/-- Seven-point planar digital image from Figure `\label{fig:7ptSCC}` forming a $c_2$ simple closed
curve of odd cardinality. -/
@[expose] def sevenPointSCC : Set (Fin 2 → ℤ) :=
  {![0, 0], ![1, 1], ![2, 2], ![1, 3], ![0, 3], ![-1, 2], ![-1, 1]}

theorem sevenPointSCC_def : sevenPointSCC =
    {![0, 0], ![1, 1], ![2, 2], ![1, 3], ![0, 3], ![-1, 2], ![-1, 1]} := rfl

theorem sevenPointSCC_eq_range : Set.range sevenPointSeq = sevenPointSCC := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, sevenPointSeq, sevenPointSCC_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

private def sevenPointFinset : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 1], ![2, 2], ![1, 3], ![0, 3], ![-1, 2], ![-1, 1]}

private lemma coe_sevenPointFinset : (sevenPointFinset : Set (Fin 2 → ℤ)) = sevenPointSCC := by
  ext x; simp only [sevenPointFinset, sevenPointSCC_def, coe_insert, coe_singleton]

/-- `sevenPointSeq` is a canonical `c_2` simple closed curve (`SimpleGraph.IsSimpleClosedCurve`). -/
theorem isSimpleClosedCurve_sevenPointSeq :
    (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 7 sevenPointSeq := by
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> revert h <;> decide
  · rw [digitalGridGraph_self_adj_iff, Fin.forall_fin_two, SimpleGraph.cycleGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- The planar digital image `sevenPointSCC` is a $c_2$ digital simple closed curve. -/
theorem isDigitalSimpleClosedCurve_sevenPointSCC :
    IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph 2 2) sevenPointSCC := by
  rw [← sevenPointSCC_eq_range]
  exact isDigitalSimpleClosedCurve_of_isSimpleClosedCurve isSimpleClosedCurve_sevenPointSeq

/-- The planar digital image `sevenPointSCC` has cardinality `7`. -/
theorem ncard_sevenPointSCC : sevenPointSCC.ncard = 7 := by
  rw [← coe_sevenPointFinset, Set.ncard_coe_finset]; decide

/-- The cardinality of `sevenPointSCC` is not even (counterexample to Han's Lemma 4.3). -/
theorem not_even_ncard_sevenPointSCC : ¬ Even sevenPointSCC.ncard := by
  rw [ncard_sevenPointSCC]; decide

/-- Membership of `![0, 3]` in `sevenPointSCC`. -/
theorem mem_sevenPointSCC_x4 : ![0, 3] ∈ sevenPointSCC := by simp [sevenPointSCC_def]

/-- Exact radius-`1` $c_2$-neighborhood of `x₄ = (0, 3)` in `sevenPointSCC` is
`{x₃, x₄, x₅} = {(1, 3), (0, 3), (-1, 2)}` (`10-30-24.tex:833-834`). -/
theorem digitalNeighborhood_sevenPointSCC_x4 :
    Subtype.val '' ((SimpleGraph.digitalGridGraph 2 2).induce sevenPointSCC).digitalNeighborhood
      ⟨![0, 3], mem_sevenPointSCC_x4⟩ 1 = {![1, 3], ![0, 3], ![-1, 2]} := by
  have hfin : insert ![0, 3] (sevenPointFinset.filter
      fun y ↦ ![0, 3] ≠ y ∧ ∀ j : Fin 2, |![0, 3] j - y j| ≤ 1) =
      ({![1, 3], ![0, 3], ![-1, 2]} : Finset (Fin 2 → ℤ)) := by decide
  ext y
  rw [mem_image_induce_digitalNeighborhood_one mem_sevenPointSCC_x4,
    ← coe_sevenPointFinset, mem_coe, digitalGridGraph_self_adj_iff]
  simpa only [mem_insert, mem_filter, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_singleton] using (congrArg (y ∈ ·) hfin).to_iff

/-- The radius-`1` $c_2$-neighborhood of `x₄ = (0, 3)` in `sevenPointSCC` has cardinality `3`. -/
theorem ncard_digitalNeighborhood_sevenPointSCC_x4 :
    (Subtype.val '' ((SimpleGraph.digitalGridGraph 2 2).induce sevenPointSCC).digitalNeighborhood
      ⟨![0, 3], mem_sevenPointSCC_x4⟩ 1).ncard = 3 :=
  ncard_digitalNeighborhood_one_eq_three_of_isDigitalSimpleClosedCurve
    isDigitalSimpleClosedCurve_sevenPointSCC _

end SevenPointSCC

/-! ### 3. Uniform $c_u$-Connectedness, Critique of Han Fig. 4(c), and Han 5.3 -/

section UniformConnectednessAndHanCritiques

/-- Uniform $c_u$-connectedness (`\label{unifConnected}`): $c_u$-connected and $c_u$-adjacent
pairs have Euclidean distance `√u`. -/
@[expose] def IsUniformlyCuConnected (n u : ℕ) (X : Set (Fin n → ℤ)) : Prop :=
  ((SimpleGraph.digitalGridGraph n u).induce X).IsDigitalConnected ∧
    ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.digitalGridGraph n u).Adj x y →
      dist (toEuclidean x) (toEuclidean y) = Real.sqrt u

theorem isUniformlyCuConnected_def (n u : ℕ) (X : Set (Fin n → ℤ)) :
    IsUniformlyCuConnected n u X =
      (((SimpleGraph.digitalGridGraph n u).induce X).IsDigitalConnected ∧
        ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.digitalGridGraph n u).Adj x y →
          dist (toEuclidean x) (toEuclidean y) = Real.sqrt u) := rfl

@[simp, grind =] theorem isUniformlyCuConnected_iff {n u : ℕ} {X : Set (Fin n → ℤ)} :
    IsUniformlyCuConnected n u X ↔
      ((SimpleGraph.digitalGridGraph n u).induce X).IsDigitalConnected ∧
        ∀ x ∈ X, ∀ y ∈ X, (SimpleGraph.digitalGridGraph n u).Adj x y →
          dist (toEuclidean x) (toEuclidean y) = Real.sqrt u := Iff.rfl

/-- Every $c_u$-continuous Euclidean digital contraction on a uniformly $c_u$-connected digital
image is constant (`\label{unifConnectedTriv}`). -/
theorem eq_of_isUniformlyCuConnected_of_isDigitalContraction {n u : ℕ} {X : Set (Fin n → ℤ)}
    (hunif : IsUniformlyCuConnected n u X) {f : X → X}
    (hf_cont : ((SimpleGraph.digitalGridGraph n u).induce X).DigitalContinuous
      ((SimpleGraph.digitalGridGraph n u).induce X) f)
    (hf_contr : @IsDigitalContraction X (euclideanMetricSpace X).toPseudoMetricSpace f)
    (a b : X) : f a = f b := by
  refine eq_of_isDigitalConnected_of_adj_eq hunif.1 (fun x y hadj ↦ by_contra fun hne ↦ ?_) a b
  have hxy : x ≠ y := Subtype.coe_ne_coe.mp ((SimpleGraph.digitalGridGraph n u).ne_of_adj hadj)
  have hadj_f : (SimpleGraph.digitalGridGraph n u).Adj (f x).1 (f y).1 := by
    rcases SimpleGraph.adjOrEq_iff.mp
        (digitalContinuous_induce_iff_adjOrEq.mp hf_cont x y hadj) with hadj' | heq
    · exact hadj'
    · exact (hne (Subtype.ext heq)).elim
  have hlt := dist_toEuclidean_lt_of_isDigitalContraction hf_contr hxy
  rw [hunif.2 (f x).1 (f x).2 (f y).1 (f y).2 hadj_f, hunif.2 x.1 x.2 y.1 y.2 hadj] at hlt
  exact lt_irrefl _ hlt

/-- The three-point counterexample `hanCounterexampleSet` is uniformly $c_5$-connected. -/
theorem isUniformlyCuConnected_hanCounterexampleSet :
    IsUniformlyCuConnected 5 5 hanCounterexampleSet := by
  have hd02 : dist (toEuclidean hanCounterexampleX0) (toEuclidean hanCounterexampleX2) =
      Real.sqrt (5 : ℕ) := by
    simpa [euclideanMetricSpace_dist_toEuclidean] using dist_hanCounterexample_pt0_pt2
  have hd12 : dist (toEuclidean hanCounterexampleX1) (toEuclidean hanCounterexampleX2) =
      Real.sqrt (5 : ℕ) := by
    simpa [euclideanMetricSpace_dist_toEuclidean] using dist_hanCounterexample_pt1_pt2
  refine ⟨isDigitalConnected_hanCounterexampleSet, ?_⟩
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hadj
  exacts [((SimpleGraph.digitalGridGraph 5 5).loopless.irrefl _ hadj).elim,
    (not_digitalGridGraph_hanCounterexample_x0_x1 hadj).elim, hd02,
    (not_digitalGridGraph_hanCounterexample_x0_x1 hadj.symm).elim,
    ((SimpleGraph.digitalGridGraph 5 5).loopless.irrefl _ hadj).elim, hd12,
    (by rwa [dist_comm]), (by rwa [dist_comm]),
    ((SimpleGraph.digitalGridGraph 5 5).loopless.irrefl _ hadj).elim]

/-- The digital image `hanCounterexampleSet` satisfies `2 ≤ hanCounterexampleSet.ncard`. -/
theorem two_le_ncard_hanCounterexampleSet : 2 ≤ hanCounterexampleSet.ncard := by
  rw [ncard_hanCounterexampleSet]; decide

/-- Contraction complexity of `hanCounterexampleSet` is strictly greater than `1` (refuting
Han's Assertion 5.1, `\label{Han5.1}`). -/
theorem contractionComplexity_hanCounterexampleSet_ne_one :
    contractionComplexity 5 hanCounterexampleSet ≠ 1 := by
  rw [contractionComplexity_hanCounterexampleSet]; decide

/-- Exact nine-point vertex sequence from Figure `\label{fig:ForHanRemark5.2}`
(`ForHanRemark5.2.eps.png`):
`z₀=(1,0), z₁=(2,1), z₂=(2,2), z₃=(2,3), z₄=(1,3), z₅=(0,3), z₆=(0,2), z₇=(0,1), z₈=(0,0)`. -/
@[expose] def hanFig4cPoints : Fin 9 → Fin 2 → ℤ :=
  ![![1, 0], ![2, 1], ![2, 2], ![2, 3], ![1, 3], ![0, 3], ![0, 2], ![0, 1], ![0, 0]]

theorem hanFig4cPoints_def : hanFig4cPoints =
    ![![1, 0], ![2, 1], ![2, 2], ![2, 3], ![1, 3], ![0, 3], ![0, 2], ![0, 1], ![0, 0]] := rfl

/-- The nine-point digital image from Figure `\label{fig:ForHanRemark5.2}`
(`ForHanRemark5.2.eps.png`). -/
@[expose] def hanFig4cSet : Set (Fin 2 → ℤ) :=
  {![1, 0], ![2, 1], ![2, 2], ![2, 3], ![1, 3], ![0, 3], ![0, 2], ![0, 1], ![0, 0]}

theorem hanFig4cSet_def : hanFig4cSet =
    {![1, 0], ![2, 1], ![2, 2], ![2, 3], ![1, 3], ![0, 3], ![0, 2], ![0, 1], ![0, 0]} := rfl

theorem hanFig4cSet_eq_range : Set.range hanFig4cPoints = hanFig4cSet := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, hanFig4cPoints, hanFig4cSet_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

private def hanFig4cFinset : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![2, 1], ![2, 2], ![2, 3], ![1, 3], ![0, 3], ![0, 2], ![0, 1], ![0, 0]}

private lemma coe_hanFig4cFinset : (hanFig4cFinset : Set (Fin 2 → ℤ)) = hanFig4cSet := by
  ext x; simp only [hanFig4cFinset, hanFig4cSet_def, coe_insert, coe_singleton]

/-- `hanFig4cSet` has cardinality `9`. -/
theorem ncard_hanFig4cSet : hanFig4cSet.ncard = 9 := by
  rw [← coe_hanFig4cFinset, Set.ncard_coe_finset]; decide

/-- `hanFig4cSet` is `c_2`-connected. -/
theorem isDigitalConnected_hanFig4cSet :
    ((SimpleGraph.digitalGridGraph 2 2).induce hanFig4cSet).IsDigitalConnected := by
  have hstep : ∀ i : Fin 8,
      (SimpleGraph.digitalGridGraph 2 2).Adj
        (hanFig4cPoints i.castSucc) (hanFig4cPoints i.succ) := fun i ↦ by
    rw [digitalGridGraph_self_adj_iff, Fin.forall_fin_two]
    fin_cases i <;> decide
  have hmem : ∀ i : Fin 9, hanFig4cPoints i ∈ hanFig4cSet := fun i ↦ by
    rw [← hanFig4cSet_eq_range]; exact ⟨i, rfl⟩
  have hreach0 : ∀ k : ℕ, (hk : k < 9) →
      ((SimpleGraph.digitalGridGraph 2 2).induce hanFig4cSet).Reachable
        ⟨hanFig4cPoints 0, hmem 0⟩ ⟨hanFig4cPoints ⟨k, hk⟩, hmem ⟨k, hk⟩⟩ := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hadj : ((SimpleGraph.digitalGridGraph 2 2).induce hanFig4cSet).Adj
          ⟨hanFig4cPoints ⟨k, by omega⟩, hmem _⟩
          ⟨hanFig4cPoints ⟨k + 1, hk⟩, hmem _⟩ := hstep ⟨k, by omega⟩
      exact (ih (by omega)).trans hadj.reachable
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  intro u v
  have hu : u.1 ∈ Set.range hanFig4cPoints := hanFig4cSet_eq_range.symm ▸ u.2
  have hv : v.1 ∈ Set.range hanFig4cPoints := hanFig4cSet_eq_range.symm ▸ v.2
  obtain ⟨iu, hiu⟩ := hu
  obtain ⟨iv, hiv⟩ := hv
  have hru : ((SimpleGraph.digitalGridGraph 2 2).induce hanFig4cSet).Reachable
      ⟨hanFig4cPoints 0, hmem 0⟩ u := by
    simpa [Subtype.ext_iff, hiu] using hreach0 iu.1 iu.2
  have hrv : ((SimpleGraph.digitalGridGraph 2 2).induce hanFig4cSet).Reachable
      ⟨hanFig4cPoints 0, hmem 0⟩ v := by
    simpa [Subtype.ext_iff, hiv] using hreach0 iv.1 iv.2
  exact hru.symm.trans hrv

/-- The four diagonal `c_2`-adjacencies (`z_0–z_1`, `z_0–z_7`, `z_2–z_4`, `z_4–z_6`) present in the
right panel of Figure `\label{fig:ForHanRemark5.2}` (`ForHanRemark5.2.eps.png`) and omitted in
Han's Figure 4(c), none of which are `c_1`-adjacencies. -/
theorem hanFig4c_omitted_diagonals :
    ((SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 0) (hanFig4cPoints 1) ∧
      ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (hanFig4cPoints 0) (hanFig4cPoints 1)) ∧
    ((SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 0) (hanFig4cPoints 7) ∧
      ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (hanFig4cPoints 0) (hanFig4cPoints 7)) ∧
    ((SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 2) (hanFig4cPoints 4) ∧
      ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (hanFig4cPoints 2) (hanFig4cPoints 4)) ∧
    ((SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 4) (hanFig4cPoints 6) ∧
      ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (hanFig4cPoints 4) (hanFig4cPoints 6)) := by
  simp only [digitalGridGraph_self_adj_iff, digitalGridGraph_one_adj_iff_sum_abs,
    Fin.forall_fin_two, Fin.sum_univ_two]
  decide

/-- Vertex `z₀ = (1, 0)` of `hanFig4cSet` has `3` `c_2`-neighbors (`z₁, z₇, z₈`). -/
theorem hanFig4c_neighbor_card_z0 :
    {y ∈ hanFig4cSet | (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 0) y}.ncard = 3 := by
  have hfin : hanFig4cFinset.filter
      (fun y ↦ hanFig4cPoints 0 ≠ y ∧ ∀ j : Fin 2, |hanFig4cPoints 0 j - y j| ≤ 1) =
      ({![2, 1], ![0, 1], ![0, 0]} : Finset (Fin 2 → ℤ)) := by decide
  have hset : {y ∈ hanFig4cSet | (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 0) y} =
      (({![2, 1], ![0, 1], ![0, 0]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext y
    change y ∈ hanFig4cSet ∧ (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 0) y ↔
      y ∈ (({![2, 1], ![0, 1], ![0, 0]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))
    rw [← coe_hanFig4cFinset, mem_coe, mem_coe, digitalGridGraph_self_adj_iff]
    simpa only [mem_filter] using (congrArg (y ∈ ·) hfin).to_iff
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Vertex `z₄ = (1, 3)` of `hanFig4cSet` has `4` `c_2`-neighbors (`z₂, z₃, z₅, z₆`). -/
theorem hanFig4c_neighbor_card_z4 :
    {y ∈ hanFig4cSet | (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 4) y}.ncard = 4 := by
  have hfin : hanFig4cFinset.filter
      (fun y ↦ hanFig4cPoints 4 ≠ y ∧ ∀ j : Fin 2, |hanFig4cPoints 4 j - y j| ≤ 1) =
      ({![2, 2], ![2, 3], ![0, 3], ![0, 2]} : Finset (Fin 2 → ℤ)) := by decide
  have hset : {y ∈ hanFig4cSet | (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 4) y} =
      (({![2, 2], ![2, 3], ![0, 3], ![0, 2]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext y
    change y ∈ hanFig4cSet ∧ (SimpleGraph.digitalGridGraph 2 2).Adj (hanFig4cPoints 4) y ↔
      y ∈ (({![2, 2], ![2, 3], ![0, 3], ![0, 2]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))
    rw [← coe_hanFig4cFinset, mem_coe, mem_coe, digitalGridGraph_self_adj_iff]
    simpa only [mem_filter] using (congrArg (y ∈ ·) hfin).to_iff
  rw [hset, Set.ncard_coe_finset]
  decide

/-- `hanFig4cSet` is NOT a `c_2` digital simple closed curve (`\label{fig:ForHanRemark5.2}`). -/
theorem not_isDigitalSimpleClosedCurve_hanFig4cSet :
    ¬ IsDigitalSimpleClosedCurve (SimpleGraph.digitalGridGraph 2 2) hanFig4cSet := by
  intro hcurve
  have hz0 : hanFig4cPoints 0 ∈ hanFig4cSet := hanFig4cSet_eq_range ▸ ⟨0, rfl⟩
  have hdeg := hcurve.2.2.2 (hanFig4cPoints 0) hz0
  rw [hanFig4c_neighbor_card_z0] at hdeg
  omega

/-- No circular ordering of `hanFig4cSet` satisfies `SimpleGraph.IsSimpleClosedCurve` under
`digitalGridGraph 2 2`. -/
theorem not_isSimpleClosedCurve_hanFig4cSet :
    ¬ ∃ (l : ℕ) (s : Fin l → Fin 2 → ℤ),
      Set.range s = hanFig4cSet ∧
        (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve l s := by
  rintro ⟨l, s, hrange, hs⟩
  apply not_isDigitalSimpleClosedCurve_hanFig4cSet
  rw [← hrange]
  exact isDigitalSimpleClosedCurve_of_isSimpleClosedCurve hs

private lemma mem_digitalNeighborhood_one_of_isSimpleClosedCurve_add {α : Type*} {G : SimpleGraph α}
    {k : ℕ} {s : Fin (k + 4) → α} (hs : G.IsSimpleClosedCurve (k + 4) s) :
    let i0 : Fin (k + 4) := ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 3) hs.1⟩
    let i1 : Fin (k + 4) := ⟨1, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hs.1⟩
    let i2 : Fin (k + 4) :=
      ⟨2, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hs.1⟩
    s i0 ∈ Subtype.val '' (G.induce (Set.range s)).digitalNeighborhood ⟨s i1, ⟨i1, rfl⟩⟩ 1 ∧
      s i2 ∈ Subtype.val '' (G.induce (Set.range s)).digitalNeighborhood ⟨s i1, ⟨i1, rfl⟩⟩ 1 := by
  dsimp only
  let i0 : Fin (k + 4) := ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 3) hs.1⟩
  let i1 : Fin (k + 4) := ⟨1, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hs.1⟩
  let i2 : Fin (k + 4) :=
    ⟨2, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hs.1⟩
  have hi0 : i0 = 0 := Fin.ext rfl
  have hi1 : i1 = 1 := Fin.ext rfl
  have hi2 : i2 = 2 := Fin.ext rfl
  have hadj10 : G.Adj (s i1) (s i0) := (hs.2.2 i1 i0).mpr (by
    rw [SimpleGraph.cycleGraph_adj, hi0, hi1]
    exact Or.inl (sub_zero 1))
  have hadj12 : G.Adj (s i1) (s i2) := (hs.2.2 i1 i2).mpr (by
    rw [SimpleGraph.cycleGraph_adj, hi1, hi2]
    exact Or.inr (by rw [show (2 : Fin (k + 4)) = 1 + 1 from rfl, add_sub_cancel_right]))
  refine ⟨?_, ?_⟩
  · rw [mem_image_induce_digitalNeighborhood_one (⟨i1, rfl⟩ : s i1 ∈ Set.range s)]
    exact Or.inr ⟨⟨i0, rfl⟩, hadj10⟩
  · rw [mem_image_induce_digitalNeighborhood_one (⟨i1, rfl⟩ : s i1 ∈ Set.range s)]
    exact Or.inr ⟨⟨i2, rfl⟩, hadj12⟩

/-- On any simple closed curve `G.IsSimpleClosedCurve l s`, both `s 0` and `s 2` belong to the
radius-`1` neighborhood of `s 1` (`10-30-24.tex:962-963`). -/
theorem mem_digitalNeighborhood_one_of_isSimpleClosedCurve {α : Type*} {G : SimpleGraph α}
    {l : ℕ} {s : Fin l → α} (hs : G.IsSimpleClosedCurve l s) :
    let i0 : Fin l := ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 3) hs.1⟩
    let i1 : Fin l := ⟨1, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hs.1⟩
    let i2 : Fin l :=
      ⟨2, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hs.1⟩
    s i0 ∈ Subtype.val '' (G.induce (Set.range s)).digitalNeighborhood ⟨s i1, ⟨i1, rfl⟩⟩ 1 ∧
      s i2 ∈ Subtype.val '' (G.induce (Set.range s)).digitalNeighborhood ⟨s i1, ⟨i1, rfl⟩⟩ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs.1
  exact mem_digitalNeighborhood_one_of_isSimpleClosedCurve_add hs

/-- Critique of Han's attempted proof of Assertion `\label{Han5.3}` (`10-30-24.tex:974-994`):
on `sevenPointSCC`, `1 ≤ dist x₂ x₃ ≤ dist x₁ x₂ ≤ √2` holds, yet any map `f : sevenPointSCC →
sevenPointSCC` satisfying `f x₀ = x₄`, `f x₁ = x₂`, `f x₂ = x₃`, `f x₃ = x₃` violates distance
decrease both at `(x₁, x₂)` and at `(x₀, x₁)`. -/
theorem han5_3_attempt_fails_on_sevenPointSCC (f : sevenPointSCC → sevenPointSCC)
    (hx0 : (f ⟨sevenPointSeq 0, sevenPointSCC_eq_range ▸ ⟨0, rfl⟩⟩).1 = sevenPointSeq 4)
    (hx1 : (f ⟨sevenPointSeq 1, sevenPointSCC_eq_range ▸ ⟨1, rfl⟩⟩).1 = sevenPointSeq 2)
    (hx2 : (f ⟨sevenPointSeq 2, sevenPointSCC_eq_range ▸ ⟨2, rfl⟩⟩).1 = sevenPointSeq 3) :
    (dist (toEuclidean (sevenPointSeq 1)) (toEuclidean (sevenPointSeq 2)) = Real.sqrt 2 ∧
      dist (toEuclidean (sevenPointSeq 2)) (toEuclidean (sevenPointSeq 3)) = Real.sqrt 2) ∧
    (¬ dist (toEuclidean (f ⟨sevenPointSeq 1, sevenPointSCC_eq_range ▸ ⟨1, rfl⟩⟩).1)
          (toEuclidean (f ⟨sevenPointSeq 2, sevenPointSCC_eq_range ▸ ⟨2, rfl⟩⟩).1) <
        dist (toEuclidean (sevenPointSeq 1)) (toEuclidean (sevenPointSeq 2))) ∧
    (dist (toEuclidean (sevenPointSeq 0)) (toEuclidean (sevenPointSeq 1)) <
      dist (toEuclidean (f ⟨sevenPointSeq 0, sevenPointSCC_eq_range ▸ ⟨0, rfl⟩⟩).1)
        (toEuclidean (f ⟨sevenPointSeq 1, sevenPointSCC_eq_range ▸ ⟨1, rfl⟩⟩).1)) := by
  have hd01 : dist (toEuclidean (sevenPointSeq 0)) (toEuclidean (sevenPointSeq 1)) =
      Real.sqrt 2 := by
    rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    simp [sevenPointSeq, Real.dist_eq]; norm_num
  have hd12 : dist (toEuclidean (sevenPointSeq 1)) (toEuclidean (sevenPointSeq 2)) =
      Real.sqrt 2 := by
    rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    simp [sevenPointSeq, Real.dist_eq]; norm_num
  have hd23 : dist (toEuclidean (sevenPointSeq 2)) (toEuclidean (sevenPointSeq 3)) =
      Real.sqrt 2 := by
    rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    simp [sevenPointSeq, Real.dist_eq]; norm_num
  have hd42 : dist (toEuclidean (sevenPointSeq 4)) (toEuclidean (sevenPointSeq 2)) =
      Real.sqrt 5 := by
    rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    simp [sevenPointSeq, Real.dist_eq]; norm_num
  refine ⟨⟨hd12, hd23⟩, ?_, ?_⟩
  · rw [hx1, hx2, hd23, hd12]; exact lt_irrefl _
  · rw [hx0, hx1, hd01, hd42]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end UniformConnectednessAndHanCritiques

/-! ### 4. Additive Maps and Midpoint-Closed Integer Lattice Domains -/

section StabilityDomainCollapse

/-- Additivity of `f : A → B`: `f (x + y) = f x + f y` for all `x, y : A`. -/
@[expose] def IsAdditiveMap {A B : Type*} [Add A] [Add B] (f : A → B) : Prop :=
  ∀ x y : A, f (x + y) = f x + f y

theorem isAdditiveMap_def {A B : Type*} [Add A] [Add B] (f : A → B) :
    IsAdditiveMap f = (∀ x y : A, f (x + y) = f x + f y) := rfl

@[simp, grind =] theorem isAdditiveMap_iff {A B : Type*} [Add A] [Add B] {f : A → B} :
    IsAdditiveMap f ↔ ∀ x y : A, f (x + y) = f x + f y := Iff.rfl

/-- Any subset `X ⊆ ι → ℝ` of integer-coordinate points containing `0` and closed under midpoints
`(1 / 2 : ℝ) • (i + j)` collapses to `{0}`. -/
theorem eq_singleton_zero_of_midpoint_closed_intLattice {ι : Type*} {X : Set (ι → ℝ)}
    (hint : X ⊆ Set.range (fun z : ι → ℤ ↦ fun k ↦ (z k : ℝ))) (h0 : (0 : ι → ℝ) ∈ X)
    (hmid : ∀ i ∈ X, ∀ j ∈ X, (1 / 2 : ℝ) • (i + j) ∈ X) : X = {0} := by
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr h0)
  have hpow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) • x ∈ X := fun n ↦ by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [zero_add, smul_smul, pow_succ'] using hmid 0 h0 _ ih
  ext t
  change x t = 0
  by_contra hxt
  obtain ⟨z₀, hz₀⟩ := hint hx
  let n : ℕ := (z₀ t).natAbs
  obtain ⟨w, hw⟩ := hint (hpow n)
  have hwt : (w t : ℝ) = ((1 / 2 : ℝ) ^ n) * x t := congrFun hw t
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have habs_x : |x t| = (n : ℝ) := by
    rw [(congrFun hz₀ t).symm, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have habs_lt : |(w t : ℝ)| < 1 := by
    rw [hwt, one_div, inv_pow, abs_mul, abs_inv, abs_of_pos hpos_pow, habs_x,
      inv_mul_lt_iff₀ hpos_pow, mul_one, ← Nat.cast_two, ← Nat.cast_pow]
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  have hwt_ne : w t ≠ 0 := fun hw0 ↦ by
    rw [hw0, Int.cast_zero] at hwt; exact mul_ne_zero (by positivity) hxt hwt.symm
  have habs_ge : (1 : ℝ) ≤ |(w t : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hwt_ne
  linarith

/-- One-dimensional specialization: any subset `X ⊆ ℝ` of integers containing `0` and closed under
arithmetic means `(i + j) / 2` equals `{0}`. -/
theorem eq_singleton_zero_of_midpoint_closed_intSet {X : Set ℝ}
    (hint : X ⊆ Set.range (Int.cast : ℤ → ℝ)) (h0 : (0 : ℝ) ∈ X)
    (hmid : ∀ i ∈ X, ∀ j ∈ X, (i + j) / 2 ∈ X) : X = {0} := by
  let Y : Set (Unit → ℝ) := {u | u () ∈ X}
  have hY : Y = {0} := eq_singleton_zero_of_midpoint_closed_intLattice
    (fun _ hu ↦ let ⟨z, hz⟩ := hint hu; ⟨fun _ ↦ z, funext fun _ ↦ hz⟩) h0 fun a ha b hb ↦ by
      change (1 / 2 : ℝ) * (a () + b ()) ∈ X
      rw [one_div_mul_eq_div]
      exact hmid (a ()) ha (b ()) hb
  ext r
  refine ⟨fun hr ↦ ?_, fun hr ↦ Set.mem_singleton_iff.mp hr ▸ h0⟩
  have hmem : (fun _ : Unit ↦ r) ∈ Y := hr
  rw [hY, Set.mem_singleton_iff] at hmem
  exact Set.mem_singleton_iff.mpr (congrFun hmem ())

end StabilityDomainCollapse

end Papers.arxiv_2410_23459
