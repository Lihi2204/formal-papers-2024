module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Knor, Riste Škrekovski, Slobodan
   Filipovski, Darko Dimitrov, "Extremizing antiregular graphs by modifying total
   $\sigma$-irregularity", arXiv:2411.01530, https://arxiv.org/abs/2411.01530. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic

/-!
# Extremal Chemical Graphs for Total Power $\sigma$-Irregularity

Formalization of the chemical-graph definitions, regular minimizers, and maximum-irregularity
characterization from Sections 1 and 2.3 ("Chemical graphs") of Knor–Škrekovski–Filipovski–Dimitrov
(`arXiv:2411.01530`, `irreg-revision.tex`, lines 152 and 378–433):

1. **Chemical graphs and degree multiplicities**: `IsChemical` (connected simple graphs with
   maximum degree at most `4`), `degCount` (vertex counts per degree), isomorphism invariance,
   exact degree range `{1, 2, 3, 4}` on nontrivial chemical graphs, and the closed-form formula for
   `sigmaTotalPowerIrregularity p`.
2. **Connected chemical realization**: `chemMaxCountsMatch` and
   `exists_isChemical_with_counts_of_seven_le`, proving via the Erdős–Gallai criterion that every
   extremal residue-class multiplicity tuple on `n ≥ 7` vertices is realized by a connected
   chemical graph on `Fin n`.
3. **Extremal chemical graphs**: full characterization (`thm_chem_max` and `thm_chem_max_iff`) of
   chemical graphs maximizing `sigmaTotalPowerIrregularity p` for
   `0 < p ≤ logb 3 (3 * n ^ 2 / (3 * n ^ 2 - 8))` and `n ≥ 7`, concrete `[Nontrivial]`
   non-vacuity witnesses on `Fin 7` and `Fin 8`, and `chemical_connected_essential_witness`
   confirming connectedness is mathematically essential at `n = 7`.
4. **Regular chemical minimizers**: connected regular graphs of degree at most `4` are chemical and
   minimize `sigmaTotalPowerIrregularity p` (`p ≠ 0`) with value `0`, witnessed explicitly by the
   cycle graphs `cycleGraph n` (`n ≥ 3`) and the connected `4`-regular circulant family
   `fourRegularCirculantFin n` (`n ≥ 5`) with degree sequence `(1^0, 2^0, 3^0, 4^n)`.

## Main declarations

- `IsChemical`, `isChemical_def`, `isChemical_iff`, `Iso.isChemical_iff`,
  `IsChemical.one_le_degree`, `IsChemical.degree_mem_Icc_one_four`.
- `degCount`, `degCount_def`, `Iso.degCount_eq`, `IsChemical.sum_degCount_eq_card`,
  `IsChemical.even_add_degCount_one_three`, `IsChemical.sigmaTotalPowerIrregularity_eq`.
- `chemMaxCountsMatch`, `exists_isChemical_with_counts_of_seven_le`.
- `thm_chem_max`, `thm_chem_max_iff`, `thm_chem_max_fin7_witness`, `thm_chem_max_fin8_witness`,
  `chemical_connected_essential_witness`.
- `IsRegularOfDegree.isChemical`, `IsRegular.isChemical_of_connected_of_degree_le_four`,
  `IsRegular.isChemical_minimizes_sigmaTotalPowerIrregularity`, `cycleGraph_isChemical`,
  `cycleGraph_minimizes_sigmaTotalPowerIrregularity`, `fourRegularCirculantFin`,
  `fourRegularCirculantFin_adj`, `fourRegularCirculantFin_connected`,
  `fourRegularCirculantFin_isRegularOfDegree`, `fourRegularCirculantFin_isChemical`,
  `fourRegularCirculantFin_degCounts`,
  `fourRegularCirculantFin_minimizes_sigmaTotalPowerIrregularity`.

## Source correspondence

Corresponds to `irreg-revision.tex`:
- Line 152 (chemical graph definition): `IsChemical`, `IsChemical.one_le_degree`,
  `chemical_connected_essential_witness`.
- Lines 378–381 (degree sequence $(1^{a_1}, 2^{a_2}, 3^{a_3}, 4^{a_4})$): `degCount`,
  `IsChemical.degree_mem_Icc_one_four`, `IsChemical.sigmaTotalPowerIrregularity_eq`.
- Lines 382–383 (regular chemical minimizers $C_n$ and $(1^0, 2^0, 3^0, 4^n)$):
  `IsRegular.isChemical_of_connected_of_degree_le_four`,
  `IsRegular.isChemical_minimizes_sigmaTotalPowerIrregularity`, `cycleGraph_isChemical`,
  `cycleGraph_minimizes_sigmaTotalPowerIrregularity`, `fourRegularCirculantFin`,
  `fourRegularCirculantFin_isChemical`, `fourRegularCirculantFin_degCounts`,
  `fourRegularCirculantFin_minimizes_sigmaTotalPowerIrregularity`.
- Lines 386–433 (`\label{thm:chem_max}` and Erdős–Gallai realizations):
  `chemMaxCountsMatch`, `exists_isChemical_with_counts_of_seven_le`, `thm_chem_max`,
  `thm_chem_max_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_01530

open SimpleGraph
open scoped Finset

/-! ### 1. Chemical Graphs and Degree Multiplicities -/

section ChemicalDefinition

variable {V W : Type*}

/-- A simple graph `G` is **chemical** if it is connected and every vertex has degree at most
`4`. -/
def IsChemical (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.Connected ∧ ∀ v : V, G.degree v ≤ 4

/-- Definitional unfolding of `IsChemical`. -/
theorem isChemical_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsChemical G ↔ G.Connected ∧ ∀ v : V, G.degree v ≤ 4 :=
  Iff.rfl

/-- Logical characterization of `IsChemical`. -/
@[simp, grind =]
theorem isChemical_iff (G : SimpleGraph V) [G.LocallyFinite] :
    IsChemical G ↔ G.Connected ∧ ∀ v : V, G.degree v ≤ 4 :=
  Iff.rfl

/-- `IsChemical` is independent of the choice of `[G.LocallyFinite]` instance. -/
theorem isChemical_congr_locallyFinite (G : SimpleGraph V) (inst₁ inst₂ : G.LocallyFinite) :
    @IsChemical V G inst₁ ↔ @IsChemical V G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

/-- Graph isomorphisms preserve `IsChemical`. -/
theorem Iso.isChemical_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    IsChemical G ↔ IsChemical H := by
  have hconn : G.Connected ↔ H.Connected := by
    constructor
    · intro hG
      have : Nonempty W := ⟨e hG.nonempty.some⟩
      refine Connected.mk fun w₁ w₂ ↦ ?_
      have hr := (hG.preconnected (e.symm w₁) (e.symm w₂)).map e.toHom
      change H.Reachable (e (e.symm w₁)) (e (e.symm w₂)) at hr
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hr
    · intro hH
      have : Nonempty V := ⟨e.symm hH.nonempty.some⟩
      refine Connected.mk fun v₁ v₂ ↦ ?_
      have hr := (hH.preconnected (e v₁) (e v₂)).map e.symm.toHom
      change G.Reachable (e.symm (e v₁)) (e.symm (e v₂)) at hr
      rwa [e.symm_apply_apply, e.symm_apply_apply] at hr
  have hdeg : (∀ v : V, G.degree v ≤ 4) ↔ (∀ w : W, H.degree w ≤ 4) :=
    ⟨fun h w ↦ by simpa only [← e.symm.degree_eq w] using h (e.symm w),
     fun h v ↦ by simpa only [← e.degree_eq v] using h (e v)⟩
  exact and_congr hconn hdeg

/-- Every vertex of a nontrivial chemical graph has degree at least `1`. -/
theorem IsChemical.one_le_degree {G : SimpleGraph V} [G.LocallyFinite] [Nontrivial V]
    (hGc : IsChemical G) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hGc.1.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- In any chemical graph on at least `2` vertices, every vertex degree lies in `{1, 2, 3, 4}`. -/
theorem IsChemical.degree_mem_Icc_one_four [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hcard : 2 ≤ Fintype.card V) (hGc : IsChemical G) (v : V) :
    G.degree v ∈ Finset.Icc 1 4 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Finset.mem_Icc.mpr ⟨hGc.one_le_degree v, hGc.2 v⟩

/-- Number of vertices of `G` with degree equal to `d`. -/
def degCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  #(Finset.univ.filter fun v : V ↦ G.degree v = d)

/-- Definitional unfolding of `degCount`. -/
theorem degCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    degCount G d = #(Finset.univ.filter fun v : V ↦ G.degree v = d) :=
  rfl

/-- `degCount` is independent of the choice of `[DecidableRel G.Adj]` instance. -/
theorem degCount_congr_decidable [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) (d : ℕ) :
    @degCount V _ G inst₁ d = @degCount V _ G inst₂ d := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

/-- Graph isomorphisms preserve `degCount`. -/
theorem Iso.degCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) :
    degCount G d = degCount H d := by
  rw [degCount_def, degCount_def]
  refine Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [e.degree_eq v, hv])
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      rw [e.symm.degree_eq w, hw])

/-- The degree multiplicities `degCount G 1` through `degCount G 4` sum to `Fintype.card V` on
any chemical graph with at least `2` vertices. -/
theorem IsChemical.sum_degCount_eq_card [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hGc : IsChemical G) :
    degCount G 1 + degCount G 2 + degCount G 3 + degCount G 4 = Fintype.card V := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := Finset.Icc 1 4)
    (g := fun v : V ↦ G.degree v) (f := fun _ : V ↦ 1)
    (fun v _ ↦ hGc.degree_mem_Icc_one_four hcard v)
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hIcc] at hfib
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hfib
  simp only [degCount_def]
  omega

/-- Handshaking parity on a chemical graph with at least `2` vertices: the number of vertices of
odd degree (`degCount G 1 + degCount G 3`) is even. -/
theorem IsChemical.even_add_degCount_one_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hGc : IsChemical G) :
    Even (degCount G 1 + degCount G 3) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := Finset.Icc 1 4)
    (g := fun v : V ↦ G.degree v) (f := fun v : V ↦ G.degree v)
    (fun v _ ↦ hGc.degree_mem_Icc_one_four hcard v)
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hcongr : ∀ d : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), G.degree v = degCount G d * d :=
    fun d ↦ by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul, degCount_def]
  have hsum_deg : ∑ v : V, G.degree v =
      degCount G 1 + 2 * degCount G 2 + 3 * degCount G 3 + 4 * degCount G 4 := by
    rw [hIcc] at hfib
    rw [← hfib, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hcongr 1, hcongr 2, hcongr 3, hcongr 4]
    ring
  have heven : Even (∑ v : V, G.degree v) := by
    refine ⟨#G.edgeFinset, ?_⟩
    rw [G.sum_degrees_eq_twice_card_edges, two_mul]
  rw [hsum_deg] at heven
  rcases heven with ⟨m, hm⟩
  exact ⟨m - degCount G 2 - degCount G 3 - 2 * degCount G 4, by omega⟩

/-- Exact evaluation of `G.sigmaTotalPowerIrregularity p` (`0 < p`) in terms of the degree counts
`degCount G 1` through `degCount G 4` on a chemical graph with at least `2` vertices. -/
theorem IsChemical.sigmaTotalPowerIrregularity_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hGc : IsChemical G)
    {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p =
      ((degCount G 1 * degCount G 2 + degCount G 2 * degCount G 3 +
          degCount G 3 * degCount G 4 : ℕ) : ℝ) +
        ((degCount G 1 * degCount G 3 + degCount G 2 * degCount G 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ p +
        ((degCount G 1 * degCount G 4 : ℕ) : ℝ) * (3 : ℝ) ^ p := by
  rw [sigmaTotalPowerIrregularity_def,
    pairPowerDeviation_eq_sum_classes_of_subset hp (fun v ↦ G.degree v)
      (fun v ↦ hGc.degree_mem_Icc_one_four hcard v)]
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hf1 : (Finset.Icc 1 4).filter (fun y ↦ 1 < y) = {2, 3, 4} := by decide
  have hf2 : (Finset.Icc 1 4).filter (fun y ↦ 2 < y) = {3, 4} := by decide
  have hf3 : (Finset.Icc 1 4).filter (fun y ↦ 3 < y) = {4} := by decide
  have hf4 : (Finset.Icc 1 4).filter (fun y ↦ 4 < y) = ∅ := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), ← hIcc, hf1, hf2, hf3, hf4,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  simp only [← degCount_def]
  norm_num [Real.one_rpow]
  ring

end ChemicalDefinition

/-! ### 2. Connected Chemical Realizations of Extremal Degree Sequences -/

section ConnectedChemicalRealization

/-- Predicate characterizing the extremal chemical degree-count tuples `(a₁, a₂, a₃, a₄)` on `n`
vertices across the four mod-4 residue classes. -/
def chemMaxCountsMatch (n a₁ a₂ a₃ a₄ : ℕ) : Prop :=
  (∀ k, n = 4 * k - 1 → a₁ = k ∧ a₂ = k - 1 ∧ a₃ = k ∧ a₄ = k) ∧
  (∀ k, n = 4 * k → a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k) ∧
  (∀ k, n = 4 * k + 1 → a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k + 1) ∧
  (∀ k, n = 4 * k + 2 →
    (a₁ = k ∧ a₂ = k + 1 ∧ a₃ = k ∧ a₄ = k + 1) ∨
    (a₁ = k + 1 ∧ a₂ = k ∧ a₃ = k + 1 ∧ a₄ = k))

/-- Definitional unfolding of `chemMaxCountsMatch`. -/
theorem chemMaxCountsMatch_def (n a₁ a₂ a₃ a₄ : ℕ) :
    chemMaxCountsMatch n a₁ a₂ a₃ a₄ ↔
      (∀ k, n = 4 * k - 1 → a₁ = k ∧ a₂ = k - 1 ∧ a₃ = k ∧ a₄ = k) ∧
      (∀ k, n = 4 * k → a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k) ∧
      (∀ k, n = 4 * k + 1 → a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k + 1) ∧
      (∀ k, n = 4 * k + 2 →
        (a₁ = k ∧ a₂ = k + 1 ∧ a₃ = k ∧ a₄ = k + 1) ∨
        (a₁ = k + 1 ∧ a₂ = k ∧ a₃ = k + 1 ∧ a₄ = k)) :=
  Iff.rfl

/-- Existential disjunction characterization of `chemMaxCountsMatch` when `7 ≤ n`. -/
theorem chemMaxCountsMatch_iff_exists {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n) :
    chemMaxCountsMatch n a₁ a₂ a₃ a₄ ↔
      (∃ k, 2 ≤ k ∧ n = 4 * k - 1 ∧ a₁ = k ∧ a₂ = k - 1 ∧ a₃ = k ∧ a₄ = k) ∨
      (∃ k, 2 ≤ k ∧ n = 4 * k ∧ a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k) ∨
      (∃ k, 2 ≤ k ∧ n = 4 * k + 1 ∧ a₁ = k ∧ a₂ = k ∧ a₃ = k ∧ a₄ = k + 1) ∨
      (∃ k, 2 ≤ k ∧ n = 4 * k + 2 ∧
        ((a₁ = k ∧ a₂ = k + 1 ∧ a₃ = k ∧ a₄ = k + 1) ∨
         (a₁ = k + 1 ∧ a₂ = k ∧ a₃ = k + 1 ∧ a₄ = k))) := by
  constructor
  · intro ⟨h3, h0, h1, h2⟩
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with hr | hr | hr | hr
    · right; left; exact ⟨n / 4, by omega, by omega, h0 (n / 4) (by omega)⟩
    · right; right; left; exact ⟨n / 4, by omega, by omega, h1 (n / 4) (by omega)⟩
    · right; right; right; exact ⟨n / 4, by omega, by omega, h2 (n / 4) (by omega)⟩
    · left; exact ⟨n / 4 + 1, by omega, by omega, h3 (n / 4 + 1) (by omega)⟩
  · rintro (⟨m, hm, hmn, ha⟩ | ⟨m, hm, hmn, ha⟩ | ⟨m, hm, hmn, ha⟩ | ⟨m, hm, hmn, ha⟩)
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ by omega, fun k hk ↦ by omega, fun k hk ↦ by omega⟩
      obtain rfl : k = m := by omega
      exact ha
    · refine ⟨fun k hk ↦ by omega, fun k hk ↦ ?_, fun k hk ↦ by omega, fun k hk ↦ by omega⟩
      obtain rfl : k = m := by omega
      exact ha
    · refine ⟨fun k hk ↦ by omega, fun k hk ↦ by omega, fun k hk ↦ ?_, fun k hk ↦ by omega⟩
      obtain rfl : k = m := by omega
      exact ha
    · refine ⟨fun k hk ↦ by omega, fun k hk ↦ by omega, fun k hk ↦ by omega, fun k hk ↦ ?_⟩
      obtain rfl : k = m := by omega
      exact ha

private def chemDegSeq (n a₂ a₃ a₄ : ℕ) (i : Fin n) : ℕ :=
  if i.val < a₄ then 4
  else if i.val < a₄ + a₃ then 3
  else if i.val < a₄ + a₃ + a₂ then 2
  else 1

private lemma antitone_chemDegSeq (n a₂ a₃ a₄ : ℕ) : Antitone (chemDegSeq n a₂ a₃ a₄) := by
  intro i j hij; simp only [chemDegSeq]; split_ifs <;> omega

private lemma chemDegSeq_bounds (n a₂ a₃ a₄ : ℕ) (i : Fin n) :
    1 ≤ chemDegSeq n a₂ a₃ a₄ i ∧ chemDegSeq n a₂ a₃ a₄ i ≤ 4 := by
  simp only [chemDegSeq]; split_ifs <;> omega

private lemma card_filter_chemDegSeq {n a₁ a₂ a₃ a₄ : ℕ} (hsum : a₁ + a₂ + a₃ + a₄ = n) :
    #(Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 1) = a₁ ∧
    #(Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 2) = a₂ ∧
    #(Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 3) = a₃ ∧
    #(Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 4) = a₄ := by
  have hcount : ∀ lo len : ℕ, lo + len ≤ n →
      #(Finset.univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < lo + len) = len := by
    intro lo len hle
    have hbij : #(Finset.univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < lo + len) =
        #(Finset.univ : Finset (Fin len)) :=
      Finset.card_bij (fun i hi ↦ ⟨i.val - lo, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hval := congrArg (Fin.val : Fin len → ℕ) heq
          dsimp at hval
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨lo + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf : (Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 1) =
        Finset.univ.filter fun i : Fin n ↦
          a₄ + a₃ + a₂ ≤ i.val ∧ i.val < (a₄ + a₃ + a₂) + a₁ := by
      ext i; have hi := i.isLt
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; dsimp only [chemDegSeq]; split_ifs <;> omega
    rw [hf, hcount (a₄ + a₃ + a₂) a₁ (by omega)]
  · have hf : (Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 2) =
        Finset.univ.filter fun i : Fin n ↦ a₄ + a₃ ≤ i.val ∧ i.val < (a₄ + a₃) + a₂ := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; dsimp only [chemDegSeq]; split_ifs <;> omega
    rw [hf, hcount (a₄ + a₃) a₂ (by omega)]
  · have hf : (Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 3) =
        Finset.univ.filter fun i : Fin n ↦ a₄ ≤ i.val ∧ i.val < a₄ + a₃ := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; dsimp only [chemDegSeq]; split_ifs <;> omega
    rw [hf, hcount a₄ a₃ (by omega)]
  · have hf : (Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = 4) =
        Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < 0 + a₄ := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Nat.zero_le, zero_add]
      dsimp only [chemDegSeq]; split_ifs <;> omega
    rw [hf, hcount 0 a₄ (by omega)]

private lemma sum_chemDegSeq {n a₁ a₂ a₃ a₄ : ℕ} (hsum : a₁ + a₂ + a₃ + a₄ = n) :
    ∑ i : Fin n, chemDegSeq n a₂ a₃ a₄ i = a₁ + 2 * a₂ + 3 * a₃ + 4 * a₄ := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := Finset.Icc 1 4)
    (g := chemDegSeq n a₂ a₃ a₄) (f := chemDegSeq n a₂ a₃ a₄)
    (fun i _ ↦ Finset.mem_Icc.mpr (chemDegSeq_bounds n a₂ a₃ a₄ i))
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  obtain ⟨hc1, hc2, hc3, hc4⟩ := card_filter_chemDegSeq hsum
  have hterm : ∀ c, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = c),
      chemDegSeq n a₂ a₃ a₄ i =
      #(Finset.univ.filter fun i : Fin n ↦ chemDegSeq n a₂ a₃ a₄ i = c) * c := fun c ↦ by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
  rw [← hfib, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), hterm 1, hterm 2, hterm 3, hterm 4, hc1, hc2, hc3, hc4]
  ring

private lemma card_filter_lt_fin (n m : ℕ) (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.val < m) =
      #(Finset.univ : Finset (Fin m)) :=
    Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
  simpa using hbij

private lemma card_filter_ge_fin (n m : ℕ) (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) = n - m := by
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < m)ᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; omega
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin n m hm]

private lemma isErdosGallai_chemDegSeq {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hsum : a₁ + a₂ + a₃ + a₄ = n) (ha₃ : 2 ≤ a₃) (ha₄ : 2 ≤ a₄)
    (hn7 : n = 7 → a₄ = 2) (heven13 : Even (a₁ + a₃)) :
    IsErdosGallai (chemDegSeq n a₂ a₃ a₄) := by
  let d := chemDegSeq n a₂ a₃ a₄
  have hanti : Antitone d := antitone_chemDegSeq n a₂ a₃ a₄
  rw [isErdosGallai_iff_of_two_le (by omega) hanti]
  refine ⟨?_, fun m hm1 hmn ↦ ?_⟩
  · rw [sum_chemDegSeq hsum]
    rcases heven13 with ⟨t, ht⟩
    exact ⟨t + a₂ + a₃ + 2 * a₄, by omega⟩
  · rw [isErdosGallaiPrefix_iff]
    have hlhs_le_four_mul : ∑ i : Fin n with i.val < m, d i ≤ 4 * m := by
      calc ∑ i : Fin n with i.val < m, d i
          ≤ ∑ i : Fin n with i.val < m, 4 :=
            Finset.sum_le_sum fun i _ ↦ (chemDegSeq_bounds n a₂ a₃ a₄ i).2
        _ = #(Finset.univ.filter fun i : Fin n ↦ i.val < m) * 4 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = 4 * m := by rw [card_filter_lt_fin n m (by omega), Nat.mul_comm]
    by_cases hm5 : 5 ≤ m
    · have h4m : 4 * m ≤ m * (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      calc ∑ i : Fin n with i.val < m, d i ≤ 4 * m := hlhs_le_four_mul
        _ ≤ m * (m - 1) := h4m
        _ ≤ m * (m - 1) + ∑ i : Fin n with m ≤ i.val, min m (d i) := Nat.le_add_right _ _
    · let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m ≤ i.val
      have hScard : #S = n - m := card_filter_ge_fin n m (by omega)
      have hmin_ge_one : ∀ i ∈ S, 1 ≤ min m (d i) := fun i _ ↦
        le_min hm1 (chemDegSeq_bounds n a₂ a₃ a₄ i).1
      have hsum_S_ge : n - m ≤ ∑ i ∈ S, min m (d i) := by
        calc n - m = #S * 1 := by rw [hScard, mul_one]
          _ = ∑ _i ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ S, min m (d i) := Finset.sum_le_sum hmin_ge_one
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl
      · change ∑ i : Fin n with i.val < 1, d i ≤ 1 * (1 - 1) + ∑ i ∈ S, min 1 (d i)
        omega
      · let i₂ : Fin n := ⟨2, by omega⟩
        let i₃ : Fin n := ⟨3, by omega⟩
        have hi₂ : i₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₂]; omega⟩
        have hi₃ : i₃ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₃]; omega⟩
        have hi₃' : i₃ ∈ S.erase i₂ := Finset.mem_erase.mpr
          ⟨by simp [i₂, i₃, Fin.ext_iff], hi₃⟩
        have htail : n - 4 ≤ ∑ i ∈ (S.erase i₂).erase i₃, min 2 (d i) := by
          calc n - 4 = #((S.erase i₂).erase i₃) * 1 := by
                rw [Finset.card_erase_of_mem hi₃', Finset.card_erase_of_mem hi₂, hScard]; omega
            _ = ∑ _i ∈ (S.erase i₂).erase i₃, 1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ (S.erase i₂).erase i₃, min 2 (d i) := Finset.sum_le_sum fun i hi ↦
                hmin_ge_one i (Finset.erase_subset _ _ (Finset.erase_subset _ _ hi))
        have hsplit : ∑ i ∈ S, min 2 (d i) =
            min 2 (d i₂) + min 2 (d i₃) + ∑ i ∈ (S.erase i₂).erase i₃, min 2 (d i) := by
          rw [← Finset.add_sum_erase S (fun i ↦ min 2 (d i)) hi₂,
            ← Finset.add_sum_erase (S.erase i₂) (fun i ↦ min 2 (d i)) hi₃']
          ring
        have hmin₂ : min 2 (d i₂) = 2 := min_eq_left
          (by simp only [d, chemDegSeq, i₂]; split_ifs <;> omega)
        have hmin₃ : min 2 (d i₃) = 2 := min_eq_left
          (by simp only [d, chemDegSeq, i₃]; split_ifs <;> omega)
        change ∑ i : Fin n with i.val < 2, d i ≤ 2 * (2 - 1) + ∑ i ∈ S, min 2 (d i)
        omega
      · let i₃ : Fin n := ⟨3, by omega⟩
        have hi₃ : i₃ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₃]; omega⟩
        have htail : n - 4 ≤ ∑ i ∈ S.erase i₃, min 3 (d i) := by
          calc n - 4 = #(S.erase i₃) * 1 := by rw [Finset.card_erase_of_mem hi₃, hScard]; omega
            _ = ∑ _i ∈ S.erase i₃, 1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ S.erase i₃, min 3 (d i) :=
                Finset.sum_le_sum fun i hi ↦ hmin_ge_one i (Finset.erase_subset _ _ hi)
        have hsplit : ∑ i ∈ S, min 3 (d i) = min 3 (d i₃) + ∑ i ∈ S.erase i₃, min 3 (d i) :=
          (Finset.add_sum_erase S (fun i ↦ min 3 (d i)) hi₃).symm
        have hmin₃ : min 3 (d i₃) = 3 := min_eq_left
          (by simp only [d, chemDegSeq, i₃]; split_ifs <;> omega)
        change ∑ i : Fin n with i.val < 3, d i ≤ 3 * (3 - 1) + ∑ i ∈ S, min 3 (d i)
        omega
      · change ∑ i : Fin n with i.val < 4, d i ≤ 4 * (4 - 1) + ∑ i ∈ S, min 4 (d i)
        by_cases hn_eq : n = 7
        · have ha₄_eq : a₄ = 2 := hn7 hn_eq
          let j₀ : Fin n := ⟨0, by omega⟩
          let j₁ : Fin n := ⟨1, by omega⟩
          let j₂ : Fin n := ⟨2, by omega⟩
          let j₃ : Fin n := ⟨3, by omega⟩
          have hT : (Finset.univ.filter fun i : Fin n ↦ i.val < 4) = {j₀, j₁, j₂, j₃} := by
            ext i; rcases i with ⟨iv, hiv⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, j₀, j₁, j₂, j₃, Fin.mk.injEq]
            omega
          have hd₀ : d j₀ ≤ 4 := (chemDegSeq_bounds n a₂ a₃ a₄ j₀).2
          have hd₁ : d j₁ ≤ 4 := (chemDegSeq_bounds n a₂ a₃ a₄ j₁).2
          have hd₂ : d j₂ ≤ 3 := by simp only [d, chemDegSeq, j₂, ha₄_eq]; split_ifs <;> omega
          have hd₃ : d j₃ ≤ 3 := by simp only [d, chemDegSeq, j₃, ha₄_eq]; split_ifs <;> omega
          rw [hT, Finset.sum_insert (by simp [j₀, j₁, j₂, j₃, Fin.ext_iff]),
            Finset.sum_insert (by simp [j₁, j₂, j₃, Fin.ext_iff]),
            Finset.sum_pair (by simp [j₂, j₃, Fin.ext_iff])]
          omega
        · omega

/-- For every `n ≥ 7` and every multiplicity tuple `(a₁, a₂, a₃, a₄)` matching its mod-4
extremal residue case (including both cases when `n = 4 * k + 2`), there exists a connected
chemical simple graph on `Fin n` with `degCount G i = aᵢ` for `1 ≤ i ≤ 4`. -/
theorem exists_isChemical_with_counts_of_seven_le {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hmatch : chemMaxCountsMatch n a₁ a₂ a₃ a₄) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsChemical G ∧ degCount G 1 = a₁ ∧ degCount G 2 = a₂ ∧
        degCount G 3 = a₃ ∧ degCount G 4 = a₄ := by
  have hbounds : a₁ + a₂ + a₃ + a₄ = n ∧ a₁ ≤ a₃ + 1 ∧ 2 ≤ a₃ ∧ 2 ≤ a₄ ∧
      (n = 7 → a₄ = 2) ∧ Even (a₁ + a₃) := by
    rw [chemMaxCountsMatch_iff_exists hn] at hmatch
    rcases hmatch with ⟨k, hk, hn_eq, ha1, ha2, ha3, ha4⟩ |
      ⟨k, hk, hn_eq, ha1, ha2, ha3, ha4⟩ |
      ⟨k, hk, hn_eq, ha1, ha2, ha3, ha4⟩ |
      ⟨k, hk, hn_eq, ⟨ha1, ha2, ha3, ha4⟩ | ⟨ha1, ha2, ha3, ha4⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, ⟨k, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, ⟨k, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, ⟨k, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, ⟨k, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, ⟨k + 1, by omega⟩⟩
  rcases hbounds with ⟨hsum, ha₁_le, ha₃, ha₄, hn7, heven13⟩
  let d := chemDegSeq n a₂ a₃ a₄
  have hEG : IsErdosGallai d := isErdosGallai_chemDegSeq hn hsum ha₃ ha₄ hn7 heven13
  have hgraph : IsGraphical d :=
    (isErdosGallai_iff_isGraphical (antitone_chemDegSeq n a₂ a₃ a₄)).mp hEG
  have hpos : ∀ i : Fin n, 1 ≤ d i := fun i ↦ (chemDegSeq_bounds n a₂ a₃ a₄ i).1
  have hsum_deg : 2 * (n - 1) ≤ ∑ i : Fin n, d i := by rw [sum_chemDegSeq hsum]; omega
  obtain ⟨G, hDec, hconn, hdeg⟩ :=
    exists_connected_degree_of_isGraphical (by omega) hgraph hpos hsum_deg
  have hGc : IsChemical G :=
    ⟨hconn, fun i ↦ by rw [hdeg i]; exact (chemDegSeq_bounds n a₂ a₃ a₄ i).2⟩
  obtain ⟨hc1, hc2, hc3, hc4⟩ := card_filter_chemDegSeq hsum
  have hcount : ∀ c, degCount G c = #(Finset.univ.filter fun i : Fin n ↦ d i = c) := fun c ↦ by
    simp only [degCount_def, hdeg]
  exact ⟨G, hDec, hGc, hcount 1 ▸ hc1, hcount 2 ▸ hc2, hcount 3 ▸ hc3, hcount 4 ▸ hc4⟩

private lemma exists_chemMaxCounts_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ a₁ a₂ a₃ a₄, chemMaxCountsMatch n a₁ a₂ a₃ a₄ := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · exact ⟨n / 4, n / 4, n / 4, n / 4, (chemMaxCountsMatch_iff_exists hn).mpr
      (Or.inr (Or.inl ⟨n / 4, by omega, by omega, rfl, rfl, rfl, rfl⟩))⟩
  · exact ⟨n / 4, n / 4, n / 4, n / 4 + 1, (chemMaxCountsMatch_iff_exists hn).mpr
      (Or.inr (Or.inr (Or.inl ⟨n / 4, by omega, by omega, rfl, rfl, rfl, rfl⟩)))⟩
  · exact ⟨n / 4, n / 4 + 1, n / 4, n / 4 + 1, (chemMaxCountsMatch_iff_exists hn).mpr
      (Or.inr (Or.inr (Or.inr ⟨n / 4, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)))⟩
  · exact ⟨n / 4 + 1, n / 4, n / 4 + 1, n / 4 + 1, (chemMaxCountsMatch_iff_exists hn).mpr
      (Or.inl ⟨n / 4 + 1, by omega, by omega, rfl, rfl, rfl, rfl⟩)⟩

private lemma exists_isChemical_with_counts_of_card {V : Type*} [Fintype V] {n a₁ a₂ a₃ a₄ : ℕ}
    (hcard : Fintype.card V = n) (hn : 7 ≤ n) (hmatch : chemMaxCountsMatch n a₁ a₂ a₃ a₄) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsChemical G ∧ degCount G 1 = a₁ ∧ degCount G 2 = a₂ ∧
        degCount G 3 = a₃ ∧ degCount G 4 = a₄ := by
  classical
  obtain ⟨G₀, _, hG₀c, h1, h2, h3, h4⟩ := exists_isChemical_with_counts_of_seven_le hn hmatch
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph V := G₀.comap e
  let iso : G ≃g G₀ := Iso.comap e G₀
  refine ⟨G, inferInstance, (Iso.isChemical_iff iso).mpr hG₀c, ?_, ?_, ?_, ?_⟩
  · rw [Iso.degCount_eq iso 1, h1]
  · rw [Iso.degCount_eq iso 2, h2]
  · rw [Iso.degCount_eq iso 3, h3]
  · rw [Iso.degCount_eq iso 4, h4]

end ConnectedChemicalRealization

/-! ### 3. Extremal Chemical Graphs -/

section ChemicalMaximization

private def distinctDegPairs (a₁ a₂ a₃ a₄ : ℕ) : ℕ :=
  a₁ * a₂ + a₁ * a₃ + a₁ * a₄ + a₂ * a₃ + a₂ * a₄ + a₃ * a₄

private def maxDistinctDegPairs (n : ℕ) : ℕ :=
  6 * (n / 4) ^ 2 + 3 * (n / 4) * (n % 4) + (n % 4) * (n % 4 - 1) / 2

private lemma eight_mul_maxDistinctDegPairs (n : ℕ) :
    8 * maxDistinctDegPairs n = 3 * n ^ 2 - (n % 4) * (4 - n % 4) := by
  let q := n / 4
  have hnr : n = 4 * q + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  simp only [maxDistinctDegPairs]
  change 8 * (6 * q ^ 2 + 3 * q * (n % 4) + (n % 4) * (n % 4 - 1) / 2) =
    3 * n ^ 2 - (n % 4) * (4 - n % 4)
  interval_cases h : n % 4
  · conv_rhs => rw [hnr]
    norm_num; ring
  · have hge : 3 ≤ 3 * (4 * q + 1) ^ 2 := by nlinarith
    conv_rhs => rw [hnr]
    norm_num; zify [hge]; ring
  · have hge : 4 ≤ 3 * (4 * q + 2) ^ 2 := by nlinarith
    conv_rhs => rw [hnr]
    norm_num; zify [hge]; ring
  · have hge : 3 ≤ 3 * (4 * q + 3) ^ 2 := by nlinarith
    conv_rhs => rw [hnr]
    norm_num; zify [hge]; ring

private lemma eight_mul_maxDistinctDegPairs_le (n : ℕ) :
    8 * maxDistinctDegPairs n ≤ 3 * n ^ 2 := by
  rw [eight_mul_maxDistinctDegPairs]; exact Nat.sub_le _ _

private lemma three_sq_sub_four_le_eight_mul_max (n : ℕ) :
    3 * n ^ 2 - 4 ≤ 8 * maxDistinctDegPairs n := by
  rw [eight_mul_maxDistinctDegPairs]
  have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hprod : n % 4 * (4 - n % 4) ≤ 4 := by interval_cases (n % 4) <;> decide
  omega

private lemma eighteen_le_maxDistinctDegPairs {n : ℕ} (hn : 7 ≤ n) :
    18 ≤ maxDistinctDegPairs n := by
  have h8 := three_sq_sub_four_le_eight_mul_max n
  have hsq : 49 ≤ n ^ 2 := by nlinarith
  omega

private lemma int_sq_ge_self (c : ℤ) : c ≤ c ^ 2 := by
  have h : 0 ≤ c * (c - 1) := by
    rcases le_or_gt c 0 with hc | hc
    · exact mul_nonneg_of_nonpos_of_nonpos hc (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

private lemma int_sq_eq_self_iff (c : ℤ) : c ^ 2 = c ↔ c = 0 ∨ c = 1 :=
  ⟨fun h ↦ (mul_eq_zero.mp (by linarith : c * (c - 1) = 0)).imp id (by omega),
   fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩

private lemma distinctDegPairs_le_max_and_eq_iff {n a₁ a₂ a₃ a₄ : ℕ}
    (hsum : a₁ + a₂ + a₃ + a₄ = n) :
    distinctDegPairs a₁ a₂ a₃ a₄ ≤ maxDistinctDegPairs n ∧
      (distinctDegPairs a₁ a₂ a₃ a₄ = maxDistinctDegPairs n ↔
        (a₁ = n / 4 ∨ a₁ = n / 4 + 1) ∧ (a₂ = n / 4 ∨ a₂ = n / 4 + 1) ∧
        (a₃ = n / 4 ∨ a₃ = n / 4 + 1) ∧ (a₄ = n / 4 ∨ a₄ = n / 4 + 1)) := by
  let q : ℤ := (n / 4 : ℕ)
  let r : ℤ := (n % 4 : ℕ)
  let c₁ : ℤ := (a₁ : ℤ) - q
  let c₂ : ℤ := (a₂ : ℤ) - q
  let c₃ : ℤ := (a₃ : ℤ) - q
  let c₄ : ℤ := (a₄ : ℤ) - q
  have hnr : 4 * q + r = (n : ℤ) := by dsimp only [q, r]; exact_mod_cast Nat.div_add_mod n 4
  have hcsum : c₁ + c₂ + c₃ + c₄ = r := by
    have : (a₁ : ℤ) + a₂ + a₃ + a₄ = n := by exact_mod_cast hsum
    linarith
  have h2max : (2 * maxDistinctDegPairs n : ℤ) = 12 * q ^ 2 + 6 * q * r + r ^ 2 - r := by
    have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
    simp only [maxDistinctDegPairs, q, r]
    interval_cases h : n % 4 <;> push_cast <;> ring
  have h2dp : (2 * distinctDegPairs a₁ a₂ a₃ a₄ : ℤ) =
      12 * q ^ 2 + 6 * q * r + r ^ 2 - (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) := by
    have hnat : (2 * distinctDegPairs a₁ a₂ a₃ a₄ : ℤ) =
        ((a₁ : ℤ) + a₂ + a₃ + a₄) ^ 2 - ((a₁ : ℤ) ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
      simp only [distinctDegPairs]; push_cast; ring
    have hsumZ : (a₁ : ℤ) + a₂ + a₃ + a₄ = 4 * q + r := by
      have : (a₁ : ℤ) + a₂ + a₃ + a₄ = (n : ℤ) := by exact_mod_cast hsum
      linarith
    rw [hnat, hsumZ, show (a₁ : ℤ) = q + c₁ from by ring, show (a₂ : ℤ) = q + c₂ from by ring,
      show (a₃ : ℤ) = q + c₃ from by ring, show (a₄ : ℤ) = q + c₄ from by ring]
    linear_combination -2 * q * hcsum
  have hsq1 := int_sq_ge_self c₁
  have hsq2 := int_sq_ge_self c₂
  have hsq3 := int_sq_ge_self c₃
  have hsq4 := int_sq_ge_self c₄
  have hbit : ∀ a : ℕ, ((a : ℤ) - q = 0 ∨ (a : ℤ) - q = 1) ↔ (a = n / 4 ∨ a = n / 4 + 1) :=
    fun a ↦ by simp only [q]; omega
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have he1 : c₁ ^ 2 = c₁ := by omega
    have he2 : c₂ ^ 2 = c₂ := by omega
    have he3 : c₃ ^ 2 = c₃ := by omega
    have he4 : c₄ ^ 2 = c₄ := by omega
    rw [int_sq_eq_self_iff] at he1 he2 he3 he4
    exact ⟨(hbit a₁).mp he1, (hbit a₂).mp he2, (hbit a₃).mp he3, (hbit a₄).mp he4⟩
  · rintro ⟨ha1, ha2, ha3, ha4⟩
    rw [← hbit] at ha1 ha2 ha3 ha4
    have he1 := (int_sq_eq_self_iff c₁).mpr ha1
    have he2 := (int_sq_eq_self_iff c₂).mpr ha2
    have he3 := (int_sq_eq_self_iff c₃).mpr ha3
    have he4 := (int_sq_eq_self_iff c₄).mpr ha4
    omega

private noncomputable def chemIrregFormula (p : ℝ) (a₁ a₂ a₃ a₄ : ℕ) : ℝ :=
  ((a₁ * a₂ + a₂ * a₃ + a₃ * a₄ : ℕ) : ℝ) +
    ((a₁ * a₃ + a₂ * a₄ : ℕ) : ℝ) * (2 : ℝ) ^ p +
    ((a₁ * a₄ : ℕ) : ℝ) * (3 : ℝ) ^ p

private lemma chemIrregFormula_ge_distinctDegPairs {p : ℝ} (hp0 : 0 < p) (a₁ a₂ a₃ a₄ : ℕ) :
    (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) ≤ chemIrregFormula p a₁ a₂ a₃ a₄ := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have hcast : (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) =
      ((a₁ * a₂ + a₂ * a₃ + a₃ * a₄ : ℕ) : ℝ) +
        ((a₁ * a₃ + a₂ * a₄ : ℕ) : ℝ) + ((a₁ * a₄ : ℕ) : ℝ) := by
    simp only [distinctDegPairs]; push_cast; ring
  rw [hcast, chemIrregFormula]
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (a₁ * a₃ + a₂ * a₄)) h2,
    le_mul_of_one_le_right (Nat.cast_nonneg (a₁ * a₄)) h3]

private lemma maxSubOne_mul_three_rpow_le {n : ℕ} (hn : 7 ≤ n) {p : ℝ}
    (hp : p ≤ Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8))) :
    ((maxDistinctDegPairs n - 1 : ℕ) : ℝ) * (3 : ℝ) ^ p ≤ (maxDistinctDegPairs n : ℝ) := by
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 3 * (n : ℝ) ^ 2 - 8 := by nlinarith
  have hratio_pos : (0 : ℝ) < (3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8) := by positivity
  have h3p : (3 : ℝ) ^ p ≤ (3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8) := by
    calc (3 : ℝ) ^ p
        ≤ (3 : ℝ) ^ (Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
      _ = (3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8) :=
          Real.rpow_logb (by norm_num) (by norm_num) hratio_pos
  have h18 := eighteen_le_maxDistinctDegPairs hn
  have h8le : (8 : ℝ) * (maxDistinctDegPairs n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
    exact_mod_cast eight_mul_maxDistinctDegPairs_le n
  have hBge : (2 : ℝ) ≤ (maxDistinctDegPairs n : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ maxDistinctDegPairs n)
  have hratio_le : (3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8) ≤
      (maxDistinctDegPairs n : ℝ) / ((maxDistinctDegPairs n : ℝ) - 1) := by
    rw [div_le_div_iff₀ hden (by linarith)]; nlinarith
  have hsub : ((maxDistinctDegPairs n - 1 : ℕ) : ℝ) = (maxDistinctDegPairs n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ maxDistinctDegPairs n), Nat.cast_one]
  rw [hsub]
  calc ((maxDistinctDegPairs n : ℝ) - 1) * (3 : ℝ) ^ p
      ≤ ((maxDistinctDegPairs n : ℝ) - 1) *
          ((maxDistinctDegPairs n : ℝ) / ((maxDistinctDegPairs n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (h3p.trans hratio_le) (by linarith)
    _ = (maxDistinctDegPairs n : ℝ) := by
        field_simp [show (maxDistinctDegPairs n : ℝ) - 1 ≠ 0 by linarith]

private lemma chemIrregFormula_lt_max_of_dp_lt {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hsum : a₁ + a₂ + a₃ + a₄ = n)
    (hlt : distinctDegPairs a₁ a₂ a₃ a₄ < maxDistinctDegPairs n)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8))) :
    chemIrregFormula p a₁ a₂ a₃ a₄ < (maxDistinctDegPairs n : ℝ) := by
  have hbound := maxSubOne_mul_three_rpow_le hn hp
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ p := by positivity
  by_cases h23 : a₂ + a₃ = 0
  · have ha2 : a₂ = 0 := by omega
    have ha3 : a₃ = 0 := by omega
    have hdp_eq : distinctDegPairs a₁ a₂ a₃ a₄ = a₁ * a₄ := by simp [distinctDegPairs, ha2, ha3]
    have h4mul : 4 * (a₁ * a₄) ≤ n ^ 2 := by
      have : a₁ + a₄ = n := by omega
      nlinarith [sq_nonneg ((a₁ : ℤ) - (a₄ : ℤ))]
    have h3sq := three_sq_sub_four_le_eight_mul_max n
    have hn2 : 49 ≤ n ^ 2 := by nlinarith
    have hdp_lt_sub : (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) <
        ((maxDistinctDegPairs n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : distinctDegPairs a₁ a₂ a₃ a₄ < maxDistinctDegPairs n - 1)
    have h2lt3 : (2 : ℝ) ^ p ≤ (3 : ℝ) ^ p :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hp0.le
    have h1lt3 : (1 : ℝ) ≤ (3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
    have hform_le : chemIrregFormula p a₁ a₂ a₃ a₄ ≤
        (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) * (3 : ℝ) ^ p := by
      have hcast : (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) =
          ((a₁ * a₂ + a₂ * a₃ + a₃ * a₄ : ℕ) : ℝ) +
            ((a₁ * a₃ + a₂ * a₄ : ℕ) : ℝ) + ((a₁ * a₄ : ℕ) : ℝ) := by
        simp only [distinctDegPairs]; push_cast; ring
      rw [chemIrregFormula, hcast, add_mul, add_mul]
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (a₁ * a₂ + a₂ * a₃ + a₃ * a₄)) h1lt3,
        mul_le_mul_of_nonneg_left h2lt3 (Nat.cast_nonneg (a₁ * a₃ + a₂ * a₄))]
    linarith [mul_lt_mul_of_pos_right hdp_lt_sub h3pos]
  · by_cases hdp0 : distinctDegPairs a₁ a₂ a₃ a₄ = 0
    · simp only [distinctDegPairs, Nat.add_eq_zero_iff] at hdp0
      rcases hdp0 with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23'⟩, h24⟩, h34⟩
      have hzero : chemIrregFormula p a₁ a₂ a₃ a₄ = 0 := by
        simp [chemIrregFormula, h12, h23', h34, h13, h24, h14]
      have h18 := eighteen_le_maxDistinctDegPairs hn
      have hpos18 : (0 : ℝ) < (maxDistinctDegPairs n : ℝ) := by
        exact_mod_cast (by omega : 0 < maxDistinctDegPairs n)
      linarith
    · have hdp_pos : 1 ≤ distinctDegPairs a₁ a₂ a₃ a₄ := by omega
      have hsmall_pos : 1 ≤ (a₁ * a₂ + a₂ * a₃ + a₃ * a₄) + (a₁ * a₃ + a₂ * a₄) := by
        by_contra hno
        have h0 : (a₁ * a₂ + a₂ * a₃ + a₃ * a₄) + (a₁ * a₃ + a₂ * a₄) = 0 := by omega
        have h12 : a₁ * a₂ = 0 := by omega
        have h23' : a₂ * a₃ = 0 := by omega
        have h34 : a₃ * a₄ = 0 := by omega
        have h13 : a₁ * a₃ = 0 := by omega
        have h24 : a₂ * a₄ = 0 := by omega
        rcases (show 1 ≤ a₂ ∨ 1 ≤ a₃ by omega) with ha2 | ha3
        · have ha1 := (mul_eq_zero.mp h12).resolve_right (by omega)
          have ha3 := (mul_eq_zero.mp h23').resolve_left (by omega)
          have ha4 := (mul_eq_zero.mp h24).resolve_left (by omega)
          simp [distinctDegPairs, ha1, ha3, ha4] at hdp_pos
        · have ha2 := (mul_eq_zero.mp h23').resolve_right (by omega)
          have ha4 := (mul_eq_zero.mp h34).resolve_left (by omega)
          have ha1 := (mul_eq_zero.mp h13).resolve_right (by omega)
          simp [distinctDegPairs, ha1, ha2, ha4] at hdp_pos
      have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp0.le
      have h2lt3 : (2 : ℝ) ^ p < (3 : ℝ) ^ p :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) hp0
      let s := a₁ * a₂ + a₂ * a₃ + a₃ * a₄ + (a₁ * a₃ + a₂ * a₄)
      have hdp_eq : s + a₁ * a₄ = distinctDegPairs a₁ a₂ a₃ a₄ := by
        simp only [s, distinctDegPairs]; omega
      have hle_s2 : chemIrregFormula p a₁ a₂ a₃ a₄ ≤
          (s : ℝ) * (2 : ℝ) ^ p + ((a₁ * a₄ : ℕ) : ℝ) * (3 : ℝ) ^ p := by
        rw [chemIrregFormula]
        have hs_cast : (s : ℝ) = ((a₁ * a₂ + a₂ * a₃ + a₃ * a₄ : ℕ) : ℝ) +
            ((a₁ * a₃ + a₂ * a₄ : ℕ) : ℝ) := by simp only [s]; push_cast; ring
        have ha := le_mul_of_one_le_right (Nat.cast_nonneg (a₁ * a₂ + a₂ * a₃ + a₃ * a₄)) h1le2
        linarith [show (s : ℝ) * (2 : ℝ) ^ p =
          ((a₁ * a₂ + a₂ * a₃ + a₃ * a₄ : ℕ) : ℝ) * (2 : ℝ) ^ p +
            ((a₁ * a₃ + a₂ * a₄ : ℕ) : ℝ) * (2 : ℝ) ^ p by rw [hs_cast, add_mul]]
      have hlt_dp3 : (s : ℝ) * (2 : ℝ) ^ p + ((a₁ * a₄ : ℕ) : ℝ) * (3 : ℝ) ^ p <
          (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) * (3 : ℝ) ^ p := by
        have hmul_lt := mul_lt_mul_of_pos_left h2lt3 (by exact_mod_cast hsmall_pos : (0 : ℝ) < s)
        have hdp_cast : (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) = (s : ℝ) + ((a₁ * a₄ : ℕ) : ℝ) := by
          exact_mod_cast hdp_eq.symm
        rw [hdp_cast, add_mul]; linarith
      have hdp_le_sub : (distinctDegPairs a₁ a₂ a₃ a₄ : ℝ) ≤
          ((maxDistinctDegPairs n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : distinctDegPairs a₁ a₂ a₃ a₄ ≤ maxDistinctDegPairs n - 1)
      linarith [mul_le_mul_of_nonneg_right hdp_le_sub h3pos.le]

private lemma balanced_counts_cases {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hsum : a₁ + a₂ + a₃ + a₄ = n) (heven13 : Even (a₁ + a₃))
    (hbal : (a₁ = n / 4 ∨ a₁ = n / 4 + 1) ∧ (a₂ = n / 4 ∨ a₂ = n / 4 + 1) ∧
      (a₃ = n / 4 ∨ a₃ = n / 4 + 1) ∧ (a₄ = n / 4 ∨ a₄ = n / 4 + 1)) :
    chemMaxCountsMatch n a₁ a₂ a₃ a₄ ∨
      (n % 4 = 3 ∧ a₁ = n / 4 + 1 ∧ a₂ = n / 4 + 1 ∧ a₃ = n / 4 + 1 ∧ a₄ = n / 4) ∨
      (n % 4 = 1 ∧ a₁ = n / 4 ∧ a₂ = n / 4 + 1 ∧ a₃ = n / 4 ∧ a₄ = n / 4) := by
  rcases hbal with ⟨ha1, ha2, ha3, ha4⟩
  rcases heven13 with ⟨t, ht⟩
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · left; rw [chemMaxCountsMatch_iff_exists hn]; right; left
    refine ⟨n / 4, by omega, by omega, ?_⟩
    rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;>
      rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;> omega
  · rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;>
      rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;> (try omega)
    left; rw [chemMaxCountsMatch_iff_exists hn]; right; right; left
    exact ⟨n / 4, by omega, by omega, h1, h2, h3, h4⟩
  · left; rw [chemMaxCountsMatch_iff_exists hn]; right; right; right
    refine ⟨n / 4, by omega, by omega, ?_⟩
    rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;>
      rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;> omega
  · rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;>
      rcases ha3 with h3 | h3 <;> rcases ha4 with h4 | h4 <;> (try omega)
    left; rw [chemMaxCountsMatch_iff_exists hn]; left
    exact ⟨n / 4 + 1, by omega, by omega, h1, h2, h3, h4⟩

private lemma chemIrregFormula_eq_of_match {n a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ} (hn : 7 ≤ n)
    (ha : chemMaxCountsMatch n a₁ a₂ a₃ a₄) (hb : chemMaxCountsMatch n b₁ b₂ b₃ b₄) (p : ℝ) :
    chemIrregFormula p a₁ a₂ a₃ a₄ = chemIrregFormula p b₁ b₂ b₃ b₄ := by
  rw [chemMaxCountsMatch_iff_exists hn] at ha hb
  rcases ha with ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ⟨ha1, ha2, ha3, ha4⟩ | ⟨ha1, ha2, ha3, ha4⟩⟩ <;>
  rcases hb with ⟨m, hm, hmn, hb1, hb2, hb3, hb4⟩ |
    ⟨m, hm, hmn, hb1, hb2, hb3, hb4⟩ |
    ⟨m, hm, hmn, hb1, hb2, hb3, hb4⟩ |
    ⟨m, hm, hmn, ⟨hb1, hb2, hb3, hb4⟩ | ⟨hb1, hb2, hb3, hb4⟩⟩ <;>
  (try omega)
  all_goals
    have hkm : k = m := by omega
    subst hkm; subst ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    simp only [chemIrregFormula]
  all_goals (push_cast; ring)

private lemma chemIrregFormula_gap_mod3 (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) :
    chemIrregFormula p k k k (k - 1) < chemIrregFormula p k (k - 1) k k := by
  have h1lt3 : (1 : ℝ) < (3 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  simp only [chemIrregFormula]; push_cast [hk1]; nlinarith

private lemma chemIrregFormula_gap_mod1 (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) :
    chemIrregFormula p k (k + 1) k k < chemIrregFormula p k k k (k + 1) := by
  have h1lt3 : (1 : ℝ) < (3 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [chemIrregFormula]; push_cast; nlinarith

private lemma chemMaxCountsMatch_props {n a₁ a₂ a₃ a₄ : ℕ} (hn : 7 ≤ n)
    (hmatch : chemMaxCountsMatch n a₁ a₂ a₃ a₄) :
    a₁ + a₂ + a₃ + a₄ = n ∧ distinctDegPairs a₁ a₂ a₃ a₄ = maxDistinctDegPairs n := by
  rw [chemMaxCountsMatch_iff_exists hn] at hmatch
  rcases hmatch with ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ha1, ha2, ha3, ha4⟩ |
    ⟨k, hk, hkn, ⟨ha1, ha2, ha3, ha4⟩ | ⟨ha1, ha2, ha3, ha4⟩⟩
  all_goals
    have hsum : a₁ + a₂ + a₃ + a₄ = n := by omega
    refine ⟨hsum, (distinctDegPairs_le_max_and_eq_iff hsum).2.mpr ?_⟩
    subst hkn ha1 ha2 ha3 ha4
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Full characterization of chemical graphs maximizing `sigmaTotalPowerIrregularity p` on `n ≥ 7`
vertices when `0 < p ≤ logb 3 (3 * n ^ 2 / (3 * n ^ 2 - 8))`: a chemical graph `G` maximizes
`sigmaTotalPowerIrregularity p` among all chemical graphs on `V` if and only if its degree counts
match `chemMaxCountsMatch`. -/
theorem thm_chem_max_iff {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 7 ≤ n) (p : ℝ) (hp0 : 0 < p)
    (hp : p ≤ Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8)))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hGc : IsChemical G) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
      H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) ↔
      chemMaxCountsMatch n (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) := by
  have hcard2 : 2 ≤ Fintype.card V := by omega
  have hGsum : degCount G 1 + degCount G 2 + degCount G 3 + degCount G 4 = n := by
    rw [← hcard]; exact hGc.sum_degCount_eq_card hcard2
  have hG_eq : G.sigmaTotalPowerIrregularity p =
      chemIrregFormula p (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) :=
    hGc.sigmaTotalPowerIrregularity_eq hcard2 hp0
  constructor
  · intro hmax
    obtain ⟨b₁, b₂, b₃, b₄, hbmatch⟩ := exists_chemMaxCounts_of_seven_le hn
    obtain ⟨G₀, hDec0, hG0c, hc1, hc2, hc3, hc4⟩ :=
      exists_isChemical_with_counts_of_card hcard hn hbmatch
    have hG0_eq : @sigmaTotalPowerIrregularity V _ p G₀ hDec0 =
        chemIrregFormula p b₁ b₂ b₃ b₄ := by
      have := hG0c.sigmaTotalPowerIrregularity_eq hcard2 hp0
      rwa [hc1, hc2, hc3, hc4] at this
    have hG0_ge : (maxDistinctDegPairs n : ℝ) ≤ @sigmaTotalPowerIrregularity V _ p G₀ hDec0 := by
      rw [hG0_eq, ← (chemMaxCountsMatch_props hn hbmatch).2]
      exact chemIrregFormula_ge_distinctDegPairs hp0 b₁ b₂ b₃ b₄
    have hG_ge : (maxDistinctDegPairs n : ℝ) ≤ G.sigmaTotalPowerIrregularity p :=
      hG0_ge.trans (hmax G₀ hG0c)
    have hdp_eq : distinctDegPairs (degCount G 1) (degCount G 2) (degCount G 3) (degCount G 4) =
        maxDistinctDegPairs n := by
      have hle := (distinctDegPairs_le_max_and_eq_iff hGsum).1
      by_contra hne
      linarith [chemIrregFormula_lt_max_of_dp_lt hn hGsum (by omega) hp0 hp]
    have hbal := (distinctDegPairs_le_max_and_eq_iff hGsum).2.mp hdp_eq
    rcases balanced_counts_cases hn hGsum (hGc.even_add_degCount_one_three hcard2) hbal with
      hmatch | ⟨hr3, ha1, ha2, ha3, ha4⟩ | ⟨hr1, ha1, ha2, ha3, ha4⟩
    · exact hmatch
    · exfalso; let k := n / 4 + 1
      have hm3 : chemMaxCountsMatch n k (k - 1) k k :=
        (chemMaxCountsMatch_iff_exists hn).mpr (Or.inl ⟨k, by omega, by omega, rfl, rfl, rfl, rfl⟩)
      obtain ⟨G₃, hDec3, hG3c, g1, g2, g3, g4⟩ :=
        exists_isChemical_with_counts_of_card hcard hn hm3
      have hG3_eq : @sigmaTotalPowerIrregularity V _ p G₃ hDec3 =
          chemIrregFormula p k (k - 1) k k := by
        have := hG3c.sigmaTotalPowerIrregularity_eq hcard2 hp0; rwa [g1, g2, g3, g4] at this
      have hG_eq' : G.sigmaTotalPowerIrregularity p = chemIrregFormula p k k k (k - 1) := by
        rw [hG_eq, ha1, ha2, ha3, ha4, show n / 4 = k - 1 by omega]; rfl
      linarith [chemIrregFormula_gap_mod3 k (by omega) hp0, hmax G₃ hG3c]
    · exfalso; let k := n / 4
      have hm1 : chemMaxCountsMatch n k k k (k + 1) := (chemMaxCountsMatch_iff_exists hn).mpr
        (Or.inr (Or.inr (Or.inl ⟨k, by omega, by omega, rfl, rfl, rfl, rfl⟩)))
      obtain ⟨G₁, hDec1, hG1c, g1, g2, g3, g4⟩ :=
        exists_isChemical_with_counts_of_card hcard hn hm1
      have hG1_eq : @sigmaTotalPowerIrregularity V _ p G₁ hDec1 =
          chemIrregFormula p k k k (k + 1) := by
        have := hG1c.sigmaTotalPowerIrregularity_eq hcard2 hp0; rwa [g1, g2, g3, g4] at this
      have hG_eq' : G.sigmaTotalPowerIrregularity p = chemIrregFormula p k (k + 1) k k := by
        rw [hG_eq, ha1, ha2, ha3, ha4]
      linarith [chemIrregFormula_gap_mod1 k (by omega) hp0, hmax G₁ hG1c]
  · intro hGmatch H _ hHc
    have hHsum : degCount H 1 + degCount H 2 + degCount H 3 + degCount H 4 = n := by
      rw [← hcard]; exact hHc.sum_degCount_eq_card hcard2
    have hH_eq : H.sigmaTotalPowerIrregularity p =
        chemIrregFormula p (degCount H 1) (degCount H 2) (degCount H 3) (degCount H 4) :=
      hHc.sigmaTotalPowerIrregularity_eq hcard2 hp0
    have hG_ge : (maxDistinctDegPairs n : ℝ) ≤ G.sigmaTotalPowerIrregularity p := by
      rw [hG_eq, ← (chemMaxCountsMatch_props hn hGmatch).2]
      exact chemIrregFormula_ge_distinctDegPairs hp0 _ _ _ _
    rcases lt_or_eq_of_le (distinctDegPairs_le_max_and_eq_iff hHsum).1 with hlt | heq
    · linarith [chemIrregFormula_lt_max_of_dp_lt hn hHsum hlt hp0 hp]
    · have hbal := (distinctDegPairs_le_max_and_eq_iff hHsum).2.mp heq
      rcases balanced_counts_cases hn hHsum (hHc.even_add_degCount_one_three hcard2) hbal with
        hHmatch | ⟨hr3, ha1, ha2, ha3, ha4⟩ | ⟨hr1, ha1, ha2, ha3, ha4⟩
      · rw [hH_eq, hG_eq, chemIrregFormula_eq_of_match hn hHmatch hGmatch p]
      · let k := n / 4 + 1
        have hm3 : chemMaxCountsMatch n k (k - 1) k k := (chemMaxCountsMatch_iff_exists hn).mpr
          (Or.inl ⟨k, by omega, by omega, rfl, rfl, rfl, rfl⟩)
        have hH_eq' : H.sigmaTotalPowerIrregularity p = chemIrregFormula p k k k (k - 1) := by
          rw [hH_eq, ha1, ha2, ha3, ha4, show n / 4 = k - 1 by omega]; rfl
        rw [hH_eq', hG_eq, chemIrregFormula_eq_of_match hn hGmatch hm3 p]
        exact (chemIrregFormula_gap_mod3 k (by omega) hp0).le
      · let k := n / 4
        have hm1 : chemMaxCountsMatch n k k k (k + 1) := (chemMaxCountsMatch_iff_exists hn).mpr
          (Or.inr (Or.inr (Or.inl ⟨k, by omega, by omega, rfl, rfl, rfl, rfl⟩)))
        have hH_eq' : H.sigmaTotalPowerIrregularity p = chemIrregFormula p k (k + 1) k k := by
          rw [hH_eq, ha1, ha2, ha3, ha4]
        rw [hH_eq', hG_eq, chemIrregFormula_eq_of_match hn hGmatch hm1 p]
        exact (chemIrregFormula_gap_mod1 k (by omega) hp0).le

/-- Characterization of chemical graphs `G` on `n ≥ 7` vertices maximizing
`sigmaTotalPowerIrregularity p` when `0 < p ≤ logb 3 (3 * n ^ 2 / (3 * n ^ 2 - 8))`: the degree
multiplicities `(degCount G 1, degCount G 2, degCount G 3, degCount G 4)` are uniquely forced
(up to the two symmetric options when `n = 4 * k + 2`) according to `n mod 4`. -/
theorem thm_chem_max {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (hn : 7 ≤ n) (p : ℝ) (hp0 : 0 < p)
    (hp : p ≤ Real.logb 3 ((3 * (n : ℝ) ^ 2) / (3 * (n : ℝ) ^ 2 - 8)))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hGc : IsChemical G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
      H.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity p) :
    (∀ k, n = 4 * k - 1 →
      degCount G 1 = k ∧ degCount G 2 = k - 1 ∧ degCount G 3 = k ∧ degCount G 4 = k) ∧
    (∀ k, n = 4 * k →
      degCount G 1 = k ∧ degCount G 2 = k ∧ degCount G 3 = k ∧ degCount G 4 = k) ∧
    (∀ k, n = 4 * k + 1 →
      degCount G 1 = k ∧ degCount G 2 = k ∧ degCount G 3 = k ∧ degCount G 4 = k + 1) ∧
    (∀ k, n = 4 * k + 2 →
      (degCount G 1 = k ∧ degCount G 2 = k + 1 ∧ degCount G 3 = k ∧ degCount G 4 = k + 1) ∨
      (degCount G 1 = k + 1 ∧ degCount G 2 = k ∧ degCount G 3 = k + 1 ∧ degCount G 4 = k)) :=
  (thm_chem_max_iff hcard hn p hp0 hp G hGc).mp hmax

/-! #### Joint Non-Vacuity and Connectedness-Essentiality Witnesses -/

/-- Joint non-vacuity witness at `n = 7` (`Nontrivial (Fin 7)`): there exists a connected chemical
graph on `Fin 7` with degree counts `(2, 1, 2, 2)` that maximizes `sigmaTotalPowerIrregularity p`
over all chemical graphs on `Fin 7` at `p = Real.logb 3 (147 / 139) > 0`. -/
theorem thm_chem_max_fin7_witness :
    Nontrivial (Fin 7) ∧
      0 < Real.logb 3 ((147 : ℝ) / 139) ∧
      ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
        IsChemical G ∧
          degCount G 1 = 2 ∧ degCount G 2 = 1 ∧ degCount G 3 = 2 ∧ degCount G 4 = 2 ∧
          ∀ (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj], IsChemical H →
            H.sigmaTotalPowerIrregularity (Real.logb 3 ((147 : ℝ) / 139)) ≤
              G.sigmaTotalPowerIrregularity (Real.logb 3 ((147 : ℝ) / 139)) := by
  have hp0 : 0 < Real.logb 3 ((147 : ℝ) / 139) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hmatch : chemMaxCountsMatch 7 2 1 2 2 := (chemMaxCountsMatch_iff_exists (by decide)).mpr
    (Or.inl ⟨2, by decide, by decide, rfl, rfl, rfl, rfl⟩)
  obtain ⟨G, hDec, hGc, h1, h2, h3, h4⟩ :=
    exists_isChemical_with_counts_of_seven_le (by decide) hmatch
  refine ⟨inferInstance, hp0, G, hDec, hGc, h1, h2, h3, h4, ?_⟩
  have hp_eq : Real.logb 3 ((147 : ℝ) / 139) ≤
      Real.logb 3 ((3 * ((7 : ℕ) : ℝ) ^ 2) / (3 * ((7 : ℕ) : ℝ) ^ 2 - 8)) := by norm_num
  exact (thm_chem_max_iff (Fintype.card_fin 7) (by decide)
    (Real.logb 3 ((147 : ℝ) / 139)) hp0 hp_eq G hGc).mpr (by rwa [h1, h2, h3, h4])

/-- Joint non-vacuity witness at `n = 8` (`Nontrivial (Fin 8)`): there exists a connected chemical
graph on `Fin 8` with degree counts `(2, 2, 2, 2)` that maximizes `sigmaTotalPowerIrregularity p`
over all chemical graphs on `Fin 8` at `p = Real.logb 3 (192 / 184) > 0`. -/
theorem thm_chem_max_fin8_witness :
    Nontrivial (Fin 8) ∧
      0 < Real.logb 3 ((192 : ℝ) / 184) ∧
      ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
        IsChemical G ∧
          degCount G 1 = 2 ∧ degCount G 2 = 2 ∧ degCount G 3 = 2 ∧ degCount G 4 = 2 ∧
          ∀ (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj], IsChemical H →
            H.sigmaTotalPowerIrregularity (Real.logb 3 ((192 : ℝ) / 184)) ≤
              G.sigmaTotalPowerIrregularity (Real.logb 3 ((192 : ℝ) / 184)) := by
  have hp0 : 0 < Real.logb 3 ((192 : ℝ) / 184) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hmatch : chemMaxCountsMatch 8 2 2 2 2 := (chemMaxCountsMatch_iff_exists (by decide)).mpr
    (Or.inr (Or.inl ⟨2, by decide, by decide, rfl, rfl, rfl, rfl⟩))
  obtain ⟨G, hDec, hGc, h1, h2, h3, h4⟩ :=
    exists_isChemical_with_counts_of_seven_le (by decide) hmatch
  refine ⟨inferInstance, hp0, G, hDec, hGc, h1, h2, h3, h4, ?_⟩
  have hp_eq : Real.logb 3 ((192 : ℝ) / 184) ≤
      Real.logb 3 ((3 * ((8 : ℕ) : ℝ) ^ 2) / (3 * ((8 : ℕ) : ℝ) ^ 2 - 8)) := by norm_num
  exact (thm_chem_max_iff (Fintype.card_fin 8) (by decide)
    (Real.logb 3 ((192 : ℝ) / 184)) hp0 hp_eq G hGc).mpr (by rwa [h1, h2, h3, h4])

private def disconnectedDeg7Adj (u v : Fin 7) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 2 || v.val == 3 || v.val == 4)) ||
  (v.val == 0 && (u.val == 1 || u.val == 2 || u.val == 3 || u.val == 4)) ||
  (u.val == 1 && (v.val == 2 || v.val == 3 || v.val == 4)) ||
  (v.val == 1 && (u.val == 2 || u.val == 3 || u.val == 4)) ||
  (u.val == 2 && (v.val == 3 || v.val == 5)) ||
  (v.val == 2 && (u.val == 3 || u.val == 5))

private def disconnectedDeg7Graph : SimpleGraph (Fin 7) where
  Adj u v := disconnectedDeg7Adj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelDisconnectedDeg7Graph :
    DecidableRel disconnectedDeg7Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (disconnectedDeg7Adj u v = true))

/-- Connectedness in `IsChemical` is mathematically essential: at `n = 7` and
`p = Real.logb 3 (147 / 139)`, a disconnected graph on `Fin 7` with maximum degree at most `4`
(having degree sequence `(0, 1, 2, 3, 4, 4, 4)`) achieves strictly larger
`sigmaTotalPowerIrregularity p` than every connected chemical graph on `Fin 7` (and hence strictly
larger than any `(1², 2¹, 3², 4²)` chemical graph). -/
theorem chemical_connected_essential_witness :
    let p := Real.logb 3 ((147 : ℝ) / 139)
    ∃ (D : SimpleGraph (Fin 7)) (_ : DecidableRel D.Adj),
      ¬ D.Connected ∧ (∀ v : Fin 7, D.degree v ≤ 4) ∧
        ∀ (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj], IsChemical G →
          G.sigmaTotalPowerIrregularity p < D.sigmaTotalPowerIrregularity p := by
  intro p
  have hp0 : 0 < p := Real.logb_pos (by norm_num) (by norm_num)
  have hdeg4 : ∀ v : Fin 7, disconnectedDeg7Graph.degree v ≤ 4 := fun v ↦ by
    fin_cases v <;> decide
  refine ⟨disconnectedDeg7Graph, inferInstance, ?_, hdeg4, ?_⟩
  · intro hconn
    obtain ⟨w⟩ := hconn.preconnected 6 0
    match w with
    | .cons hadj _ => exact (by decide : ∀ x : Fin 7, ¬ disconnectedDeg7Graph.Adj 6 x) _ hadj
  · intro G hGDec hGc
    obtain ⟨_, _, Gopt, _, hGopt_c, hc1, hc2, hc3, hc4, hopt_max⟩ := thm_chem_max_fin7_witness
    have hG_le : G.sigmaTotalPowerIrregularity p ≤ 8 + 6 * (2 : ℝ) ^ p + 4 * (3 : ℝ) ^ p := by
      have hle := hopt_max G hGc
      have hGopt_eq := hGopt_c.sigmaTotalPowerIrregularity_eq (by decide) hp0
      rw [hc1, hc2, hc3, hc4] at hGopt_eq
      norm_num at hGopt_eq
      linarith
    have hD_eq : disconnectedDeg7Graph.sigmaTotalPowerIrregularity p =
        6 + 5 * (2 : ℝ) ^ p + 4 * (3 : ℝ) ^ p + 3 * (4 : ℝ) ^ p := by
      rw [sigmaTotalPowerIrregularity_def,
        pairPowerDeviation_eq_sum_classes_of_subset hp0
          (fun v ↦ disconnectedDeg7Graph.degree v)
          (fun v ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdeg4 v⟩)]
      have hIcc : Finset.Icc 0 4 = ({0, 1, 2, 3, 4} : Finset ℕ) := by decide
      have hf0 : (Finset.Icc 0 4).filter (fun y ↦ 0 < y) = {1, 2, 3, 4} := by decide
      have hf1 : (Finset.Icc 0 4).filter (fun y ↦ 1 < y) = {2, 3, 4} := by decide
      have hf2 : (Finset.Icc 0 4).filter (fun y ↦ 2 < y) = {3, 4} := by decide
      have hf3 : (Finset.Icc 0 4).filter (fun y ↦ 3 < y) = {4} := by decide
      have hf4 : (Finset.Icc 0 4).filter (fun y ↦ 4 < y) = ∅ := by decide
      have hc0 : #(Finset.univ.filter fun v : Fin 7 ↦ disconnectedDeg7Graph.degree v = 0) = 1 :=
        by decide
      have hc1' : #(Finset.univ.filter fun v : Fin 7 ↦ disconnectedDeg7Graph.degree v = 1) = 1 :=
        by decide
      have hc2' : #(Finset.univ.filter fun v : Fin 7 ↦ disconnectedDeg7Graph.degree v = 2) = 1 :=
        by decide
      have hc3' : #(Finset.univ.filter fun v : Fin 7 ↦ disconnectedDeg7Graph.degree v = 3) = 1 :=
        by decide
      have hc4' : #(Finset.univ.filter fun v : Fin 7 ↦ disconnectedDeg7Graph.degree v = 4) = 3 :=
        by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← hIcc,
        hf0, hf1, hf2, hf3, hf4,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
        hc0, hc1', hc2', hc3', hc4']
      norm_num [Real.one_rpow]; ring
    have h4eq : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
    have hgap : (0 : ℝ) < (3 * (2 : ℝ) ^ p + 2) * ((2 : ℝ) ^ p - 1) := by positivity
    rw [hD_eq, h4eq]; linarith

end ChemicalMaximization

/-! ### 4. Regular Chemical Minimizers -/

section ChemicalMinimizers

variable {V : Type*}

/-- Every connected `d`-regular graph with `d ≤ 4` is chemical. -/
theorem IsRegularOfDegree.isChemical {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hconn : G.Connected) (hd : d ≤ 4) : IsChemical G :=
  ⟨hconn, fun v ↦ (hreg v).le.trans hd⟩

/-- Every connected regular simple graph having a vertex of degree at most `4` is chemical. -/
theorem IsRegular.isChemical_of_connected_of_degree_le_four {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegular) (hconn : G.Connected) (hdeg : ∃ v : V, G.degree v ≤ 4) :
    IsChemical G := by
  obtain ⟨d, hd⟩ := hreg
  obtain ⟨v₀, hv₀⟩ := hdeg
  exact IsRegularOfDegree.isChemical hd hconn (hd v₀ ▸ hv₀)

/-- Every connected regular finite simple graph with degree at most `4` is chemical, has
`sigmaTotalPowerIrregularity p = 0` for `0 < p`, and minimizes `sigmaTotalPowerIrregularity p`
among all chemical graphs on `V`. -/
theorem IsRegular.isChemical_minimizes_sigmaTotalPowerIrregularity [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ 4) {p : ℝ} (hp : 0 < p) :
    IsChemical G ∧ G.sigmaTotalPowerIrregularity p = 0 ∧
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsChemical H →
        G.sigmaTotalPowerIrregularity p ≤ H.sigmaTotalPowerIrregularity p := by
  have hzero : G.sigmaTotalPowerIrregularity p = 0 := hreg.sigmaTotalPowerIrregularity_eq_zero hp
  refine ⟨⟨hconn, hdeg⟩, hzero, fun H _ _ ↦ ?_⟩
  rw [hzero]
  exact H.sigmaTotalPowerIrregularity_nonneg p

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` is `2`-regular. -/
theorem cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` is chemical. -/
theorem cycleGraph_isChemical {n : ℕ} (hn : 3 ≤ n) : IsChemical (cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact IsRegularOfDegree.isChemical (fun _ ↦ cycleGraph_degree_three_le)
    (connected_cycleGraph_add_one (n := m + 2)) (by decide)

/-- For `3 ≤ n` and `0 < p`, `cycleGraph n` has `sigmaTotalPowerIrregularity p = 0` and
minimizes `sigmaTotalPowerIrregularity p` among all chemical graphs on `Fin n`. -/
theorem cycleGraph_minimizes_sigmaTotalPowerIrregularity {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    (cycleGraph n).sigmaTotalPowerIrregularity p = 0 ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
        (cycleGraph n).sigmaTotalPowerIrregularity p ≤ H.sigmaTotalPowerIrregularity p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegular := ⟨2, fun _ ↦ cycleGraph_degree_three_le⟩
  exact (IsRegular.isChemical_minimizes_sigmaTotalPowerIrregularity hreg
    (connected_cycleGraph_add_one (n := m + 2))
    (fun v ↦ by rw [cycleGraph_degree_three_le]; decide) hp).2

private lemma fin_val_neg_of_ne_zero {n : ℕ} [NeZero n] {a : Fin n} (ha : a ≠ 0) :
    (-a).val = n - a.val := by
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
  have hlt1 : a.val < n := a.isLt
  have hlt2 : (-a).val < n := (-a).isLt
  have hmod : (a.val + (-a).val) % n = 0 := by
    have h0 : (a + (-a) : Fin n).val = 0 := by simp
    rwa [Fin.val_add] at h0
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma fin_val_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n).val = 2 := by
  simp [Nat.mod_eq_of_lt (by omega : 2 < n)]

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h
  rw [fin_val_one hn, Fin.val_zero] at hval
  omega

private lemma fin_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h
  rw [fin_val_two hn, Fin.val_zero] at hval
  omega

/-- Connected `4`-regular circulant simple graph on `Fin n` (for `5 ≤ n`), witnessing the
regular chemical degree sequence `(1^0, 2^0, 3^0, 4^n)`. -/
def fourRegularCirculantFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      let d := (i - j : Fin n).val
      d = 1 ∨ d = 2 ∨ d = n - 1 ∨ d = n - 2
  symm := ⟨fun i j ⟨hne, hd⟩ ↦ by
    have : NeZero n := i.neZero
    have ha : (i - j : Fin n) ≠ 0 := sub_ne_zero.mpr hne
    have hneg : (j - i : Fin n).val = n - (i - j : Fin n).val := by
      rw [show j - i = -(i - j) by abel]
      exact fin_val_neg_of_ne_zero ha
    have ha_pos : 0 < (i - j : Fin n).val := Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
    have ha_lt : (i - j : Fin n).val < n := (i - j : Fin n).isLt
    refine ⟨hne.symm, ?_⟩
    dsimp only at hd ⊢
    rw [hneg]
    omega⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `fourRegularCirculantFin`. -/
instance instDecidableRelFourRegularCirculantFin (n : ℕ) :
    DecidableRel (fourRegularCirculantFin n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧
    let d := (i - j : Fin n).val
    d = 1 ∨ d = 2 ∨ d = n - 1 ∨ d = n - 2))

/-- Definitional unfolding of adjacency in `fourRegularCirculantFin`. -/
theorem fourRegularCirculantFin_adj {n : ℕ} (i j : Fin n) :
    (fourRegularCirculantFin n).Adj i j ↔
      i ≠ j ∧
        let d := (i - j : Fin n).val
        d = 1 ∨ d = 2 ∨ d = n - 1 ∨ d = n - 2 :=
  Iff.rfl

/-- For `2 ≤ n`, consecutive vertices `i` and `i + 1` in `Fin n` are adjacent in
`fourRegularCirculantFin n`. -/
theorem fourRegularCirculantFin_adj_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (fourRegularCirculantFin n).Adj i (i + 1) := by
  have h1 := fin_val_one hn
  have hne1 := fin_one_ne_zero hn
  refine (fourRegularCirculantFin_adj i (i + 1)).mpr ⟨fun h ↦ hne1 (by simpa using h.symm), ?_⟩
  change let d := (i - (i + 1) : Fin n).val; d = 1 ∨ d = 2 ∨ d = n - 1 ∨ d = n - 2
  rw [show (i - (i + 1) : Fin n) = -(1 : Fin n) by abel, fin_val_neg_of_ne_zero hne1, h1]
  exact Or.inr (Or.inr (Or.inl rfl))

/-- For `5 ≤ n`, `fourRegularCirculantFin n` is connected. -/
theorem fourRegularCirculantFin_connected {n : ℕ} (hn : 5 ≤ n) :
    (fourRegularCirculantFin n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hreach : ∀ k (hk : k < n),
      (fourRegularCirculantFin n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hstep : (⟨k, by omega⟩ + (1 : Fin n)) = ⟨k + 1, hk⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])
      have hadj : (fourRegularCirculantFin n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
        hstep ▸ fourRegularCirculantFin_adj_add_one (by omega) ⟨k, by omega⟩
      exact (ih (by omega)).trans hadj.reachable
  exact Connected.mk fun u v ↦ (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)

/-- For `5 ≤ n`, the neighbor finset of `i` in `fourRegularCirculantFin n` is
`{i - 2, i - 1, i + 1, i + 2}`. -/
theorem fourRegularCirculantFin_neighborFinset {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : Fin n) :
    (fourRegularCirculantFin n).neighborFinset i = {i - 2, i - 1, i + 1, i + 2} := by
  have h1 := fin_val_one (by omega : 2 ≤ n)
  have h2 := fin_val_two (by omega : 3 ≤ n)
  have hne1 := fin_one_ne_zero (by omega : 2 ≤ n)
  have hne2 := fin_two_ne_zero (by omega : 3 ≤ n)
  have hn1 : (-(1 : Fin n)).val = n - 1 := by rw [fin_val_neg_of_ne_zero hne1, h1]
  have hn2 : (-(2 : Fin n)).val = n - 2 := by rw [fin_val_neg_of_ne_zero hne2, h2]
  ext j
  rw [mem_neighborFinset, fourRegularCirculantFin_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hd⟩
    rcases hd with hd | hd | hd | hd
    · have hsub : i - j = 1 := Fin.ext (hd.trans h1.symm)
      exact Or.inr (Or.inl (by rw [← hsub]; abel))
    · have hsub : i - j = 2 := Fin.ext (hd.trans h2.symm)
      exact Or.inl (by rw [← hsub]; abel)
    · have hsub : i - j = -1 := Fin.ext (hd.trans hn1.symm)
      exact Or.inr (Or.inr (Or.inl (by rw [← sub_neg_eq_add, ← hsub]; abel)))
    · have hsub : i - j = -2 := Fin.ext (hd.trans hn2.symm)
      exact Or.inr (Or.inr (Or.inr (by rw [← sub_neg_eq_add, ← hsub]; abel)))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun h ↦ hne2 ?_, ?_⟩
      · have h0 : (i - (i - 2) : Fin n) = 0 := by rw [← h]; abel
        simpa [show (i - (i - 2) : Fin n) = 2 by abel] using h0
      · show (i - (i - 2) : Fin n).val = 1 ∨ _
        rw [show (i - (i - 2) : Fin n) = 2 by abel, h2]
        exact Or.inr (Or.inl rfl)
    · refine ⟨fun h ↦ hne1 ?_, ?_⟩
      · have h0 : (i - (i - 1) : Fin n) = 0 := by rw [← h]; abel
        simpa [show (i - (i - 1) : Fin n) = 1 by abel] using h0
      · show (i - (i - 1) : Fin n).val = 1 ∨ _
        rw [show (i - (i - 1) : Fin n) = 1 by abel, h1]
        exact Or.inl rfl
    · refine ⟨fun h ↦ hne1 (by simpa using h.symm), ?_⟩
      show (i - (i + 1) : Fin n).val = 1 ∨ _
      rw [show (i - (i + 1) : Fin n) = -1 by abel, hn1]
      exact Or.inr (Or.inr (Or.inl rfl))
    · refine ⟨fun h ↦ hne2 (by simpa using h.symm), ?_⟩
      show (i - (i + 2) : Fin n).val = 1 ∨ _
      rw [show (i - (i + 2) : Fin n) = -2 by abel, hn2]
      exact Or.inr (Or.inr (Or.inr rfl))

/-- For `5 ≤ n`, `fourRegularCirculantFin n` is `4`-regular. -/
theorem fourRegularCirculantFin_isRegularOfDegree {n : ℕ} (hn : 5 ≤ n) :
    (fourRegularCirculantFin n).IsRegularOfDegree 4 := by
  intro i
  have : NeZero n := ⟨by omega⟩
  have h1 := fin_val_one (by omega : 2 ≤ n)
  have h2 := fin_val_two (by omega : 3 ≤ n)
  have hne1 := fin_one_ne_zero (by omega : 2 ≤ n)
  have hne2 := fin_two_ne_zero (by omega : 3 ≤ n)
  have hv_m2 : (i - (i - 2) : Fin n).val = 2 := by rw [show i - (i - 2) = 2 by abel, h2]
  have hv_m1 : (i - (i - 1) : Fin n).val = 1 := by rw [show i - (i - 1) = 1 by abel, h1]
  have hv_p1 : (i - (i + 1) : Fin n).val = n - 1 := by
    rw [show i - (i + 1) = -1 by abel, fin_val_neg_of_ne_zero hne1, h1]
  have hv_p2 : (i - (i + 2) : Fin n).val = n - 2 := by
    rw [show i - (i + 2) = -2 by abel, fin_val_neg_of_ne_zero hne2, h2]
  have hne_of : ∀ x y : Fin n, (i - x).val ≠ (i - y).val → x ≠ y :=
    fun _ _ hne hxy ↦ hne (congrArg (fun z : Fin n ↦ (i - z).val) hxy)
  have hm2_m1 : i - 2 ≠ i - 1 := hne_of _ _ (by rw [hv_m2, hv_m1]; omega)
  have hm2_p1 : i - 2 ≠ i + 1 := hne_of _ _ (by rw [hv_m2, hv_p1]; omega)
  have hm2_p2 : i - 2 ≠ i + 2 := hne_of _ _ (by rw [hv_m2, hv_p2]; omega)
  have hm1_p1 : i - 1 ≠ i + 1 := hne_of _ _ (by rw [hv_m1, hv_p1]; omega)
  have hm1_p2 : i - 1 ≠ i + 2 := hne_of _ _ (by rw [hv_m1, hv_p2]; omega)
  have hp1_p2 : i + 1 ≠ i + 2 := hne_of _ _ (by rw [hv_p1, hv_p2]; omega)
  rw [← (fourRegularCirculantFin n).card_neighborFinset_eq_degree,
    fourRegularCirculantFin_neighborFinset hn i,
    Finset.card_insert_of_notMem (by simp [hm2_m1, hm2_p1, hm2_p2]),
    Finset.card_insert_of_notMem (by simp [hm1_p1, hm1_p2]),
    Finset.card_pair hp1_p2]

/-- For `5 ≤ n`, `fourRegularCirculantFin n` is chemical. -/
theorem fourRegularCirculantFin_isChemical {n : ℕ} (hn : 5 ≤ n) :
    IsChemical (fourRegularCirculantFin n) :=
  IsRegularOfDegree.isChemical (fourRegularCirculantFin_isRegularOfDegree hn)
    (fourRegularCirculantFin_connected hn) (by decide)

/-- For `5 ≤ n`, `fourRegularCirculantFin n` realizes the regular chemical degree sequence
`(1^0, 2^0, 3^0, 4^n)`. -/
theorem fourRegularCirculantFin_degCounts {n : ℕ} (hn : 5 ≤ n) :
    degCount (fourRegularCirculantFin n) 1 = 0 ∧
      degCount (fourRegularCirculantFin n) 2 = 0 ∧
      degCount (fourRegularCirculantFin n) 3 = 0 ∧
      degCount (fourRegularCirculantFin n) 4 = n := by
  have hreg := fourRegularCirculantFin_isRegularOfDegree hn
  have hzero : ∀ d : ℕ, d ≠ 4 → degCount (fourRegularCirculantFin n) d = 0 := fun d hd ↦ by
    rw [degCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [Finset.mem_filter] at hi
    exact hd (hi.2.symm.trans (hreg i))
  refine ⟨hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide), ?_⟩
  rw [degCount_def]
  have huniv : (Finset.univ.filter fun i : Fin n ↦
      (fourRegularCirculantFin n).degree i = 4) = Finset.univ := by
    ext i
    simp [hreg i]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- For `5 ≤ n` and `0 < p`, `fourRegularCirculantFin n` has `sigmaTotalPowerIrregularity p = 0`
and minimizes `sigmaTotalPowerIrregularity p` among all chemical graphs on `Fin n`. -/
theorem fourRegularCirculantFin_minimizes_sigmaTotalPowerIrregularity {n : ℕ} (hn : 5 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    (fourRegularCirculantFin n).sigmaTotalPowerIrregularity p = 0 ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsChemical H →
        (fourRegularCirculantFin n).sigmaTotalPowerIrregularity p ≤
          H.sigmaTotalPowerIrregularity p := by
  have hreg : (fourRegularCirculantFin n).IsRegular :=
    ⟨4, fourRegularCirculantFin_isRegularOfDegree hn⟩
  exact (IsRegular.isChemical_minimizes_sigmaTotalPowerIrregularity hreg
    (fourRegularCirculantFin_connected hn)
    (fun v ↦ (fourRegularCirculantFin_isRegularOfDegree hn v).le) hp).2

end ChemicalMinimizers

end Papers.arxiv_2411_01530
