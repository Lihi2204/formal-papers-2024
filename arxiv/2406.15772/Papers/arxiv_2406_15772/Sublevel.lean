module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_15772.Defs
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

/-!
# Boundary Sublevel Filtration and Homological Conjecture

This module formalizes Section 7 of Badra and Singh, *Center and radius of a subset of metric
space* (`arXiv:2406.15772v1`), proved under standard Lean axioms: the absorption and closedness
properties of the boundary-distance sublevel filtration `boundarySublevel A α`, disjointness from
`subsetCenter A` and from `δ`-neighborhoods of subsets `K ⊆ subsetCenter A` at threshold
`subsetRadius A - ENNReal.ofReal δ`, and the open homological conjecture relating `(n - 1)`-st
singular Betti numbers of `boundarySublevel A α` and `A` to the `0`-th Betti number of
`subsetCenter A`.

## Main declarations

- `Papers.arxiv_2406_15772.boundarySublevel_eq_self_of_subsetRadius_le`: for
  `subsetRadius A ≤ α`, `boundarySublevel A α = A`.
- `Papers.arxiv_2406_15772.disjoint_subsetCenter_boundarySublevel`: for `α < subsetRadius A`,
  `Disjoint (subsetCenter A) (boundarySublevel A α)`.
- `Papers.arxiv_2406_15772.disjoint_cavity_boundarySublevel`: for `K ⊆ subsetCenter A`,
  `0 < δ`, `ENNReal.ofReal δ ≤ subsetRadius A < ⊤`, and `α = subsetRadius A - ENNReal.ofReal δ`,
  `Disjoint {b ∈ A | infEDist b K < ENNReal.ofReal δ} (boundarySublevel A α)`.
- `Papers.arxiv_2406_15772.isClosed_preimage_boundarySublevel`: each `boundarySublevel A α` is
  closed in the subspace topology of `A`.
- `Papers.arxiv_2406_15772.singularHomologyℝ`,
  `Papers.arxiv_2406_15772.SublevelBettiConjecture`,
  `Papers.arxiv_2406_15772.sublevelBettiConjecture_def`,
  `Papers.arxiv_2406_15772.sublevelBettiConjecture_iff`,
  `Papers.arxiv_2406_15772.SublevelBettiConjecture.bettiNumber_eq`: open homological conjecture
  over `EuclideanSpace ℝ (Fin n)` via `Module.rank` and `TauCeti.bettiNumber ℝ`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 7 (sublevel filtration at line 1032, cavity disjointness around
  `K ⊆ subsetCenter A` at line 1037, and homological conjecture at line 1041).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Sublevel Filtration Properties -/

section SublevelProperties

variable {X : Type*} [PseudoMetricSpace X]

/-- When `subsetRadius A ≤ α`, every point `a ∈ A` satisfies `infEDist a (frontier A) ≤ α`, so
`boundarySublevel A α = A`. -/
theorem boundarySublevel_eq_self_of_subsetRadius_le {A : Set X} {α : ℝ≥0∞}
    (hle : subsetRadius A ≤ α) :
    boundarySublevel A α = A := by
  ext a
  simp only [mem_boundarySublevel_iff, and_iff_left_iff_imp]
  intro ha
  exact (infEDist_le_subsetRadius ha).trans hle

/-- For `α < subsetRadius A`, `subsetCenter A` is disjoint from `boundarySublevel A α`. -/
theorem disjoint_subsetCenter_boundarySublevel {A : Set X} {α : ℝ≥0∞}
    (hlt : α < subsetRadius A) :
    Disjoint (subsetCenter A) (boundarySublevel A α) := by
  rw [disjoint_left]
  intro a ha_cent ha_sub
  have heq : infEDist a (frontier A) = subsetRadius A :=
    (subsetRadius_eq_infEDist_of_mem ha_cent).symm
  exact hlt.not_ge (heq ▸ (mem_boundarySublevel_iff.mp ha_sub).2)

/-- For any `K ⊆ subsetCenter A` and `0 < δ` with `ENNReal.ofReal δ ≤ subsetRadius A < ⊤`, the
`δ`-neighborhood `{b ∈ A | infEDist b K < ENNReal.ofReal δ}` in `A` is disjoint from
`boundarySublevel A (subsetRadius A - ENNReal.ofReal δ)`. -/
theorem disjoint_cavity_boundarySublevel {A K : Set X} (hK : K ⊆ subsetCenter A)
    (hfin : subsetRadius A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hle : ENNReal.ofReal δ ≤ subsetRadius A) :
    Disjoint {b ∈ A | infEDist b K < ENNReal.ofReal δ}
      (boundarySublevel A (subsetRadius A - ENNReal.ofReal δ)) := by
  rw [disjoint_left]
  rintro b ⟨_, hbK⟩ hb_sub
  obtain ⟨_, hb_le⟩ := mem_boundarySublevel_iff.mp hb_sub
  obtain ⟨k, hk, hk_lt⟩ := infEDist_lt_iff.mp hbK
  have hk_cent : k ∈ subsetCenter A := hK hk
  have hk_fr : infEDist k (frontier A) = subsetRadius A :=
    (subsetRadius_eq_infEDist_of_mem hk_cent).symm
  have htri : subsetRadius A ≤ edist k b + infEDist b (frontier A) := by
    rw [← hk_fr]
    exact infEDist_le_edist_add_infEDist
  rw [edist_comm] at hk_lt
  have hrad_pos : 0 < subsetRadius A := (ENNReal.ofReal_pos.mpr hδ).trans_le hle
  have hb_ne_top : infEDist b (frontier A) ≠ ⊤ :=
    (hb_le.trans_lt (ENNReal.sub_lt_self hfin hrad_pos.ne'
      (ENNReal.ofReal_pos.mpr hδ).ne')).ne_top
  have hsum_eq : ENNReal.ofReal δ + (subsetRadius A - ENNReal.ofReal δ) = subsetRadius A :=
    add_tsub_cancel_of_le hle
  have hsum : edist k b + infEDist b (frontier A) <
      ENNReal.ofReal δ + (subsetRadius A - ENNReal.ofReal δ) :=
    ENNReal.add_lt_add_of_lt_of_le hb_ne_top hk_lt hb_le
  rw [hsum_eq] at hsum
  exact hsum.not_ge htri

/-- Each sublevel set `boundarySublevel A α` is closed in the subspace topology of `A` because
`a ↦ infEDist a (frontier A)` is continuous. -/
theorem isClosed_preimage_boundarySublevel (A : Set X) (α : ℝ≥0∞) :
    IsClosed ((Subtype.val : A → X) ⁻¹' boundarySublevel A α) := by
  have h_eq : ((Subtype.val : A → X) ⁻¹' boundarySublevel A α) =
      {x : A | infEDist x.1 (frontier A) ≤ α} := by
    ext ⟨a, ha⟩
    simp [ha]
  rw [h_eq]
  exact isClosed_le (continuous_infEDist.comp continuous_subtype_val) continuous_const

end SublevelProperties

/-! ### Homological Conjecture Predicate -/

section HomologicalConjecture

/-- The singular homology `ℝ`-vector space in degree `j` of a topological space `S`. -/
noncomputable abbrev singularHomologyℝ (S : Type) [TopologicalSpace S] (j : ℕ) :
    ModuleCat.{0} ℝ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) j).obj
    (ModuleCat.of ℝ ℝ)).obj (TopCat.of S)

/-- Cardinal rank formulation of the boundary-sublevel Betti-number conjecture: for every proper
subset `A` of `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) with `0 < subsetRadius A`, there exists
`α < subsetRadius A` such that the `(n - 1)`-st singular homology rank of `boundarySublevel A α`
over `ℝ` equals the sum of the `(n - 1)`-st singular homology rank of `A` and the `0`-th singular
homology rank of `subsetCenter A`. -/
def SublevelBettiConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
    A ≠ Set.univ → 0 < subsetRadius A →
      ∃ α : ℝ≥0∞, α < subsetRadius A ∧
        Module.rank ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) =
          Module.rank ℝ (singularHomologyℝ A (n - 1)) +
            Module.rank ℝ (singularHomologyℝ (subsetCenter A) 0)

/-- Definitional unfolding of `SublevelBettiConjecture`. -/
theorem sublevelBettiConjecture_def :
    SublevelBettiConjecture =
      (∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
        A ≠ Set.univ → 0 < subsetRadius A →
          ∃ α : ℝ≥0∞, α < subsetRadius A ∧
            Module.rank ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) =
              Module.rank ℝ (singularHomologyℝ A (n - 1)) +
                Module.rank ℝ (singularHomologyℝ (subsetCenter A) 0)) := by rfl

/-- Equivalence characterization of `SublevelBettiConjecture`. -/
@[simp, grind =]
theorem sublevelBettiConjecture_iff :
    SublevelBettiConjecture ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (EuclideanSpace ℝ (Fin n))),
        A ≠ Set.univ → 0 < subsetRadius A →
          ∃ α : ℝ≥0∞, α < subsetRadius A ∧
            Module.rank ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) =
              Module.rank ℝ (singularHomologyℝ A (n - 1)) +
                Module.rank ℝ (singularHomologyℝ (subsetCenter A) 0) := by rfl

/-- Finite-dimensional specialization of `SublevelBettiConjecture` in terms of
`TauCeti.bettiNumber ℝ`: when `singularHomologyℝ A (n - 1)` and
`singularHomologyℝ (subsetCenter A) 0` are finite-dimensional over `ℝ`, the sublevel homology
`singularHomologyℝ (boundarySublevel A α) (n - 1)` is also finite-dimensional and its Betti
number equals the sum of the Betti numbers of `A` and `subsetCenter A`. -/
theorem SublevelBettiConjecture.bettiNumber_eq
    (hconj : SublevelBettiConjecture) {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hproper : A ≠ Set.univ)
    (hpos : 0 < subsetRadius A)
    [Module.Finite ℝ (singularHomologyℝ A (n - 1))]
    [Module.Finite ℝ (singularHomologyℝ (subsetCenter A) 0)] :
    ∃ α : ℝ≥0∞, α < subsetRadius A ∧
      Module.Finite ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) ∧
      TauCeti.bettiNumber ℝ (boundarySublevel A α) (n - 1) =
        TauCeti.bettiNumber ℝ A (n - 1) + TauCeti.bettiNumber ℝ (subsetCenter A) 0 := by
  obtain ⟨α, hα_lt, hrank⟩ := sublevelBettiConjecture_iff.mp hconj n hn A hproper hpos
  have hlt : Module.rank ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) <
      Cardinal.aleph0 := by
    rw [hrank]
    exact Cardinal.add_lt_aleph0
      (Module.rank_lt_aleph0 ℝ (singularHomologyℝ A (n - 1)))
      (Module.rank_lt_aleph0 ℝ (singularHomologyℝ (subsetCenter A) 0))
  have hfin : Module.Finite ℝ (singularHomologyℝ (boundarySublevel A α) (n - 1)) :=
    Module.rank_lt_aleph0_iff.mp hlt
  refine ⟨α, hα_lt, hfin, ?_⟩
  rw [← Nat.cast_inj (R := Cardinal), TauCeti.bettiNumber_eq_rank, Nat.cast_add,
    TauCeti.bettiNumber_eq_rank, TauCeti.bettiNumber_eq_rank, hrank]

end HomologicalConjecture

end Papers.arxiv_2406_15772
