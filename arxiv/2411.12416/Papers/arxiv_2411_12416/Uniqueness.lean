/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo M. Colombo, Luca Giuzzi, Francesca
   Marcellini, "Nash Equilibria in Traffic Networks with Multiple Populations and
   Origins-Destinations", arXiv:2411.12416, https://arxiv.org/abs/2411.12416, DOI:
   https://doi.org/10.1007/s10957-025-02706-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12416.Difference
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Block Semidefiniteness and Uniqueness of Two-Population Traffic Nash Equilibria

Formalizes Appendix A of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
Appendix A):

1. Necessary and sufficient road-by-road conditions for nonnegativity of the (generally
   non-symmetric) `2N × 2N` block-diagonal quadratic form
   `vᵀ [diag(q̂), diag(p̂); diag(p̌), diag(q̌)] v` (`posSemidef_fromBlocks_diagonal_iff`), paired
   with a counterexample to the printed bottom-right block `\widehat Q`
   (`exists_counterexample_lem_defPos_typo`).
2. Road-level non-degeneracy and degeneracy conditions `RoadH0`–`RoadH4`, Condition `ConditionH`,
   the general uniqueness theorem `TrafficNetwork.IsNashEquilibrium.eq_of_conditionH`, and a
   concrete coupled two-population network witnessing joint satisfiability of `(IR)`, `(C1)`,
   reachable-flow finiteness, and `(H)` with positive cross-population coupling and an exceptional
   road (`exists_nondegenerate_witness_thm_uniqueness`).

## Main declarations

- `Papers.arxiv_2411_12416.posSemidef_fromBlocks_diagonal_iff`,
  `Papers.arxiv_2411_12416.exists_counterexample_lem_defPos_typo`.
- `Papers.arxiv_2411_12416.TrafficNetwork.RoadH0`,
  `Papers.arxiv_2411_12416.TrafficNetwork.RoadH1`,
  `Papers.arxiv_2411_12416.TrafficNetwork.RoadH2`,
  `Papers.arxiv_2411_12416.TrafficNetwork.RoadH3`,
  `Papers.arxiv_2411_12416.TrafficNetwork.RoadH4`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionH`,
  `Papers.arxiv_2411_12416.TrafficNetwork.IsNashEquilibrium.eq_of_conditionH`,
  `Papers.arxiv_2411_12416.exists_nondegenerate_witness_thm_uniqueness`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\label{lem:defPos}` (`\eqref{eq:5}`, lines 2826–2914);
- `\label{thm:uniqueness}` (`\eqref{eq:38}`, `\ref{item:2}`, `\ref{item:11}`,
  `\ref{item:7}`–`\ref{item:10}`, lines 2916–3332).

## Formalization Notes

In Lemma `\ref{lem:defPos}` (lines 2837, 2888, and 2909 of `ColomboGiuzziMarcellini_revised.tex`,
`arXiv:2411.12416v1`), the bottom-right block of the `2N × 2N` block matrix is printed as
`\widehat Q` instead of `\widecheck Q`, whereas the quadratic-form expansion `\eqref{eq:5}` and the
four disjuncts on the right-hand side use `\widecheck Q`. With `\widehat Q` in the bottom-right
block, `(N = 1, \widehat Q = [1], \widecheck Q = [0], \widehat P = [1], \widecheck P = [1])` has
nonnegative quadratic form `(v_1 + v_2)^2 ≥ 0` while all four disjuncts fail
(`exists_counterexample_lem_defPos_typo`). Replacing the bottom-right block by `\widecheck Q` yields
the equivalence `posSemidef_fromBlocks_diagonal_iff`.
-/

public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### 1. Block-Diagonal Quadratic Form Characterization -/

section BlockDefPos

private lemma quad_fromBlocks_diagonal_eq {N : ℕ} (qHat pHat pCheck qCheck : Fin N → ℝ)
    (v : Fin N ⊕ Fin N → ℝ) :
    dotProduct v
        (Matrix.fromBlocks (Matrix.diagonal qHat) (Matrix.diagonal pHat)
          (Matrix.diagonal pCheck) (Matrix.diagonal qCheck) *ᵥ v) =
      ∑ h : Fin N,
        (qHat h * (v (Sum.inl h)) ^ 2 +
          (pHat h + pCheck h) * (v (Sum.inl h) * v (Sum.inr h)) +
          qCheck h * (v (Sum.inr h)) ^ 2) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.mulVec_diagonal, Function.comp_def, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

private lemma quad2_nonneg_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ x y : ℝ, 0 ≤ a * x ^ 2 + b * (x * y) + c * y ^ 2) ↔
      (a = 0 ∧ c = 0 ∧ b = 0) ∨
        (0 < a ∧ c = 0 ∧ b = 0) ∨
        (a = 0 ∧ 0 < c ∧ b = 0) ∨
        (0 < a ∧ 0 < c ∧ b ^ 2 ≤ 4 * a * c) := by
  constructor
  · intro h
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;> rcases eq_or_lt_of_le hc with rfl | hc_pos
    · exact Or.inl ⟨rfl, rfl, by linarith [h (-1) 1, h 1 1]⟩
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have hneg := h (-2 * c / b) 1
        have hsimp : 0 * (-2 * c / b) ^ 2 + b * (-2 * c / b * 1) + c * 1 ^ 2 = -c := by
          field_simp; ring
        linarith
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hc_pos, hb0⟩))
    · have hb0 : b = 0 := by
        by_contra hb_ne
        have hneg := h 1 (-2 * a / b)
        have hsimp : a * 1 ^ 2 + b * (1 * (-2 * a / b)) + 0 * (-2 * a / b) ^ 2 = -a := by
          field_simp; ring
        linarith
      exact Or.inr (Or.inl ⟨ha_pos, rfl, hb0⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨ha_pos, hc_pos, ?_⟩))
      have hdisc := h (-b) (2 * a)
      have hfac : a * (-b) ^ 2 + b * (-b * (2 * a)) + c * (2 * a) ^ 2 =
          a * (4 * a * c - b ^ 2) := by ring
      rw [hfac] at hdisc
      linarith [nonneg_of_mul_nonneg_right hdisc ha_pos]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨ha_pos, rfl, rfl⟩ | ⟨rfl, hc_pos, rfl⟩ | ⟨ha_pos, hc_pos, hdisc⟩) x y
    · simp
    · simpa using mul_nonneg ha_pos.le (sq_nonneg x)
    · simpa using mul_nonneg hc_pos.le (sq_nonneg y)
    · have hid : 4 * a * (a * x ^ 2 + b * (x * y) + c * y ^ 2) =
          (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
      have hrhs : 0 ≤ (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs (by positivity)

/-- Characterization of nonnegativity of the (not necessarily symmetric) `2N × 2N` block-diagonal
quadratic form `vᵀ [diag(qHat), diag(pHat); diag(pCheck), diag(qCheck)] v` with nonnegative
entries. -/
theorem posSemidef_fromBlocks_diagonal_iff {N : ℕ}
    (qHat pHat pCheck qCheck : Fin N → ℝ)
    (hnonneg : ∀ h : Fin N, 0 ≤ qHat h ∧ 0 ≤ pHat h ∧ 0 ≤ qCheck h ∧ 0 ≤ pCheck h) :
    (∀ v : Fin N ⊕ Fin N → ℝ,
        0 ≤ dotProduct v
          (Matrix.fromBlocks (Matrix.diagonal qHat) (Matrix.diagonal pHat)
            (Matrix.diagonal pCheck) (Matrix.diagonal qCheck) *ᵥ v)) ↔
      ∀ h : Fin N,
        (qHat h = 0 ∧ qCheck h = 0 ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (0 < qHat h ∧ qCheck h = 0 ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (qHat h = 0 ∧ 0 < qCheck h ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (0 < qHat h ∧ 0 < qCheck h ∧ (pHat h + pCheck h) ^ 2 ≤ 4 * qHat h * qCheck h) := by
  simp_rw [quad_fromBlocks_diagonal_eq]
  have hsum_equiv : ∀ (h : Fin N), (pHat h + pCheck h = 0 ↔ pHat h = 0 ∧ pCheck h = 0) :=
    fun h ↦ let ⟨_, hp1, _, hp2⟩ := hnonneg h
      ⟨fun hs ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  constructor
  · intro hv h
    have h2 : ∀ x y : ℝ, 0 ≤ qHat h * x ^ 2 + (pHat h + pCheck h) * (x * y) + qCheck h * y ^ 2 := by
      intro x y
      let v : Fin N ⊕ Fin N → ℝ := Sum.elim (Pi.single h x) (Pi.single h y)
      have hv0 := hv v
      have hsum_eq : ∑ k : Fin N,
          (qHat k * (v (Sum.inl k)) ^ 2 + (pHat k + pCheck k) * (v (Sum.inl k) * v (Sum.inr k)) +
            qCheck k * (v (Sum.inr k)) ^ 2) =
          qHat h * x ^ 2 + (pHat h + pCheck h) * (x * y) + qCheck h * y ^ 2 := by
        rw [Finset.sum_eq_single h (fun k _ hk ↦ by simp [v, hk]) (by simp)]
        simp [v]
      rwa [hsum_eq] at hv0
    have ⟨hq1, hp1, hq2, hp2⟩ := hnonneg h
    rcases (quad2_nonneg_iff hq1 (add_nonneg hp1 hp2) hq2).mp h2 with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | h1
    · exact Or.inl ⟨h1, h2', (hsum_equiv h).mp h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2', (hsum_equiv h).mp h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2', (hsum_equiv h).mp h3⟩))
    · exact Or.inr (Or.inr (Or.inr h1))
  · intro hcond v
    refine Finset.sum_nonneg fun h _ ↦ ?_
    have ⟨hq1, hp1, hq2, hp2⟩ := hnonneg h
    have h2 : (qHat h = 0 ∧ qCheck h = 0 ∧ pHat h + pCheck h = 0) ∨
        (0 < qHat h ∧ qCheck h = 0 ∧ pHat h + pCheck h = 0) ∨
        (qHat h = 0 ∧ 0 < qCheck h ∧ pHat h + pCheck h = 0) ∨
        (0 < qHat h ∧ 0 < qCheck h ∧ (pHat h + pCheck h) ^ 2 ≤ 4 * qHat h * qCheck h) := by
      rcases hcond h with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | h1
      · exact Or.inl ⟨h1, h2', (hsum_equiv h).mpr h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2', (hsum_equiv h).mpr h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2', (hsum_equiv h).mpr h3⟩))
      · exact Or.inr (Or.inr (Or.inr h1))
    exact (quad2_nonneg_iff hq1 (add_nonneg hp1 hp2) hq2).mpr h2 (v (Sum.inl h)) (v (Sum.inr h))

/-- Counterexample showing that replacing the bottom-right block `diag(qCheck)` by `diag(qHat)`
invalidates the equivalence in `posSemidef_fromBlocks_diagonal_iff`. -/
theorem exists_counterexample_lem_defPos_typo :
    ∃ (qHat pHat pCheck qCheck : Fin 1 → ℝ),
      (∀ h : Fin 1, 0 ≤ qHat h ∧ 0 ≤ pHat h ∧ 0 ≤ qCheck h ∧ 0 ≤ pCheck h) ∧
      (∀ v : Fin 1 ⊕ Fin 1 → ℝ,
        0 ≤ dotProduct v
          (Matrix.fromBlocks (Matrix.diagonal qHat) (Matrix.diagonal pHat)
            (Matrix.diagonal pCheck) (Matrix.diagonal qHat) *ᵥ v)) ∧
      ¬ (∀ h : Fin 1,
        (qHat h = 0 ∧ qCheck h = 0 ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (0 < qHat h ∧ qCheck h = 0 ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (qHat h = 0 ∧ 0 < qCheck h ∧ pHat h = 0 ∧ pCheck h = 0) ∨
        (0 < qHat h ∧ 0 < qCheck h ∧ (pHat h + pCheck h) ^ 2 ≤ 4 * qHat h * qCheck h)) := by
  refine ⟨![1], ![1], ![1], ![0], fun h ↦ by fin_cases h; norm_num, fun v ↦ ?_, fun h ↦ ?_⟩
  · rw [quad_fromBlocks_diagonal_eq]
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_one]
    have hs : (1 : ℝ) * (v (Sum.inl 0)) ^ 2 + (1 + 1) * (v (Sum.inl 0) * v (Sum.inr 0)) +
        1 * (v (Sum.inr 0)) ^ 2 = (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 := by ring
    change 0 ≤ (![1] : Fin 1 → ℝ) 0 * (v (Sum.inl 0)) ^ 2 +
      ((![1] : Fin 1 → ℝ) 0 + (![1] : Fin 1 → ℝ) 0) * (v (Sum.inl 0) * v (Sum.inr 0)) +
      (![1] : Fin 1 → ℝ) 0 * (v (Sum.inr 0)) ^ 2
    simp only [Matrix.cons_val_zero]
    rw [hs]
    exact sq_nonneg _
  · have h0 := h 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0

end BlockDefPos

/-! ### 2. Condition `(H)` and Uniqueness of Nash Equilibria -/

section TheoremUniqueness

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- Strict road-level positive-definiteness condition `(H0)` at road `h`. -/
def RoadH0 (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) : Prop :=
  0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
    0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
    (net.hatPEntry costs h θHat' θCheck' θCheck'' +
      net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 <
      4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
        net.checkQEntry costs h θHat' θCheck' θCheck''

/-- Definitional unfolding of `TrafficNetwork.RoadH0`. -/
theorem roadH0_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h =
      (0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        (net.hatPEntry costs h θHat' θCheck' θCheck'' +
          net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 <
          4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
            net.checkQEntry costs h θHat' θCheck' θCheck'') := by rfl

/-- Equivalence characterization of `TrafficNetwork.RoadH0`. -/
@[simp, grind =]
theorem roadH0_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h ↔
      0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        (net.hatPEntry costs h θHat' θCheck' θCheck'' +
          net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 <
          4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
            net.checkQEntry costs h θHat' θCheck' θCheck'' := by rfl

/-- Degeneracy case `(H1)` at an exceptional road `h`, where all four derivative integrals
vanish. -/
def RoadH1 (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) : Prop :=
  net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
    net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
    net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
    net.checkPEntry costs h θHat'' θHat' θCheck'' = 0

/-- Definitional unfolding of `TrafficNetwork.RoadH1`. -/
theorem roadH1_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' h =
      (net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
        net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0) := by rfl

/-- Equivalence characterization of `TrafficNetwork.RoadH1`. -/
@[simp, grind =]
theorem roadH1_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' h ↔
      net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
        net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0 := by rfl

/-- Degeneracy case `(H2)` at an exceptional road `h`, with positive hat self-derivative and
vanishing remaining entries. -/
def RoadH2 (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) : Prop :=
  0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
    net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
    net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
    net.checkPEntry costs h θHat'' θHat' θCheck'' = 0

/-- Definitional unfolding of `TrafficNetwork.RoadH2`. -/
theorem roadH2_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH2 costs θHat' θHat'' θCheck' θCheck'' h =
      (0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0) := by rfl

/-- Equivalence characterization of `TrafficNetwork.RoadH2`. -/
@[simp, grind =]
theorem roadH2_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH2 costs θHat' θHat'' θCheck' θCheck'' h ↔
      0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        net.checkQEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0 := by rfl

/-- Degeneracy case `(H3)` at an exceptional road `h`, with positive check self-derivative and
vanishing remaining entries. -/
def RoadH3 (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) : Prop :=
  net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
    0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
    net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
    net.checkPEntry costs h θHat'' θHat' θCheck'' = 0

/-- Definitional unfolding of `TrafficNetwork.RoadH3`. -/
theorem roadH3_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH3 costs θHat' θHat'' θCheck' θCheck'' h =
      (net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0) := by rfl

/-- Equivalence characterization of `TrafficNetwork.RoadH3`. -/
@[simp, grind =]
theorem roadH3_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH3 costs θHat' θHat'' θCheck' θCheck'' h ↔
      net.hatQEntry costs h θHat' θHat'' θCheck'' = 0 ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        net.hatPEntry costs h θHat' θCheck' θCheck'' = 0 ∧
        net.checkPEntry costs h θHat'' θHat' θCheck'' = 0 := by rfl

/-- Degeneracy case `(H4)` at an exceptional road `h`, with equality in the discriminant bound. -/
def RoadH4 (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) : Prop :=
  0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
    0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
    (net.hatPEntry costs h θHat' θCheck' θCheck'' +
      net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 =
      4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
        net.checkQEntry costs h θHat' θCheck' θCheck''

/-- Definitional unfolding of `TrafficNetwork.RoadH4`. -/
theorem roadH4_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH4 costs θHat' θHat'' θCheck' θCheck'' h =
      (0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        (net.hatPEntry costs h θHat' θCheck' θCheck'' +
          net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 =
          4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
            net.checkQEntry costs h θHat' θCheck' θCheck'') := by rfl

/-- Equivalence characterization of `TrafficNetwork.RoadH4`. -/
@[simp, grind =]
theorem roadH4_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h : Fin N) :
    net.RoadH4 costs θHat' θHat'' θCheck' θCheck'' h ↔
      0 < net.hatQEntry costs h θHat' θHat'' θCheck'' ∧
        0 < net.checkQEntry costs h θHat' θCheck' θCheck'' ∧
        (net.hatPEntry costs h θHat' θCheck' θCheck'' +
          net.checkPEntry costs h θHat'' θHat' θCheck'') ^ 2 =
          4 * net.hatQEntry costs h θHat' θHat'' θCheck'' *
            net.checkQEntry costs h θHat' θCheck' θCheck'' := by rfl

/-- Uniqueness hypothesis `(H)`: for every pair of hat strategies and pair of check strategies,
`RoadH0` holds on all roads except possibly at most one road `hBar` satisfying one of
`RoadH1`–`RoadH4`. -/
def ConditionH (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N) : Prop :=
  ∀ θHat' ∈ simplex nHat, ∀ θHat'' ∈ simplex nHat,
    ∀ θCheck' ∈ simplex nCheck, ∀ θCheck'' ∈ simplex nCheck,
      (∀ h : Fin N, net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∨
        ∃ hBar : Fin N,
          (∀ h : Fin N, h ≠ hBar → net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∧
          (net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
            net.RoadH2 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
            net.RoadH3 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
            net.RoadH4 costs θHat' θHat'' θCheck' θCheck'' hBar)

/-- Definitional unfolding of `TrafficNetwork.ConditionH`. -/
theorem conditionH_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N) :
    net.ConditionH costs =
      (∀ θHat' ∈ simplex nHat, ∀ θHat'' ∈ simplex nHat,
        ∀ θCheck' ∈ simplex nCheck, ∀ θCheck'' ∈ simplex nCheck,
          (∀ h : Fin N, net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∨
            ∃ hBar : Fin N,
              (∀ h : Fin N, h ≠ hBar → net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∧
              (net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH2 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH3 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH4 costs θHat' θHat'' θCheck' θCheck'' hBar)) := by rfl

/-- Equivalence characterization of `TrafficNetwork.ConditionH`. -/
@[simp, grind =]
theorem conditionH_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N) :
    net.ConditionH costs ↔
      ∀ θHat' ∈ simplex nHat, ∀ θHat'' ∈ simplex nHat,
        ∀ θCheck' ∈ simplex nCheck, ∀ θCheck'' ∈ simplex nCheck,
          (∀ h : Fin N, net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∨
            ∃ hBar : Fin N,
              (∀ h : Fin N, h ≠ hBar → net.RoadH0 costs θHat' θHat'' θCheck' θCheck'' h) ∧
              (net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH2 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH3 costs θHat' θHat'' θCheck' θCheck'' hBar ∨
                net.RoadH4 costs θHat' θHat'' θCheck' θCheck'' hBar) := by rfl

private lemma nonzero_two_of_sum_zero {m : ℕ} {w : Fin m → ℝ} (hne : w ≠ 0)
    (hsum : ∑ i : Fin m, w i = 0) : ∃ i j : Fin m, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
  have hex : ∃ i : Fin m, w i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hexj : ∃ j : Fin m, j ≠ i ∧ w j ≠ 0 := by
    by_contra h; push Not at h
    exact hi ((Finset.sum_eq_single i (fun k _ hki ↦ h k hki) (by simp)).symm.trans hsum)
  obtain ⟨j, hij, hj⟩ := hexj
  exact ⟨i, j, hij.symm, hi, hj⟩

private lemma roadH0_strict_pos_summand {a b c d x y : ℝ}
    (hH0 : 0 < a ∧ 0 < d ∧ (b + c) ^ 2 < 4 * a * d) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x ^ 2 + (b + c) * (x * y) + d * y ^ 2 := by
  have hid : 4 * a * (a * x ^ 2 + (b + c) * (x * y) + d * y ^ 2) =
      (2 * a * x + (b + c) * y) ^ 2 + (4 * a * d - (b + c) ^ 2) * y ^ 2 := by ring
  have hpos : 0 < (2 * a * x + (b + c) * y) ^ 2 + (4 * a * d - (b + c) ^ 2) * y ^ 2 := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · have h2 : 2 * a * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hH0.1.ne') hx
        simp [hy0, sq_pos_iff.mpr h2]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sub_pos.mpr hH0.2.2) (sq_pos_iff.mpr hy0))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hH0.2.2) (sq_pos_iff.mpr hy))
  rw [← hid] at hpos
  exact pos_of_mul_pos_right hpos (by linarith [hH0.1])

private lemma eq_of_conditionH_aux {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hIR : net.ConditionIR) (hC1 : IsC1RoadCostPair costs)
    (hfin : ∀ θ ∈ simplex nHat ×ˢ simplex nCheck, ∀ h : Fin N,
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤ ∧
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤)
    (hH : net.ConditionH costs)
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'') :
    θ' = θ'' := by
  by_contra hne
  have hθ'mem := h'.1.mem_prod
  have hθ''mem := h''.1.mem_prod
  have hmidmem : (θ'.1, θ''.2) ∈ simplex nHat ×ˢ simplex nCheck :=
    ⟨h'.1.hat_mem_simplex, h''.1.check_mem_simplex⟩
  have hfin_hat_route : ∀ θ ∈ simplex nHat ×ˢ simplex nCheck, ∀ i : Fin nHat,
      net.hatTravelTime costs θ i ≠ ⊤ := fun θ hθ i ↦
    (net.hatTravelTime_ne_top_iff costs θ i).mpr fun h _ ↦ (hfin θ hθ h).1
  have hfin_check_route : ∀ θ ∈ simplex nHat ×ˢ simplex nCheck, ∀ i : Fin nCheck,
      net.checkTravelTime costs θ i ≠ ⊤ := fun θ hθ i ↦
    (net.checkTravelTime_ne_top_iff costs θ i).mpr fun h _ ↦ (hfin θ hθ h).2
  have hnonpos_sum :
      dotProduct (θ''.1 - θ'.1)
        (fun i ↦ (net.hatTravelTime costs θ'' i).toReal - (net.hatTravelTime costs θ' i).toReal) +
      dotProduct (θ''.2 - θ'.2)
        (fun i ↦ (net.checkTravelTime costs θ'' i).toReal -
          (net.checkTravelTime costs θ' i).toReal) ≤ 0 :=
    add_nonpos
      (h'.dotProduct_hatTravelTime_sub_nonpos h''
        (fun i ↦ ⟨hfin_hat_route θ' hθ'mem i, hfin_hat_route θ'' hθ''mem i⟩))
      (h'.dotProduct_checkTravelTime_sub_nonpos h''
        (fun i ↦ ⟨hfin_check_route θ' hθ'mem i, hfin_check_route θ'' hθ''mem i⟩))
  have hdiff1 := net.hatTravelTime_sub_hat_eq hC1 h'.1.hat_mem_simplex h''.1.hat_mem_simplex
    h''.1.check_mem_simplex
    (fun i ↦ ⟨hfin_hat_route (θ''.1, θ''.2) hθ''mem i, hfin_hat_route (θ'.1, θ''.2) hmidmem i⟩)
  have hdiff2 := net.hatTravelTime_sub_check_eq hC1 h'.1.hat_mem_simplex h'.1.check_mem_simplex
    h''.1.check_mem_simplex
    (fun i ↦ ⟨hfin_hat_route (θ'.1, θ''.2) hmidmem i, hfin_hat_route (θ'.1, θ'.2) hθ'mem i⟩)
  have hdiff3 := net.checkTravelTime_sub_check_eq hC1 h'.1.hat_mem_simplex h'.1.check_mem_simplex
    h''.1.check_mem_simplex
    (fun i ↦ ⟨hfin_check_route (θ'.1, θ''.2) hmidmem i, hfin_check_route (θ'.1, θ'.2) hθ'mem i⟩)
  have hdiff4 := net.checkTravelTime_sub_hat_eq hC1 h'.1.hat_mem_simplex h''.1.hat_mem_simplex
    h''.1.check_mem_simplex
    (fun i ↦ ⟨hfin_check_route (θ''.1, θ''.2) hθ''mem i, hfin_check_route (θ'.1, θ''.2) hmidmem i⟩)
  let qHat : Fin N → ℝ := fun h ↦ net.hatQEntry costs h θ'.1 θ''.1 θ''.2
  let pHat : Fin N → ℝ := fun h ↦ net.hatPEntry costs h θ'.1 θ'.2 θ''.2
  let pCheck : Fin N → ℝ := fun h ↦ net.checkPEntry costs h θ''.1 θ'.1 θ''.2
  let qCheck : Fin N → ℝ := fun h ↦ net.checkQEntry costs h θ'.1 θ'.2 θ''.2
  let vHat : Fin N → ℝ := net.hatIncidence *ᵥ (θ''.1 - θ'.1)
  let vCheck : Fin N → ℝ := net.checkIncidence *ᵥ (θ''.2 - θ'.2)
  have hquad_eq :
      dotProduct (θ''.1 - θ'.1)
        (fun i ↦ (net.hatTravelTime costs θ'' i).toReal - (net.hatTravelTime costs θ' i).toReal) +
      dotProduct (θ''.2 - θ'.2)
        (fun i ↦ (net.checkTravelTime costs θ'' i).toReal -
          (net.checkTravelTime costs θ' i).toReal) =
      ∑ h : Fin N,
        (qHat h * (vHat h) ^ 2 + (pHat h + pCheck h) * (vHat h * vCheck h) +
          qCheck h * (vCheck h) ^ 2) := by
    have hhat_split : (fun i ↦ (net.hatTravelTime costs θ'' i).toReal -
        (net.hatTravelTime costs θ' i).toReal) =
        (net.hatIncidenceᵀ * net.hatQMatrix costs θ'.1 θ''.1 θ''.2 * net.hatIncidence) *ᵥ
          (θ''.1 - θ'.1) +
        (net.hatIncidenceᵀ * net.hatPMatrix costs θ'.1 θ'.2 θ''.2 * net.checkIncidence) *ᵥ
          (θ''.2 - θ'.2) := by
      rw [← hdiff1, ← hdiff2]; ext i; simp only [Pi.add_apply]; ring
    have hcheck_split : (fun i ↦ (net.checkTravelTime costs θ'' i).toReal -
        (net.checkTravelTime costs θ' i).toReal) =
        (net.checkIncidenceᵀ * net.checkPMatrix costs θ'.1 θ''.1 θ''.2 * net.hatIncidence) *ᵥ
          (θ''.1 - θ'.1) +
        (net.checkIncidenceᵀ * net.checkQMatrix costs θ'.1 θ'.2 θ''.2 * net.checkIncidence) *ᵥ
          (θ''.2 - θ'.2) := by
      rw [← hdiff4, ← hdiff3]; ext i; simp only [Pi.add_apply]; ring
    rw [hhat_split, hcheck_split]
    have hquad_term : ∀ {m₁ m₂ : ℕ} (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ)
        (Γ₁ : Matrix (Fin N) (Fin m₁) ℝ) (Γ₂ : Matrix (Fin N) (Fin m₂) ℝ) (d : Fin N → ℝ),
        dotProduct u ((Γ₁ᵀ * Matrix.diagonal d * Γ₂) *ᵥ v) =
          ∑ h : Fin N, d h * ((Γ₁ *ᵥ u) h * (Γ₂ *ᵥ v) h) := by
      intro m₁ m₂ u v Γ₁ Γ₂ d
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.vecMul_diagonal]; ring
    have hdot_hat : dotProduct (θ''.1 - θ'.1)
        ((net.hatIncidenceᵀ * net.hatQMatrix costs θ'.1 θ''.1 θ''.2 * net.hatIncidence) *ᵥ
          (θ''.1 - θ'.1) +
         (net.hatIncidenceᵀ * net.hatPMatrix costs θ'.1 θ'.2 θ''.2 * net.checkIncidence) *ᵥ
          (θ''.2 - θ'.2)) =
        ∑ h : Fin N, (qHat h * (vHat h) ^ 2 + pHat h * (vHat h * vCheck h)) := by
      rw [dotProduct_add, hatQMatrix_def, hatPMatrix_def, hquad_term, hquad_term,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [qHat, pHat, vHat, vCheck]; ring
    have hdot_check : dotProduct (θ''.2 - θ'.2)
        ((net.checkIncidenceᵀ * net.checkPMatrix costs θ'.1 θ''.1 θ''.2 * net.hatIncidence) *ᵥ
          (θ''.1 - θ'.1) +
         (net.checkIncidenceᵀ * net.checkQMatrix costs θ'.1 θ'.2 θ''.2 * net.checkIncidence) *ᵥ
          (θ''.2 - θ'.2)) =
        ∑ h : Fin N, (pCheck h * (vHat h * vCheck h) + qCheck h * (vCheck h) ^ 2) := by
      rw [dotProduct_add, checkPMatrix_def, checkQMatrix_def, hquad_term, hquad_term,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [pCheck, qCheck, vHat, vCheck]
      rw [net.checkPEntry_comm costs h θ''.1 θ'.1 θ''.2]; ring
    rw [hdot_hat, hdot_check, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hnonneg : ∀ h : Fin N, 0 ≤ qHat h ∧ 0 ≤ pHat h ∧ 0 ≤ qCheck h ∧ 0 ≤ pCheck h := fun h ↦
    ⟨net.hatQEntry_nonneg hC1 h h'.1.hat_mem_simplex h''.1.hat_mem_simplex h''.1.check_mem_simplex
        (hfin _ hmidmem h).1 (hfin _ hθ''mem h).1,
      net.hatPEntry_nonneg hC1 h h'.1.hat_mem_simplex h'.1.check_mem_simplex h''.1.check_mem_simplex
        (hfin _ hθ'mem h).1 (hfin _ hmidmem h).1,
      net.checkQEntry_nonneg hC1 h h'.1.hat_mem_simplex h'.1.check_mem_simplex
        h''.1.check_mem_simplex (hfin _ hθ'mem h).2 (hfin _ hmidmem h).2,
      net.checkPEntry_nonneg hC1 h h''.1.hat_mem_simplex h'.1.hat_mem_simplex
        h''.1.check_mem_simplex (hfin _ hθ''mem h).2 (hfin _ hmidmem h).2⟩
  have hH_inst := hH θ'.1 h'.1.hat_mem_simplex θ''.1 h''.1.hat_mem_simplex
    θ'.2 h'.1.check_mem_simplex θ''.2 h''.1.check_mem_simplex
  have hterm_nonneg : ∀ h : Fin N,
      0 ≤ qHat h * (vHat h) ^ 2 + (pHat h + pCheck h) * (vHat h * vCheck h) +
        qCheck h * (vCheck h) ^ 2 := fun h ↦ by
    have hk := (posSemidef_fromBlocks_diagonal_iff qHat pHat pCheck qCheck hnonneg).mpr (fun m ↦ by
      rcases hH_inst with hAll | ⟨hBar, hRest, hBarC⟩
      · have hm := hAll m; exact Or.inr (Or.inr (Or.inr ⟨hm.1, hm.2.1, hm.2.2.le⟩))
      · by_cases hmb : m = hBar
        · subst hmb
          rcases hBarC with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.le⟩))
        · have hm := hRest m hmb; exact Or.inr (Or.inr (Or.inr ⟨hm.1, hm.2.1, hm.2.2.le⟩)))
      (Sum.elim (Pi.single h (vHat h)) (Pi.single h (vCheck h)))
    rw [quad_fromBlocks_diagonal_eq] at hk
    rw [Finset.sum_eq_single h (fun m _ hmk ↦ by simp [hmk]) (by simp)] at hk
    simpa using hk
  have htwo_nz : (∃ h₁ h₂ : Fin N, h₁ ≠ h₂ ∧ vHat h₁ ≠ 0 ∧ vHat h₂ ≠ 0) ∨
      (∃ h₁ h₂ : Fin N, h₁ ≠ h₂ ∧ vCheck h₁ ≠ 0 ∧ vCheck h₂ ≠ 0) := by
    have hne_comp : θ''.1 - θ'.1 ≠ 0 ∨ θ''.2 - θ'.2 ≠ 0 := by
      by_contra h; push Not at h
      exact hne (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
    rcases hne_comp with hhat_ne | hcheck_ne
    · left
      have hsum0 : ∑ i : Fin nHat, (θ''.1 - θ'.1) i = 0 := by
        simp [sum_eq_one_of_mem_simplex h''.1.hat_mem_simplex,
          sum_eq_one_of_mem_simplex h'.1.hat_mem_simplex]
      obtain ⟨i, j, hij, hi, hj⟩ := nonzero_two_of_sum_zero hhat_ne hsum0
      obtain ⟨r, hr_inj, _, _, _, hr_rec⟩ := hIR.exists_hatPrivateRoad
      exact ⟨r i, r j, hr_inj.ne hij,
        by simpa [vHat, hr_rec (θ''.1 - θ'.1) i] using hi,
        by simpa [vHat, hr_rec (θ''.1 - θ'.1) j] using hj⟩
    · right
      have hsum0 : ∑ i : Fin nCheck, (θ''.2 - θ'.2) i = 0 := by
        simp [sum_eq_one_of_mem_simplex h''.1.check_mem_simplex,
          sum_eq_one_of_mem_simplex h'.1.check_mem_simplex]
      obtain ⟨i, j, hij, hi, hj⟩ := nonzero_two_of_sum_zero hcheck_ne hsum0
      obtain ⟨r, hr_inj, _, _, _, hr_rec⟩ := hIR.exists_checkPrivateRoad
      exact ⟨r i, r j, hr_inj.ne hij,
        by simpa [vCheck, hr_rec (θ''.2 - θ'.2) i] using hi,
        by simpa [vCheck, hr_rec (θ''.2 - θ'.2) j] using hj⟩
  have hstrict_road : ∃ h₀ : Fin N,
      0 < qHat h₀ * (vHat h₀) ^ 2 + (pHat h₀ + pCheck h₀) * (vHat h₀ * vCheck h₀) +
        qCheck h₀ * (vCheck h₀) ^ 2 := by
    have hpick : ∀ h₁ h₂ : Fin N, h₁ ≠ h₂ →
        (vHat h₁ ≠ 0 ∨ vCheck h₁ ≠ 0) → (vHat h₂ ≠ 0 ∨ vCheck h₂ ≠ 0) →
        ∃ h₀ : Fin N, net.RoadH0 costs θ'.1 θ''.1 θ'.2 θ''.2 h₀ ∧
          (vHat h₀ ≠ 0 ∨ vCheck h₀ ≠ 0) := fun h₁ h₂ h12 hv1 hv2 ↦ by
      rcases hH_inst with hAll | ⟨hBar, hRest, _⟩
      · exact ⟨h₁, hAll h₁, hv1⟩
      · by_cases h1b : h₁ = hBar
        · exact ⟨h₂, hRest h₂ (fun heq ↦ h12 (h1b.trans heq.symm)), hv2⟩
        · exact ⟨h₁, hRest h₁ h1b, hv1⟩
    rcases htwo_nz with ⟨h₁, h₂, h12, hv1, hv2⟩ | ⟨h₁, h₂, h12, hv1, hv2⟩
    · obtain ⟨h₀, hH0, hnz⟩ := hpick h₁ h₂ h12 (Or.inl hv1) (Or.inl hv2)
      exact ⟨h₀, roadH0_strict_pos_summand hH0 hnz⟩
    · obtain ⟨h₀, hH0, hnz⟩ := hpick h₁ h₂ h12 (Or.inr hv1) (Or.inr hv2)
      exact ⟨h₀, roadH0_strict_pos_summand hH0 hnz⟩
  obtain ⟨h₀, hpos⟩ := hstrict_road
  have hsum_pos : 0 < ∑ h : Fin N,
      (qHat h * (vHat h) ^ 2 + (pHat h + pCheck h) * (vHat h * vCheck h) +
        qCheck h * (vCheck h) ^ 2) :=
    Finset.sum_pos' (fun h _ ↦ hterm_nonneg h) ⟨h₀, Finset.mem_univ h₀, hpos⟩
  linarith [hquad_eq, hnonpos_sum]

/-- Under Condition `(IR)`, Condition `(C1)`, finite road travel times on
`simplex nHat ×ˢ simplex nCheck`, and Condition `(H)`, any two Nash equilibria coincide. -/
theorem IsNashEquilibrium.eq_of_conditionH {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} (hIR : net.ConditionIR) (hC1 : IsC1RoadCostPair costs)
    (hfin : ∀ θ ∈ simplex nHat ×ˢ simplex nCheck, ∀ h : Fin N,
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤ ∧
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤)
    (hH : net.ConditionH costs)
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'') :
    θ' = θ'' :=
  eq_of_conditionH_aux net costs hIR hC1 hfin hH h' h''

end TrafficNetwork

private lemma isC1_linear_roadCost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsC1RoadCost (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 + a * p.1 + b * p.2)) := by
  let L : (ℝ × ℝ) → ℝ := fun p ↦ 1 + a * p.1 + b * p.2
  have hLpos : ∀ p ∈ unitSquare, 0 ≤ L p := fun p hp ↦ by
    dsimp only [L]; nlinarith [hp.1.1, hp.2.1, ha, hb]
  have hC : IsRoadCost (fun p ↦ ENNReal.ofReal (L p)) :=
    ⟨(ENNReal.continuous_ofReal.comp (by fun_prop : Continuous L)).continuousOn,
      ⟨fun x _ y₁ _ y₂ _ hle ↦ ENNReal.ofReal_le_ofReal (by dsimp only [L]; nlinarith),
       fun x₁ _ x₂ _ y _ hle ↦ ENNReal.ofReal_le_ofReal (by dsimp only [L]; nlinarith)⟩⟩
  refine ⟨hC, fun p hp _ ↦ ?_⟩
  have hcd : ContDiffAt ℝ 1 L p :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).add
      (contDiffAt_const.mul contDiffAt_snd)
  exact hcd.contDiffWithinAt.congr (fun q hq ↦ ENNReal.toReal_ofReal (hLpos q hq))
    (ENNReal.toReal_ofReal (hLpos p hp))

private noncomputable def seriesParallelNet : TrafficNetwork 3 3 2 2 :=
  let src : Fin 3 → Fin 3 := ![0, 1, 1]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  let r₀ : RoadRoute src dst :=
    ⟨[0, 1], by simp, by simp [List.isChain_cons_cons, src, dst], by decide⟩
  let r₁ : RoadRoute src dst :=
    ⟨[0, 2], by simp, by simp [List.isChain_cons_cons, src, dst], by decide⟩
  let routes : Fin 2 → RoadRoute src dst := ![r₀, r₁]
  { src := src
    dst := dst
    hatOrigin := 0
    hatDest := 2
    checkOrigin := 0
    checkDest := 2
    nHat_pos := by decide
    nCheck_pos := by decide
    hatRoutes := routes
    checkRoutes := routes
    hatRoutes_origin := fun i ↦ by fin_cases i <;> rfl
    hatRoutes_dest := fun i ↦ by fin_cases i <;> rfl
    checkRoutes_origin := fun i ↦ by fin_cases i <;> rfl
    checkRoutes_dest := fun i ↦ by fin_cases i <;> rfl }

private lemma seriesParallelNet_conditionIR : seriesParallelNet.ConditionIR := by
  have hside : ∀ i : Fin 2, ∃ h : Fin 3,
      h ∈ (seriesParallelNet.hatRoutes i).roads ∧
        ∀ j : Fin 2, h ∈ (seriesParallelNet.hatRoutes j).roads → j = i := fun i ↦ by
    fin_cases i
    · refine ⟨1, by simp [seriesParallelNet], fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exfalso; revert hj; decide
    · refine ⟨2, by simp [seriesParallelNet], fun j hj ↦ ?_⟩
      fin_cases j
      · exfalso; revert hj; decide
      · rfl
  exact ⟨hside, hside⟩

private lemma fderivWithin_linear_toReal_hat {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fderivWithin ℝ (fun q ↦ (ENNReal.ofReal (1 + q.1 + 1 / 2 * q.2)).toReal) unitSquare p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + q.1 + 1 / 2 * q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add 1
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2)
        ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul (1 / 2 : ℝ)
    exact HasFDerivAt.add h1 hsnd
  have hcon : fderivWithin ℝ (fun q ↦ (ENNReal.ofReal (1 + q.1 + 1 / 2 * q.2)).toReal)
      unitSquare p = fderivWithin ℝ (fun q : ℝ × ℝ ↦ 1 + q.1 + 1 / 2 * q.2) unitSquare p :=
    fderivWithin_congr (fun q hq ↦ ENNReal.toReal_ofReal (by nlinarith [hq.1.1, hq.2.1]))
      (ENNReal.toReal_ofReal (by nlinarith [hp.1.1, hp.2.1]))
  rw [hcon]
  exact hL.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_unitSquare _ hp)

private lemma fderivWithin_linear_toReal_check {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fderivWithin ℝ (fun q ↦ (ENNReal.ofReal (1 + 1 / 2 * q.1 + q.2)).toReal) unitSquare p =
      (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + 1 / 2 * q.1 + q.2)
      ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + (1 / 2 : ℝ) * q.1)
        ((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul (1 / 2 : ℝ)).const_add 1
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact HasFDerivAt.add h1 hsnd
  have hcon : fderivWithin ℝ (fun q ↦ (ENNReal.ofReal (1 + 1 / 2 * q.1 + q.2)).toReal)
      unitSquare p = fderivWithin ℝ (fun q : ℝ × ℝ ↦ 1 + 1 / 2 * q.1 + q.2) unitSquare p :=
    fderivWithin_congr (fun q hq ↦ ENNReal.toReal_ofReal (by nlinarith [hq.1.1, hq.2.1]))
      (ENNReal.toReal_ofReal (by nlinarith [hp.1.1, hp.2.1]))
  rw [hcon]
  exact hL.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_unitSquare _ hp)

private lemma seriesParallel_road12_entries (hat0 check0 : ℝ × ℝ → ℝ≥0∞)
    (θHat' θHat'' θCheck' θCheck'' : Fin 2 → ℝ)
    (hθHat' : θHat' ∈ simplex 2) (hθHat'' : θHat'' ∈ simplex 2)
    (hθCheck' : θCheck' ∈ simplex 2) (hθCheck'' : θCheck'' ∈ simplex 2)
    {h : Fin 3} (hh0 : h ≠ 0) :
    let costs : RoadCostPair 3 :=
      { hat := fun k ↦ if k = 0 then hat0 else fun p ↦ ENNReal.ofReal (1 + p.1 + 1 / 2 * p.2)
        check := fun k ↦ if k = 0 then check0 else fun p ↦ ENNReal.ofReal (1 + 1 / 2 * p.1 + p.2) }
    seriesParallelNet.hatQEntry costs h θHat' θHat'' θCheck'' = 1 ∧
      seriesParallelNet.checkQEntry costs h θHat' θCheck' θCheck'' = 1 ∧
      seriesParallelNet.hatPEntry costs h θHat' θCheck' θCheck'' = 1 / 2 ∧
      seriesParallelNet.checkPEntry costs h θHat'' θHat' θCheck'' = 1 / 2 := by
  intro costs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TrafficNetwork.hatQEntry_def]
    have hcon : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
          ((seriesParallelNet.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
            (seriesParallelNet.checkIncidence *ᵥ θCheck'') h) (1, 0) = 1 := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hseg : s • θHat'' + (1 - s) • θHat' ∈ simplex 2 :=
        convex_simplex 2 hθHat'' hθHat' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
      have hmem := seriesParallelNet.roadLoad_mem_unitSquare
        (θ := (s • θHat'' + (1 - s) • θHat', θCheck'')) ⟨hseg, hθCheck''⟩ h
      simp only [costs, hh0, ↓reduceIte]
      erw [fderivWithin_linear_toReal_hat hmem]; simp
    rw [intervalIntegral.integral_congr hcon]; simp
  · rw [TrafficNetwork.checkQEntry_def]
    have hcon : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
          ((seriesParallelNet.hatIncidence *ᵥ θHat') h,
            (seriesParallelNet.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) =
          1 := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hseg : s • θCheck'' + (1 - s) • θCheck' ∈ simplex 2 :=
        convex_simplex 2 hθCheck'' hθCheck' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
      have hmem := seriesParallelNet.roadLoad_mem_unitSquare
        (θ := (θHat', s • θCheck'' + (1 - s) • θCheck')) ⟨hθHat', hseg⟩ h
      simp only [costs, hh0, ↓reduceIte]
      erw [fderivWithin_linear_toReal_check hmem]; simp
    rw [intervalIntegral.integral_congr hcon]; simp
  · rw [TrafficNetwork.hatPEntry_def]
    have hcon : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
          ((seriesParallelNet.hatIncidence *ᵥ θHat') h,
            (seriesParallelNet.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) =
          1 / 2 := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hseg : s • θCheck'' + (1 - s) • θCheck' ∈ simplex 2 :=
        convex_simplex 2 hθCheck'' hθCheck' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
      have hmem := seriesParallelNet.roadLoad_mem_unitSquare
        (θ := (θHat', s • θCheck'' + (1 - s) • θCheck')) ⟨hθHat', hseg⟩ h
      simp only [costs, hh0, ↓reduceIte]
      erw [fderivWithin_linear_toReal_hat hmem]; simp
    rw [intervalIntegral.integral_congr hcon]; simp
  · rw [TrafficNetwork.checkPEntry_def]
    have hcon : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
          ((seriesParallelNet.hatIncidence *ᵥ (s • θHat' + (1 - s) • θHat'')) h,
            (seriesParallelNet.checkIncidence *ᵥ θCheck'') h) (1, 0) = 1 / 2 := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hseg : s • θHat' + (1 - s) • θHat'' ∈ simplex 2 :=
        convex_simplex 2 hθHat' hθHat'' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
      have hmem := seriesParallelNet.roadLoad_mem_unitSquare
        (θ := (s • θHat' + (1 - s) • θHat'', θCheck'')) ⟨hseg, hθCheck''⟩ h
      simp only [costs, hh0, ↓reduceIte]
      erw [fderivWithin_linear_toReal_check hmem]; simp
    rw [intervalIntegral.integral_congr hcon]; simp

/-- Joint non-vacuity witness for `TrafficNetwork.IsNashEquilibrium.eq_of_conditionH`: a coupled
two-population (`nHat = 2, nCheck = 2`) series-parallel network with positive cross-population
coupling `P̂_h > 0, P̌_h > 0` and an exceptional road `hBar = 0` (`RoadH1`) satisfying `(IR)`,
`(C1)`, reachable-flow finiteness, and `(H)` simultaneously. -/
theorem exists_nondegenerate_witness_thm_uniqueness :
    ∃ (net : TrafficNetwork 3 3 2 2) (costs : RoadCostPair 3),
      net.ConditionIR ∧ IsC1RoadCostPair costs ∧
        (∀ θ ∈ simplex 2 ×ˢ simplex 2, ∀ h : Fin 3,
          costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤ ∧
          costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤) ∧
        net.ConditionH costs ∧
        (∀ θHat' ∈ simplex 2, ∀ θHat'' ∈ simplex 2,
          ∀ θCheck' ∈ simplex 2, ∀ θCheck'' ∈ simplex 2,
            0 < net.hatPEntry costs 1 θHat' θCheck' θCheck'' ∧
            0 < net.checkPEntry costs 1 θHat'' θHat' θCheck'' ∧
            net.RoadH1 costs θHat' θHat'' θCheck' θCheck'' 0) := by
  let costs : RoadCostPair 3 :=
    { hat := fun h ↦ if h = 0 then fun _ ↦ ENNReal.ofReal 1
        else fun p ↦ ENNReal.ofReal (1 + p.1 + 1 / 2 * p.2)
      check := fun h ↦ if h = 0 then fun _ ↦ ENNReal.ofReal 1
        else fun p ↦ ENNReal.ofReal (1 + 1 / 2 * p.1 + p.2) }
  have h0 := isC1_linear_roadCost (a := 0) (b := 0) le_rfl le_rfl
  have h1 := isC1_linear_roadCost (a := 1) (b := 1 / 2) (by norm_num) (by norm_num)
  have h2 := isC1_linear_roadCost (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hC1 : IsC1RoadCostPair costs := fun h ↦ by
    fin_cases h
    · exact ⟨by simpa [costs] using h0, by simpa [costs] using h0⟩
    · exact ⟨by simpa [costs] using h1, by simpa [costs] using h2⟩
    · exact ⟨by simpa [costs] using h1, by simpa [costs] using h2⟩
  have hfin : ∀ θ ∈ simplex 2 ×ˢ simplex 2, ∀ h : Fin 3,
      costs.hat h ((seriesParallelNet.hatIncidence *ᵥ θ.1) h,
        (seriesParallelNet.checkIncidence *ᵥ θ.2) h) ≠ ⊤ ∧
      costs.check h ((seriesParallelNet.hatIncidence *ᵥ θ.1) h,
        (seriesParallelNet.checkIncidence *ᵥ θ.2) h) ≠ ⊤ := fun _ _ h ↦ by
    fin_cases h <;> simp [costs]
  have hH1_0 : ∀ θHat' ∈ simplex 2, ∀ θHat'' ∈ simplex 2,
      ∀ θCheck' ∈ simplex 2, ∀ θCheck'' ∈ simplex 2,
        seriesParallelNet.RoadH1 costs θHat' θHat'' θCheck' θCheck'' 0 := fun _ _ _ _ _ _ _ _ ↦ by
    rw [TrafficNetwork.roadH1_iff]
    exact ⟨by simp [TrafficNetwork.hatQEntry_def, costs],
      by simp [TrafficNetwork.checkQEntry_def, costs],
      by simp [TrafficNetwork.hatPEntry_def, costs],
      by simp [TrafficNetwork.checkPEntry_def, costs]⟩
  refine ⟨seriesParallelNet, costs, seriesParallelNet_conditionIR, hC1, hfin, ?_, ?_⟩
  · intro θHat' hθHat' θHat'' hθHat'' θCheck' hθCheck' θCheck'' hθCheck''
    right
    refine ⟨0, fun h hh0 ↦ ?_,
      Or.inl (hH1_0 θHat' hθHat' θHat'' hθHat'' θCheck' hθCheck' θCheck'' hθCheck'')⟩
    have hd := seriesParallel_road12_entries (fun _ ↦ ENNReal.ofReal 1) (fun _ ↦ ENNReal.ofReal 1)
      θHat' θHat'' θCheck' θCheck'' hθHat' hθHat'' hθCheck' hθCheck'' hh0
    rw [TrafficNetwork.roadH0_iff, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num
  · intro θHat' hθHat' θHat'' hθHat'' θCheck' hθCheck' θCheck'' hθCheck''
    have hd := seriesParallel_road12_entries (fun _ ↦ ENNReal.ofReal 1) (fun _ ↦ ENNReal.ofReal 1)
      θHat' θHat'' θCheck' θCheck'' hθHat' hθHat'' hθCheck' hθCheck'' (by decide : (1 : Fin 3) ≠ 0)
    exact ⟨by linarith [hd.2.2.1], by linarith [hd.2.2.2],
      hH1_0 θHat' hθHat' θHat'' hθHat'' θCheck' hθCheck' θCheck'' hθCheck''⟩

end TheoremUniqueness

end Papers.arxiv_2411_12416
