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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Traffic Networks, Routes, Incidence Matrices, Cost Classes, and Equilibria

Foundations for the two-population multi-OD traffic equilibrium model of Colombo, Giuzzi, and
Marcellini (`ColomboGiuzziMarcellini_revised.tex`,
`arXiv:2411.12416v1`, Sections 2 & 4):
1. Standard simplex `S^n` (`simplex`, `mem_extremePoints_simplex_iff`).
2. Directed routes (`RoadRoute`), two-population networks (`TrafficNetwork`), `0/1` incidence
   matrices (`hatIncidence`, `checkIncidence`), and Condition `(Γ)` (`ConditionIR`).
3. Unit square (`unitSquare`) and road cost classes `\mathcal{C}`, `(C1)`, `(C2)` (`IsRoadCost`,
   `IsC1RoadCost`, `IsC2RoadCost`).
4. Cost pairs (`RoadCostPair`) and travel times (`hatTravelTime`, `checkTravelTime`,
   `hatMeanTravelTime`, `checkMeanTravelTime`).
5. Equilibrium concepts (`IsEquilibriumState`, `IsNashEquilibrium`, `IsEpsNashEquilibrium`).

## Main declarations

- `Papers.arxiv_2411_12416.simplex`, `Papers.arxiv_2411_12416.mem_simplex_iff`,
  `Papers.arxiv_2411_12416.exists_pos_of_mem_simplex`,
  `Papers.arxiv_2411_12416.mem_extremePoints_simplex_iff`.
- `Papers.arxiv_2411_12416.RoadRoute`, `Papers.arxiv_2411_12416.TrafficNetwork`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatSimplex_nonempty`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkSimplex_nonempty`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatIncidence`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkIncidence`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionIR`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionIR.hat_le_roads`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionIR.check_le_roads`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionIR.rank_hatIncidence`,
  `Papers.arxiv_2411_12416.TrafficNetwork.ConditionIR.rank_checkIncidence`.
- `Papers.arxiv_2411_12416.unitSquare`, `Papers.arxiv_2411_12416.IsWeaklyIncreasingBoth`,
  `Papers.arxiv_2411_12416.IsRoadCost`, `Papers.arxiv_2411_12416.IsC1RoadCost`,
  `Papers.arxiv_2411_12416.IsC1RoadCost.fderivWithin_fst_nonneg`,
  `Papers.arxiv_2411_12416.IsC1RoadCost.fderivWithin_snd_nonneg`,
  `Papers.arxiv_2411_12416.IsC2RoadCost`,
  `Papers.arxiv_2411_12416.isC2RoadCost_iff_convexOn_toReal`.
- `Papers.arxiv_2411_12416.RoadCostPair`, `Papers.arxiv_2411_12416.IsContinuousRoadCostPair`,
  `Papers.arxiv_2411_12416.IsRoadCostPair`, `Papers.arxiv_2411_12416.IsC1RoadCostPair`,
  `Papers.arxiv_2411_12416.IsC2RoadCostPair`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatTravelTime`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkTravelTime`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatMeanTravelTime`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkMeanTravelTime`.
- `Papers.arxiv_2411_12416.TrafficNetwork.IsEquilibriumState`,
  `Papers.arxiv_2411_12416.TrafficNetwork.IsNashEquilibrium`,
  `Papers.arxiv_2411_12416.TrafficNetwork.isNashEquilibrium_iff_forall_le`,
  `Papers.arxiv_2411_12416.TrafficNetwork.IsEpsNashEquilibrium`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`): `\S 2`
(`\label{sec:OK}`,
`\eqref{eq:10}`–`\eqref{eq:11}`, `\eqref{eq:6}`, `\ref{def:Eq}`–`\ref{def:Nash}`, lines 210–650)
and `\S 4` (lines 1771–1774).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### 1. Standard Probability Simplex -/

section Simplex

/-- The standard probability simplex `S^n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)

/-- Definitional unfolding of `simplex`. -/
theorem simplex_def (n : ℕ) :
    simplex n = Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) := rfl

/-- Membership in `simplex n` is equivalent to nonnegativity and unit sum. -/
@[simp, grind =]
theorem mem_simplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ simplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a point in `simplex n` is nonnegative. -/
theorem nonneg_of_mem_simplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) (i : Fin n) : 0 ≤ x i :=
  (mem_simplex_iff.mp hx).1 i

/-- The coordinates of any point in `simplex n` sum to `1`. -/
theorem sum_eq_one_of_mem_simplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) : ∑ i, x i = 1 :=
  (mem_simplex_iff.mp hx).2

/-- Every point in `simplex n` has at least one strictly positive coordinate. -/
theorem exists_pos_of_mem_simplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) :
    ∃ i : Fin n, 0 < x i := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [sum_eq_one_of_mem_simplex hx]; exact one_ne_zero)
  exact ⟨i, lt_of_le_of_ne (nonneg_of_mem_simplex hx i) (Ne.symm hi)⟩

/-- Every coordinate of a point in `simplex n` is at most `1`. -/
theorem le_one_of_mem_simplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) (i : Fin n) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ nonneg_of_mem_simplex hx j) (mem_univ i)).trans_eq
    (sum_eq_one_of_mem_simplex hx)

/-- Every coordinate of a point in `simplex n` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_simplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ simplex n) (i : Fin n) :
    x i ∈ Set.Icc (0 : ℝ) 1 := ⟨nonneg_of_mem_simplex hx i, le_one_of_mem_simplex hx i⟩

/-- The standard simplex `simplex n` is convex over `ℝ`. -/
theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n)

/-- The standard simplex `simplex n` is compact. -/
theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous

/-- The standard simplex `simplex n` is closed. -/
theorem isClosed_simplex (n : ℕ) : IsClosed (simplex n) := (isCompact_simplex n).isClosed

/-- Every standard basis vector `Pi.single i 1` belongs to `simplex n`. -/
theorem single_mem_simplex {n : ℕ} (i : Fin n) : Pi.single i (1 : ℝ) ∈ simplex n :=
  mem_simplex_iff.mpr ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp⟩

/-- The extreme points of `simplex n` are precisely the standard basis vectors `Pi.single i 1`. -/
@[simp]
theorem mem_extremePoints_simplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (simplex n).extremePoints ℝ ↔ ∃ i : Fin n, x = Pi.single i 1 := by
  constructor
  · intro hx
    obtain ⟨i, hi_pos⟩ := exists_pos_of_mem_simplex hx.1
    rcases eq_or_lt_of_le (le_one_of_mem_simplex hx.1 i) with hi_one | hi_lt
    · refine ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hi_one
      · have herase : ∑ k ∈ Finset.univ.erase i, x k = 0 := by
          linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
            sum_eq_one_of_mem_simplex hx.1]
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          nonneg_of_mem_simplex hx.1 k).mp herase
        simp [hji, hzero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    · have hb_pos : 0 < 1 - x i := sub_pos.mpr hi_lt
      let x₂ : Fin n → ℝ := fun j ↦ if j = i then 0 else x j / (1 - x i)
      have hx₂ : x₂ ∈ simplex n := by
        refine mem_simplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i
          · simp [x₂, hji]
          · simp only [x₂, hji, ↓reduceIte]
            exact div_nonneg (nonneg_of_mem_simplex hx.1 j) hb_pos.le
        · have hsum_erase : ∑ k ∈ Finset.univ.erase i, x₂ k =
              (∑ k ∈ Finset.univ.erase i, x k) * (1 - x i)⁻¹ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k hk ↦ by
              simp [x₂, (Finset.mem_erase.mp hk).1, div_eq_mul_inv]
          have hx_erase : ∑ k ∈ Finset.univ.erase i, x k = 1 - x i := by
            linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
              sum_eq_one_of_mem_simplex hx.1]
          rw [← Finset.add_sum_erase Finset.univ x₂ (Finset.mem_univ i),
            show x₂ i = 0 from by simp [x₂], zero_add, hsum_erase, hx_erase,
            mul_inv_cancel₀ hb_pos.ne']
      have hseg : x ∈ openSegment ℝ (Pi.single i 1) x₂ := by
        refine ⟨x i, 1 - x i, hi_pos, hb_pos, add_sub_cancel _ _, funext fun j ↦ ?_⟩
        by_cases hji : j = i <;> simp [x₂, hji, mul_div_cancel₀ _ hb_pos.ne']
      exact ⟨i, ((mem_extremePoints_iff_left.mp hx).2 _ (single_mem_simplex i) x₂ hx₂ hseg).symm⟩
  · rintro ⟨i, rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨single_mem_simplex i, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, _, hcomb⟩
    have hzero : ∀ j : Fin n, j ≠ i → x₁ j = 0 := fun j hji ↦ by
      have hj : a * x₁ j + b * x₂ j = 0 := by simpa [hji] using congr_fun hcomb j
      have h1 : 0 ≤ a * x₁ j := mul_nonneg ha.le (nonneg_of_mem_simplex hx₁ j)
      have h2 : 0 ≤ b * x₂ j := mul_nonneg hb.le (nonneg_of_mem_simplex hx₂ j)
      exact (mul_eq_zero.mp (by linarith : a * x₁ j = 0)).resolve_left ha.ne'
    have hxi₁ : x₁ i = 1 := by
      have herase : ∑ k ∈ Finset.univ.erase i, x₁ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_erase.mp hk).1
      linarith [Finset.add_sum_erase Finset.univ x₁ (Finset.mem_univ i),
        sum_eq_one_of_mem_simplex hx₁]
    ext j; by_cases hji : j = i <;> simp [hji, hxi₁, hzero]

end Simplex

/-! ### 2. Traffic Networks, Routes, Incidence Matrices, and Condition `(IR)` -/

section Network

/-- A directed route through `N` one-way roads on `J` junctions: a nonempty, pairwise-distinct
list of adjacent roads. -/
@[ext]
structure RoadRoute {J N : ℕ} (src dst : Fin N → Fin J) where
  /-- Ordered sequence of road indices forming the route. -/
  roads : List (Fin N)
  /-- Every route traverses at least one road (`m ≥ 1`). -/
  nonempty : roads ≠ []
  /-- Adjacent roads satisfy `dst h₁ = src h₂`. -/
  chain : roads.IsChain fun h₁ h₂ ↦ dst h₁ = src h₂
  /-- The roads along a route are pairwise distinct. -/
  nodup : roads.Nodup

namespace RoadRoute

variable {J N : ℕ} {src dst : Fin N → Fin J}

/-- Initial junction of a route. -/
def origin (γ : RoadRoute src dst) : Fin J := src (γ.roads.head γ.nonempty)

/-- Definitional unfolding of `RoadRoute.origin`. -/
theorem origin_def (γ : RoadRoute src dst) : γ.origin = src (γ.roads.head γ.nonempty) := rfl

/-- Terminal junction of a route. -/
def dest (γ : RoadRoute src dst) : Fin J := dst (γ.roads.getLast γ.nonempty)

/-- Definitional unfolding of `RoadRoute.dest`. -/
theorem dest_def (γ : RoadRoute src dst) : γ.dest = dst (γ.roads.getLast γ.nonempty) := rfl

end RoadRoute

/-- Two-population traffic network on `J` junctions and `N` one-way roads, with `nHat ≥ 1` hat
routes (`hatOrigin → hatDest`) and `nCheck ≥ 1` check routes (`checkOrigin → checkDest`). -/
structure TrafficNetwork (J N nHat nCheck : ℕ) where
  /-- Initial junction of each road `h : Fin N`. -/ src : Fin N → Fin J
  /-- Terminal junction of each road `h : Fin N`. -/ dst : Fin N → Fin J
  /-- Hat origin junction `\widehat{\mathcal{O}}`. -/ hatOrigin : Fin J
  /-- Hat destination junction `\widehat{\mathcal{D}}`. -/ hatDest : Fin J
  /-- Check origin junction `\widecheck{\mathcal{O}}`. -/ checkOrigin : Fin J
  /-- Check destination junction `\widecheck{\mathcal{D}}`. -/ checkDest : Fin J
  /-- Standing assumption `\widehat n ≥ 1`. -/ nHat_pos : 0 < nHat
  /-- Standing assumption `\widecheck n ≥ 1`. -/ nCheck_pos : 0 < nCheck
  /-- Hat routes `\widehat{\gamma}_1, \ldots, \widehat{\gamma}_{\widehat n}`. -/
  hatRoutes : Fin nHat → RoadRoute src dst
  /-- Check routes `\widecheck{\gamma}_1, \ldots, \widecheck{\gamma}_{\widecheck n}`. -/
  checkRoutes : Fin nCheck → RoadRoute src dst
  /-- Every hat route starts at `hatOrigin`. -/
  hatRoutes_origin :
    ∀ i : Fin nHat, src ((hatRoutes i).roads.head (hatRoutes i).nonempty) = hatOrigin
  /-- Every hat route ends at `hatDest`. -/
  hatRoutes_dest :
    ∀ i : Fin nHat, dst ((hatRoutes i).roads.getLast (hatRoutes i).nonempty) = hatDest
  /-- Every check route starts at `checkOrigin`. -/
  checkRoutes_origin :
    ∀ i : Fin nCheck, src ((checkRoutes i).roads.head (checkRoutes i).nonempty) = checkOrigin
  /-- Every check route ends at `checkDest`. -/
  checkRoutes_dest :
    ∀ i : Fin nCheck, dst ((checkRoutes i).roads.getLast (checkRoutes i).nonempty) = checkDest

private lemma mulVec_mem_Icc_aux {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℝ)
    (h0 : ∀ h i, 0 ≤ M h i) (h1 : ∀ h i, M h i ≤ 1) {θ : Fin m → ℝ} (hθ : θ ∈ simplex m)
    (h : Fin N) : (M *ᵥ θ) h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Matrix.mulVec, dotProduct]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (h0 h i) (nonneg_of_mem_simplex hθ i), ?_⟩
  calc ∑ i : Fin m, M h i * θ i
      ≤ ∑ i : Fin m, 1 * θ i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (h1 h i) (nonneg_of_mem_simplex hθ i)
    _ = 1 := by simpa using sum_eq_one_of_mem_simplex hθ

private lemma exists_privateRoad_aux {J N m : ℕ} {src dst : Fin N → Fin J}
    (routes : Fin m → RoadRoute src dst) (M : Matrix (Fin N) (Fin m) ℝ)
    (hM : ∀ h i, M h i = if h ∈ (routes i).roads then 1 else 0)
    (hIR : ∀ i : Fin m, ∃ h : Fin N, h ∈ (routes i).roads ∧ ∀ j, h ∈ (routes j).roads → j = i) :
    ∃ r : Fin m → Fin N, Function.Injective r ∧ (∀ i, r i ∈ (routes i).roads) ∧
      (∀ i j, r i ∈ (routes j).roads → j = i) ∧
      M.submatrix r id = (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      ∀ (v : Fin m → ℝ) (i : Fin m), (M *ᵥ v) (r i) = v i := by
  choose r hr_mem hr_uniq using hIR
  refine ⟨r, fun i₁ i₂ h ↦ hr_uniq i₂ i₁ (h ▸ hr_mem i₁), hr_mem, hr_uniq, ?_, ?_⟩
  · ext i j; simp only [submatrix_apply, id_eq, hM, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hr_mem i]
    · have hnot : r i ∉ (routes j).roads := fun hm ↦ hij (hr_uniq i j hm).symm
      simp [hnot, hij]
  · intro v i; rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)).trans ?_
    · have hnot : r i ∉ (routes j).roads := fun hm ↦ hji (hr_uniq i j hm)
      simp [hM, hnot]
    · simp [hM, hr_mem i]

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- The hat strategy simplex `simplex nHat` is nonempty. -/
theorem hatSimplex_nonempty (net : TrafficNetwork J N nHat nCheck) : (simplex nHat).Nonempty :=
  ⟨Pi.single ⟨0, net.nHat_pos⟩ 1, single_mem_simplex _⟩

/-- The check strategy simplex `simplex nCheck` is nonempty. -/
theorem checkSimplex_nonempty (net : TrafficNetwork J N nHat nCheck) : (simplex nCheck).Nonempty :=
  ⟨Pi.single ⟨0, net.nCheck_pos⟩ 1, single_mem_simplex _⟩

/-- The `N × nHat` incidence matrix `\widehat\Gamma` of the hat subnetwork. -/
def hatIncidence (net : TrafficNetwork J N nHat nCheck) : Matrix (Fin N) (Fin nHat) ℝ :=
  Matrix.of fun h i ↦ if h ∈ (net.hatRoutes i).roads then 1 else 0

/-- Definitional unfolding of `TrafficNetwork.hatIncidence`. -/
theorem hatIncidence_def (net : TrafficNetwork J N nHat nCheck) :
    net.hatIncidence = Matrix.of fun h i ↦ if h ∈ (net.hatRoutes i).roads then 1 else 0 := rfl

/-- Entrywise evaluation of `TrafficNetwork.hatIncidence`. -/
@[simp, grind =]
theorem hatIncidence_apply (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nHat) :
    net.hatIncidence h i = if h ∈ (net.hatRoutes i).roads then 1 else 0 := rfl

/-- Every entry of `hatIncidence` is `0` or `1`. -/
theorem hatIncidence_eq_zero_or_one (net : TrafficNetwork J N nHat nCheck) (h : Fin N)
    (i : Fin nHat) : net.hatIncidence h i = 0 ∨ net.hatIncidence h i = 1 := by
  by_cases hh : h ∈ (net.hatRoutes i).roads <;> simp [hh]

/-- Every entry of `hatIncidence` is nonnegative. -/
theorem hatIncidence_nonneg (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nHat) :
    0 ≤ net.hatIncidence h i := by by_cases hh : h ∈ (net.hatRoutes i).roads <;> simp [hh]

/-- Every entry of `hatIncidence` is at most `1`. -/
theorem hatIncidence_le_one (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nHat) :
    net.hatIncidence h i ≤ 1 := by by_cases hh : h ∈ (net.hatRoutes i).roads <;> simp [hh]

/-- Every entry of `hatIncidence` is idempotent. -/
theorem hatIncidence_mul_self (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nHat) :
    net.hatIncidence h i * net.hatIncidence h i = net.hatIncidence h i := by
  by_cases hh : h ∈ (net.hatRoutes i).roads <;> simp [hh]

/-- The `N × nCheck` incidence matrix `\widecheck\Gamma` of the check subnetwork. -/
def checkIncidence (net : TrafficNetwork J N nHat nCheck) : Matrix (Fin N) (Fin nCheck) ℝ :=
  Matrix.of fun h i ↦ if h ∈ (net.checkRoutes i).roads then 1 else 0

/-- Definitional unfolding of `TrafficNetwork.checkIncidence`. -/
theorem checkIncidence_def (net : TrafficNetwork J N nHat nCheck) :
    net.checkIncidence = Matrix.of fun h i ↦ if h ∈ (net.checkRoutes i).roads then 1 else 0 := rfl

/-- Entrywise evaluation of `TrafficNetwork.checkIncidence`. -/
@[simp, grind =]
theorem checkIncidence_apply (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nCheck) :
    net.checkIncidence h i = if h ∈ (net.checkRoutes i).roads then 1 else 0 := rfl

/-- Every entry of `checkIncidence` is `0` or `1`. -/
theorem checkIncidence_eq_zero_or_one (net : TrafficNetwork J N nHat nCheck) (h : Fin N)
    (i : Fin nCheck) : net.checkIncidence h i = 0 ∨ net.checkIncidence h i = 1 := by
  by_cases hh : h ∈ (net.checkRoutes i).roads <;> simp [hh]

/-- Every entry of `checkIncidence` is nonnegative. -/
theorem checkIncidence_nonneg (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nCheck) :
    0 ≤ net.checkIncidence h i := by by_cases hh : h ∈ (net.checkRoutes i).roads <;> simp [hh]

/-- Every entry of `checkIncidence` is at most `1`. -/
theorem checkIncidence_le_one (net : TrafficNetwork J N nHat nCheck) (h : Fin N) (i : Fin nCheck) :
    net.checkIncidence h i ≤ 1 := by by_cases hh : h ∈ (net.checkRoutes i).roads <;> simp [hh]

/-- Every entry of `checkIncidence` is idempotent. -/
theorem checkIncidence_mul_self (net : TrafficNetwork J N nHat nCheck) (h : Fin N)
    (i : Fin nCheck) :
    net.checkIncidence h i * net.checkIncidence h i = net.checkIncidence h i := by
  by_cases hh : h ∈ (net.checkRoutes i).roads <;> simp [hh]

/-- Coordinatewise formula for `(net.hatIncidence *ᵥ v) h`. -/
theorem hatIncidence_mulVec_apply (net : TrafficNetwork J N nHat nCheck) (v : Fin nHat → ℝ)
    (h : Fin N) : (net.hatIncidence *ᵥ v) h = ∑ i : Fin nHat, net.hatIncidence h i * v i := rfl

/-- Coordinatewise formula for `(net.checkIncidence *ᵥ v) h`. -/
theorem checkIncidence_mulVec_apply (net : TrafficNetwork J N nHat nCheck) (v : Fin nCheck → ℝ)
    (h : Fin N) :
    (net.checkIncidence *ᵥ v) h = ∑ i : Fin nCheck, net.checkIncidence h i * v i := rfl

/-- For `θ ∈ simplex nHat`, `(net.hatIncidence *ᵥ θ) h ∈ [0, 1]`. -/
theorem hatIncidence_mulVec_mem_Icc (net : TrafficNetwork J N nHat nCheck)
    {θ : Fin nHat → ℝ} (hθ : θ ∈ simplex nHat) (h : Fin N) :
    (net.hatIncidence *ᵥ θ) h ∈ Set.Icc (0 : ℝ) 1 :=
  mulVec_mem_Icc_aux net.hatIncidence net.hatIncidence_nonneg net.hatIncidence_le_one hθ h

/-- For `θ ∈ simplex nCheck`, `(net.checkIncidence *ᵥ θ) h ∈ [0, 1]`. -/
theorem checkIncidence_mulVec_mem_Icc (net : TrafficNetwork J N nHat nCheck)
    {θ : Fin nCheck → ℝ} (hθ : θ ∈ simplex nCheck) (h : Fin N) :
    (net.checkIncidence *ᵥ θ) h ∈ Set.Icc (0 : ℝ) 1 :=
  mulVec_mem_Icc_aux net.checkIncidence net.checkIncidence_nonneg net.checkIncidence_le_one hθ h

/-- Independent-route condition `(IR)`: each route in `hatRoutes` (resp. `checkRoutes`) contains
a road not in any other route of the same population. -/
def ConditionIR (net : TrafficNetwork J N nHat nCheck) : Prop :=
  (∀ i : Fin nHat, ∃ h : Fin N,
    h ∈ (net.hatRoutes i).roads ∧ ∀ j : Fin nHat, h ∈ (net.hatRoutes j).roads → j = i) ∧
  (∀ i : Fin nCheck, ∃ h : Fin N,
    h ∈ (net.checkRoutes i).roads ∧ ∀ j : Fin nCheck, h ∈ (net.checkRoutes j).roads → j = i)

/-- Definitional unfolding of `TrafficNetwork.ConditionIR`. -/
theorem conditionIR_def (net : TrafficNetwork J N nHat nCheck) : net.ConditionIR =
    ((∀ i : Fin nHat, ∃ h : Fin N, h ∈ (net.hatRoutes i).roads ∧
      ∀ j, h ∈ (net.hatRoutes j).roads → j = i) ∧ (∀ i : Fin nCheck, ∃ h : Fin N,
      h ∈ (net.checkRoutes i).roads ∧ ∀ j, h ∈ (net.checkRoutes j).roads → j = i)) := rfl

/-- Equivalence characterization of `TrafficNetwork.ConditionIR`. -/
@[simp, grind =]
theorem conditionIR_iff (net : TrafficNetwork J N nHat nCheck) : net.ConditionIR ↔
    (∀ i : Fin nHat, ∃ h : Fin N, h ∈ (net.hatRoutes i).roads ∧
      ∀ j, h ∈ (net.hatRoutes j).roads → j = i) ∧ (∀ i : Fin nCheck, ∃ h : Fin N,
      h ∈ (net.checkRoutes i).roads ∧ ∀ j, h ∈ (net.checkRoutes j).roads → j = i) := Iff.rfl

namespace ConditionIR

/-- Under `ConditionIR`, each hat route has a private road yielding an identity submatrix of
`net.hatIncidence` and recovering coordinates of `net.hatIncidence *ᵥ v`. -/
theorem exists_hatPrivateRoad {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) :
    ∃ r : Fin nHat → Fin N, Function.Injective r ∧ (∀ i, r i ∈ (net.hatRoutes i).roads) ∧
      (∀ i j, r i ∈ (net.hatRoutes j).roads → j = i) ∧
      net.hatIncidence.submatrix r id = (1 : Matrix (Fin nHat) (Fin nHat) ℝ) ∧
      ∀ (v : Fin nHat → ℝ) (i : Fin nHat), (net.hatIncidence *ᵥ v) (r i) = v i :=
  exists_privateRoad_aux net.hatRoutes net.hatIncidence net.hatIncidence_apply hIR.1

/-- Under `ConditionIR`, each check route has a private road yielding an identity submatrix of
`net.checkIncidence` and recovering coordinates of `net.checkIncidence *ᵥ v`. -/
theorem exists_checkPrivateRoad {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) :
    ∃ r : Fin nCheck → Fin N, Function.Injective r ∧ (∀ i, r i ∈ (net.checkRoutes i).roads) ∧
      (∀ i j, r i ∈ (net.checkRoutes j).roads → j = i) ∧
      net.checkIncidence.submatrix r id = (1 : Matrix (Fin nCheck) (Fin nCheck) ℝ) ∧
      ∀ (v : Fin nCheck → ℝ) (i : Fin nCheck), (net.checkIncidence *ᵥ v) (r i) = v i :=
  exists_privateRoad_aux net.checkRoutes net.checkIncidence net.checkIncidence_apply hIR.2

/-- Under `ConditionIR`, `nHat ≤ N`. -/
theorem hat_le_roads {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) : nHat ≤ N :=
  let ⟨r, hr, _⟩ := hIR.exists_hatPrivateRoad; by simpa using Fintype.card_le_of_injective r hr

/-- Under `ConditionIR`, `nCheck ≤ N`. -/
theorem check_le_roads {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) :
    nCheck ≤ N :=
  let ⟨r, hr, _⟩ := hIR.exists_checkPrivateRoad; by simpa using Fintype.card_le_of_injective r hr

/-- Under `ConditionIR`, `mulVec` by `net.hatIncidence` is injective. -/
theorem hatIncidence_mulVec_injective {net : TrafficNetwork J N nHat nCheck}
    (hIR : net.ConditionIR) : Function.Injective (net.hatIncidence *ᵥ ·) := by
  obtain ⟨r, _, _, _, _, h⟩ := hIR.exists_hatPrivateRoad; intro v₁ v₂ hv; ext i
  have hi := congr_fun hv (r i); dsimp only at hi; rwa [h v₁ i, h v₂ i] at hi

/-- Under `ConditionIR`, `mulVec` by `net.checkIncidence` is injective. -/
theorem checkIncidence_mulVec_injective {net : TrafficNetwork J N nHat nCheck}
    (hIR : net.ConditionIR) : Function.Injective (net.checkIncidence *ᵥ ·) := by
  obtain ⟨r, _, _, _, _, h⟩ := hIR.exists_checkPrivateRoad; intro v₁ v₂ hv; ext i
  have hi := congr_fun hv (r i); dsimp only at hi; rwa [h v₁ i, h v₂ i] at hi

/-- Under `ConditionIR`, `net.hatIncidence` has full column rank `nHat`. -/
theorem rank_hatIncidence {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) :
    net.hatIncidence.rank = nHat := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hIR.hatIncidence_mulVec_injective,
    Module.finrank_fin_fun]

/-- Under `ConditionIR`, `net.checkIncidence` has full column rank `nCheck`. -/
theorem rank_checkIncidence {net : TrafficNetwork J N nHat nCheck} (hIR : net.ConditionIR) :
    net.checkIncidence.rank = nCheck := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hIR.checkIncidence_mulVec_injective,
    Module.finrank_fin_fun]

end ConditionIR

end TrafficNetwork

end Network

/-! ### 3. Unit Square and Road Cost Classes `\mathcal{C}`, `(C1)`, `(C2)` -/

section RoadCostClasses

/-- The unit square `[0, 1]^2 ⊆ ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := Iff.rfl

/-- `unitSquare` is convex over `ℝ`. -/
theorem convex_unitSquare : Convex ℝ unitSquare :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

/-- `unitSquare` is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

/-- `unitSquare` is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare := isCompact_unitSquare.isClosed

/-- Every point of `unitSquare` is a point of unique differentiability within `unitSquare`. -/
theorem uniqueDiffOn_unitSquare : UniqueDiffOn ℝ unitSquare :=
  uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one

/-- For `θ ∈ simplex nHat ×ˢ simplex nCheck`, the road load pair at `h` lies in `unitSquare`. -/
theorem TrafficNetwork.roadLoad_mem_unitSquare {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) (h : Fin N) :
    ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ∈ unitSquare :=
  ⟨net.hatIncidence_mulVec_mem_Icc hθ.1 h, net.checkIncidence_mulVec_mem_Icc hθ.2 h⟩

/-- Componentwise weak monotonicity on `[0, 1]²`. -/
def IsWeaklyIncreasingBoth (τ : ℝ × ℝ → ℝ≥0∞) : Prop :=
  (∀ ηHat ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₂ ∈ Set.Icc (0 : ℝ) 1,
    ηCheck₁ ≤ ηCheck₂ → τ (ηHat, ηCheck₁) ≤ τ (ηHat, ηCheck₂)) ∧
  (∀ ηHat₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηHat₂ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck ∈ Set.Icc (0 : ℝ) 1,
    ηHat₁ ≤ ηHat₂ → τ (ηHat₁, ηCheck) ≤ τ (ηHat₂, ηCheck))

/-- Definitional unfolding of `IsWeaklyIncreasingBoth`. -/
theorem isWeaklyIncreasingBoth_def (τ : ℝ × ℝ → ℝ≥0∞) : IsWeaklyIncreasingBoth τ =
    ((∀ ηHat ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₂ ∈ Set.Icc (0 : ℝ) 1,
      ηCheck₁ ≤ ηCheck₂ → τ (ηHat, ηCheck₁) ≤ τ (ηHat, ηCheck₂)) ∧
    (∀ ηHat₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηHat₂ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck ∈ Set.Icc (0 : ℝ) 1,
      ηHat₁ ≤ ηHat₂ → τ (ηHat₁, ηCheck) ≤ τ (ηHat₂, ηCheck))) := rfl

/-- Equivalence characterization of `IsWeaklyIncreasingBoth`. -/
@[simp, grind =]
theorem isWeaklyIncreasingBoth_iff (τ : ℝ × ℝ → ℝ≥0∞) : IsWeaklyIncreasingBoth τ ↔
    (∀ ηHat ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck₂ ∈ Set.Icc (0 : ℝ) 1,
      ηCheck₁ ≤ ηCheck₂ → τ (ηHat, ηCheck₁) ≤ τ (ηHat, ηCheck₂)) ∧
    (∀ ηHat₁ ∈ Set.Icc (0 : ℝ) 1, ∀ ηHat₂ ∈ Set.Icc (0 : ℝ) 1, ∀ ηCheck ∈ Set.Icc (0 : ℝ) 1,
      ηHat₁ ≤ ηHat₂ → τ (ηHat₁, ηCheck) ≤ τ (ηHat₂, ηCheck)) := Iff.rfl

/-- Monotonicity in the first variable on `[0, 1]`. -/
theorem IsWeaklyIncreasingBoth.mono_fst {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsWeaklyIncreasingBoth τ)
    {ηHat₁ ηHat₂ ηCheck : ℝ} (h₁ : ηHat₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : ηHat₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc : ηCheck ∈ Set.Icc (0 : ℝ) 1) (hle : ηHat₁ ≤ ηHat₂) :
    τ (ηHat₁, ηCheck) ≤ τ (ηHat₂, ηCheck) := hτ.2 ηHat₁ h₁ ηHat₂ h₂ ηCheck hc hle

/-- Monotonicity in the second variable on `[0, 1]`. -/
theorem IsWeaklyIncreasingBoth.mono_snd {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsWeaklyIncreasingBoth τ)
    {ηHat ηCheck₁ ηCheck₂ : ℝ} (hh : ηHat ∈ Set.Icc (0 : ℝ) 1) (h₁ : ηCheck₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : ηCheck₂ ∈ Set.Icc (0 : ℝ) 1) (hle : ηCheck₁ ≤ ηCheck₂) :
    τ (ηHat, ηCheck₁) ≤ τ (ηHat, ηCheck₂) := hτ.1 ηHat hh ηCheck₁ h₁ ηCheck₂ h₂ hle

/-- Componentwise weak monotonicity on `[0, 1]²` is equivalent to `MonotoneOn τ unitSquare`. -/
theorem isWeaklyIncreasingBoth_iff_monotoneOn {τ : ℝ × ℝ → ℝ≥0∞} :
    IsWeaklyIncreasingBoth τ ↔ MonotoneOn τ unitSquare :=
  ⟨fun h _ hp _ hq hpq ↦
    (h.mono_fst hp.1 hq.1 hp.2 hpq.1).trans (h.mono_snd hq.1 hp.2 hq.2 hpq.2),
   fun h ↦ ⟨fun _ hh _ h₁ _ h₂ hle ↦ h ⟨hh, h₁⟩ ⟨hh, h₂⟩ ⟨le_rfl, hle⟩,
    fun _ h₁ _ h₂ _ hc hle ↦ h ⟨h₁, hc⟩ ⟨h₂, hc⟩ ⟨hle, le_rfl⟩⟩⟩

/-- If `τ` is weakly increasing in both variables, then `τ` is monotone on `unitSquare`. -/
theorem IsWeaklyIncreasingBoth.monotoneOn {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsWeaklyIncreasingBoth τ) :
    MonotoneOn τ unitSquare := isWeaklyIncreasingBoth_iff_monotoneOn.mp hτ

/-- The class `\mathcal{C}` of continuous weakly increasing road costs on `[0, 1]²`. -/
def IsRoadCost (τ : ℝ × ℝ → ℝ≥0∞) : Prop := ContinuousOn τ unitSquare ∧ IsWeaklyIncreasingBoth τ

/-- Definitional unfolding of `IsRoadCost`. -/
theorem isRoadCost_def (τ : ℝ × ℝ → ℝ≥0∞) :
    IsRoadCost τ = (ContinuousOn τ unitSquare ∧ IsWeaklyIncreasingBoth τ) := rfl

/-- Equivalence characterization of `IsRoadCost`. -/
@[simp, grind =]
theorem isRoadCost_iff (τ : ℝ × ℝ → ℝ≥0∞) :
    IsRoadCost τ ↔ ContinuousOn τ unitSquare ∧ IsWeaklyIncreasingBoth τ := Iff.rfl

/-- A road cost in `\mathcal{C}` is continuous on `unitSquare`. -/
theorem IsRoadCost.continuousOn {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsRoadCost τ) :
    ContinuousOn τ unitSquare := hτ.1

/-- A road cost in `\mathcal{C}` is weakly increasing in both variables. -/
theorem IsRoadCost.isWeaklyIncreasingBoth {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsRoadCost τ) :
    IsWeaklyIncreasingBoth τ := hτ.2

/-- Condition `(C1)`: `τ ∈ \mathcal{C}` and `(τ ·).toReal` is `C¹` within `unitSquare` at every
point `p ∈ unitSquare` where `τ p ≠ ⊤`. -/
def IsC1RoadCost (τ : ℝ × ℝ → ℝ≥0∞) : Prop :=
  IsRoadCost τ ∧
    ∀ p ∈ unitSquare, τ p ≠ ⊤ → ContDiffWithinAt ℝ 1 (fun q ↦ (τ q).toReal) unitSquare p

/-- Definitional unfolding of `IsC1RoadCost`. -/
theorem isC1RoadCost_def (τ : ℝ × ℝ → ℝ≥0∞) : IsC1RoadCost τ =
    (IsRoadCost τ ∧ ∀ p ∈ unitSquare, τ p ≠ ⊤ →
      ContDiffWithinAt ℝ 1 (fun q ↦ (τ q).toReal) unitSquare p) := rfl

/-- Equivalence characterization of `IsC1RoadCost`. -/
@[simp, grind =]
theorem isC1RoadCost_iff (τ : ℝ × ℝ → ℝ≥0∞) : IsC1RoadCost τ ↔
    IsRoadCost τ ∧ ∀ p ∈ unitSquare, τ p ≠ ⊤ →
      ContDiffWithinAt ℝ 1 (fun q ↦ (τ q).toReal) unitSquare p := Iff.rfl

/-- Every `(C1)` road cost belongs to `\mathcal{C}`. -/
theorem IsC1RoadCost.isRoadCost {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ) : IsRoadCost τ := hτ.1

/-- A `(C1)` road cost is `C¹` within `unitSquare` at every point `p ∈ unitSquare` where
`τ p ≠ ⊤`. -/
theorem IsC1RoadCost.contDiffWithinAt {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hfin : τ p ≠ ⊤) :
    ContDiffWithinAt ℝ 1 (fun q ↦ (τ q).toReal) unitSquare p := hτ.2 p hp hfin

/-- At every finite point of a `(C1)` road cost, `fderivWithin` is continuous within
`unitSquare`. -/
theorem IsC1RoadCost.continuousWithinAt_fderivWithin {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) (hfin : τ p ≠ ⊤) :
    ContinuousWithinAt (fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare) unitSquare p :=
  (hτ.contDiffWithinAt hp hfin).continuousWithinAt_fderivWithin uniqueDiffOn_unitSquare
    one_ne_zero hp

/-- For a `(C1)` road cost, the first partial derivative within `unitSquare` is nonnegative at every
finite point `p ∈ unitSquare`. -/
theorem IsC1RoadCost.fderivWithin_fst_nonneg {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) (hfin : τ p ≠ ⊤) :
    0 ≤ fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare p (1, 0) := by
  have hev : ∀ᶠ q in 𝓝[unitSquare] p, τ q ≠ ⊤ :=
    hτ.isRoadCost.continuousOn p hp (ENNReal.isOpen_ne_top.mem_nhds hfin)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev; obtain ⟨δ, hδ_pos, hball⟩ := hev
  let a : ℝ := max 0 (p.1 - δ / 2); let b : ℝ := min 1 (p.1 + δ / 2)
  have hab : a < b :=
    lt_min (max_lt zero_lt_one (by linarith [hp.1.2])) (max_lt (by linarith [hp.1.1]) (by linarith))
  have hacc : AccPt p.1 (𝓟 (Set.Icc a b)) :=
    (uniqueDiffOn_Icc hab p.1 ⟨max_le hp.1.1 (by linarith), le_min hp.1.2 (by linarith)⟩).accPt
  have hsub : Set.MapsTo (fun x : ℝ ↦ (x, p.2)) (Set.Icc a b) unitSquare := fun _ hx ↦
    ⟨⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩, hp.2⟩
  have hmono : MonotoneOn (fun x : ℝ ↦ (τ (x, p.2)).toReal) (Set.Icc a b) := fun _ hx y hy hxy ↦ by
    have hfin_y : τ (y, p.2) ≠ ⊤ := hball ⟨by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; refine ⟨?_, by simp [hδ_pos]⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_trans (le_max_right (0 : ℝ) (p.1 - δ / 2)) hy.1,
        le_trans hy.2 (min_le_right (1 : ℝ) (p.1 + δ / 2))], hsub hy⟩
    exact ENNReal.toReal_mono hfin_y
      (hτ.isRoadCost.isWeaklyIncreasingBoth.mono_fst (hsub hx).1 (hsub hy).1 hp.2 hxy)
  have hfderiv : HasFDerivWithinAt (fun q ↦ (τ q).toReal)
      (fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare p) unitSquare p :=
    ((hτ.contDiffWithinAt hp hfin).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ ↦ (x, p.2)) (1, 0) (Set.Icc a b) p.1 :=
    (hasDerivWithinAt_id p.1 (Set.Icc a b)).prodMk (hasDerivWithinAt_const p.1 (Set.Icc a b) p.2)
  exact (hfderiv.comp_hasDerivWithinAt_of_eq p.1 hline hsub rfl).nonneg_of_monotoneOn hacc hmono

/-- For a `(C1)` road cost, the second partial derivative within `unitSquare` is nonnegative at
every finite point `p ∈ unitSquare`. -/
theorem IsC1RoadCost.fderivWithin_snd_nonneg {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) (hfin : τ p ≠ ⊤) :
    0 ≤ fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare p (0, 1) := by
  let swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ swap q) unitSquare unitSquare := fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hτ' : IsC1RoadCost (fun q ↦ τ (swap q)) :=
    ⟨⟨hτ.isRoadCost.continuousOn.comp swap.continuous.continuousOn hmaps,
      ⟨fun _ ha _ hb₁ _ hb₂ hle ↦ hτ.isRoadCost.isWeaklyIncreasingBoth.mono_fst hb₁ hb₂ ha hle,
       fun _ ha₁ _ ha₂ _ hb hle ↦ hτ.isRoadCost.isWeaklyIncreasingBoth.mono_snd hb ha₁ ha₂ hle⟩⟩,
      fun q hq hqfin ↦ (hτ.contDiffWithinAt (hmaps hq) hqfin).comp q
        swap.contDiff.contDiffWithinAt hmaps⟩
  have hfderiv : HasFDerivWithinAt (fun q ↦ (τ q).toReal)
      (fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare p) unitSquare (swap (p.2, p.1)) :=
    ((hτ.contDiffWithinAt hp hfin).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have heq := (hfderiv.comp (p.2, p.1) swap.hasFDerivWithinAt hmaps).fderivWithin
    (uniqueDiffOn_unitSquare _ ⟨hp.2, hp.1⟩)
  have hres := hτ'.fderivWithin_fst_nonneg (p := (p.2, p.1)) ⟨hp.2, hp.1⟩ hfin
  change 0 ≤ fderivWithin ℝ ((fun q ↦ (τ q).toReal) ∘ ⇑swap) unitSquare (p.2, p.1) (1, 0) at hres
  rw [heq] at hres; simpa [swap] using hres

/-- Condition `(C2)`: `τ ∈ \mathcal{C}` and `τ` is convex on `unitSquare` in `ℝ≥0∞`. -/
def IsC2RoadCost (τ : ℝ × ℝ → ℝ≥0∞) : Prop :=
  IsRoadCost τ ∧ ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    τ (a • p + b • q) ≤ ENNReal.ofReal a * τ p + ENNReal.ofReal b * τ q

/-- Definitional unfolding of `IsC2RoadCost`. -/
theorem isC2RoadCost_def (τ : ℝ × ℝ → ℝ≥0∞) : IsC2RoadCost τ =
    (IsRoadCost τ ∧ ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      τ (a • p + b • q) ≤ ENNReal.ofReal a * τ p + ENNReal.ofReal b * τ q) := rfl

/-- Equivalence characterization of `IsC2RoadCost`. -/
@[simp, grind =]
theorem isC2RoadCost_iff (τ : ℝ × ℝ → ℝ≥0∞) : IsC2RoadCost τ ↔
    IsRoadCost τ ∧ ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      τ (a • p + b • q) ≤ ENNReal.ofReal a * τ p + ENNReal.ofReal b * τ q := Iff.rfl

/-- Every `(C2)` road cost belongs to `\mathcal{C}`. -/
theorem IsC2RoadCost.isRoadCost {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC2RoadCost τ) : IsRoadCost τ := hτ.1

/-- Convex-combination inequality for a `(C2)` road cost in `ℝ≥0∞`. -/
theorem IsC2RoadCost.convex_ineq {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC2RoadCost τ) {p q : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : τ (a • p + b • q) ≤ ENNReal.ofReal a * τ p + ENNReal.ofReal b * τ q :=
  hτ.2 p hp q hq a b ha hb hab

/-- A `(C2)` road cost has convex finite locus and real representative `ConvexOn` on that locus. -/
theorem IsC2RoadCost.convexOn_toReal {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC2RoadCost τ) :
    ConvexOn ℝ {p ∈ unitSquare | τ p ≠ ⊤} (fun p ↦ (τ p).toReal) := by
  refine ⟨fun _ hp _ hq a b ha hb hab ↦ ⟨convex_unitSquare hp.1 hq.1 ha hb hab,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.2,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.2⟩) (hτ.convex_ineq hp.1 hq.1 ha hb hab)⟩,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hineq := hτ.convex_ineq hp.1 hq.1 ha hb hab
  have hrhs : ENNReal.ofReal a * τ p + ENNReal.ofReal b * τ q =
      ENNReal.ofReal (a * (τ p).toReal + b * (τ q).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_toReal hp.2, ENNReal.ofReal_toReal hq.2]
  rw [hrhs] at hineq
  simpa only [smul_eq_mul] using ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)) hineq

/-- Condition `(C2)` is equivalent to `IsRoadCost τ` together with `ConvexOn` of `(τ ·).toReal`
on the finite locus `{p ∈ unitSquare | τ p ≠ ⊤}`. -/
theorem isC2RoadCost_iff_convexOn_toReal {τ : ℝ × ℝ → ℝ≥0∞} : IsC2RoadCost τ ↔
    IsRoadCost τ ∧ ConvexOn ℝ {p ∈ unitSquare | τ p ≠ ⊤} (fun p ↦ (τ p).toReal) := by
  refine ⟨fun h ↦ ⟨h.isRoadCost, h.convexOn_toReal⟩, fun ⟨hC, hconv⟩ ↦ ⟨hC, ?_⟩⟩
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  by_cases hp_top : τ p = ⊤; · simp [hp_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']
  by_cases hq_top : τ q = ⊤; · simp [hq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne']
  have hle := hconv.2 ⟨hp, hp_top⟩ ⟨hq, hq_top⟩ ha hb hab; simp only [smul_eq_mul] at hle
  have hof := (ENNReal.le_ofReal_iff_toReal_le (hconv.1 ⟨hp, hp_top⟩ ⟨hq, hq_top⟩ ha hb hab).2
    (add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg))).mpr hle
  rwa [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
    (mul_nonneg hb ENNReal.toReal_nonneg), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
    ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_toReal hq_top] at hof

end RoadCostClasses

/-! ### 4. Road Cost Pairs, Route Travel Times, and Mean Travel Times -/

section TravelTimes

/-- Pair of road travel-time functions `(hat, check)` on a network with `N` roads. -/
@[ext]
structure RoadCostPair (N : ℕ) where
  /-- Hat-population travel time `τ̂_h : ℝ × ℝ → ℝ≥0∞` for each road `h : Fin N`. -/
  hat : Fin N → ℝ × ℝ → ℝ≥0∞
  /-- Check-population travel time `τ̌_h : ℝ × ℝ → ℝ≥0∞` for each road `h : Fin N`. -/
  check : Fin N → ℝ × ℝ → ℝ≥0∞

section CostPairPredicates

variable {N : ℕ}

/-- Every road travel time in `costs` is continuous on `unitSquare`. -/
def IsContinuousRoadCostPair (costs : RoadCostPair N) : Prop :=
  ∀ h : Fin N, ContinuousOn (costs.hat h) unitSquare ∧ ContinuousOn (costs.check h) unitSquare

/-- Definitional unfolding of `IsContinuousRoadCostPair`. -/
theorem isContinuousRoadCostPair_def (costs : RoadCostPair N) : IsContinuousRoadCostPair costs =
    (∀ h : Fin N,
      ContinuousOn (costs.hat h) unitSquare ∧ ContinuousOn (costs.check h) unitSquare) := rfl

/-- Equivalence characterization of `IsContinuousRoadCostPair`. -/
@[simp, grind =]
theorem isContinuousRoadCostPair_iff (costs : RoadCostPair N) : IsContinuousRoadCostPair costs ↔
    ∀ h : Fin N,
      ContinuousOn (costs.hat h) unitSquare ∧ ContinuousOn (costs.check h) unitSquare := Iff.rfl

/-- Every road travel time in `costs` belongs to `\mathcal{C}` (`IsRoadCost`). -/
def IsRoadCostPair (costs : RoadCostPair N) : Prop :=
  ∀ h : Fin N, IsRoadCost (costs.hat h) ∧ IsRoadCost (costs.check h)

/-- Definitional unfolding of `IsRoadCostPair`. -/
theorem isRoadCostPair_def (costs : RoadCostPair N) : IsRoadCostPair costs =
    (∀ h : Fin N, IsRoadCost (costs.hat h) ∧ IsRoadCost (costs.check h)) := rfl

/-- Equivalence characterization of `IsRoadCostPair`. -/
@[simp, grind =]
theorem isRoadCostPair_iff (costs : RoadCostPair N) : IsRoadCostPair costs ↔
    ∀ h : Fin N, IsRoadCost (costs.hat h) ∧ IsRoadCost (costs.check h) := Iff.rfl

/-- Every `IsRoadCostPair` is continuous on `unitSquare`. -/
theorem IsRoadCostPair.isContinuousRoadCostPair {costs : RoadCostPair N}
    (hcosts : IsRoadCostPair costs) : IsContinuousRoadCostPair costs :=
  fun h ↦ ⟨(hcosts h).1.continuousOn, (hcosts h).2.continuousOn⟩

/-- Condition `(C1)` for all road travel times in `costs`. -/
def IsC1RoadCostPair (costs : RoadCostPair N) : Prop :=
  ∀ h : Fin N, IsC1RoadCost (costs.hat h) ∧ IsC1RoadCost (costs.check h)

/-- Definitional unfolding of `IsC1RoadCostPair`. -/
theorem isC1RoadCostPair_def (costs : RoadCostPair N) : IsC1RoadCostPair costs =
    (∀ h : Fin N, IsC1RoadCost (costs.hat h) ∧ IsC1RoadCost (costs.check h)) := rfl

/-- Equivalence characterization of `IsC1RoadCostPair`. -/
@[simp, grind =]
theorem isC1RoadCostPair_iff (costs : RoadCostPair N) : IsC1RoadCostPair costs ↔
    ∀ h : Fin N, IsC1RoadCost (costs.hat h) ∧ IsC1RoadCost (costs.check h) := Iff.rfl

/-- Every `(C1)` cost pair belongs to `\mathcal{C}`. -/
theorem IsC1RoadCostPair.isRoadCostPair {costs : RoadCostPair N} (hcosts : IsC1RoadCostPair costs) :
    IsRoadCostPair costs := fun h ↦ ⟨(hcosts h).1.isRoadCost, (hcosts h).2.isRoadCost⟩

/-- Condition `(C2)` for all road travel times in `costs`. -/
def IsC2RoadCostPair (costs : RoadCostPair N) : Prop :=
  ∀ h : Fin N, IsC2RoadCost (costs.hat h) ∧ IsC2RoadCost (costs.check h)

/-- Definitional unfolding of `IsC2RoadCostPair`. -/
theorem isC2RoadCostPair_def (costs : RoadCostPair N) : IsC2RoadCostPair costs =
    (∀ h : Fin N, IsC2RoadCost (costs.hat h) ∧ IsC2RoadCost (costs.check h)) := rfl

/-- Equivalence characterization of `IsC2RoadCostPair`. -/
@[simp, grind =]
theorem isC2RoadCostPair_iff (costs : RoadCostPair N) : IsC2RoadCostPair costs ↔
    ∀ h : Fin N, IsC2RoadCost (costs.hat h) ∧ IsC2RoadCost (costs.check h) := Iff.rfl

/-- Every `(C2)` cost pair belongs to `\mathcal{C}`. -/
theorem IsC2RoadCostPair.isRoadCostPair {costs : RoadCostPair N} (hcosts : IsC2RoadCostPair costs) :
    IsRoadCostPair costs := fun h ↦ ⟨(hcosts h).1.isRoadCost, (hcosts h).2.isRoadCost⟩

end CostPairPredicates

private lemma continuousOn_finset_sum' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih => exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun _ _ ↦ Finset.sum_insert hi

private lemma continuousOn_roadLoad {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (h : Fin N) :
    ContinuousOn (fun θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ) ↦
      ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h))
      (simplex nHat ×ˢ simplex nCheck) := by
  refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
  · rw [show (fun θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ) ↦ (net.hatIncidence *ᵥ θ.1) h) =
      fun θ ↦ ∑ j, net.hatIncidence h j * θ.1 j from rfl]; fun_prop
  · rw [show (fun θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ) ↦ (net.checkIncidence *ᵥ θ.2) h) =
      fun θ ↦ ∑ j, net.checkIncidence h j * θ.2 j from rfl]; fun_prop

private lemma routeSum_eq_sum_toFinset {N : ℕ} (roads : List (Fin N)) (inc : Fin N → ℝ)
    (hinc : ∀ h, inc h = if h ∈ roads then 1 else 0) (f : Fin N → ℝ≥0∞) :
    (∑ h : Fin N, ENNReal.ofReal (inc h) * f h) = ∑ h ∈ roads.toFinset, f h := by
  have hfilt : roads.toFinset = Finset.univ.filter (fun h : Fin N ↦ h ∈ roads) := by ext h; simp
  rw [hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun h _ ↦ by by_cases hh : h ∈ roads <;> simp [hinc h, hh]

private lemma routeSum_toReal_eq_sum {N : ℕ} (roads : List (Fin N)) (inc : Fin N → ℝ)
    (hinc : ∀ h, inc h = if h ∈ roads then 1 else 0) (f : Fin N → ℝ≥0∞)
    (hfin : (∑ h ∈ roads.toFinset, f h) ≠ ⊤) :
    (∑ h : Fin N, ENNReal.ofReal (inc h) * f h).toReal = ∑ h : Fin N, inc h * (f h).toReal := by
  have hroad := ENNReal.sum_ne_top.mp hfin
  rw [ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun h _ ↦ by by_cases hh : h ∈ roads <;> simp [hinc h, hh]
  · intro h _; exact if hh : h ∈ roads then by simpa [hinc h, hh] using hroad h (by simpa)
      else by simp [hinc h, hh]

private lemma meanSum_ne_top_iff {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m) (T : Fin m → ℝ≥0∞) :
    (∑ i : Fin m, ENNReal.ofReal (w i) * T i) ≠ ⊤ ↔ ∀ i : Fin m, w i ≠ 0 → T i ≠ ⊤ := by
  rw [ENNReal.sum_ne_top]; refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hpos := ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (nonneg_of_mem_simplex hw i) (Ne.symm hi))
    exact (ENNReal.lt_top_of_mul_ne_top_right (h i (Finset.mem_univ i)) hpos.ne').ne
  · exact if hi : w i = 0 then by simp [hi] else ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h i hi)

private lemma meanSum_eq_of_forall_eq {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m)
    (T : Fin m → ℝ≥0∞) {c : ℝ≥0∞} (hc : ∀ i : Fin m, w i ≠ 0 → T i = c) :
    (∑ i : Fin m, ENNReal.ofReal (w i) * T i) = c := by
  have hterm : ∀ i : Fin m, ENNReal.ofReal (w i) * T i = ENNReal.ofReal (w i) * c := fun i ↦ by
    by_cases hi : w i = 0 <;> simp [hi, hc]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ nonneg_of_mem_simplex hw i),
    sum_eq_one_of_mem_simplex hw, ENNReal.ofReal_one, one_mul]

private lemma meanSum_toReal_eq_sum {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m)
    (T : Fin m → ℝ≥0∞) (hfin : (∑ i : Fin m, ENNReal.ofReal (w i) * T i) ≠ ⊤) :
    (∑ i : Fin m, ENNReal.ofReal (w i) * T i).toReal = ∑ i : Fin m, w i * (T i).toReal := by
  have hroute := (meanSum_ne_top_iff hw T).mp hfin
  rw [ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nonneg_of_mem_simplex hw i)]
  · intro i _; exact if hi : w i = 0 then by simp [hi]
      else ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hroute i hi)

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- Hat-population route travel time vector `\widehat T(θ)`. -/
noncomputable def hatTravelTime (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nHat) : ℝ≥0∞ :=
  ∑ h : Fin N, ENNReal.ofReal (net.hatIncidence h i) *
    costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h)

/-- Definitional unfolding of `TrafficNetwork.hatTravelTime`. -/
theorem hatTravelTime_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.hatTravelTime costs θ = fun i ↦
    ∑ h : Fin N, ENNReal.ofReal (net.hatIncidence h i) *
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) := rfl

/-- Coordinatewise evaluation of `TrafficNetwork.hatTravelTime`. -/
@[simp, grind =]
theorem hatTravelTime_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nHat) : net.hatTravelTime costs θ i =
    ∑ h : Fin N, ENNReal.ofReal (net.hatIncidence h i) *
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) := rfl

/-- `hatTravelTime` sums the road costs over `(net.hatRoutes i).roads.toFinset`. -/
theorem hatTravelTime_eq_sum_toFinset (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nHat) :
    net.hatTravelTime costs θ i = ∑ h ∈ (net.hatRoutes i).roads.toFinset,
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) :=
  routeSum_eq_sum_toFinset _ _ (fun h ↦ net.hatIncidence_apply h i) _

/-- A hat route travel time is finite iff every road on that route has finite hat cost. -/
theorem hatTravelTime_ne_top_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nHat) : net.hatTravelTime costs θ i ≠ ⊤ ↔
    ∀ h ∈ (net.hatRoutes i).roads,
      costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤ := by
  rw [hatTravelTime_eq_sum_toFinset, ENNReal.sum_ne_top]; simp only [List.mem_toFinset]

/-- Real value of `hatTravelTime` as the incidence-weighted sum over all roads when finite. -/
theorem hatTravelTime_toReal_eq_sum (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} {i : Fin nHat}
    (hfin : net.hatTravelTime costs θ i ≠ ⊤) : (net.hatTravelTime costs θ i).toReal =
    ∑ h : Fin N, net.hatIncidence h i *
      (costs.hat h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h)).toReal :=
  routeSum_toReal_eq_sum _ _ (fun h ↦ net.hatIncidence_apply h i) _
    (by rwa [← net.hatTravelTime_eq_sum_toFinset costs θ i])

/-- Continuity of `hatTravelTime` on `simplex nHat ×ˢ simplex nCheck` under continuous costs. -/
theorem continuousOn_hatTravelTime (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcont : IsContinuousRoadCostPair costs) (i : Fin nHat) :
    ContinuousOn (fun θ ↦ net.hatTravelTime costs θ i) (simplex nHat ×ˢ simplex nCheck) :=
  (continuousOn_finset_sum' _ fun h _ ↦ (hcont h).1.comp (continuousOn_roadLoad net h)
    (fun _ hθ ↦ net.roadLoad_mem_unitSquare hθ h)).congr
    fun _ _ ↦ net.hatTravelTime_eq_sum_toFinset costs _ i

/-- Check-population route travel time vector `\widecheck T(θ)`. -/
noncomputable def checkTravelTime (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nCheck) : ℝ≥0∞ :=
  ∑ h : Fin N, ENNReal.ofReal (net.checkIncidence h i) *
    costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h)

/-- Definitional unfolding of `TrafficNetwork.checkTravelTime`. -/
theorem checkTravelTime_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.checkTravelTime costs θ = fun i ↦
    ∑ h : Fin N, ENNReal.ofReal (net.checkIncidence h i) *
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) := rfl

/-- Coordinatewise evaluation of `TrafficNetwork.checkTravelTime`. -/
@[simp, grind =]
theorem checkTravelTime_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nCheck) : net.checkTravelTime costs θ i =
    ∑ h : Fin N, ENNReal.ofReal (net.checkIncidence h i) *
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) := rfl

/-- `checkTravelTime` sums the road costs over `(net.checkRoutes i).roads.toFinset`. -/
theorem checkTravelTime_eq_sum_toFinset (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nCheck) :
    net.checkTravelTime costs θ i = ∑ h ∈ (net.checkRoutes i).roads.toFinset,
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) :=
  routeSum_eq_sum_toFinset _ _ (fun h ↦ net.checkIncidence_apply h i) _

/-- A check route travel time is finite iff every road on that route has finite check cost. -/
theorem checkTravelTime_ne_top_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) (i : Fin nCheck) : net.checkTravelTime costs θ i ≠ ⊤ ↔
    ∀ h ∈ (net.checkRoutes i).roads,
      costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h) ≠ ⊤ := by
  rw [checkTravelTime_eq_sum_toFinset, ENNReal.sum_ne_top]; simp only [List.mem_toFinset]

/-- Real value of `checkTravelTime` as the incidence-weighted sum over all roads when finite. -/
theorem checkTravelTime_toReal_eq_sum (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} {i : Fin nCheck}
    (hfin : net.checkTravelTime costs θ i ≠ ⊤) : (net.checkTravelTime costs θ i).toReal =
    ∑ h : Fin N, net.checkIncidence h i *
      (costs.check h ((net.hatIncidence *ᵥ θ.1) h, (net.checkIncidence *ᵥ θ.2) h)).toReal :=
  routeSum_toReal_eq_sum _ _ (fun h ↦ net.checkIncidence_apply h i) _
    (by rwa [← net.checkTravelTime_eq_sum_toFinset costs θ i])

/-- Continuity of `checkTravelTime` on `simplex nHat ×ˢ simplex nCheck` under continuous costs. -/
theorem continuousOn_checkTravelTime (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcont : IsContinuousRoadCostPair costs) (i : Fin nCheck) :
    ContinuousOn (fun θ ↦ net.checkTravelTime costs θ i) (simplex nHat ×ˢ simplex nCheck) :=
  (continuousOn_finset_sum' _ fun h _ ↦ (hcont h).2.comp (continuousOn_roadLoad net h)
    (fun _ hθ ↦ net.roadLoad_mem_unitSquare hθ h)).congr
    fun _ _ ↦ net.checkTravelTime_eq_sum_toFinset costs _ i

/-- Mean hat route travel time `\widehat T_M(θ)`. -/
noncomputable def hatMeanTravelTime (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : ℝ≥0∞ :=
  ∑ i : Fin nHat, ENNReal.ofReal (θ.1 i) * net.hatTravelTime costs θ i

/-- Definitional unfolding of `TrafficNetwork.hatMeanTravelTime`. -/
theorem hatMeanTravelTime_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.hatMeanTravelTime costs θ =
    ∑ i : Fin nHat, ENNReal.ofReal (θ.1 i) * net.hatTravelTime costs θ i := rfl

/-- Evaluation of `TrafficNetwork.hatMeanTravelTime`. -/
@[simp, grind =]
theorem hatMeanTravelTime_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.hatMeanTravelTime costs θ =
    ∑ i : Fin nHat, ENNReal.ofReal (θ.1 i) * net.hatTravelTime costs θ i := rfl

/-- For `θ.1 ∈ simplex nHat`, `hatMeanTravelTime` is finite iff positive-weight routes are. -/
theorem hatMeanTravelTime_ne_top_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.1 ∈ simplex nHat) :
    net.hatMeanTravelTime costs θ ≠ ⊤ ↔
      ∀ i : Fin nHat, θ.1 i ≠ 0 → net.hatTravelTime costs θ i ≠ ⊤ :=
  meanSum_ne_top_iff hθ (net.hatTravelTime costs θ)

/-- If all nonzero-weight hat routes share travel time `c`, `hatMeanTravelTime` equals `c`. -/
theorem hatMeanTravelTime_eq_of_forall_eq (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.1 ∈ simplex nHat)
    {c : ℝ≥0∞} (hc : ∀ i : Fin nHat, θ.1 i ≠ 0 → net.hatTravelTime costs θ i = c) :
    net.hatMeanTravelTime costs θ = c :=
  meanSum_eq_of_forall_eq hθ (net.hatTravelTime costs θ) hc

/-- Real value of `hatMeanTravelTime` when finite on `θ.1 ∈ simplex nHat`. -/
theorem hatMeanTravelTime_toReal_eq_sum (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.1 ∈ simplex nHat)
    (hfin : net.hatMeanTravelTime costs θ ≠ ⊤) : (net.hatMeanTravelTime costs θ).toReal =
    ∑ i : Fin nHat, θ.1 i * (net.hatTravelTime costs θ i).toReal :=
  meanSum_toReal_eq_sum hθ (net.hatTravelTime costs θ) hfin

/-- Mean check route travel time `\widecheck T_M(θ)`. -/
noncomputable def checkMeanTravelTime (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : ℝ≥0∞ :=
  ∑ i : Fin nCheck, ENNReal.ofReal (θ.2 i) * net.checkTravelTime costs θ i

/-- Definitional unfolding of `TrafficNetwork.checkMeanTravelTime`. -/
theorem checkMeanTravelTime_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.checkMeanTravelTime costs θ =
    ∑ i : Fin nCheck, ENNReal.ofReal (θ.2 i) * net.checkTravelTime costs θ i := rfl

/-- Evaluation of `TrafficNetwork.checkMeanTravelTime`. -/
@[simp, grind =]
theorem checkMeanTravelTime_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.checkMeanTravelTime costs θ =
    ∑ i : Fin nCheck, ENNReal.ofReal (θ.2 i) * net.checkTravelTime costs θ i := rfl

/-- For `θ.2 ∈ simplex nCheck`, `checkMeanTravelTime` is finite iff positive-weight routes are. -/
theorem checkMeanTravelTime_ne_top_iff (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.2 ∈ simplex nCheck) :
    net.checkMeanTravelTime costs θ ≠ ⊤ ↔
      ∀ i : Fin nCheck, θ.2 i ≠ 0 → net.checkTravelTime costs θ i ≠ ⊤ :=
  meanSum_ne_top_iff hθ (net.checkTravelTime costs θ)

/-- If all nonzero-weight check routes share travel time `c`, `checkMeanTravelTime` equals `c`. -/
theorem checkMeanTravelTime_eq_of_forall_eq (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.2 ∈ simplex nCheck)
    {c : ℝ≥0∞} (hc : ∀ i : Fin nCheck, θ.2 i ≠ 0 → net.checkTravelTime costs θ i = c) :
    net.checkMeanTravelTime costs θ = c :=
  meanSum_eq_of_forall_eq hθ (net.checkTravelTime costs θ) hc

/-- Real value of `checkMeanTravelTime` when finite on `θ.2 ∈ simplex nCheck`. -/
theorem checkMeanTravelTime_toReal_eq_sum (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ.2 ∈ simplex nCheck)
    (hfin : net.checkMeanTravelTime costs θ ≠ ⊤) : (net.checkMeanTravelTime costs θ).toReal =
    ∑ i : Fin nCheck, θ.2 i * (net.checkTravelTime costs θ i).toReal :=
  meanSum_toReal_eq_sum hθ (net.checkTravelTime costs θ) hfin

end TrafficNetwork

end TravelTimes

/-! ### 5. Equilibrium States, Nash Equilibria, and `ε`-Nash Equilibria -/

section Equilibria

private lemma eq_mean_of_forall_le {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m)
    (T : Fin m → ℝ≥0∞) (hT : ∀ i : Fin m, (∑ j : Fin m, ENNReal.ofReal (w j) * T j) ≤ T i) :
    ∀ i : Fin m, w i ≠ 0 → T i = ∑ j : Fin m, ENNReal.ofReal (w j) * T j := by
  set M : ℝ≥0∞ := ∑ j : Fin m, ENNReal.ofReal (w j) * T j
  by_cases htop : M = ⊤
  · intro i _; exact (top_unique (htop ▸ hT i)).trans htop.symm
  · have hroute := (meanSum_ne_top_iff hw T).mp htop
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * ((T i).toReal - M.toReal) := fun i _ ↦ by
      by_cases hi : w i = 0; · simp [hi]
      · exact mul_nonneg (nonneg_of_mem_simplex hw i)
          (sub_nonneg.mpr (ENNReal.toReal_mono (hroute i hi) (hT i)))
    have hsum0 : ∑ i : Fin m, w i * ((T i).toReal - M.toReal) = 0 := by
      calc ∑ i : Fin m, w i * ((T i).toReal - M.toReal)
          = (∑ i : Fin m, w i * (T i).toReal) - (∑ i : Fin m, w i) * M.toReal := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [← meanSum_toReal_eq_sum hw T htop, sum_eq_one_of_mem_simplex hw]; ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0; intro i hi
    exact (ENNReal.toReal_eq_toReal_iff' (hroute i hi) htop).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left hi))

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- Equilibrium state: `θ ∈ S^{\widehat n} × S^{\widecheck n}` such that all relevant route travel
times of each population coincide. -/
def IsEquilibriumState (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : Prop :=
  θ ∈ simplex nHat ×ˢ simplex nCheck ∧
    (∀ i j, θ.1 i ≠ 0 → θ.1 j ≠ 0 → net.hatTravelTime costs θ i = net.hatTravelTime costs θ j) ∧
    (∀ i j, θ.2 i ≠ 0 → θ.2 j ≠ 0 → net.checkTravelTime costs θ i = net.checkTravelTime costs θ j)

/-- Definitional unfolding of `TrafficNetwork.IsEquilibriumState`. -/
theorem isEquilibriumState_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsEquilibriumState costs θ =
    (θ ∈ simplex nHat ×ˢ simplex nCheck ∧
      (∀ i j, θ.1 i ≠ 0 → θ.1 j ≠ 0 → net.hatTravelTime costs θ i = net.hatTravelTime costs θ j) ∧
      (∀ i j, θ.2 i ≠ 0 → θ.2 j ≠ 0 →
        net.checkTravelTime costs θ i = net.checkTravelTime costs θ j)) := rfl

/-- Equivalence characterization of `TrafficNetwork.IsEquilibriumState`. -/
@[simp, grind =]
theorem isEquilibriumState_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsEquilibriumState costs θ ↔
    θ ∈ simplex nHat ×ˢ simplex nCheck ∧
      (∀ i j, θ.1 i ≠ 0 → θ.1 j ≠ 0 → net.hatTravelTime costs θ i = net.hatTravelTime costs θ j) ∧
      (∀ i j, θ.2 i ≠ 0 → θ.2 j ≠ 0 →
        net.checkTravelTime costs θ i = net.checkTravelTime costs θ j) := Iff.rfl

/-- An equilibrium state lies in `simplex nHat ×ˢ simplex nCheck`. -/
theorem IsEquilibriumState.mem_prod {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : net.IsEquilibriumState costs θ) :
    θ ∈ simplex nHat ×ˢ simplex nCheck := hθ.1

/-- First component of an equilibrium state lies in `simplex nHat`. -/
theorem IsEquilibriumState.hat_mem_simplex {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsEquilibriumState costs θ) : θ.1 ∈ simplex nHat := hθ.1.1

/-- Second component of an equilibrium state lies in `simplex nCheck`. -/
theorem IsEquilibriumState.check_mem_simplex {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsEquilibriumState costs θ) : θ.2 ∈ simplex nCheck := hθ.1.2

/-- Every pair of extreme points of `simplex nHat` and `simplex nCheck` is an equilibrium
state. -/
theorem IsEquilibriumState.of_mem_extremePoints (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h₁ : θ.1 ∈ (simplex nHat).extremePoints ℝ) (h₂ : θ.2 ∈ (simplex nCheck).extremePoints ℝ) :
    net.IsEquilibriumState costs θ := by
  obtain ⟨i₀, hi₀⟩ := mem_extremePoints_simplex_iff.mp h₁
  obtain ⟨j₀, hj₀⟩ := mem_extremePoints_simplex_iff.mp h₂
  have hu : ∀ {m : ℕ} {w : Fin m → ℝ} {k₀ k : Fin m}, w = Pi.single k₀ 1 → w k ≠ 0 → k = k₀ :=
    fun hw hk ↦ by_contra fun hne ↦ hk (by simp [hw, hne])
  exact ⟨⟨h₁.1, h₂.1⟩, fun _ _ hi hj ↦ by rw [hu hi₀ hi, hu hi₀ hj],
    fun _ _ hi hj ↦ by rw [hu hj₀ hi, hu hj₀ hj]⟩

/-- At an equilibrium state, every relevant hat route travel time equals `hatMeanTravelTime`. -/
theorem IsEquilibriumState.hatTravelTime_eq_hatMeanTravelTime
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : net.IsEquilibriumState costs θ) {i : Fin nHat}
    (hi : θ.1 i ≠ 0) : net.hatTravelTime costs θ i = net.hatMeanTravelTime costs θ :=
  (net.hatMeanTravelTime_eq_of_forall_eq costs hθ.hat_mem_simplex fun _ hj ↦ hθ.2.1 _ i hj hi).symm

/-- At an equilibrium state, every relevant check route travel time equals `checkMeanTravelTime`. -/
theorem IsEquilibriumState.checkTravelTime_eq_checkMeanTravelTime
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : net.IsEquilibriumState costs θ) {i : Fin nCheck}
    (hi : θ.2 i ≠ 0) : net.checkTravelTime costs θ i = net.checkMeanTravelTime costs θ :=
  (net.checkMeanTravelTime_eq_of_forall_eq costs hθ.check_mem_simplex
    fun _ hj ↦ hθ.2.2 _ i hj hi).symm

/-- Nash equilibrium: an equilibrium state in which every unused route has travel time at least
that population's mean travel time. -/
def IsNashEquilibrium (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : Prop :=
  net.IsEquilibriumState costs θ ∧
    (∀ i, θ.1 i = 0 → net.hatMeanTravelTime costs θ ≤ net.hatTravelTime costs θ i) ∧
    (∀ i, θ.2 i = 0 → net.checkMeanTravelTime costs θ ≤ net.checkTravelTime costs θ i)

/-- Definitional unfolding of `TrafficNetwork.IsNashEquilibrium`. -/
theorem isNashEquilibrium_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsNashEquilibrium costs θ =
    (net.IsEquilibriumState costs θ ∧
      (∀ i, θ.1 i = 0 → net.hatMeanTravelTime costs θ ≤ net.hatTravelTime costs θ i) ∧
      (∀ i, θ.2 i = 0 → net.checkMeanTravelTime costs θ ≤ net.checkTravelTime costs θ i)) := rfl

/-- Equivalence characterization of `TrafficNetwork.IsNashEquilibrium`. -/
@[simp, grind =]
theorem isNashEquilibrium_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsNashEquilibrium costs θ ↔
    net.IsEquilibriumState costs θ ∧
      (∀ i, θ.1 i = 0 → net.hatMeanTravelTime costs θ ≤ net.hatTravelTime costs θ i) ∧
      (∀ i, θ.2 i = 0 → net.checkMeanTravelTime costs θ ≤ net.checkTravelTime costs θ i) :=
  Iff.rfl

/-- Every Nash equilibrium is an equilibrium state. -/
theorem IsNashEquilibrium.isEquilibriumState {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) : net.IsEquilibriumState costs θ := hθ.1

/-- At a Nash equilibrium, `hatMeanTravelTime` bounds every hat route travel time from below. -/
theorem IsNashEquilibrium.hatMeanTravelTime_le {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) (i : Fin nHat) :
    net.hatMeanTravelTime costs θ ≤ net.hatTravelTime costs θ i :=
  if hi : θ.1 i = 0 then hθ.2.1 i hi
  else (hθ.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime hi).ge

/-- At a Nash equilibrium, `checkMeanTravelTime` bounds every check route travel time from
below. -/
theorem IsNashEquilibrium.checkMeanTravelTime_le {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) (i : Fin nCheck) :
    net.checkMeanTravelTime costs θ ≤ net.checkTravelTime costs θ i :=
  if hi : θ.2 i = 0 then hθ.2.2 i hi
  else (hθ.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime hi).ge

/-- Characterization of Nash equilibria via mean travel time lower bounds across all routes. -/
theorem isNashEquilibrium_iff_forall_le (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.IsNashEquilibrium costs θ ↔ θ ∈ simplex nHat ×ˢ simplex nCheck ∧
      (∀ i : Fin nHat, net.hatMeanTravelTime costs θ ≤ net.hatTravelTime costs θ i) ∧
      (∀ i : Fin nCheck, net.checkMeanTravelTime costs θ ≤ net.checkTravelTime costs θ i) := by
  refine ⟨fun hθ ↦ ⟨hθ.1.mem_prod, hθ.hatMeanTravelTime_le, hθ.checkMeanTravelTime_le⟩,
    fun ⟨hθ, hh, hc⟩ ↦ ?_⟩
  have hh' := eq_mean_of_forall_le hθ.1 (net.hatTravelTime costs θ) hh
  have hc' := eq_mean_of_forall_le hθ.2 (net.checkTravelTime costs θ) hc
  exact ⟨⟨hθ, fun _ _ hi hj ↦ (hh' _ hi).trans (hh' _ hj).symm,
    fun _ _ hi hj ↦ (hc' _ hi).trans (hc' _ hj).symm⟩, fun i _ ↦ hh i, fun i _ ↦ hc i⟩

/-- `ε`-Nash equilibrium: an equilibrium state stable under sufficiently small positive route
shifts `ε ∈ Set.Ioc 0 εBar`. -/
def IsEpsNashEquilibrium (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : Prop :=
  net.IsEquilibriumState costs θ ∧ ∃ εBar : ℝ, 0 < εBar ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) εBar,
    (∀ i j : Fin nHat, θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat →
      net.hatTravelTime costs θ i ≤
        net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j) ∧
    (∀ i j : Fin nCheck, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck →
      net.checkTravelTime costs θ i ≤
        net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j)

/-- Definitional unfolding of `TrafficNetwork.IsEpsNashEquilibrium`. -/
theorem isEpsNashEquilibrium_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsEpsNashEquilibrium costs θ =
    (net.IsEquilibriumState costs θ ∧ ∃ εBar : ℝ, 0 < εBar ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) εBar,
      (∀ i j, θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat →
        net.hatTravelTime costs θ i ≤
          net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j) ∧
      (∀ i j, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck →
        net.checkTravelTime costs θ i ≤
          net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j)) := rfl

/-- Equivalence characterization of `TrafficNetwork.IsEpsNashEquilibrium`. -/
@[simp, grind =]
theorem isEpsNashEquilibrium_iff (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) : net.IsEpsNashEquilibrium costs θ ↔
    net.IsEquilibriumState costs θ ∧ ∃ εBar : ℝ, 0 < εBar ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) εBar,
      (∀ i j, θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat →
        net.hatTravelTime costs θ i ≤
          net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j) ∧
      (∀ i j, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck →
        net.checkTravelTime costs θ i ≤
          net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j) :=
  Iff.rfl

/-- Every `ε`-Nash equilibrium is an equilibrium state. -/
theorem IsEpsNashEquilibrium.isEquilibriumState {net : TrafficNetwork J N nHat nCheck}
    {costs : RoadCostPair N} {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsEpsNashEquilibrium costs θ) : net.IsEquilibriumState costs θ := hθ.1

end TrafficNetwork

end Equilibria

end Papers.arxiv_2411_12416
