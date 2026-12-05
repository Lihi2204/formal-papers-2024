module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Bounded
public import Papers.arxiv_2405_01424.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Active-Interval Endpoints, Domain Convexity, Coercivity, and Continuity of the Mass Map

Nearest-neighbor endpoint and interval-length formulas on the effective domain `𝔾`, openness,
convexity, and nonemptiness of `𝔾`, maximal-coordinate and nonnegative-orthant coercivity of the
bubble mass map `F`, openness of empty-bubble configuration sets `𝓒_I`, and global continuity of
`F : ℝ^n → ℝ^n` for the static first-order mean field game with discrete initial data of
P. Jameson Graber and Brady Zimmerman (*A Model Problem for First Order Mean Field Games with
Discrete Initial Data*, `arXiv:2405.01424v2`, Involve 19 (2026), 121–143), proved under standard
Lean axioms.

1. **Pairwise parabola-intersection characterization and nearest-neighbor endpoint formulas**:
   `mem_bubbleSet_iff_parabolaIntersection`, `parabolaIntersection_succ_le_of_lt`,
   `le_parabolaIntersection_pred_of_lt`, `bubbleLeft_eq_bubbleLeftFormula`,
   `bubbleRight_eq_bubbleRightFormula`, continuity of the algebraic endpoint/length formulas,
   piecewise boundary parabola identities, and neighbor-touching characterizations including
   `bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight`.
2. **Effective-domain length characterization, openness, concavity, convexity, and nonemptiness**:
   `bubbleLength_eq_bubbleLengthFormula`, `mem_bubbleDomain_iff_bubbleLengthFormula_pos`,
   `isOpen_bubbleDomain`, `concaveOn_bubbleLengthFormula`, `convex_bubbleDomain`, and
   `bubbleDomain_nonempty`.
3. **Coercivity of the bubble mass map**:
   `exists_pos_lt_one_le_bubbleMass_of_max` and `tendsto_inner_bubbleMassMap_div_norm_atTop` on
   the nonnegative orthant.
4. **Empty-bubble configuration sets and global continuity of `F`**:
   `emptyBubbleConfigSet`, `isOpen_emptyBubbleConfigSet`, `continuous_bubbleMass_of_injective`,
   `continuous_bubbleMassMap_of_injective`, and `continuous_bubbleMassMap`.

## Main declarations

- `Papers.«arxiv-2405.01424».mem_bubbleSet_iff_parabolaIntersection`,
  `Papers.«arxiv-2405.01424».parabolaIntersection_succ_le_of_lt`,
  `Papers.«arxiv-2405.01424».le_parabolaIntersection_pred_of_lt`,
  `Papers.«arxiv-2405.01424».bubbleLeft_eq_bubbleLeftFormula`,
  `Papers.«arxiv-2405.01424».bubbleRight_eq_bubbleRightFormula`.
- `Papers.«arxiv-2405.01424».continuous_parabolaIntersection`,
  `Papers.«arxiv-2405.01424».continuous_bubbleLeftFormula`,
  `Papers.«arxiv-2405.01424».continuous_bubbleRightFormula`,
  `Papers.«arxiv-2405.01424».continuous_bubbleLengthFormula`,
  `Papers.«arxiv-2405.01424».continuousOn_bubbleLeft`,
  `Papers.«arxiv-2405.01424».continuousOn_bubbleRight`,
  `Papers.«arxiv-2405.01424».continuousOn_bubbleLength`.
- `Papers.«arxiv-2405.01424».bubbleParabola_bubbleLeft_nonneg`,
  `Papers.«arxiv-2405.01424».bubbleParabola_bubbleRight_nonneg`,
  `Papers.«arxiv-2405.01424».bubbleParabola_bubbleLeft_eq_zero_of_eq_zero`,
  `Papers.«arxiv-2405.01424».bubbleParabola_bubbleRight_eq_zero_of_not_lt`,
  `Papers.«arxiv-2405.01424».bubbleLeft_eq_parabolaIntersection_of_pos`,
  `Papers.«arxiv-2405.01424».bubbleLeft_eq_sub_sqrt_of_eq_zero`,
  `Papers.«arxiv-2405.01424».bubbleRight_eq_parabolaIntersection_of_pos`,
  `Papers.«arxiv-2405.01424».bubbleRight_eq_add_sqrt_of_eq_zero`,
  `Papers.«arxiv-2405.01424».bubbleRight_pred_le_bubbleLeft`,
  `Papers.«arxiv-2405.01424».bubbleRight_pred_eq_bubbleLeft_iff`,
  `Papers.«arxiv-2405.01424».bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight`.
- `Papers.«arxiv-2405.01424».bubbleLength_eq_bubbleLengthFormula`,
  `Papers.«arxiv-2405.01424».mem_bubbleDomain_iff_bubbleLengthFormula_pos`,
  `Papers.«arxiv-2405.01424».isOpen_bubbleDomain`,
  `Papers.«arxiv-2405.01424».concaveOn_bubbleLengthFormula`,
  `Papers.«arxiv-2405.01424».convex_bubbleDomain`,
  `Papers.«arxiv-2405.01424».bubbleDomain_nonempty`.
- `Papers.«arxiv-2405.01424».exists_pos_lt_one_le_bubbleMass_of_max`,
  `Papers.«arxiv-2405.01424».tendsto_inner_bubbleMassMap_div_norm_atTop`.
- `Papers.«arxiv-2405.01424».emptyBubbleConfigSet`,
  `Papers.«arxiv-2405.01424».isOpen_emptyBubbleConfigSet`,
  `Papers.«arxiv-2405.01424».continuous_bubbleMass_of_injective`,
  `Papers.«arxiv-2405.01424».continuous_bubbleMassMap_of_injective`,
  `Papers.«arxiv-2405.01424».continuous_bubbleMassMap`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`):
  - Section 3.1 (lines 360–402, Lemma 3.5 `\label{lem:alphajformula}`, `\label{eq:alphajbetaj}`):
    `mem_bubbleSet_iff_parabolaIntersection`, `parabolaIntersection_succ_le_of_lt`,
    `le_parabolaIntersection_pred_of_lt`, `bubbleLeft_eq_bubbleLeftFormula`,
    `bubbleRight_eq_bubbleRightFormula`, `continuousOn_bubbleLeft`, `continuousOn_bubbleRight`,
    `bubbleLeft_eq_parabolaIntersection_of_pos`, `bubbleLeft_eq_sub_sqrt_of_eq_zero`,
    `bubbleRight_eq_parabolaIntersection_of_pos`, `bubbleRight_eq_add_sqrt_of_eq_zero`,
    `bubbleRight_pred_le_bubbleLeft`, `bubbleRight_pred_eq_bubbleLeft_iff`,
    `bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight`.
  - Section 3.1 (lines 421–455, Corollary 3.6 `\label{cor:length of Ej}` and Lemma 3.7):
    `bubbleLength_eq_bubbleLengthFormula`, `mem_bubbleDomain_iff_bubbleLengthFormula_pos`,
    `isOpen_bubbleDomain`, `concaveOn_bubbleLengthFormula`, `convex_bubbleDomain`,
    `bubbleDomain_nonempty`.
  - Section 3.3 (lines 552–627, Lemma 3.13 `\label{lem:coercive}` and coercivity on
    `ℝ^n_{\geq 0}`): `exists_pos_lt_one_le_bubbleMass_of_max`,
    `tendsto_inner_bubbleMassMap_div_norm_atTop`.
  - Section 3.4 (lines 628–670, Lemma 3.14 `\label{lem:CIopen}` and Theorem 3.15):
    `emptyBubbleConfigSet`, `isOpen_emptyBubbleConfigSet`,
    `continuous_bubbleMass_of_injective`, `continuous_bubbleMassMap_of_injective`,
    `continuous_bubbleMassMap`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_01424

variable {n : ℕ}

/-! ### 1. Pairwise parabola-intersection characterization of active bubble sets -/

/-- When `x j < x i`, `bubbleParabola x C i y ≤ bubbleParabola x C j y` iff `y ≤ γ_{ji}`. -/
theorem bubbleParabola_ge_iff_of_lt {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n)) {j i : Fin n}
    (h : x j < x i) {y : ℝ} :
    bubbleParabola x C i y ≤ bubbleParabola x C j y ↔ y ≤ parabolaIntersection x C j i := by
  rw [← not_lt, bubbleParabola_lt_iff_of_lt C h, not_lt]

/-- Under `StrictMono x`, `y ∈ bubbleSet x C j` iff `0 ≤ C j`, `y ∈ [x j - √(C j), x j + √(C j)]`,
`γ_{ij} ≤ y` for all `i < j`, and `y ≤ γ_{ji}` for all `j < i`. -/
theorem mem_bubbleSet_iff_parabolaIntersection {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} {j : Fin n} {y : ℝ} :
    y ∈ bubbleSet x C j ↔
      0 ≤ C j ∧ y ∈ Set.Icc (x j - √(C j)) (x j + √(C j)) ∧
        (∀ i, i < j → parabolaIntersection x C i j ≤ y) ∧
        (∀ i, j < i → y ≤ parabolaIntersection x C j i) := by
  rw [mem_bubbleSet_iff_le]
  constructor
  · rintro ⟨hpar, hall⟩
    have hCj : 0 ≤ C j := by
      rw [bubbleParabola_apply] at hpar
      linarith [sq_nonneg (y - x j)]
    have hIcc : y ∈ Set.Icc (x j - √(C j)) (x j + √(C j)) :=
      bubbleSet_subset_Icc x C j (mem_bubbleSet_iff_le.mpr ⟨hpar, hall⟩)
    refine ⟨hCj, hIcc, fun i hij ↦ ?_, fun i hji ↦ ?_⟩
    · exact (bubbleParabola_le_iff_of_lt C (hx hij)).mp (hall i)
    · exact (bubbleParabola_ge_iff_of_lt C (hx hji)).mp (hall i)
  · rintro ⟨hCj, ⟨hyL, hyR⟩, hL, hR⟩
    have habs : |y - x j| ≤ √(C j) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (y - x j) ^ 2 ≤ C j := by
      have h1 : |y - x j| ^ 2 ≤ √(C j) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hCj] at h1
    refine ⟨by rw [bubbleParabola_apply]; linarith, fun i ↦ ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (bubbleParabola_le_iff_of_lt C (hx hij)).mpr (hL i hij)
    · exact le_rfl
    · exact (bubbleParabola_ge_iff_of_lt C (hx hji)).mpr (hR i hji)

/-- When `StrictMono x`, `(bubbleSet x C j).Nonempty`, and `i < j`,
`γ_{ij} ≤ bubbleLeft x C j`. -/
theorem parabolaIntersection_le_bubbleLeft_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} {i j : Fin n} (hne : (bubbleSet x C j).Nonempty)
    (hi : i < j) : parabolaIntersection x C i j ≤ bubbleLeft x C j :=
  ((mem_bubbleSet_iff_parabolaIntersection hx).mp (bubbleLeft_mem_bubbleSet hne)).2.2.1 i hi

/-- When `StrictMono x`, `(bubbleSet x C j).Nonempty`, and `j < i`, `bubbleRight x C j ≤ γ_{ji}`.
-/
theorem bubbleRight_le_parabolaIntersection_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} {j i : Fin n} (hne : (bubbleSet x C j).Nonempty)
    (hi : j < i) : bubbleRight x C j ≤ parabolaIntersection x C j i :=
  ((mem_bubbleSet_iff_parabolaIntersection hx).mp (bubbleRight_mem_bubbleSet hne)).2.2.2 i hi

/-! ### 2. Nearest-neighbor endpoint formulas, continuity, and boundary identities -/

/-- For `C ∈ bubbleDomain x`, `j.1 + 1 < n`, and `j < i`, the nearest right-neighbor intersection
minimizes `γ_{ji}`: `parabolaIntersection x C j ⟨j.1 + 1, hj⟩ ≤ parabolaIntersection x C j i`. -/
theorem parabolaIntersection_succ_le_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j i : Fin n}
    (hj : j.1 + 1 < n) (hi : j < i) :
    parabolaIntersection x C j ⟨j.1 + 1, hj⟩ ≤ parabolaIntersection x C j i := by
  let j' : Fin n := ⟨j.1 + 1, hj⟩
  have hle_idx : j'.1 ≤ i.1 := Nat.succ_le_of_lt hi
  rcases eq_or_lt_of_le hle_idx with heq | hlt
  · have hij' : i = j' := Fin.ext heq.symm
    rw [hij']
  · have hj'_lt_i : j' < i := hlt
    have hj_lt_j' : j < j' := Nat.lt_succ_self j.1
    by_contra hgt
    push Not at hgt
    obtain ⟨y, hy⟩ := nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j')
    have hy_ge : parabolaIntersection x C j j' ≤ y :=
      ((mem_bubbleSet_iff_parabolaIntersection hx).mp hy).2.2.1 j hj_lt_j'
    set z := parabolaIntersection x C j j'
    have hfj_lt_fi : bubbleParabola x C j z < bubbleParabola x C i z :=
      (bubbleParabola_lt_iff_of_lt C (hx hi)).mpr hgt
    have hfj_eq_fj' : bubbleParabola x C j z = bubbleParabola x C j' z :=
      bubbleParabola_eq_at_parabolaIntersection C (hx hj_lt_j').ne
    have hfj'_lt_fi_z : 0 < bubbleParabola x C i z - bubbleParabola x C j' z := by
      linarith
    have hdiff_mono :
        bubbleParabola x C i z - bubbleParabola x C j' z ≤
          bubbleParabola x C i y - bubbleParabola x C j' y := by
      rw [bubbleParabola_sub_bubbleParabola x C i j' z,
        bubbleParabola_sub_bubbleParabola x C i j' y]
      have hx_pos : 0 < x i - x j' := sub_pos.mpr (hx hj'_lt_i)
      nlinarith
    have hy_le : bubbleParabola x C i y ≤ bubbleParabola x C j' y :=
      (mem_bubbleSet_iff_le.mp hy).2 i
    linarith

/-- For `C ∈ bubbleDomain x`, `0 < j.1`, and `i < j`, the nearest left-neighbor intersection
maximizes `γ_{ij}`:
`parabolaIntersection x C i j ≤ parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j`. -/
theorem le_parabolaIntersection_pred_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {i j : Fin n}
    (hj : 0 < j.1) (hi : i < j) :
    parabolaIntersection x C i j ≤ parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j := by
  let j' : Fin n := ⟨j.1 - 1, by omega⟩
  have hle_idx : i.1 ≤ j'.1 := Nat.le_sub_one_of_lt hi
  rcases eq_or_lt_of_le hle_idx with heq | hlt
  · have hij' : i = j' := Fin.ext heq
    rw [hij']
  · have hi_lt_j' : i < j' := hlt
    have hj'_lt_j : j' < j := by change j.1 - 1 < j.1; omega
    by_contra hlt_int
    push Not at hlt_int
    obtain ⟨y, hy⟩ := nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j')
    have hy_le_z : y ≤ parabolaIntersection x C j' j :=
      ((mem_bubbleSet_iff_parabolaIntersection hx).mp hy).2.2.2 j hj'_lt_j
    set z := parabolaIntersection x C j' j
    have hfj_lt_fi : bubbleParabola x C j z < bubbleParabola x C i z :=
      (bubbleParabola_gt_iff_of_lt C (hx hi)).mpr hlt_int
    have hfj'_eq_fj : bubbleParabola x C j' z = bubbleParabola x C j z :=
      bubbleParabola_eq_at_parabolaIntersection C (hx hj'_lt_j).ne
    have hfj'_lt_fi_z : 0 < bubbleParabola x C i z - bubbleParabola x C j' z := by
      linarith
    have hdiff_anti :
        bubbleParabola x C i z - bubbleParabola x C j' z ≤
          bubbleParabola x C i y - bubbleParabola x C j' y := by
      rw [bubbleParabola_sub_bubbleParabola x C i j' z,
        bubbleParabola_sub_bubbleParabola x C i j' y]
      have hx_neg : x i - x j' < 0 := sub_neg.mpr (hx hi_lt_j')
      nlinarith
    have hy_le : bubbleParabola x C i y ≤ bubbleParabola x C j' y :=
      (mem_bubbleSet_iff_le.mp hy).2 i
    linarith

/-- On `bubbleDomain x`, `bubbleSet x C j` coincides with
`Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j)`. -/
theorem bubbleSet_eq_Icc_bubbleFormula {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleSet x C j = Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) := by
  have hCj_nn : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
  ext y
  rw [mem_bubbleSet_iff_parabolaIntersection hx, Set.mem_Icc, Set.mem_Icc]
  have hL_iff :
      (x j - √(C j) ≤ y ∧ ∀ i, i < j → parabolaIntersection x C i j ≤ y) ↔
        bubbleLeftFormula x C j ≤ y := by
    by_cases hj : 0 < j.1
    · rw [bubbleLeftFormula_of_pos x C hj, max_le_iff]
      refine ⟨fun ⟨hsub, hall⟩ ↦
          ⟨hall ⟨j.1 - 1, by omega⟩ (by change j.1 - 1 < j.1; omega), hsub⟩,
        fun ⟨hpred, hsub⟩ ↦ ⟨hsub, fun i hi ↦
          (le_parabolaIntersection_pred_of_lt hx hC hj hi).trans hpred⟩⟩
    · have hj0 : j.1 = 0 := by omega
      rw [bubbleLeftFormula_of_eq_zero x C hj0]
      exact ⟨fun h ↦ h.1,
        fun h ↦ ⟨h, fun i hi ↦ absurd (hj0 ▸ hi : i.1 < 0) (Nat.not_lt_zero _)⟩⟩
  have hR_iff :
      (y ≤ x j + √(C j) ∧ ∀ i, j < i → y ≤ parabolaIntersection x C j i) ↔
        y ≤ bubbleRightFormula x C j := by
    by_cases hj : j.1 + 1 < n
    · rw [bubbleRightFormula_of_lt x C hj, le_min_iff]
      refine ⟨fun ⟨hadd, hall⟩ ↦ ⟨hall ⟨j.1 + 1, hj⟩ (Nat.lt_succ_self j.1), hadd⟩,
        fun ⟨hsucc, hadd⟩ ↦ ⟨hadd, fun i hi ↦
          hsucc.trans (parabolaIntersection_succ_le_of_lt hx hC hj hi)⟩⟩
    · rw [bubbleRightFormula_of_not_lt x C hj]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi ↦ ?_⟩⟩
      exact absurd (Nat.succ_le_of_lt hi |>.trans_lt i.2) hj
  tauto

/-- On `bubbleDomain x`, the left endpoint `bubbleLeft x C j` equals `bubbleLeftFormula x C j`. -/
theorem bubbleLeft_eq_bubbleLeftFormula {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleLeft x C j = bubbleLeftFormula x C j := by
  have hlt := bubbleLeft_lt_bubbleRight_of_mem_bubbleDomain hC j
  have hIcc : Set.Icc (bubbleLeft x C j) (bubbleRight x C j) =
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    (bubbleSet_eq_Icc_of_mem_bubbleDomain hC j).symm.trans
      (bubbleSet_eq_Icc_bubbleFormula hx hC j)
  have hα_mem : bubbleLeft x C j ∈
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    hIcc ▸ ⟨le_rfl, hlt.le⟩
  have hβ_mem : bubbleRight x C j ∈
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    hIcc ▸ ⟨hlt.le, le_rfl⟩
  have hα'_mem : bubbleLeftFormula x C j ∈
      Set.Icc (bubbleLeft x C j) (bubbleRight x C j) :=
    hIcc.symm ▸ ⟨le_rfl, (hα_mem.1.trans hlt.le).trans hβ_mem.2⟩
  exact le_antisymm hα'_mem.1 hα_mem.1

/-- On `bubbleDomain x`, the right endpoint `bubbleRight x C j` equals `bubbleRightFormula x C j`.
-/
theorem bubbleRight_eq_bubbleRightFormula {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleRight x C j = bubbleRightFormula x C j := by
  have hlt := bubbleLeft_lt_bubbleRight_of_mem_bubbleDomain hC j
  have hIcc : Set.Icc (bubbleLeft x C j) (bubbleRight x C j) =
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    (bubbleSet_eq_Icc_of_mem_bubbleDomain hC j).symm.trans
      (bubbleSet_eq_Icc_bubbleFormula hx hC j)
  have hα_mem : bubbleLeft x C j ∈
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    hIcc ▸ ⟨le_rfl, hlt.le⟩
  have hβ_mem : bubbleRight x C j ∈
      Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) :=
    hIcc ▸ ⟨hlt.le, le_rfl⟩
  have hβ'_mem : bubbleRightFormula x C j ∈
      Set.Icc (bubbleLeft x C j) (bubbleRight x C j) :=
    hIcc.symm ▸ ⟨(hα_mem.1.trans hlt.le).trans hβ_mem.2, le_rfl⟩
  exact le_antisymm hβ_mem.2 hβ'_mem.2

/-- Every pairwise intersection coordinate `C ↦ parabolaIntersection x C i j` is continuous. -/
@[fun_prop]
theorem continuous_parabolaIntersection (x : Fin n → ℝ) (i j : Fin n) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ parabolaIntersection x C i j := by
  have hi : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ C i := PiLp.continuous_apply 2 _ i
  have hj : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ C j := PiLp.continuous_apply 2 _ j
  have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ parabolaIntersection x C i j) =
      fun C ↦ (C i - C j) / (2 * (x j - x i)) + (x j + x i) / 2 := by
    ext C; exact parabolaIntersection_def x C i j
  rw [heq]
  exact ((hi.sub hj).div_const _).add continuous_const

/-- The algebraic left-endpoint formula `C ↦ bubbleLeftFormula x C j` is continuous on `ℝ^n`. -/
@[fun_prop]
theorem continuous_bubbleLeftFormula (x : Fin n → ℝ) (j : Fin n) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLeftFormula x C j := by
  have hj_cont : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ C j :=
    PiLp.continuous_apply 2 _ j
  have hrad : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ x j - √(C j) :=
    continuous_const.sub (Real.continuous_sqrt.comp hj_cont)
  by_cases h : 0 < j.1
  · have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLeftFormula x C j) =
        fun C ↦ max (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) (x j - √(C j)) := by
      ext C; exact bubbleLeftFormula_of_pos x C h
    rw [heq]
    exact (continuous_parabolaIntersection x ⟨j.1 - 1, by omega⟩ j).max hrad
  · have hj0 : j.1 = 0 := by omega
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLeftFormula x C j) =
        fun C ↦ x j - √(C j) := by
      ext C; exact bubbleLeftFormula_of_eq_zero x C hj0
    rw [heq]; exact hrad

/-- The algebraic right-endpoint formula `C ↦ bubbleRightFormula x C j` is continuous on `ℝ^n`. -/
@[fun_prop]
theorem continuous_bubbleRightFormula (x : Fin n → ℝ) (j : Fin n) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleRightFormula x C j := by
  have hj_cont : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ C j :=
    PiLp.continuous_apply 2 _ j
  have hrad : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ x j + √(C j) :=
    continuous_const.add (Real.continuous_sqrt.comp hj_cont)
  by_cases h : j.1 + 1 < n
  · have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleRightFormula x C j) =
        fun C ↦ min (parabolaIntersection x C j ⟨j.1 + 1, h⟩) (x j + √(C j)) := by
      ext C; exact bubbleRightFormula_of_lt x C h
    rw [heq]
    exact (continuous_parabolaIntersection x j ⟨j.1 + 1, h⟩).min hrad
  · have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleRightFormula x C j) =
        fun C ↦ x j + √(C j) := by
      ext C; exact bubbleRightFormula_of_not_lt x C h
    rw [heq]; exact hrad

/-- The algebraic length formula `C ↦ bubbleLengthFormula x C j` is continuous on `ℝ^n`. -/
@[fun_prop]
theorem continuous_bubbleLengthFormula (x : Fin n → ℝ) (j : Fin n) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLengthFormula x C j := by
  have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLengthFormula x C j) =
      fun C ↦ bubbleRightFormula x C j - bubbleLeftFormula x C j := by
    ext C; exact bubbleLengthFormula_def x C j
  rw [heq]
  exact (continuous_bubbleRightFormula x j).sub (continuous_bubbleLeftFormula x j)

/-- On `bubbleDomain x`, `C ↦ bubbleLeft x C j` is continuous. -/
theorem continuousOn_bubbleLeft {x : Fin n → ℝ} (hx : StrictMono x) (j : Fin n) :
    ContinuousOn (fun C ↦ bubbleLeft x C j) (bubbleDomain x) :=
  (continuous_bubbleLeftFormula x j).continuousOn.congr fun _ hC ↦
    bubbleLeft_eq_bubbleLeftFormula hx hC j

/-- On `bubbleDomain x`, `C ↦ bubbleRight x C j` is continuous. -/
theorem continuousOn_bubbleRight {x : Fin n → ℝ} (hx : StrictMono x) (j : Fin n) :
    ContinuousOn (fun C ↦ bubbleRight x C j) (bubbleDomain x) :=
  (continuous_bubbleRightFormula x j).continuousOn.congr fun _ hC ↦
    bubbleRight_eq_bubbleRightFormula hx hC j

/-- For `C ∈ bubbleDomain x`, `0 ≤ bubbleParabola x C j (bubbleLeft x C j)`. -/
theorem bubbleParabola_bubbleLeft_nonneg {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) :
    0 ≤ bubbleParabola x C j (bubbleLeft x C j) :=
  (mem_bubbleSet_iff_le.mp
    (bubbleLeft_mem_bubbleSet (nonempty_bubbleSet_of_bubbleMass_pos
      (mem_bubbleDomain_iff.mp hC j)))).1

/-- For `C ∈ bubbleDomain x`, `0 ≤ bubbleParabola x C j (bubbleRight x C j)`. -/
theorem bubbleParabola_bubbleRight_nonneg {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) :
    0 ≤ bubbleParabola x C j (bubbleRight x C j) :=
  (mem_bubbleSet_iff_le.mp
    (bubbleRight_mem_bubbleSet (nonempty_bubbleSet_of_bubbleMass_pos
      (mem_bubbleDomain_iff.mp hC j)))).1

/-- At the leftmost index `j.1 = 0` on `bubbleDomain x`, `bubbleParabola` vanishes at `α_0`. -/
theorem bubbleParabola_bubbleLeft_eq_zero_of_eq_zero {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : j.1 = 0) :
    bubbleParabola x C j (bubbleLeft x C j) = 0 := by
  have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
  rw [bubbleLeft_eq_bubbleLeftFormula hx hC j, bubbleLeftFormula_of_eq_zero x C hj,
    bubbleParabola_apply, show x j - √(C j) - x j = -√(C j) by ring, neg_sq,
    Real.sq_sqrt hCj, sub_self]

/-- At the rightmost index `¬ j.1 + 1 < n` on `bubbleDomain x`, `bubbleParabola` vanishes at
`β_j`. -/
theorem bubbleParabola_bubbleRight_eq_zero_of_not_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n}
    (hj : ¬ j.1 + 1 < n) : bubbleParabola x C j (bubbleRight x C j) = 0 := by
  have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
  rw [bubbleRight_eq_bubbleRightFormula hx hC j, bubbleRightFormula_of_not_lt x C hj,
    bubbleParabola_apply, add_sub_cancel_left, Real.sq_sqrt hCj, sub_self]

/-- On `bubbleDomain x`, if `0 < bubbleParabola x C j (bubbleLeft x C j)`, then `0 < j.1` and
`bubbleLeft x C j = γ_{j-1, j}`. -/
theorem bubbleLeft_eq_parabolaIntersection_of_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n}
    (hpos : 0 < bubbleParabola x C j (bubbleLeft x C j)) :
    ∃ hj : 0 < j.1,
      bubbleLeft x C j =
        parabolaIntersection x C ⟨j.1 - 1, (Nat.sub_lt hj Nat.one_pos).trans j.2⟩ j := by
  have hj : 0 < j.1 := by
    by_contra h0
    have hj0 : j.1 = 0 := by omega
    linarith [bubbleParabola_bubbleLeft_eq_zero_of_eq_zero hx hC hj0]
  refine ⟨hj, ?_⟩
  have hform : bubbleLeft x C j =
      max (parabolaIntersection x C ⟨j.1 - 1, (Nat.sub_lt hj Nat.one_pos).trans j.2⟩ j)
        (x j - √(C j)) :=
    (bubbleLeft_eq_bubbleLeftFormula hx hC j).trans (bubbleLeftFormula_of_pos x C hj)
  rcases max_choice
      (parabolaIntersection x C ⟨j.1 - 1, (Nat.sub_lt hj Nat.one_pos).trans j.2⟩ j)
      (x j - √(C j)) with hmax | hmax
  · exact hform.trans hmax
  · exfalso
    have hα : bubbleLeft x C j = x j - √(C j) := hform.trans hmax
    have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
    have h0 : bubbleParabola x C j (bubbleLeft x C j) = 0 := by
      rw [hα, bubbleParabola_apply, show x j - √(C j) - x j = -√(C j) by ring, neg_sq,
        Real.sq_sqrt hCj, sub_self]
    linarith

/-- On `bubbleDomain x`, if `bubbleParabola x C j (bubbleLeft x C j) = 0`, then
`bubbleLeft x C j = x j - √(C j)`. -/
theorem bubbleLeft_eq_sub_sqrt_of_eq_zero {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) {j : Fin n}
    (h0 : bubbleParabola x C j (bubbleLeft x C j) = 0) :
    bubbleLeft x C j = x j - √(C j) := by
  have hne := nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j)
  have hlt := bubbleLeft_lt_bubbleRight_of_mem_bubbleDomain hC j
  have hβ_le : bubbleRight x C j ≤ x j + √(C j) :=
    (bubbleSet_subset_Icc x C j (bubbleRight_mem_bubbleSet hne)).2
  have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
  rw [bubbleParabola_apply] at h0
  have hfac : (bubbleLeft x C j - (x j - √(C j))) * (bubbleLeft x C j - (x j + √(C j))) = 0 := by
    have hsq : √(C j) ^ 2 = C j := Real.sq_sqrt hCj
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · exfalso; linarith

/-- On `bubbleDomain x`, if `0 < bubbleParabola x C j (bubbleRight x C j)`, then `j.1 + 1 < n`
and `bubbleRight x C j = γ_{j, j+1}`. -/
theorem bubbleRight_eq_parabolaIntersection_of_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n}
    (hpos : 0 < bubbleParabola x C j (bubbleRight x C j)) :
    ∃ hj : j.1 + 1 < n,
      bubbleRight x C j = parabolaIntersection x C j ⟨j.1 + 1, hj⟩ := by
  have hj : j.1 + 1 < n := by
    by_contra hnot
    linarith [bubbleParabola_bubbleRight_eq_zero_of_not_lt hx hC hnot]
  refine ⟨hj, ?_⟩
  have hform : bubbleRight x C j =
      min (parabolaIntersection x C j ⟨j.1 + 1, hj⟩) (x j + √(C j)) :=
    (bubbleRight_eq_bubbleRightFormula hx hC j).trans (bubbleRightFormula_of_lt x C hj)
  rcases min_choice (parabolaIntersection x C j ⟨j.1 + 1, hj⟩) (x j + √(C j)) with hmin | hmin
  · exact hform.trans hmin
  · exfalso
    have hβ : bubbleRight x C j = x j + √(C j) := hform.trans hmin
    have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
    have h0 : bubbleParabola x C j (bubbleRight x C j) = 0 := by
      rw [hβ, bubbleParabola_apply, add_sub_cancel_left, Real.sq_sqrt hCj, sub_self]
    linarith

/-- On `bubbleDomain x`, if `bubbleParabola x C j (bubbleRight x C j) = 0`, then
`bubbleRight x C j = x j + √(C j)`. -/
theorem bubbleRight_eq_add_sqrt_of_eq_zero {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) {j : Fin n}
    (h0 : bubbleParabola x C j (bubbleRight x C j) = 0) :
    bubbleRight x C j = x j + √(C j) := by
  have hne := nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j)
  have hlt := bubbleLeft_lt_bubbleRight_of_mem_bubbleDomain hC j
  have hα_ge : x j - √(C j) ≤ bubbleLeft x C j :=
    (bubbleSet_subset_Icc x C j (bubbleLeft_mem_bubbleSet hne)).1
  have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
  rw [bubbleParabola_apply] at h0
  have hfac :
      (bubbleRight x C j - (x j - √(C j))) * (bubbleRight x C j - (x j + √(C j))) = 0 := by
    have hsq : √(C j) ^ 2 = C j := Real.sq_sqrt hCj
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exfalso; linarith
  · linarith

/-- Piecewise characterization of `bubbleLeft x C j` on `bubbleDomain x` for `0 < j.1`. -/
theorem bubbleLeft_eq_ite_of_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : 0 < j.1) :
    bubbleLeft x C j =
      if 0 < bubbleParabola x C j (bubbleLeft x C j) then
        parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j
      else x j - √(C j) := by
  split_ifs with hpos
  · obtain ⟨_, heq⟩ := bubbleLeft_eq_parabolaIntersection_of_pos hx hC hpos
    exact heq
  · have h0 : bubbleParabola x C j (bubbleLeft x C j) = 0 :=
      le_antisymm (not_lt.mp hpos) (bubbleParabola_bubbleLeft_nonneg hC j)
    exact bubbleLeft_eq_sub_sqrt_of_eq_zero hC h0

/-- Piecewise characterization of `bubbleRight x C j` on `bubbleDomain x` for `j.1 + 1 < n`. -/
theorem bubbleRight_eq_ite_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : j.1 + 1 < n) :
    bubbleRight x C j =
      if 0 < bubbleParabola x C j (bubbleRight x C j) then
        parabolaIntersection x C j ⟨j.1 + 1, hj⟩
      else x j + √(C j) := by
  split_ifs with hpos
  · obtain ⟨_, heq⟩ := bubbleRight_eq_parabolaIntersection_of_pos hx hC hpos
    exact heq
  · have h0 : bubbleParabola x C j (bubbleRight x C j) = 0 :=
      le_antisymm (not_lt.mp hpos) (bubbleParabola_bubbleRight_nonneg hC j)
    exact bubbleRight_eq_add_sqrt_of_eq_zero hC h0

/-- Ordering of adjacent active intervals on `bubbleDomain x`:
`bubbleRight x C ⟨j.1 - 1, by omega⟩ ≤ bubbleLeft x C j` for `0 < j.1`. -/
theorem bubbleRight_pred_le_bubbleLeft {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : 0 < j.1) :
    bubbleRight x C ⟨j.1 - 1, by omega⟩ ≤ bubbleLeft x C j := by
  let j' : Fin n := ⟨j.1 - 1, by omega⟩
  have hj' : j'.1 + 1 < n := by change j.1 - 1 + 1 < n; omega
  have hj'_succ : (⟨j'.1 + 1, hj'⟩ : Fin n) = j := by ext; change j.1 - 1 + 1 = j.1; omega
  have hR : bubbleRight x C j' ≤ parabolaIntersection x C j' j := by
    rw [bubbleRight_eq_bubbleRightFormula hx hC j', bubbleRightFormula_of_lt x C hj', hj'_succ]
    exact min_le_left _ _
  have hL : parabolaIntersection x C j' j ≤ bubbleLeft x C j := by
    rw [bubbleLeft_eq_bubbleLeftFormula hx hC j, bubbleLeftFormula_of_pos x C hj]
    exact le_max_left _ _
  exact hR.trans hL

/-- Adjacent intervals touch (`β_{j-1} = α_j`) on `bubbleDomain x` if and only if
`0 ≤ bubbleParabola x C j (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j)`. -/
theorem bubbleRight_pred_eq_bubbleLeft_iff {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : 0 < j.1) :
    bubbleRight x C ⟨j.1 - 1, by omega⟩ = bubbleLeft x C j ↔
      0 ≤ bubbleParabola x C j (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) := by
  let j' : Fin n := ⟨j.1 - 1, by omega⟩
  have hj' : j'.1 + 1 < n := by change j.1 - 1 + 1 < n; omega
  have hj'_succ : (⟨j'.1 + 1, hj'⟩ : Fin n) = j := by ext; change j.1 - 1 + 1 = j.1; omega
  have hj'_lt : j' < j := by change j.1 - 1 < j.1; omega
  set γ := parabolaIntersection x C j' j
  have hR_le : bubbleRight x C j' ≤ γ := by
    rw [bubbleRight_eq_bubbleRightFormula hx hC j', bubbleRightFormula_of_lt x C hj', hj'_succ]
    exact min_le_left _ _
  have hL_ge : γ ≤ bubbleLeft x C j := by
    rw [bubbleLeft_eq_bubbleLeftFormula hx hC j, bubbleLeftFormula_of_pos x C hj]
    exact le_max_left _ _
  constructor
  · intro heq
    have hα_eq : bubbleLeft x C j = γ := le_antisymm (heq ▸ hR_le) hL_ge
    rw [← hα_eq]
    exact bubbleParabola_bubbleLeft_nonneg hC j
  · intro hγ_nn
    have hγ_nn' : 0 ≤ bubbleParabola x C j' γ := by
      rwa [bubbleParabola_eq_at_parabolaIntersection C (hx hj'_lt).ne]
    have hγ_j : x j - √(C j) ≤ γ := by
      rw [bubbleParabola_apply] at hγ_nn
      have hsq : (γ - x j) ^ 2 ≤ C j := by linarith
      have habs : |γ - x j| ≤ √(C j) := Real.sqrt_sq_eq_abs (γ - x j) ▸ Real.sqrt_le_sqrt hsq
      linarith [(abs_le.mp habs).1]
    have hγ_j' : γ ≤ x j' + √(C j') := by
      rw [bubbleParabola_apply] at hγ_nn'
      have hsq : (γ - x j') ^ 2 ≤ C j' := by linarith
      have habs : |γ - x j'| ≤ √(C j') := Real.sqrt_sq_eq_abs (γ - x j') ▸ Real.sqrt_le_sqrt hsq
      linarith [(abs_le.mp habs).2]
    have hβ_eq : bubbleRight x C j' = γ := by
      rw [bubbleRight_eq_bubbleRightFormula hx hC j', bubbleRightFormula_of_lt x C hj', hj'_succ]
      exact min_eq_left hγ_j'
    have hα_eq : bubbleLeft x C j = γ := by
      rw [bubbleLeft_eq_bubbleLeftFormula hx hC j, bubbleLeftFormula_of_pos x C hj]
      exact max_eq_left hγ_j
    exact hβ_eq.trans hα_eq.symm

/-- Boundary parabola matching across adjacent bubbles on `bubbleDomain x`:
`bubbleParabola x C ⟨j.1 + 1, hj⟩ (bubbleLeft x C ⟨j.1 + 1, hj⟩) =
bubbleParabola x C j (bubbleRight x C j)`. -/
theorem bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight {x : Fin n → ℝ}
    (hx : StrictMono x) {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x)
    {j : Fin n} (hj : j.1 + 1 < n) :
    bubbleParabola x C ⟨j.1 + 1, hj⟩ (bubbleLeft x C ⟨j.1 + 1, hj⟩) =
      bubbleParabola x C j (bubbleRight x C j) := by
  let j' : Fin n := ⟨j.1 + 1, hj⟩
  have hj'_pos : 0 < j'.1 := Nat.succ_pos j.1
  have hj'_pred : (⟨j'.1 - 1, by omega⟩ : Fin n) = j := by ext; rfl
  have hj_lt : j < j' := Nat.lt_succ_self j.1
  set γ := parabolaIntersection x C j j'
  have hpar_eq : bubbleParabola x C j γ = bubbleParabola x C j' γ :=
    bubbleParabola_eq_at_parabolaIntersection C (hx hj_lt).ne
  by_cases hγ : 0 ≤ bubbleParabola x C j' γ
  · have htouch : bubbleRight x C j = bubbleLeft x C j' := by
      have hiff := bubbleRight_pred_eq_bubbleLeft_iff hx hC hj'_pos
      rw [hj'_pred] at hiff
      exact hiff.mpr hγ
    have hR_le : bubbleRight x C j ≤ γ := by
      rw [bubbleRight_eq_bubbleRightFormula hx hC j, bubbleRightFormula_of_lt x C hj]
      exact min_le_left _ _
    have hL_ge : γ ≤ bubbleLeft x C j' := by
      rw [bubbleLeft_eq_bubbleLeftFormula hx hC j', bubbleLeftFormula_of_pos x C hj'_pos,
        hj'_pred]
      exact le_max_left _ _
    have hβ_eq : bubbleRight x C j = γ := le_antisymm hR_le (htouch ▸ hL_ge)
    have hα_eq : bubbleLeft x C j' = γ := htouch.symm.trans hβ_eq
    rw [hα_eq, hβ_eq, hpar_eq]
  · push Not at hγ
    have hγ_j : bubbleParabola x C j γ < 0 := hpar_eq.trans_lt hγ
    have hβ_eq : bubbleRight x C j = x j + √(C j) := by
      have hform := (bubbleRight_eq_bubbleRightFormula hx hC j).trans
        (bubbleRightFormula_of_lt x C hj)
      rcases min_choice γ (x j + √(C j)) with hmin | hmin
      · exfalso
        have h1 : bubbleRight x C j = γ := hform.trans hmin
        have hnn := bubbleParabola_bubbleRight_nonneg hC j
        rw [h1] at hnn; linarith
      · exact hform.trans hmin
    have hα_eq : bubbleLeft x C j' = x j' - √(C j') := by
      have hform : bubbleLeft x C j' = max γ (x j' - √(C j')) := by
        rw [bubbleLeft_eq_bubbleLeftFormula hx hC j', bubbleLeftFormula_of_pos x C hj'_pos,
          hj'_pred]
      rcases max_choice γ (x j' - √(C j')) with hmax | hmax
      · exfalso
        have h1 : bubbleLeft x C j' = γ := hform.trans hmax
        have hnn := bubbleParabola_bubbleLeft_nonneg hC j'
        rw [h1] at hnn; linarith
      · exact hform.trans hmax
    have hCj : 0 ≤ C j := (pos_of_mem_bubbleDomain hC j).le
    have hCj' : 0 ≤ C j' := (pos_of_mem_bubbleDomain hC j').le
    rw [hα_eq, hβ_eq, bubbleParabola_apply, bubbleParabola_apply,
      show x j' - √(C j') - x j' = -√(C j') by ring, neg_sq, add_sub_cancel_left,
      Real.sq_sqrt hCj', Real.sq_sqrt hCj, sub_self, sub_self]

/-! ### 3. Length characterization, openness, concavity, convexity, and nonemptiness of `𝔾` -/

/-- `x j - √(C j)` bounds `bubbleLeftFormula x C j` from below for all `C` and `j`. -/
theorem sub_sqrt_le_bubbleLeftFormula (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    x j - √(C j) ≤ bubbleLeftFormula x C j := by
  rw [bubbleLeftFormula_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- `bubbleRightFormula x C j` is bounded above by `x j + √(C j)` for all `C` and `j`. -/
theorem bubbleRightFormula_le_add_sqrt (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : bubbleRightFormula x C j ≤ x j + √(C j) := by
  rw [bubbleRightFormula_def]
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- `bubbleLengthFormula x C j ≤ 2 * √(C j)` for all `C` and `j`. -/
theorem bubbleLengthFormula_le_two_mul_sqrt (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : bubbleLengthFormula x C j ≤ 2 * √(C j) := by
  rw [bubbleLengthFormula_def]
  linarith [sub_sqrt_le_bubbleLeftFormula x C j, bubbleRightFormula_le_add_sqrt x C j]

/-- On `bubbleDomain x`, `bubbleLength x C j = bubbleLengthFormula x C j`. -/
theorem bubbleLength_eq_bubbleLengthFormula {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleLength x C j = bubbleLengthFormula x C j := by
  rw [bubbleLength_eq_sub (nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j)),
    bubbleRight_eq_bubbleRightFormula hx hC j, bubbleLeft_eq_bubbleLeftFormula hx hC j,
    bubbleLengthFormula_def]

/-- On `bubbleDomain x`, `C ↦ bubbleLength x C j` is continuous. -/
theorem continuousOn_bubbleLength {x : Fin n → ℝ} (hx : StrictMono x) (j : Fin n) :
    ContinuousOn (fun C ↦ bubbleLength x C j) (bubbleDomain x) :=
  (continuous_bubbleLengthFormula x j).continuousOn.congr fun _ hC ↦
    bubbleLength_eq_bubbleLengthFormula hx hC j

/-- Under `StrictMono x`, `C ∈ bubbleDomain x` if and only if `0 < bubbleLengthFormula x C j` for
every `j : Fin n`. -/
theorem mem_bubbleDomain_iff_bubbleLengthFormula_pos {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} :
    C ∈ bubbleDomain x ↔ ∀ j, 0 < bubbleLengthFormula x C j := by
  constructor
  · intro hC j
    rw [← bubbleLength_eq_bubbleLengthFormula hx hC j]
    exact bubbleLength_pos_of_mem_bubbleDomain hC j
  · intro hk
    have hC_pos : ∀ j, 0 < C j := fun j ↦ by
      have hsqrt_pos : 0 < √(C j) := by
        linarith [hk j, bubbleLengthFormula_le_two_mul_sqrt x C j]
      exact Real.sqrt_pos.mp hsqrt_pos
    have hlt_form : ∀ j, bubbleLeftFormula x C j < bubbleRightFormula x C j := fun j ↦ by
      have h := hk j; rw [bubbleLengthFormula_def] at h; linarith
    have hadj_lt : ∀ k : ℕ, (hk2 : k + 2 < n) →
        parabolaIntersection x C ⟨k, by omega⟩ ⟨k + 1, by omega⟩ <
          parabolaIntersection x C ⟨k + 1, by omega⟩ ⟨k + 2, hk2⟩ := fun k hk2 ↦ by
      let j₀ : Fin n := ⟨k, by omega⟩
      let j₁ : Fin n := ⟨k + 1, by omega⟩
      let j₂ : Fin n := ⟨k + 2, hk2⟩
      have h1 : parabolaIntersection x C j₀ j₁ ≤ bubbleLeftFormula x C j₁ := by
        rw [bubbleLeftFormula_of_pos x C (Nat.succ_pos k)]
        exact le_max_left _ _
      have h2 : bubbleRightFormula x C j₁ ≤ parabolaIntersection x C j₁ j₂ := by
        rw [bubbleRightFormula_of_lt x C hk2]
        exact min_le_left _ _
      exact (h1.trans_lt (hlt_form j₁)).trans_le h2
    have hmono_int : ∀ (d : ℕ) (a b : Fin n) (hlt : a < b), b.1 = a.1 + 1 + d →
        parabolaIntersection x C a ⟨a.1 + 1, Nat.succ_le_of_lt hlt |>.trans_lt b.2⟩ ≤
          parabolaIntersection x C a b ∧
        parabolaIntersection x C a b ≤
          parabolaIntersection x C ⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩ b := by
      intro d
      induction d with
      | zero =>
        intro a b hlt hba
        have hb_eq : b = ⟨a.1 + 1, Nat.succ_le_of_lt hlt |>.trans_lt b.2⟩ :=
          Fin.ext (by change b.1 = a.1 + 1; omega)
        have ha_eq : (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩ : Fin n) = a :=
          Fin.ext (by change b.1 - 1 = a.1; omega)
        exact ⟨(congrArg (parabolaIntersection x C a) hb_eq).ge,
          (congrArg (fun k ↦ parabolaIntersection x C k b) ha_eq).ge⟩
      | succ d ih =>
        intro a b _ hba
        let m : Fin n := ⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩
        have ham : a < m := by change a.1 < b.1 - 1; omega
        have hmb : m < b := by change b.1 - 1 < b.1; omega
        have hm_val : m.1 = a.1 + 1 + d := by change b.1 - 1 = a.1 + 1 + d; omega
        obtain ⟨h_am_lo, h_am_hi⟩ := ih a m ham hm_val
        have hadj_m :
            parabolaIntersection x C ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩ m <
              parabolaIntersection x C m b := by
          have hk2 : (m.1 - 1) + 2 < n := by change (b.1 - 1 - 1) + 2 < n; have := b.2; omega
          have hstep := hadj_lt (m.1 - 1) hk2
          have hm1 : (⟨m.1 - 1 + 1, by omega⟩ : Fin n) = m :=
            Fin.ext (by change (b.1 - 1 - 1) + 1 = b.1 - 1; omega)
          have hb1 : (⟨m.1 - 1 + 2, hk2⟩ : Fin n) = b :=
            Fin.ext (by change (b.1 - 1 - 1) + 2 = b.1; omega)
          rwa [hm1, hb1] at hstep
        have ham_lt_mb : parabolaIntersection x C a m < parabolaIntersection x C m b :=
          h_am_hi.trans_lt hadj_m
        have hab_lt : a < b := ham.trans hmb
        have hcol := parabolaIntersection_weighted_add C (hx ham).ne (hx hmb).ne (hx hab_lt).ne
        have hxm_xa : 0 < x m - x a := sub_pos.mpr (hx ham)
        have hxb_xm : 0 < x b - x m := sub_pos.mpr (hx hmb)
        have hxb_xa : 0 < x b - x a := sub_pos.mpr (hx hab_lt)
        have h_ab_lo : parabolaIntersection x C a m ≤ parabolaIntersection x C a b := by
          nlinarith
        have h_ab_hi : parabolaIntersection x C a b ≤ parabolaIntersection x C m b := by
          nlinarith
        exact ⟨h_am_lo.trans h_ab_lo, h_ab_hi⟩
    rw [mem_bubbleDomain_iff_bubbleLength_pos]
    intro j
    have hsub :
        Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j) ⊆ bubbleSet x C j := by
      intro y ⟨hyL, hyR⟩
      rw [mem_bubbleSet_iff_parabolaIntersection hx]
      refine ⟨(hC_pos j).le, ⟨(sub_sqrt_le_bubbleLeftFormula x C j).trans hyL,
        hyR.trans (bubbleRightFormula_le_add_sqrt x C j)⟩, fun i hij ↦ ?_, fun i hji ↦ ?_⟩
      · have hj_pos : 0 < j.1 := Nat.zero_le i.1 |>.trans_lt hij
        have h1 := (hmono_int (j.1 - i.1 - 1) i j hij (by omega)).2
        have h2 : parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j ≤ bubbleLeftFormula x C j := by
          rw [bubbleLeftFormula_of_pos x C hj_pos]; exact le_max_left _ _
        exact (h1.trans h2).trans hyL
      · have hj_lt_n : j.1 + 1 < n := Nat.succ_le_of_lt hji |>.trans_lt i.2
        have h1 := (hmono_int (i.1 - j.1 - 1) j i hji (by omega)).1
        have h2 : bubbleRightFormula x C j ≤ parabolaIntersection x C j ⟨j.1 + 1, hj_lt_n⟩ := by
          rw [bubbleRightFormula_of_lt x C hj_lt_n]; exact min_le_left _ _
        exact hyR.trans (h2.trans h1)
    have hvol_le :
        volume (Set.Icc (bubbleLeftFormula x C j) (bubbleRightFormula x C j)) ≤
          volume (bubbleSet x C j) :=
      measure_mono hsub
    have hfin : volume (bubbleSet x C j) ≠ ⊤ := (isCompact_bubbleSet x C j).measure_lt_top.ne
    have htoReal := ENNReal.toReal_mono hfin hvol_le
    rw [Real.volume_Icc, ← bubbleLengthFormula_def, ENNReal.toReal_ofReal (hk j).le,
      ← bubbleLength_def] at htoReal
    exact (hk j).trans_le htoReal

/-- Under `StrictMono x`, the effective domain `bubbleDomain x` is open in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_bubbleDomain {x : Fin n → ℝ} (hx : StrictMono x) : IsOpen (bubbleDomain x) := by
  have heq : bubbleDomain x = ⋂ j : Fin n, {C | 0 < bubbleLengthFormula x C j} := by
    ext C; simp [mem_bubbleDomain_iff_bubbleLengthFormula_pos hx]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (continuous_bubbleLengthFormula x j)

private theorem convex_nonneg_orthant :
    Convex ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i} := by
  intro C₁ hC₁ C₂ hC₂ a b ha hb _ i
  change 0 ≤ a * C₁ i + b * C₂ i
  exact add_nonneg (mul_nonneg ha (hC₁ i)) (mul_nonneg hb (hC₂ i))

private theorem sqrt_concave_ineq {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * √u + b * √v ≤ √(a * u + b * v) := by
  have hlhs : 0 ≤ a * √u + b * √v := by positivity
  have hsq : (a * √u + b * √v) ^ 2 ≤ a * u + b * v := by
    have hid : (a + b) * (a * √u ^ 2 + b * √v ^ 2) - (a * √u + b * √v) ^ 2 =
        a * b * (√u - √v) ^ 2 := by ring
    rw [hab, one_mul, Real.sq_sqrt hu, Real.sq_sqrt hv] at hid
    have hnn : 0 ≤ a * b * (√u - √v) ^ 2 := by positivity
    linarith
  exact (Real.sqrt_sq hlhs).symm.trans_le (Real.sqrt_le_sqrt hsq)

private theorem parabolaIntersection_combo (x : Fin n → ℝ) (C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) {a b : ℝ} (hab : a + b = 1) :
    parabolaIntersection x (a • C₁ + b • C₂) i j =
      a * parabolaIntersection x C₁ i j + b * parabolaIntersection x C₂ i j := by
  simp only [parabolaIntersection_def]
  change ((a * C₁ i + b * C₂ i) - (a * C₁ j + b * C₂ j)) / (2 * (x j - x i)) +
      (x j + x i) / 2 =
    a * ((C₁ i - C₁ j) / (2 * (x j - x i)) + (x j + x i) / 2) +
      b * ((C₂ i - C₂ j) / (2 * (x j - x i)) + (x j + x i) / 2)
  calc
    ((a * C₁ i + b * C₂ i) - (a * C₁ j + b * C₂ j)) / (2 * (x j - x i)) + (x j + x i) / 2
      = ((a * C₁ i + b * C₂ i) - (a * C₁ j + b * C₂ j)) / (2 * (x j - x i)) +
          (a + b) * ((x j + x i) / 2) := by rw [hab, one_mul]
    _ = a * ((C₁ i - C₁ j) / (2 * (x j - x i)) + (x j + x i) / 2) +
          b * ((C₂ i - C₂ j) / (2 * (x j - x i)) + (x j + x i) / 2) := by ring

/-- `bubbleRightFormula x · j` is concave on the nonnegative orthant `{C | ∀ i, 0 ≤ C i}`. -/
theorem concaveOn_bubbleRightFormula (x : Fin n → ℝ) (j : Fin n) :
    ConcaveOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
      (fun C ↦ bubbleRightFormula x C j) := by
  have hrad : ConcaveOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
      (fun C ↦ x j + √(C j)) := by
    refine ⟨convex_nonneg_orthant, fun C₁ hC₁ C₂ hC₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h := sqrt_concave_ineq (hC₁ j) (hC₂ j) ha hb hab
    have hx_ab : a * x j + b * x j = x j := by
      calc a * x j + b * x j = (a + b) * x j := by ring
      _ = x j := by rw [hab, one_mul]
    change a * (x j + √(C₁ j)) + b * (x j + √(C₂ j)) ≤ x j + √(a * C₁ j + b * C₂ j)
    linarith
  by_cases hj : j.1 + 1 < n
  · have hpar : ConcaveOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
        (fun C ↦ parabolaIntersection x C j ⟨j.1 + 1, hj⟩) := by
      refine ⟨convex_nonneg_orthant, fun C₁ _ C₂ _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      exact (parabolaIntersection_combo x C₁ C₂ j ⟨j.1 + 1, hj⟩ hab).ge
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleRightFormula x C j) =
        (fun C ↦ parabolaIntersection x C j ⟨j.1 + 1, hj⟩) ⊓ (fun C ↦ x j + √(C j)) := by
      ext C; exact bubbleRightFormula_of_lt x C hj
    rw [heq]
    exact hpar.inf hrad
  · have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleRightFormula x C j) =
        fun C ↦ x j + √(C j) := by
      ext C; exact bubbleRightFormula_of_not_lt x C hj
    rw [heq]; exact hrad

/-- `bubbleLeftFormula x · j` is convex on the nonnegative orthant `{C | ∀ i, 0 ≤ C i}`. -/
theorem convexOn_bubbleLeftFormula (x : Fin n → ℝ) (j : Fin n) :
    ConvexOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
      (fun C ↦ bubbleLeftFormula x C j) := by
  have hrad : ConvexOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
      (fun C ↦ x j - √(C j)) := by
    refine ⟨convex_nonneg_orthant, fun C₁ hC₁ C₂ hC₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h := sqrt_concave_ineq (hC₁ j) (hC₂ j) ha hb hab
    have hx_ab : a * x j + b * x j = x j := by
      calc a * x j + b * x j = (a + b) * x j := by ring
      _ = x j := by rw [hab, one_mul]
    change x j - √(a * C₁ j + b * C₂ j) ≤ a * (x j - √(C₁ j)) + b * (x j - √(C₂ j))
    linarith
  by_cases hj : 0 < j.1
  · have hpar : ConvexOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
        (fun C ↦ parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) := by
      refine ⟨convex_nonneg_orthant, fun C₁ _ C₂ _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      exact (parabolaIntersection_combo x C₁ C₂ ⟨j.1 - 1, by omega⟩ j hab).le
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLeftFormula x C j) =
        (fun C ↦ parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) ⊔
          (fun C ↦ x j - √(C j)) := by
      ext C; exact bubbleLeftFormula_of_pos x C hj
    rw [heq]
    exact hpar.sup hrad
  · have hj0 : j.1 = 0 := by omega
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLeftFormula x C j) =
        fun C ↦ x j - √(C j) := by
      ext C; exact bubbleLeftFormula_of_eq_zero x C hj0
    rw [heq]; exact hrad

/-- `bubbleLengthFormula x · j` is concave on the nonnegative orthant `{C | ∀ i, 0 ≤ C i}`. -/
theorem concaveOn_bubbleLengthFormula (x : Fin n → ℝ) (j : Fin n) :
    ConcaveOn ℝ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i}
      (fun C ↦ bubbleLengthFormula x C j) := by
  have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleLengthFormula x C j) =
      (fun C ↦ bubbleRightFormula x C j) - (fun C ↦ bubbleLeftFormula x C j) := by
    ext C; exact bubbleLengthFormula_def x C j
  rw [heq]
  exact (concaveOn_bubbleRightFormula x j).sub (convexOn_bubbleLeftFormula x j)

/-- Under `StrictMono x`, the effective domain `bubbleDomain x` is convex. -/
theorem convex_bubbleDomain {x : Fin n → ℝ} (hx : StrictMono x) : Convex ℝ (bubbleDomain x) := by
  intro C₁ hC₁ C₂ hC₂ a b ha hb hab
  have hC₁_nn : C₁ ∈ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i} := fun i ↦
    (pos_of_mem_bubbleDomain hC₁ i).le
  have hC₂_nn : C₂ ∈ {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i} := fun i ↦
    (pos_of_mem_bubbleDomain hC₂ i).le
  rw [mem_bubbleDomain_iff_bubbleLengthFormula_pos hx] at hC₁ hC₂ ⊢
  intro j
  have hconc := (concaveOn_bubbleLengthFormula x j).2 hC₁_nn hC₂_nn ha hb hab
  simp only [smul_eq_mul] at hconc
  set m := min (bubbleLengthFormula x C₁ j) (bubbleLengthFormula x C₂ j)
  have hm_pos : 0 < m := lt_min (hC₁ j) (hC₂ j)
  have ham : a * m ≤ a * bubbleLengthFormula x C₁ j :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have hbm : b * m ≤ b * bubbleLengthFormula x C₂ j :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have hab_m : a * m + b * m = m := by
    calc a * m + b * m = (a + b) * m := by ring
    _ = m := by rw [hab, one_mul]
  linarith

/-- Minimum half-spacing `d > 0` separating consecutive centers of `StrictMono x`
(`1` if `n ≤ 1`). -/
private def minHalfGap (x : Fin n → ℝ) : ℝ :=
  if h2 : 2 ≤ n then
    (Finset.univ : Finset (Fin (n - 1))).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun k ↦ (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) / 2)
  else 1

private theorem minHalfGap_pos {x : Fin n → ℝ} (hx : StrictMono x) : 0 < minHalfGap x := by
  by_cases h2 : 2 ≤ n
  · simp only [minHalfGap, h2, ↓reduceDIte]
    refine (Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_
    have hlt : (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, by omega⟩ := Nat.lt_succ_self k.1
    linarith [hx hlt]
  · simp only [minHalfGap, h2, ↓reduceDIte]
    exact zero_lt_one

private theorem add_two_mul_minHalfGap_le_of_lt {x : Fin n → ℝ} (hx : StrictMono x)
    {i j : Fin n} (hij : i < j) : x i + 2 * minHalfGap x ≤ x j := by
  have h2 : 2 ≤ n := by have := j.2; omega
  simp only [minHalfGap, h2, ↓reduceDIte]
  let k : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
  have hinf := Finset.inf'_le
    (fun m : Fin (n - 1) ↦ (x ⟨m.1 + 1, by omega⟩ - x ⟨m.1, by omega⟩) / 2)
    (Finset.mem_univ k)
  have hk_succ : (⟨k.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
  have hi_le_k : i ≤ (⟨k.1, by omega⟩ : Fin n) := Nat.le_sub_one_of_lt hij
  have hxi_le : x i ≤ x ⟨k.1, by omega⟩ := hx.monotone hi_le_k
  rw [hk_succ] at hinf
  linarith

/-- Under `StrictMono x`, the effective domain `bubbleDomain x` is nonempty. -/
theorem bubbleDomain_nonempty {x : Fin n → ℝ} (hx : StrictMono x) :
    (bubbleDomain x).Nonempty := by
  let d := minHalfGap x
  have hd_pos : 0 < d := minHalfGap_pos hx
  let r := d / 2
  have hr_pos : 0 < r := by positivity
  let C : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ r ^ 2
  refine ⟨C, (mem_bubbleDomain_iff_bubbleLengthFormula_pos hx).mpr fun j ↦ ?_⟩
  have hCj : √(C j) = r := Real.sqrt_sq hr_pos.le
  have hL : bubbleLeftFormula x C j = x j - r := by
    by_cases hj : 0 < j.1
    · rw [bubbleLeftFormula_of_pos x C hj, hCj]
      let j' : Fin n := ⟨j.1 - 1, by omega⟩
      have hj'_lt : j' < j := by change j.1 - 1 < j.1; omega
      have hgap : x j' + 2 * d ≤ x j := add_two_mul_minHalfGap_le_of_lt hx hj'_lt
      have hpar : parabolaIntersection x C j' j = (x j + x j') / 2 := by
        rw [parabolaIntersection_def]
        change (r ^ 2 - r ^ 2) / (2 * (x j - x j')) + (x j + x j') / 2 = (x j + x j') / 2
        ring
      rw [hpar]
      exact max_eq_right (by change (x j + x j') / 2 ≤ x j - d / 2; linarith)
    · have hj0 : j.1 = 0 := by omega
      rw [bubbleLeftFormula_of_eq_zero x C hj0, hCj]
  have hR : bubbleRightFormula x C j = x j + r := by
    by_cases hj : j.1 + 1 < n
    · rw [bubbleRightFormula_of_lt x C hj, hCj]
      let j' : Fin n := ⟨j.1 + 1, hj⟩
      have hj_lt : j < j' := Nat.lt_succ_self j.1
      have hgap : x j + 2 * d ≤ x j' := add_two_mul_minHalfGap_le_of_lt hx hj_lt
      have hpar : parabolaIntersection x C j j' = (x j' + x j) / 2 := by
        rw [parabolaIntersection_def]
        change (r ^ 2 - r ^ 2) / (2 * (x j' - x j)) + (x j' + x j) / 2 = (x j' + x j) / 2
        ring
      rw [hpar]
      exact min_eq_right (by change x j + d / 2 ≤ (x j' + x j) / 2; linarith)
    · rw [bubbleRightFormula_of_not_lt x C hj, hCj]
  rw [bubbleLengthFormula_def, hR, hL]
  linarith

/-! ### 4. Coercivity of the bubble mass map -/

/-- Maximal-coordinate linear lower bound on `bubbleMass`: there exist `δ ∈ (0, 1)` and `M > 0`
such that whenever `C j = max_i C i` and `M ≤ C j`, `δ * C j ≤ bubbleMass x C j`. -/
theorem exists_pos_lt_one_le_bubbleMass_of_max {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ (C : EuclideanSpace ℝ (Fin n)) (j : Fin n),
        (∀ i, C i ≤ C j) → M ≤ C j → δ * C j ≤ bubbleMass x C j := by
  let d := minHalfGap x
  have hd_pos : 0 < d := minHalfGap_pos hx
  let δ : ℝ := min (d / 2) (1 / 2)
  let M : ℝ := d ^ 2
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hM_pos : 0 < M := sq_pos_of_pos hd_pos
  refine ⟨δ, hδ_mem, M, hM_pos, fun C j hmax hCj ↦ ?_⟩
  have hCj_pos : 0 < C j := hM_pos.trans_le hCj
  have hd_le_sqrt : d ≤ √(C j) :=
    (Real.sqrt_sq hd_pos.le).symm.trans_le (Real.sqrt_le_sqrt hCj)
  let K : Set ℝ := Set.Icc (x j - d / 2) (x j + d / 2)
  have hK_sub : K ⊆ bubbleSet x C j := by
    intro y ⟨hyL, hyR⟩
    rw [mem_bubbleSet_iff_parabolaIntersection hx]
    refine ⟨hCj_pos.le, ⟨by linarith, by linarith⟩, fun i hij ↦ ?_, fun i hji ↦ ?_⟩
    · have hgap : x i + 2 * d ≤ x j := add_two_mul_minHalfGap_le_of_lt hx hij
      have hdiv : (C i - C j) / (2 * (x j - x i)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax i))
          (by linarith [hx hij])
      rw [parabolaIntersection_def]
      linarith
    · have hgap : x j + 2 * d ≤ x i := add_two_mul_minHalfGap_le_of_lt hx hji
      have hdiv : 0 ≤ (C j - C i) / (2 * (x i - x j)) :=
        div_nonneg (sub_nonneg.mpr (hmax i)) (by linarith [hx hji])
      rw [parabolaIntersection_def]
      linarith
  have hlow : ∀ y ∈ K, C j - d ^ 2 / 4 ≤ bubbleParabola x C j y := fun y ⟨hyL, hyR⟩ ↦ by
    rw [bubbleParabola_apply]
    nlinarith
  have hK_fin : volume K ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hK_int : ∫ _ in K, (C j - d ^ 2 / 4 : ℝ) ≤ ∫ y in K, bubbleParabola x C j y :=
    setIntegral_mono_on (integrableOn_const hK_fin)
      ((integrableOn_bubbleParabola_bubbleSet x C j).mono_set hK_sub) measurableSet_Icc hlow
  have hK_le : ∫ y in K, bubbleParabola x C j y ≤ bubbleMass x C j := by
    rw [bubbleMass_eq_integral_parabola]
    exact setIntegral_mono_set (integrableOn_bubbleParabola_bubbleSet x C j)
      ((ae_restrict_mem (measurableSet_bubbleSet x C j)).mono fun y hy ↦
        (mem_bubbleSet_iff_le.mp hy).1) hK_sub.eventuallySubset
  have hconst : ∫ _ in K, (C j - d ^ 2 / 4 : ℝ) = d * (C j - d ^ 2 / 4) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      show x j + d / 2 - (x j - d / 2) = d by ring,
      ENNReal.toReal_ofReal hd_pos.le, smul_eq_mul]
  have hδ_le : δ ≤ d / 2 := min_le_left _ _
  have hd2_le : d ^ 2 ≤ C j := hCj
  nlinarith

/-- Coercivity of `bubbleMassMap x` on the nonnegative orthant `{C | ∀ i, 0 ≤ C i}`:
`⟪F(C), C⟫ / ‖C‖ → +∞` along `cobounded ⊓ 𝓟 {C | ∀ i, 0 ≤ C i}`. -/
theorem tendsto_inner_bubbleMassMap_div_norm_atTop {x : Fin n → ℝ} (hx : StrictMono x) :
    Filter.Tendsto
      (fun C : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (bubbleMassMap x C) C / ‖C‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n)) ⊓
        Filter.principal {C : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ C i})
      Filter.atTop := by
  obtain ⟨δ, ⟨hδ_pos, _⟩, M, hM_pos, hcoer⟩ := exists_pos_lt_one_le_bubbleMass_of_max hx
  rw [Filter.tendsto_atTop]
  intro B
  let R : ℝ := max 1 (max (M * (n : ℝ)) (max B 0 * (n : ℝ) / δ))
  have hcob : {C : EuclideanSpace ℝ (Fin n) | R ≤ ‖C‖} ∈
      Bornology.cobounded (EuclideanSpace ℝ (Fin n)) :=
    eventually_cobounded_le_norm R
  refine Filter.mem_inf_of_inter hcob (Filter.mem_principal_self _) ?_
  rintro C ⟨hR, hC_nn⟩
  have hnorm_ge_one : 1 ≤ ‖C‖ := (le_max_left _ _).trans hR
  have hnorm_pos : 0 < ‖C‖ := zero_lt_one.trans_le hnorm_ge_one
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Subsingleton.elim C 0, norm_zero] at hnorm_pos
    exact absurd hnorm_pos (lt_irrefl 0)
  · have hnorm_sq : ‖C‖ ^ 2 = ∑ i : Fin n, (C i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) C)
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
    obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ C i) hne_univ
    have hmax : ∀ i, C i ≤ C j := fun i ↦ hj_max i (Finset.mem_univ i)
    have hCj_nn : 0 ≤ C j := hC_nn j
    have hsum_le : ‖C‖ ^ 2 ≤ (n : ℝ) * (C j) ^ 2 := by
      rw [hnorm_sq]
      calc
        ∑ i : Fin n, (C i) ^ 2 ≤ ∑ _i : Fin n, (C j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hC_nn i) (hmax i) 2
        _ = (n : ℝ) * (C j) ^ 2 := by simp
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have hMn_le : M * (n : ℝ) ≤ ‖C‖ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hM_le_Cj : M ≤ C j := by
      have h1 : (M * (n : ℝ)) ^ 2 ≤ ‖C‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hMn_le 2
      have h2 : M ^ 2 * (n : ℝ) ≤ M ^ 2 * (n : ℝ) ^ 2 := by nlinarith
      have h3 : M ^ 2 ≤ (C j) ^ 2 := by nlinarith
      nlinarith
    have hFj : δ * C j ≤ bubbleMass x C j := hcoer C j hmax hM_le_Cj
    have hinner_eq :
        inner ℝ (bubbleMassMap x C) C = ∑ i : Fin n, C i * bubbleMass x C i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, bubbleMassMap_apply]
    have hinner_ge : δ * (C j) ^ 2 ≤ inner ℝ (bubbleMassMap x C) C := by
      rw [hinner_eq]
      have hsingle : C j * bubbleMass x C j ≤ ∑ i : Fin n, C i * bubbleMass x C i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hC_nn i) (bubbleMass_nonneg x C i))
          (Finset.mem_univ j)
      nlinarith
    have hBn_le : max B 0 * (n : ℝ) / δ ≤ ‖C‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hB_mul_n : max B 0 * (n : ℝ) ≤ ‖C‖ * δ := (div_le_iff₀ hδ_pos).mp hBn_le
    have hB_le_inner : B * ‖C‖ ≤ inner ℝ (bubbleMassMap x C) C := by
      have hs1 : (max B 0 * (n : ℝ)) * ‖C‖ ≤ (‖C‖ * δ) * ‖C‖ :=
        mul_le_mul_of_nonneg_right hB_mul_n hnorm_pos.le
      have hs2 : ‖C‖ ^ 2 * δ ≤ (n : ℝ) * (δ * (C j) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right hsum_le hδ_pos.le
        linarith
      have hs3 : (n : ℝ) * (max B 0 * ‖C‖) ≤ (n : ℝ) * inner ℝ (bubbleMassMap x C) C := by
        have hm := mul_le_mul_of_nonneg_left hinner_ge hn_real_pos.le
        linarith
      have hs4 : max B 0 * ‖C‖ ≤ inner ℝ (bubbleMassMap x C) C :=
        le_of_mul_le_mul_left hs3 hn_real_pos
      exact (mul_le_mul_of_nonneg_right (le_max_left B 0) hnorm_pos.le).trans hs4
    exact (le_div_iff₀ hnorm_pos).mpr hB_le_inner

/-! ### 5. Empty-bubble configuration sets and global continuity of `F` -/

/-- Configuration set `𝓒_I = {C ∈ ℝ^n | ∀ j ∈ I, E_j^{(C)} = ∅}` where every active set indexed by
`I` is empty. -/
def emptyBubbleConfigSet (x : Fin n → ℝ) (I : Set (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {C | ∀ j ∈ I, bubbleSet x C j = ∅}

theorem emptyBubbleConfigSet_def (x : Fin n → ℝ) (I : Set (Fin n)) :
    emptyBubbleConfigSet x I = {C | ∀ j ∈ I, bubbleSet x C j = ∅} := by rfl

@[simp, grind =]
theorem mem_emptyBubbleConfigSet_iff {x : Fin n → ℝ} {I : Set (Fin n)}
    {C : EuclideanSpace ℝ (Fin n)} :
    C ∈ emptyBubbleConfigSet x I ↔ ∀ j ∈ I, bubbleSet x C j = ∅ := by rfl

private theorem isOpen_bubbleSet_eq_empty (x : Fin n → ℝ) (j : Fin n) :
    IsOpen {C : EuclideanSpace ℝ (Fin n) | bubbleSet x C j = ∅} := by
  rw [Metric.isOpen_iff]
  intro C₀ hC₀
  change bubbleSet x C₀ j = ∅ at hC₀
  let g : ℝ → ℝ := fun y ↦ bubbleDensity x C₀ y - bubbleParabola x C₀ j y
  have hg_cont : Continuous g :=
    (continuous_bubbleDensity x C₀).sub (continuous_bubbleParabola x C₀ j)
  have hg_pos : ∀ y, 0 < g y := fun y ↦ by
    have hne : bubbleParabola x C₀ j y ≠ bubbleDensity x C₀ y := fun heq ↦ by
      have hmem : y ∈ bubbleSet x C₀ j := mem_bubbleSet_iff.mpr heq
      rw [hC₀] at hmem; exact hmem
    exact sub_pos.mpr
      (lt_of_le_of_ne (bubbleParabola_le_bubbleDensity x C₀ j y) hne)
  let R : ℝ := √(max (C₀ j) 0 + 1)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let K : Set ℝ := Set.Icc (x j - R) (x j + R)
  have hxK : x j ∈ K := ⟨by linarith, by linarith⟩
  obtain ⟨y₀, -, hy₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨x j, hxK⟩ hg_cont.continuousOn
  let δ : ℝ := min 1 (g y₀)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (hg_pos y₀)
  have hg_ge_δ : ∀ y, δ ≤ g y := fun y ↦ by
    by_cases hyK : y ∈ K
    · exact (min_le_right 1 (g y₀)).trans (hy₀_min hyK)
    · have hgt : R < |y - x j| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hyK
        rcases hyK with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hsq : max (C₀ j) 0 + 1 < (y - x j) ^ 2 := by
        have h1 : R ^ 2 < |y - x j| ^ 2 := pow_lt_pow_left₀ hgt hR_nn two_ne_zero
        rwa [Real.sq_sqrt (by positivity), sq_abs] at h1
      have hpar_lt : bubbleParabola x C₀ j y < -1 := by
        rw [bubbleParabola_apply]
        linarith [le_max_left (C₀ j) 0]
      have hdens_nn := zero_le_bubbleDensity x C₀ y
      have hg_gt_one : 1 < g y := by change 1 < bubbleDensity x C₀ y - _; linarith
      exact (min_le_left 1 (g y₀)).trans hg_gt_one.le
  refine ⟨δ / 2, by positivity, fun C hC ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hC
  change bubbleSet x C j = ∅
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_bubbleSet_iff] at hy
  have h1 : |bubbleDensity x C y - bubbleDensity x C₀ y| ≤ ‖C - C₀‖ :=
    abs_bubbleDensity_sub_le_norm x C C₀ y
  have h2 : |bubbleParabola x C j y - bubbleParabola x C₀ j y| ≤ ‖C - C₀‖ := by
    rw [bubbleParabola_apply, bubbleParabola_apply,
      show C j - (y - x j) ^ 2 - (C₀ j - (y - x j) ^ 2) = (C - C₀) j by
        change C j - (y - x j) ^ 2 - (C₀ j - (y - x j) ^ 2) = C j - C₀ j; ring]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (C - C₀) j
  have h3 := hg_ge_δ y
  change δ ≤ bubbleDensity x C₀ y - bubbleParabola x C₀ j y at h3
  rw [abs_le] at h1 h2
  linarith

/-- For every subset `I : Set (Fin n)`, `emptyBubbleConfigSet x I` is open in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_emptyBubbleConfigSet (x : Fin n → ℝ) (I : Set (Fin n)) :
    IsOpen (emptyBubbleConfigSet x I) := by
  have heq : emptyBubbleConfigSet x I =
      ⋂ j : Fin n, ⋂ (_ : j ∈ I), {C | bubbleSet x C j = ∅} := by
    ext C; simp [emptyBubbleConfigSet_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_bubbleSet_eq_empty x j

/-- On `emptyBubbleConfigSet x I`, `bubbleMass x C j = 0` for every `j ∈ I`. -/
theorem bubbleMass_eq_zero_of_mem_emptyBubbleConfigSet {x : Fin n → ℝ} {I : Set (Fin n)}
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ emptyBubbleConfigSet x I) {j : Fin n}
    (hj : j ∈ I) : bubbleMass x C j = 0 :=
  bubbleMass_eq_zero_of_empty (hC j hj)

/-- If `bubbleSet x C₀ j = ∅`, then `bubbleMass x C j = 0` for all `C` in a neighborhood of `C₀`.
-/
theorem eventually_bubbleMass_eq_zero_of_bubbleSet_eq_empty {x : Fin n → ℝ}
    {C₀ : EuclideanSpace ℝ (Fin n)} {j : Fin n} (h0 : bubbleSet x C₀ j = ∅) :
    ∀ᶠ C in nhds C₀, bubbleMass x C j = 0 := by
  have hmem : emptyBubbleConfigSet x {j} ∈ nhds C₀ :=
    (isOpen_emptyBubbleConfigSet x {j}).mem_nhds (by simpa using h0)
  exact Filter.eventually_of_mem hmem fun C hC ↦
    bubbleMass_eq_zero_of_mem_emptyBubbleConfigSet hC (Set.mem_singleton j)

private theorem continuous_bubbleParabola_in_C (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleParabola x C i y := by
  have hi : Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ C i := PiLp.continuous_apply 2 _ i
  have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleParabola x C i y) =
      fun C ↦ C i - (y - x i) ^ 2 := by
    ext C; exact bubbleParabola_apply x C i y
  rw [heq]
  exact hi.sub continuous_const

private theorem continuous_bubbleDensity_in_C (x : Fin n → ℝ) (y : ℝ) :
    Continuous fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleDensity x C y := by
  rw [Metric.continuous_iff]
  intro C₀ ε hε
  refine ⟨ε, hε, fun C hC ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hC
  exact (abs_bubbleDensity_sub_le_norm x C C₀ y).trans_lt hC

/-- When `x` is injective, each component mass function `C ↦ bubbleMass x C j` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_bubbleMass_of_injective {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : Continuous fun C ↦ bubbleMass x C j := by
  rw [continuous_iff_continuousAt]
  intro C₀
  rw [ContinuousAt]
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun C y ↦ (bubbleSet x C j).indicator (bubbleDensity x C) y
  have hmass_eq : ∀ C, bubbleMass x C j = ∫ y, F C y := fun C ↦ by
    rw [bubbleMass_def, ← MeasureTheory.integral_indicator (measurableSet_bubbleSet x C j)]
  simp_rw [hmass_eq]
  let M : ℝ := ‖C₀‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  let K : Set ℝ := Set.Icc (x j - √M) (x j + √M)
  let bound : ℝ → ℝ := K.indicator fun _ ↦ M
  have hK_fin : volume K ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hK_fin).integrable_indicator measurableSet_Icc
  have hF_meas : ∀ᶠ C in nhds C₀, AEStronglyMeasurable (F C) volume :=
    Filter.Eventually.of_forall fun C ↦
      (continuous_bubbleDensity x C).aestronglyMeasurable.indicator
        (measurableSet_bubbleSet x C j)
  have hF_bound : ∀ᶠ C in nhds C₀, ∀ᵐ y ∂volume, ‖F C y‖ ≤ bound y := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds C₀ zero_lt_one) fun C hC ↦
      Filter.Eventually.of_forall fun y ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hC
    have hC_norm : ‖C‖ ≤ M := by
      have htri : ‖C‖ ≤ ‖C₀‖ + ‖C - C₀‖ := norm_le_insert' C C₀
      linarith
    have hCj_le : C j ≤ M := by
      have h1 : |C j| ≤ ‖C‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le C j
      exact (le_abs_self (C j)).trans (h1.trans hC_norm)
    by_cases hy : y ∈ bubbleSet x C j
    · have hyK : y ∈ K := by
        have hyI := bubbleSet_subset_Icc x C j hy
        have hsqrt : √(C j) ≤ √M := Real.sqrt_le_sqrt hCj_le
        exact ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      have hFy : F C y = bubbleParabola x C j y := by
        change (bubbleSet x C j).indicator (bubbleDensity x C) y = _
        rw [Set.indicator_of_mem hy, (mem_bubbleSet_iff.mp hy).symm]
      have hnn : 0 ≤ bubbleParabola x C j y := (mem_bubbleSet_iff_le.mp hy).1
      have hle_M : bubbleParabola x C j y ≤ M := by
        rw [bubbleParabola_apply]; linarith [sq_nonneg (y - x j)]
      have hbd : bound y = M := Set.indicator_of_mem hyK _
      rw [hFy, hbd, Real.norm_of_nonneg hnn]
      exact hle_M
    · have hFy : F C y = 0 := Set.indicator_of_notMem hy _
      rw [hFy, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hM_nn) y
  let N : Set ℝ := ⋃ i ∈ Finset.univ.erase j, (bubbleSet x C₀ i ∩ bubbleSet x C₀ j)
  have hN_zero : volume N = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact volume_bubbleSet_inter_eq_zero C₀ (hx.ne hij)
  have h_ae_notMem : ∀ᵐ y ∂volume, y ∉ N := compl_mem_ae_iff.mpr hN_zero
  have hF_lim : ∀ᵐ y ∂volume, Filter.Tendsto (fun C ↦ F C y) (nhds C₀) (nhds (F C₀ y)) := by
    filter_upwards [h_ae_notMem] with y hyN
    by_cases hy : y ∈ bubbleSet x C₀ j
    · by_cases h0 : bubbleDensity x C₀ y = 0
      · have hFC₀ : F C₀ y = 0 := by
          change (bubbleSet x C₀ j).indicator (bubbleDensity x C₀) y = 0
          rw [Set.indicator_of_mem hy, h0]
        rw [hFC₀]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (h0 ▸ (continuous_bubbleDensity_in_C x y).continuousAt)
          (fun C ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_bubbleDensity x C y) y)
          (fun C ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_bubbleDensity x C y) y)
      · have hpos_dens : 0 < bubbleDensity x C₀ y :=
          lt_of_le_of_ne (zero_le_bubbleDensity x C₀ y) (Ne.symm h0)
        have hpos_par : 0 < bubbleParabola x C₀ j y := by
          rwa [mem_bubbleSet_iff.mp hy]
        let U : Set (EuclideanSpace ℝ (Fin n)) :=
          {C | 0 < bubbleParabola x C j y} ∩
            ⋂ i ∈ Finset.univ.erase j, {C | bubbleParabola x C i y < bubbleParabola x C j y}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const (continuous_bubbleParabola_in_C x j y)).inter
            (isOpen_biInter_finset fun i _ ↦
              isOpen_lt (continuous_bubbleParabola_in_C x i y)
                (continuous_bubbleParabola_in_C x j y))
        have hC₀_mem : C₀ ∈ U := by
          refine ⟨hpos_par, Set.mem_biInter fun i hi ↦ ?_⟩
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hy_not_i : y ∉ bubbleSet x C₀ i := fun hyi ↦
            hyN (Set.mem_biUnion hi ⟨hyi, hy⟩)
          have hne_i : bubbleParabola x C₀ i y ≠ bubbleDensity x C₀ y :=
            mt mem_bubbleSet_iff.mpr hy_not_i
          have hlt_i : bubbleParabola x C₀ i y < bubbleDensity x C₀ y :=
            lt_of_le_of_ne (bubbleParabola_le_bubbleDensity x C₀ i y) hne_i
          rwa [← mem_bubbleSet_iff.mp hy] at hlt_i
        have hev : (fun C ↦ F C y) =ᶠ[nhds C₀] fun C ↦ bubbleDensity x C y := by
          refine Filter.eventually_of_mem (hU_open.mem_nhds hC₀_mem) fun C ⟨hC_pos, hC_inter⟩ ↦ ?_
          have hyC : y ∈ bubbleSet x C j := by
            rw [mem_bubbleSet_iff_le]
            refine ⟨hC_pos.le, fun i ↦ ?_⟩
            by_cases hij : i = j
            · rw [hij]
            · have hi_mem : i ∈ Finset.univ.erase j :=
                Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
              exact (Set.mem_iInter₂.mp hC_inter i hi_mem).le
          exact Set.indicator_of_mem hyC _
        have hFC₀ : F C₀ y = bubbleDensity x C₀ y := Set.indicator_of_mem hy _
        rw [hFC₀]
        exact (continuous_bubbleDensity_in_C x y).continuousAt.tendsto.congr' hev.symm
    · have hFC₀ : F C₀ y = 0 := Set.indicator_of_notMem hy _
      rw [hFC₀]
      have hlt : bubbleParabola x C₀ j y < bubbleDensity x C₀ y :=
        lt_of_le_of_ne (bubbleParabola_le_bubbleDensity x C₀ j y) (mt mem_bubbleSet_iff.mpr hy)
      let U : Set (EuclideanSpace ℝ (Fin n)) :=
        {C | bubbleParabola x C j y < bubbleDensity x C y}
      have hU_open : IsOpen U :=
        isOpen_lt (continuous_bubbleParabola_in_C x j y) (continuous_bubbleDensity_in_C x y)
      have hev : (fun C ↦ F C y) =ᶠ[nhds C₀] fun _ ↦ 0 := by
        refine Filter.eventually_of_mem (hU_open.mem_nhds hlt) fun C hC_lt ↦ ?_
        change bubbleParabola x C j y < bubbleDensity x C y at hC_lt
        have hy_not : y ∉ bubbleSet x C j := mt mem_bubbleSet_iff.mp (ne_of_lt hC_lt)
        exact Set.indicator_of_notMem hy_not _
      exact tendsto_const_nhds.congr' hev.symm
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim

/-- Under `StrictMono x`, each component mass function `C ↦ bubbleMass x C j` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_bubbleMass {x : Fin n → ℝ} (hx : StrictMono x) (j : Fin n) :
    Continuous fun C ↦ bubbleMass x C j :=
  continuous_bubbleMass_of_injective hx.injective j

/-- When `x` is injective, the bubble mass map `bubbleMassMap x` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_bubbleMassMap_of_injective {x : Fin n → ℝ} (hx : Function.Injective x) :
    Continuous (bubbleMassMap x) := by
  have heq : bubbleMassMap x = fun C ↦ WithLp.toLp 2 fun j ↦ bubbleMass x C j := by
    ext C j; exact bubbleMassMap_apply x C j
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_bubbleMass_of_injective hx j)

/-- Under `StrictMono x`, the bubble mass map `bubbleMassMap x` is continuous on
`EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_bubbleMassMap {x : Fin n → ℝ} (hx : StrictMono x) :
    Continuous (bubbleMassMap x) :=
  continuous_bubbleMassMap_of_injective hx.injective

end Papers.arxiv_2405_01424
