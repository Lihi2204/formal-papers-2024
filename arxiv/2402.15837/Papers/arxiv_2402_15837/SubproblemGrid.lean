module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.FirstReduction
public import Papers.arxiv_2402_15837.SecondReduction
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Grid Discretization, Signatures, and Rounded Objective

This module formalizes the geometric and combinatorial core of Section 3.3 (`main.tex:523-695`):
- **Observation 13 (`obs-samecl`, `main.tex:542-549`)**: every nonempty subcell `C ∈ C` of the
  `r^d` grid over the bounding box of `Q` is monochromatic.
- **Observation 14 forward (`obs-sgnf`, `main.tex:555-575`)**: every `E ⊆ E(Q)` induces a valid
  signature pair `(f_E, g_E)` (converse linear-time reconstruction lives in `Subproblem.lean`).
- **Observation 15 (`obs-sgnfcost`, `main.tex:598-642`)**: `(1 - ε/21) cost(f_E, g_E) ≤ cost_Q(E)
  ≤ (1 + ε/21) cost(f_E, g_E)` for any `δ`-approximate penalty with `0 ≤ δ ≤ ε / 44` under any
  `L_p`-norm (`1 ≤ p ≤ ∞`).
- **Observation 16 (`main.tex:673, 676-679`)**:
  - `literalRoundedCost_counterexample`: concrete disproof showing that dropping the `1/2` factor
    in `cost'(f, g)` (`main.tex:673`) refutes literal Observation 16.
  - `repairedRoundedCost_approx`: sharp repair retaining the `1/2` balance between `f` and `g`.

## Main definitions

- `subprobBoxWidth`, `subprobGridSteps`, `subprobCellSide`, `boxMin`, `subprobCellIdx`,
  `subprobCellCenter`, `nonemptyCells`, `cellPoints`, `cellColor`, `cellPen`.
- `edgeCountBetween`, `unmatchedInCell`, `IsValidPair`, `pairCost`, `literalRoundedCost`,
  `repairedRoundedCost`.

## Main results

- `same_color_of_same_subprobCell` (**Observation 13**).
- `isValidPair_of_edges` (**Observation 14**, forward direction).
- `pairCost_approx_penCost`, `penCost_le_of_pairCost_le` (**Observation 15**).
- `literalRoundedCost_counterexample`, `repairedRoundedCost_approx` (**Observation 16**).
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal BigOperators

section GridGeometry

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Bounding-box side-length parameter `w = 2 ⌈4d/ε⌉ (3/ε)^{⌈3/ε⌉} minφ` (`main.tex:538`). -/
@[expose] public noncomputable def subprobBoxWidth (d : ℕ) (ε minφ : ℝ) : ℝ :=
  2 * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε * minφ

/-- Grid subdivision count `r = max 1 ⌈2 d ⌈4d/ε⌉ (3/ε)^{⌈3/ε⌉} ⌈44/ε⌉⌉` (`main.tex:539`). -/
public noncomputable def subprobGridSteps (d : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
    (⌈44 / ε⌉₊ : ℝ)⌉₊

/-- Side length `w / r` of each subcell hypercube in the `r^d` grid (`main.tex:539`). -/
public noncomputable def subprobCellSide (d : ℕ) (ε minφ : ℝ) : ℝ :=
  subprobBoxWidth d ε minφ / (subprobGridSteps d ε : ℝ)

/-- `subprobGridSteps d ε` is always positive. -/
theorem subprobGridSteps_pos (d : ℕ) (ε : ℝ) : 0 < subprobGridSteps d ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `subprobBoxWidth d ε minφ > 0` for `1 ≤ d`, `ε > 0`, `minφ > 0`. -/
theorem subprobBoxWidth_pos {d : ℕ} {ε minφ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hmin : 0 < minφ) :
    0 < subprobBoxWidth d ε minφ := by
  unfold subprobBoxWidth
  have hr : 0 < (secondGridSteps d ε : ℝ) := by
    exact_mod_cast secondGridSteps_pos hd hε
  have hbase : 0 < 3 / ε := by positivity
  positivity

/-- `subprobCellSide d ε minφ > 0` for `1 ≤ d`, `ε > 0`, `minφ > 0`. -/
theorem subprobCellSide_pos {d : ℕ} {ε minφ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hmin : 0 < minφ) :
    0 < subprobCellSide d ε minφ := by
  unfold subprobCellSide
  have hr : (0 : ℝ) < (subprobGridSteps d ε : ℝ) := by exact_mod_cast subprobGridSteps_pos d ε
  exact div_pos (subprobBoxWidth_pos hd hε hmin) hr

/-- Key grid-scale bound: `d * (w / r) ≤ minφ / ⌈44 / ε⌉` (`main.tex:538-539, 608`). -/
theorem dim_mul_subprobCellSide_le_div {d : ℕ} {ε minφ : ℝ}
    (hε : 0 < ε) (hmin : 0 < minφ) :
    (d : ℝ) * subprobCellSide d ε minφ ≤ minφ / (⌈44 / ε⌉₊ : ℝ) := by
  have hr_pos : (0 : ℝ) < (subprobGridSteps d ε : ℝ) := by exact_mod_cast subprobGridSteps_pos d ε
  have h44_pos : (0 : ℝ) < (⌈44 / ε⌉₊ : ℝ) := by
    have : (0 : ℝ) < 44 / ε := by positivity
    exact lt_of_lt_of_le this (Nat.le_ceil _)
  have hceil : 2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
      (⌈44 / ε⌉₊ : ℝ) ≤ (subprobGridSteps d ε : ℝ) := by
    have h1 : 2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
        (⌈44 / ε⌉₊ : ℝ) ≤
        ((⌈2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
          (⌈44 / ε⌉₊ : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
        (⌈44 / ε⌉₊ : ℝ)⌉₊ : ℕ) : ℝ) ≤ (subprobGridSteps d ε : ℝ) := by
      unfold subprobGridSteps
      exact_mod_cast le_max_right 1 _
    exact h1.trans h2
  unfold subprobCellSide subprobBoxWidth
  rw [mul_div_assoc', div_le_div_iff₀ hr_pos h44_pos]
  have hmul : (d : ℝ) * (2 * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε * minφ) *
      (⌈44 / ε⌉₊ : ℝ) =
      (2 * (d : ℝ) * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε * (⌈44 / ε⌉₊ : ℝ)) *
      minφ := by ring
  rw [hmul, mul_comm minφ _]
  exact mul_le_mul_of_nonneg_right hceil hmin.le

/-- Corollary: `d * (w / r) ≤ (ε / 44) * minφ` (`main.tex:619`). -/
theorem dim_mul_subprobCellSide_le {d : ℕ} {ε minφ : ℝ}
    (hε : 0 < ε) (hmin : 0 < minφ) :
    (d : ℝ) * subprobCellSide d ε minφ ≤ (ε / 44) * minφ := by
  have h1 := dim_mul_subprobCellSide_le_div (d := d) hε hmin
  have h44 : 44 / ε ≤ (⌈44 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h44_pos : (0 : ℝ) < (⌈44 / ε⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) h44
  have h2 : minφ / (⌈44 / ε⌉₊ : ℝ) ≤ (ε / 44) * minφ := by
    rw [div_le_iff₀ h44_pos]
    have hmul : (ε / 44) * minφ * (⌈44 / ε⌉₊ : ℝ) = ((ε / 44) * (⌈44 / ε⌉₊ : ℝ)) * minφ := by ring
    rw [hmul]
    have hge1 : (1 : ℝ) ≤ (ε / 44) * (⌈44 / ε⌉₊ : ℝ) := by
      calc (1 : ℝ) = (ε / 44) * (44 / ε) := by field_simp [hε.ne']
        _ ≤ (ε / 44) * (⌈44 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h44 (by positivity)
    nlinarith
  exact h1.trans h2

/-- Corollary: `w / r ≤ minφ` for `1 ≤ d`, `0 < ε ≤ 1`, `0 < minφ` (`main.tex:669`). -/
theorem subprobCellSide_le_minPen {d : ℕ} {ε minφ : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hmin : 0 < minφ) :
    subprobCellSide d ε minφ ≤ minφ := by
  have h1 := dim_mul_subprobCellSide_le (d := d) hε hmin
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcs_pos : 0 < subprobCellSide d ε minφ := subprobCellSide_pos hd hε hmin
  have hle : subprobCellSide d ε minφ ≤ (d : ℝ) * subprobCellSide d ε minφ := by nlinarith
  nlinarith

/-- Minimum coordinate of `Q` along axis `j` (or `0` if `Q` is empty). -/
public noncomputable def boxMin (Q : Finset (LpPoint d p)) (j : Fin d) : ℝ :=
  if h : Q.Nonempty then (Q.image fun x => x.ofLp j).min' (h.image _) else 0

omit [Fact (1 ≤ p)] in
/-- Every point `x ∈ Q` has coordinate `j` at least `boxMin Q j`. -/
theorem boxMin_le {Q : Finset (LpPoint d p)} {x : LpPoint d p} (hx : x ∈ Q) (j : Fin d) :
    boxMin Q j ≤ x.ofLp j := by
  have hne : Q.Nonempty := ⟨x, hx⟩
  simp only [boxMin, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

omit [Fact (1 ≤ p)] in
/-- Every point `x ∈ Q` has coordinate `j` at most `boxMin Q j + boxSide Q`. -/
theorem le_boxMin_add_boxSide {Q : Finset (LpPoint d p)} {x : LpPoint d p}
    (hx : x ∈ Q) (j : Fin d) :
    x.ofLp j ≤ boxMin Q j + boxSide Q := by
  have hne : Q.Nonempty := ⟨x, hx⟩
  have hmem : boxMin Q j ∈ Q.image (fun z => z.ofLp j) := by
    simp only [boxMin, dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨y, hyQ, hy_eq⟩ := Finset.mem_image.mp hmem
  have hdiff : |x.ofLp j - y.ofLp j| ≤ boxSide Q := abs_sub_le_boxSide hx hyQ j
  have := (abs_le.mp hdiff).2
  linarith

/-- Coordinate cell index in `Fin r` of `x` along axis `j` inside `[boxMin Q j, boxMin Q j + w]`. -/
public noncomputable def subprobCellCoord (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (x : LpPoint d p) (j : Fin d) : Fin r :=
  ⟨min (r - 1) (Int.toNat ⌊(x.ofLp j - boxMin Q j) / (w / (r : ℝ))⌋), by omega⟩

/-- Full `d`-dimensional subcell index `Fin d → Fin r` of `x` in the `r^d` grid over `Q`. -/
public noncomputable def subprobCellIdx (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (x : LpPoint d p) : Fin d → Fin r :=
  fun j => subprobCellCoord Q w r hr x j

/-- Center point of subcell `c : Fin d → Fin r` inside `[boxMin Q, boxMin Q + w]^d`. -/
public noncomputable def subprobCellCenter (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ)
    (c : Fin d → Fin r) : LpPoint d p :=
  WithLp.toLp p (fun j : Fin d => boxMin Q j + ((c j : ℝ) + 1 / 2) * (w / (r : ℝ)))

omit [Fact (1 ≤ p)] in
/-- Coordinate containment: every `x ∈ Q` lies in its assigned subcell interval of width `w / r`. -/
theorem subprobCell_bounds {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    (hw : 0 < w) (hbox : boxSide Q ≤ w) {x : LpPoint d p} (hx : x ∈ Q) (j : Fin d) :
    let δc := w / (r : ℝ)
    let c := ((subprobCellIdx Q w r hr x j).1 : ℝ)
    boxMin Q j + c * δc ≤ x.ofLp j ∧ x.ofLp j ≤ boxMin Q j + (c + 1) * δc := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let δc := w / (r : ℝ)
  have hδc_pos : 0 < δc := div_pos hw hr_pos
  let t := (x.ofLp j - boxMin Q j) / δc
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr (boxMin_le hx j)) hδc_pos.le
  have hxdiff : x.ofLp j - boxMin Q j ≤ w := by
    have := le_boxMin_add_boxSide hx j; linarith
  have ht_le : t ≤ (r : ℝ) := by
    rw [div_le_iff₀ hδc_pos]
    have hmul : (r : ℝ) * δc = w := mul_div_cancel₀ w hr_pos.ne'
    linarith
  have hfl_nn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht_nn
  let k := Int.toNat ⌊t⌋
  have hk_cast : (k : ℝ) = (⌊t⌋ : ℝ) := by
    have : (k : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg hfl_nn
    exact_mod_cast this
  have hk_le_t : (k : ℝ) ≤ t := by rw [hk_cast]; exact Int.floor_le t
  have ht_lt_k1 : t < (k : ℝ) + 1 := by rw [hk_cast]; exact Int.lt_floor_add_one t
  have hk_le_r : k ≤ r := by exact_mod_cast hk_le_t.trans ht_le
  have hcoord : ((subprobCellIdx Q w r hr x j).1 : ℝ) ≤ t ∧
      t ≤ ((subprobCellIdx Q w r hr x j).1 : ℝ) + 1 := by
    change ((min (r - 1) k : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (r - 1) k : ℕ) : ℝ) + 1
    by_cases hkr : k < r
    · have hmin_eq : min (r - 1) k = k := Nat.min_eq_right (by omega)
      rw [hmin_eq]
      exact ⟨hk_le_t, ht_lt_k1.le⟩
    · have hkeq : k = r := by omega
      have hmin_eq : min (r - 1) k = r - 1 := Nat.min_eq_left (by omega)
      rw [hmin_eq]
      have hr1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        have : r - 1 + 1 = r := by omega
        exact_mod_cast this
      have ht_eq_r : t = (r : ℝ) := le_antisymm ht_le (by rwa [hkeq] at hk_le_t)
      rw [ht_eq_r]
      exact ⟨by linarith, by linarith⟩
  have hx_eq : x.ofLp j - boxMin Q j = t * δc := (div_mul_cancel₀ _ hδc_pos.ne').symm
  constructor
  · have := mul_le_mul_of_nonneg_right hcoord.1 hδc_pos.le
    linarith
  · have := mul_le_mul_of_nonneg_right hcoord.2 hδc_pos.le
    linarith

/-- Any two points of `Q` in the same subcell have `L_p`-distance at most `d * (w / r)`. -/
theorem dist_le_of_same_subprobCell {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    (hw : 0 < w) (hbox : boxSide Q ≤ w) {x y : LpPoint d p} (hx : x ∈ Q) (hy : y ∈ Q)
    (hsame : subprobCellIdx Q w r hr x = subprobCellIdx Q w r hr y) :
    dist x y ≤ (d : ℝ) * (w / (r : ℝ)) := by
  refine dist_le_dim_mul_of_forall_abs_sub_le fun j => ?_
  have hbx := subprobCell_bounds hr hw hbox hx j
  have hby := subprobCell_bounds hr hw hbox hy j
  dsimp only at hbx hby
  have hcj : (subprobCellIdx Q w r hr x j).1 = (subprobCellIdx Q w r hr y j).1 := by
    rw [hsame]
  rw [abs_le]
  constructor <;> simp only [hcj] at hbx <;> linarith

/-- Every point `x ∈ Q` has distance at most `(d / 2) * (w / r)` to its subcell center. -/
theorem dist_to_subprobCellCenter_le {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    (hw : 0 < w) (hbox : boxSide Q ≤ w) {x : LpPoint d p} (hx : x ∈ Q) :
    dist x (subprobCellCenter Q w r (subprobCellIdx Q w r hr x)) ≤
      (d : ℝ) * ((w / (r : ℝ)) / 2) := by
  refine dist_le_dim_mul_of_forall_abs_sub_le fun j => ?_
  have hbx := subprobCell_bounds hr hw hbox hx j
  dsimp only at hbx
  have hcen : (subprobCellCenter Q w r (subprobCellIdx Q w r hr x)).ofLp j =
      boxMin Q j + (((subprobCellIdx Q w r hr x j).1 : ℝ) + 1 / 2) * (w / (r : ℝ)) := rfl
  rw [hcen, abs_le]
  constructor <;> linarith

/-- Any two distinct subcell centers have `L_p`-distance at least `w / r` (`main.tex:668`). -/
theorem subprobCellSide_le_dist_centers (Q : Finset (LpPoint d p)) {w : ℝ} {r : ℕ}
    (hr : 0 < r) (hw : 0 < w) {c c' : Fin d → Fin r} (hne : c ≠ c') :
    w / (r : ℝ) ≤ dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hδc_nn : 0 ≤ w / (r : ℝ) := div_nonneg hw.le hr_pos.le
  have hex : ∃ j : Fin d, c j ≠ c' j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hval_ne : (c j).1 ≠ (c' j).1 := fun h => hj (Fin.ext h)
  have habs_ge : (1 : ℝ) ≤ |((c j).1 : ℝ) - ((c' j).1 : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : ((c j).1 : ℝ) + 1 ≤ ((c' j).1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : ((c' j).1 : ℝ) + 1 ≤ ((c j).1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdiff : |(subprobCellCenter Q w r c).ofLp j - (subprobCellCenter Q w r c').ofLp j| =
      |((c j).1 : ℝ) - ((c' j).1 : ℝ)| * (w / (r : ℝ)) := by
    have hsub : (subprobCellCenter Q w r c).ofLp j - (subprobCellCenter Q w r c').ofLp j =
        (((c j).1 : ℝ) - ((c' j).1 : ℝ)) * (w / (r : ℝ)) := by
      simp only [subprobCellCenter, WithLp.ofLp_toLp]; ring
    rw [hsub, abs_mul, abs_of_nonneg hδc_nn]
  calc w / (r : ℝ) = 1 * (w / (r : ℝ)) := by ring
    _ ≤ |((c j).1 : ℝ) - ((c' j).1 : ℝ)| * (w / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right habs_ge hδc_nn
    _ = |(subprobCellCenter Q w r c).ofLp j - (subprobCellCenter Q w r c').ofLp j| := hdiff.symm
    _ ≤ dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') := abs_sub_le_dist _ _ j

end GridGeometry

section CellsAndObservations

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Nonempty subcells `C` containing at least one point of `Q` (`main.tex:540`). -/
public noncomputable def nonemptyCells (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r) :
    Finset (Fin d → Fin r) := by
  classical
  exact Q.image (subprobCellIdx Q w r hr)

/-- Points of `Q` lying in subcell `c` (`Q ∩ C`). -/
public noncomputable def cellPoints (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (c : Fin d → Fin r) : Finset (LpPoint d p) := by
  classical
  exact Q.filter fun x => subprobCellIdx Q w r hr x = c

omit [Fact (1 ≤ p)] in
/-- Membership in `cellPoints`. -/
theorem mem_cellPoints_iff {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    {c : Fin d → Fin r} {x : LpPoint d p} :
    x ∈ cellPoints Q w r hr c ↔ x ∈ Q ∧ subprobCellIdx Q w r hr x = c := by
  classical
  simp [cellPoints]

omit [Fact (1 ≤ p)] in
/-- Membership in `nonemptyCells`. -/
theorem mem_nonemptyCells_iff {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    {c : Fin d → Fin r} :
    c ∈ nonemptyCells Q w r hr ↔ (cellPoints Q w r hr c).Nonempty := by
  classical
  simp [nonemptyCells, cellPoints, Finset.Nonempty]

/-- **Observation 13 (`obs-samecl`, `main.tex:542-549`)**: For every nonempty subcell `C ∈ C`,
all points in `Q ∩ C` have the same color. Holds for any `δ`-approximate penalty (`δ ≥ 0`) and
any `L_p`-norm (`1 ≤ p ≤ ∞`). -/
theorem same_color_of_same_subprobCell {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfn : HasForeignNeighbor S cl)
    (hδ : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen) (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    (hbox : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen))
    {x y : LpPoint d p} (hx : x ∈ Q) (hy : y ∈ Q)
    (hsame : subprobCellIdx Q (subprobBoxWidth d ε (minPen Q pen))
      (subprobGridSteps d ε) (subprobGridSteps_pos d ε) x =
      subprobCellIdx Q (subprobBoxWidth d ε (minPen Q pen))
      (subprobGridSteps d ε) (subprobGridSteps_pos d ε) y) :
    cl x = cl y := by
  by_contra hne
  obtain ⟨xmin, hxminQ, hxmin_eq⟩ := exists_eq_minPen hQ pen
  have hmin_pos : 0 < minPen Q pen := by rw [← hxmin_eq]; exact hpen.pos hfn hδ (hQS hxminQ)
  have hw_pos : 0 < subprobBoxWidth d ε (minPen Q pen) := subprobBoxWidth_pos hd hε hmin_pos
  have hdist_le : dist x y ≤ (d : ℝ) * subprobCellSide d ε (minPen Q pen) :=
    dist_le_of_same_subprobCell (subprobGridSteps_pos d ε) hw_pos hbox hx hy hsame
  have hside_le : (d : ℝ) * subprobCellSide d ε (minPen Q pen) ≤ (ε / 44) * minPen Q pen :=
    dim_mul_subprobCellSide_le (d := d) hε hmin_pos
  have hpen_le : pen x ≤ dist x y := hpen.le_dist (hQS hx) (hQS hy) hne
  have hmin_le : minPen Q pen ≤ pen x := minPen_le hx
  nlinarith

/-- Color `cl(c)` of a nonempty subcell `c` (`main.tex:551`). -/
public noncomputable def cellColor (Q : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (w : ℝ) (r : ℕ) (hr : 0 < r) (c : Fin d → Fin r)
    (hc : c ∈ nonemptyCells Q w r hr) : C :=
  cl ((mem_nonemptyCells_iff hr).mp hc).choose

/-- Every point `x ∈ Q ∩ c` has color equal to `cellColor ... c`. -/
theorem cl_eq_cellColor {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfn : HasForeignNeighbor S cl)
    (hδ : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen) (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    (hbox : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen))
    {c : Fin d → Fin (subprobGridSteps d ε)}
    (hc : c ∈ nonemptyCells Q (subprobBoxWidth d ε (minPen Q pen))
      (subprobGridSteps d ε) (subprobGridSteps_pos d ε))
    {x : LpPoint d p}
    (hx : x ∈ cellPoints Q (subprobBoxWidth d ε (minPen Q pen))
      (subprobGridSteps d ε) (subprobGridSteps_pos d ε) c) :
    cl x = cellColor Q cl (subprobBoxWidth d ε (minPen Q pen))
      (subprobGridSteps d ε) (subprobGridSteps_pos d ε) c hc := by
  let hr := subprobGridSteps_pos d ε
  let y := ((mem_nonemptyCells_iff hr).mp hc).choose
  have hy : y ∈ cellPoints Q (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε) hr c :=
    ((mem_nonemptyCells_iff hr).mp hc).choose_spec
  rw [mem_cellPoints_iff] at hx hy
  exact same_color_of_same_subprobCell hd hε hε1 hfn hδ hpen hQS hQ hbox hx.1 hy.1
    (hx.2.trans hy.2.symm)

/-- Minimum penalty `φ(c) = min_{x ∈ Q ∩ c} pen(x)` of a subcell `c` (`main.tex:591`). -/
public noncomputable def cellPen (Q : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ)
    (w : ℝ) (r : ℕ) (hr : 0 < r) (c : Fin d → Fin r) : ℝ :=
  minPen (cellPoints Q w r hr c) pen

omit [Fact (1 ≤ p)] in
/-- `cellPen ≤ pen x` for every `x ∈ Q ∩ c`. -/
theorem cellPen_le {Q : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {w : ℝ} {r : ℕ} (hr : 0 < r) {c : Fin d → Fin r} {x : LpPoint d p}
    (hx : x ∈ cellPoints Q w r hr c) :
    cellPen Q pen w r hr c ≤ pen x :=
  minPen_le hx

omit [Fact (1 ≤ p)] in
/-- `minPen Q pen ≤ cellPen c` for every nonempty cell `c`. -/
theorem minPen_le_cellPen {Q : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {w : ℝ} {r : ℕ} (hr : 0 < r) {c : Fin d → Fin r} (hc : c ∈ nonemptyCells Q w r hr) :
    minPen Q pen ≤ cellPen Q pen w r hr c := by
  have hne : (cellPoints Q w r hr c).Nonempty := (mem_nonemptyCells_iff hr).mp hc
  have hsub : cellPoints Q w r hr c ⊆ Q := fun _ hx => (mem_cellPoints_iff hr).mp hx |>.1
  exact minPen_le_minPen_of_subset hsub hne pen

/-- Signature edge-count function `f_E(c, c')` (`main.tex:552`). -/
public noncomputable def edgeCountBetween (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (E : Finset (Sym2 (LpPoint d p))) (c c' : Fin d → Fin r) : ℕ := by
  classical
  exact (E.filter fun e => ∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c',
    e = s(x, y)).card

/-- Signature unmatched-point count `g_E(c) = |Q ∩ c| - |V(E) ∩ c|` (`main.tex:553`). -/
public noncomputable def unmatchedInCell (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (E : Finset (Sym2 (LpPoint d p))) (c : Fin d → Fin r) : ℕ := by
  classical
  exact ((cellPoints Q w r hr c) \ endpoints E).card

omit [Fact (1 ≤ p)] in
/-- `edgeCountBetween` is symmetric in `c` and `c'`. -/
theorem edgeCountBetween_symm (Q : Finset (LpPoint d p)) (w : ℝ) (r : ℕ) (hr : 0 < r)
    (E : Finset (Sym2 (LpPoint d p))) (c c' : Fin d → Fin r) :
    edgeCountBetween Q w r hr E c c' = edgeCountBetween Q w r hr E c' c := by
  classical
  unfold edgeCountBetween
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, x, hx, y, hy, rfl⟩
    exact ⟨he, y, hy, x, hx, Sym2.eq_swap⟩
  · rintro ⟨he, y, hy, x, hx, rfl⟩
    exact ⟨he, x, hx, y, hy, Sym2.eq_swap⟩

omit [Fact (1 ≤ p)] in
/-- Upper bound on `edgeCountBetween` when every cross-cell edge lies in a target finset `T`. -/
theorem edgeCountBetween_le_of_subset {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    {E T : Finset (Sym2 (LpPoint d p))} {c c' : Fin d → Fin r}
    (h : ∀ e ∈ E, (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y)) →
      e ∈ T) :
    edgeCountBetween Q w r hr E c c' ≤ T.card := by
  classical
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨heE, hxy⟩ := Finset.mem_filter.mp he
  exact h e heE hxy

omit [Fact (1 ≤ p)] in
/-- Upper bound on `unmatchedInCell` from a superset of `cellPoints c \ endpoints E`. -/
theorem unmatchedInCell_le_of_subset {Q : Finset (LpPoint d p)} {w : ℝ} {r : ℕ} (hr : 0 < r)
    {E : Finset (Sym2 (LpPoint d p))} {T : Finset (LpPoint d p)} {c : Fin d → Fin r}
    (h : cellPoints Q w r hr c \ endpoints E ⊆ T) :
    unmatchedInCell Q w r hr E c ≤ T.card := by
  classical
  exact Finset.card_le_card h

/-- Validity predicate for a signature pair `(f, g)` (`main.tex:559-563, 645`). -/
@[expose] public def IsValidPair (Q : Finset (LpPoint d p)) (cl : LpPoint d p → C)
    (w : ℝ) (r : ℕ) (hr : 0 < r)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) : Prop :=
  (∀ c (hc : c ∈ nonemptyCells Q w r hr) c' (hc' : c' ∈ nonemptyCells Q w r hr),
    f c c' = f c' c ∧
    (cellColor Q cl w r hr c hc = cellColor Q cl w r hr c' hc' → f c c' = 0) ∧
    (cellColor Q cl w r hr c hc ≠ cellColor Q cl w r hr c' hc' →
      f c c' ≤ (cellPoints Q w r hr c).card * (cellPoints Q w r hr c').card)) ∧
  (∀ c ∈ nonemptyCells Q w r hr,
    (cellPoints Q w r hr c).card ≤ g c + ∑ c' ∈ nonemptyCells Q w r hr, f c c')

/-- **Observation 14 forward (`obs-sgnf`, `main.tex:555-575`)**: Every `E ⊆ E(Q)` produces a
valid signature pair `(f_E, g_E)`. -/
theorem isValidPair_of_edges {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfn : HasForeignNeighbor S cl)
    (hδ : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen) (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    (hbox : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen))
    {E : Finset (Sym2 (LpPoint d p))} (hE : E ⊆ edgeSet Q cl) :
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    let hr := subprobGridSteps_pos d ε
    IsValidPair Q cl w r hr (edgeCountBetween Q w r hr E) (unmatchedInCell Q w r hr E) := by
  classical
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  have hr : 0 < r := subprobGridSteps_pos d ε
  refine ⟨fun c hc c' hc' => ⟨edgeCountBetween_symm Q w r hr E c c', ?_, ?_⟩, fun c hc => ?_⟩
  · intro hcl_eq
    unfold edgeCountBetween
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e he ⟨x, hx, y, hy, rfl⟩
    have heQ := mem_edgeSet_iff.mp (hE he)
    have hcx := cl_eq_cellColor hd hε hε1 hfn hδ hpen hQS hQ hbox hc hx
    have hcy := cl_eq_cellColor hd hε hε1 hfn hδ hpen hQS hQ hbox hc' hy
    exact heQ.2.2 (hcx.trans (hcl_eq.trans hcy.symm))
  · intro _
    unfold edgeCountBetween
    have hsub : (E.filter fun e => ∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c',
        e = s(x, y)) ⊆
        (cellPoints Q w r hr c ×ˢ cellPoints Q w r hr c').image fun xy => s(xy.1, xy.2) := by
      intro e he
      obtain ⟨_, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    calc (E.filter _).card
        ≤ ((cellPoints Q w r hr c ×ˢ cellPoints Q w r hr c').image fun xy => s(xy.1, xy.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (cellPoints Q w r hr c ×ˢ cellPoints Q w r hr c').card := Finset.card_image_le
      _ = (cellPoints Q w r hr c).card * (cellPoints Q w r hr c').card := Finset.card_product _ _
  · have hsplit : (cellPoints Q w r hr c).card =
        unmatchedInCell Q w r hr E c + (cellPoints Q w r hr c ∩ endpoints E).card := by
      unfold unmatchedInCell
      have := Finset.card_sdiff_add_card_inter (cellPoints Q w r hr c) (endpoints E)
      omega
    have hcov : (cellPoints Q w r hr c ∩ endpoints E).card ≤
        ∑ c' ∈ nonemptyCells Q w r hr, edgeCountBetween Q w r hr E c c' := by
      let inc (c' : Fin d → Fin r) := E.filter fun e =>
        ∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y)
      have hdisj : (nonemptyCells Q w r hr : Set (Fin d → Fin r)).PairwiseDisjoint inc := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨heE, x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, x₂, hx₂, y₂, hy₂, heq⟩ := Finset.mem_filter.mp he₂
        have hx₁_idx := (mem_cellPoints_iff hr).mp hx₁ |>.2
        have hy₁_idx := (mem_cellPoints_iff hr).mp hy₁ |>.2
        have hx₂_idx := (mem_cellPoints_iff hr).mp hx₂ |>.2
        have hy₂_idx := (mem_cellPoints_iff hr).mp hy₂ |>.2
        have hhe : cl x₁ ≠ cl y₁ := (mem_edgeSet_iff.mp (hE heE)).2.2
        have hc_ne_c₁ : c ≠ c₁ := by
          intro heqc
          have := same_color_of_same_subprobCell hd hε hε1 hfn hδ hpen hQS hQ hbox
            ((mem_cellPoints_iff hr).mp hx₁).1 ((mem_cellPoints_iff hr).mp hy₁).1
            (hx₁_idx.trans (heqc.trans hy₁_idx.symm))
          exact hhe this
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hy₁_idx.symm.trans hy₂_idx)
        · exact hc_ne_c₁ (hx₁_idx.symm.trans hy₂_idx |> fun _ => hx₂_idx.symm.trans hy₁_idx)
      have hcard_biUnion : ((nonemptyCells Q w r hr).biUnion inc).card =
          ∑ c' ∈ nonemptyCells Q w r hr, edgeCountBetween Q w r hr E c c' := by
        rw [Finset.card_biUnion hdisj]
        rfl
      rw [← hcard_biUnion]
      -- Map each matched point `x ∈ cellPoints c ∩ endpoints E` to an incident edge in `biUnion
      -- inc`.
      have hex_edge : ∀ x ∈ cellPoints Q w r hr c ∩ endpoints E,
          ∃ e ∈ (nonemptyCells Q w r hr).biUnion inc, x ∈ e := by
        intro x hx
        obtain ⟨hxc, hxend⟩ := Finset.mem_inter.mp hx
        obtain ⟨e, heE, hxe⟩ := mem_endpoints_iff.mp hxend
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
        have hyQ : y ∈ Q := (mem_edgeSet_iff.mp (hE heE)).2.1
        let c' := subprobCellIdx Q w r hr y
        have hc'_mem : c' ∈ nonemptyCells Q w r hr :=
          (mem_nonemptyCells_iff hr).mpr ⟨y, (mem_cellPoints_iff hr).mpr ⟨hyQ, rfl⟩⟩
        have he_inc : s(x, y) ∈ inc c' := Finset.mem_filter.mpr
          ⟨heE, x, hxc, y, (mem_cellPoints_iff hr).mpr ⟨hyQ, rfl⟩, rfl⟩
        exact ⟨s(x, y), Finset.mem_biUnion.mpr ⟨c', hc'_mem, he_inc⟩, Sym2.mem_mk_left x y⟩
      -- Map is injective because every edge in `inc c'` has at most ONE endpoint in `cellPoints c`!
      let pickEdge (x : LpPoint d p) : Sym2 (LpPoint d p) :=
        if h : x ∈ cellPoints Q w r hr c ∩ endpoints E then (hex_edge x h).choose else s(x, x)
      have hmaps : Set.MapsTo pickEdge
          ((cellPoints Q w r hr c ∩ endpoints E : Finset (LpPoint d p)) : Set (LpPoint d p))
          ((nonemptyCells Q w r hr).biUnion inc : Set (Sym2 (LpPoint d p))) := fun x hx => by
        rw [Finset.mem_coe] at hx ⊢
        simp only [pickEdge, dite_eq_left hx]
        exact (hex_edge x hx).choose_spec.1
      have hinj : Set.InjOn pickEdge
          ((cellPoints Q w r hr c ∩ endpoints E : Finset (LpPoint d p)) : Set (LpPoint d p)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe] at hx₁ hx₂
        simp only [pickEdge, dite_eq_left hx₁, dite_eq_left hx₂] at heq
        let e := (hex_edge x₁ hx₁).choose
        have he_mem : e ∈ (nonemptyCells Q w r hr).biUnion inc := (hex_edge x₁ hx₁).choose_spec.1
        have hx₁_e : x₁ ∈ e := (hex_edge x₁ hx₁).choose_spec.2
        have hx₂_e : x₂ ∈ e := by
          change x₂ ∈ (hex_edge x₁ hx₁).choose
          rw [heq]
          exact (hex_edge x₂ hx₂).choose_spec.2
        obtain ⟨c', _, he_inc⟩ := Finset.mem_biUnion.mp he_mem
        obtain ⟨heE, a, ha, b, hb, he_eq⟩ := Finset.mem_filter.mp he_inc
        have hcl_ab : cl a ≠ cl b := (mem_edgeSet_iff.mp (he_eq ▸ hE heE)).2.2
        rw [he_eq, Sym2.mem_iff] at hx₁_e hx₂_e
        have hx₁c := (Finset.mem_inter.mp hx₁).1
        have hx₂c := (Finset.mem_inter.mp hx₂).1
        have hcl_x₁ : cl x₁ = cl a := by
          rw [mem_cellPoints_iff] at hx₁c ha
          exact same_color_of_same_subprobCell hd hε hε1 hfn hδ hpen hQS hQ hbox
            hx₁c.1 ha.1 (hx₁c.2.trans ha.2.symm)
        have hcl_x₂ : cl x₂ = cl a := by
          rw [mem_cellPoints_iff] at hx₂c ha
          exact same_color_of_same_subprobCell hd hε hε1 hfn hδ hpen hQS hQ hbox
            hx₂c.1 ha.1 (hx₂c.2.trans ha.2.symm)
        rcases hx₁_e with rfl | rfl
        · rcases hx₂_e with rfl | rfl
          · rfl
          · exact absurd hcl_x₂.symm hcl_ab
        · exact absurd hcl_x₁.symm hcl_ab
      exact Finset.card_le_card_of_injOn pickEdge hmaps hinj
    change (cellPoints Q w r hr c).card ≤
      unmatchedInCell Q w r hr E c +
        ∑ c' ∈ nonemptyCells Q w r hr, edgeCountBetween Q w r hr E c c'
    omega

/-- Signature cost `cost(f, g)` (`main.tex:595`). -/
public noncomputable def pairCost (Q : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ)
    (w : ℝ) (r : ℕ) (hr : 0 < r)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
    (f c c' : ℝ) * dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') +
  ∑ c ∈ nonemptyCells Q w r hr, (g c : ℝ) * cellPen Q pen w r hr c

/-- Monotonicity of `pairCost` in `(f, g)` when all cell penalties are nonnegative. -/
theorem pairCost_mono {Q : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {w : ℝ} {r : ℕ} (hr : 0 < r) (hpen_nn : ∀ x ∈ Q, 0 ≤ pen x)
    {f₁ f₂ : (Fin d → Fin r) → (Fin d → Fin r) → ℕ} {g₁ g₂ : (Fin d → Fin r) → ℕ}
    (hf : ∀ c ∈ nonemptyCells Q w r hr, ∀ c' ∈ nonemptyCells Q w r hr, f₁ c c' ≤ f₂ c c')
    (hg : ∀ c ∈ nonemptyCells Q w r hr, g₁ c ≤ g₂ c) :
    pairCost Q pen w r hr f₁ g₁ ≤ pairCost Q pen w r hr f₂ g₂ := by
  unfold pairCost
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun c' hc' => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf c hc c' hc') dist_nonneg
  · refine Finset.sum_le_sum fun c hc => ?_
    have hcp_nn : 0 ≤ cellPen Q pen w r hr c := by
      obtain ⟨x, hx⟩ := (mem_nonemptyCells_iff hr).mp hc
      obtain ⟨y, hy, hy_eq⟩ := exists_eq_minPen ⟨x, hx⟩ pen
      rw [cellPen, ← hy_eq]
      exact hpen_nn y ((mem_cellPoints_iff hr).mp hy).1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg c hc) hcp_nn

/-- Nonnegativity of `pairCost` when all point penalties are nonnegative. -/
theorem pairCost_nonneg {Q : Finset (LpPoint d p)} {pen : LpPoint d p → ℝ}
    {w : ℝ} {r : ℕ} (hr : 0 < r) (hpen_nn : ∀ x ∈ Q, 0 ≤ pen x)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) :
    0 ≤ pairCost Q pen w r hr f g := by
  unfold pairCost
  apply add_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) dist_nonneg
  · refine Finset.sum_nonneg fun c hc => mul_nonneg (Nat.cast_nonneg _) ?_
    obtain ⟨x, hx⟩ := (mem_nonemptyCells_iff hr).mp hc
    obtain ⟨y, hy, hy_eq⟩ := exists_eq_minPen ⟨x, hx⟩ pen
    rw [cellPen, ← hy_eq]
    exact hpen_nn y ((mem_cellPoints_iff hr).mp hy).1

/-- **Observation 15 (`obs-sgnfcost`, `main.tex:598-642`)**: For every `E ⊆ E(Q)`,
`(1 - ε/21) cost(f_E, g_E) ≤ cost_Q(E) ≤ (1 + ε/21) cost(f_E, g_E)`. Holds for any
`δ`-approximate penalty with `0 ≤ δ ≤ ε / 44` under any `L_p`-norm (`1 ≤ p ≤ ∞`). -/
theorem pairCost_approx_penCost {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfn : HasForeignNeighbor S cl)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 44) (hpen : IsApproxPenalty S cl δ pen)
    (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    (hbox : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen))
    {E : Finset (Sym2 (LpPoint d p))} (hE : E ⊆ edgeSet Q cl) :
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    let hr := subprobGridSteps_pos d ε
    (1 - ε / 21) * pairCost Q pen w r hr (edgeCountBetween Q w r hr E)
      (unmatchedInCell Q w r hr E) ≤ penCost Q pen E ∧
    penCost Q pen E ≤
      (1 + ε / 21) * pairCost Q pen w r hr (edgeCountBetween Q w r hr E)
        (unmatchedInCell Q w r hr E) := by
  classical
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  have hr : 0 < r := subprobGridSteps_pos d ε
  obtain ⟨xmin, hxminQ, hxmin_eq⟩ := exists_eq_minPen hQ pen
  have hmin_pos : 0 < minPen Q pen := by rw [← hxmin_eq]; exact hpen.pos hfn hδ0 (hQS hxminQ)
  have hw_pos : 0 < w := subprobBoxWidth_pos hd hε hmin_pos
  have hside_le : (d : ℝ) * (w / (r : ℝ)) ≤ (ε / 44) * minPen Q pen :=
    dim_mul_subprobCellSide_le (d := d) hε hmin_pos
  -- Step 1: edge-length approximation `(1 - ε/21) dist(C_x, C_y) ≤ dist x y ≤ (1 + ε/21) ...`.
  have hedge_approx : ∀ x ∈ Q, ∀ y ∈ Q, cl x ≠ cl y →
      let cx := subprobCellIdx Q w r hr x
      let cy := subprobCellIdx Q w r hr y
      (1 - ε / 21) * dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) ≤ dist x y ∧
      dist x y ≤
        (1 + ε / 21) * dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) := by
    intro x hx y hy hcl
    let cx := subprobCellIdx Q w r hr x
    let cy := subprobCellIdx Q w r hr y
    have hpx : dist x (subprobCellCenter Q w r cx) ≤ (d : ℝ) * ((w / (r : ℝ)) / 2) :=
      dist_to_subprobCellCenter_le hr hw_pos hbox hx
    have hpy : dist y (subprobCellCenter Q w r cy) ≤ (d : ℝ) * ((w / (r : ℝ)) / 2) :=
      dist_to_subprobCellCenter_le hr hw_pos hbox hy
    have htri1 : dist x y ≤ dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) +
        (d : ℝ) * (w / (r : ℝ)) := by
      have h1 := dist_triangle x (subprobCellCenter Q w r cx) y
      have h2 := dist_triangle (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) y
      rw [dist_comm (subprobCellCenter Q w r cy) y] at h2
      linarith
    have htri2 : dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) ≤
        dist x y + (d : ℝ) * (w / (r : ℝ)) := by
      have h1 := dist_triangle (subprobCellCenter Q w r cx) x (subprobCellCenter Q w r cy)
      have h2 := dist_triangle x y (subprobCellCenter Q w r cy)
      rw [dist_comm (subprobCellCenter Q w r cx) x] at h1
      linarith
    have hdist_ge : minPen Q pen ≤ dist x y :=
      (minPen_le hx).trans (hpen.le_dist (hQS hx) (hQS hy) hcl)
    have herr_le : (d : ℝ) * (w / (r : ℝ)) ≤ (ε / 22) * dist x y := by
      have : (ε / 44) * minPen Q pen ≤ (ε / 22) * dist x y := by nlinarith
      linarith
    have hcen_ge : (21 / 22 : ℝ) * dist x y ≤
        dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) := by
      nlinarith
    have herr_cen : (d : ℝ) * (w / (r : ℝ)) ≤
        (ε / 21) * dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) := by
      have : (ε / 22) * dist x y ≤
          (ε / 21) * dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) := by nlinarith
      linarith
    constructor <;> linarith
  -- Step 2: penalty approximation `cellPen C_x ≤ pen x ≤ (1 + ε/21) cellPen C_x`.
  have hpen_approx : ∀ x ∈ Q,
      let cx := subprobCellIdx Q w r hr x
      cellPen Q pen w r hr cx ≤ pen x ∧ pen x ≤ (1 + ε / 21) * cellPen Q pen w r hr cx := by
    intro x hx
    let cx := subprobCellIdx Q w r hr x
    have hxc : x ∈ cellPoints Q w r hr cx := (mem_cellPoints_iff hr).mpr ⟨hx, rfl⟩
    refine ⟨cellPen_le hr hxc, ?_⟩
    obtain ⟨y, hyc, hy_eq⟩ := exists_eq_minPen ⟨x, hxc⟩ pen
    have hyQ : y ∈ Q := ((mem_cellPoints_iff hr).mp hyc).1
    have hsame : subprobCellIdx Q w r hr x = subprobCellIdx Q w r hr y :=
      ((mem_cellPoints_iff hr).mp hyc).2.symm
    have hcl_eq : cl x = cl y :=
      same_color_of_same_subprobCell hd hε hε1 hfn hδ0 hpen hQS hQ hbox hx hyQ hsame
    have hdist_xy : dist x y ≤ (d : ℝ) * (w / (r : ℝ)) :=
      dist_le_of_same_subprobCell hr hw_pos hbox hx hyQ hsame
    have hphi_diff : |exactPhi S cl x - exactPhi S cl y| ≤ dist x y :=
      exactPhi_sub_le_dist hfn (hQS hx) (hQS hyQ) hcl_eq
    have hpx_le_phi : pen x ≤ exactPhi S cl x := (isApproxPenalty_iff.mp hpen x (hQS hx)).1
    have hphi_le_py : exactPhi S cl y ≤ (1 + δ) * pen y :=
      (isApproxPenalty_iff.mp hpen y (hQS hyQ)).2
    have hmin_le_py : minPen Q pen ≤ pen y := minPen_le hyQ
    have hpy_pos : 0 < pen y := hpen.pos hfn hδ0 (hQS hyQ)
    have h1 : exactPhi S cl x ≤ exactPhi S cl y + dist x y := by linarith [(abs_le.mp hphi_diff).2]
    have h2 : pen x ≤ (1 + δ) * pen y + (ε / 44) * pen y := by nlinarith
    have h3 : (1 + δ) * pen y + (ε / 44) * pen y ≤ (1 + ε / 21) * pen y := by nlinarith
    change pen x ≤ (1 + ε / 21) * minPen (cellPoints Q w r hr cx) pen
    rw [← hy_eq]
    linarith
  -- Step 3: relate `pairCost (f_E, g_E)` to per-edge + per-unmatched sums.
  let edgeCenDist (e : Sym2 (LpPoint d p)) : ℝ :=
    Sym2.lift ⟨fun x y => dist (subprobCellCenter Q w r (subprobCellIdx Q w r hr x))
      (subprobCellCenter Q w r (subprobCellIdx Q w r hr y)), fun _ _ => dist_comm _ _⟩ e
  have hedge_sum : (1 / 2 : ℝ) * ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
      (edgeCountBetween Q w r hr E c c' : ℝ) *
        dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') =
      ∑ e ∈ E, edgeCenDist e := by
    have hcast : ∀ c c', (edgeCountBetween Q w r hr E c c' : ℝ) *
        dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') =
        ∑ e ∈ E, if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
          then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0 := by
      intro c c'
      unfold edgeCountBetween
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hcast]
    rw [Finset.sum_comm]
    have hswap2 : ∑ c ∈ nonemptyCells Q w r hr, ∑ e ∈ E, ∑ c' ∈ nonemptyCells Q w r hr,
        (if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
          then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) =
        ∑ e ∈ E, ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
        (if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
          then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) :=
      Finset.sum_comm
    have hinner : ∀ c ∈ nonemptyCells Q w r hr,
        (∑ c' ∈ nonemptyCells Q w r hr, ∑ e ∈ E,
          if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
            then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) =
        ∑ e ∈ E, ∑ c' ∈ nonemptyCells Q w r hr,
          if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
            then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0 :=
      fun _ _ => Finset.sum_comm
    have h1 : (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr, ∑ e ∈ E,
        if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
          then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) =
        ∑ e ∈ E, ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
        if (∃ x ∈ cellPoints Q w r hr c, ∃ y ∈ cellPoints Q w r hr c', e = s(x, y))
          then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0 := by
      rw [Finset.sum_congr rfl hinner, hswap2]
    rw [← Finset.sum_comm, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heQ := hE he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at heQ
      let cx := subprobCellIdx Q w r hr x
      let cy := subprobCellIdx Q w r hr y
      have hcx_mem : cx ∈ nonemptyCells Q w r hr :=
        (mem_nonemptyCells_iff hr).mpr ⟨x, (mem_cellPoints_iff hr).mpr ⟨heQ.1, rfl⟩⟩
      have hcy_mem : cy ∈ nonemptyCells Q w r hr :=
        (mem_nonemptyCells_iff hr).mpr ⟨y, (mem_cellPoints_iff hr).mpr ⟨heQ.2.1, rfl⟩⟩
      have hne_c : cx ≠ cy := fun h =>
        heQ.2.2 (same_color_of_same_subprobCell hd hε hε1 hfn hδ0 hpen hQS hQ hbox heQ.1 heQ.2.1 h)
      have hcond : ∀ c c',
          (∃ a ∈ cellPoints Q w r hr c, ∃ b ∈ cellPoints Q w r hr c', s(x, y) = s(a, b)) ↔
            (c = cx ∧ c' = cy) ∨ (c = cy ∧ c' = cx) := by
        intro c c'
        constructor
        · rintro ⟨a, ha, b, hb, heq⟩
          rw [Sym2.eq_iff] at heq
          have ha_i := ((mem_cellPoints_iff hr).mp ha).2
          have hb_i := ((mem_cellPoints_iff hr).mp hb).2
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨ha_i.symm, hb_i.symm⟩
          · exact Or.inr ⟨ha_i.symm, hb_i.symm⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨x, (mem_cellPoints_iff hr).mpr ⟨heQ.1, rfl⟩,
              y, (mem_cellPoints_iff hr).mpr ⟨heQ.2.1, rfl⟩, rfl⟩
          · exact ⟨y, (mem_cellPoints_iff hr).mpr ⟨heQ.2.1, rfl⟩,
              x, (mem_cellPoints_iff hr).mpr ⟨heQ.1, rfl⟩, Sym2.eq_swap⟩
      have hterm : (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          if (∃ a ∈ cellPoints Q w r hr c, ∃ b ∈ cellPoints Q w r hr c', s(x, y) = s(a, b))
            then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) =
          2 * dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy) := by
        have houter : ∀ c ∈ nonemptyCells Q w r hr,
            (∑ c' ∈ nonemptyCells Q w r hr,
              if (∃ a ∈ cellPoints Q w r hr c, ∃ b ∈ cellPoints Q w r hr c', s(x, y) = s(a, b))
                then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') else 0) =
            (if c = cx then dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy)
              else 0) +
            (if c = cy then dist (subprobCellCenter Q w r cy) (subprobCellCenter Q w r cx)
              else 0) := by
          intro c _
          by_cases h1 : c = cx
          · subst h1
            have hsimp : ∀ c' ∈ nonemptyCells Q w r hr,
                (if (∃ a ∈ cellPoints Q w r hr cx, ∃ b ∈ cellPoints Q w r hr c', s(x, y) = s(a, b))
                  then dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r c') else 0) =
                if c' = cy then dist (subprobCellCenter Q w r cx) (subprobCellCenter Q w r cy)
                  else 0 := fun c' _ => by
              rw [if_congr (hcond cx c') rfl rfl]
              by_cases hc' : c' = cy <;> simp [hc', hne_c]
            rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' _ cy]
            simp [hcy_mem, hne_c]
          · by_cases h2 : c = cy
            · subst h2
              have hsimp : ∀ c' ∈ nonemptyCells Q w r hr,
                  (if (∃ a ∈ cellPoints Q w r hr cy, ∃ b ∈ cellPoints Q w r hr c',
                    s(x, y) = s(a, b))
                    then dist (subprobCellCenter Q w r cy) (subprobCellCenter Q w r c') else 0) =
                  if c' = cx then dist (subprobCellCenter Q w r cy) (subprobCellCenter Q w r cx)
                    else 0 := fun c' _ => by
                rw [if_congr (hcond cy c') rfl rfl]
                by_cases hc' : c' = cx <;> simp [hc', hne_c.symm]
              rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' _ cx]
              simp [hcx_mem, hne_c.symm]
            · have hzero : ∀ c' ∈ nonemptyCells Q w r hr,
                  (if (∃ a ∈ cellPoints Q w r hr c, ∃ b ∈ cellPoints Q w r hr c',
                    s(x, y) = s(a, b))
                    then dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')
                    else 0) = 0 :=
                fun c' _ => by
                  rw [if_congr (hcond c c') rfl rfl]
                  simp [h1, h2]
              rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
              simp [h1, h2]
        rw [Finset.sum_congr rfl houter, Finset.sum_add_distrib, Finset.sum_ite_eq' _ cx,
          Finset.sum_ite_eq' _ cy]
        simp only [hcx_mem, hcy_mem, ite_true, dist_comm (subprobCellCenter Q w r cy)]
        ring
      rw [hterm]
      simp only [edgeCenDist, Sym2.lift_mk]
      ring
  have hunm_sum : (∑ c ∈ nonemptyCells Q w r hr,
      (unmatchedInCell Q w r hr E c : ℝ) * cellPen Q pen w r hr c) =
      ∑ x ∈ Q \ endpoints E, cellPen Q pen w r hr (subprobCellIdx Q w r hr x) := by
    have hdisj : (nonemptyCells Q w r hr : Set (Fin d → Fin r)).PairwiseDisjoint
        (fun c => cellPoints Q w r hr c \ endpoints E) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := ((mem_cellPoints_iff hr).mp (Finset.mem_sdiff.mp hx₁).1).2
      have h2 := ((mem_cellPoints_iff hr).mp (Finset.mem_sdiff.mp hx₂).1).2
      exact hne (h1.symm.trans h2)
    have hpart : (nonemptyCells Q w r hr).biUnion (fun c => cellPoints Q w r hr c \ endpoints E) =
        Q \ endpoints E := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, mem_cellPoints_iff, mem_nonemptyCells_iff]
      constructor
      · rintro ⟨c, _, ⟨hxQ, _⟩, hxE⟩; exact ⟨hxQ, hxE⟩
      · rintro ⟨hxQ, hxE⟩
        exact ⟨subprobCellIdx Q w r hr x, ⟨x, (mem_cellPoints_iff hr).mpr ⟨hxQ, rfl⟩⟩,
          ⟨hxQ, rfl⟩, hxE⟩
    rw [← hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∀ x ∈ cellPoints Q w r hr c \ endpoints E,
        cellPen Q pen w r hr (subprobCellIdx Q w r hr x) = cellPen Q pen w r hr c := fun x hx => by
      rw [((mem_cellPoints_iff hr).mp (Finset.mem_sdiff.mp hx).1).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hpc_eq : pairCost Q pen w r hr (edgeCountBetween Q w r hr E) (unmatchedInCell Q w r hr E) =
      (∑ e ∈ E, edgeCenDist e) +
      ∑ x ∈ Q \ endpoints E, cellPen Q pen w r hr (subprobCellIdx Q w r hr x) := by
    unfold pairCost
    rw [hedge_sum, hunm_sum]
  change (1 - ε / 21) *
      pairCost Q pen w r hr (edgeCountBetween Q w r hr E) (unmatchedInCell Q w r hr E) ≤
      penCost Q pen E ∧
    penCost Q pen E ≤ (1 + ε / 21) *
      pairCost Q pen w r hr (edgeCountBetween Q w r hr E) (unmatchedInCell Q w r hr E)
  rw [hpc_eq, penCost_eq_edgeCost_add_sum, edgeCost_eq_sum]
  have hedge_lo : (1 - ε / 21) * ∑ e ∈ E, edgeCenDist e ≤ ∑ e ∈ E, edgeLen e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have heQ := hE he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at heQ
      simp only [edgeLen_mk, edgeCenDist, Sym2.lift_mk]
      exact (hedge_approx x heQ.1 y heQ.2.1 heQ.2.2).1
  have hedge_hi : ∑ e ∈ E, edgeLen e ≤ (1 + ε / 21) * ∑ e ∈ E, edgeCenDist e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have heQ := hE he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at heQ
      simp only [edgeLen_mk, edgeCenDist, Sym2.lift_mk]
      exact (hedge_approx x heQ.1 y heQ.2.1 heQ.2.2).2
  have hunm_lo : (1 - ε / 21) *
      ∑ x ∈ Q \ endpoints E, cellPen Q pen w r hr (subprobCellIdx Q w r hr x) ≤
      ∑ x ∈ Q \ endpoints E, pen x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxQ := (Finset.mem_sdiff.mp hx).1
    have h1 := (hpen_approx x hxQ).1
    have hcp_nn : 0 ≤ cellPen Q pen w r hr (subprobCellIdx Q w r hr x) := by
      have hc : subprobCellIdx Q w r hr x ∈ nonemptyCells Q w r hr :=
        (mem_nonemptyCells_iff hr).mpr ⟨x, (mem_cellPoints_iff hr).mpr ⟨hxQ, rfl⟩⟩
      exact hmin_pos.le.trans (minPen_le_cellPen hr hc)
    nlinarith
  have hunm_hi : ∑ x ∈ Q \ endpoints E, pen x ≤
      (1 + ε / 21) * ∑ x ∈ Q \ endpoints E, cellPen Q pen w r hr (subprobCellIdx Q w r hr x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => (hpen_approx x (Finset.mem_sdiff.mp hx).1).2
  constructor <;> linarith

/-- Second part of **Observation 15 (`obs-sgnfcost`, `main.tex:603`)**: comparing two edge subsets
via their signature costs incurs at most a `(1 + ε/10)` factor. -/
theorem penCost_le_of_pairCost_le {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε c : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc_nn : 0 ≤ c) (hfn : HasForeignNeighbor S cl)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 44) (hpen : IsApproxPenalty S cl δ pen)
    (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    (hbox : boxSide Q ≤ subprobBoxWidth d ε (minPen Q pen))
    {E E' : Finset (Sym2 (LpPoint d p))} (hE : E ⊆ edgeSet Q cl) (hE' : E' ⊆ edgeSet Q cl)
    (hle : pairCost Q pen (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
        (subprobGridSteps_pos d ε)
        (edgeCountBetween Q (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
          (subprobGridSteps_pos d ε) E)
        (unmatchedInCell Q (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
          (subprobGridSteps_pos d ε) E) ≤
      c * pairCost Q pen (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
        (subprobGridSteps_pos d ε)
        (edgeCountBetween Q (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
          (subprobGridSteps_pos d ε) E')
        (unmatchedInCell Q (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
          (subprobGridSteps_pos d ε) E')) :
    penCost Q pen E ≤ (1 + ε / 10) * c * penCost Q pen E' := by
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  let hr := subprobGridSteps_pos d ε
  let a' := pairCost Q pen w r hr (edgeCountBetween Q w r hr E') (unmatchedInCell Q w r hr E')
  have h1 := (pairCost_approx_penCost hd hε hε1 hfn hδ0 hδ hpen hQS hQ hbox hE).2
  have h2 : (1 - ε / 21) * a' ≤ penCost Q pen E' :=
    (pairCost_approx_penCost hd hε hε1 hfn hδ0 hδ hpen hQS hQ hbox hE').1
  have hpen_nn : ∀ x ∈ Q, 0 ≤ pen x := fun x hx => (hpen.pos hfn hδ0 (hQS hx)).le
  have ha'_nn : 0 ≤ a' := pairCost_nonneg hr hpen_nn _ _
  have hratio : 1 + ε / 21 ≤ (1 + ε / 10) * (1 - ε / 21) := by nlinarith
  have hstep1 : penCost Q pen E ≤ (1 + ε / 21) * (c * a') :=
    h1.trans (mul_le_mul_of_nonneg_left hle (by linarith))
  have hstep2 : (1 + ε / 21) * (c * a') ≤ (1 + ε / 10) * (1 - ε / 21) * (c * a') :=
    mul_le_mul_of_nonneg_right hratio (mul_nonneg hc_nn ha'_nn)
  have hstep3 : (1 + ε / 10) * (1 - ε / 21) * (c * a') =
      (1 + ε / 10) * c * ((1 - ε / 21) * a') := by ring
  have hstep4 : (1 + ε / 10) * c * ((1 - ε / 21) * a') ≤ (1 + ε / 10) * c * penCost Q pen E' :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end CellsAndObservations

section Observation16

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Rounded integer objective coefficient `⌊⌈11 / ε⌉ · η / (w / r)⌋` (`main.tex:671`). -/
public noncomputable def roundedCoeff (ε δc η : ℝ) : ℤ :=
  ⌊(⌈11 / ε⌉₊ : ℝ) * (η / δc)⌋

/-- Literal rounded objective `cost'(f, g)` as written in `main.tex:673` (without the `1/2` factor
on the `f` sum; see `literalRoundedCost_counterexample`). -/
public noncomputable def literalRoundedCost (Q : Finset (LpPoint d p)) (pen : LpPoint d p → ℝ)
    (ε w : ℝ) (r : ℕ) (hr : 0 < r)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) : ℤ :=
  ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
    (f c c' : ℤ) * roundedCoeff ε (w / (r : ℝ))
      (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')) +
  ∑ c ∈ nonemptyCells Q w r hr,
    (g c : ℤ) * roundedCoeff ε (w / (r : ℝ)) (cellPen Q pen w r hr c)

/-- Repaired rounded integer objective retaining the factor `1/2` between `f` and `g` (scaled by
`2` for integrality): `∑ f(c, c') ⌊⌈11/ε⌉ dist(c, c')/(w/r)⌋ + 2 ∑ g(c) ⌊⌈11/ε⌉ φ(c)/(w/r)⌋`. -/
public noncomputable def repairedRoundedCost (Q : Finset (LpPoint d p))
    (pen : LpPoint d p → ℝ)
    (ε w : ℝ) (r : ℕ) (hr : 0 < r)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) : ℤ :=
  ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
    (f c c' : ℤ) * roundedCoeff ε (w / (r : ℝ))
      (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')) +
  2 * ∑ c ∈ nonemptyCells Q w r hr,
    (g c : ℤ) * roundedCoeff ε (w / (r : ℝ)) (cellPen Q pen w r hr c)

omit [Fact (1 ≤ p)] in
/-- Explicit sum expansion for `repairedRoundedCost`. -/
theorem repairedRoundedCost_eq_sum_add_two_mul_sum (Q : Finset (LpPoint d p))
    (pen : LpPoint d p → ℝ) (ε w : ℝ) (r : ℕ) (hr : 0 < r)
    (f : (Fin d → Fin r) → (Fin d → Fin r) → ℕ) (g : (Fin d → Fin r) → ℕ) :
    repairedRoundedCost Q pen ε w r hr f g =
      ∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
        (f c c' : ℤ) * roundedCoeff ε (w / (r : ℝ))
          (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')) +
      2 * ∑ c ∈ nonemptyCells Q w r hr,
        (g c : ℤ) * roundedCoeff ε (w / (r : ℝ)) (cellPen Q pen w r hr c) := by
  rfl

/-- Key coefficient rounding bound (`main.tex:688`): whenever `η ≥ δc > 0`,
`⌈11/ε⌉ · (η / δc) ≤ (1 + ε / 11) · ⌊⌈11/ε⌉ · (η / δc)⌋`. -/
private theorem roundedCoeff_approx {ε δc η : ℝ} (hε : 0 < ε) (hδc : 0 < δc) (hη : δc ≤ η) :
    (⌈11 / ε⌉₊ : ℝ) * (η / δc) ≤ (1 + ε / 11) * (roundedCoeff ε δc η : ℝ) := by
  have h11 : 11 / ε ≤ (⌈11 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hratio : 1 ≤ η / δc := (one_le_div hδc).mpr hη
  have hceil_pos : (0 : ℝ) < (⌈11 / ε⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) h11
  have hge : ((⌈11 / ε⌉₊ : ℤ) : ℝ) ≤ (⌈11 / ε⌉₊ : ℝ) * (η / δc) := by
    simp only [Int.cast_natCast]
    nlinarith
  have hfl_ge_nat : (⌈11 / ε⌉₊ : ℤ) ≤ roundedCoeff ε δc η :=
    Int.le_floor.mpr hge
  have hfl_ge : 11 / ε ≤ (roundedCoeff ε δc η : ℝ) := by
    have : (⌈11 / ε⌉₊ : ℝ) ≤ (roundedCoeff ε δc η : ℝ) := by exact_mod_cast hfl_ge_nat
    exact h11.trans this
  have hlt : (⌈11 / ε⌉₊ : ℝ) * (η / δc) ≤ (roundedCoeff ε δc η : ℝ) + 1 :=
    (Int.lt_floor_add_one _).le
  have hone : (1 : ℝ) ≤ (ε / 11) * (roundedCoeff ε δc η : ℝ) := by
    calc (1 : ℝ) = (ε / 11) * (11 / ε) := by field_simp [hε.ne']
      _ ≤ (ε / 11) * (roundedCoeff ε δc η : ℝ) := mul_le_mul_of_nonneg_left hfl_ge (by positivity)
  linarith

/-- **Repaired Observation 16 (`main.tex:676-679`)**: Any valid pair `(f, g)` minimizing
`repairedRoundedCost` satisfies `pairCost f g ≤ (1 + ε / 11) * pairCost f' g'` for all valid
pairs `(f', g')`. -/
theorem repairedRoundedCost_approx {S Q : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hfn : HasForeignNeighbor S cl)
    (hδ0 : 0 ≤ δ) (hpen : IsApproxPenalty S cl δ pen) (hQS : Q ⊆ S) (hQ : Q.Nonempty)
    {f g f' g' : (Fin d → Fin (subprobGridSteps d ε)) → _}
    (hvalid : IsValidPair Q cl (subprobBoxWidth d ε (minPen Q pen)) (subprobGridSteps d ε)
      (subprobGridSteps_pos d ε) f g)
    (hmin_obj : repairedRoundedCost Q pen ε (subprobBoxWidth d ε (minPen Q pen))
        (subprobGridSteps d ε) (subprobGridSteps_pos d ε) f g ≤
      repairedRoundedCost Q pen ε (subprobBoxWidth d ε (minPen Q pen))
        (subprobGridSteps d ε) (subprobGridSteps_pos d ε) f' g') :
    let w := subprobBoxWidth d ε (minPen Q pen)
    let r := subprobGridSteps d ε
    let hr := subprobGridSteps_pos d ε
    pairCost Q pen w r hr f g ≤ (1 + ε / 11) * pairCost Q pen w r hr f' g' := by
  let w := subprobBoxWidth d ε (minPen Q pen)
  let r := subprobGridSteps d ε
  have hr : 0 < r := subprobGridSteps_pos d ε
  obtain ⟨xmin, hxminQ, hxmin_eq⟩ := exists_eq_minPen hQ pen
  have hmin_pos : 0 < minPen Q pen := by rw [← hxmin_eq]; exact hpen.pos hfn hδ0 (hQS hxminQ)
  have hw_pos : 0 < w := subprobBoxWidth_pos hd hε hmin_pos
  have hδc_pos : 0 < w / (r : ℝ) := subprobCellSide_pos hd hε hmin_pos
  have hscale_pos : 0 < (⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ)) := by
    have : (0 : ℝ) < (⌈11 / ε⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact div_pos this hδc_pos
  -- Upper bound on `2 * scale * pairCost f g` via `repairedRoundedCost f g`.
  have hup : 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * pairCost Q pen w r hr f g ≤
      (1 + ε / 11) * (repairedRoundedCost Q pen ε w r hr f g : ℝ) := by
    unfold pairCost repairedRoundedCost
    push_cast
    have hsplit : 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) *
        ((1 / 2 : ℝ) * (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          (f c c' : ℝ) * dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')) +
        ∑ c ∈ nonemptyCells Q w r hr, (g c : ℝ) * cellPen Q pen w r hr c) =
        (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          (f c c' : ℝ) * ((⌈11 / ε⌉₊ : ℝ) *
            (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') / (w / (r : ℝ))))) +
        2 * ∑ c ∈ nonemptyCells Q w r hr, (g c : ℝ) *
          ((⌈11 / ε⌉₊ : ℝ) * (cellPen Q pen w r hr c / (w / (r : ℝ)))) := by
      have h1 : ∀ a b : ℝ, 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * ((1 / 2 : ℝ) * a + b) =
          ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * a + 2 * (((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * b) := by
        intro a b; ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => by ring
      · congr 1
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, mul_add]
    apply add_le_add
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c' hc' => ?_
      by_cases hcc' : c = c'
      · subst hcc'
        have hf0 : f c c = 0 := (hvalid.1 c hc c hc).2.1 rfl
        simp [hf0]
      · have hd_ge : w / (r : ℝ) ≤ dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') :=
          subprobCellSide_le_dist_centers Q hr hw_pos hcc'
        have hrc := roundedCoeff_approx hε hδc_pos hd_ge
        have hmul := mul_le_mul_of_nonneg_left hrc (Nat.cast_nonneg (f c c'))
        linarith
    · rw [← mul_assoc, mul_comm (1 + ε / 11) 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hcp_ge : w / (r : ℝ) ≤ cellPen Q pen w r hr c :=
        (subprobCellSide_le_minPen hd hε hε1 hmin_pos).trans (minPen_le_cellPen hr hc)
      have hrc := roundedCoeff_approx hε hδc_pos hcp_ge
      have hmul := mul_le_mul_of_nonneg_left hrc (Nat.cast_nonneg (g c))
      linarith
  -- Lower bound: `repairedRoundedCost f' g' ≤ 2 * scale * pairCost f' g'`.
  have hlo : (repairedRoundedCost Q pen ε w r hr f' g' : ℝ) ≤
      2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * pairCost Q pen w r hr f' g' := by
    unfold pairCost repairedRoundedCost
    push_cast
    have hsplit : 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) *
        ((1 / 2 : ℝ) * (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          (f' c c' : ℝ) * dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c')) +
        ∑ c ∈ nonemptyCells Q w r hr, (g' c : ℝ) * cellPen Q pen w r hr c) =
        (∑ c ∈ nonemptyCells Q w r hr, ∑ c' ∈ nonemptyCells Q w r hr,
          (f' c c' : ℝ) * ((⌈11 / ε⌉₊ : ℝ) *
            (dist (subprobCellCenter Q w r c) (subprobCellCenter Q w r c') / (w / (r : ℝ))))) +
        2 * ∑ c ∈ nonemptyCells Q w r hr, (g' c : ℝ) *
          ((⌈11 / ε⌉₊ : ℝ) * (cellPen Q pen w r hr c / (w / (r : ℝ)))) := by
      have h1 : ∀ a b : ℝ, 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * ((1 / 2 : ℝ) * a + b) =
          ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * a + 2 * (((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * b) := by
        intro a b; ring
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => by ring
      · congr 1
        refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    apply add_le_add
    · refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) (Nat.cast_nonneg _)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) (Nat.cast_nonneg _)
  have hmin_r : (repairedRoundedCost Q pen ε w r hr f g : ℝ) ≤
      (repairedRoundedCost Q pen ε w r hr f' g' : ℝ) := by exact_mod_cast hmin_obj
  have hcomb : 2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * pairCost Q pen w r hr f g ≤
      2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * ((1 + ε / 11) * pairCost Q pen w r hr f' g') := by
    have h1 : (1 + ε / 11) * (repairedRoundedCost Q pen ε w r hr f g : ℝ) ≤
        (1 + ε / 11) * (repairedRoundedCost Q pen ε w r hr f' g' : ℝ) :=
      mul_le_mul_of_nonneg_left hmin_r (by positivity)
    have h2 : (1 + ε / 11) * (repairedRoundedCost Q pen ε w r hr f' g' : ℝ) ≤
        (1 + ε / 11) * (2 * ((⌈11 / ε⌉₊ : ℝ) / (w / (r : ℝ))) * pairCost Q pen w r hr f' g') :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    linarith
  exact le_of_mul_le_mul_left hcomb (by positivity)

/-- **Disproof of literal Observation 16 (`main.tex:673, 676-679`)**:
On the concrete 1D Euclidean (`p = 2`, `ε = 1`, exact penalty `δ = 0`) instance
`S = {-1, 0, 3/2, 5/2}` with alternating colors and `Q = {0, 3/2}` satisfying all standing and
local hypotheses (`HasForeignNeighbor S cl`, `Q ⊆ S`, `Q.Nonempty`, `W_Q = 3/2 ≤ w = 216`),
the valid pair `(f₀ = 0, g₀ = 1)` uniquely minimizes the literal rounded objective `cost'` of
`main.tex:673` (`968 < 1452`), yet violates `cost(f₀, g₀) ≤ (1 + ε/11) cost(f₁, g₁)` since
`cost(f₀, g₀) = 2 > 18/11 = (1 + 1/11) · (3/2) = (1 + ε/11) cost(f₁, g₁)`. -/
theorem literalRoundedCost_counterexample :
    ∃ (S Q : Finset (LpPoint 1 (2 : ℝ≥0∞))) (cl : LpPoint 1 (2 : ℝ≥0∞) → Bool),
      let pen := exactPhi S cl
      let w := subprobBoxWidth 1 1 (minPen Q pen)
      let r := subprobGridSteps 1 1
      let hr := subprobGridSteps_pos 1 1
      HasForeignNeighbor S cl ∧
      IsApproxPenalty S cl 0 pen ∧
      Q ⊆ S ∧
      Q.Nonempty ∧
      boxSide Q ≤ w ∧
      ∃ (f₀ f₁ : (Fin 1 → Fin r) → (Fin 1 → Fin r) → ℕ) (g₀ g₁ : (Fin 1 → Fin r) → ℕ),
        IsValidPair Q cl w r hr f₀ g₀ ∧
        IsValidPair Q cl w r hr f₁ g₁ ∧
        (∀ f' g', IsValidPair Q cl w r hr f' g' →
          literalRoundedCost Q pen 1 w r hr f₀ g₀ ≤ literalRoundedCost Q pen 1 w r hr f' g') ∧
        (1 + (1 : ℝ) / 11) * pairCost Q pen w r hr f₁ g₁ < pairCost Q pen w r hr f₀ g₀ := by
  classical
  let mkPt (x : ℝ) : LpPoint 1 (2 : ℝ≥0∞) := WithLp.toLp 2 (fun _ : Fin 1 => x)
  have hmk_inj : Function.Injective mkPt := fun a b h => by
    have := congrArg (fun z : LpPoint 1 (2 : ℝ≥0∞) => z.ofLp 0) h
    simpa [mkPt] using this
  have hdist_mk : ∀ a b : ℝ, dist (mkPt a) (mkPt b) = |a - b| := fun a b => by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      mkPt, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs (a - b)
  let p_m1 := mkPt (-1)
  let p_0 := mkPt 0
  let p_32 := mkPt (3 / 2)
  let p_52 := mkPt (5 / 2)
  let S : Finset (LpPoint 1 (2 : ℝ≥0∞)) := {p_m1, p_0, p_32, p_52}
  let Q : Finset (LpPoint 1 (2 : ℝ≥0∞)) := {p_0, p_32}
  let cl : LpPoint 1 (2 : ℝ≥0∞) → Bool := fun z => decide (z.ofLp 0 = -1 ∨ z.ofLp 0 = 3 / 2)
  have hcl_m1 : cl p_m1 = true := by simp [cl, p_m1, mkPt]
  have hcl_0 : cl p_0 = false := by simp [cl, p_0, mkPt]; norm_num
  have hcl_32 : cl p_32 = true := by simp [cl, p_32, mkPt]
  have hcl_52 : cl p_52 = false := by simp [cl, p_52, mkPt]; norm_num
  have hfn : HasForeignNeighbor S cl := by
    rw [hasForeignNeighbor_iff]
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨p_0, by simp [S], by rw [hcl_m1, hcl_0]; decide⟩
    · exact ⟨p_m1, by simp [S], by rw [hcl_0, hcl_m1]; decide⟩
    · exact ⟨p_52, by simp [S], by rw [hcl_32, hcl_52]; decide⟩
    · exact ⟨p_32, by simp [S], by rw [hcl_52, hcl_32]; decide⟩
  have hphi_0 : exactPhi S cl p_0 = 1 := by
    apply le_antisymm
    · have h1 := exactPhi_le_dist (S := S) (cl := cl) (x := p_0) (y := p_m1)
        (by simp [S]) (by rw [hcl_0, hcl_m1]; decide)
      rw [hdist_mk] at h1; norm_num at h1; exact h1
    · obtain ⟨y, hyS, hcl_y, hy_eq⟩ :=
        exists_foreign_dist_eq_exactPhi ((hasForeignNeighbor_iff.mp hfn) p_0 (by simp [S]))
      rw [← hy_eq]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl
      · rw [hdist_mk]; norm_num
      · exact absurd rfl hcl_y
      · rw [hdist_mk]; norm_num
      · exact absurd (hcl_52.trans hcl_0.symm) hcl_y
  have hphi_32 : exactPhi S cl p_32 = 1 := by
    apply le_antisymm
    · have h1 := exactPhi_le_dist (S := S) (cl := cl) (x := p_32) (y := p_52)
        (by simp [S]) (by rw [hcl_32, hcl_52]; decide)
      rw [hdist_mk] at h1; norm_num at h1; exact h1
    · obtain ⟨y, hyS, hcl_y, hy_eq⟩ :=
        exists_foreign_dist_eq_exactPhi ((hasForeignNeighbor_iff.mp hfn) p_32 (by simp [S]))
      rw [← hy_eq]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl
      · exact absurd (hcl_m1.trans hcl_32.symm) hcl_y
      · rw [hdist_mk]; norm_num
      · exact absurd rfl hcl_y
      · rw [hdist_mk]; norm_num
  have hQsub : Q ⊆ S := by
    intro x hx
    simp only [Q, S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hQne : Q.Nonempty := ⟨p_0, by simp [Q]⟩
  have hminQ : minPen Q (exactPhi S cl) = 1 := by
    obtain ⟨x, hxQ, hx_eq⟩ := exists_eq_minPen hQne (exactPhi S cl)
    rw [← hx_eq]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
    rcases hxQ with rfl | rfl
    · exact hphi_0
    · exact hphi_32
  have hfgw : firstGridWidth 1 = 3 := by
    rw [firstGridWidth_eq]; norm_num
  have hsgs : secondGridSteps 1 1 = 4 := by
    rw [secondGridSteps_eq]; norm_num
  have hw_eq : subprobBoxWidth 1 1 (minPen Q (exactPhi S cl)) = 216 := by
    unfold subprobBoxWidth
    rw [hminQ, hfgw, hsgs]; norm_num
  have hr_eq : subprobGridSteps 1 1 = 9504 := by
    unfold subprobGridSteps
    rw [hfgw, hsgs]
    have h44 : (⌈(44 : ℝ) / 1⌉₊ : ℕ) = 44 := by norm_num
    rw [h44]; norm_num
  have hboxQ : boxSide Q ≤ 216 := by
    refine boxSide_le_of_forall_mem_gridCell (offset := fun _ => 0) (t := fun _ => 0)
      (by norm_num : (0 : ℝ) ≤ 216) fun x hx => ?_
    rw [mem_gridCell_iff (by norm_num : (0 : ℝ) < 216)]
    funext j; fin_cases j
    rw [gridCellIdx_apply, gridCellIdx1D_eq_floor]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      · simp only [p_0, p_32, mkPt]; norm_num
  have hboxMin0 : boxMin Q 0 = 0 := by
    simp only [boxMin, dite_eq_left hQne]
    have himg : Q.image (fun x => x.ofLp 0) = {0, (3 / 2 : ℝ)} := by
      ext v
      simp only [Q, p_0, p_32, mkPt, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨mkPt 0, Or.inl rfl, rfl⟩
        · exact ⟨mkPt (3 / 2), Or.inr rfl, rfl⟩
    apply le_antisymm
    · exact Finset.min'_le _ 0 (by rw [himg]; simp)
    · rw [Finset.le_min'_iff]
      intro v hv
      rw [himg, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> norm_num
  let r := subprobGridSteps 1 1
  have hr : 0 < r := subprobGridSteps_pos 1 1
  let w := subprobBoxWidth 1 1 (minPen Q (exactPhi S cl))
  have hδc_eq : w / (r : ℝ) = 1 / 44 := by
    dsimp only [w, r]
    rw [hw_eq, hr_eq]
    norm_num
  let c₀ : Fin 1 → Fin r := fun _ => ⟨0, hr⟩
  let c₁ : Fin 1 → Fin r := fun _ => ⟨66, by dsimp only [r]; rw [hr_eq]; omega⟩
  have hc_ne : c₀ ≠ c₁ := fun h => by
    have := congrArg (fun f : Fin 1 → Fin r => (f 0).1) h
    simp [c₀, c₁] at this
  have hidx_0 : subprobCellIdx Q w r hr p_0 = c₀ := by
    funext j; fin_cases j
    apply Fin.ext
    change min (r - 1) (Int.toNat ⌊(p_0.ofLp 0 - boxMin Q 0) / (w / (r : ℝ))⌋) = 0
    rw [hboxMin0, hδc_eq]
    simp [p_0, mkPt]
  have hidx_32 : subprobCellIdx Q w r hr p_32 = c₁ := by
    funext j; fin_cases j
    apply Fin.ext
    change min (r - 1) (Int.toNat ⌊(p_32.ofLp 0 - boxMin Q 0) / (w / (r : ℝ))⌋) = 66
    rw [hboxMin0, hδc_eq]
    have hval : (p_32.ofLp 0 - 0) / ((1 : ℝ) / 44) = (66 : ℝ) := by
      simp only [p_32, mkPt]; norm_num
    rw [hval]
    have hfl : ⌊(66 : ℝ)⌋ = 66 := by norm_num
    rw [hfl]
    dsimp only [r]
    rw [hr_eq]
    decide
  have hcells_eq : nonemptyCells Q w r hr = {c₀, c₁} := by
    ext c
    simp only [nonemptyCells, Q, Finset.image_insert, Finset.image_singleton, hidx_0, hidx_32]
  have hcp0 : cellPoints Q w r hr c₀ = {p_0} := by
    ext x
    rw [mem_cellPoints_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxQ, hidx⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl
      · rfl
      · exact absurd (hidx_32.symm.trans hidx) hc_ne.symm
    · rintro rfl
      exact ⟨by simp [Q], hidx_0⟩
  have hcp1 : cellPoints Q w r hr c₁ = {p_32} := by
    ext x
    rw [mem_cellPoints_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxQ, hidx⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl
      · exact absurd (hidx_0.symm.trans hidx) hc_ne
      · rfl
    · rintro rfl
      exact ⟨by simp [Q], hidx_32⟩
  have hc0_mem : c₀ ∈ nonemptyCells Q w r hr := by rw [hcells_eq]; simp
  have hc1_mem : c₁ ∈ nonemptyCells Q w r hr := by rw [hcells_eq]; simp
  have hcl_c0 : cellColor Q cl w r hr c₀ hc0_mem = false := by
    let x := ((mem_nonemptyCells_iff hr).mp hc0_mem).choose
    have hx : x ∈ cellPoints Q w r hr c₀ := ((mem_nonemptyCells_iff hr).mp hc0_mem).choose_spec
    rw [hcp0, Finset.mem_singleton] at hx
    exact (congrArg cl hx).trans hcl_0
  have hcl_c1 : cellColor Q cl w r hr c₁ hc1_mem = true := by
    let x := ((mem_nonemptyCells_iff hr).mp hc1_mem).choose
    have hx : x ∈ cellPoints Q w r hr c₁ := ((mem_nonemptyCells_iff hr).mp hc1_mem).choose_spec
    rw [hcp1, Finset.mem_singleton] at hx
    exact (congrArg cl hx).trans hcl_32
  have hpen_c0 : cellPen Q (exactPhi S cl) w r hr c₀ = 1 := by
    have hne0 : (cellPoints Q w r hr c₀).Nonempty := ⟨p_0, by rw [hcp0]; simp⟩
    obtain ⟨x, hx, hxeq⟩ := exists_eq_minPen hne0 (exactPhi S cl)
    rw [cellPen, ← hxeq]
    rw [hcp0, Finset.mem_singleton] at hx
    rw [hx, hphi_0]
  have hpen_c1 : cellPen Q (exactPhi S cl) w r hr c₁ = 1 := by
    have hne1 : (cellPoints Q w r hr c₁).Nonempty := ⟨p_32, by rw [hcp1]; simp⟩
    obtain ⟨x, hx, hxeq⟩ := exists_eq_minPen hne1 (exactPhi S cl)
    rw [cellPen, ← hxeq]
    rw [hcp1, Finset.mem_singleton] at hx
    rw [hx, hphi_32]
  have hdist_c01 : dist (subprobCellCenter Q w r c₀) (subprobCellCenter Q w r c₁) = 3 / 2 := by
    have hc0_eq : subprobCellCenter Q w r c₀ = mkPt (1 / 88) := by
      apply PiLp.ext; intro j; fin_cases j
      change boxMin Q 0 + (((c₀ 0).1 : ℝ) + 1 / 2) * (w / (r : ℝ)) = 1 / 88
      rw [hboxMin0, hδc_eq]
      simp only [c₀]
      norm_num
    have hc1_eq : subprobCellCenter Q w r c₁ = mkPt (133 / 88) := by
      apply PiLp.ext; intro j; fin_cases j
      change boxMin Q 0 + (((c₁ 0).1 : ℝ) + 1 / 2) * (w / (r : ℝ)) = 133 / 88
      rw [hboxMin0, hδc_eq]
      simp only [c₁]
      norm_num
    rw [hc0_eq, hc1_eq, hdist_mk]
    norm_num
  have hrc_edge : roundedCoeff 1 (w / (r : ℝ))
      (dist (subprobCellCenter Q w r c₀) (subprobCellCenter Q w r c₁)) = 726 := by
    unfold roundedCoeff
    rw [hδc_eq, hdist_c01]
    have h11 : (⌈(11 : ℝ) / 1⌉₊ : ℕ) = 11 := by norm_num
    rw [h11]; norm_num
  have hrc_pen : roundedCoeff 1 (w / (r : ℝ)) 1 = 484 := by
    unfold roundedCoeff
    rw [hδc_eq]
    have h11 : (⌈(11 : ℝ) / 1⌉₊ : ℕ) = 11 := by norm_num
    rw [h11]; norm_num
  -- Define candidate pairs `(f₀, g₀) = (0, 1)` and `(f₁, g₁) = (1 on {c₀,c₁}, 0)`.
  let f₀ : (Fin 1 → Fin r) → (Fin 1 → Fin r) → ℕ := fun _ _ => 0
  let g₀ : (Fin 1 → Fin r) → ℕ := fun _ => 1
  let f₁ : (Fin 1 → Fin r) → (Fin 1 → Fin r) → ℕ := fun c c' =>
    if (c = c₀ ∧ c' = c₁) ∨ (c = c₁ ∧ c' = c₀) then 1 else 0
  let g₁ : (Fin 1 → Fin r) → ℕ := fun _ => 0
  have hval0 : IsValidPair Q cl w r hr f₀ g₀ := by
    refine ⟨fun c hc c' hc' => ⟨rfl, fun _ => rfl, fun _ => Nat.zero_le _⟩, fun c hc => ?_⟩
    rw [hcells_eq, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [f₀, g₀, hcp0, hcp1]
  have hval1 : IsValidPair Q cl w r hr f₁ g₁ := by
    refine ⟨fun c hc c' hc' => ?_, fun c hc => ?_⟩
    · rw [hcells_eq, Finset.mem_insert, Finset.mem_singleton] at hc hc'
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
      · exact ⟨by simp [f₁], fun _ => by simp [f₁, hc_ne], fun h => absurd rfl h⟩
      · refine ⟨by simp [f₁], fun h => ?_, fun _ => by simp [f₁, hcp0, hcp1]⟩
        rw [hcl_c0, hcl_c1] at h; cases h
      · refine ⟨by simp [f₁], fun h => ?_, fun _ => by simp [f₁, hcp0, hcp1]⟩
        rw [hcl_c1, hcl_c0] at h; cases h
      · exact ⟨by simp [f₁], fun _ => by simp [f₁, hc_ne.symm], fun h => absurd rfl h⟩
    · rw [hcells_eq] at hc ⊢
      rw [Finset.sum_pair hc_ne]
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [f₁, g₁, hcp0, hcp1, hc_ne, hc_ne.symm]
  have hlit_formula : ∀ f' g', IsValidPair Q cl w r hr f' g' →
      literalRoundedCost Q (exactPhi S cl) 1 w r hr f' g' =
        1452 * (f' c₀ c₁ : ℤ) + 484 * ((g' c₀ : ℤ) + (g' c₁ : ℤ)) := by
    intro f' g' hvf'
    have hf00 : f' c₀ c₀ = 0 := (hvf'.1 c₀ hc0_mem c₀ hc0_mem).2.1 rfl
    have hf11 : f' c₁ c₁ = 0 := (hvf'.1 c₁ hc1_mem c₁ hc1_mem).2.1 rfl
    have hfsym : f' c₁ c₀ = f' c₀ c₁ := (hvf'.1 c₁ hc1_mem c₀ hc0_mem).1
    unfold literalRoundedCost
    rw [hcells_eq, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne,
      Finset.sum_pair hc_ne]
    rw [hf00, hf11, hfsym, hpen_c0, hpen_c1, dist_comm (subprobCellCenter Q w r c₁),
      hrc_edge, hrc_pen]
    ring
  refine ⟨S, Q, cl, hfn, isApproxPenalty_exactPhi S cl, hQsub, hQne, by rwa [hw_eq],
    f₀, f₁, g₀, g₁, hval0, hval1, ?_, ?_⟩
  · intro f' g' hvf'
    rw [hlit_formula f₀ g₀ hval0, hlit_formula f' g' hvf']
    have hsum0 := hvf'.2 c₀ hc0_mem
    have hsum1 := hvf'.2 c₁ hc1_mem
    have hf00 : f' c₀ c₀ = 0 := (hvf'.1 c₀ hc0_mem c₀ hc0_mem).2.1 rfl
    have hf11 : f' c₁ c₁ = 0 := (hvf'.1 c₁ hc1_mem c₁ hc1_mem).2.1 rfl
    have hfsym : f' c₁ c₀ = f' c₀ c₁ := (hvf'.1 c₁ hc1_mem c₀ hc0_mem).1
    rw [hcells_eq, Finset.sum_pair hc_ne, hcp0, Finset.card_singleton, hf00, zero_add] at hsum0
    rw [hcells_eq, Finset.sum_pair hc_ne, hcp1, Finset.card_singleton, hf11, add_zero,
      hfsym] at hsum1
    have h0' : (1 : ℤ) ≤ (g' c₀ : ℤ) + (f' c₀ c₁ : ℤ) := by exact_mod_cast hsum0
    have h1' : (1 : ℤ) ≤ (g' c₁ : ℤ) + (f' c₀ c₁ : ℤ) := by exact_mod_cast hsum1
    simp only [f₀, g₀, Nat.cast_zero, Nat.cast_one]
    have hnn_f : (0 : ℤ) ≤ (f' c₀ c₁ : ℤ) := Nat.cast_nonneg _
    have hnn_g0 : (0 : ℤ) ≤ (g' c₀ : ℤ) := Nat.cast_nonneg _
    have hnn_g1 : (0 : ℤ) ≤ (g' c₁ : ℤ) := Nat.cast_nonneg _
    linarith
  · have hpc0 : pairCost Q (exactPhi S cl) w r hr f₀ g₀ = 2 := by
      unfold pairCost
      rw [hcells_eq, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne,
        Finset.sum_pair hc_ne, hpen_c0, hpen_c1]
      simp [f₀, g₀]
      norm_num
    have hpc1 : pairCost Q (exactPhi S cl) w r hr f₁ g₁ = 3 / 2 := by
      unfold pairCost
      rw [hcells_eq, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne, Finset.sum_pair hc_ne,
        Finset.sum_pair hc_ne, hpen_c0, hpen_c1, dist_comm (subprobCellCenter Q w r c₁),
        hdist_c01]
      simp [f₁, g₁, hc_ne, hc_ne.symm]
      ring
    rw [hpc0, hpc1]
    norm_num

end Observation16

end Papers.arxiv_2402_15837
